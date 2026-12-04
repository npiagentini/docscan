#!/usr/bin/env python3
"""docscan.py: summarize a folder tree as JSON for the Documents lens dashboard.

Finds git repositories, Obsidian vaults and VS Code workspaces, and aggregates
file types, sizes and access/modification times per folder. Read-only,
standard library only, Python 3.8+.

  python3 docscan.py                                        # ~/Documents -> docscan.json
  python3 docscan.py ~/Documents -o docscan.json --git-status --spotlight
"""
import argparse
import heapq
import itertools
import json
import os
import re
import socket
import subprocess
import sys
import time
from datetime import datetime
from pathlib import Path
from urllib.parse import unquote, urlparse

SCHEMA = "docscan/1"
SKIP_DIRS = {"node_modules", "__pycache__", ".venv", "venv", ".tox", ".mypy_cache",
             ".pytest_cache", ".Trash", ".Trashes", "DerivedData", ".gradle", ".terraform"}
NO_DESCEND = {".git", ".obsidian", ".vscode"}          # detected as markers, contents not counted
PACKAGE_EXTS = {"app", "pages", "numbers", "key", "rtfd", "photoslibrary", "band", "logicx",
                "fcpbundle", "imovielibrary", "bundle", "xcarchive", "sparsebundle", "playground"}
NOISE = {".DS_Store", "Thumbs.db", "desktop.ini", "Icon\r", ".localized"}
EDITORS = ["Code", "Code - Insiders", "VSCodium", "Cursor", "Windsurf"]
BUCKET_LABELS = ["<1d", "1-7d", "7-30d", "30-90d", "90d-1y", "1-3y", ">3y"]
BUCKET_EDGES = [1, 7, 30, 90, 365, 3 * 365]
SF_DATALESS = 0x40000000                              # macOS: content lives only in the cloud
DAY = 86400
NOW = time.time()


def bucket(ts):
    age = (NOW - ts) / DAY
    for i, edge in enumerate(BUCKET_EDGES):
        if age < edge:
            return i
    return len(BUCKET_EDGES)


def ext_of(name):
    if name.startswith(".") and name.count(".") == 1:
        return name.lower()                           # dotfiles keep their name: .env, .gitignore
    ext = os.path.splitext(name)[1]
    return ext[1:].lower() if ext else "(none)"


def read_text(path, limit=2_000_000):
    try:
        with open(path, "r", encoding="utf-8", errors="replace") as fh:
            return fh.read(limit)
    except OSError:
        return None


def mtime(path):
    try:
        return int(os.stat(path).st_mtime)
    except OSError:
        return None


class Rel:
    """Map absolute paths to root-relative paths with forward slashes."""
    def __init__(self, root):
        self.root, self.norm = root, os.path.normcase(root)

    def __call__(self, p):
        p = os.path.realpath(p)
        np_ = os.path.normcase(p)
        if np_ == self.norm:
            return ".", False
        if np_.startswith(self.norm + os.sep):
            return os.path.relpath(p, self.root).replace(os.sep, "/"), False
        return p, True


# ---------- git ----------

def redact_url(url):
    return re.sub(r"(://)([^/@:]+):[^/@]+@", r"\1\2:***@", url)   # strip embedded tokens


def git_status(repo_dir):
    try:
        res = subprocess.run(["git", "--no-optional-locks", "-C", repo_dir, "status", "--porcelain=v1", "-b"],
                             capture_output=True, text=True, timeout=20)
    except (OSError, subprocess.TimeoutExpired):
        return {}
    if res.returncode != 0:
        return {}
    out = {"dirty": 0, "ahead": 0, "behind": 0, "upstream": None}
    for ln in res.stdout.splitlines():
        if ln.startswith("## "):
            m = re.match(r"## (.+?)(?:\.\.\.(\S+))?(?: \[(.+)\])?$", ln)
            if m:
                out["upstream"] = m.group(2)
                for part in (m.group(3) or "").split(","):
                    part = part.strip()
                    if part.startswith("ahead "):
                        out["ahead"] = int(part[6:])
                    elif part.startswith("behind "):
                        out["behind"] = int(part[7:])
        elif ln.strip():
            out["dirty"] += 1
    return out


def git_info(repo_dir, dotgit, run_status):
    info = {"kind": "repo"}
    gitdir = dotgit
    if os.path.isfile(dotgit):                        # worktree or submodule
        m = re.match(r"gitdir:\s*(.+)", (read_text(dotgit) or "").strip())
        if not m:
            return None
        gitdir = os.path.normpath(os.path.join(repo_dir, m.group(1).strip()))
        g = gitdir.replace(os.sep, "/")
        info["kind"] = "submodule" if "/modules/" in g else "worktree" if "/worktrees/" in g else "repo"
    commondir = gitdir
    cd = read_text(os.path.join(gitdir, "commondir"))
    if cd:
        commondir = os.path.normpath(os.path.join(gitdir, cd.strip()))
    head = (read_text(os.path.join(gitdir, "HEAD")) or "").strip()
    if head.startswith("ref: refs/heads/"):
        info["branch"] = head[len("ref: refs/heads/"):]
    elif head:
        info["branch"] = "(detached " + head[:8] + ")"
    remotes, section = {}, None
    for line in (read_text(os.path.join(commondir, "config")) or "").splitlines():
        s = line.strip()
        if not s or s[0] in "#;":
            continue
        if s.startswith("["):
            m = re.match(r'\[\s*remote\s+"([^"]+)"\s*\]', s)
            section = m.group(1) if m else None
            continue
        if section:
            m = re.match(r"url\s*=\s*(.+)", s)
            if m:
                remotes[section] = redact_url(m.group(1).strip())
    info["remotes"] = remotes
    info["last_activity"] = mtime(os.path.join(gitdir, "logs", "HEAD")) or mtime(os.path.join(gitdir, "HEAD"))
    info["last_fetch"] = mtime(os.path.join(commondir, "FETCH_HEAD"))
    info.update(dirty=None, ahead=None, behind=None, upstream=None)
    if run_status:
        info.update(git_status(repo_dir))
    return info


# ---------- Obsidian ----------

def app_config_dirs(name):
    home = Path.home()
    if sys.platform == "darwin":
        return [home / "Library" / "Application Support" / name]
    if os.name == "nt":
        return [Path(os.environ.get("APPDATA", str(home))) / name]
    return [Path(os.environ.get("XDG_CONFIG_HOME", str(home / ".config"))) / name]


def obsidian_info(vault_dir):
    cfg = os.path.join(vault_dir, ".obsidian")
    info = {"plugins": [], "sync": False, "git_plugin": False}
    try:
        plugins = json.loads(read_text(os.path.join(cfg, "community-plugins.json")) or "[]")
        info["plugins"] = [p for p in plugins if isinstance(p, str)] if isinstance(plugins, list) else []
    except ValueError:
        pass
    info["git_plugin"] = "obsidian-git" in info["plugins"]
    try:
        core = json.loads(read_text(os.path.join(cfg, "core-plugins.json")) or "[]")
        info["sync"] = bool(core.get("sync")) if isinstance(core, dict) else "sync" in core
    except ValueError:
        pass
    return info


def obsidian_registry():
    """Vaults Obsidian knows about on this machine: {realpath: last_opened}."""
    reg = {}
    for d in app_config_dirs("obsidian"):
        try:
            data = json.loads(read_text(d / "obsidian.json") or "{}")
        except ValueError:
            continue
        for v in (data.get("vaults") or {}).values():
            if isinstance(v, dict) and v.get("path"):
                reg[os.path.realpath(v["path"])] = int(v["ts"] / 1000) if v.get("ts") else None
    return reg


# ---------- VS Code ----------

def uri_to_path(uri):
    u = urlparse(uri)
    if u.scheme != "file":
        return None
    p = unquote(u.path)
    if os.name == "nt" and re.match(r"^/[A-Za-z]:", p):
        p = p[1:]
    return os.path.realpath(p)


def parse_jsonc(text):
    out, i, n, in_str = [], 0, len(text), False
    while i < n:
        c = text[i]
        if in_str:
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(text[i + 1]); i += 2; continue
            if c == '"':
                in_str = False
            i += 1
        elif c == '"':
            in_str = True; out.append(c); i += 1
        elif text.startswith("//", i):
            j = text.find("\n", i); i = n if j < 0 else j
        elif text.startswith("/*", i):
            j = text.find("*/", i + 2); i = n if j < 0 else j + 2
        else:
            out.append(c); i += 1
    return json.loads(re.sub(r",(\s*[}\]])", r"\1", "".join(out)))


def workspace_folders(ws_file, rel_of):
    try:
        data = parse_jsonc(read_text(ws_file) or "{}")
    except ValueError:
        return []
    res, base = [], os.path.dirname(ws_file)
    for f in data.get("folders", []) if isinstance(data, dict) else []:
        if not isinstance(f, dict):
            continue
        if "path" in f:
            p = os.path.realpath(os.path.join(base, os.path.expanduser(f["path"])))
        elif "uri" in f:
            p = uri_to_path(f["uri"])
            if not p:
                res.append({"path": f["uri"], "outside": True, "exists": None}); continue
        else:
            continue
        rel, outside = rel_of(p)
        res.append({"path": rel, "outside": outside, "exists": os.path.isdir(p)})
    return res


def vscode_recent():
    """Folders and .code-workspace files opened in VS Code-family editors."""
    out = []
    for ed in EDITORS:
        for base in app_config_dirs(ed):
            ws = base / "User" / "workspaceStorage"
            if not ws.is_dir():
                continue
            for sub in ws.iterdir():
                raw = read_text(sub / "workspace.json")
                if not raw:
                    continue
                try:
                    j = json.loads(raw)
                except ValueError:
                    continue
                last = mtime(str(sub / "state.vscdb")) or mtime(str(sub))
                for key, kind in (("folder", "recent_folder"), ("workspace", "recent_workspace")):
                    p = uri_to_path(j[key]) if isinstance(j.get(key), str) else None
                    if p:
                        out.append({"abs": p, "kind": kind, "editor": ed, "last_opened": last})
    return out


# ---------- Spotlight (macOS) ----------

def mdls_attr(batch, attr):
    try:
        out = subprocess.run(["mdls", "-raw", "-name", attr] + batch, capture_output=True, timeout=60).stdout
    except (OSError, subprocess.TimeoutExpired):
        return None
    vals = out.decode("utf-8", "replace").split("\0")
    if len(vals) == len(batch) + 1 and vals[-1] == "":
        vals = vals[:-1]
    return vals if len(vals) == len(batch) else None


def parse_md_date(s):
    try:
        return int(datetime.strptime(s.strip(), "%Y-%m-%d %H:%M:%S %z").timestamp())
    except ValueError:
        return None


def spotlight(root, days, rel_of, cap=3000):
    try:
        out = subprocess.run(["mdfind", "-0", "-onlyin", root, f"kMDItemLastUsedDate >= $time.today(-{days})"],
                             capture_output=True, timeout=180).stdout
    except (OSError, subprocess.TimeoutExpired):
        return []
    files = [p for p in out.decode("utf-8", "replace").split("\0") if p and os.path.isfile(p)]
    res = []
    for i in range(0, len(files), 200):
        batch = files[i:i + 200]
        uses, lasts = mdls_attr(batch, "kMDItemUseCount"), mdls_attr(batch, "kMDItemLastUsedDate")
        if uses is None or lasts is None:
            continue
        for p, u, l in zip(batch, uses, lasts):
            rel, outside = rel_of(p)
            if not outside:
                res.append({"p": rel, "u": int(u) if u.strip().isdigit() else None, "l": parse_md_date(l)})
    if files and not res:
        print("Spotlight: found files but could not read their metadata", file=sys.stderr)
    res.sort(key=lambda r: r["l"] or 0, reverse=True)
    return res[:cap]


# ---------- scan ----------

def tree_size(path):
    total, newest = 0, 0
    for dp, _, fns in os.walk(path, followlinks=False):
        for fn in fns:
            try:
                st = os.lstat(os.path.join(dp, fn))
                total += st.st_size
                newest = max(newest, st.st_mtime)
            except OSError:
                pass
    return total, newest


def scan(args):
    root = os.path.realpath(os.path.expanduser(args.root))
    rel_of = Rel(root)
    meta = {"root": root, "scanned_at": int(NOW), "host": socket.gethostname(), "platform": sys.platform,
            "files": 0, "dirs": 0, "bytes": 0, "dataless": 0, "symlinks": 0, "skipped": [],
            "error_count": 0, "errors": [], "git_status": args.git_status, "spotlight": False,
            "folder_depth": args.folder_depth}
    buckets = {k: [0] * len(BUCKET_LABELS) for k in ("atime_n", "atime_b", "mtime_n", "mtime_b")}
    folders, exts, git, vaults, vscode = {}, {}, [], {}, []
    recent, tiebreak = [], itertools.count()

    def add_file(fkey, frel, ext, size, atime, mt):
        meta["files"] += 1
        meta["bytes"] += size
        f = folders[fkey]
        f["n"] += 1; f["b"] += size
        f["a"] = max(f["a"], int(atime)); f["m"] = max(f["m"], int(mt))
        xe = f["x"].setdefault(ext, [0, 0]); xe[0] += 1; xe[1] += size
        e = exts.setdefault(ext, {"n": 0, "b": 0, "a30": 0, "m30": 0, "ml": 0})
        e["n"] += 1; e["b"] += size
        e["a30"] += int(NOW - atime < 30 * DAY)
        e["m30"] += int(NOW - mt < 30 * DAY)
        e["ml"] = max(e["ml"], int(mt))
        ia, im = bucket(atime), bucket(mt)
        buckets["atime_n"][ia] += 1; buckets["atime_b"][ia] += size
        buckets["mtime_n"][im] += 1; buckets["mtime_b"][im] += size
        item = (mt, next(tiebreak), {"p": frel, "s": size, "a": int(atime), "m": int(mt)})
        if len(recent) < args.recent:
            heapq.heappush(recent, item)
        elif mt > recent[0][0]:
            heapq.heapreplace(recent, item)

    def error(rel, exc):
        meta["error_count"] += 1
        if len(meta["errors"]) < 50:
            meta["errors"].append(f"{rel}: {getattr(exc, 'strerror', None) or exc}")

    stack = [(root, ".", 0, ".")]
    while stack:
        path, rel, depth, fkey = stack.pop()
        meta["dirs"] += 1
        if meta["dirs"] % 2000 == 0:
            print(f"  {meta['dirs']:,} folders, {meta['files']:,} files...", file=sys.stderr)
        folders.setdefault(fkey, {"n": 0, "b": 0, "a": 0, "m": 0, "x": {}})
        try:
            with os.scandir(path) as it:
                entries = list(it)
        except OSError as exc:
            error(rel, exc)
            continue
        names = {e.name for e in entries}
        prefix = "" if rel == "." else rel + "/"

        if ".git" in names:
            info = git_info(path, os.path.join(path, ".git"), args.git_status)
            if info:
                info.update(path=rel, outside=False)
                git.append(info)
        if ".obsidian" in names and os.path.isdir(os.path.join(path, ".obsidian")):
            info = obsidian_info(path)
            info.update(path=rel, outside=False, exists=True, on_disk=True, registered=False, last_opened=None)
            vaults[os.path.normcase(path)] = info
        if ".vscode" in names and os.path.isdir(os.path.join(path, ".vscode")):
            try:
                files = sorted(os.listdir(os.path.join(path, ".vscode")))
            except OSError:
                files = []
            vscode.append({"path": rel, "outside": False, "kind": "folder_settings", "editor": None,
                           "files": files, "last_opened": mtime(os.path.join(path, ".vscode"))})

        for e in entries:
            child = prefix + e.name
            try:
                if e.is_symlink():
                    meta["symlinks"] += 1
                    continue
                if e.is_dir(follow_symlinks=False):
                    if e.name in NO_DESCEND:
                        continue
                    if e.name in SKIP_DIRS and not args.no_skip:
                        if len(meta["skipped"]) < 200:
                            meta["skipped"].append(child)
                        continue
                    if ext_of(e.name) in PACKAGE_EXTS:           # macOS bundles count as one file
                        size, newest = tree_size(e.path)
                        st = e.stat(follow_symlinks=False)
                        add_file(fkey, child, ext_of(e.name), size, st.st_atime, max(newest, st.st_mtime))
                        continue
                    cdepth = depth + 1
                    stack.append((e.path, child, cdepth, child if cdepth <= args.folder_depth else fkey))
                    continue
                if not e.is_file(follow_symlinks=False) or e.name in NOISE:
                    continue
                st = e.stat(follow_symlinks=False)
                if getattr(st, "st_flags", 0) & SF_DATALESS:
                    meta["dataless"] += 1
                add_file(fkey, child, ext_of(e.name), st.st_size, st.st_atime, st.st_mtime)
                if e.name.endswith(".code-workspace"):
                    vscode.append({"path": child, "outside": False, "kind": "workspace_file", "editor": None,
                                   "last_opened": None, "folders": workspace_folders(e.path, rel_of)})
            except OSError as exc:
                error(child, exc)

    for vpath, ts in obsidian_registry().items():
        key = os.path.normcase(vpath)
        if key in vaults:
            vaults[key].update(registered=True, last_opened=ts)
            continue
        rel, outside = rel_of(vpath)
        exists = os.path.isdir(os.path.join(vpath, ".obsidian"))
        info = obsidian_info(vpath) if exists else {"plugins": [], "sync": False, "git_plugin": False}
        info.update(path=rel, outside=outside, exists=exists, on_disk=False, registered=True, last_opened=ts)
        vaults[key] = info

    seen = {}
    for item in vscode_recent():
        rel, outside = rel_of(item["abs"])
        if outside and not args.include_outside:
            continue
        key = (rel, item["kind"])
        if key in seen and (seen[key]["last_opened"] or 0) >= (item["last_opened"] or 0):
            continue
        entry = {"path": rel, "outside": outside, "kind": item["kind"], "editor": item["editor"],
                 "last_opened": item["last_opened"]}
        if item["kind"] == "recent_workspace" and os.path.isfile(item["abs"]):
            entry["folders"] = workspace_folders(item["abs"], rel_of)
        seen[key] = entry
    vscode.extend(seen.values())

    spot = []
    if args.spotlight:
        if sys.platform == "darwin":
            spot = spotlight(root, args.spotlight_days, rel_of)
            meta["spotlight"] = True
        else:
            print("--spotlight is macOS only, skipped", file=sys.stderr)

    meta["buckets"] = dict(labels=BUCKET_LABELS, **buckets)
    return {"schema": SCHEMA, "meta": meta, "folders": folders, "ext": exts, "git": git,
            "obsidian": list(vaults.values()), "vscode": vscode,
            "recent": [r for _, _, r in sorted(recent, reverse=True)], "spotlight": spot}


def main():
    ap = argparse.ArgumentParser(description="Summarize a folder tree for the Documents lens dashboard.")
    ap.add_argument("root", nargs="?", default="~/Documents")
    ap.add_argument("-o", "--output", default="docscan.json")
    ap.add_argument("--git-status", action="store_true", help="run git status per repo (changed, ahead, behind)")
    ap.add_argument("--spotlight", action="store_true", help="macOS: add Spotlight last-opened dates and open counts")
    ap.add_argument("--spotlight-days", type=int, default=180)
    ap.add_argument("--folder-depth", type=int, default=10, help="deeper folders roll up into their ancestor")
    ap.add_argument("--recent", type=int, default=500, help="number of most recently modified files to keep")
    ap.add_argument("--include-outside", action="store_true", help="keep VS Code recents outside the root")
    ap.add_argument("--no-skip", action="store_true", help="also descend into node_modules, .venv and similar")
    args = ap.parse_args()
    t0 = time.time()
    data = scan(args)
    with open(args.output, "w", encoding="utf-8") as fh:
        json.dump(data, fh, separators=(",", ":"))
    m = data["meta"]
    print(f"{m['files']:,} files, {m['dirs']:,} folders, {len(data['git'])} repos, {len(data['obsidian'])} vaults, "
          f"{len(data['vscode'])} VS Code entries in {time.time() - t0:.1f}s -> {args.output}", file=sys.stderr)


if __name__ == "__main__":
    main()