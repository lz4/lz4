#!/usr/bin/env python3
# Audit of the ecosystem entries of lz4.org (ports, CLIs, decoders, users) :
# link status, whether the linked page mentions lz4, last activity of the project (repository or package registry).
# usage : audit-ecosystem.py data/ecosystem.json audit.csv
#         audit-ecosystem.py --check-local data/ecosystem.json
# Needs curl and gh (GitHub CLI, logged in). A proxy, if any, comes from the environment (https_proxy).
# 403 / 429 are often anti-bot answers : check those links in a browser.
import concurrent.futures, csv, json, os, re, subprocess, sys, tempfile, urllib.parse

ENV = os.environ
UA = "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/130.0 Safari/537.36"

check_local = "--check-local" in sys.argv[1:]
args = [a for a in sys.argv[1:] if not a.startswith("--")]
if len(args) < (1 if check_local else 2):
    sys.exit("usage: audit-ecosystem.py [--check-local] data/ecosystem.json [audit.csv]")

source_path = args[0]
repo_root = os.path.dirname(os.path.dirname(os.path.abspath(source_path))) if os.path.basename(os.path.dirname(os.path.abspath(source_path))) == "data" else os.path.dirname(os.path.abspath(source_path))
data = json.load(open(source_path, encoding="utf-8"))

entries = []
for item in data.get("interoperable", []):
    label = f"{item['lang']} ({item['name']})" if item.get("name") else item["lang"]
    entries.append(dict(section="Interoperable LZ4 ports and bindings", name=label, author=item.get("author", ""), url=item["url"], logo=""))
for item in data.get("clis", []):
    entries.append(dict(section="Compatible CLI versions", name=item["name"], author=item.get("author", ""), url=item["url"], logo=""))
for item in data.get("custom", []):
    label = f"{item['lang']} ({item['name']})" if item.get("name") else item["lang"]
    entries.append(dict(section="Custom LZ4 implementations", name=label, author=item.get("author", ""), url=item["url"], logo=""))
for item in data.get("decoders", []):
    label = f"{item['target']} {item['kind']}".strip()
    entries.append(dict(section="Compact decoders", name=label, author=item.get("author", ""), url=item["url"], logo=""))
for group in data.get("used_by", []):
    for item in group.get("entries", []):
        entries.append(dict(section=group["category"], name=item["name"], author="", url=item["url"], logo=item.get("logo", "")))

if check_local:
    missing = [e["logo"] for e in entries if e["logo"] and not os.path.exists(os.path.join(repo_root, e["logo"]))]
    print(len(entries), "entries,", len(missing), "missing logos")
    if missing:
        for m in missing: print("MISSING:", m, file=sys.stderr)
        sys.exit(1)
    sys.exit(0)

def fetch(url):
    with tempfile.NamedTemporaryFile() as body:
        r = subprocess.run(["curl", "-sS", "-L", "--max-time", "30", "--max-filesize", "20000000", "-A", UA,
                            "-o", body.name, "-w", "%{http_code} %{url_effective}", url],
                           capture_output=True, text=True, env=ENV)
        code, _, final = r.stdout.partition(" ")
        text = open(body.name, "rb").read().decode("utf-8", "replace")
        err = r.stderr.strip().splitlines()[-1] if r.returncode else ""
        return code, final, ("yes" if re.search(r"lz4", text, re.I) else "no"), err

GH_TOKEN = subprocess.run(["gh", "auth", "token"], capture_output=True, text=True, env=ENV).stdout.strip()

def gh(path):
    r = subprocess.run(["gh", "api", path], capture_output=True, text=True, env=ENV)
    if r.returncode == 0:
        return json.loads(r.stdout)
    if GH_TOKEN:
        r2 = subprocess.run(
            ["curl", "-sS", "-L", "--max-time", "20",
             "-H", "Authorization: Bearer " + GH_TOKEN,
             "-H", "Accept: application/vnd.github+json",
             "https://api.github.com/" + path],
            capture_output=True, text=True, env=ENV)
        if r2.returncode == 0 and r2.stdout.strip().startswith(("{", "[")):
            return json.loads(r2.stdout)
    return None

def activity(url):
    """last activity of the project (repository or package registry) : (date, stars, note)"""
    u = urllib.parse.urlparse(url)
    p = [x for x in u.path.split("/") if x]
    try:
        if u.netloc == "github.com" and len(p) >= 2:
            d = gh("repos/%s/%s" % (p[0], p[1]))
            if not d: return "", "", "repo not found"
            c = gh("repos/%s/commits?per_page=1" % d["full_name"])
            last = c[0]["commit"]["committer"]["date"][:10] if c else ""
            note = []
            if d["archived"]: note.append("archived")
            if d["full_name"].lower() != ("%s/%s" % (p[0], p[1])).lower(): note.append("moved to " + d["full_name"])
            return last, str(d["stargazers_count"]), " ; ".join(note)
        def getjson(api):
            r = subprocess.run(["curl", "-sS", "-L", "--max-time", "30", api], capture_output=True, text=True, env=ENV)
            return json.loads(r.stdout)
        def gettext(api):
            return subprocess.run(["curl", "-sS", "-L", "--max-time", "30", api], capture_output=True, text=True, env=ENV).stdout.strip()
        if u.netloc == "pypi.org":
            d = getjson("https://pypi.org/pypi/%s/json" % p[1])
            times = [f["upload_time"] for files in d["releases"].values() for f in files]
            return max(times)[:10], "", "pypi " + d["info"]["version"]
        if u.netloc == "metacpan.org":
            d = getjson("https://fastapi.metacpan.org/v1/release/%s" % p[1])
            return d["date"][:10], "", "cpan " + str(d["version"])
        if u.netloc == "pub.dev":
            name = p[1] if p[0] == "packages" else p[1]
            d = getjson("https://pub.dev/api/packages/%s" % name)
            return d["latest"]["published"][:10], "", "pub " + d["latest"]["version"]
        if u.netloc == "hackage.haskell.org":
            t = gettext("https://hackage.haskell.org/package/%s/upload-time" % p[1])
            return t[:10] if re.match(r"\d{4}", t) else "", "", "hackage"
        if u.netloc == "rubygems.org":
            d = getjson("https://rubygems.org/api/v1/versions/%s.json" % p[1])
            return d[0]["created_at"][:10], "", "gem " + d[0]["number"]
        if u.netloc == "code.dlang.org":
            d = getjson("https://code.dlang.org/api/packages/%s/info" % p[1])
            dates = [v.get("date", "") for v in d.get("versions", [])]
            return max(dates)[:10] if dates else "", "", "dub"
        if u.netloc == "gitlab.com":
            d = getjson("https://gitlab.com/api/v4/projects/%s" % urllib.parse.quote("/".join(p[:2]), safe=""))
            return d["last_activity_at"][:10], str(d.get("star_count", "")), "gitlab" + (" archived" if d.get("archived") else "")
        if u.netloc == "codeberg.org":
            d = getjson("https://codeberg.org/api/v1/repos/%s/%s" % (p[0], p[1]))
            return d["updated_at"][:10], str(d.get("stars_count", "")), "codeberg" + (" archived" if d.get("archived") else "")
    except Exception as e:
        return "", "", "activity error : %s" % e
    return "", "", ""

def audit(e):
    e["status"], e["final_url"], e["mentions_lz4"], e["error"] = fetch(e["url"])
    e["last_activity"], e["stars"], e["note"] = activity(e["url"])
    if e["logo"]:
        path = os.path.join(repo_root, e["logo"])
        e["logo"] = e["logo"] + ("" if os.path.exists(path) else " (missing)")
    return e

with concurrent.futures.ThreadPoolExecutor(12) as pool:
    results = list(pool.map(audit, entries))

keys = ["section", "name", "author", "url", "status", "final_url", "mentions_lz4", "last_activity", "stars", "note", "logo", "error"]
w = csv.DictWriter(open(args[1], "w", newline=""), fieldnames=keys)
w.writeheader()
for e in results: w.writerow(e)
print(len(results), "entries")
