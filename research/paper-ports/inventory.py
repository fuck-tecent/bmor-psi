"""Index named theorem and lemma candidates in the pinned upstream Git trees."""
import argparse
import json
import re
import subprocess
from pathlib import Path

DECLARATION = re.compile(
    r"^\s*(?:@\[[^\n]*?\]\s*)?(?:public\s+|protected\s+)*"
    r"(theorem|lemma)\s+(芦[^禄]+禄|[^\s(:{\[]+)"
)
NONCODE = re.compile(r'/\-|-\/|--|"(?:\\.|[^"\\])*"')
BLOCK = re.compile(r"/\-|-\/")


def strip_comments(line, depth):
    """Keep line numbering while removing Lean line and nested block comments."""
    pieces = []
    cursor = 0
    while match := (BLOCK if depth else NONCODE).search(line, cursor):
        if depth == 0:
            pieces.append(line[cursor:match.start()])
        token = match.group()
        if token == "/-":
            if depth == 0:
                pieces.append(" ")
            depth += 1
        elif depth:
            depth -= 1
        elif token == "--":
            return "".join(pieces), depth
        else:
            pieces.append(token)
        cursor = match.end()
    if depth == 0:
        pieces.append(line[cursor:])
    return "".join(pieces), depth


def read_tree(checkout, spec):
    command = ["git", "-C", str(checkout)]
    tree = subprocess.check_output(
        command + ["ls-tree", "-rz", spec["revision"], "--", *spec["paths"]]
    )
    files = []
    for entry in tree.split(b"\0"):
        if not entry:
            continue
        header, raw_path = entry.split(b"\t", 1)
        _, kind, oid = header.split()
        path = raw_path.decode()
        if kind == b"blob" and path.endswith(".lean"):
            files.append((path, oid))
    return command, files


def declarations(command, files):
    with subprocess.Popen(command + ["cat-file", "--batch"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as git:
        for path, oid in files:
            git.stdin.write(oid + b"\n")
            git.stdin.flush()
            header = git.stdout.readline().split()
            if len(header) != 3 or header[1] != b"blob":
                raise RuntimeError(f"Could not read {path}")
            content = git.stdout.read(int(header[2]))
            if git.stdout.read(1) != b"\n":
                raise RuntimeError(f"Truncated Git response for {path}")
            depth = 0
            for number, line in enumerate(content.decode("utf-8-sig").splitlines(), 1):
                code, depth = strip_comments(line, depth)
                match = DECLARATION.match(code)
                if match:
                    yield path, number, *match.groups()
        git.stdin.close()
        if git.wait() != 0:
            raise RuntimeError("git cat-file failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout_root", type=Path)
    parser.add_argument("out_dir", type=Path)
    args = parser.parse_args()
    upstreams = json.loads(Path(__file__).with_name("upstreams.json").read_text(encoding="utf-8"))
    args.out_dir.mkdir(parents=True, exist_ok=True)
    summary = []
    for spec in upstreams:
        key = spec["checkout"]
        command, files = read_tree(args.checkout_root / key, spec)
        if not files:
            raise RuntimeError(f"No pinned Lean files found for {key}")
        count = 0
        with (args.out_dir / f"{key}.tsv").open("w", encoding="utf-8", newline="\n") as out:
            out.write("path\tline\tkind\tdeclaration\n")
            for path, line, kind, name in declarations(command, files):
                out.write(f"{path}\t{line}\t{kind}\t{name}\n")
                count += 1
        summary.append({"source": key, "lean_files": len(files), "declaration_candidates": count})
    (args.out_dir / "summary.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
