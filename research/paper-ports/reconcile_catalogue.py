"""Reconcile pinned Goldbach port statements against the public task catalogue."""

import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re
import sys
from urllib.request import urlopen


PORTS = Path(__file__).resolve().parent
CATALOGUE_URL = "https://www.goldbach.tech/api/catalogue-status"


def load_manifest():
    manifest = {}

    def add(task_id, digest, batch):
        if task_id in manifest:
            raise ValueError(f"Duplicate local task ID {task_id}")
        if not re.fullmatch(r"[0-9a-f]{64}", digest):
            raise ValueError(f"Invalid statement hash for {task_id}")
        manifest[task_id] = {"statement_sha256": digest, "batch": batch}

    historical = json.loads((PORTS / "historical-task-hashes.json").read_text(encoding="utf-8"))
    for task_id, digest in historical.items():
        add(task_id, digest, "historical")
    for batch in sorted((*PORTS.glob("*-tasks.json"), *(PORTS / "submitted").glob("*.json"))):
        for task in json.loads(batch.read_text(encoding="utf-8")):
            if task["desk"] != "goldbach":
                raise ValueError(f"Task is assigned to another desk: {task['id']}")
            digest = hashlib.sha256(task["statement"].encode("utf-8")).hexdigest()
            add(task["id"], digest, batch.relative_to(PORTS).as_posix())
    return manifest


def read_catalogue(snapshot):
    if snapshot is not None:
        return json.loads(snapshot.read_text(encoding="utf-8"))
    with urlopen(CATALOGUE_URL, timeout=30) as response:
        content_type = response.headers.get_content_type()
        if content_type != "application/json":
            raise ValueError(f"Expected public catalogue JSON, received {content_type}")
        return json.load(response)


def reconcile(manifest, catalogue):
    if not isinstance(catalogue, dict) or not catalogue.get("gaps") or not catalogue.get("catalogue_revision"):
        raise ValueError("Expected the full public catalogue with its revision")
    public = {}
    ids_for_hash = defaultdict(list)
    for task in catalogue["gaps"]:
        task_id = task["id"]
        if task_id in public:
            raise ValueError(f"Duplicate public task ID {task_id}")
        public[task_id] = task
        ids_for_hash[task["statement_sha256"]].append(task_id)

    rows = []
    for task_id, expected in sorted(manifest.items()):
        task = public.get(task_id)
        digest = expected["statement_sha256"]
        matches = sorted(other_id for other_id in ids_for_hash[digest] if other_id != task_id)
        if task is None:
            result = "same_statement_other_id" if matches else "absent"
        elif task["statement_sha256"] != digest:
            result = "statement_mismatch"
        else:
            result = "exact"
        row = {
            "id": task_id,
            **expected,
            "result": result,
            "other_ids_with_same_hash": matches,
        }
        if task is not None:
            row.update(
                url=f"https://www.goldbach.tech/?lang=zh&lemma={task_id}",
                public_statement_sha256=task["statement_sha256"],
                **{key: task.get(key) for key in ("proved", "resolved", "refuted", "claims_closed")},
            )
        rows.append(row)
    return {
        "catalogue_revision": catalogue["catalogue_revision"],
        "counts": dict(sorted(Counter(row["result"] for row in rows).items())),
        "tasks": rows,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--snapshot", type=Path, help="use a previously downloaded full public catalogue JSON")
    args = parser.parse_args()
    try:
        report = reconcile(load_manifest(), read_catalogue(args.snapshot))
    except (KeyError, OSError, TypeError, ValueError) as error:
        print(f"Catalogue reconciliation unavailable: {error}", file=sys.stderr)
        return 2
    print(json.dumps(report, indent=2))
    return 0 if report["counts"].get("exact") == len(report["tasks"]) else 1


if __name__ == "__main__":
    sys.exit(main())
