"""Check the polynomial applications against Gerko's proof on Lean 4.35."""

import argparse
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
WORK = ROOT / ".lake" / "uniform"
URL = "https://github.com/agerko1729/hilbert-16-uniform.git"
REV = "b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2"
IMPORTS = {
    "Plane.GerkoStatement": "Hilbert16.ODE",
    "Plane.GerkoGermFlow": "Dulac.Flow.GermFlow",
}


def run(*args, cwd=WORK):
    subprocess.run(args, cwd=cwd, check=True)


def stage_upstream(repo):
    if repo is None:
        repo = WORK / "source"
        if not (repo / ".git").exists():
            run("git", "init", "-q", repo)
        if subprocess.run(
            ["git", "cat-file", "-e", REV], cwd=repo, stderr=subprocess.DEVNULL
        ).returncode:
            run("git", "fetch", "--depth", "1", URL, REV, cwd=repo)
    # Extract tracked sources directly from the pinned Git object. Never import
    # the comparison challenge or trust proof objects from a supplied checkout.
    archive = WORK / "proof.tar"
    run("git", "archive", "--format=tar", "-o", archive, REV,
        "Dulac", "Hilbert16", "Dulac.lean", "Hilbert16.lean", "Solution.lean",
        "lake-manifest.json", "lakefile.toml", "lean-toolchain", "scripts/Audit.lean",
        "LICENSE", "docs/FourCycles-LICENSE.txt", cwd=repo)
    run("tar", "-xf", archive)
    with (WORK / "lakefile.toml").open("a") as config:
        for name in ("Scalar", "Rates", "Plane"):
            config.write(f'\n[[lean_lib]]\nname = "{name}"\n')
        config.write('\n[[lean_lib]]\nname = "OAI"\nleanOptions = {autoImplicit = false}\n')


def stage_companion():
    # Copy the dependencies of the applications. Import the original
    # definitions and flow proof in place of the Lean 4.34 ports.
    if not (ROOT / ".lake/proofs/lean/OAI/NumberTheory/SingleFold").is_dir():
        raise SystemExit("Run ./fetch-proofs.sh first.")
    imports = re.compile(r"^import ((?:Plane|Scalar|Rates|OAI)\.[\w.]+)", re.MULTILINE)
    applications = (ROOT / "uniform" / "Applications.lean").read_text()
    targets = imports.findall(applications)
    pending = targets.copy()
    seen = set()
    while pending:
        mod = pending.pop()
        if mod in seen:
            continue
        seen.add(mod)
        rel = Path(*mod.split(".")).with_suffix(".lean")
        if mod in IMPORTS:
            code = f"import {IMPORTS[mod]}\n"
        else:
            source = ROOT / ".lake/proofs/lean" if mod.startswith("OAI.") else ROOT
            code = (source / rel).read_text()
            if mod == "OAI.NumberTheory.SingleFold.FiniteGeneration":
                # On Lean 4.35, AddGroup.FG uses the additive semigroup
                # presentation. Invoke the subgroup-closure equivalence.
                code = code.replace(
                    "exact ⟨hS.toFinset, by simpa only [Set.Finite.coe_toFinset] using htop⟩",
                    "exact AddGroup.fg_iff.mpr ⟨S, htop, hS⟩",
                )
            pending.extend(imports.findall(code))
        (WORK / rel).parent.mkdir(parents=True, exist_ok=True)
        (WORK / rel).write_text(code)
    (WORK / "Applications.lean").write_text(applications)
    return targets


def audit():
    # Each module can cost five Linux memory mappings. Exclude the two
    # optional compiler IR files from the imported upstream proof while
    # keeping all three parts of each .olean, including private declarations.
    built = WORK / ".lake/build/lib/lean"
    path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=WORK, text=True,
    ).strip()
    with TemporaryDirectory(dir=WORK) as temp:
        for folder in ("Hilbert16", "Dulac", "Solution"):
            for f in [*built.glob(f"{folder}.olean*"), *(built / folder).rglob("*.olean*")]:
                if f.suffix not in {".olean", ".private", ".server"}:
                    continue
                link = Path(temp) / f.relative_to(built)
                link.parent.mkdir(parents=True, exist_ok=True)
                link.symlink_to(f)
        for file in ("scripts/Audit.lean", "Applications.lean"):
            run("lake", "env", "env", f"LEAN_PATH={temp}{os.pathsep}{path}", "lean", file)


def verify():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="Existing Git clone with the pinned revision")
    parser.add_argument("--cached", action="store_true", help="Skip the Mathlib cache download")
    args = parser.parse_args()
    WORK.mkdir(parents=True, exist_ok=True)
    stage_upstream(args.source)
    targets = stage_companion()
    if not args.cached:
        run("lake", "exe", "cache", "get")
    run("lake", "build", "Solution", "Dulac", "Hilbert16", *targets)
    audit()


if __name__ == "__main__":
    verify()
