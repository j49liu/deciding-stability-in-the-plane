"""Check the polynomial and analytic applications against Gerko's proof on Lean 4.35."""

import argparse
from graphlib import TopologicalSorter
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
LEAN_IMPORT = re.compile(
    r"^[ \t]*(?:(?:public|meta|private)[ \t]+)*import[ \t]+(?:all[ \t]+)?([\w.]+)",
    re.MULTILINE,
)
COMPANION = ("Plane.", "Scalar.", "Rates.", "OAI.")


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


def module_path(mod):
    return Path(*mod.split(".")).with_suffix(".lean")


def uniform_plan():
    source = ROOT / "uniform"
    imports = {
        ".".join(file.relative_to(source).with_suffix("").parts): LEAN_IMPORT.findall(file.read_text())
        for file in sorted(source.rglob("*.lean"))
    }
    if "Applications" not in imports:
        raise SystemExit("Missing uniform/Applications.lean")
    order = list(TopologicalSorter({
        mod: [dep for dep in deps if dep in imports] for mod, deps in imports.items()
    }).static_order())
    targets = sorted({dep for mod in order for dep in imports[mod] if dep.startswith(COMPANION)})
    return order, targets


def stage_companion(order, targets):
    # Copy the dependencies of the applications. Import the original
    # definitions and flow proof in place of the Lean 4.34 ports.
    if not (ROOT / ".lake/proofs/lean/OAI/NumberTheory/SingleFold").is_dir():
        raise SystemExit("Run ./fetch-proofs.sh first.")
    pending = targets.copy()
    seen = set()
    while pending:
        mod = pending.pop()
        if mod in seen:
            continue
        seen.add(mod)
        rel = module_path(mod)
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
            pending.extend(dep for dep in LEAN_IMPORT.findall(code) if dep.startswith(COMPANION))
        (WORK / rel).parent.mkdir(parents=True, exist_ok=True)
        (WORK / rel).write_text(code)
    for mod in order:
        rel = module_path(mod)
        (WORK / rel).parent.mkdir(parents=True, exist_ok=True)
        (WORK / rel).write_text((ROOT / "uniform" / rel).read_text())


def audit_script(order):
    # A non-module Lean file loads private declarations. Reimporting the
    # applications here includes their own declarations in moduleData.
    imports = "".join(f"import {mod}\n" for mod in order)
    names = ", ".join(f"`{mod}" for mod in order)
    return imports + f"""
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  if env.header.moduleNames.contains `Challenge then
    throwError "The challenge must not be imported"
  let applications := #[{names}]
  for mod in applications do
    unless env.header.moduleNames.contains mod do
      throwError "Missing application module {{mod}}"
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless applications.contains mod || (`Plane).isPrefixOf mod || (`Scalar).isPrefixOf mod ||
        (`Rates).isPrefixOf mod || (`OAI).isPrefixOf mod do continue
    modules := modules + 1
    for name in data.constNames do
      unless (env.find? name).isSome do
        throwError "Missing declaration {{name}} from {{mod}}"
      for dep in ← collectAxioms name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "Unexpected axiom {{dep}} in {{name}} from {{mod}}"
      declarations := declarations + 1
  logInfo m!"Checked {{declarations}} declarations in {{modules}} application and companion modules"
"""


def audit(order):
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
        lean = ("lake", "env", "env", f"LEAN_PATH={temp}{os.pathsep}{path}", "lean")
        run(*lean, "scripts/Audit.lean")
        for mod in order:
            rel = module_path(mod)
            output = built / rel.with_suffix(".olean")
            output.parent.mkdir(parents=True, exist_ok=True)
            run(*lean, "-o", output, rel)
        script = Path("scripts/UniformAudit.lean")
        (WORK / script).write_text(audit_script(order))
        run(*lean, script)


def verify():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="Existing Git clone with the pinned revision")
    parser.add_argument("--cached", action="store_true", help="Skip the Mathlib cache download")
    args = parser.parse_args()
    WORK.mkdir(parents=True, exist_ok=True)
    stage_upstream(args.source)
    order, targets = uniform_plan()
    stage_companion(order, targets)
    if not args.cached:
        run("lake", "exe", "cache", "get")
    run("lake", "build", "Solution", "Dulac", "Hilbert16", *targets)
    audit(order)


if __name__ == "__main__":
    verify()
