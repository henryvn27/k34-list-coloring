# Verify the K₃,₄ result

**Claim:** `FlexK34.Dispatch.exactHalf`, including the universal lower guarantee and the matching upper witness. `formal/trusted/Expected.lean` spells the statement independently; `formal/trusted/Compare.lean` type-checks both against the actual proof and prints its axioms.

**Recorded result:** a clean isolated ARM64 Linux build compiled all 16 proof modules with Lean 4.36.0 (compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). In a separate isolated check, Nanoda accepted the same theorem export, checking 3,177 declarations with no type errors. The sole nonfatal diagnostic was from pretty-printing. The allowed list for this result is exactly `propext`, `Classical.choice`, and `Quot.sound`; no custom axioms or `sorryAx` are allowed.

## Reproduce

Use [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0), including its same-release `leanexport` and `nanoda_bin`. The official Linux ARM64 archive used for this result has SHA-256 `35471998152191ef809418ce5bf61f8fc5f209e5e3be05b48bdc4949fdb3e726`. There are no third-party Lean imports. Run in a disposable Linux environment with no shared host folders, host credentials, or network during checking; keep the trusted inputs and toolchain read-only. Do not run arbitrary replacement Lean files on a trusted host.

From the `formal/` directory, on Linux with the pinned binaries on `PATH`:

```sh
set -eu
sha256sum -c SHA256SUMS
src="$PWD"
scratch="$(mktemp -d)"
mkdir -p "$scratch/olean"
export LEAN_PATH="$scratch/olean"
lean --version
lean -o "$LEAN_PATH/FlexK34Statement.olean" trusted/FlexK34Statement.lean
lean -o "$LEAN_PATH/Expected.olean" trusted/Expected.lean
while IFS= read -r module; do
  [ "$module" != FlexK34Statement ] || continue
  lean -o "$LEAN_PATH/$module.olean" "modules/$module.lean"
done < MODULE-ORDER.txt
lean trusted/Compare.lean
cd "$scratch"
leanexport FlexK34Dispatch -- FlexK34.Dispatch.exactHalf > exact-half.ndjson
printf '%s  exact-half.ndjson\n' b9144fe17ca607e31242f8776a38a4c0d8031cbb3ff50efc30a0438757119bd3 | sha256sum -c
nanoda_bin "$src/nanoda.json"
```

The module comparison must succeed; its axiom audit for `exactHalf` should list exactly the three names above. If using a different architecture or a rebuilt exporter, use the exact compiler and inspect and replay its export rather than treating a different byte stream as the pinned release export.

## Rejection controls

The released controls were also checked. With the same compiled sources and `LEAN_PATH`, the incorrect statement and false coloring must fail in Lean. The deliberately invented axiom fixture can elaborate, but Nanoda must reject its indirect dependency:

```sh
! lean "$src/controls/WrongStatement.lean"
! lean "$src/controls/WrongWitness.lean"
lean -o "$LEAN_PATH/ForbiddenDependency.olean" "$src/controls/ForbiddenDependency.lean"
leanexport ForbiddenDependency -- forbiddenTop > forbidden.ndjson
sed 's/exact-half.ndjson/forbidden.ndjson/' "$src/nanoda.json" > forbidden.json
! nanoda_bin forbidden.json
```

Check that these failures are respectively a type mismatch, a false edge condition, and an unpermitted dependency on `forbiddenLeaf`, not an installation failure.
