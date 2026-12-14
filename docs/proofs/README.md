# Verification reports

The README heatmap counts functions whose `equal` checks passed on each supported ISA. The [manifest](manifest.json) identifies the checked revision and records SHA-256 hashes of the inputs, reports, and build products. Each ISA has a proof report and an artifact report. The latter lists the image digest, variant count, targets, and any additional linked checks for each registered function.

These results cover the registered core statements under their declared loading, memory, and environment assumptions. They do not establish whole-program verification, native execution on every OS, or coverage of accelerated implementations outside the registered images. For example, the scalar RISC-V checks use the Sail RAM window, and SHA claims are limited to the implementations covered by the registered bridges.

## Refreshing the reports

From a clean checkout, prepare the pinned dependencies and build the target archives, applications, and runners for both presets. Keep the native products and source inputs unchanged between verification and publication. Use a fresh `build/verification` directory to avoid mixing reports from different builds.

```sh
python3 -I tests/runner/check_proofs.py check base x86_64 arm64 riscv64 &&
python3 -I tests/runner/proof_snapshot.py &&
python3 -I tests/runner/tick_tables.py --proofs-only &&
python3 -I tests/runner/heatmap.py
```

The proof-only refresh preserves the existing vector cells. The CI results job refreshes those cells from its own test results. When the job has no local proof reports, it uses this snapshot only if the checked sources, requirements, proof registrations, and report hashes still match. A changed input invalidates the snapshot. The digest detects changes and relies on review of the committed evidence for provenance.
