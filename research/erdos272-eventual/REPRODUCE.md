# Reproduce

Use Lean 4.36.0 and the exact public Lake dependencies in lean-toolchain, lake-manifest.json, lakefile.toml and PUBLIC-DEPENDENCY-PINS.txt. Fetch public dependencies using normal Lake procedures, or provide an existing pinned public package directory. The exact 24 official target source files are included for source comparison; actual compilation uses the identical pinned public Mathlib checkout.

For read-only integrity check:

    python3 verify.py --audit-only

For independent full serial recheck of all 114 ordered target modules, start from a clean extraction with no objects directory and run:

    python3 verify.py --packages /path/to/.lake/packages --lean /path/to/lean

The verifier requires the exact licensed source and official pins, checks hashes, and invokes the unchanged guarded compiler with a fresh target-excluding overlay. It stops on any error or guard rejection. It does not fetch dependencies. The exact fresh execution summary is included as provenance/FRESH-RUN.log. The portable convenience verifier was not the driver used for that original replay; its audit-only mode checks the shipped bytes and receipt logs. Every module's full compiler log and raw JSON record are included unchanged.

The compiler guard requires at least 5.5 GiB available at preflight, stops on sustained low availability (<4 GiB), 2.5 GiB peak RSS or 420 s wall per module, runs one compiler process at a time, Lean memory 2300 MiB and one thread. No resource-guard changes are needed or supplied.
