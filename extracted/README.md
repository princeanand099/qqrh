# QQRH · Rebuilding the RH endpoint

This source snapshot corresponds to the declaration graph for
`QQRHPrimeRootArithmetic.PartA.partAB : RiemannHypothesis`.
The original entry point is [Combined.lean](qqrh-part-a/QQRH_PartA/Combined.lean)
in module `QQRH_PartA.Combined`. The source revision is
`4548d32bd2f8ce716880247637b24e21cdf6623e` of `randogelist/attack-on-stokes`.

## Independent build

Use Lean **4.33.0** with its matching Lake, preferably on a case-sensitive
Linux or WSL filesystem. The toolchain is the only external Lean dependency.
If using elan, it may need network access to install the pinned toolchain.
All project packages, Mathlib and the supporting libraries are local to the ZIP.

Extract the whole archive into a fresh directory, keeping the sibling directories
together. For a build from source, use an environment with no prior Lake artifacts
or custom Lean search paths. Open a terminal in **`qqrh-part-a`** and run

```sh
lake --no-cache build '+QQRH_PartA.Combined:leanArts'
```

This selects the exact module and disables build-cache downloads. The archive
omits unrelated targets, including the default aggregate. Keep the included
manifests and use the explicit target above. A first build compiles all of
Mathlib and can take substantial time and disk space.

## What to check

Look for a successful exit and the output from the `#check` and
`#print axioms` commands at the end of the entry point. The earlier inspection
of compiled files reported the following for this declaration.

```text
QQRHPrimeRootArithmetic.PartA.partAB : RiemannHypothesis
[propext, Classical.choice, Quot.sound]
```

The [Mathlib definition](LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/NumberTheory/LSeries/RiemannZeta.lean)
is the proposition that a nontrivial zeta zero distinct from 1 has real part 1/2.
For a review of the proof route, see [Part A](qqrh-part-a/QQRH_PartA/main.lean)
and [CapWedge.lean](qqrh-part-a/QQRH_PartA/Spine/CapWedge.lean). The combined
theorem passes the Part B witness to Part A. Part A ignores that argument
and derives RH from cofinal slopes supplied by the project cap.
The source is unchanged so the build reproduces that specific endpoint.

## Contents and checks

[MODULES.tsv](MODULES.tsv) lists all 9,664 source modules in dependency-first
order with their relative paths. Of these, 974 are project modules and 8,690
come from the pinned Mathlib distribution and its supporting libraries.
The earlier 878-module list covered declarations tracked by the exporter.
Rebuilding whole files also requires their other imports.

All 11 Lake packages use local paths. The original configuration files,
[dependency pins](LeanCutout/NativeMathlib/Mathlib433/SOURCE_PINS.json),
15 widget inputs and applicable license notices are included.
There are no compiled Lean files or build caches in the archive.

The packaging checks covered source import reachability, package paths and
compile-time assets. A clean Lean build of this archive remains unverified.
