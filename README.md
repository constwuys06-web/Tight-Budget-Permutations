# Tight-Budget Permutations and a Four-Column Pairing Theorem

**Reproducibility materials.** The four-column criterion and the original
two-block result are formalized. The supplementary permutation and
algorithmic results have mathematical arguments and executable checks.

Lean builds ReflectedLine and DeletionInduction independently, then
FourColumns imports both. Run the final command below to check both
the finite comparisons and the two theorem statements.

## Running the checks


From a fresh writable extraction, run the quick test or the full test

    python -I -S -B run.py
    python -I -S -B run.py --full --lean

Tested on CPython 3.13.12 (standard library only) and the official
Lean 4.36.0 distribution, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
Install Lean separately before the formal test. The executable lean
must be on PATH. lean-toolchain specifies the same version for elan.
No Lake, Mathlib, downloads or project build cache are required.
Use run.py --full for Python alone, or python -I -S -B formal.py for Lean
alone. The driver uses a fresh temporary subdirectory of the extraction,
sets LEAN_PATH to it, compiles the three sources in dependency order
with -j1 and checks the reported names. Standard library modules are
those shipped with Lean. The formal check expects

    'TightBudget.four_columns_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'TightBudget.original' depends on axioms: [propext, Classical.choice, Quot.sound]

The token scan is a secondary check. The trust boundary includes the
kernel, standard environment, executable and host. The exact statements
and their translation into bijections are discussed in Section 4.

## Input and output

    python -I -S -B case.py check example.json witness.json
    python -I -S -B case.py make example.json new.json
    python -I -S -B case.py check example.json new.json

The input is [[X0,Y0],[X1,Y1]]. Output is two lists of [x,y] pairs.
The maker requires a new output filename. The two valid witnesses can
differ. In pairing.py, solve(columns) returns None on a valid impossible
instance. original(A,B) returns slot lists in input order. punctured(T)
returns sigma in increasing argument order. Use lists of ordinary integers.
Invalid column data are outside the theorem.

## What is tested

The quick test goes through sizes 9 (four columns) and 10 (two blocks).
The full enumeration includes all ordered valid four-column inputs through
20 with entries sorted within each column. It checks the prediction,
the constructor and an independent exact-cover recursion from check.py
(50,568 inputs, 73 failures). Every selected triple covers two individual
column positions and one sum. The recursion tries all edges for the
highest uncovered output until it succeeds or exhausts them. The theorem
is never used to prune it. Both orders, empty rows, overlap and size gap
one occur. A modified sample is rejected. Through 24 there are 10,067
positive-size two-block inputs, including 5,097 punctured conversions.
The prescribed-edge comparison through 16 gives 2,706 trials and six
failures. One separate input has total size 10,000. These tests and the
word-RAM analysis are outside the Lean development. See PROVENANCE.md.
