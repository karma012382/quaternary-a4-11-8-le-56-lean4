# A bound of 56 for quaternary codes of length 11 and distance 8

Version 1.0.0 · KΛRMA Research · MIT

Every quaternary code of length 11 and minimum Hamming distance at least 8
has at most 56 words. Partitioning a length-12 code by its first symbol and
shortening each class gives at most 224 words. The proof covers nonlinear
codes.

[Read the proof guide](MANUSCRIPT.pdf) or open the
[public statements](QuaternaryA4118/Corollary.lean).

## Reproduce from a fresh extraction

Use Python 3.12 (standard library), a POSIX shell and Lean 4.37.1.
Put the matching lean, leanchecker and leanexport executables and a
compatible nanoda_bin on PATH. These tools are prerequisites. The scripts
perform no downloads and do not use Lake or Mathlib. Run from the directory
containing this file. The checksum command uses shasum or its equivalent.

~~~sh
shasum -a 256 -c SHA256SUMS.txt
python3 verify.py
python3 build.py
sh check.sh
~~~

The checksums cover every other distributed file. The normal integer run
reports FloatOps=0 and BAD=0. Run the following negative control separately.
Eight rejected layers and exit status 1 indicate success.

~~~sh
python3 verify.py --force-fail
~~~

The build requires an absent build/ directory, compiles the import graph and
prints axiom reports. The proof tree contains 249 modules plus the public
corollary. Its only external import is Init. The inspection tool
[AxScan](tools/AxScan.lean) imports Lean separately. It follows types,
values, constructors and recursor rules from all safe project declarations.
It rejects reachable axioms, missing references and reachable unsafe project
declarations. Generated unsafe declarations outside that closure are listed
in scan.log. The scanner lists safe names with string components
in names.txt. It chooses maximal declarations in the dependency graph,
then adds roots for any uncovered recursive components. It verifies that
the resulting 354 roots reach every listed name. Passing only these roots
to leanexport keeps the argument list below the Windows command-line limit.
The exported dependency closure contains 6,661 declarations.

The script check.sh sets LEAN_PATH to the local build directory, runs the
scanner and executes the following kernel checks. The scanner writes the export roots to names.txt.roots.

~~~sh
export LEAN_PATH="$PWD/build" LEAN_NUM_THREADS=1
set -f
leanchecker --fresh QuaternaryA4118.Corollary
leanexport QuaternaryA4118.Corollary -- $(cat names.txt.roots) > proof.ndjson
leanchecker --from-export proof.ndjson
nanoda_bin tools/nanoda.json
~~~

Expect AXSCAN with 250 modules, axioms=[] and bad=0, followed by FRESH_OK,
REPLAY_OK and NANODA_OK when using check.sh. The script rejects axiom or
quotient records before replay. The nanoda configuration sets permitted_axioms
to [] and treats unpermitted axioms as errors. Plain type checking alone
can accept an axiom declaration.

## Use the theorem

~~~lean
import QuaternaryA4118.Corollary

example : AqIV.IsUB 4 11 8 56 := QuaternaryA4118.a4_11_8_le_56
example : AqIV.IsUB 4 12 8 224 := QuaternaryA4118.a4_12_8_le_224
~~~

[CodeFoundation](QuaternaryA4118/CodeFoundation.lean) defines AqIV.Word,
hd, Far, AllFar, IsCode and IsUB. Each unordered pair of list positions
must have positive distance at least the specified minimum.
[Residual](QuaternaryA4118/Residual/Main.lean) reduces the problem to
three witnesses. [TriangleWitness](QuaternaryA4118/TriangleWitness/Main.lean)
constructs them. The closure of the two exported results contains no axioms.

## Independent checks and scope

The integer program checks the source digests and selected definitions, the
three residual cases, all 455 cell profiles, the probe and sign bounds and
519 scalar profiles. The scalar relaxation allows odd gains and losses.
Its maximum total gain is 18 against a required 20. Increasing the load
budget by one admits a uniform even profile of width five.
The program checks consequences of the reductions. The Lean proof establishes
the reductions themselves.

[Brouwer's table](https://aeb.win.tue.nl/codes/quaternary-1.html) lists
48–60 and 145–240, with upper bounds 60 and 240 from
[Polak](https://arxiv.org/abs/1606.05144v2)
(Proposition 2.4 and Corollary 2.5 of arXiv:1606.05144v2). For $A_4(12,8)$, an unrefereed
[Zenodo deposit by Vander Galien](https://doi.org/10.5281/zenodo.25164848)
(v1.1, 13 December 2026, retained through v1.8) reports $A_4(12,8)\le 235$.
The shortening corollary improves this to 224. The resulting interval is
$145\le A_4(12,8)\le 224$. Whether either 56 or 224 is attainable remains open.

To regenerate the five-page guide, run pdflatex twice on MANUSCRIPT.tex
with the Latin Modern, AMS, geometry, xcolor, url and hyperref packages.
Then run `python3 tools/pdf_ascii.py` once in the same directory to wrap
the compressed PDF streams in ASCIIHex for byte-oriented text searches.
The PDF omits timestamps and the trailer identifier.

## AI assistance

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, Lean 4 formalization, exact-integer verification, and drafting. KΛRMA Research directed the research, set the verification standards, reviewed all results, and takes full responsibility for the content.
