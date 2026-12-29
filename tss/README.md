[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# Standard trio sequences and extended Buchholz's ψ

[GoogologyTSS.lean](GoogologyTSS.lean) imports the [correspondence theorem from koteitan/trio](https://github.com/koteitan/trio/blob/7f7e7a24b4e8e1608a03181989e2e0428237d52e/ebp2bms/lean/Inverse/Correspondence.lean).
`toTrio` sends countable standard terms to standard trio sequences below SRO.
Its inverse `toPsi` sends the empty matrix to zero.
Expansion also terminates from SRO itself (`wf_with_sro`), which lies outside the bijection.

## Usage

The upstream proof imports this repository's `Googology.Goals.TrioReach`.
A separate Lake project imports both libraries to avoid a dependency cycle.
Run these commands from the repository root. The first build includes the upstream proofs and can take a long time.

```sh
leanman build -C tss
leanman check -C tss tss/TSSCheck.lean > tss/audit.txt
python3 scripts/check_readme.py --root tss --audit tss/audit.txt
```

In a Lean file under `tss/` use the following imports.

```lean
import GoogologyTSS
open Googology.TSS Ytosk.Inverse.Witness

#eval (toTrio low).1              -- [(0, 0, 0), (1, 0, 0)]
#eval (toPsi highM).1 == high.1   -- true
#check equivalence
#check matrix_rank
#check terminates
```

The [Python converter](../python/trans/README.md) uses the same revision of `trio` with a different search algorithm.

```sh
python/trans/trans --from exb --to tss 'p0(W_w)'
python/trans/trans --from tss --to exb '(0,0,0)(1,1,1)'
```

## [Checked goals](TSSCheck.lean)

| notation | expansion defined | well-foundedness | well-foundedness (non-standard) |
|---|:-:|:-:|:-:|
| standard BM4 trio sequences below SRO | ✅ | ✅ | |

`evaluation` takes the ordinal value of the term returned by `toPsi`.
Its image is the ordinals below `ψ₀(Λ)`. Matrices are ordered lexicographically.

| notation | defined | injective | surjective | decreases on expansion | cofinal | equals the rank | order-preserving |
|---|:-:|:-:|:-:|:-:|:-:|:-:|:-:|
| standard BM4 trio sequences below SRO | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |

The marks in order are definition, one-step preservation, commutation with expansion, injectivity, surjectivity, cofinality and rank preservation. Every ❌ here is a refutation.

| from \\ to | extended Buchholz's ψ | standard BM4 trio sequences below SRO |
|---|:-:|:-:|
| extended Buchholz's ψ | — | ✅❌❌✅✅✅✅ |
| standard BM4 trio sequences below SRO | ✅❌❌✅✅✅✅ | — |

Both maps preserve and reflect reachability in one or more steps (`reach`, `reverse_reach`).
For example, `p0(W_w)[0] = w` takes at least two steps on matrices.
In reverse, zero copies send `(0,0,0)(1,1,1)` to the empty matrix, but no single step sends `p0(W_w)` to zero.

## Relation to the earlier map

`toAll` embeds the output of `toTrio` into all three-row matrices.
On the domain of the [earlier map](../Googology/Goals/TrioReach.lean) `exbToTrio`, agreement with `toAll` and rank equality both hold exactly for indices `0 < a < e0` (`agrees_iff`, `rank_iff`).
At index zero, the earlier map sends `w` to the empty matrix and `toTrio` sends it to `(0,0,0)(1,0,0)`.
