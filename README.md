[English](README.md) | [Japanese](README-ja.md)

# googology-lean

A Lean 4 library for googology: expansion systems, ordinal notation systems,
and the translations between them.

For googological notations such as BMS, DBMS and the Y sequence, the main
question is whether repeated expansion always stops after finitely many steps
(well-foundedness). This library provides a common framework for proving it;
each notation only needs to define and prove the parts specific to it.

Links to the formal proofs by koteitan and Phyrion are in [portal/](portal/README.md).

## What it proves

Every notation gets the same goals. They are defined exactly in chapter 1 of [spec.md](spec.md).

The [audit of the three tables](tss/ReadmeAudit.lean) covers 149 entries. There are 138 proofs and 11 refutations, all of the latter concerning translations between notations. Blank cells are outside this count.

| notation | expansion defined | well-foundedness | well-foundedness (non-standard) |
|---|:-:|:-:|:-:|
| BMS | ✅ | ✅ | ✅ |
| DBMS | ✅ | ✅ | ✅ |
| Y sequence | ✅ | ✅ | ✅ |
| ω-Y (official) | ✅ | ✅ | ✅ |
| extended Buchholz's ψ | ✅ | ✅ |  |
| SSOSS (below (0,0,2)) | ✅ | ✅ |  |

[Standard trio sequences (TSS)](tss/README.md) terminate even when expansion starts at the endpoint SRO.
The rule allows zero copies and halts at the empty matrix. SRO itself lies outside the bijection below.

- expansion defined: the expansion is a Lean function that runs.
- well-foundedness: the expansion relation on the standard forms has no infinite descending chain. It is equivalent to termination — every expansion sequence ends — and that is proved too.
- well-foundedness (non-standard): the same holds on all states, standard or not.
- For the Y sequence, "all states" means every legal sequence: its entries are positive and, if it is not empty, its first entry is `1`. The proof is ported from [koteitan/1y-wo-por](https://github.com/koteitan/1y-wo-por) and [koteitan/1y-expand-equiv](https://github.com/koteitan/1y-expand-equiv); see [Notation/Y](Googology/Notation/Y/README.md).
- ω-Y (official) is the ω-Y sequence with the expansion of its official program, `expand` of [Naruyoko/StudyAndExpandSequence](https://github.com/Naruyoko/StudyAndExpandSequence). For it, "all states" means every list of natural numbers, with no condition. The Lean rule reports an error where a step it expects cannot be carried out, and the step then gives `()`; no error occurs on the 474 expansions checked against the program, but that none occurs on a standard form is not proved. The proof is ported from [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por); see [Notation/OmegaY](Googology/Notation/OmegaY/README.md).
- SSOSS (below (0,0,2)) is Kanrokoti's strong second-order searching sequence (強2階探索数列, [rev 76153](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0:Kanrokoti/%E5%BC%B72%E9%9A%8E%E6%8E%A2%E7%B4%A2%E8%A1%A8%E8%A8%98?oldid=76153); English version: [Strong second-order searching notation](https://googology.fandom.com/wiki/User_blog:Kanrokoti/Strong_second-order_searching_notation)) on its standard forms below `(0,0,2)`: the sequences reached from the generators `(0,0,1,...,1)` by expansion. The step `a[k]` uses `k+1` copies of the bad part, and a final `0` is dropped. Only this fragment is covered; the notation as a whole is not. The proof is ported from [koteitan/ssosn](https://github.com/koteitan/ssosn); see [Notation/SSOSS](Googology/Notation/SSOSS/README.md).

### Translations into the ordinals

A map sending each state to the ordinal it names.

- state: one object of the notation, the thing that is expanded. A matrix for BMS and DBMS, a sequence for the Y sequence and ω-Y, a term for extended Buchholz's ψ.
- state order: the order on the states that the notation defines itself, without the map to the ordinals. The lexicographic order of sequences for primitive sequences and one-row DBMS, the lexicographic order of [koteitan/pss-proof](https://github.com/koteitan/pss-proof) for pair sequences, the blockwise lexicographic order for two-row DBMS, and the order on terms for extended Buchholz's ψ.

| notation | defined | injective | surjective | decreases on expansion | cofinal | equals the rank | order-preserving |
|---|:-:|:-:|:-:|:-:|:-:|:-:|:-:|
| BMS with at most 2 rows | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |
| 3-row BMS below `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0)` | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |
| BMS with 3 rows or more | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |
| one-row DBMS | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |
| DBMS with 2 rows | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |
| DBMS with 3 rows or more | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |
| Y sequence | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |
| ω-Y | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |
| extended Buchholz's ψ | ✅ | ✅ | ✅(*1) | ✅ | ✅ | ✅ | ✅ |
| SSOSS (below (0,0,2)) | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |

The boundary matrix in the table is SRO. All seven properties hold for [standard trio sequences (TSS)](tss/README.md) below SRO.
The value of a matrix `M` is `val (toPsi M)`, its expansion rank. Lexicographic order agrees with the order of values,
and the image consists of all ordinals below `ψ₀(Λ)`. Expansion also terminates from SRO itself. The [arbitrary-height proof](Googology/Trans/DBMS/BMS/MatrixOrders.lean) covers all standard BMS and DBMS matrices, including BMS at and above SRO. In both systems the lexicographic order of column lists agrees with the order of expansion ranks.

- For $`r`$-row BMS, append a zero row and take the order type of the standard matrices preceding the result. The image consists of all ordinals below the position of the two-column generator of height $`r+1`$, whose first column is zero and whose second column consists of ones.
- In DBMS each block starts with a zero column. Remove it and subtract one from the first entry of every remaining column to obtain the content. Let $`C_r`$ be the lexicographic order type of possible contents. If the contents occupy positions $`a_0,\ldots,a_{k-1}`$, the value is $`\omega^{a_0}+\cdots+\omega^{a_{k-1}}`$, with empty sum zero. The image consists of all ordinals below $`\omega^{C_r}`$.

These evaluations use order types. The three-row BMS and DBMS bounds agree. Computing ψ terms at and above SRO remains a separate problem.

For the [Y sequence](Googology/Goals/SequenceOrders.lean), the value is the order type of the standard sequences lexicographically below the input. The image consists of all ordinals below the supremum of the values of the seeds $`(1,n+1)`$. A standard sequence is smaller than another exactly when one or more expansions of the latter reach it.

Each [ω-Y expansion](Googology/Notation/OmegaY/Order.lean) of a nonempty word strictly decreases the ordinary lexicographic order on lists of natural numbers. Among standard words, being smaller is equivalent to being reachable by one or more expansions. The [ordinal value](Googology/Goals/OmegaY.lean) is the order type of the preceding standard words. The image consists of all ordinals below the supremum of the values of the seeds $`(1,n+2)`$.

- defined: the map is defined in Lean. For primitive sequences and one-row DBMS it reads the state as an extended Buchholz term and takes its value. For pair sequences it sends the state to a Buchholz term by the `Trans` of [koteitan/pss-proof](https://github.com/koteitan/pss-proof), maps that to an extended Buchholz term, and takes `1 + val` (0 for the empty sequence). For two-row DBMS, a standard form splits into blocks that start with `(0,0)`; the rest of each block is read as a pair sequence `M_i`, and the value is `ω^o(M_0) + ω^o(M_1) + ...`, where `o` is the ordinal of a pair sequence. For extended Buchholz's ψ it is the value of the term. For SSOSS below `(0,0,2)` it is the map `o` of [koteitan/ssosn](https://github.com/koteitan/ssosn): it parses the sequence after its leading `(0,0)` as a tree and takes the tree's ordinal.
- injective: distinct standard forms go to distinct ordinals. For BMS and DBMS a standard form is its matrix, so two states are compared as matrices, by their entries.
- surjective: the image is known exactly — the ordinals below `ε₀` for primitive sequences and one-row DBMS, the ordinals below `ψ_0(Ω_ω)` for pair sequences and two-row DBMS, the ordinals below `ψ_0(Λ)` for extended Buchholz's ψ (*1).
- The [Python converter](python/trans/README.md) also offers a conjectural value for standard SSOSS sequences in `(0,0,2) ≤ s < (0,0,2,1,0,2,1,1)` with `--candidate`. The table covers the proved fragment only.
- Below (0,0,2), the SSOSS value map is an order isomorphism from the standard sequences in lexicographic order onto the ordinals below $`\varepsilon_0`$.
- (*1) The states of extended Buchholz's ψ are the standard terms below `Ω`, so the image is not all of `C_0(Λ)` but its part below `Ω`, that is, the ordinals below `ψ_0(Λ)`.
- decreases on expansion: one expansion step makes the value strictly smaller.
- cofinal: one expansion step reaches every ordinal below the value: if `x < o(a)`, some state `a'` obtained from `a` by one step has `x <= o(a')`. With "decreases on expansion" it gives "equals the rank" (`Eval.Cofinal.rank_eq` in `Googology/Cofinal.lean`).
- equals the rank: the value is the rank of the expansion (how far expansion can descend). Only one map can do this.
- order-preserving: the order on the states matches the order on the ordinals.

#### How the properties relate

```mermaid
flowchart LR
  dec[decreases on expansion]
  cof[cofinal]
  rank[equals the rank]
  ord[order-preserving]
  inj[injective]
  sur[surjective]
  wf[well-foundedness]
  tri[state order trichotomous]
  wo[state order a well-order]
  fs[cofinal fundamental sequences]
  and1((and))
  and2((and))
  and3((and))
  and4((and))
  dec --> and1
  cof --> and1
  and1 -->|Eval.Cofinal.rank_eq| rank
  dec -->|Eval.wf| wf
  ord --> and2
  tri --> and2
  and2 -->|injective_of_iff| inj
  ord --> and3
  inj --> and3
  and3 -->|isWellOrder_of_iff| wo
  sur -.-> and4
  ord -.-> and4
  fs -.-> and4
  and4 -.->|primEval_cofinal and others| cof
```

- When every arrow into an "and" holds, the arrow out of it holds. An arrow's label is its theorem.
- Conversely, a map that equals the rank decreases on expansion (`IsWellFounded.rank_lt_of_rel` in mathlib) and is cofinal (`Eval.cofinal_of_rank_eq`). So "equals the rank" is equivalent to "decreases on expansion and cofinal". The diagram leaves out these backward arrows.
- Solid arrows are general theorems that any notation can use (`Googology/Cofinal.lean`, `Googology/Core/Morphism.lean`, `Trans/BMS/ExBuchholz/PSS/Rank.lean`, mathlib).
- Dashed arrows are how cofinality was proved for primitive and pair sequences (`primEval_cofinal`, `pairOrdEval_cofinal`): an ordinal below the value is the value of a state by surjectivity, that state is below the original one by order preservation, and the notation's cofinal fundamental sequences put it under one expansion step. This is not one general theorem.
- Well-foundedness is a property of the notation (the first table). A trichotomous or well-ordered state order, and cofinal fundamental sequences, are properties that are not columns of the tables.

### Translations between notations

#### Standard TSS and extended Buchholz's ψ (v0.6.190)

[The two maps](tss/GoogologyTSS.lean) give a bijection between standard trio sequences below SRO and countable standard terms of extended Buchholz's ψ.
See [the proofs and audit](tss/README.md) for both directions.

| Translation | Lean map | Example |
|---|---|---|
| ψ → standard TSS | `toTrio` | `p0(W_w)` → `(0,0,0)(1,1,1)` |
| standard TSS → ψ | `toPsi` | `(0,0,0)(1,1,1)` → `p0(W_w)` |

Both round trips recover the input. Both maps preserve order, cofinality, rank and reachability in one or more steps.
One-step preservation and commutation with expansion fail in both directions.
For example, `p0(W_w)[0] = w` takes at least two steps on matrices.
Conversely, zero copies send `(0,0,0)(1,1,1)` to the empty matrix, but no single step sends `p0(W_w)` to zero.

#### Translations in the main library

The trio entry below covers the [earlier partial map](Googology/Goals/TrioReach.lean) `exbToTrio` on terms `ψ_0(Ω_α)` with `α < ε₀`.
For `0 < α < ε₀` it gives the same matrix for `ψ_0(Ω_α)` as the new map.
At index zero the earlier map sends `w` to the empty matrix and `toTrio` sends it to `(0,0,0)(1,0,0)`.

| from \\ to | primitive sequences | pair sequences | trio sequences | BMS, `r` rows | BMS, `r+1` rows | one-row DBMS | DBMS, `r` rows | DBMS, `r+1` rows | extended Buchholz's ψ |
|---|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|
| primitive sequences | — | ✅✅✅✅❌✅✅ |  |  |  |  |  |  | ✅✅✅✅✅✅✅ |
| pair sequences |  | — |  |  |  |  |  |  | ✅❌❌✅✅✅✅(*2) |
| trio sequences |  |  | — |  |  |  |  |  |  |
| BMS, `r` rows |  |  |  | — | ✅✅✅✅❌✅✅(*4) |  |  |  |  |
| BMS, `r+1` rows |  |  |  |  | — |  |  |  |  |
| one-row DBMS | ✅✅✅✅✅✅✅ |  |  |  |  | — |  |  |  |
| DBMS, `r` rows |  |  |  | ✅✅✅✅❌✅✅ |  |  | — | ✅✅✅✅❌✅✅(*3) |  |
| DBMS, `r+1` rows |  |  |  |  |  |  |  | — |  |
| extended Buchholz's ψ |  |  | ✅❌❌✅❌❌❌ |  |  |  |  |  | — |

- Rows are the source, columns the target. An empty cell is a pair with no translation defined yet.
- The seven marks of a cell are, from left to right: defined, preserves expansion, commutes with expansion, injective, surjective, cofinal, preserves the rank. ✅ means proved. Every ❌ in this table has a refutation.
- BMS `r` rows → BMS `r+1` rows is one map for every `r`. The target of DBMS `r` rows → BMS `r` rows is all arrays, not only standard forms.
- defined: the map is defined in Lean. Primitive sequences go to the standard forms below `ψ_0(Ω)`, pair sequences to those below `ψ_0(Ω_ω)`. Primitive sequences → pair sequences, BMS `r` rows → `r+1` rows and DBMS `r` rows → `r+1` rows put a row of zeros underneath. The earlier partial map `exbToTrio` transcribes the map of [koteitan/trio](https://github.com/koteitan/trio). For `α < ε₀` it is proved that the image is a standard form of three-row BMS (`trioMatrix_std`) and that the map preserves and reflects the order (`omegaIndexMatrix_lt_iff`). Rules 1–10 for `ε₀ ≤ α < Λ` are transcribed (`TrioRules.lean`) and checked against the published table. For terms whose subscripts are `0` or `1` (all below `ψ_0(Ω_2)`) and whose depth is at most 200, rules 1–10 give standard forms and preserve and reflect the order (`TrioTreeRules.lean`).
- (*2) Pair sequences → extended Buchholz's ψ does not preserve expansion and does not commute with it (refuted). The generator `(0,0)(1,1)` expands with `[0]` to `(0,0)`; they go to `ψ_0(Ω_1)` and `1`, and no term of the fundamental sequence of `ψ_0(Ω_1)` is `1` (`Trans/BMS/ExBuchholz/PSS/Expansion.lean`). But one step goes to one or more steps on the ψ side, and "reached in one or more steps" is preserved and reflected by the map (`pairToExb_transGen_iff`, `Trans/BMS/ExBuchholz/PSS/Steps.lean`). Example: `(0,0)(1,1)[0]` goes to `ψ_0(Ω_1) →[0] ω →[1] 1`. The number of ψ steps has no bound: `(0,0)...(p,p)(p+1,p)[0]` takes exactly `p+1` steps (`pairToExb_steps_unbounded`, `pairToExb_min_steps`).
- (*3) DBMS `r` rows → DBMS `r+1` rows is not surjective (refuted): every image has a bottom row of zeros, but the generator `(0,0)(1,0)(2,1)` does not (`dbmsToSucc_not_surjective`).
- (*4) BMS `r` rows → BMS `r+1` rows is not surjective (refuted): every image has a bottom row of zeros, but the generator `(0,0)(1,1)` does not (`bmsToSucc_not_surjective`).
- Two more maps fail to be onto. Primitive sequences acquire a zero second coordinate, so they miss (0,0)(1,1). Every nonempty standard DBMS matrix starts with a zero column, so the inclusion into all arrays misses the one-entry matrix (1).
- preserves expansion: one expansion step goes to one expansion step in the target.
- commutes with expansion: bracket numbers included, expanding and then translating gives the same as translating and then expanding.
- injective, surjective: relative to the stated target of each map. Primitive sequences → extended Buchholz's ψ is both, so the two systems are one system written two ways. One-row DBMS → primitive sequences is both too: the standard one-row DBMS matrices are the primitive sequences.
- cofinal: every state obtained from `F(a)` by one step of the target is reached, in zero or more steps, from the image `F(b)` of some state `b` obtained from `a` by one step. With preserving expansion (as one or more steps) it gives preserving the rank (`Rewrite.rank_map_of_cofinal` in `Googology/Cofinal.lean`).
- preserves the rank: the rank is the same before and after the translation.
- The full list of theorems, including the intermediate lemmas, is in [results.md](results.md).


## Using it

Add it to your `lakefile.toml`:

```toml
[[require]]
name = "googology"
git = "https://github.com/koteitan/googology-lean"
```

Then, for instance:

```lean
import Googology

open Googology Notation.BMS

-- Bashicu matrices with five rows terminate.
example : (bms 5).Terminates := bms_terminates 5
```

### Convert between TSS and ψ in Python

In [trans](python/trans/README.md), `tss` selects the standard TSS bijection. The name `trio` remains an alias for `bms3`.
Run these commands from the repository root.

```sh
(cd tss && lake env true)  # Fetch dependencies once
python/trans/trans --from exb --to tss 'p0(W_w)'           # (0,0,0)(1,1,1)
python/trans/trans --from tss --to exb '(0,0,0)(1,1,1)'   # p0(W_w)
```

If you already have a checkout of `koteitan/trio`, set `TRIO_ROOT` to its root and skip the first command.
The Python search differs from the Lean search. The formal proofs of correctness and termination cover the Lean implementation.

## The idea

An expansion system packages the state type itself as a field, so systems with
different state types share one proposition:

```lean
structure Rewrite where
  State  : Type
  step   : State → Nat → State
  halted : State → Prop
```

It is a `structure` and not a `class` on purpose: one state type carries
several expansion rules — BMS has BM4, 3.3, 2, 1.1 — and a class keyed on the
state type could hold only one of them.

### Proved once, for every system

| name | statement |
|---|---|
| `Rewrite.terminates_of_wf` | well-foundedness implies termination |
| `Rewrite.wf_of_measure` | a measure into any well-founded order implies well-foundedness |
| `Rewrite.terminates_of_measure` | a measure implies termination |
| `Rewrite.Std.of_terminates` | termination on all states implies it on standard forms |
| `OrdHom.wf` | a strictly monotone map transfers well-foundedness |
| `OrdHom.injective` | trichotomy plus irreflexivity gives injectivity |
| `Sim.wf`, `Sim.terminates` | a simulation transfers well-foundedness and termination |
| `Sim.terminates_transfer` | termination transfers backwards along a simulation |
| `StepHom.toSim` | commuting with expansion yields a simulation |
| `Equiv.wf_iff`, `Equiv.terminates_iff` | mutually inverse translations make both equivalent |
| `Eval.terminates` | an evaluation into a well-founded order gives termination |
| `Eval.compOrd` | an evaluation composed with an order-preserving map is an evaluation |
| `Eval.ofSim` | a simulation pulls an evaluation back to the source |
| `Rewrite.rankEval` | a well-founded system carries an ordinal measure of its own |

The last three are the spine: a translation plus a target evaluation gives
termination of the source, in one line.

```lean
example (trans : Sim Src Tgt) (o : Eval Tgt ltO) (hO : WellFounded ltO) :
    Src.Terminates :=
  (Eval.ofSim trans o).terminates hO
```

## Adding a system

Give the three fields of `Rewrite`, and then, to prove termination, a measure:
a map into any type carrying a well-founded relation — `Nat`, an ordinal, a
term system of your own — that strictly decreases on every step. Everything
else is a theorem you inherit.

If your system already has a termination proof elsewhere, joining takes a few
lines; `Notation/BMS` is the worked example.

## What is in here

```
Googology/
  Core/            expansion systems, standard forms, translations
  Rank.lean        every well-founded system carries an ordinal measure
  Notation/        the systems themselves
    BMS/             Bashicu matrices, any number of rows
    ExBuchholz/      extended Buchholz's ψ
    DBMS/            BMS with other generators
    Y/               the Y sequence, and the ported proof of its termination
    OmegaY/          the official ω-Y sequence, and the ported proof of its termination
    SSOSS/           SSOSS below (0,0,2), and the ported proof that its value is the rank
  Trans/           translations between two systems
tss/               both translations between standard trio sequences and extended Buchholz's ψ, with checks
python/
  trans/           command-line conversions between notations, including TSS
```

Each directory has its own README. The Python tools are in [python](python/README.md).

## Build

```sh
lake build
```

Build the [TSS proofs](tss/README.md) separately with `(cd tss && lake build)`.
The [ebp2bms proof in koteitan/trio](https://github.com/koteitan/trio/tree/main/ebp2bms) uses theorems from the main library,
so the Lake project in `tss/` imports both. Use `import GoogologyTSS` there to access both maps.

The main library uses Lean 4 v4.30.0 and depends on mathlib,
[koteitan/bms-elem-pattern](https://github.com/koteitan/bms-elem-pattern) for
the BMS termination proof, and
[koteitan/pss-proof](https://github.com/koteitan/pss-proof) for the
translation `Trans` of pair sequences. `Googology.Core` imports none of them, so the
termination machinery can be read and used without mathlib.

## Sources

Material by others that this library uses, and where. Repositories of
koteitan's are linked where they are used and are not listed here.

| source | what is taken from it | where |
|---|---|---|
| [mathlib](https://github.com/leanprover-community/mathlib4) (Apache-2.0) | ordinals, cardinals and the rest of the library it is built on | a dependency, imported outside `Core` |
| BashicuHyudora, [BASIC言語による巨大数のまとめ](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0:BashicuHyudora/BASIC%E8%A8%80%E8%AA%9E%E3%81%AB%E3%82%88%E3%82%8B%E5%B7%A8%E5%A4%A7%E6%95%B0%E3%81%AE%E3%81%BE%E3%81%A8%E3%82%81) | the Bashicu matrix system and its version BM4 | `Notation/BMS/`; the rule is implemented in the dependency koteitan/bms-elem-pattern |
| Maksudov's extended Buchholz ψ, as stated on the [Googology Wiki](https://googology.miraheze.org/wiki/Extended_Buchholz%27s_function) | the definition of `ψ_v(a)` and `C_v(a)` | `Notation/ExBuchholz/Ord.lean` |
| p進大好きbot, [拡張Buchholz OCFに伴う順序数表記](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0:P%E9%80%B2%E5%A4%A7%E5%A5%BD%E3%81%8Dbot/%E6%8B%A1%E5%BC%B5Buchholz_OCF%E3%81%AB%E4%BC%B4%E3%81%86%E9%A0%86%E5%BA%8F%E6%95%B0%E8%A1%A8%E8%A8%98) | the terms, their order, `G`, `OT`, the evaluation, `dom` and `[ ]`, and the statement that `val` is an isomorphism onto `C_0(Λ)` | `Notation/ExBuchholz/` |
| W. Buchholz, A new system of proof-theoretic ordinal functions, Annals of Pure and Applied Logic 32 (1986) 195–207 | Lemmas 3.2–3.6, on which the fundamental sequences rest | `Notation/ExBuchholz/FS.lean`, `Closure.lean` |
| Yukito's Y sequence, and its official program [`script.js`](https://github.com/Naruyoko/YNySequence/blob/2de13970b9ac818c935577b8284c41dec01f0039/script.js) of Naruyoko/YNySequence (revision `2de1397`) | the definition, transcribed statement by statement; the expected values of the checks | `Notation/Y/Yukito.lean`, `test/YCheck.lean` |
| [Phyrion1343/1Y-Well-Ordering-Lean](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean) (Apache-2.0), revision `6533b29` | the combinatorial layer of the proof that 1-Y is well founded, adapted in koteitan/1y-wo-por and ported here to Lean 4.30.0 | `Notation/Y/WellOrder/ZeroY/`, `Notation/Y/WellOrder/OneY/` |
| Yukito's ω-Y sequence, and its official program, `expand` of [Naruyoko/StudyAndExpandSequence](https://github.com/Naruyoko/StudyAndExpandSequence/blob/b26ba7e5fc2c8edb4065f1d721855a7e0e644ff2/script.js) (revision `b26ba7e`, v1.1, default settings) | the definition, written in koteitan/wy-wo-por from a description of the rule, not from the program's code; the expected values of the checks | `Notation/OmegaY/Official.lean`, `test/OmegaYCheck.lean` |
| [Phyrion1343/omega-Y-Well-Ordering-Lean](https://github.com/Phyrion1343/omega-Y-Well-Ordering-Lean) (Apache-2.0), revision `33c16a8` | the canonical mountain, the weak-magma expansion that the official rule modifies, the forests, the keys and the reflection interface of the proof, adapted in koteitan/wy-wo-por and ported here to Lean 4.30.0 | `Notation/OmegaY/WellOrder/OmegaY/` except `Official/`; `Notation/OmegaY/Official.lean` |
| Kanrokoti, [強2階探索表記](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0:Kanrokoti/%E5%BC%B72%E9%9A%8E%E6%8E%A2%E7%B4%A2%E8%A1%A8%E8%A8%98?oldid=76153) (rev 76153) | the definition of the expansion, transcribed in koteitan/ssosn | `Notation/SSOSS/Def.lean` |
| p進大好きbot, [ペア数列の停止性](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0:P%E9%80%B2%E5%A4%A7%E5%A5%BD%E3%81%8Dbot/%E3%83%9A%E3%82%A2%E6%95%B0%E5%88%97%E3%81%AE%E5%81%9C%E6%AD%A2%E6%80%A7); Naruyoko, [ペア数列システムの停止性証明に用いられた変換写像の全単射性](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0:Naruyoko/%E3%83%9A%E3%82%A2%E6%95%B0%E5%88%97%E3%82%B7%E3%82%B9%E3%83%86%E3%83%A0%E3%81%AE%E5%81%9C%E6%AD%A2%E6%80%A7%E8%A8%BC%E6%98%8E%E3%81%AB%E7%94%A8%E3%81%84%E3%82%89%E3%82%8C%E3%81%9F%E5%A4%89%E6%8F%9B%E5%86%99%E5%83%8F%E3%81%AE%E5%85%A8%E5%8D%98%E5%B0%84%E6%80%A7) | the translation `Trans` of pair sequences into Buchholz terms and its bijectivity, as formalized in the dependency koteitan/pss-proof | `Googology/Trans/PSS/` |
| the wiki articles [ペア数列数](https://googology.fandom.com/ja/wiki/%E3%83%9A%E3%82%A2%E6%95%B0%E5%88%97%E6%95%B0) and [Y数列](https://googology.fandom.com/ja/wiki/Y%E6%95%B0%E5%88%97) | background and correspondence tables | `memo.md` |

The transcription in `Notation/Y/Yukito.lean` is a translation of `script.js`
into Lean. `Naruyoko/YNySequence` has no license file.
`Naruyoko/StudyAndExpandSequence` has no license file either. No code of it
is used: `Notation/OmegaY/Official.lean` is written from a description of the
rule, and `test/OmegaYCheck.lean` records only outputs of the program.

## License

MIT. See [LICENSE](LICENSE).

The files under `Googology/Notation/Y/WellOrder/ZeroY/`, `Googology/Notation/Y/WellOrder/OneY/`,
`Googology/Notation/Y/WellOrder/Por/` and `Googology/Notation/OmegaY/WellOrder/`, and the files
`Googology/Notation/OmegaY/Official.lean` and `test/OmegaYCheck.lean`, are the exception: they
come from [koteitan/1y-wo-por](https://github.com/koteitan/1y-wo-por) and
[koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por) and are licensed under the
Apache License 2.0. See [LICENSE-APACHE](LICENSE-APACHE) and [NOTICE](NOTICE).

---

## For contributors

* [spec.md](spec.md) — how the library is laid out and how it is written,
  including the rules that govern these documents
* [plan.md](plan.md) — the tree of what is left to do
* [memo.md](memo.md) — the whole argument and where the work has got to

Current state: `Core/` is complete. `Notation/ExBuchholz` is finished, as a
notation system and as an expansion system: its termination is proved with
nothing assumed. `Notation/BMS` terminates for every number of rows.
`Notation/Y` terminates, on the standard forms and on every legal sequence.
`Notation/OmegaY`, the official ω-Y, terminates, on the standard forms and on
every list of naturals. `Notation/SSOSS` covers SSOSS below
`(0,0,2)`: its value map equals the rank there. `Trans/`
settles one row and two rows (pair sequences): for every matrix the value of
the translation equals the rank of the expansion, and the systems reach `ε₀`
and `ψ_0(Ω_ω)`.
For three rows, [standard TSS below SRO](tss/README.md) now has an ordinal evaluation and a bijection with countable standard ψ terms.
Three-row DBMS and BMS have [the same order type](Googology/Trans/DBMS/BMS/README.md).
