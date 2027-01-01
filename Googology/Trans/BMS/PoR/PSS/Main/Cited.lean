import Googology.Trans.BMS.PoR.PSS.Main.Components
import Googology.Trans.BMS.PoR.PSS.Main.Loc

/-!
# The cited facts on `R₁⁺` (Carlson's `≤₁`) and their dependencies

The main chain of `proof/PROOF.md` uses results from four papers:

* [C01] T. J. Carlson, "Elementary patterns of resemblance", Annals of Pure and
  Applied Logic 108 (2001) 19–77;
* [W07a] G. Wilken, "Ordinal arithmetic based on Skolem hulling", Annals of Pure
  and Applied Logic 145 (2007) 130–161;
* [W07b] G. Wilken, "Σ₁-elementarity and Skolem hull operators", Annals of Pure
  and Applied Logic 145 (2007) 162–175;
* [CW12] T. J. Carlson, G. Wilken, "Normal forms for elementary patterns",
  Journal of Symbolic Logic 77 (2012) 174–194.

This file states the facts that are used and their dependencies, together with the
definitions they speak about.  The facts on Wilken's `ϑ`-terms that `𝒯` needs
are in `TR/Cited.lean`.

## The structure `R₁`

`R₁ = (On; 0, +, ≤, ≤₁)`, where `+` is the graph of ordinal addition and
`α ≤₁ β` iff `(α; 0, +, ≤, ≤₁)` is a `Σ₁`-elementary substructure of
`(β; 0, +, ≤, ≤₁)` ([C01] §1, [W07b] §1; defined by recursion on `β`).  Carlson
calls it `R₁`; it is the `R₁⁺` of the conjecture.  The finite-copy relation in Components is shared with the analysis of R₂.

## Definitions

* `Pr α`: `α` is additive principal (`α ∈ P`, so `α ≠ 0`).  `InL α`: `α ∈ L`, a
  limit of additive principal numbers.  `nextL α`: `α^L`, the least element of
  `L` above `α`.  `logend α`: the exponent of the last summand of the Cantor
  normal form of `α` (`0` for `α = 0`).
* `IsLh α β`: `β = lh(α) = max{β | α ≤₁ β}` ([W07b] Def 3.1).
* `MinT τ α`: `α` is `τ`-`≤₁`-minimal; `kap τ ξ` is `κ^τ_ξ`, `theta τ` is
  `θ_τ` and `lam τ` is `λ_τ` ([W07b] Def 3.2).
* `T1bound`: `T¹ ∩ Ω_1` of [W07a] Theorem 3.23, the supremum of the values of
  the sums of `T¹` below `Ω_1`.
* Patterns ([C01] §4, [CW12] p.176): `ANF`, `ClosedSet`, `IsoVia`, `PwLe`,
  `CoveringVia`, `Isominimal`, `CoreR1`.
* `InP1 α`: the closure of `{0, 1, α}` under additive decomposition, `lh` and bar
  (the right side of [CW12] Cor 6.3 (2); only this closure is used, not its identity
  with Carlson–Wilken's `P_1(α)`).

## Results proved in Components and remaining hypotheses

* [W07b] Lemma 2.1: `le1_refl`, `le1_trans`, `le1_le` (`≤₁` is a partial order
  contained in `≤`), `le1_limit` (a), `le1_of_le` (b); (c) follows from (b).
* [W07b] Theorem 2.2: `le1_add_iff`.  [W07b] §2 after Theorem 2.2:
  `exists_le1_gt_iff`.
* [W07b] Lemma 3.3 (b), (c), (d): `kap_small`, `kap_add`, `kap_theta`.
* [W07b] Lemma 3.4 (a), (b): `lam_spec`, `kap_principal`.

The remaining assumptions are as follows.

* [W07b] Corollary 5.10 (`τ = 1`): `le1_T1bound`, `not_lt1_infty`.
* ([CW12] Core Structure Theorem (2) and Corollary 6.3 are **not** used: the Main
  Theorem gets isominimality from Theorem LEAST, `Main/Least.lean`, and finiteness of
  `P_1(α)` from Theorem FIN, `Main/Fin.lean`; their cited facts are in `Main/Cited3.lean`.)
The core equality is proved from Corollary 7.2 and the diagonal towers in Main.
-/

namespace Googology.Trans.PSS.Main

open TR Ordinal

/-! ## `T¹ ∩ Ω_1` -/

/-- The values below `Ω_1` of the sums of `T¹` (`NFS`, [W07a] Def 3.22). -/
def T1set : Set Ordinal.{0} := {v | ∃ u, NFS u ∧ WP.valS u < Om 1 ∧ WP.valS u = v}

/-- **`T¹ ∩ Ω_1`** ([W07a] Theorem 3.23), as an ordinal: the supremum of
`T1set`, which is an initial segment of the ordinals (`TR.seg`). -/
noncomputable def T1bound : Ordinal.{0} := sSup T1set

/-! ## Patterns -/

/-- `ξ =_ANF ξ_1 + ⋯ + ξ_n` ([W07a] §2): a non-increasing list of additive
principal numbers (its sum is `l.sum`). -/
def ANF (l : List Ordinal.{0}) : Prop := (∀ x ∈ l, Pr x) ∧ l.Pairwise (fun a b => b ≤ a)

/-- **Closed** ([C01] p.20; [CW12] §2): `0 ∈ X`, and whenever
`ξ_1 + ⋯ + ξ_m ∈ X` with `ξ_1 ≥ ⋯ ≥ ξ_m` indecomposable, also every `ξ_i` and
every partial sum `ξ_1 + ⋯ + ξ_i` is in `X`. -/
def ClosedSet (X : Set Ordinal.{0}) : Prop :=
  0 ∈ X ∧ ∀ l, ANF l → l.sum ∈ X → (∀ x ∈ l, x ∈ X) ∧ ∀ i, (l.take i).sum ∈ X

/-- An **isomorphism** of substructures of `R₁` ([C01] §1): a bijection `g` of `X`
onto `Y` that keeps and reflects `≤`, the graph of `+`, and `≤₁`.  (It sends
`0` to `0`, since `0` is the only `a` with `a + a = a`.) -/
def IsoVia (X Y : Set Ordinal.{0}) (g : Ordinal.{0} → Ordinal.{0}) : Prop :=
  Set.BijOn g X Y ∧ StrictMonoOn g X ∧
    (∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a + b = c ↔ g a + g b = g c) ∧
    (∀ a ∈ X, ∀ b ∈ X, le1 a b ↔ le1 (g a) (g b))

/-- `A ≤_pw B` ([C01] p.20; [CW12] p.176): `A` and `B` have the same size and the
`i`-th element of `A` is at most the `i`-th element of `B`; i.e. the order
isomorphism of `A` onto `B` does not decrease. -/
def PwLe (A B : Set Ordinal.{0}) : Prop :=
  ∃ g : Ordinal.{0} → Ordinal.{0}, Set.BijOn g A B ∧ StrictMonoOn g A ∧ ∀ a ∈ A, a ≤ g a

/-- **A covering of `X` onto `Q`** ([C01] Def 5.1; [CW12] p.176): a bijection of
`X` onto `Q` that keeps and reflects `≤` and the graph of `+` (an embedding of the
arithmetic part), and keeps `≤₁`: `a ≤₁ b → h(a) ≤₁ h(b)`.  ([CW12] also asks the
range to be closed; the axioms below state it separately.) -/
def CoveringVia (X Q : Set Ordinal.{0}) (h : Ordinal.{0} → Ordinal.{0}) : Prop :=
  Set.BijOn h X Q ∧ StrictMonoOn h X ∧
    (∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a + b = c ↔ h a + h b = h c) ∧
    (∀ a ∈ X, ∀ b ∈ X, le1 a b → le1 (h a) (h b))

/-- **Isominimal** ([CW12] p.176, which follows [C01] p.25): a finite closed set
of ordinals that is minimal in the pointwise order among the finite sets of
ordinals isomorphic to it. -/
def Isominimal (X : Finset Ordinal.{0}) : Prop :=
  ClosedSet (X : Set Ordinal.{0}) ∧
    ∀ Y : Finset Ordinal.{0}, (∃ g, IsoVia X Y g) → PwLe Y X → Y = X

/-- **The core of `R₁`** ([C01] §1; [CW12] p.176): the union of the isominimal
sets. -/
def CoreR1 : Set Ordinal.{0} := {β | ∃ X : Finset Ordinal.{0}, Isominimal X ∧ β ∈ X}

/-! ## `P_1(α)` -/

/-- **`P_1(α)`** ([CW12] Cor 6.3 (2), `τ = 1`): the closure of `{0, 1, α}` under
additive decomposition, `lh` on `(1, T¹ ∩ Ω_1)`, and bar on the additive principal
elements of `(1, T¹ ∩ Ω_1)`.  ([CW12] §6 writes `lh_τ`, which is `lh` on
`(τ, τ^∞)` ([CW12] p.190; [W07b] Theorem 5.3), and `τ^∞ = T¹ ∩ Ω_1` for `τ = 1`
([W07b] Cor 5.10); bar is `barO`, [CW12] Def 5.1.) -/
inductive InP1 (α : Ordinal.{0}) : Ordinal.{0} → Prop
  | zero : InP1 α 0
  | one : InP1 α 1
  | self : InP1 α α
  | comp {l : List Ordinal.{0}} : ANF l → InP1 α l.sum → ∀ x ∈ l, InP1 α x
  | psum {l : List Ordinal.{0}} : ANF l → InP1 α l.sum → ∀ i, InP1 α (l.take i).sum
  | lh {β δ : Ordinal.{0}} : InP1 α β → 1 < β → β < T1bound → IsLh β δ → InP1 α δ
  | bar {β : Ordinal.{0}} : InP1 α β → Pr β → 1 < β → β < T1bound → InP1 α (barO β)

/-! ## [W07b] Corollary 5.10 -/

/-- **[W07b] Corollary 5.10**, `τ = 1`: "`T¹ ∩ Ω_1 = min{α > τ | α <₁ ∞}`" —
`T¹ ∩ Ω_1 <₁ ∞`. -/
axiom le1_T1bound {γ : Ordinal.{0}} (h : T1bound ≤ γ) : le1 T1bound γ

/-- **[W07b] Corollary 5.10**, `τ = 1`: "`T¹ ∩ Ω_1 = min{α > τ | α <₁ ∞}`" —
no `α ∈ (1, T¹ ∩ Ω_1)` satisfies `α <₁ ∞` (`α ≤₁ β` for all `β ≥ α`). -/
axiom not_lt1_infty {α : Ordinal.{0}} (h1 : 1 < α) (h : α < T1bound) : ∃ β, α ≤ β ∧ ¬ le1 α β

end Googology.Trans.PSS.Main
