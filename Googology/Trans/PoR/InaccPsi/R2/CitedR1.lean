import Googology.Trans.PoR.InaccPsi.R2.Cited
import Googology.Trans.PoR.InaccPsi.R2.R1Enumeration

/-!
# More cited facts on `R₁⁺` (for INC1 and for `υ`)

[W07a] G. Wilken, "Ordinal arithmetic based on Skolem hulling", APAL 145 (2007) 130–161.
[W07b] G. Wilken, "Σ₁-elementarity and Skolem hull operators", APAL 145 (2007) 162–175.
[G20] G. Wilken, "A glimpse of Σ₃-elementarity", in: Arai et al. (eds.), Advances in Mathematical
Logic, Springer 2021 (Chapter 21).

Same conventions as `R2.Cited` (`Ω₁ = ω₁`, `Tset τ = Tᵗ`, all bases countable).  The R₁⁺ facts below are proved in FiniteR1, ShortInterval and R1Enumeration.

* `le1R_refl`, `le1R_limit`: [W07b] Lemma 2.1 (partial order; part (a)).
* `le1R_lim_P`: [W07b] §2, after Theorem 2.2 ("`α ≤₁ β` for some `β > α` iff `α ∈ Lim(P)`").
* `tauW`, `tauW_normal`, `ltInf1_iff_tauW`: [W07a] Def 9.1 (the enumeration `τ_ξ`, continuous at
  limits, `τ_{ρ+1} = T^{τ_ρ} ∩ Ω₁ > τ_ρ`) and [W07b] Cor 5.10 ("`α <₁ ∞` iff `α = τ_ρ` for some
  `ρ ∈ On`").
* `T_inter_Om1_one`: [W07b] Cor 5.10 for `τ = 1`; `T_one_bound`: [W07a] Thm 3.23 for `τ = 1`.
* `le1R_copy`: the `⇒` direction of the finite-set criterion [G20] Prop 21.6 for `R₁⁺`
  (`α ≤₁ β` iff `(α; 0, +, ≤, ≤₁) ≼_{Σ₁} (β; 0, +, ≤, ≤₁)`, [W07b] §1).
* `le1R_loc`: [W07b] Def 5.8 and Cor 5.9 (the `τ`-`≤₁`-localization).
* `claim56`: [W07b] Claim 5.6 (in the proof of Theorem 5.3), with Def 3.2 and Lemma 3.4 (b).

Every axiom with a base `τ` assumes `τ ∈ {1} ∪ E`, `τ < Ω₁`, as in [W07b] §4–5.  For `α ∈ Tᵗ` with
`τ < α < Ω₁`, "`α` is additive principal" is the case "`α = ϑᵗ(Δ + η)`" of [W07b] Thm 5.3 and
Cor 5.9: by [W07a] Def 3.22 and Thm 3.23 the elements of `Tᵗ ∩ [τ, Ω₁)` are the sums and the terms
`ϑ₀(ξ) = ϑᵗ(ξ)`, the latter are additive principal ([W07a] Lemma 3.30), and the unique normal form
of an additive principal number is not a proper sum; [W07b] §5 states the main theorem "for every
additive principal `α ∈ (τ, Tᵗ ∩ Ω₁)`".
-/

namespace Googology.Trans.PoR.InaccPsi.R2

open Ordinal

/-! ## The `υ`-points -/

/-- **[W07b] Cor 5.10** for `τ = 1`: `T¹ ∩ Ω₁ = min{α > 1 | α <₁ ∞}`. -/
axiom T_inter_Om1_one :
    ∃ m, 1 < m ∧ LtInf1 m ∧ (∀ a, 1 < a → LtInf1 a → m ≤ a) ∧
      ∀ a, a < Om1 → (a ∈ Tset 1 ↔ a < m)

/-- Countable bound for the base 1 system. The least point above 1 is at
most the least point above ε₀, so the bounds for the latter suffice. -/
theorem T_one_bound :
    ∃ f : ℕ → Ordinal.{0}, (∀ n, f n < Om1) ∧ ∀ a, a < Om1 → a ∈ Tset 1 → ∃ n, a < f n := by
  have he : InE (ε₀ : Ordinal.{0}) := omega0_opow_epsilon 0
  obtain ⟨m,_,_,hmin,hT⟩ := T_inter_Om1_one
  obtain ⟨b,hb,hb',_,hT'⟩ := T_inter_Om1 he Reflection.eps_countable
  have hmb := hmin b ((one_lt_omega0.trans (omega0_lt_epsilon 0)).trans hb) hb'
  refine ⟨Dl ε₀, fun n => (Dl_spec he Reflection.eps_countable n).2.1, fun a ha h => ?_⟩
  exact (ht_spec he Reflection.eps_countable ((hT' _ ha).mpr (((hT _ ha).mp h).trans_le hmb)) ha).1

/-! ## Localization and the obstruction of [W07b] §5 -/

/-- **[W07b] Def 5.8, Cor 5.9**: for `τ ∈ {1} ∪ E` and an additive principal `α ∈ Tᵗ ∩ (τ, Ω₁)`, the
`τ`-`≤₁`-localization `(β₁, …, β_m)` of `α` exists: "`τ < β₁ <₁ ⋯ <₁ β_m = α`, `β₁` is
`τ`-`≤₁`-minimal and for all `i` the ordinal `βᵢ` is the greatest `<₁`-predecessor of `βᵢ₊₁`"
("Iteration of this process until `τ`-`≤₁`-minimality is reached yields the `τ`-`≤₁`-localization
of `α`").  Here indexed `β 0, …, β n` with `β n = α`; `τ`-`≤₁`-minimal is [W07b] Def 3.2 ("for every
`β` such that `β <₁ α` we have `β ≤ τ`"). -/
axiom le1R_loc {τ α : Ordinal.{0}} (hτ : τ = 1 ∨ InE τ) (hτ1 : τ < Om1) (hαT : α ∈ Tset τ)
    (hτα : τ < α) (hα1 : α < Om1) (hαP : Indec α) :
    ∃ (n : ℕ) (β : ℕ → Ordinal.{0}), β n = α ∧ τ < β 0 ∧
      (∀ d, le1R d (β 0) → d < β 0 → d ≤ τ) ∧
      ∀ i < n, β i < β (i + 1) ∧ le1R (β i) (β (i + 1)) ∧
        ∀ d, le1R d (β (i + 1)) → d < β (i + 1) → d ≤ β i

/-- A covering of `S` into `R₁⁺` in the sense of [W07b] Def 5.1 ("an injection of `X` into `Y` which
preserves `≤` and `+`", and "`α ≤₁ β ⇒ h(α) ≤₁ h(β)`"); here the graph of `+` is kept in both
directions, which only makes the notion narrower. -/
def R1Cov (S : Set Ordinal.{0}) (h : Ordinal.{0} → Ordinal.{0}) : Prop :=
  StrictMonoOn h S ∧ (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, (x + y = z ↔ h x + h y = h z)) ∧
    ∀ x ∈ S, ∀ y ∈ S, le1R x y → le1R (h x) (h y)

/-- **[W07b] Claim 5.6** (proof of Theorem 5.3): "Suppose `τ < α = κᵗ_α ∈ P`.  There exist finite sets
`X ⊆ α` and `Z ⊆ [α, lh(α)]` with `α, lh(α) ∈ Z` such that there is no covering `h` of `X ∪ Z` with
`X ≤pw h[X] < h[Z] < α`."  Here for `τ ∈ {1} ∪ E` and an additive principal `α ∈ Tᵗ ∩ (τ, Ω₁)` that is
`τ`-`≤₁`-minimal: `α = κᵗ_ξ` for some `ξ ∈ (0, θ_τ]` ([W07b] Def 3.2, Lemma 3.3 (e), Cor 5.10), so
`α = κᵗ_α` by [W07b] Lemma 3.4 (b) ("For `α ∈ (0, θ_τ]` such that `κᵗ_α ∈ P` we have `κᵗ_α = α`");
`lh(α)` is an ordinal (`α < Tᵗ ∩ Ω₁ = min{α > τ | α <₁ ∞}`).  Stated for the coverings that fix `X`
(then `X ≤pw h[X]` holds), which is a special case. -/
axiom claim56 {τ α : Ordinal.{0}} (hτ : τ = 1 ∨ InE τ) (hτ1 : τ < Om1) (hαT : α ∈ Tset τ)
    (hτα : τ < α) (hα1 : α < Om1) (hαP : Indec α) (hmin : ∀ d, le1R d α → d < α → d ≤ τ) :
    ∃ l, IsLh1 α l ∧ ∃ X Z : Finset Ordinal.{0}, (∀ x ∈ X, x < α) ∧ (∀ z ∈ Z, α ≤ z ∧ z ≤ l) ∧
      α ∈ Z ∧ l ∈ Z ∧
      ¬ ∃ h, R1Cov ↑(X ∪ Z) h ∧ (∀ x ∈ X, h x = x) ∧ (∀ x ∈ X, ∀ z ∈ Z, x < h z) ∧
        ∀ z ∈ Z, h z < α

end Googology.Trans.PoR.InaccPsi.R2
