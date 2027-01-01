import Googology.Trans.PoR.InaccPsi.R2.ShortInterval

/-!
# Connectivity components of Carlson’s first resemblance relation

Use the shared finite-copy definition of R₁⁺. Lemma 2.1 and Theorem 2.2
of [W07b] follow from FiniteR1 and ShortInterval. A point above the base
belongs to the unique component whose left endpoint is the least strict
predecessor above the base, allowing the point itself.

When the set of left endpoints is bounded, the component containing any
point beyond a bound is the last component. At the end δ of an earlier
component every ordinal strictly between δ and its next limit of additive
principal numbers is a singleton component. This gives the index formulas
of Lemmas 3.3 and 3.4 of [W07b] without extra assumptions.

[W07b] G. Wilken, Σ₁-elementarity and Skolem hull operators, APAL 145 (2007).
-/

namespace Googology.Trans.PSS.Main
open Ordinal Order

/-- Carlson’s first relation with addition, via finite partial isomorphisms. -/
def le1 := Googology.Trans.PoR.InaccPsi.R2.le1R

/-! ## Classes of ordinals -/

/-- `α ∈ P`: `α` is an additive principal number (so `α ≠ 0`). -/
def Pr (α : Ordinal.{0}) : Prop := IsPrincipal (· + ·) α ∧ α ≠ 0

/-- `α ∈ L = Lim(P)` ([W07a] §2): `α ∈ P` is a proper supremum of elements of
`P`, i.e. every `β < α` lies below some `γ ∈ P` with `γ < α`. -/
def InL (α : Ordinal.{0}) : Prop := Pr α ∧ ∀ β < α, ∃ γ, Pr γ ∧ β < γ ∧ γ < α

/-- `α ∈ E`: `α` is an epsilon number, `ω^α = α`. -/
def InE (α : Ordinal.{0}) : Prop := ω ^ α = α

/-- `α^L`: the least element of `L` above `α`. -/
noncomputable def nextL (α : Ordinal.{0}) : Ordinal.{0} := sInf {γ | α < γ ∧ InL γ}

/-- `logend α` ([W07a] §2): `0` if `α = 0`, and the exponent `α_n` of the last
summand if `α =_CNF ω^{α_1} + ⋯ + ω^{α_n}`.  It is defined here as the largest
`γ` with `ω^γ ∣ α` (left division), which is `α_n`. -/
noncomputable def logend (α : Ordinal.{0}) : Ordinal.{0} :=
  if α = 0 then 0 else sSup {γ | ω ^ γ ∣ α}

/-! ## The reach and the relativized connectivity components -/

/-- `β = lh(α)` ([W07b] Def 3.1): `β` is the largest ordinal with `α ≤₁ β`.
(`lh(α) = ∞`, i.e. `α <₁ ∞`, when there is no such `β`.) -/
def IsLh (α β : Ordinal.{0}) : Prop := le1 α β ∧ ∀ γ, le1 α γ → γ ≤ β

/-- `α` is **`τ`-`≤₁`-minimal** ([W07b] Def 3.2): `α ≥ τ`, and every `β <₁ α`
satisfies `β ≤ τ`. -/
def MinT (τ α : Ordinal.{0}) : Prop := τ ≤ α ∧ ∀ β, le1 β α → β ≠ α → β ≤ τ

/-- The class of the `τ`-`≤₁`-minimal ordinals. -/
def MinSet (τ : Ordinal.{0}) : Set Ordinal.{0} := {α | MinT τ α}

open Classical in
/-- The class enumerated by `kap τ`: the `τ`-`≤₁`-minimal ordinals, followed (if
they form a set) by all ordinals above them.  The extension makes the
enumeration total; on its domain `[0, θ_τ]` it is `κ^τ`. -/
noncomputable def kapSet (τ : Ordinal.{0}) : Set Ordinal.{0} :=
  if BddAbove (MinSet τ) then MinSet τ ∪ Set.Ioi (sSup (MinSet τ)) else MinSet τ

/-- **`κ^τ_ξ`** ([W07b] Def 3.2): the enumeration of the `τ`-`≤₁`-minimal
ordinals (on the domain `[0, θ_τ]`, where `MinT τ (kap τ ξ)`). -/
noncomputable def kap (τ ξ : Ordinal.{0}) : Ordinal.{0} := enumOrd (kapSet τ) ξ

/-- **`θ_τ`** ([W07b] Def 3.2): the supremum of the domain of `κ^τ`. -/
noncomputable def theta (τ : Ordinal.{0}) : Ordinal.{0} := sSup {ξ | MinT τ (kap τ ξ)}

/-- **`λ_τ`** ([W07b] Def 3.2): the largest `λ ≤ θ_τ` with `τ ≤₁ κ^τ_λ`. -/
noncomputable def lam (τ : Ordinal.{0}) : Ordinal.{0} :=
  sSup {ξ | ξ ≤ theta τ ∧ le1 τ (kap τ ξ)}

/-- **[W07b] Lemma 2.1** (proved in [W06] §3): "`≤₁` is a partial ordering on the
ordinals" — reflexivity. -/
theorem le1_refl (α : Ordinal.{0}) : le1 α α := Googology.Trans.PoR.InaccPsi.R2.le1R_refl α

/-- **[W07b] Lemma 2.1**: "`≤₁` is a partial ordering on the ordinals" —
transitivity. -/
theorem le1_trans {α β γ : Ordinal.{0}} : le1 α β → le1 β γ → le1 α γ := Googology.Trans.PoR.InaccPsi.R2.le1R_trans

/-- **[W07b] §1, [C01] §1**: `α ≤₁ β` means that `(α; …)` is a substructure of
`(β; …)`, so `α ≤ β`.  (With `le1_refl`, `le1_trans` this makes `≤₁` a partial
order, [W07b] Lemma 2.1.) -/
theorem le1_le {α β : Ordinal.{0}} : le1 α β → α ≤ β := Googology.Trans.PoR.InaccPsi.R2.le1R_le

/-- **[W07b] Lemma 2.1 (a)**: "Suppose `α ≤₁ β` for every `β ∈ [α, λ)` where `λ`
is a limit ordinal greater than `α`.  Then `α <₁ λ`." -/
theorem le1_limit {α l : Ordinal.{0}} (hl : Order.IsSuccLimit l) (hα : α < l)
    (h : ∀ β, α ≤ β → β < l → le1 α β) : le1 α l := Googology.Trans.PoR.InaccPsi.R2.le1R_limit hl hα h

/-- **[W07b] Lemma 2.1 (b)**: "If `α ≤ β ≤ γ` and `α ≤₁ γ` then `α ≤₁ β`." -/
theorem le1_of_le {α β γ : Ordinal.{0}} (h1 : α ≤ β) (h2 : β ≤ γ) (h : le1 α γ) : le1 α β := Googology.Trans.PoR.InaccPsi.R2.le1R_of_le h1 h2 h

/-- **[W07b] Theorem 2.2** (proved in [W06] §3): "For `α ∈ On` and
`ξ ∈ (0, α]` we have `α ≤₁ α + ξ ⇔ α = ω^{α'}` for some `α'` with
`logend(α') ≥ ξ`." -/
theorem le1_add_iff {α ξ : Ordinal.{0}} (h0 : 0 < ξ) (hξ : ξ ≤ α) :
    le1 α (α + ξ) ↔ ∃ α', α = ω ^ α' ∧ ξ ≤ logend α' := by
  rw [le1,Googology.Trans.PoR.InaccPsi.R2.le1R_thm22 h0 hξ]
  constructor
  · rintro ⟨e,he,h,l⟩
    exact ⟨e,h,by rw [logend,if_neg he];exact l⟩
  · rintro ⟨e,h,l⟩
    have he : e ≠ 0 := by
      rintro rfl
      rw [logend,if_pos rfl] at l
      exact h0.not_ge l
    rw [logend,if_neg he] at l
    exact ⟨e,he,h,l⟩

open Googology.Trans.PoR.InaccPsi in
theorem pr_indec {x : Ordinal.{0}} : Pr x ↔ R2.Indec x := by
  rw [R2.indec_iff,Pr,and_comm]

open Googology.Trans.PoR.InaccPsi in
/-- **[W07b] §2, after Theorem 2.2**: "for any ordinal `α`, we have `α ≤₁ β` for
some `β > α` if and only if `α ∈ Lim(P) = L`". -/
theorem exists_le1_gt_iff (α : Ordinal.{0}) : (∃ β, α < β ∧ le1 α β) ↔ InL α := by
  constructor
  · rintro ⟨β,hβ,h⟩
    refine ⟨pr_indec.mpr (R2.le1R_indec h hβ),fun x hx => ?_⟩
    obtain ⟨y,hxy,hy,hi⟩ := (R2.le1R_lim_P h hβ).2 x hx
    exact ⟨y,pr_indec.mpr hi,hxy,hy⟩
  · rintro ⟨ha,h⟩
    have hl : IsSuccLimit α := by
      refine ⟨not_isMin_iff.mpr ⟨0,pos_iff_ne_zero.mpr ha.2⟩,fun x hx => ?_⟩
      obtain ⟨y,_,hxy,hy⟩ := h x hx.lt
      exact hx.2 hxy hy
    refine ⟨α+1,lt_add_one _,R2.ShortInterval.lift hl (pr_indec.mp ha)
      zero_lt_one (Order.one_le_iff_ne_zero.mpr ha.2) ?_ ?_⟩
    · intro t ht
      rw [Order.lt_one_iff.mp ht,add_zero];exact le1_refl _
    · intro t ht d hd
      obtain ⟨p,hp,hdp,hpa⟩ := h d hd
      rw [Order.lt_one_iff.mp ht]
      exact ⟨p,hdp,hpa,pr_indec.mp hp,by rw [add_zero];exact le1_refl _⟩

theorem le1_antisymm {α β : Ordinal.{0}} (h : le1 α β) (h' : le1 β α) : α = β :=
  le_antisymm (le1_le h) (le1_le h')

theorem IsLh.unique {α β β' : Ordinal.{0}} (h : IsLh α β) (h' : IsLh α β') : β = β' :=
  le_antisymm (h'.2 β h.1) (h.2 β' h'.1)

/-- `α ≤₁ β` iff `α ≤ β ≤ lh(α)`. -/
theorem IsLh.le1_iff {α δ β : Ordinal.{0}} (h : IsLh α δ) : le1 α β ↔ α ≤ β ∧ β ≤ δ :=
  ⟨fun hb => ⟨le1_le hb, h.2 β hb⟩, fun ⟨h1, h2⟩ => le1_of_le h1 h2 h.1⟩

theorem IsLh.le {α δ : Ordinal.{0}} (h : IsLh α δ) : α ≤ δ := le1_le h.1

/-- An ordinal outside `L` reaches only itself. -/
theorem isLh_self_of_not_inL {α : Ordinal.{0}} (h : ¬ InL α) : IsLh α α := by
  refine ⟨le1_refl α, fun γ hγ => ?_⟩
  by_contra hlt
  exact h ((exists_le1_gt_iff α).mp ⟨γ, lt_of_not_ge hlt, hγ⟩)

theorem not_inL_of_not_pr {α : Ordinal.{0}} (h : ¬ Pr α) : ¬ InL α := fun hL => h hL.1

theorem not_inL_zero : ¬ InL 0 := fun h => h.1.2 rfl

theorem not_inL_one : ¬ InL 1 := by
  intro h
  obtain ⟨γ, hγ, h0, h1⟩ := h.2 0 zero_lt_one
  exact hγ.2 (Order.lt_one_iff.mp h1)

/-- The reach is unique: `lh(α)` as a relation. -/
theorem isLh_iff_of_isLh {α δ : Ordinal.{0}} (h : IsLh α δ) (β : Ordinal.{0}) :
    IsLh α β ↔ β = δ :=
  ⟨fun h' => h'.unique h, fun e => e ▸ h⟩

/-! ## Additive principal numbers -/

theorem pr_opow (x : Ordinal.{0}) : Pr (ω ^ x) :=
  ⟨isPrincipal_add_omega0_opow x, (opow_pos x omega0_pos).ne'⟩

theorem pr_iff {α : Ordinal.{0}} : Pr α ↔ ∃ x : Ordinal.{0}, α = ω ^ x := by
  constructor
  · rintro ⟨h, h0⟩
    rcases isPrincipal_add_iff_zero_or_omega0_opow.mp h with h | ⟨x, hx⟩
    · exact absurd h h0
    · exact ⟨x, hx.symm⟩
  · rintro ⟨x, rfl⟩; exact pr_opow x

theorem Pr.pos {α : Ordinal.{0}} (h : Pr α) : 0 < α := pos_iff_ne_zero.mpr h.2

theorem Pr.add_lt {α a b : Ordinal.{0}} (h : Pr α) (ha : a < α) (hb : b < α) : a + b < α :=
  h.1 ha hb

theorem Pr.add_eq {α a : Ordinal.{0}} (h : Pr α) (ha : a < α) : a + α = α :=
  (isPrincipal_add_iff_add_left_eq_self.mp h.1) a ha

/-! ## The reach exists when `≤₁` is bounded -/

/-- If `α ≤₁ β` fails for some `β ≥ α`, then `lh(α)` exists ([W07b] Lemma 2.1). -/
theorem exists_isLh_of_not_le1 {α β : Ordinal.{0}} (hαβ : α ≤ β) (hβ : ¬ le1 α β) :
    ∃ δ, IsLh α δ := by
  set R := {γ | le1 α γ} with hR
  have hRb : ∀ γ ∈ R, γ < β := by
    intro γ hγ
    by_contra h
    exact hβ (le1_of_le hαβ (le_of_not_gt h) hγ)
  have hbdd : BddAbove R := ⟨β, fun γ hγ => (hRb γ hγ).le⟩
  have hαR : α ∈ R := le1_refl α
  set δ := sSup R with hδ
  have hle : ∀ γ ∈ R, γ ≤ δ := fun γ hγ => le_csSup hbdd hγ
  by_cases hδR : δ ∈ R
  · exact ⟨δ, hδR, hle⟩
  · exfalso
    have hαδ : α < δ := lt_of_le_of_ne (hle α hαR) (fun e => hδR (e ▸ hαR))
    -- every `β' ∈ [α, δ)` is reached
    have hall : ∀ β', α ≤ β' → β' < δ → le1 α β' := by
      intro β' h1 h2
      obtain ⟨r, hr, hr'⟩ := exists_lt_of_lt_csSup ⟨α, hαR⟩ h2
      exact le1_of_le h1 hr'.le hr
    have hlim : IsSuccLimit δ := by
      refine ⟨not_isMin_iff.mpr ⟨α, hαδ⟩, fun ε hε => ?_⟩
      have hεδ : ε < δ := hε.lt
      have hεR : ε ∈ R := by
        rcases le_or_gt α ε with h | h
        · exact hall ε h hεδ
        · -- `ε < α < δ = succ ε` is impossible
          exact absurd (hε.2 h hαδ) (fun h => h)
      have : δ ≤ ε := csSup_le ⟨α, hαR⟩ (fun γ hγ => by
        have := hle γ hγ
        rcases this.lt_or_eq with h | h
        · exact Order.le_of_lt_succ (hε.succ_eq ▸ h)
        · exact absurd (h ▸ hγ) hδR)
      exact absurd hεδ (not_lt.mpr this)
    exact hδR (le1_limit hlim hαδ hall)
/-! ## The enumeration `κ^τ` -/

theorem not_bddAbove_kapSet (τ : Ordinal.{0}) : ¬ BddAbove (kapSet τ) := by
  unfold kapSet
  split_ifs with hb
  · rintro ⟨b, hb'⟩
    have := hb' (Set.mem_union_right _ (show sSup (MinSet τ) < max b (sSup (MinSet τ)) + 1 from
      lt_of_le_of_lt (le_max_right _ _) (Order.lt_add_one_iff.mpr le_rfl)))
    exact absurd this (not_le.mpr (lt_of_le_of_lt (le_max_left _ _)
      (Order.lt_add_one_iff.mpr le_rfl)))
  · exact hb

theorem kap_strictMono (τ : Ordinal.{0}) : StrictMono (kap τ) :=
  enumOrd_strictMono (not_bddAbove_kapSet τ)

theorem le_kap (τ ξ : Ordinal.{0}) : ξ ≤ kap τ ξ := le_enumOrd_self (not_bddAbove_kapSet τ)

theorem minT_self (τ : Ordinal.{0}) : MinT τ τ := ⟨le_rfl, fun _ h _ => le1_le h⟩

theorem kapSet_eq {τ : Ordinal.{0}} (hb : BddAbove (MinSet τ)) :
    kapSet τ = MinSet τ ∪ Set.Ioi (sSup (MinSet τ)) := by
  unfold kapSet; rw [if_pos hb]

theorem minT_kap_of_lt {τ ξ ζ : Ordinal.{0}} (hb : BddAbove (MinSet τ)) (h : ξ < ζ)
    (hζ : MinT τ (kap τ ζ)) : MinT τ (kap τ ξ) := by
  have hmem : kap τ ξ ∈ kapSet τ := enumOrd_mem (not_bddAbove_kapSet τ) ξ
  rw [kapSet_eq hb] at hmem
  rcases hmem with hm | hm
  · exact hm
  · exfalso
    have h1 : kap τ ξ < kap τ ζ := kap_strictMono τ h
    have h2 : kap τ ζ ≤ sSup (MinSet τ) := le_csSup hb hζ
    exact absurd (lt_trans hm (lt_of_lt_of_le h1 h2)) (lt_irrefl _)

theorem bddAbove_dom {τ : Ordinal.{0}} (hb : BddAbove (MinSet τ)) :
    BddAbove {ξ | MinT τ (kap τ ξ)} :=
  ⟨sSup (MinSet τ), fun ξ hξ => le_trans (le_kap τ ξ) (le_csSup hb hξ)⟩

theorem le_theta_of_minT {τ ξ : Ordinal.{0}} (hb : BddAbove (MinSet τ)) (h : MinT τ (kap τ ξ)) :
    ξ ≤ theta τ := le_csSup (bddAbove_dom hb) h

/-- Every `τ`-`≤₁`-minimal ordinal is `κ^τ_ξ` for some `ξ ≤ θ_τ`. -/
theorem exists_kap_eq {τ β : Ordinal.{0}} (hb : BddAbove (MinSet τ)) (h : MinT τ β) :
    ∃ ξ ≤ theta τ, kap τ ξ = β := by
  have hmem : β ∈ kapSet τ := by rw [kapSet_eq hb]; exact Or.inl h
  obtain ⟨ξ, hξ⟩ := enumOrd_surjective (not_bddAbove_kapSet τ) hmem
  exact ⟨ξ, le_theta_of_minT hb (by rw [kap, hξ]; exact h), hξ⟩

theorem kap_zero {τ : Ordinal.{0}} (hb : BddAbove (MinSet τ)) : kap τ 0 = τ := by
  unfold kap
  rw [enumOrd_zero, kapSet_eq hb]
  apply le_antisymm
  · exact csInf_le ⟨0, fun _ _ => zero_le⟩ (Or.inl (minT_self τ))
  · refine le_csInf ⟨τ, Or.inl (minT_self τ)⟩ (fun γ hγ => ?_)
    rcases hγ with hγ | hγ
    · exact hγ.1
    · exact le_trans (le_csSup hb (minT_self τ)) (le_of_lt hγ)

/-- `λ_τ` is at least every `λ ≤ θ_τ` with `τ ≤₁ κ^τ_λ`. -/
theorem le_lam {τ ξ : Ordinal.{0}} (h : ξ ≤ theta τ) (h1 : le1 τ (kap τ ξ)) : ξ ≤ lam τ :=
  le_csSup ⟨theta τ, fun _ h => h.1⟩ ⟨h, h1⟩

/-! ## `α^L` -/

theorem inL_opow_add_omega (β : Ordinal.{0}) : InL (ω ^ (β + ω)) := by
  refine ⟨pr_opow _, fun γ hγ => ?_⟩
  have hlim : IsSuccLimit (β + ω) := isSuccLimit_add β isSuccLimit_omega0
  obtain ⟨x, hx, hγx⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero hlim).mp hγ
  exact ⟨ω ^ x, pr_opow x, hγx, (opow_lt_opow_iff_right one_lt_omega0).mpr hx⟩

theorem lt_nextL (β : Ordinal.{0}) : β < nextL β := by
  have hne : ({γ | β < γ ∧ InL γ} : Set Ordinal.{0}).Nonempty :=
    ⟨ω ^ (β + ω), lt_of_lt_of_le (Order.lt_add_one_iff.mpr le_rfl) (le_trans
      (add_le_add_right (Order.one_le_iff_ne_zero.mpr omega0_ne_zero) β)
      (right_le_opow _ one_lt_omega0)), inL_opow_add_omega β⟩
  exact (csInf_mem hne).1

section
variable {τ x y : Ordinal.{0}}

theorem component (hx : τ < x) :
    ∃ a, τ < a ∧ MinT τ a ∧ le1 a x := by
  let s := {a | τ < a ∧ le1 a x}
  have hne : s.Nonempty := ⟨x,hx,le1_refl x⟩
  have h : sInf s ∈ s := csInf_mem hne
  refine ⟨_,h.1,⟨h.1.le,fun b hb hn => le_of_not_gt fun htb => ?_⟩,h.2⟩
  have hbs : b ∈ s := ⟨htb,le1_trans hb h.2⟩
  exact hn (le_antisymm (le1_le hb) (csInf_le' hbs))

theorem component_unique {a b : Ordinal.{0}} (ha : τ < a) (hb : τ < b) (hma : MinT τ a)
    (hmb : MinT τ b) (hax : le1 a x) (hbx : le1 b x) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact (ha.not_ge (hmb.2 a (le1_of_le h.le (le1_le hbx) hax) h.ne)).elim
  · exact h
  · exact (hb.not_ge (hma.2 b (le1_of_le h.le (le1_le hax) hbx) h.ne)).elim

theorem last_component (hb : BddAbove (MinSet τ)) :
    ∃ m, τ < m ∧ MinT τ m ∧ (∀ a, MinT τ a → a ≤ m) ∧ ∀ z, m ≤ z → le1 m z := by
  obtain ⟨y,hy⟩ := hb
  have hty : τ ≤ y := hy (minT_self τ)
  obtain ⟨m,htm,hm,hmy⟩ := component (hty.trans_lt (lt_succ y))
  have hinf (z) (hz : m ≤ z) : le1 m z := by
    rcases le_total z (succ y) with h|h
    · exact le1_of_le hz h hmy
    obtain ⟨a,ha,hma,haz⟩ := component (htm.trans_le hz)
    have e := component_unique htm ha hm hma hmy
      (le1_of_le ((hy hma).trans (le_succ _)) h haz)
    rwa [e]
  exact ⟨m,htm,hm,fun a h => le_of_not_gt fun h' =>
    htm.not_ge (h.2 m (hinf a h'.le) h'.ne),hinf⟩

theorem reaches_before {a b : Ordinal.{0}} (ha : τ < a) (hab : a < b) (hb : MinT τ b) :
    ∃ δ, IsLh a δ ∧ δ < b := by
  have hn : ¬le1 a b := fun h => ha.not_ge (hb.2 a h hab.ne)
  obtain ⟨δ,hδ⟩ := exists_isLh_of_not_le1 hab.le hn
  exact ⟨δ,hδ,lt_of_not_ge (fun h => hn (le1_of_le hab.le h hδ.1))⟩

theorem next_mem (a : Ordinal.{0}) : InL (nextL a) := by
  have h : ({z | a < z ∧ InL z} : Set Ordinal.{0}).Nonempty := by
    refine ⟨_,?_,inL_opow_add_omega a⟩
    exact (lt_of_le_of_lt (le_refl a) (lt_add_of_pos_right a omega0_pos)).trans_le
      (right_le_opow _ one_lt_omega0)
  exact (csInf_mem h).2

theorem segment (hx : x < y) (hy : y < nextL x) : IsLh y y :=
  isLh_self_of_not_inL fun h => hy.not_ge (csInf_le' (show y ∈ {z | x < z ∧ InL z} from ⟨hx,h⟩))

theorem after {a δ : Ordinal.{0}} (ha : MinT τ a)
    (hr : (a = τ ∧ δ = τ) ∨ (τ < a ∧ IsLh a δ)) {y : Ordinal.{0}}
    (hy : δ < y) (hl : y < nextL δ) : MinT τ y := by
  have had : a ≤ δ := hr.elim (fun h => le_of_eq (h.1.trans h.2.symm)) (fun h => h.2.le)
  refine ⟨(ha.1.trans had).trans hy.le,fun b hby hne => ?_⟩
  have hlt := lt_of_le_of_ne (le1_le hby) hne
  rcases lt_or_ge b a with hba|hab
  · exact ha.2 b (le1_of_le hba.le (had.trans hy.le) hby) hba.ne
  rcases lt_or_ge δ b with hdb|hbd
  · exact (hlt.not_ge ((segment hdb (hlt.trans hl)).2 y hby)).elim
  rcases hr with h|h
  · exact hbd.trans h.2.le
  · have hay := le1_trans (le1_of_le hab hbd h.2.1) hby
    exact (hy.not_ge (h.2.2 y hay)).elim

theorem add_index (hb : BddAbove (MinSet τ)) {ξ δ : Ordinal.{0}} (ha : MinT τ (kap τ ξ))
    (hr : (kap τ ξ = τ ∧ δ = τ) ∨ (τ < kap τ ξ ∧ IsLh (kap τ ξ) δ)) :
    ∀ β, 0 < β → β < nextL δ →
      MinT τ (kap τ (ξ + β)) ∧ kap τ (ξ + β) = δ + β ∧ IsLh (δ + β) (δ + β) := by
  have had : kap τ ξ ≤ δ := hr.elim (fun h => le_of_eq (h.1.trans h.2.symm)) (fun h => h.2.le)
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hβ hl
    have hlt := lt_add_of_pos_right δ hβ
    have hu := (next_mem δ).1.add_lt (lt_nextL δ) hl
    have hm := after ha hr hlt hu
    have hmem : δ+β ∈ kapSet τ := by rw [kapSet_eq hb];exact Or.inl hm
    have hle : kap τ (ξ+β) ≤ δ+β := by
      apply enumOrd_le_of_forall_lt hmem
      intro i hi
      change kap τ i < _
      rcases le_or_gt i ξ with e|e
      · exact ((kap_strictMono τ).monotone e).trans_lt (had.trans_lt hlt)
      have hi' : i-ξ < β := (add_lt_add_iff_left ξ).mp (by
        rw [Ordinal.add_sub_cancel_of_le e.le];exact hi)
      have he := (ih _ hi' (pos_iff_ne_zero.mpr (Ordinal.sub_ne_zero_iff_lt.mpr e))
        (hi'.trans hl)).2.1
      rw [Ordinal.add_sub_cancel_of_le e.le] at he
      rw [he]
      exact (add_lt_add_iff_left _).mpr hi'
    have hd : δ < kap τ (ξ+β) := by
      have hx := kap_strictMono τ (lt_add_of_pos_right ξ hβ)
      have hm' : MinT τ (kap τ (ξ+β)) := by
        have he : kap τ (ξ+β) ∈ kapSet τ := enumOrd_mem (not_bddAbove_kapSet τ) _
        rw [kapSet_eq hb] at he
        exact he.resolve_right (fun h => (show sSup (MinSet τ) < _ from h).not_ge
          (hle.trans (le_csSup hb hm)))
      rcases hr with h|h
      · exact lt_of_eq_of_lt (h.2.trans h.1.symm) hx
      · exact lt_of_not_ge (fun hn =>
          h.1.not_ge (hm'.2 _ (le1_of_le hx.le hn h.2.1) hx.ne))
    have eq : kap τ (ξ+β) = δ+β := by
      refine hle.eq_or_lt.resolve_right fun he => ?_
      let z := kap τ (ξ+β)-δ
      have ez : δ+z = kap τ (ξ+β) := Ordinal.add_sub_cancel_of_le hd.le
      have hz : z < β := (add_lt_add_iff_left δ).mp (by rw [ez];exact he)
      have h' := (ih z hz (pos_iff_ne_zero.mpr (Ordinal.sub_ne_zero_iff_lt.mpr hd))
        (hz.trans hl)).2.1
      exact (kap_strictMono τ ((add_lt_add_iff_left ξ).mpr hz)).ne (h'.trans ez)
    exact ⟨eq.symm ▸ hm,eq,segment hlt hu⟩

theorem one_inside (x : Ordinal.{0}) : 1 < nextL x := by
  have h := next_mem x
  exact lt_of_le_of_ne (Order.one_le_iff_ne_zero.mpr h.1.2) (fun e => not_inL_one (e ▸ h))

theorem bound_index (hb : BddAbove (MinSet τ)) :
    MinT τ (kap τ (theta τ)) ∧ τ < kap τ (theta τ) ∧ ∀ z, kap τ (theta τ) ≤ z →
      le1 (kap τ (theta τ)) z := by
  obtain ⟨m,ht,hm,hmax,hinf⟩ := last_component hb
  obtain ⟨i,he,e⟩ := exists_kap_eq hb hm
  have hi : theta τ ≤ i := by
    have hi' : MinT τ (kap τ i) := e.symm ▸ hm
    refine csSup_le ⟨i,hi'⟩ fun j hj => (kap_strictMono τ).le_iff_le.mp ?_
    rw [e]
    exact hmax _ hj
  rw [le_antisymm hi he,e]
  exact ⟨hm,ht,hinf⟩

/-- **[W07b] Lemma 3.3 (d)**: "`θ_τ` is a limit ordinal in the domain of
`κ^τ`." -/
theorem kap_theta (hb : BddAbove (MinSet τ)) :
    MinT τ (kap τ (theta τ)) ∧ Order.IsSuccLimit (theta τ) := by
  obtain ⟨hm,ht,hf⟩ := bound_index hb
  have hpos : 0 < theta τ := (kap_strictMono τ).lt_iff_lt.mp (by rw [kap_zero hb]; exact ht)
  refine ⟨hm,not_isMin_iff.mpr ⟨0,hpos⟩,fun i hi => ?_⟩
  have hki := kap_strictMono τ hi.lt
  have hmi := minT_kap_of_lt hb hi.lt hm
  obtain ⟨δ,hd⟩ : ∃ δ, (kap τ i = τ ∧ δ = τ) ∨ (τ < kap τ i ∧ IsLh (kap τ i) δ) := by
    rcases hmi.1.eq_or_lt with e | h
    · exact ⟨τ,Or.inl ⟨e.symm,rfl⟩⟩
    obtain ⟨δ,hδ,_⟩ := reaches_before h hki hm
    exact ⟨δ,Or.inr ⟨h,hδ⟩⟩
  obtain ⟨_,he,hl⟩ := add_index hb hmi hd 1 zero_lt_one (one_inside δ)
  have htop : kap τ (theta τ) = δ+1 := by rw [← hi.succ_eq,Order.succ_eq_add_one,he]
  have hu := hf (kap τ (theta τ)+1) (lt_add_one _).le
  rw [htop] at hu
  exact (lt_add_one _).not_ge (hl.2 _ hu)
theorem minT_kap_of_le {τ ξ : Ordinal.{0}} (hb : BddAbove (MinSet τ)) (h : ξ ≤ theta τ) :
    MinT τ (kap τ ξ) := by
  rcases h.lt_or_eq with h | rfl
  · exact minT_kap_of_lt hb h (kap_theta hb).1
  · exact (kap_theta hb).1

/-- **[W07b] Lemma 3.3 (b)**: "`κ^τ_0 = τ`, and for every `α ∈ (0, τ^L)` we have
`κ^τ_α = τ + α = lh(κ^τ_α)`" (in particular `α` is in the domain of `κ^τ`). -/
theorem kap_small (hb : BddAbove (MinSet τ)) {ξ : Ordinal.{0}} (h0 : 0 < ξ)
    (hξ : ξ < nextL τ) : MinT τ (kap τ ξ) ∧ kap τ ξ = τ + ξ ∧ IsLh (τ + ξ) (τ + ξ) := by
  have hm : MinT τ (kap τ 0) := by rw [kap_zero hb];exact minT_self τ
  simpa using add_index hb hm (Or.inl ⟨kap_zero hb,rfl⟩) ξ h0 hξ

/-- **[W07b] Lemma 3.3 (c)**: "`κ^τ_{α+β} = lh(κ^τ_α) + β = lh(κ^τ_{α+β})` for all
`α ∈ (0, θ_τ)`, `β ∈ (0, lh(κ^τ_α)^L)`."  (The proof notes that for
`α ∈ (0, θ_τ)`, `κ^τ_α` is defined and not `<₁ ∞`, so `lh(κ^τ_α)` exists; and
`α + β` lies in the domain of `κ^τ`.) -/
theorem kap_add (hb : BddAbove (MinSet τ)) {ξ : Ordinal.{0}} (h0 : 0 < ξ)
    (hξ : ξ < theta τ) :
    ∃ δ, IsLh (kap τ ξ) δ ∧ ∀ β, 0 < β → β < nextL δ →
      MinT τ (kap τ (ξ + β)) ∧ kap τ (ξ + β) = δ + β ∧ IsLh (δ + β) (δ + β) := by
  have ht := kap_strictMono τ h0
  rw [kap_zero hb] at ht
  obtain ⟨δ,hd,_⟩ := reaches_before ht (kap_strictMono τ hξ) (kap_theta hb).1
  exact ⟨δ,hd,add_index hb (minT_kap_of_le hb hξ.le) (Or.inr ⟨ht,hd⟩)⟩

/-- **[W07b] Lemma 3.4 (b)**: "For `α ∈ (0, θ_τ]` such that `κ^τ_α ∈ P` we have
`κ^τ_α = α`." -/
theorem kap_principal (hb : BddAbove (MinSet τ)) {ξ : Ordinal.{0}}
    (h0 : 0 < ξ) (hξ : ξ ≤ theta τ) (hP : Pr (kap τ ξ)) : kap τ ξ = ξ := by
  refine le_antisymm (le_of_not_gt fun he => ?_) (le_kap τ ξ)
  have ht := kap_strictMono τ h0
  rw [kap_zero hb] at ht
  rcases le_or_gt ξ τ with e|e
  · have h := (kap_small hb h0 (e.trans_lt (lt_nextL τ))).2.1
    exact (hP.add_lt ht he).ne h.symm
  obtain ⟨a,ha,hm,hax⟩ := component e
  obtain ⟨δ,hd,hd'⟩ := reaches_before ha ((le1_le hax).trans_lt he) (minT_kap_of_le hb hξ)
  obtain ⟨i,_,hi⟩ := exists_kap_eq hb hm
  have hmi : MinT τ (kap τ i) := by rw [hi]; exact hm
  have hr : τ < kap τ i ∧ IsLh (kap τ i) δ := by rw [hi]; exact ⟨ha,hd⟩
  have hu := (add_index hb hmi (Or.inr hr) ξ h0 ((hd.2 _ hax).trans_lt (lt_nextL δ))).2.1
  have hle : kap τ ξ ≤ kap τ (i+ξ) := (kap_strictMono τ).monotone le_add_self
  rw [hu] at hle
  exact (hP.add_lt hd' he).not_ge hle

theorem lam_max (_hb : BddAbove (MinSet τ)) {i : Ordinal.{0}} (hi : i ≤ theta τ)
    (hr : le1 τ (kap τ i)) (hmax : ∀ j, j ≤ theta τ → le1 τ (kap τ j) → j ≤ i) :
    lam τ = i := by
  have h : i ∈ {ξ | ξ ≤ theta τ ∧ le1 τ (kap τ ξ)} := ⟨hi,hr⟩
  exact le_antisymm (csSup_le ⟨i,h⟩ fun j hj => hmax j hj.1 hj.2) (le_lam hi hr)

/-- **[W07b] Lemma 3.4 (a)**: "`λ_τ` in Definition 3.2 is an ordinal.  We therefore
have `λ_τ ≤ θ_τ`, `τ ≤₁ κ^τ_{λ_τ}`, `lh(τ) = lh(κ^τ_{λ_τ})`."  (`lh(τ) =
lh(κ^τ_{λ_τ})` includes the case that both are `∞`.) -/
theorem lam_spec (hb : BddAbove (MinSet τ)) :
    lam τ ≤ theta τ ∧ le1 τ (kap τ (lam τ)) ∧ ∀ β, IsLh τ β ↔ IsLh (kap τ (lam τ)) β := by
  by_cases hi : ∀ z, τ ≤ z → le1 τ z
  · obtain ⟨hm,_,hf⟩ := bound_index hb
    have he := lam_max hb le_rfl (hi _ hm.1) (fun _ h _ => h)
    rw [he]
    refine ⟨le_rfl,hi _ hm.1,fun β => iff_of_false (fun h => ?_) (fun h => ?_)⟩
    · exact (lt_add_one β).not_ge (h.2 _ (hi _ (h.le.trans (lt_add_one β).le)))
    · exact (lt_add_one β).not_ge (h.2 _ (hf _ (h.le.trans (lt_add_one β).le)))
  push Not at hi
  obtain ⟨z,hz,hn⟩ := hi
  obtain ⟨δ,hd⟩ := exists_isLh_of_not_le1 hz hn
  obtain ⟨a,ha,had,he⟩ : ∃ a, MinT τ a ∧ le1 a δ ∧ (a = δ ∨ τ < a) := by
    rcases hd.le.eq_or_lt with e | h
    · exact ⟨τ,minT_self τ,hd.1,Or.inl e⟩
    obtain ⟨a,h1,hm,h2⟩ := component h
    exact ⟨a,hm,h2,Or.inr h1⟩
  obtain ⟨i,hi,hia⟩ := exists_kap_eq hb ha
  have ht := le1_of_le ha.1 (le1_le had) hd.1
  have hia' : le1 τ (kap τ i) := by rwa [hia]
  have hl : lam τ = i := by
    refine lam_max hb hi hia' fun j hj htj => ?_
    by_contra! hij
    have haj := kap_strictMono τ hij
    rw [hia] at haj
    have hjd := hd.2 _ htj
    have han := (minT_kap_of_le hb hj).2 a (le1_of_le haj.le hjd had) haj.ne
    rcases he with e|e
    · exact haj.not_ge (hjd.trans e.ge)
    · exact e.not_ge han
  rw [hl,hia]
  refine ⟨hi,ht,fun β => ⟨fun h => ?_,fun h => ?_⟩⟩
  · rw [h.unique hd]
    exact ⟨had,fun y hy => hd.2 _ (le1_trans ht hy)⟩
  · exact ⟨le1_trans ht h.1, fun y hy => (hd.2 _ hy).trans (h.2 δ had)⟩

end

end Googology.Trans.PSS.Main
