import Googology.Trans.PoR.InaccPsi.R2.FiniteR1

/-!
# The short interval theorem for R₁⁺

Prove the statement of Wilken [W07b], Theorem 2.2, as recorded in CitedW.
For any offset t below ξ, the forward direction copies a and a+t to
arbitrarily large p and p+t below a. Separation of final exponents gives
the necessary bound. Conversely, for a finite sample choose t bounding
its offsets. Replace a by a sufficiently large principal p, keeping
the offsets. A finite bound for the fixed points of the sample ensures
that all relations across the cut are reflected as well as preserved.
-/

namespace Googology.Trans.PoR.InaccPsi.R2
open Ordinal Order

/-! ## `logend` -/

/-- `lg α = sup{k : ω^k ∣ α}`: for `α ≠ 0` the exponent of the last Cantor normal form term. -/
noncomputable def lg (a : Ordinal.{0}) : Ordinal.{0} := sSup {k : Ordinal.{0} | ω ^ k ∣ a}

theorem lg_bdd {a : Ordinal.{0}} (ha : a ≠ 0) : BddAbove {k : Ordinal.{0} | ω ^ k ∣ a} :=
  ⟨a, fun k hk => (right_le_opow k one_lt_omega0).trans (le_of_dvd ha hk)⟩

theorem le_lg {a k : Ordinal.{0}} (ha : a ≠ 0) (hk : ω ^ k ∣ a) : k ≤ lg a :=
  le_csSup (lg_bdd ha) hk

theorem lg_dvd {a : Ordinal.{0}} (ha : a ≠ 0) : ω ^ lg a ∣ a := by
  set S := {k : Ordinal.{0} | ω ^ k ∣ a} with hS
  have hbdd := lg_bdd ha
  have h0S : (0 : Ordinal.{0}) ∈ S := by
    show ω ^ (0 : Ordinal.{0}) ∣ a; rw [opow_zero]; exact one_dvd a
  have hne : S.Nonempty := ⟨0, h0S⟩
  by_contra hnd
  have hsS : lg a ∉ S := hnd
  have hlim : IsSuccLimit (lg a) := by
    rcases zero_or_succ_or_isSuccLimit (lg a) with h0 | ⟨t, ht⟩ | hlim
    · exact absurd (by rw [h0]; exact h0S) hsS
    · have htl : t < lg a := by rw [← ht]; exact lt_succ t
      obtain ⟨k', hk'S, htk'⟩ := (lt_csSup_iff hbdd hne).1 htl
      have hk'le : k' ≤ lg a := le_csSup hbdd hk'S
      have : lg a ≤ k' := by rw [← ht]; exact succ_le_of_lt htk'
      exact absurd (le_antisymm hk'le this ▸ hk'S) hsS
    · exact hlim
  set b := ω ^ lg a with hb
  have hb0 : b ≠ 0 := (opow_pos _ omega0_pos).ne'
  set r := a % b with hr
  have hr0 : r ≠ 0 := fun h => hnd (dvd_of_mod_eq_zero h)
  have hrb : r < b := mod_lt a hb0
  obtain ⟨t, htc, hrt⟩ := (lt_opow_of_isSuccLimit omega0_pos.ne' hlim).1 hrb
  obtain ⟨k, hkS, htk⟩ := (lt_csSup_iff hbdd hne).1 htc
  have hkc : k ≤ lg a := le_csSup hbdd hkS
  have hkb : ω ^ k ∣ b := opow_dvd_opow ω hkc
  have hdl : ω ^ k ∣ b * (a / b) + r := by rw [hr, div_add_mod]; exact hkS
  have hdr : ω ^ k ∣ r := (dvd_add_iff (hkb.mul_right _)).1 hdl
  have hle := le_of_dvd hr0 hdr
  have : r < ω ^ k := hrt.trans ((opow_lt_opow_iff_right one_lt_omega0).2 htk)
  exact absurd hle (not_le.2 this)

theorem le_lg_iff {a : Ordinal.{0}} (ha : a ≠ 0) (k : Ordinal.{0}) : k ≤ lg a ↔ ω ^ k ∣ a :=
  ⟨fun h => (opow_dvd_opow ω h).trans (lg_dvd ha), le_lg ha⟩

theorem lg_le {a : Ordinal.{0}} (ha : a ≠ 0) : lg a ≤ a :=
  (right_le_opow _ one_lt_omega0).trans (le_of_dvd ha (lg_dvd ha))

theorem lg_nat {n : ℕ} (hn : n ≠ 0) : lg (n : Ordinal.{0}) = 0 := by
  have hn' : (n : Ordinal.{0}) ≠ 0 := by exact_mod_cast hn
  by_contra h0
  have h1 : (1 : Ordinal.{0}) ≤ lg n := one_le_iff_ne_zero.2 h0
  have hd := (le_lg_iff hn' 1).1 h1
  rw [opow_one] at hd
  exact absurd (le_of_dvd hn' hd) (not_le.2 (natCast_lt_omega0 n))

theorem lg_omega : lg (ω : Ordinal.{0}) = 1 := by
  have hω : (ω : Ordinal.{0}) ≠ 0 := omega0_pos.ne'
  refine le_antisymm ?_ ((le_lg_iff hω 1).2 (by rw [opow_one]))
  by_contra hlt
  have h2 : (1 : Ordinal.{0}) + 1 ≤ lg ω := add_one_le_of_lt (not_le.1 hlt)
  have hd := (le_lg_iff hω _).1 h2
  rw [opow_add, opow_one] at hd
  exact absurd (le_of_dvd hω hd)
    (not_le.2 (lt_mul_of_one_lt_right omega0_pos one_lt_omega0))

theorem lg_sep {a : Ordinal.{0}} (ha : a ≠ 0) :
    ∃ β0 < a, ∀ β, β0 < β → β < a → lg β < lg a := by
  set b := ω ^ lg a with hb
  have hb0 : 0 < b := opow_pos _ omega0_pos
  have hab : a = b * (a / b) := (div_mul_cancel hb0.ne' (lg_dvd ha)).symm
  set q := a / b with hq
  have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hab; exact ha hab
  have hqω : ¬ ω ∣ q := by
    rintro ⟨q', hq'⟩
    have hd : ω ^ (lg a + 1) ∣ a := by
      refine ⟨q', ?_⟩
      rw [← succ_eq_add_one, opow_succ, ← hb, mul_assoc, ← hq', ← hab]
    exact absurd (le_lg ha hd) (not_le.2 (lt_add_one _))
  obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 := by
    rcases zero_or_succ_or_isSuccLimit q with h0 | ⟨t, ht⟩ | hlim
    · exact absurd h0 hq0
    · exact ⟨t, by rw [← ht, succ_eq_add_one]⟩
    · exact absurd (isSuccPrelimit_iff_omega0_dvd.1 hlim.isSuccPrelimit) hqω
  refine ⟨b * q', ?_, fun β hνβ hβa => ?_⟩
  · rw [hab, hq', mul_add_one]; exact lt_add_of_pos_right _ hb0
  · have hβ0 : β ≠ 0 := (lt_of_le_of_lt zero_le hνβ).ne'
    by_contra hge
    have hd : b ∣ β := (le_lg_iff hβ0 _).1 (not_lt.1 hge)
    obtain ⟨p, rfl⟩ := hd
    have h1 : q' < p := (mul_lt_mul_iff_right₀ hb0).1 hνβ
    have h2 : p < q' + 1 := by
      have := hβa; rw [hab, hq'] at this; exact (mul_lt_mul_iff_right₀ hb0).1 this
    exact absurd (lt_add_one_iff.1 h2) (not_le.2 h1)

theorem lg_dense {a k : Ordinal.{0}} (ha : a ≠ 0) (hk : k < lg a) :
    ∀ ν < a, ∃ β, ν < β ∧ β < a ∧ k ≤ lg β := by
  intro ν hν
  set b := ω ^ k with hb
  have hb0 : 0 < b := opow_pos _ omega0_pos
  obtain ⟨Q, hQ⟩ := (le_lg_iff ha (k + 1)).1 (add_one_le_of_lt hk)
  rw [← succ_eq_add_one, opow_succ, ← hb, mul_assoc] at hQ
  have hQ0 : Q ≠ 0 := by intro h0; rw [h0, mul_zero, mul_zero] at hQ; exact ha hQ
  have hlimQ : IsSuccLimit (ω * Q) := isSuccLimit_mul_left isSuccLimit_omega0 (pos_iff_ne_zero.2 hQ0)
  have hp : ν / b < ω * Q := (lt_mul_iff_div_lt hb0.ne').1 (by rw [← hQ]; exact hν)
  have hβ0 : b * (ν / b + 1) ≠ 0 := (mul_pos hb0 (lt_of_le_of_lt zero_le (lt_add_one _))).ne'
  refine ⟨b * (ν / b + 1), ?_, ?_, (le_lg_iff hβ0 k).2 (dvd_mul_right b _)⟩
  · have := lt_mul_succ_div ν hb0.ne'; rwa [succ_eq_add_one] at this
  · rw [hQ]; exact (mul_lt_mul_iff_right₀ hb0).2 (hlimQ.add_one_lt hp)

namespace ShortInterval

variable {a p t x y z u v w : Ordinal.{0}}

inductive Pair (a p t : Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} → Prop
  | low (x : Ordinal.{0}) (h : x < p) (e : le1R x a ↔ le1R x p) : Pair a p t x x
  | high (r : Ordinal.{0}) (h : r ≤ t) : Pair a p t (a+r) (p+r)

theorem mono (hp : p < a) (hx : Pair a p t x u) (hy : Pair a p t y v) (h : x < y) :
    u < v := by
  cases hx with
  | low x hxp ex =>
    cases hy with
    | low => exact h
    | high => exact hxp.trans_le le_self_add
  | high r hr =>
    cases hy with
    | low y hyp ey => exact (not_lt_of_ge le_self_add (h.trans (hyp.trans hp))).elim
    | high => exact (add_lt_add_iff_left _).mpr ((add_lt_add_iff_left _).mp h)

theorem add (ha : Indec a) (hi : Indec p) (hp : p < a) (ht : t < p)
    (hx : Pair a p t x u) (hy : Pair a p t y v) (hz : Pair a p t z w) :
    x + y = z ↔ u + v = w := by
  cases hx with
  | low x hxp ex =>
    cases hy with
    | low y hyp ey =>
      cases hz with
      | low => rfl
      | high =>
        have h := hi.add_lt hxp hyp
        exact iff_of_false (lt_of_lt_of_le (h.trans hp) le_self_add).ne
          (lt_of_lt_of_le h le_self_add).ne
    | high s hs =>
      rw [← add_assoc, ← add_assoc, ha.add_eq (hxp.trans hp), hi.add_eq hxp]
      cases hz with
      | low z hzp ez =>
        exact iff_of_false (lt_of_lt_of_le (hzp.trans hp) le_self_add).ne'
          (lt_of_lt_of_le hzp le_self_add).ne'
      | high => rw [add_right_inj, add_right_inj]
  | high r hr =>
    cases hz with
    | low z hzp ez =>
      exact iff_of_false (lt_of_lt_of_le (hzp.trans hp) (le_self_add.trans le_self_add)).ne'
        (lt_of_lt_of_le hzp (le_self_add.trans le_self_add)).ne'
    | high s hs =>
      cases hy with
      | low => rw [add_assoc, add_assoc, add_right_inj, add_right_inj]
      | high b hb =>
        have hsp := hs.trans_lt ht
        rw [add_assoc, add_assoc, add_right_inj, add_right_inj]
        exact iff_of_false (lt_of_lt_of_le (hsp.trans hp) (le_self_add.trans le_add_self)).ne'
          (lt_of_lt_of_le hsp (le_self_add.trans le_add_self)).ne'

theorem cross (hxa : x < a) (ha : le1R a (a+t)) (hr : u ≤ t) :
    le1R x (a+u) ↔ le1R x a :=
  ⟨le1R_of_le hxa.le le_self_add,fun h =>
    le1R_trans h (le1R_of_le le_self_add ((add_le_add_iff_left _).mpr hr) ha)⟩

theorem inside (ht : t < a) (ha : le1R a (a+t)) (hr : u ≤ t) (hs : v ≤ t) :
    le1R (a+u) (a+v) ↔ (u = v ∨ u = 0) := by
  constructor
  · intro h
    rcases eq_or_lt_of_le ((add_le_add_iff_left a).mp (le1R_le h)) with e | e
    · exact .inl e
    right
    by_contra hn
    have hlt := lt_add_of_pos_right a (pos_iff_ne_zero.mpr hn)
    exact le1R_indec h ((add_lt_add_iff_left _).mpr e)
      (.inr ⟨a,u,hlt,(hr.trans_lt ht).trans hlt,rfl⟩)
  · rintro (rfl | rfl)
    · exact le1R_refl _
    · rw [add_zero]
      exact le1R_of_le le_self_add ((add_le_add_iff_left _).mpr hs) ha

theorem rel (hp : p < a) (ht : t < p) (ha : le1R a (a+t)) (hi : le1R p (p+t))
    (hx : Pair a p t x u) (hy : Pair a p t y v) : le1R x y ↔ le1R u v := by
  cases hx with
  | low x hl e =>
    cases hy with
    | low => rfl
    | high r hr => rw [cross (hl.trans hp) ha hr, cross hl hi hr,e]
  | high r hr =>
    cases hy with
    | low y hl e =>
      exact iff_of_false (fun h => ((hl.trans hp).trans_le le_self_add).not_ge (le1R_le h))
        (fun h => (hl.trans_le le_self_add).not_ge (le1R_le h))
    | high s hs => rw [inside (ht.trans hp) ha hr hs,inside ht hi hr hs]

theorem barrier (hl : IsSuccLimit a) (x : Ordinal.{0}) :
    ∃ d < a, ∀ p, d < p → p < a → x < a → x < p ∧ (le1R x a ↔ le1R x p) := by
  by_cases hx : x < a
  · by_cases hr : le1R x a
    · exact ⟨x,hx,fun _ xp pa _ => ⟨xp, iff_of_true hr (le1R_of_le xp.le pa.le hr)⟩⟩
    · have hb : ¬ ∀ b, x ≤ b → b < a → le1R x b :=
        fun h => hr (le1R_limit hl hx h)
      push Not at hb
      obtain ⟨b,hxb,hba,hb⟩ := hb
      exact ⟨b,hba,fun _ bp _ _ => ⟨hxb.trans_lt bp,
        iff_of_false hr (fun h => hb (le1R_of_le hxb bp.le h))⟩⟩
  · exact ⟨0,pos_iff_ne_zero.mpr (Ordinal.isSuccLimit_iff.mp hl).1,fun _ _ _ h => (hx h).elim⟩

theorem bound {ξ : Ordinal.{0}} (hl : IsSuccLimit a) (hξ : 0 < ξ)
    (X : Finset Ordinal.{0}) (hX : ∀ x ∈ X, x < a+ξ) :
    ∃ d < a, ∃ t < ξ, ∀ p, d < p → p < a → ∀ x ∈ X,
      (x < p ∧ (le1R x a ↔ le1R x p)) ∨ (a ≤ x ∧ x-a ≤ t) := by
  induction X using Finset.induction_on with
  | empty =>
    exact ⟨0,pos_iff_ne_zero.mpr (Ordinal.isSuccLimit_iff.mp hl).1,0,hξ,by simp⟩
  | @insert x X hn ih =>
    obtain ⟨d,hd,t,ht,h⟩ := ih (fun _ hy => hX _ (Finset.mem_insert_of_mem hy))
    obtain ⟨b,hb,h'⟩ := barrier hl x
    have hxa : x-a < ξ := by
      by_cases he : a ≤ x
      · rw [← add_lt_add_iff_left a, Ordinal.add_sub_cancel_of_le he]
        exact hX _ (by simp)
      · rw [Ordinal.sub_eq_zero_iff_le.mpr (le_of_not_ge he)]
        exact hξ
    refine ⟨max d b,max_lt hd hb,max t (x-a),max_lt ht hxa,fun p hp pa y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rcases lt_or_ge y a with he | he
      · exact .inl (h' p (max_lt_iff.mp hp).2 pa he)
      · exact .inr ⟨he,le_max_right _ _⟩
    · exact (h p (max_lt_iff.mp hp).1 pa y hy).imp_right fun ⟨hy,hyt⟩ =>
        ⟨hy,hyt.trans (le_max_left _ _)⟩

theorem lift {ξ : Ordinal.{0}} (hl : IsSuccLimit a) (ha : Indec a)
    (hξ : 0 < ξ) (hξa : ξ ≤ a) (hs : ∀ t < ξ, le1R a (a+t))
    (hd : ∀ t < ξ, ∀ d < a, ∃ p, d < p ∧ p < a ∧ Indec p ∧ le1R p (p+t)) :
    le1R a (a+ξ) := by
  refine (le1R_iff a _).mpr ⟨le_self_add,fun X hX => ?_⟩
  obtain ⟨d,hd',t,ht,h⟩ := bound hl hξ X hX
  obtain ⟨p,hp,hpa,hi,hp'⟩ := hd t ht (max t d) (max_lt (ht.trans_le hξa) hd')
  obtain ⟨htp,hdp⟩ := max_lt_iff.mp hp
  let f (x : Ordinal.{0}) := if x < a then x else p+(x-a)
  have H (x : Ordinal.{0}) (hx : x ∈ X) : Pair a p t x (f x) := by
    rcases h p hdp hpa x hx with ⟨hxp,he⟩|⟨hax,hxt⟩
    · rw [show f x = x from if_pos (hxp.trans hpa)]
      exact .low x hxp he
    · rw [show f x = p+(x-a) from if_neg hax.not_gt]
      have he := Pair.high (a := a) (p := p) _ hxt
      rwa [Ordinal.add_sub_cancel_of_le hax] at he
  refine ⟨f,?_,fun x _ hx => if_pos hx,fun x hx y hy => mono hpa (H x hx) (H y hy),
    fun x hx y hy z hz => add ha hi hpa htp (H x hx) (H y hy) (H z hz),
    fun x hx y hy => rel hpa htp (hs t ht) hp' (H x hx) (H y hy)⟩
  intro x hx
  rcases h p hdp hpa x hx with ⟨hxp,_⟩ | ⟨hax,hxt⟩
  · simp [f,hxp.trans hpa]
  · rw [show f x = p+(x-a) from if_neg hax.not_gt]
    exact ha.add_lt hpa (hxt.trans_lt (htp.trans hpa))

theorem as_power (ha : Indec a) : ∃ e : Ordinal.{0}, a = ω ^ e := by
  obtain ⟨e,he⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp
    (indec_iff.mp ha).2).resolve_left ha.ne_zero
  exact ⟨e,he.symm⟩

theorem approx {ξ : Ordinal.{0}} (h : le1R a (a+ξ)) (hξ : ξ ≤ a) (ht : t < ξ)
    (d : Ordinal.{0}) (hd : d < a) :
    ∃ p, d < p ∧ p < a ∧ t < p ∧ Indec p ∧ le1R p (p+t) := by
  have haξ := lt_add_of_pos_right a (zero_le.trans_lt ht)
  have ht' := ht.trans_le hξ
  have hc := max_lt hd ht'
  by_cases hz : t = 0
  · obtain ⟨p,hp,hpa,hpi⟩ := (le1R_lim_P h haξ).2 _ hc
    exact ⟨p,(max_lt_iff.mp hp).1,hpa,(max_lt_iff.mp hp).2,hpi,by rw [hz,add_zero]; exact le1R_refl _⟩
  have h0 := pos_iff_ne_zero.mpr hz
  have hat := (add_lt_add_iff_left a).mpr ht
  obtain ⟨f,hf,hfix,hm,hadd,hrel⟩ := ((le1R_iff _ _).mp h).2 {d,t,a,a+t}
    (by simp [hd.trans haξ,ht'.trans haξ,haξ,hat])
  have hd' := hm (show d ∈ ({d,t,a,a+t} : Finset Ordinal.{0}) by simp) (by simp) hd
  have ht'' := hm (show t ∈ ({d,t,a,a+t} : Finset Ordinal.{0}) by simp) (by simp) ht'
  rw [hfix d (by simp) hd] at hd'
  rw [hfix t (by simp) ht'] at ht''
  have e := (hadd a (by simp) t (by simp) (a+t) (by simp)).mp rfl
  rw [hfix t (by simp) ht'] at e
  have he := (hrel a (by simp) (a+t) (by simp)).mp (le1R_of_le le_self_add hat.le h)
  rw [← e] at he
  exact ⟨f a,hd',hf _ (by simp),ht'',le1R_indec he (lt_add_of_pos_right _ h0),he⟩

theorem dense {e : Ordinal.{0}} (he : e ≠ 0) (ht : t < lg e) (hd : x < ω ^ e) :
    ∃ b, b ≠ 0 ∧ x < ω ^ b ∧ ω ^ b < ω ^ e ∧ t ≤ lg b := by
  have hc : log ω x < e := by
    by_cases h : x = 0
    · rw [h,log_zero_right]
      exact pos_iff_ne_zero.mpr he
    · exact (lt_opow_iff_log_lt one_lt_omega0 h).mp hd
  obtain ⟨b,hb,hbe,htb⟩ := lg_dense he ht _ hc
  refine ⟨b,(zero_le.trans_lt hb).ne',?_,(opow_lt_opow_iff_right one_lt_omega0).mpr hbe,htb⟩
  by_cases h : x = 0
  · rw [h]; exact opow_pos b omega0_pos
  · exact (lt_opow_iff_log_lt one_lt_omega0 h).mpr hb

end ShortInterval

open ShortInterval in
theorem le1R_thm22 {a ξ : Ordinal.{0}} (h0 : 0 < ξ) (hξ : ξ ≤ a) :
    le1R a (a + ξ) ↔ ∃ a' : Ordinal.{0}, a' ≠ 0 ∧ a = ω ^ a' ∧ ξ ≤ lg a' := by
  induction ξ using WellFoundedLT.induction generalizing a with
  | ind ξ ih =>
    constructor
    · intro h
      have ht := lt_add_of_pos_right a h0
      obtain ⟨e,rfl⟩ := as_power (le1R_indec h ht)
      have he : e ≠ 0 := by
        intro e0
        obtain ⟨p,hp,hpa,_⟩ := (le1R_lim_P h ht).2 0 (opow_pos _ omega0_pos)
        rw [e0,opow_zero] at hpa
        exact hpa.not_ge (one_le_iff_pos.mpr hp)
      refine ⟨e,he,rfl,?_⟩
      by_contra! hlt
      obtain ⟨c,hc,hsep⟩ := lg_sep he
      obtain ⟨p,hcp,hpa,htp,hpi,hp⟩ := approx h hξ hlt (ω ^ c)
        ((opow_lt_opow_iff_right one_lt_omega0).mpr hc)
      suffices ∃ b : Ordinal.{0}, p = ω ^ b ∧ lg e ≤ lg b by
        obtain ⟨b,rfl,hb⟩ := this
        exact (hsep b ((opow_lt_opow_iff_right one_lt_omega0).mp hcp)
          ((opow_lt_opow_iff_right one_lt_omega0).mp hpa)).not_ge hb
      rcases eq_or_lt_of_le (zero_le (a := lg e)) with hz | hz
      · obtain ⟨b,hb⟩ := as_power hpi
        exact ⟨b,hb,hz ▸ zero_le⟩
      · obtain ⟨b,_,hb,htb⟩ := (ih _ hlt hz htp.le).mp hp
        exact ⟨b,hb,htb⟩
    · rintro ⟨e,he,rfl,hξe⟩
      have step (t : Ordinal.{0}) (ht : t < ξ) {b : Ordinal.{0}}
          (hb : b ≠ 0) (htb : t ≤ lg b) (hle : t ≤ ω ^ b) : le1R (ω ^ b) (ω ^ b+t) := by
        by_cases hz : t = 0
        · rw [hz,add_zero]; exact le1R_refl _
        · exact (ih t ht (pos_iff_ne_zero.mpr hz) hle).mpr ⟨b,hb,rfl,htb⟩
      apply ShortInterval.lift (isSuccLimit_opow_left isSuccLimit_omega0 he) (indec_opow _)
        h0 hξ (fun t ht => step t ht he (ht.le.trans hξe) (ht.le.trans hξ))
      intro t ht d hd
      obtain ⟨b,hb,hdb,hbe,htb⟩ := ShortInterval.dense he (ht.trans_le hξe)
        (max_lt hd (ht.trans_le hξ))
      exact ⟨_,(max_lt_iff.mp hdb).1,hbe,indec_opow _,step t ht hb htb
        (max_lt_iff.mp hdb).2.le⟩
#print axioms le1R_thm22

def InE (a : Ordinal.{0}) : Prop := ω ^ a = a

theorem le1R_two_iff {a : Ordinal.{0}} (h : 0 < a) : le1R a (a * 2) ↔ InE a := by
  rw [show (2 : Ordinal.{0}) = 1 + 1 from one_add_one_eq_two.symm, mul_add, mul_one,
    le1R_thm22 h le_rfl]
  constructor
  · rintro ⟨e,he,ha,hl⟩
    have eqa : a = e :=
      le_antisymm (hl.trans (lg_le he)) ((right_le_opow e one_lt_omega0).trans_eq ha.symm)
    exact (congrArg (fun x : Ordinal.{0} => ω ^ x) eqa).trans ha.symm
  · intro he
    refine ⟨a,h.ne',Eq.symm he,le_lg h.ne' ?_⟩
    change ω ^ a = a at he
    rw [he]

#print axioms le1R_two_iff

end Googology.Trans.PoR.InaccPsi.R2
