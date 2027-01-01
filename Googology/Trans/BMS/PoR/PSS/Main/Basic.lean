import Googology.Trans.BMS.PoR.PSS.Main.Cited

/-!
# Basic consequences of the component analysis and cited facts on `≤₁`

See Components for the enumeration and reach lemmas.

* `IsLh`: the reach is unique (`IsLh.unique`), and `α ≤₁ β` iff `β ∈ [α, lh α]`
  (`IsLh.le1_iff`, [W07b] Lemma 2.1 (b), (c)).
* An ordinal outside `L` reaches only itself (`isLh_self_of_not_inL`); sums and
  `0`, `1` are outside `L`.
* `logend (β + ω^γ) = γ` when `ω^γ ∣ β` (`logend_add_opow`).
* `β < β^L` (`lt_nextL`).
* The enumeration `kap τ`: strictly increasing, its domain is `[0, θ_τ]`
  (`minT_kap_of_le`), and it is onto the `τ`-`≤₁`-minimal ordinals
  (`exists_kap_eq`); `λ_τ` is the largest `λ ≤ θ_τ` with `τ ≤₁ κ^τ_λ`
  (`le_lam`).
* For `α < T¹ ∩ Ω_1` the `α`-`≤₁`-minimal ordinals form a set
  (`bddAbove_minSet`), and every `α < T¹ ∩ Ω_1` has a reach
  (`exists_isLh`).
-/

namespace Googology.Trans.PSS.Main

open TR Ordinal Order

/-! ## `≤₁` -/

theorem pr_one : Pr 1 := by
  have := pr_opow 0
  rwa [opow_zero] at this

/-! ## `logend` -/

theorem opow_dvd_add {β γ δ : Ordinal.{0}} (hβ : ω ^ γ ∣ β) (hδ : ω ^ γ ∣ δ) :
    ω ^ γ ∣ β + δ := (dvd_add_iff hβ).mpr hδ

/-- `logend (β + ω^γ) = γ` when `ω^γ` divides `β` (the last summand of the Cantor
normal form of `β + ω^γ` is `ω^γ`). -/
theorem logend_add_opow {β γ : Ordinal.{0}} (hβ : ω ^ γ ∣ β) : logend (β + ω ^ γ) = γ := by
  have hne : β + ω ^ γ ≠ 0 := by
    intro h
    have := (add_eq_zero_iff.mp h).2
    exact (opow_pos γ omega0_pos).ne' this
  unfold logend
  rw [if_neg hne]
  obtain ⟨b, hb⟩ := hβ
  have hsum : β + ω ^ γ = ω ^ γ * (b + 1) := by rw [mul_add, mul_one, hb]
  apply le_antisymm
  · apply csSup_le ⟨γ, opow_dvd_add ⟨b, hb⟩ (dvd_refl _)⟩
    intro δ hδ
    by_contra hlt
    push Not at hlt
    have h1 : ω ^ (γ + 1) ∣ β + ω ^ γ :=
      dvd_trans (opow_dvd_opow ω (Order.add_one_le_iff.mpr hlt)) hδ
    rw [hsum, opow_add, opow_one] at h1
    obtain ⟨c, hc⟩ := h1
    rw [mul_assoc] at hc
    have hc' : b + 1 = ω * c := mul_left_cancel₀ (opow_pos γ omega0_pos).ne' hc
    have hpl : IsSuccPrelimit (b + 1) := isSuccPrelimit_iff_omega0_dvd.mpr ⟨c, hc'⟩
    rw [← Order.succ_eq_add_one] at hpl
    exact Order.not_isSuccPrelimit_succ b hpl
  · apply le_csSup
    · refine ⟨β + ω ^ γ, fun δ hδ => ?_⟩
      exact le_trans (right_le_opow δ one_lt_omega0) (Ordinal.le_of_dvd hne hδ)
    · exact opow_dvd_add ⟨b, hb⟩ (dvd_refl _)

/-! ## `T¹ ∩ Ω_1` -/

theorem mem_T1set_succ {v : Ordinal.{0}} (hv : v ∈ T1set) : v + 1 ∈ T1set := by
  obtain ⟨u, hu, hlt, rfl⟩ := hv
  refine ⟨u ++ [TR.one], ?_, ?_, ?_⟩
  · refine ⟨fun p hp => ?_, ?_⟩
    · rcases List.mem_append.mp hp with hp | hp
      · exact hu.1 p hp
      · rw [List.mem_singleton.mp hp]; exact nfp_one
    · rw [List.pairwise_append]
      refine ⟨hu.2, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton.mp hb, val_one]
      exact one_le_val (hu.1 a ha)
  · rw [valS_append, valS_single, val_one]
    exact (isSuccLimit_Om_succ 0).succ_lt hlt |> fun h => by rwa [Order.succ_eq_add_one] at h
  · rw [valS_append, valS_single, val_one]

theorem bddAbove_T1set : BddAbove T1set := ⟨Om 1, fun _ ⟨_, _, hlt, e⟩ => e ▸ hlt.le⟩

theorem lt_T1bound_of_mem {v : Ordinal.{0}} (hv : v ∈ T1set) : v < T1bound :=
  lt_of_lt_of_le (Order.lt_add_one_iff.mpr le_rfl) (le_csSup bddAbove_T1set (mem_T1set_succ hv))

/-- For `α < T¹ ∩ Ω_1`, `lh(α)` exists. -/
theorem exists_isLh {α : Ordinal.{0}} (h : α < T1bound) : ∃ δ, IsLh α δ := by
  rcases le_or_gt α 1 with h1 | h1
  · rcases h1.lt_or_eq with h0 | rfl
    · rw [Order.lt_one_iff.mp h0]; exact ⟨0, isLh_self_of_not_inL not_inL_zero⟩
    · exact ⟨1, isLh_self_of_not_inL not_inL_one⟩
  · obtain ⟨β, hβ, hn⟩ := not_lt1_infty h1 h
    exact exists_isLh_of_not_le1 hβ hn

/-- For `τ < T¹ ∩ Ω_1` the `τ`-`≤₁`-minimal ordinals are at most `T¹ ∩ Ω_1`. -/
theorem bddAbove_minSet {τ : Ordinal.{0}} (h : τ < T1bound) : BddAbove (MinSet τ) := by
  refine ⟨T1bound, fun γ hγ => ?_⟩
  by_contra hlt
  push Not at hlt
  have := hγ.2 T1bound (le1_T1bound hlt.le) hlt.ne
  exact absurd h (not_lt.mpr this)

end Googology.Trans.PSS.Main
