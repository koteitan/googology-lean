import Googology.Trans.BMS.PoR.PSS.TR.Ops

/-!
# Initial segment of countable Wilken terms

At level zero no parameter is possible. Erasing the parameter type in
the minimality criterion therefore gives an ordinary term. The least
missing ordinal would be additive principal. Applying minimality to the
first principal term above the gap then gives a contradiction.
-/

namespace Googology.Trans.PSS.TR
open Ordinal Order

namespace Segment

def erase : PT → WP
  | .prm _ => .th 0 []
  | .th m a => .th m (a.map erase)

theorem lvl (p : PT) : (erase p).lvl = p.lvl := by cases p <;> simp [PT.lvl, erase]

theorem sum_eq {a : List PT} (h : ∀ p ∈ a, (erase p).val = p.val) :
    WP.valS (a.map erase) = PT.valS a := by
  induction a with
  | nil => simp [PT.valS]
  | cons p a ih =>
    rw [List.map_cons, WP.valS_cons, PT.valS, h _ (by simp), ih (fun q hq => h q (by simp [hq]))]

theorem erase_nf {p : PT} (h : PNF 0 p) : NFP (erase p) ∧ (erase p).val = p.val := by
  induction h with
  | prm ha _ hn => exact (hn (Order.lt_one_iff.mp ha)).elim
  | @th m a _ hl hd ih =>
    have e := sum_eq (a := a) (fun p hp => (ih p hp).2)
    rw [erase]
    refine ⟨.th ?_ ?_ ?_, by rw [WP.val_th, e, PT.val]⟩
    · simp only [List.forall_mem_map]; exact fun p hp => (ih p hp).1
    · simp only [List.forall_mem_map, lvl]; exact hl
    · rw [List.pairwise_map]
      exact hd.imp_of_mem fun hp hq h => by simpa only [(ih _ hp).2, (ih _ hq).2] using h

theorem erase_sum {a : List PT} (ha : PNFS 0 a) :
    NFS (a.map erase) ∧ WP.valS (a.map erase) = PT.valS a := by
  have ih := fun p hp => erase_nf (ha.1 p hp)
  refine ⟨⟨?_,?_⟩,sum_eq (fun p hp => (ih p hp).2)⟩
  · simp only [List.forall_mem_map]; exact fun p hp => (ih p hp).1
  · rw [List.pairwise_map]
    exact ha.2.imp_of_mem fun hp hq h => by simpa only [(ih _ hp).2, (ih _ hq).2] using h

theorem star_aux {θ : Ordinal.{0}} {a : List PT}
    (ih : ∀ p ∈ a, (∀ s ∈ PT.starP 0 p, s.val < θ) → ∀ s ∈ starP 0 (erase p), s.val < θ)
    (h : ∀ s ∈ PT.starS 0 a, s.val < θ) :
    ∀ s ∈ starS 0 (a.map erase), s.val < θ := by
  induction a with
  | nil => simp
  | cons p a ind =>
    rw [PT.starS, List.forall_mem_append] at h
    rw [List.map_cons, starS_cons, List.forall_mem_append]
    exact ⟨ih _ (by simp) h.1, ind (fun q hq => ih q (by simp [hq])) h.2⟩

theorem erase_star {θ : Ordinal.{0}} {p : PT} (hp : PNF 0 p) :
    (∀ s ∈ PT.starP 0 p, s.val < θ) → ∀ s ∈ starP 0 (erase p), s.val < θ := by
  induction hp with
  | prm ha _ hn => exact (hn (Order.lt_one_iff.mp ha)).elim
  | @th m a hn hl hd ih =>
    have he := (erase_nf (PNF.th hn hl hd)).2
    rw [erase] at he ⊢
    cases m with
    | zero =>
      simp only [PT.starP, starP, lt_self_iff_false, ↓reduceIte, List.forall_mem_cons, he]
      exact fun h => ⟨h.1,star_aux ih h.2⟩
    | succ k =>
      simp only [PT.starP, starP, Nat.not_lt_zero, Nat.succ_ne_zero, ↓reduceIte]
      exact star_aux ih

def Represented (x : Ordinal.{0}) : Prop := ∃ u, NFS u ∧ WP.valS u = x

theorem principal {β : Ordinal.{0}} (hβ : ¬ Represented β) (ih : ∀ x < β, Represented x) :
    IsPrincipal (· + ·) β := by
  intro x y hx hy
  by_contra! he
  have hsub : β - x ≤ y := by
    apply (add_le_add_iff_left x).mp
    rwa [Ordinal.add_sub_cancel_of_le hx.le]
  obtain ⟨a,ha,rfl⟩ := ih x hx
  obtain ⟨b,hb,eb⟩ := ih _ (hsub.trans_lt hy)
  obtain ⟨h,e⟩ := addS_spec ha hb
  exact hβ ⟨_,h,e.trans (by rw [eb,Ordinal.add_sub_cancel_of_le hx.le])⟩

theorem member_le {q : WP} {a : List WP} (hq : q ∈ a) : q.val ≤ WP.valS a := by
  induction a with
  | nil => simp at hq
  | cons p a ih =>
    rw [WP.valS_cons]
    rcases List.mem_cons.mp hq with rfl|h
    · exact le_self_add
    · exact (ih h).trans le_add_self

theorem no_gap {β : Ordinal.{0}} (hβ : ¬ Represented β) (h0 : 0 < β)
    (hp : IsPrincipal (· + ·) β) {x : List WP} (hx : NFS x)
    (h1 : WP.valS x < Om 1) (hb : β < WP.valS x) : False := by
  let S := {v : Ordinal.{0} | β ≤ v ∧ ∃ q : WP, NFP q ∧ q.val = v}
  have hs : S.Nonempty := by
    by_contra h
    refine (valS_lt_of_forall hp h0 (x := x) ?_).not_ge hb.le
    intro q hq
    exact lt_of_not_ge fun hn => h ⟨q.val,hn,q,hx.1 q hq,rfl⟩
  have small (u : WP) (hu : NFP u) (hlt : u.val < sInf S) : u.val < β :=
    lt_of_not_ge fun hn => hlt.not_ge (csInf_le (OrderBot.bddBelow _) ⟨hn,u,hu,rfl⟩)
  have hlt : sInf S < Om 1 := by
    by_contra! h
    exact (valS_lt_of_forall hp h0 (x := x) fun q hq =>
      small q (hx.1 q hq) (((member_le hq).trans_lt h1).trans_le h)).not_ge hb.le
  obtain ⟨h,v,hv,ev⟩ := csInf_mem hs
  obtain ⟨k,a⟩ := v
  have hk : k = 0 := by
    by_contra hne
    exact (Om_le_val_of_le_lvl hv (show 1 ≤ k by omega)).not_gt (ev.trans_lt hlt)
  subst k
  have ha (s) (hs : s ∈ starS 0 a) : s.val < β :=
    small s (starS_spec _ _ hv.nfs s hs).1 ((star_lt_val hv _ hs).trans_eq ev)
  have eq : (WP.th 0 a).val = β := by
    refine le_antisymm (vartheta_min hv hp (Order.one_le_iff_pos.mpr h0) ha ?_) (ev.symm ▸ h)
    intro b hn hba hst
    obtain ⟨hnf,eb⟩ := erase_sum hn
    have hb' : NFP (.th 0 (b.map erase)) := by
      refine .th hnf.1 (fun q hq => ?_) hnf.2
      by_contra! hnq
      have hq2 := Om_le_val_of_le_lvl (hnf.1 q hq) hnq
      have hlt' := (member_le hq).trans_lt (eb.trans_lt hba)
      exact hq2.not_gt (hlt'.trans (valS_lt_Om hv.nfs fun _ ht => hv.lvl_le ht))
    have hq := star_aux (fun p h => erase_star (hn.1 p h)) hst
    have hlt' := (val_lt_val_iff hb' hv).mpr (Or.inl
      ⟨eb.trans_lt hba,fun s hs => (hq s hs).trans_le (h.trans_eq ev.symm)⟩)
    simpa only [WP.val_th, eb] using small _ hb' (hlt'.trans_eq ev)
  exact hβ ⟨_,NFS.single hv,(valS_single _).trans eq⟩
end Segment

/-- **(Seg)** ([W24] Thm 2.1; [W07a] Theorem 3.23: `T_m ∩ Ω_{m+1} = θ_m`):
`T¹ ∩ Ω_1` is an ordinal.  Every ordinal below the value of a sum of `T¹` that
is below `Ω_1` is the value of a sum of `T¹`. -/
theorem seg {x : List WP} (hx : NFS x) (h1 : WP.valS x < Om 1) {β : Ordinal.{0}}
    (hβ : β < WP.valS x) : ∃ u, NFS u ∧ WP.valS u = β := by
  induction β using WellFounded.induction (wellFounded_lt (α := Ordinal.{0})) with
  | h β ih =>
    by_contra h
    have h0 : 0 < β := lt_of_le_of_ne bot_le fun e => h ⟨[],NFS.nil,WP.valS_nil.trans e⟩
    exact Segment.no_gap h h0 (Segment.principal h fun x hx => ih x hx (hx.trans hβ)) hx h1 hβ

end Googology.Trans.PSS.TR
