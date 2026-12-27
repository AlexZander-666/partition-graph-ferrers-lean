import Slots

/-! Every deleted ordered pair is recovered from its two ends and their union. -/
namespace P10
open Finset
noncomputable section
variable {q : ℕ} {s : Size} {u v : Box}

def place (t : Threshold q s) (a : ↥(slots s)) : Extra q :=
  let h := slot_spec.mp a.property
  ⟨(child t a.val.1 h.1,child t a.val.2 h.2.1),
    cut_adj t (hu:=h.1) (hv:=h.2.1) h.2.2.1,
      mt (cut_regular t (hu:=h.1) (hv:=h.2.1) h.2.2.1).mp h.2.2.2⟩

theorem place_roof (t : Threshold q s) (a : ↥(slots s)) :
    roof (place t a) = summit s :=
  cut_join (hu:=(slot_spec.mp a.property).1) (hv:=(slot_spec.mp a.property).2.1)
    (slot_spec.mp a.property).2.2.1

theorem place_inj (t : Threshold q s) : Function.Injective (place t) := by
  intro a b e
  have e1 := congrArg (fun x : Extra q ↦ x.val.1.val) e
  have e2 := congrArg (fun x : Extra q ↦ x.val.2.val) e
  apply Subtype.ext
  have ha := slot_spec.mp a.property
  have hb := slot_spec.mp b.property
  exact Prod.ext (cut_inj (hu:=ha.1) (hv:=hb.1) e1)
    (cut_inj (hu:=ha.2.1) (hv:=hb.2.1) e2)

theorem place_surj (t : Threshold q s) (p : Extra q) (eq : roof p = summit s) :
    ∃ a, place t a = p := by
  have le1 : p.val.1.val ≤ summit s := by rw [← eq]; exact le_sup_left
  have le2 : p.val.2.val ≤ summit s := by rw [← eq]; exact le_sup_right
  obtain ⟨u,hu,eu⟩ := cut_of_le t p.val.1.property le1
  obtain ⟨v,hv,ev⟩ := cut_of_le t p.val.2.property le2
  have e : u ≠ v := by
    rintro rfl
    have same : p.val.1.val = p.val.2.val := eu.symm.trans ev
    have g := (adj_meet p.val.1.property.1 p.val.2.property.1).mp p.property.1
    rw [same,inf_idem,p.val.2.property.1] at g
    omega
  have n : ¬Near u v := by
    intro h
    have r := (cut_regular t (hu:=hu) (hv:=hv) e).mpr h
    rw [eu,ev] at r
    exact p.property.2 r
  let a : ↥(slots s) := ⟨(u,v),slot_spec.mpr ⟨hu,hv,e,n⟩⟩
  exact ⟨a,Subtype.ext (Prod.ext (Subtype.ext eu) (Subtype.ext ev))⟩

theorem single_count (t : Threshold q s) (h : ∀ p : Extra q, roof p = summit s) :
    Nat.card (Extra q) = (slots s).card := by
  let f := Equiv.ofBijective (place t) ⟨place_inj t,fun p ↦ place_surj t p (h p)⟩
  rw [Nat.card_congr f.symm,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem double_count {r : Size} (t : Threshold q s) (g : Threshold q r)
    (ne : summit s ≠ summit r)
    (h : ∀ p : Extra q, roof p = summit s ∨ roof p = summit r) :
    Nat.card (Extra q) = (slots s).card + (slots r).card := by
  let f : ↥(slots s) ⊕ ↥(slots r) → Extra q := Sum.elim (place t) (place g)
  have inj : Function.Injective f := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (place_inj t e)
    · exact (ne ((place_roof t a).symm.trans ((congrArg roof e).trans (place_roof g b)))).elim
    · exact (ne ((place_roof t b).symm.trans ((congrArg roof e.symm).trans (place_roof g a)))).elim
    · exact congrArg Sum.inr (place_inj g e)
  have surj : Function.Surjective f := by
    intro p
    rcases h p with hs | hr
    · obtain ⟨a,e⟩ := place_surj t p hs
      exact ⟨Sum.inl a,e⟩
    · obtain ⟨a,e⟩ := place_surj g p hr
      exact ⟨Sum.inr a,e⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩).symm,Nat.card_sum]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe]

end
end P10
