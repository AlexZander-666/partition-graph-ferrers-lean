import Rise

/-! Tagged cells, intersections, and the exact relation of ordinary edges to predecessors. -/
namespace P10
open Finset YoungDiagram
noncomputable section
abbrev Box := Bool × Cell

def paint (t : Bool → Finset Cell) :=
  ((t false).image fun p ↦ (false,p)) ∪ ((t true).image fun p ↦ (true,p))

@[simp] theorem mem_paint {t : Bool → Finset Cell} {b : Bool} {p : Cell} :
    (b,p) ∈ paint t ↔ p ∈ t b := by
  cases b <;> simp [paint]

theorem paint_card (t : Bool → Finset Cell) :
    (paint t).card = (t false).card + (t true).card := by
  unfold paint
  rw [card_union_of_disjoint, card_image_of_injective, card_image_of_injective]
  · exact fun _ _ h ↦ (Prod.mk.inj h).2
  · exact fun _ _ h ↦ (Prod.mk.inj h).2
  · rw [disjoint_left]
    rintro ⟨b,p⟩
    cases b <;> simp

def boxes (x : Duo) := paint fun b ↦ (x b).cells
def peaks (x : Duo) := paint fun b ↦ tips (x b)
def east (p : Box) : Box := (p.1,p.2.1,p.2.2+1)
def south (p : Box) : Box := (p.1,p.2.1+1,p.2.2)

variable {x y z w : Duo} {u v p : Box} {q : ℕ} {b : Bool} {a : Cell}

@[simp] theorem box_mem : (b,a) ∈ boxes x ↔ a ∈ x b := by simp [boxes]
@[simp] theorem peak_mem : (b,a) ∈ peaks x ↔ a ∈ tips (x b) := by simp [peaks]
@[simp] theorem boxes_card (x : Duo) : (boxes x).card = mass x := paint_card _
@[simp] theorem peaks_card (x : Duo) : (peaks x).card = rank x := by
  rw [peaks, paint_card, tips_card, tips_card]; rfl

theorem peak_iff : p ∈ peaks x ↔ p ∈ boxes x ∧ east p ∉ boxes x ∧ south p ∉ boxes x := by
  obtain ⟨b,i,j⟩ := p
  simp only [peak_mem, box_mem, east, south, mem_tips]

theorem boxes_east (h : east p ∈ boxes x) : p ∈ boxes x := by
  obtain ⟨b,i,j⟩ := p
  rw [east,box_mem] at h
  exact box_mem.mpr ((x b).up_left_mem le_rfl (Nat.le_succ _) h)

theorem boxes_south (h : south p ∈ boxes x) : p ∈ boxes x := by
  obtain ⟨b,i,j⟩ := p
  rw [south,box_mem] at h
  exact box_mem.mpr ((x b).up_left_mem (Nat.le_succ _) le_rfl h)

@[simp] theorem boxes_le : boxes x ⊆ boxes y ↔ x ≤ y := by
  constructor
  · intro le b p hp
    exact box_mem.mp (le (box_mem.mpr hp : (b,p) ∈ boxes x))
  · rintro le ⟨b,p⟩ h
    exact box_mem.mpr (le b (box_mem.mp h))

theorem boxes_inj : Function.Injective boxes := by
  intro x y h
  exact le_antisymm (boxes_le.mp h.subset) (boxes_le.mp h.symm.subset)

@[simp] theorem boxes_meet (x y : Duo) : boxes (x ⊓ y) = boxes x ∩ boxes y := by
  ext ⟨b,p⟩
  simp only [box_mem, Pi.inf_apply, YoungDiagram.mem_inf, mem_inter]

@[simp] theorem boxes_join (x y : Duo) : boxes (x ⊔ y) = boxes x ∪ boxes y := by
  ext ⟨b,p⟩
  simp only [box_mem, Pi.sup_apply, YoungDiagram.mem_sup, mem_union]

theorem mass_le (h : x ≤ y) : mass x ≤ mass y := by
  simpa only [boxes_card] using card_le_card (boxes_le.mpr h)

theorem eq_mass (h : x ≤ y) (m : mass y ≤ mass x) : x = y := by
  exact boxes_inj (eq_of_subset_of_card_le (boxes_le.mpr h) (by simpa only [boxes_card]))

theorem modular (x y : Duo) : mass (x ⊔ y) + mass (x ⊓ y) = mass x + mass y := by
  simpa only [← boxes_join, ← boxes_meet, boxes_card] using
    card_union_add_card_inter (boxes x) (boxes y)

theorem adj_meet (hx : mass x = q) (hy : mass y = q) :
    adj x y ↔ mass (x ⊓ y) + 1 = q := by
  have h₁ := card_sdiff_add_card_inter (x false).cells (y false).cells
  have h₂ := card_sdiff_add_card_inter (x true).cells (y true).cells
  have h₃ := card_sdiff_add_card_inter (y false).cells (x false).cells
  have h₄ := card_sdiff_add_card_inter (y true).cells (x true).cells
  rw [inter_comm] at h₃ h₄
  unfold mass at hx hy
  simp only [adj, dist, mass, Pi.inf_apply, cells_inf]
  omega

theorem reg_iff (hx : mass x = q) (hy : mass y = q) :
    Regular q x y ↔ adj x y ∧ rank (x ⊓ y) = rho q := by
  rw [adj_meet hx hy]
  constructor
  · rintro ⟨ne,w,hw,hr,hl,hg⟩
    have lm := mass_le (le_inf hl hg)
    have hlt : mass (x ⊓ y) < q := by
      by_contra! he
      have ex := eq_mass (inf_le_left : x ⊓ y ≤ x) (hx.trans_le he)
      have ey := eq_mass (inf_le_right : x ⊓ y ≤ y) (hy.trans_le he)
      exact ne (ex.symm.trans ey)
    have e := eq_mass (le_inf hl hg) (by omega)
    rw [← e]
    exact ⟨hw,hr⟩
  · rintro ⟨hm,hr⟩
    refine ⟨?_,x ⊓ y,hm,hr,inf_le_left,inf_le_right⟩
    rintro rfl
    rw [inf_idem] at hm
    omega

theorem card_bounded {q : ℕ} (g : mass x ≤ q) :
    boxes x ⊆ (univ : Finset Bool) ×ˢ (range q ×ˢ range q) := by
  rintro ⟨b,i,j⟩ h
  rw [box_mem] at h
  have h1 := cell_row_lt h
  have h2 := cell_col_lt h
  simp only [mem_product, mem_univ, true_and, mem_range]
  unfold mass at g
  cases b <;> omega

instance finiteV (q : ℕ) : Finite (V q) := by
  let T := ((univ : Finset Bool) ×ˢ (range q ×ˢ range q)).powerset
  let f : V q → ↥T := fun x ↦ ⟨boxes x.val,mem_powerset.mpr (card_bounded x.property.1.le)⟩
  exact Finite.of_injective f fun _ _ h ↦ Subtype.ext (boxes_inj (congrArg Subtype.val h))

/-- Ordinary and exceptional oriented edges. -/
abbrev Plain (q : ℕ) := {p : V q × V q // Regular q p.1.val p.2.val}
abbrev Extra (q : ℕ) :=
  {p : V q × V q // adj p.1.val p.2.val ∧ ¬Regular q p.1.val p.2.val}

theorem arcs_split (q : ℕ) : Nat.card (Arcs q) = Nat.card (Plain q) + Nat.card (Extra q) := by
  classical
  let f := fun p : Arcs q ↦ Regular q p.val.1.val p.val.2.val
  let P := fun p : V q × V q ↦ adj p.1.val p.2.val
  let R := fun p : V q × V q ↦ Regular q p.1.val p.2.val
  have imp : ∀ p, R p → P p := fun p h ↦
    ((reg_iff p.1.property.1 p.2.property.1).mp h).1
  let e : {p : Arcs q // f p} ≃ Plain q :=
    (Equiv.subtypeSubtypeEquivSubtypeInter P R).trans
      (Equiv.subtypeEquiv (Equiv.refl _) fun a ↦ and_iff_right_of_imp (imp a))
  let g : {p : Arcs q // ¬ f p} ≃ Extra q :=
    Equiv.subtypeSubtypeEquivSubtypeInter P (fun p ↦ ¬ R p)
  rw [← Nat.card_sum]
  exact Nat.card_congr ((Equiv.sumCompl f).symm.trans (Equiv.sumCongr e g))

theorem plain_count (q : ℕ) : Nat.card (Plain q) = Nat.card (Plain (nextQ q)) := by
  obtain ⟨e,he⟩ := regular_equiv q
  exact Nat.card_congr (Equiv.subtypeEquiv (e.prodCongr e) fun p ↦ he p.1 p.2)

end
end P10
