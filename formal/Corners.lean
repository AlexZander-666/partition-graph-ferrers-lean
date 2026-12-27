import Statement

/-! Corners, rank and sharp missing-cell constraints for Ferrers diagrams. -/
namespace P10
open Finset YoungDiagram
noncomputable section

def tips (X : Y) : Finset Cell :=
  X.cells.filter fun p ↦ (p.1, p.2 + 1) ∉ X ∧ (p.1 + 1, p.2) ∉ X

variable {X Y' : Y} {i j r c : ℕ}

@[simp] theorem mem_tips : (i,j) ∈ tips X ↔
    (i,j) ∈ X ∧ (i,j+1) ∉ X ∧ (i+1,j) ∉ X := by
  simp [tips]

theorem tip_row {l : ℕ} (h : (i,j) ∈ tips X) (g : (i,l) ∈ tips X) : j = l := by
  simp only [mem_tips, mem_iff_lt_rowLen] at h g
  omega

theorem tip_col {l : ℕ} (h : (i,j) ∈ tips X) (g : (l,j) ∈ tips X) : i = l := by
  simp only [mem_tips, mem_iff_lt_colLen] at h g
  omega

theorem tip_trans : (j,i) ∈ tips X.transpose ↔ (i,j) ∈ tips X := by
  simp only [mem_tips, mem_transpose, Prod.swap_prod_mk, and_comm]

/-- The distinct part sizes are in bijection with the removable cells. -/
theorem tips_card (X : Y) : (tips X).card = d X := by
  unfold d
  apply card_bij (fun z _ ↦ z.2 + 1)
  · rintro ⟨i,j⟩ h
    obtain ⟨h,h',_⟩ := mem_tips.mp h
    apply List.mem_toFinset.mpr
    rw [rowLens, List.mem_map]
    refine ⟨i, List.mem_range.mpr (mem_iff_lt_colLen.mp (X.up_left_mem le_rfl
      (Nat.zero_le _) h)), ?_⟩
    rw [mem_iff_lt_rowLen] at h h'
    dsimp
    omega
  · rintro ⟨i,j⟩ h ⟨l,k⟩ g e
    change j+1=k+1 at e
    obtain rfl := Nat.succ.inj e
    obtain rfl := tip_col h g
    rfl
  · intro z hz
    rw [List.mem_toFinset, rowLens, List.mem_map] at hz
    obtain ⟨i,hi,rfl⟩ := hz
    have hp := mem_iff_lt_colLen.mpr (List.mem_range.mp hi : i < X.colLen 0)
    have pos := mem_iff_lt_rowLen.mp hp
    let j := X.rowLen i - 1
    have hj : j+1 = X.rowLen i := by dsimp [j]; omega
    have e : i < X.colLen j := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
    let b := X.colLen j - 1
    have hb : b+1 = X.colLen j := by dsimp [b]; omega
    refine ⟨(b,j), mem_tips.mpr ⟨mem_iff_lt_colLen.mpr (by omega), ?_, ?_⟩, hj⟩
    · intro ht
      have := mem_iff_lt_rowLen.mp (X.up_left_mem (show i ≤ b by omega) le_rfl ht)
      omega
    · rw [mem_iff_lt_colLen]
      omega

@[simp] theorem d_transpose (X : Y) : d X.transpose = d X := by
  rw [← tips_card, ← tips_card]
  apply card_bij (fun p _ ↦ p.swap)
  · rintro ⟨i,j⟩ h
    exact tip_trans.mp h
  · intro z _ w _ h
    exact Prod.swap_injective h
  · rintro ⟨i,j⟩ h
    exact ⟨(j,i), tip_trans.mpr h, rfl⟩

theorem cell_row_lt (h : (i,j) ∈ X) : i < X.cells.card := by
  have hi := mem_iff_lt_colLen.mp h
  rw [colLen_eq_card] at hi
  exact lt_of_lt_of_le hi (card_le_card (filter_subset _ _))

theorem cell_col_lt (h : (i,j) ∈ X) : j < X.cells.card := by
  have hj := mem_iff_lt_rowLen.mp h
  rw [rowLen_eq_card] at hj
  exact lt_of_lt_of_le hj (card_le_card (filter_subset _ _))

def code (r : ℕ) (z : Cell) := if z.1 < r then z.1 else r + z.2

theorem code_inj (X : Y) (r : ℕ) : Set.InjOn (code r) (tips X : Set Cell) := by
  rintro ⟨i,j⟩ hi ⟨k,l⟩ hk he
  change (i,j) ∈ tips X at hi
  change (k,l) ∈ tips X at hk
  simp only [code] at he
  split at he <;> split at he
  · subst k
    exact Prod.ext rfl (tip_row hi hk)
  · omega
  · omega
  · obtain rfl : j = l := by omega
    exact Prod.ext (tip_col hi hk) rfl

theorem code_subset (gap : (r,c) ∉ X) : (tips X).image (code r) ⊆ range (r+c) := by
  intro z hz
  obtain ⟨⟨i,j⟩, h, rfl⟩ := mem_image.mp hz
  have bound : i < r ∨ j < c := by
    by_contra! bad
    exact gap (X.up_left_mem bad.1 bad.2 (mem_tips.mp h).1)
  simp only [mem_range, code]
  split <;> omega

theorem missing (gap : (r,c) ∉ X) : d X ≤ r+c := by
  have h := card_le_card (code_subset gap)
  rwa [card_image_of_injOn (code_inj X r), tips_card, card_range] at h

theorem tight_tip (gap : (r,c) ∉ X) (he : d X = r+c) (hi : i < r) :
    ∃ j, (i,j) ∈ tips X := by
  have h : (tips X).image (code r) = range (r+c) := by
    apply eq_of_subset_of_card_le (code_subset gap)
    rw [card_image_of_injOn (code_inj X r), card_range, tips_card, he]
  have mem : i ∈ (tips X).image (code r) := by rw [h, mem_range]; omega
  obtain ⟨⟨k,j⟩, hk, eq⟩ := mem_image.mp mem
  simp only [code] at eq
  split at eq
  · subst k
    exact ⟨j,hk⟩
  · omega

/-- On the saturated side of a missing cell, successive rows strictly shorten. -/
theorem tight_strict (gap : (r,c) ∉ X) (he : d X = r+c) (hi : i < r) :
    X.rowLen (i+1) < X.rowLen i := by
  obtain ⟨j,h⟩ := tight_tip gap he hi
  simp only [mem_tips, mem_iff_lt_rowLen] at h
  omega

end
end P10
