import Arms

/-! Reconstruction of both auxiliary diagrams at a missing diagonal cell. -/
namespace P10
open YoungDiagram Finset
noncomputable section

def Fits (X : Y) : Prop := X.cells.card ≤ tri (d X) + d X
def Small (s : ℕ) (P Q : Y) : Prop := P.cells.card + Q.cells.card ≤ s

variable {s r c i j : ℕ} {P Q X : Y}

theorem row_step (gap : (r,c) ∉ X) (he : d X = r+c) {a b : ℕ} (hab : a ≤ b)
    (hb : b < r) : X.rowLen b + b ≤ X.rowLen a + a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have g := tight_strict gap he (show k < r by omega)
    have := ih (by omega)
    omega

def trimmed (X : Y) (r s : ℕ) :=
  (range r ×ˢ range X.cells.card).filter fun p ↦ (p.1,s-p.1+p.2) ∈ X

theorem trimmed_mem :
    (i,j) ∈ trimmed X r s ↔ i < r ∧ (i,s-i+j) ∈ X := by
  simp only [trimmed, mem_filter, mem_product, mem_range]
  exact ⟨fun h ↦ ⟨h.1.1,h.2⟩, fun h ↦ ⟨⟨h.1, by have := cell_col_lt h.2; omega⟩,h.2⟩⟩

def readArm (X : Y) (r c : ℕ) (gap : (r,c) ∉ X) (he : d X = r+c) : Y where
  cells := trimmed X r (d X)
  isLowerSet := by
    rintro ⟨a,b⟩ ⟨i,j⟩ h ht
    rw [mem_coe, trimmed_mem, mem_iff_lt_rowLen] at ht ⊢
    rw [Prod.mk_le_mk] at h
    have := row_step gap he h.1 ht.1
    omega

theorem readArm_mem {gap : (r,c) ∉ X} {he : d X = r+c} :
    (i,j) ∈ readArm X r c gap he ↔ i < r ∧ (i,d X-i+j) ∈ X := by
  rw [← mem_cells]
  exact trimmed_mem

theorem encode (X : Y) (h : Fits X) :
    ∃ P Q, Small (d X) P Q ∧ Rep (d X) P Q X := by
  obtain ⟨r,c,eq,gap⟩ := has_gap h
  have tg : (c,r) ∉ X.transpose := by simpa
  have te : d X.transpose=c+r := by rw [d_transpose, eq, Nat.add_comm]
  let P := readArm X r c gap eq
  let Q := readArm X.transpose c r tg te
  have rep : Rep (d X) P Q X := by
    intro i j
    by_cases small : i+j<d X
    · exact iff_of_true (below_mem small) (Or.inl small)
    have ge : d X ≤ i+j := by omega
    simp only [P, Q, readArm_mem, d_transpose, mem_transpose, Prod.swap_prod_mk]
    constructor
    · intro hm
      refine Or.inr ⟨ge, ?_⟩
      by_cases hi : i < r
      · exact Or.inl ⟨hi, by rwa [show d X-i+(i+j-d X)=j by omega]⟩
      · have hj : j < c := by
          by_contra! bad
          exact gap (X.up_left_mem (le_of_not_gt hi) bad hm)
        exact Or.inr ⟨hj, by rwa [show d X-j+(i+j-d X)=i by omega]⟩
    · rintro (h0 | ⟨_,⟨hi,hm⟩|⟨hj,hm⟩⟩)
      · omega
      · rwa [show d X-i+(i+j-d X)=j by omega] at hm
      · rwa [show d X-j+(i+j-d X)=i by omega] at hm
  refine ⟨P,Q,?_,rep⟩
  have hw := rep.weight eq.symm gap
  unfold Small
  unfold Fits at h
  omega

theorem Small.rows (h : Small s P Q) :
    (∀ i j, (i,j) ∈ P → i < s) ∧ (∀ i j, (i,j) ∈ Q → i < s) := by
  unfold Small at h
  constructor <;> intro i j g <;> have := cell_row_lt g <;> omega

def make (s : ℕ) (P Q : Y) (h : Small s P Q) : Y where
  cells := glued s P Q
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨a,b⟩ le ht
    rw [mem_coe, glued_mem h.rows.1 h.rows.2] at ht ⊢
    rw [Prod.mk_le_mk] at le
    by_cases lt : a+b<s
    · exact Or.inl lt
    refine Or.inr ⟨by omega, ?_⟩
    rcases ht with l | ⟨_,u|v⟩
    · omega
    · exact Or.inl (P.up_left_mem le.1 (by omega) u)
    · exact Or.inr (Q.up_left_mem le.2 (by omega) v)

theorem make_rep (h : Small s P Q) : Rep s P Q (make s P Q h) := by
  intro i j
  rw [← mem_cells]
  exact glued_mem h.rows.1 h.rows.2

theorem Rep.card (f : Rep s P Q X) (h : Small s P Q) :
    X.cells.card = tri s + (P.cells.card + Q.cells.card) := by
  have e : P.cells.card+(s-P.cells.card) = s := by unfold Small at h; omega
  exact f.weight e (f.gap e le_rfl (by unfold Small at h; omega))

theorem Rep.top_tip (f : Rep s P Q X) (eq : r+c=s) (bound : Q.cells.card ≤ c)
    (hi : i < r) : ∃ j, c ≤ j ∧ (i,j) ∈ tips X := by
  let j := s-i-1+P.rowLen i
  have hj : c ≤ j := by dsimp [j]; omega
  have he : i+j+1=s+P.rowLen i := by dsimp [j]; omega
  refine ⟨j,hj,mem_tips.mpr ⟨?_,?_,?_⟩⟩
  · rw [f]
    by_cases h : i+j<s
    · exact Or.inl h
    exact Or.inr ⟨by omega,Or.inl (mem_iff_lt_rowLen.mpr (by omega))⟩
  · rw [f]
    rintro (h | ⟨_,h|h⟩)
    · omega
    · rw [mem_iff_lt_rowLen] at h
      omega
    · have := cell_row_lt h
      omega
  · rw [f]
    rintro (h | ⟨_,h|h⟩)
    · omega
    · rw [mem_iff_lt_rowLen] at h
      have := P.rowLen_anti i (i+1) (by omega)
      omega
    · have := cell_row_lt h
      omega

theorem Rep.degree (f : Rep s P Q X) (h : Small s P Q) : d X = s := by
  let r := P.cells.card
  let c := s-r
  have eq : r+c=s := by unfold Small at h; dsimp [r,c]; omega
  have bp : P.cells.card ≤ r := le_rfl
  have bq : Q.cells.card ≤ c := by unfold Small at h; dsimp [c,r]; omega
  have hi := code_subset (f.gap eq bp bq)
  have he : range (r+c) ⊆ (tips X).image (code r) := by
    intro z hz
    rw [mem_range] at hz
    by_cases l : z<r
    · obtain ⟨j,_,tip⟩ := f.top_tip eq bq l
      exact mem_image.mpr ⟨(z,j),tip,if_pos l⟩
    · obtain ⟨i,ge,tip⟩ := f.swap.top_tip (show c+r=s by omega) bp
        (show z-r<c by omega)
      refine mem_image.mpr ⟨(i,z-r),tip_trans.mp tip,?_⟩
      simp only [code]
      split <;> omega
  have hh := congrArg Finset.card (Subset.antisymm hi he)
  rwa [card_image_of_injOn (code_inj X r), tips_card, card_range, eq] at hh

theorem Rep.fits (f : Rep s P Q X) (h : Small s P Q) : Fits X := by
  unfold Fits
  rw [f.degree h, f.card h]
  exact Nat.add_le_add_left h _

end
end P10
