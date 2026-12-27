import Stair

/-! Upper and left additions. The two auxiliary diagrams store transposed labels. -/
namespace P10
open YoungDiagram Finset
noncomputable section

def Rep (s : ℕ) (P Q X : Y) : Prop :=
  ∀ i j, (i,j) ∈ X ↔ i+j < s ∨
    (s ≤ i+j ∧ ((i,i+j-s) ∈ P ∨ (j,i+j-s) ∈ Q))

variable {s r c i j : ℕ} {P Q A B X Z : Y}

theorem Rep.swap (f : Rep s P Q X) : Rep s Q P X.transpose := by
  intro i j
  rw [mem_transpose, Prod.swap_prod_mk, f, Nat.add_comm j i]
  simp only [or_comm]

theorem Rep.gap (f : Rep s P Q X) (eq : r+c = s)
    (p : P.cells.card ≤ r) (q : Q.cells.card ≤ c) : (r,c) ∉ X := by
  rw [f]
  rintro (h | ⟨_,h|h⟩)
  · omega
  · have := cell_row_lt h
    omega
  · have := cell_row_lt h
    omega

theorem Rep.side (f : Rep s P Q X) (eq : r+c = s) (gap : (r,c) ∉ X)
    (h : (i,j) ∈ P) : i < r := by
  by_contra! hi
  exact gap ((f r c).mpr (Or.inr ⟨by omega, Or.inl
    (P.up_left_mem hi (show r+c-s ≤ j by omega) h)⟩))

theorem Rep.read_top (f : Rep s P Q X) (eq : r+c = s) (gap : (r,c) ∉ X)
    (hi : i < r) : (i, s-i+j) ∈ X ↔ (i,j) ∈ P := by
  have e : i+(s-i+j)=s+j := by omega
  rw [f, e, Nat.add_sub_cancel_left]
  refine ⟨?_, fun h ↦ Or.inr ⟨by omega,Or.inl h⟩⟩
  rintro (h | ⟨_,h|h⟩)
  · omega
  · exact h
  · have gh : (c,r) ∉ X.transpose := by simpa
    have := f.swap.side (show c+r=s by omega) gh h
    omega

theorem Rep.read_le (f : Rep s P Q X) (g : Rep s A B Z)
    (cap : A.cells.card+B.cells.card ≤ s) (le : X ≤ Z) : P ≤ A := by
  let r := A.cells.card
  let c := s-r
  have e : r+c=s := by dsimp [r,c]; omega
  have gap := g.gap e le_rfl (by dsimp [c,r]; omega)
  have hx : (r,c) ∉ X := fun h ↦ gap (le h)
  rintro ⟨i,j⟩ h
  have hi := f.side e hx h
  exact (g.read_top e gap hi).mp (le ((f.read_top e hx hi).mpr h))

theorem Rep.mono (f : Rep s P Q X) (g : Rep s A B Z) (p : P ≤ A) (q : Q ≤ B) :
    X ≤ Z := by
  rintro ⟨i,j⟩ h
  rw [f] at h
  rw [g]
  exact h.imp_right (fun u ↦ ⟨u.1, u.2.imp (fun x ↦ p x) (fun x ↦ q x)⟩)

theorem Rep.le_iff (f : Rep s P Q X) (g : Rep s A B Z)
    (cap : A.cells.card+B.cells.card ≤ s) : X ≤ Z ↔ P ≤ A ∧ Q ≤ B := by
  exact ⟨fun h ↦ ⟨f.read_le g cap h, f.swap.read_le g.swap (by omega)
    (transpose_le_iff.mpr h)⟩, fun h ↦ f.mono g h.1 h.2⟩

theorem Rep.unique (f : Rep s P Q X) (g : Rep s P Q Z) : X = Z :=
  le_antisymm (f.mono g le_rfl le_rfl) (g.mono f le_rfl le_rfl)

def shift (s : ℕ) (z : Cell) : Cell := (z.1, s-z.1+z.2)

theorem shift_inj (s : ℕ) : Function.Injective (shift s) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simp only [shift, Prod.mk.injEq] at h
  obtain ⟨rfl,h⟩ := h
  simp_all

def top (s : ℕ) (P : Y) := P.cells.image (shift s)

@[simp] theorem top_card (s : ℕ) (P : Y) : (top s P).card = P.cells.card :=
  card_image_of_injective _ (shift_inj s)

theorem top_mem (hp : ∀ i j, (i,j) ∈ P → i < s) :
    (i,j) ∈ top s P ↔ s ≤ i+j ∧ (i,i+j-s) ∈ P := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨⟨x,y⟩, hm, e⟩ := mem_image.mp h
    rw [mem_cells] at hm
    have := hp x y hm
    simp only [shift, Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    rw [show x+(s-x+y)-s=y by omega]
    exact ⟨by omega,hm⟩
  · have := hp i _ h.2
    exact mem_image.mpr ⟨(i,i+j-s),h.2,Prod.ext rfl (show s-i+(i+j-s)=j by omega)⟩

def leftArm (s : ℕ) (Q : Y) := (top s Q).image Prod.swap

@[simp] theorem left_card (s : ℕ) (Q : Y) : (leftArm s Q).card = Q.cells.card := by
  rw [leftArm, card_image_of_injective _ Prod.swap_injective, top_card]

theorem left_mem (hq : ∀ i j, (i,j) ∈ Q → i < s) :
    (i,j) ∈ leftArm s Q ↔ s ≤ i+j ∧ (j,i+j-s) ∈ Q := by
  have aux : (i,j) ∈ leftArm s Q ↔ (j,i) ∈ top s Q := by
    constructor
    · intro h
      obtain ⟨⟨x,y⟩, hx, eq⟩ := mem_image.mp h
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact hx
    · intro h
      exact mem_image.mpr ⟨(j,i),h,rfl⟩
  rw [aux, top_mem hq, Nat.add_comm j i]

def glued (s : ℕ) (P Q : Y) := (stairs s).cells ∪ (top s P ∪ leftArm s Q)

theorem glued_mem (hp : ∀ i j, (i,j) ∈ P → i < s) (hq : ∀ i j, (i,j) ∈ Q → i < s) :
    (i,j) ∈ glued s P Q ↔ i+j < s ∨
      (s ≤ i+j ∧ ((i,i+j-s) ∈ P ∨ (j,i+j-s) ∈ Q)) := by
  simp only [glued, mem_union, mem_cells, mem_stairs, top_mem hp, left_mem hq,
    and_or_left]

theorem Rep.weight (f : Rep s P Q X) (eq : r+c=s) (gap : (r,c) ∉ X) :
    X.cells.card = tri s + (P.cells.card+Q.cells.card) := by
  have hp : ∀ i j, (i,j) ∈ P → i < s := by
    intro i j h
    have := f.side eq gap h
    omega
  have gh : (c,r) ∉ X.transpose := by simpa
  have hq : ∀ i j, (i,j) ∈ Q → i < s := by
    intro i j h
    have := f.swap.side (show c+r=s by omega) gh h
    omega
  have hx : X.cells = glued s P Q := by
    ext ⟨i,j⟩
    rw [mem_cells, f, glued_mem hp hq]
  have d1 : Disjoint (stairs s).cells (top s P ∪ leftArm s Q) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ h g
    rw [mem_cells, mem_stairs] at h
    rw [mem_union, top_mem hp, left_mem hq] at g
    rcases g with h' | h' <;> exact Nat.not_le.mpr h h'.1
  have d2 : Disjoint (top s P) (leftArm s Q) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ h g
    rw [top_mem hp] at h
    rw [left_mem hq] at g
    have := f.side eq gap h.2
    have := f.swap.side (show c+r=s by omega) gh g.2
    omega
  rw [hx, glued, card_union_of_disjoint d1, card_union_of_disjoint d2, card_stairs,
    top_card, left_card]

end
end P10
