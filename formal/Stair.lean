import Corners

/-! Staircases and the sharp total weight bound. -/
namespace P10
open Finset YoungDiagram
noncomputable section

def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n + (n+1)

@[simp] theorem tri_succ (n : ℕ) : tri (n+1) = tri n + (n+1) := rfl

theorem tri_twice (s : ℕ) : 2 * tri s = s * (s+1) := by
  induction s with
  | zero => rfl
  | succ n ih =>
    rw [tri_succ]
    nlinarith

def stairs (s : ℕ) : Y where
  cells := (range s ×ˢ range s).filter fun p ↦ p.1 + p.2 < s
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨a,b⟩ h hx
    simp only [Prod.mk_le_mk] at h
    simp only [mem_coe, mem_filter, mem_product, mem_range] at hx ⊢
    omega

variable {i j s r c : ℕ} {X : Y}

@[simp] theorem mem_stairs : (i,j) ∈ stairs s ↔ i+j < s := by
  rw [← mem_cells]
  simp only [stairs, mem_filter, mem_product, mem_range]
  omega

@[simp] theorem tip_stairs : (i,j) ∈ tips (stairs s) ↔ i+j+1 = s := by
  simp only [mem_tips, mem_stairs]
  omega

@[simp] theorem d_stairs (s : ℕ) : d (stairs s) = s := by
  rw [← tips_card]
  refine Eq.trans ?_ (card_range s)
  refine card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    simp only [tip_stairs] at h
    simp only [mem_range]
    omega
  · rintro ⟨i,j⟩ h ⟨k,l⟩ g eq
    change i=k at eq
    subst k
    exact Prod.ext rfl (tip_row h g)
  · intro i h
    rw [mem_range] at h
    exact ⟨(i,s-1-i), tip_stairs.mpr (by omega), rfl⟩

@[simp] theorem card_stairs (s : ℕ) : (stairs s).cells.card = tri s := by
  induction s with
  | zero =>
    have hz : (stairs 0).cells = ∅ := by ext ⟨i,j⟩; simp
    rw [hz]
    rfl
  | succ n ih =>
    have eq : (stairs (n+1)).cells = (stairs n).cells ∪ tips (stairs (n+1)) := by
      ext ⟨i,j⟩
      simp only [mem_cells, mem_stairs, mem_union, tip_stairs]
      omega
    have ds : Disjoint (stairs n).cells (tips (stairs (n+1))) := by
      rw [disjoint_left]
      rintro ⟨i,j⟩ h g
      simp only [mem_cells, mem_stairs, tip_stairs] at h g
      omega
    rw [eq, card_union_of_disjoint ds, ih, tips_card, d_stairs, tri_succ]

theorem below_mem (h : i+j < d X) : (i,j) ∈ X := by
  by_contra hn
  exact (Nat.not_le_of_lt h) (missing hn)

theorem stairs_le (X : Y) : stairs (d X) ≤ X := by
  rintro ⟨i,j⟩ h
  exact below_mem (mem_stairs.mp h)

theorem weight_lower (X : Y) : tri (d X) ≤ X.cells.card := by
  simpa using card_le_card (cells_subset_iff.mpr (stairs_le X))

theorem min_eq (h : X.cells.card = tri (d X)) : X = stairs (d X) := by
  symm
  apply YoungDiagram.ext
  apply eq_of_subset_of_card_le (cells_subset_iff.mpr (stairs_le X))
  rw [card_stairs, h]

theorem has_gap (h : X.cells.card ≤ tri (d X) + d X) :
    ∃ r c : ℕ, d X = r+c ∧ (r,c) ∉ X := by
  by_contra! hn
  have le : stairs (d X + 1) ≤ X := by
    rintro ⟨i,j⟩ hij
    rw [mem_stairs] at hij
    by_cases hlt : i+j < d X
    · exact below_mem hlt
    · exact hn i j (by omega)
  have lower := card_le_card (cells_subset_iff.mpr le)
  rw [card_stairs, tri_succ] at lower
  omega

theorem pair_bound (a b : ℕ) : (a+b+1)^2 ≤ 4*(tri a + tri b)+1 := by
  rcases le_total a b with h | h
  · nlinarith [tri_twice a, tri_twice b, Nat.mul_self_le_mul_self h,
      Nat.sub_add_cancel h, Nat.zero_le ((b-a)^2)]
  · nlinarith [tri_twice a, tri_twice b, Nat.mul_self_le_mul_self h,
      Nat.sub_add_cancel h, Nat.zero_le ((a-b)^2)]

theorem rho_lower (q : ℕ) : (rho q + 1)^2 ≤ 4*q+1 := by
  have hp := Nat.sqrt_pos.mpr (show 0 < 4*q+1 by omega)
  unfold rho
  rw [Nat.sub_add_cancel hp]
  exact Nat.sqrt_le' _

theorem rho_upper (q : ℕ) : 4*q+1 < (rho q + 2)^2 := by
  have hp := Nat.sqrt_pos.mpr (show 0 < 4*q+1 by omega)
  have he : rho q + 2 = Nat.sqrt (4*q+1) + 1 := by unfold rho; omega
  rw [he]
  exact Nat.lt_succ_sqrt' _

theorem next_bound {q a b : ℕ} (h : a+b = rho q + 1) : q < tri a + tri b := by
  have hl := pair_bound a b
  rw [h, Nat.add_assoc] at hl
  change (rho q + 2)^2 ≤ 4*(tri a + tri b)+1 at hl
  have hu := rho_upper q
  omega

theorem rank_le (x : Duo) : rank x ≤ rho (mass x) := by
  have h := pair_bound (d (x false)) (d (x true))
  have h' : (rank x + 1)^2 ≤ 4 * mass x + 1 := by
    unfold rank mass
    have := weight_lower (x false)
    have := weight_lower (x true)
    omega
  have := Nat.le_sqrt'.mpr h'
  unfold rho
  omega

theorem valid_bound {q : ℕ} {x : Duo} (h : valid q x) (b : Bool) :
    (x b).cells.card ≤ tri (d (x b)) + d (x b) := by
  have t := h.2
  have m := h.1
  unfold rank at t
  unfold mass at m
  have hl := weight_lower (x false)
  have hr := weight_lower (x true)
  cases b
  · have h1 := next_bound (q:=q) (a:=d (x false)+1) (b:=d (x true)) (by omega)
    rw [tri_succ] at h1
    omega
  · have h1 := next_bound (q:=q) (a:=d (x false)) (b:=d (x true)+1) (by omega)
    rw [tri_succ] at h1
    omega

end
end P10
