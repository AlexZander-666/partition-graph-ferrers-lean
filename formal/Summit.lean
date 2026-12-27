import Stability

/-! The union of an exceptional pair is a balanced staircase pair. -/
namespace P10
open YoungDiagram Finset
noncomputable section

abbrev Size := Bool → ℕ
def sizes (a b : ℕ) : Size := fun flag ↦ if flag then b else a
def summit (s : Size) : Duo := fun b ↦ stairs (s b)
def depth (p : Box) := p.2.1 + p.2.2

variable {q : ℕ} {s : Size} {x y z : Duo} {p u v : Box}

@[simp] theorem summit_mass (s : Size) : mass (summit s) = tri (s false) + tri (s true) := by
  simp [summit,mass]

@[simp] theorem summit_rank (s : Size) : rank (summit s) = s false + s true := by
  simp [summit,rank]

@[simp] theorem in_summit : p ∈ boxes (summit s) ↔ depth p < s p.1 := by
  obtain ⟨b,i,j⟩ := p
  simp [summit,depth]

@[simp] theorem peak_summit : p ∈ peaks (summit s) ↔ depth p + 1 = s p.1 := by
  obtain ⟨b,i,j⟩ := p
  simp only [peak_mem, summit, tip_stairs, depth]

theorem balanced_size {a b : ℕ} (e : a+b=rho q+1) (m : tri a + tri b=q+1) :
    a ≤ b+1 := by
  have hu := rho_upper q
  have e' : 4*(tri a+tri b)+1 < (a+b+1)^2+4 := by
    rw [m,e,Nat.add_assoc]
    change 4*(q+1)+1 < (rho q+2)^2+4
    omega
  by_contra! g
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show b+2 ≤ a by omega)
  subst a
  nlinarith [tri_twice (b+2+k),tri_twice b]

theorem only_summits (h : mass z = q+1) (g : rho q + 1 ≤ rank z) :
    ∃ a b, a+b=rho q+1 ∧ a ≤ b+1 ∧ b ≤ a+1 ∧ z = summit (sizes a b) := by
  have h1 : rank z = rho q+1 := by
    have hw := pair_sq z
    have hu := rho_upper q
    rw [h] at hw
    by_contra ne
    have le := Nat.pow_le_pow_left (show rho q+3 ≤ rank z+1 by omega) 2
    nlinarith
  let a := d (z false)
  let b := d (z true)
  have e : a+b=rho q+1 := h1
  have nt := next_bound e
  have l : tri a ≤ (z false).cells.card := weight_lower _
  have r : tri b ≤ (z true).cells.card := weight_lower _
  unfold mass at h
  have m : tri a + tri b = q+1 := by omega
  refine ⟨a,b,e,balanced_size e m,balanced_size (by omega : b+a=rho q+1)
    (by omega : tri b + tri a=q+1),?_⟩
  funext c
  cases c
  · exact min_eq (show (z false).cells.card=tri a by omega)
  · exact min_eq (show (z true).cells.card=tri b by omega)

def roof (p : Extra q) := p.val.1.val ⊔ p.val.2.val

theorem roof_balance (p : Extra q) :
    ∃ a b, a+b=rho q+1 ∧ a ≤ b+1 ∧ b ≤ a+1 ∧ roof p = summit (sizes a b) :=
  only_summits (join_mass p.val.1.property p.val.2.property p.property.1)
    (added_rank p.val.1.property p.val.2.property p.property.1 p.property.2)

theorem square_roof (h : ℕ) (p : Extra ((h+1)^2+h)) :
    roof p = summit (sizes (h+1) (h+1)) := by
  obtain ⟨a,b,eq,l,r,e⟩ := roof_balance p
  rw [sq_rho le_rfl] at eq
  rwa [show a=h+1 by omega,show b=h+1 by omega] at e

theorem product_roof (h : ℕ) (p : Extra (h*(h+1)+h)) :
    roof p = summit (sizes h (h+1)) ∨ roof p = summit (sizes (h+1) h) := by
  obtain ⟨a,b,eq,l,r,e⟩ := roof_balance p
  rw [prod_rho le_rfl] at eq
  by_cases ha : a=h
  · left
    rwa [ha,show b=h+1 by omega] at e
  · right
    rwa [show a=h+1 by omega,show b=h by omega] at e

theorem product_ne (h : ℕ) : summit (sizes h (h+1)) ≠ summit (sizes (h+1) h) := by
  intro eq
  have e := congrArg (fun z : Duo ↦ d (z false)) eq
  simp [summit,sizes] at e

structure Threshold (q : ℕ) (s : Size) : Prop where
  wt : mass (summit s) = q+1
  rk : rank (summit s) = rho q+1
  pos : ∀ b, 1 ≤ s b

theorem square_threshold (h : ℕ) : Threshold ((h+1)^2+h) (sizes (h+1) (h+1)) := by
  constructor
  · rw [summit_mass]
    change tri (h+1)+tri (h+1)=(h+1)^2+h+1
    nlinarith [tri_twice (h+1)]
  · rw [summit_rank,sq_rho le_rfl]
    simp [sizes]
    omega
  · intro b
    simp [sizes]

theorem product_threshold {h : ℕ} (g : 1 ≤ h) :
    Threshold (h*(h+1)+h) (sizes h (h+1)) ∧ Threshold (h*(h+1)+h) (sizes (h+1) h) := by
  have he : tri h + tri (h+1) = h*(h+1)+h+1 := by
    rw [tri_succ]
    nlinarith [tri_twice h]
  constructor <;> constructor
  · rw [summit_mass]
    exact he
  · rw [summit_rank,prod_rho le_rfl]
    simp [sizes]
    omega
  · intro b
    cases b <;> simp [sizes,g]
  · rw [summit_mass]
    exact (Nat.add_comm _ _).trans he
  · rw [summit_rank,prod_rho le_rfl]
    simp [sizes]
    omega
  · intro b
    cases b <;> simp [sizes,g]

end
end P10
