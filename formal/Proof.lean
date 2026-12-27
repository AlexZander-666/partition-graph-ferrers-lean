import Fibres

/-! The two critical differences and the original four-part theorem. -/
namespace P10
noncomputable section

theorem delta {q n : ℕ} (h : Nat.card (Extra q) = 2*n) :
    edges q = edges (nextQ q) + n := by
  unfold edges
  rw [arcs_split,stable_count (stable_next q),plain_count q,h]
  omega

theorem square_extra (h : ℕ) : Nat.card (Extra ((h+1)^2+h)) = 2 * (2*h^2 + h + 1) := by
  rw [single_count (square_threshold h) (square_roof h)]
  have he := slots_card (square_threshold h)
  rw [sq_rho le_rfl] at he
  rw [Nat.add_sub_cancel] at he
  nlinarith

theorem product_extra (h : ℕ) (g : 1 ≤ h) :
    Nat.card (Extra (h*(h+1)+h)) = 2 * (4*h^2 + 2 - 2*h) := by
  obtain ⟨a,b⟩ := product_threshold g
  rw [double_count a b (product_ne h) (product_roof h)]
  have ha := slots_card a
  have hb := slots_card b
  rw [prod_rho le_rfl] at ha hb
  have h₁ : (2*h-1)+1 = 2*h := by omega
  have h₂ : (4*h^2+2-2*h)+2*h = 4*h^2+2 :=
    Nat.sub_add_cancel (by nlinarith [Nat.le_mul_self h])
  nlinarith

theorem square_difference (h : ℕ) :
    edges ((h+1)^2+h) = edges ((h+2)^2+h) + (2*h^2 + h + 1) := by
  have he := delta (square_extra h)
  rwa [sq_next le_rfl] at he

theorem product_difference (h : ℕ) (g : 1 ≤ h) :
    edges (h*(h+1)+h) = edges ((h+1)*(h+2)+h) + (4*h^2 + 2 - 2*h) := by
  have he := delta (product_extra h g)
  rwa [prod_next le_rfl] at he

/-- Lyudogovskiy, arXiv:2612.35794v1, Conjecture 6.1. -/
theorem conjecture_6_1 : Conjecture61 :=
  ⟨square_stability,product_stability,square_difference,product_difference⟩

#print axioms P10.square_difference
#print axioms P10.product_difference
#print axioms P10.conjecture_6_1
end
end P10
