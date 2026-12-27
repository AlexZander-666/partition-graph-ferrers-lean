import Union

/-! Both stability statements with their sharp lower endpoints. -/
namespace P10
noncomputable section

theorem iso_refl (q : ℕ) : Iso q q := ⟨Equiv.refl _,fun _ _ ↦ Iff.rfl⟩

theorem Iso.symm {q r : ℕ} (f : Iso q r) : Iso r q := by
  obtain ⟨e,h⟩ := f
  refine ⟨e.symm,fun x y ↦ ?_⟩
  simpa using (h (e.symm x) (e.symm y)).symm

theorem Iso.trans {q r s : ℕ} (f : Iso q r) (g : Iso r s) : Iso q s := by
  obtain ⟨e,h⟩ := f
  obtain ⟨a,b⟩ := g
  exact ⟨e.trans a,fun x y ↦ (h x y).trans (b (e x) (e y))⟩

theorem chain (f : ℕ → ℕ) (m : ℕ) (step : ∀ k, m ≤ k → Iso (f k) (f (k+1)))
    (k l : ℕ) (hk : m ≤ k) (hl : m ≤ l) : Iso (f k) (f l) := by
  have h : ∀ i, m ≤ i → Iso (f m) (f i) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact iso_refl _
    | succ n hn ih => exact ih.trans (step n hn)
  exact (h k hk).symm.trans (h l hl)

theorem sq_rho {k h : ℕ} (g : h ≤ k) : rho ((k+1)^2 + h) = 2*k+1 := by
  have e : 2*k+2 = Nat.sqrt (4*((k+1)^2+h)+1) := by
    apply Nat.eq_sqrt'.mpr
    constructor <;> nlinarith
  unfold rho
  omega

theorem prod_rho {k h : ℕ} (g : h ≤ k) : rho (k*(k+1) + h) = 2*k := by
  have e : 2*k+1 = Nat.sqrt (4*(k*(k+1)+h)+1) := by
    apply Nat.eq_sqrt'.mpr
    constructor <;> nlinarith
  unfold rho
  omega

theorem sq_next {k h : ℕ} (g : h ≤ k) :
    nextQ ((k+1)^2+h) = (k+2)^2+h := by
  rw [nextQ,sq_rho g]
  ring

theorem prod_next {k h : ℕ} (g : h ≤ k) :
    nextQ (k*(k+1)+h) = (k+1)*(k+2)+h := by
  rw [nextQ,prod_rho g]
  ring

theorem square_stability (h k l : ℕ) (hk : h + 2 ≤ k) (hl : h + 2 ≤ l) :
    Iso (k^2 + h) (l^2 + h) := by
  refine chain (fun i ↦ i^2+h) (h+2) ?_ k l hk hl
  intro i hi
  cases i with
  | zero => omega
  | succ n =>
    have g : h ≤ n := by omega
    have s : Stable ((n+1)^2+h) := by
      rw [Stable,sq_rho g]
      nlinarith
    have := step_iso s
    rw [sq_next g] at this
    exact this

theorem product_stability (h k l : ℕ) (hk : h + 1 ≤ k) (hl : h + 1 ≤ l) :
    Iso (k*(k+1)+h) (l*(l+1)+h) := by
  refine chain (fun i ↦ i*(i+1)+h) (h+1) ?_ k l hk hl
  intro i hi
  have g : h ≤ i := by omega
  have s : Stable (i*(i+1)+h) := by
    rw [Stable,prod_rho g]
    nlinarith
  have := step_iso s
  rw [prod_next g] at this
  exact this

#print axioms P10.square_stability
#print axioms P10.product_stability

end
end P10
