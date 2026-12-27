import Undirected

/-! Definition checks on the actual endpoint sets. -/
namespace P10
noncomputable section

theorem empty_degree : d ⊥ = 0 := by
  have e : stairs 0 = ⊥ := by
    apply YoungDiagram.ext
    ext ⟨i,j⟩
    simp
  rw [←e,d_stairs]

theorem undirected_finite (q : ℕ) : Finite (Unordered q) :=
  Finite.of_surjective (fun p : Arcs q ↦ (⟨endpoints p,p,rfl⟩ : Unordered q))
    (by rintro ⟨e,p,rfl⟩; exact ⟨p,rfl⟩)

theorem Iso.edges_eq {q r : ℕ} (h : Iso q r) : edges q = edges r := by
  obtain ⟨e,he⟩ := h
  let g : Arcs q ≃ Arcs r := Equiv.subtypeEquiv (e.prodCongr e) fun a ↦ he a.1 a.2
  rw [edges,edges,Nat.card_congr g]

/-- Lowering the square stability threshold by one already fails at h = 0. -/
theorem control_square : ¬Iso 1 4 := by
  intro f
  have g : edges 1 = edges 4 + 1 := square_difference 0
  have e := f.edges_eq
  omega

/-- Lowering the product stability threshold by one already fails at h = 1. -/
theorem control_product : ¬Iso 3 7 := by
  intro f
  have g : edges 3 = edges 7 + 4 := product_difference 1 le_rfl
  have e := f.edges_eq
  omega

end
end P10
