import Controls

/-! A consumer of the frozen core proof. The four statements below use ordinary
ordered pairs of Young diagrams, unions of differences, and unordered endpoints.
There are no assumptions from the ambient partition graph. -/
namespace Readback
noncomputable section

abbrev Point (q : ℕ) :=
  {p : YoungDiagram × YoungDiagram //
    p.1.cells.card + p.2.cells.card = q ∧
    p.1.rowLens.toFinset.card + p.2.rowLens.toFinset.card = Nat.sqrt (4*q+1) - 1}

def D (a b : YoungDiagram) : ℕ :=
  ((a.cells \ b.cells) ∪ (b.cells \ a.cells)).card

def Adj {q : ℕ} (x y : Point q) : Prop :=
  D x.val.1 y.val.1 + D x.val.2 y.val.2 = 2

def Isomorphic (q r : ℕ) : Prop :=
  ∃ f : Point q ≃ Point r, ∀ x y, Adj x y ↔ Adj (f x) (f y)

abbrev Edges (q : ℕ) :=
  {s : Set (Point q) // ∃ x y : Point q, Adj x y ∧ s = {x,y}}

def e (q : ℕ) : ℤ := Nat.card (Edges q)

def Original : Prop :=
  (∀ h k l : ℕ, h + 2 ≤ k → h + 2 ≤ l → Isomorphic (k^2+h) (l^2+h)) ∧
  (∀ h k l : ℕ, h + 1 ≤ k → h + 1 ≤ l → Isomorphic (k*(k+1)+h) (l*(l+1)+h)) ∧
  (∀ h : ℕ, e ((h+1)^2+h) - e ((h+2)^2+h) = 2*(h:ℤ)^2+h+1) ∧
  (∀ h : ℕ, 1 ≤ h → e (h*(h+1)+h) - e ((h+1)*(h+2)+h) = 4*(h:ℤ)^2-2*h+2)

def points (q : ℕ) : Point q ≃ P10.V q where
  toFun x := ⟨fun b ↦ if b then x.val.2 else x.val.1, x.property⟩
  invFun x := ⟨(x.val false, x.val true), x.property⟩
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    funext b
    cases b <;> rfl

theorem delta_eq (x y : YoungDiagram) : D x y = P10.dist x y := by
  unfold D P10.dist
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro a h g
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp g).1

theorem relation {q : ℕ} (x y : Point q) :
    Adj x y ↔ P10.adj (points q x).val (points q y).val := by
  rw [Adj,delta_eq,delta_eq]
  exact Iff.rfl

theorem transfer {q r : ℕ} (h : P10.Iso q r) : Isomorphic q r := by
  obtain ⟨f,hf⟩ := h
  refine ⟨((points q).trans f).trans (points r).symm,fun x y ↦ ?_⟩
  rw [relation,relation]
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  exact hf _ _

def send (q : ℕ) (s : Edges q) : P10.Unordered q :=
  ⟨(points q) '' s.val, by
    obtain ⟨x,y,h,a⟩ := s.property
    refine ⟨⟨(points q x,points q y),(relation x y).mp h⟩,?_⟩
    change ({points q x,points q y} : Set (P10.V q)) = (points q) '' s.val
    rw [a, Set.image_pair]⟩

theorem send_bij (q : ℕ) : Function.Bijective (send q) := by
  constructor
  · intro s t h
    apply Subtype.ext
    apply (Set.image_injective.mpr (points q).injective)
    exact congrArg Subtype.val h
  · rintro ⟨_,⟨⟨x,y⟩,h⟩,rfl⟩
    have a : Adj ((points q).symm x) ((points q).symm y) := by
      rw [relation,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      exact h
    refine ⟨⟨{(points q).symm x,(points q).symm y},_,_,a,rfl⟩,?_⟩
    apply Subtype.ext
    change (points q) '' {(points q).symm x,(points q).symm y} = {x,y}
    rw [Set.image_pair,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem finite_edges (q : ℕ) : Finite (Edges q) := by
  let := P10.undirected_finite q
  exact Finite.of_injective (send q) (send_bij q).1

theorem count (q : ℕ) : e q = (Nat.card (P10.Unordered q) : ℤ) := by
  unfold e
  rw [Nat.card_congr (Equiv.ofBijective _ (send_bij q))]

theorem original : Original := by
  obtain ⟨s,p,a,b⟩ := P10.literal_6_1
  refine ⟨fun h k l u v ↦ transfer (s h k l u v),fun h k l u v ↦ transfer (p h k l u v),?_,?_⟩
  · intro h
    rw [count,count]
    exact a h
  · intro h u
    rw [count,count]
    exact b h u

/-- Any simultaneous rise of the labels preserves and reflects true edges on a stable level. -/
theorem labels {q : ℕ} {x y z w : P10.Duo} (s : P10.Stable q)
    (hx : P10.valid q x) (hy : P10.valid q y) (f : P10.Raises x z) (g : P10.Raises y w) :
    P10.adj x y ↔ P10.adj z w := by
  rw [P10.stable_iff s hx hy, P10.stable_iff (P10.stable_next q)
    ((f.valid_iff q).mp hx) ((g.valid_iff q).mp hy)]
  exact f.regular g hx hy

#print Readback.Point
#print Readback.D
#print Readback.Adj
#print Readback.Isomorphic
#print Readback.Edges
#print Readback.e
#print Readback.Original
#print Readback.points
#check Readback.delta_eq
#check Readback.relation
#check Readback.transfer
#print Readback.send
#check Readback.send_bij
#check Readback.finite_edges
#check Readback.count
#check Readback.original
#check Readback.labels
#print axioms Readback.Point
#print axioms Readback.D
#print axioms Readback.Adj
#print axioms Readback.Isomorphic
#print axioms Readback.Edges
#print axioms Readback.e
#print axioms Readback.Original
#print axioms Readback.points
#print axioms Readback.delta_eq
#print axioms Readback.relation
#print axioms Readback.transfer
#print axioms Readback.send
#print axioms Readback.send_bij
#print axioms Readback.finite_edges
#print axioms Readback.count
#print axioms Readback.original
#print axioms Readback.labels
end
end Readback
