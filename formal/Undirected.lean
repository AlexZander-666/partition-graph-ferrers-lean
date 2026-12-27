import Proof

/-! A second, literal formulation using unordered sets of endpoints and integer differences. -/
namespace P10
noncomputable section
variable {q : ℕ}

theorem adj_flip {x y : Duo} (a : adj x y) : adj y x := by
  unfold adj dist at *
  omega

theorem adj_ne {x y : Duo} (a : adj x y) : x ≠ y := by
  rintro rfl
  simp [adj,dist] at a

def flipArc (p : Arcs q) : Arcs q := ⟨(p.val.2,p.val.1),adj_flip p.property⟩

theorem flip_ne (p : Arcs q) : p ≠ flipArc p := by
  intro eq
  exact adj_ne p.property (congrArg (fun a : Arcs q ↦ a.val.1.val) eq)

def endpoints (p : Arcs q) : Set (V q) := {p.val.1,p.val.2}

/-- The set of unordered two-element endpoint sets of edges. -/
abbrev Unordered (q : ℕ) := ↥(Set.range (endpoints (q:=q)))

def orient (e : Unordered q) : Arcs q := Classical.choose e.property

theorem orient_spec (e : Unordered q) : endpoints (orient e) = e.val :=
  Classical.choose_spec e.property

def ordered (z : Unordered q × Bool) : Arcs q :=
  if z.2 then flipArc (orient z.1) else orient z.1

theorem ordered_ends (z : Unordered q × Bool) : endpoints (ordered z) = z.1.val := by
  unfold ordered
  split
  · exact (Set.pair_comm _ _).trans (orient_spec z.1)
  · exact orient_spec _

theorem ordered_bij (q : ℕ) : Function.Bijective (ordered (q:=q)) := by
  constructor
  · rintro ⟨e,i⟩ ⟨f,j⟩ eq
    have en := congrArg endpoints eq
    rw [ordered_ends,ordered_ends] at en
    have ef : e = f := Subtype.ext en
    subst f
    cases i <;> cases j
    · rfl
    · exact (flip_ne (orient e) eq).elim
    · exact (flip_ne (orient e) eq.symm).elim
    · rfl
  · intro a
    let e : Unordered q := ⟨endpoints a, a,rfl⟩
    have h : endpoints (orient e) = endpoints a := orient_spec e
    unfold endpoints at h
    rcases Set.pair_eq_pair_iff.mp h with h₁|h₂
    · exact ⟨(e,false),Subtype.ext (Prod.ext h₁.1 h₁.2)⟩
    · exact ⟨(e,true),Subtype.ext (Prod.ext h₂.2 h₂.1)⟩

theorem arcs_twice (q : ℕ) : Nat.card (Arcs q) = Nat.card (Unordered q) * 2 := by
  have e := Equiv.ofBijective _ (ordered_bij q)
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α:=Bool), Fintype.card_bool]

theorem edges_unordered (q : ℕ) : edges q = Nat.card (Unordered q) := by
  rw [edges,arcs_twice]
  omega

/-- Every term on the right is evaluated in the integers. -/
def Literal61 : Prop :=
  (∀ h k l : ℕ, h + 2 ≤ k → h + 2 ≤ l → Iso (k^2+h) (l^2+h)) ∧
  (∀ h k l : ℕ, h + 1 ≤ k → h + 1 ≤ l → Iso (k*(k+1)+h) (l*(l+1)+h)) ∧
  (∀ h : ℕ, (Nat.card (Unordered ((h+1)^2+h)) : ℤ) -
    Nat.card (Unordered ((h+2)^2+h)) = 2*(h:ℤ)^2 + h + 1) ∧
  (∀ h : ℕ, 1 ≤ h → (Nat.card (Unordered (h*(h+1)+h)) : ℤ) -
    Nat.card (Unordered ((h+1)*(h+2)+h)) = 4*(h:ℤ)^2 - 2*h + 2)

theorem literal_6_1 : Literal61 := by
  refine ⟨square_stability,product_stability,?_,?_⟩
  · intro h
    rw [← edges_unordered,← edges_unordered,square_difference]
    push_cast
    ring
  · intro h g
    rw [← edges_unordered,← edges_unordered,product_difference h g,
      Nat.cast_add,Nat.cast_sub (show 2*h ≤ 4*h^2+2 by nlinarith [Nat.le_mul_self h])]
    push_cast
    ring

#print axioms P10.arcs_twice
#print axioms P10.literal_6_1
end
end P10
