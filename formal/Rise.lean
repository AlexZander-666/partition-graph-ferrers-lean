import Encode

/-! Raising both staircase lengths and leaving the residual diagrams fixed. -/
namespace P10
open YoungDiagram Finset
noncomputable section

def Rise (X Z : Y) : Prop :=
  ∃ P Q, Small (d X) P Q ∧ Rep (d X) P Q X ∧ Rep (d X+1) P Q Z

variable {X Z W U : Y} {x y z w : Duo} {s q : ℕ}

theorem exists_rise (h : Fits X) : ∃ Z, Rise X Z := by
  obtain ⟨P,Q,sm,hx⟩ := encode X h
  have hs : Small (d X+1) P Q := Nat.le_succ_of_le sm
  exact ⟨make _ _ _ hs,P,Q,sm,hx,make_rep hs⟩

theorem exists_fall (h : Z.cells.card < tri (d Z) + d Z) : ∃ X, Rise X Z := by
  obtain ⟨P,Q,sm,hz⟩ := encode Z h.le
  have hw := hz.card sm
  have sm' : Small (d Z-1) P Q := by unfold Small; omega
  let X := make _ _ _ sm'
  have eq : d X = d Z - 1 := (make_rep sm').degree sm'
  refine ⟨X,P,Q,?_⟩
  rw [eq, show d Z - 1 + 1 = d Z by omega]
  exact ⟨sm',make_rep sm',hz⟩

theorem Rise.src (f : Rise X Z) : Fits X := by
  obtain ⟨_,_,sm,h,_⟩ := f
  exact h.fits sm

theorem Rise.dst (f : Rise X Z) : d Z = d X + 1 := by
  obtain ⟨_,_,sm,_,h⟩ := f
  exact h.degree (Nat.le_succ_of_le sm)

theorem Rise.wt (f : Rise X Z) : Z.cells.card = X.cells.card + (d X+1) := by
  obtain ⟨_,_,sm,hx,hz⟩ := f
  rw [hx.card sm, hz.card (Nat.le_succ_of_le sm), tri_succ]
  omega

theorem Rise.cmp (f : Rise X Z) (g : Rise W U) (eq : d X = d W) :
    X ≤ W ↔ Z ≤ U := by
  obtain ⟨P,Q,sm,hx,hz⟩ := f
  obtain ⟨A,B,sm',hw,hu⟩ := g
  rw [eq] at hx hz
  rw [hx.le_iff hw sm', hz.le_iff hu (Nat.le_succ_of_le sm')]

theorem Rise.eq_iff (f : Rise X Z) (g : Rise W U) : X = W ↔ Z = U := by
  constructor
  · rintro rfl
    exact le_antisymm ((f.cmp g rfl).mp le_rfl) ((g.cmp f rfl).mp le_rfl)
  · rintro rfl
    have eq : d X = d W := Nat.succ.inj (f.dst.symm.trans g.dst)
    exact le_antisymm ((f.cmp g eq).mpr le_rfl) ((g.cmp f eq.symm).mpr le_rfl)

def nextQ (q : ℕ) := q + rho q + 2

theorem next_strict (q : ℕ) : 4 * (nextQ q + 1) + 1 < (rho q + 4)^2 := by
  unfold nextQ
  nlinarith [rho_upper q]

@[simp] theorem rho_next (q : ℕ) : rho (nextQ q) = rho q + 2 := by
  have h : rho q + 3 = Nat.sqrt (4 * nextQ q + 1) := by
    apply Nat.eq_sqrt'.mpr
    constructor
    · unfold nextQ
      nlinarith [rho_lower q]
    · have he : rho q + 3 + 1 = rho q + 4 := by omega
      rw [he]
      have := next_strict q
      omega
  unfold rho at h ⊢
  omega

def Good (q : ℕ) (x : Duo) : Prop := mass x ≤ q ∧ rank x = rho q

theorem good_bounds (g : Good q x) (b : Bool) : Fits (x b) := by
  have h := rank_le x
  have u := Nat.sqrt_le_sqrt (show 4*mass x+1 ≤ 4*q+1 by have := g.1; omega)
  have eq := g.2
  have he : rank x = rho (mass x) := by unfold rho at *; omega
  exact valid_bound (q:=mass x) (x:=x) ⟨rfl,he⟩ b

theorem strict_next_bound {a b : ℕ} (eq : a+b=rho (nextQ q)+1) :
    nextQ q+1 < tri a+tri b := by
  have e : a+b+1=rho q + 4 := by rw [rho_next] at eq; omega
  have h := pair_bound a b
  rw [e] at h
  have := next_strict q
  omega

theorem strict_next (g : Good (nextQ q) x) (b : Bool) :
    (x b).cells.card < tri (d (x b)) + d (x b) := by
  obtain ⟨m,t⟩ := g
  unfold rank at t
  unfold mass at m
  have hl := weight_lower (x false)
  have hr := weight_lower (x true)
  cases b
  · have h := strict_next_bound (q:=q) (a:=d (x false)+1) (b:=d (x true)) (by omega)
    rw [tri_succ] at h
    omega
  · have h := strict_next_bound (q:=q) (a:=d (x false)) (b:=d (x true)+1) (by omega)
    rw [tri_succ] at h
    omega

def Raises (x y : Duo) : Prop := ∀ b, Rise (x b) (y b)

theorem Good.up (g : Good q x) : ∃ z, Raises x z :=
  Classical.skolem.mp fun b ↦ exists_rise (good_bounds g b)

theorem Good.down (g : Good (nextQ q) z) : ∃ x, Raises x z :=
  Classical.skolem.mp fun b ↦ exists_fall (strict_next g b)

theorem Raises.rk (f : Raises x z) : rank z = rank x + 2 := by
  unfold rank
  rw [(f false).dst, (f true).dst]
  omega

theorem Raises.wt (f : Raises x z) : mass z = mass x + rank x + 2 := by
  unfold mass rank
  rw [(f false).wt, (f true).wt]
  omega

theorem Raises.valid_iff (f : Raises x z) (q : ℕ) : valid q x ↔ valid (nextQ q) z := by
  unfold valid
  rw [rho_next, f.rk, f.wt]
  unfold nextQ
  omega

theorem Raises.eq_iff (f : Raises x z) (g : Raises y w) : x=y ↔ z=w := by
  exact ⟨fun h ↦ funext fun b ↦ ((f b).eq_iff (g b)).mp (congrFun h b),
    fun h ↦ funext fun b ↦ ((f b).eq_iff (g b)).mpr (congrFun h b)⟩

theorem same_profile (le : x ≤ y) (hm : mass y = mass x + 1) (hr : rank x = rank y) :
    ∀ b, d (x b) = d (y b) := by
  have hf := cells_subset_iff.mpr (le false)
  have ht := cells_subset_iff.mpr (le true)
  have h1 := card_le_card hf
  have h2 := card_le_card ht
  unfold mass at hm
  unfold rank at hr
  by_cases h : (y false).cells.card ≤ (x false).cells.card
  · have e := YoungDiagram.ext (eq_of_subset_of_card_le hf h)
    rw [e] at hr
    intro b
    cases b <;> first | exact congrArg d e | omega
  · have e := YoungDiagram.ext (eq_of_subset_of_card_le ht (by omega))
    rw [e] at hr
    intro b
    cases b <;> first | exact congrArg d e | omega

theorem Raises.inc (f : Raises x z) (g : Raises y w)
    (le : x ≤ y) (hm : mass y = mass x + 1) (hr : rank x = rank y) : z ≤ w :=
  fun b ↦ ((f b).cmp (g b) (same_profile le hm hr b)).mp (le b)

theorem Raises.dec (f : Raises x z) (g : Raises y w)
    (le : z ≤ w) (hm : mass w = mass z + 1) (hr : rank z = rank w) : x ≤ y := by
  intro b
  have e := same_profile le hm hr b
  rw [(f b).dst, (g b).dst] at e
  exact ((f b).cmp (g b) (Nat.succ.inj e)).mpr (le b)

def Regular (q : ℕ) (x y : Duo) : Prop :=
  x ≠ y ∧ ∃ w, mass w + 1 = q ∧ rank w = rho q ∧ w ≤ x ∧ w ≤ y

theorem Raises.regular (f : Raises x z) (g : Raises y w) (hx : valid q x) (hy : valid q y) :
    Regular q x y ↔ Regular (nextQ q) z w := by
  have hx' := (f.valid_iff q).mp hx
  have hy' := (g.valid_iff q).mp hy
  unfold Regular
  rw [ne_eq, f.eq_iff g]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨u,mu,ru,l,r⟩
    obtain ⟨v,h⟩ := Good.up (q:=q) (x:=u) ⟨by omega,ru⟩
    refine ⟨v,?_,?_,h.inc f l (hx.1.trans mu.symm) (ru.trans hx.2.symm),
      h.inc g r (hy.1.trans mu.symm) (ru.trans hy.2.symm)⟩
    · rw [h.wt, ru, nextQ]
      omega
    · rw [h.rk, ru, rho_next]
  · rintro ⟨v,mv,rv,l,r⟩
    obtain ⟨u,h⟩ := Good.down (q:=q) (z:=v) ⟨by omega,rv⟩
    refine ⟨u,?_,?_,h.dec f l (hx'.1.trans mv.symm) (rv.trans hx'.2.symm),
      h.dec g r (hy'.1.trans mv.symm) (rv.trans hy'.2.symm)⟩
    · rw [h.wt, nextQ] at mv
      rw [h.rk, rho_next] at rv
      omega
    · rw [h.rk, rho_next] at rv
      omega

theorem regular_equiv (q : ℕ) :
    ∃ e : V q ≃ V (nextQ q), ∀ x y,
      Regular q x.val y.val ↔ Regular (nextQ q) (e x).val (e y).val := by
  have ex : ∀ x : V q, ∃ z : V (nextQ q), Raises x.val z.val := by
    intro x
    obtain ⟨z,h⟩ := Good.up (q:=q) (x:=x.val) ⟨x.property.1.le,x.property.2⟩
    exact ⟨⟨z,(h.valid_iff q).mp x.property⟩,h⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro x y eq
    exact Subtype.ext (((hf x).eq_iff (hf y)).mpr (congrArg Subtype.val eq))
  have surj : Function.Surjective f := by
    intro z
    obtain ⟨x,h⟩ := Good.down (q:=q) (z:=z.val) ⟨z.property.1.le,z.property.2⟩
    let p : V q := ⟨x,(h.valid_iff q).mpr z.property⟩
    exact ⟨p,Subtype.ext (((hf p).eq_iff h).mp rfl)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,
    fun x y ↦ (hf x).regular (hf y) x.property y.property⟩

end
end P10
