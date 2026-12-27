import Neighbours

/-! Ordered choices of two nonconsecutive corners in a balanced pair. -/
namespace P10
open Finset
noncomputable section

def back (s : Size) : Size := fun b ↦ s b - 1
def links (s : Size) := (peaks (summit (back s))).image (fun p ↦ (east p, south p))
def same (s : Size) := (peaks (summit s)).image (fun p ↦ (p,p))
def forbid (s : Size) := same s ∪ (links s ∪ (links s).image Prod.swap)
def slots (s : Size) := (peaks (summit s) ×ˢ peaks (summit s)) \ forbid s

variable {q : ℕ} {s : Size} {p u v : Box}

theorem east_peak : east p ∈ peaks (summit s) ↔ p ∈ peaks (summit (back s)) := by
  simp only [peak_summit,back,depth,east]
  omega

theorem south_peak : south p ∈ peaks (summit s) ↔ p ∈ peaks (summit (back s)) := by
  simp only [peak_summit,back,depth,south]
  omega

theorem swapped : (u,v) ∈ (links s).image Prod.swap ↔ (v,u) ∈ links s := by
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := mem_image.mp h
    have ex : x = (v,u) := Prod.swap_injective e
    exact ex ▸ hx
  · exact fun h ↦ mem_image.mpr ⟨(v,u),h,rfl⟩

theorem forbid_spec :
    (u,v) ∈ forbid s ↔ u ∈ peaks (summit s) ∧ v ∈ peaks (summit s) ∧ (u=v ∨ Near u v) := by
  rw [forbid,mem_union,mem_union,swapped]
  simp only [same,links,mem_image,Prod.mk.injEq]
  constructor
  · rintro (⟨p,h,rfl,rfl⟩ | ⟨p,h,rfl,rfl⟩ | ⟨p,h,rfl,rfl⟩)
    · exact ⟨h,h,Or.inl rfl⟩
    · exact ⟨east_peak.mpr h,south_peak.mpr h, Or.inr ⟨p,Or.inl ⟨rfl,rfl⟩⟩⟩
    · exact ⟨south_peak.mpr h,east_peak.mpr h, Or.inr ⟨p,Or.inr ⟨rfl,rfl⟩⟩⟩
  · rintro ⟨hu,hv,rfl | ⟨p,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩⟩
    · exact Or.inl ⟨_,hu,rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨p,east_peak.mp hu,rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨p,east_peak.mp hv,rfl,rfl⟩)

theorem slot_spec :
    (u,v) ∈ slots s ↔ u ∈ peaks (summit s) ∧ v ∈ peaks (summit s) ∧ u ≠ v ∧ ¬Near u v := by
  rw [slots,mem_sdiff,mem_product,forbid_spec]
  tauto

theorem east_inj : Function.Injective east := by
  rintro ⟨x,i,j⟩ ⟨y,k,l⟩ e
  simpa [east] using e

theorem links_count (s : Size) : (links s).card = (s false - 1) + (s true - 1) := by
  have inj : Function.Injective (fun p ↦ (east p,south p)) :=
    fun _ _ h ↦ east_inj (congrArg Prod.fst h)
  rw [links,card_image_of_injective _ inj,peaks_card,summit_rank]
  rfl

theorem links_lt {a b : Box} (h : (a,b) ∈ links s) : a.2.1 < b.2.1 := by
  obtain ⟨p,_,e⟩ := mem_image.mp h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  exact Nat.lt_succ_self _

theorem links_gt {a b : Box} (h : (a,b) ∈ (links s).image Prod.swap) : b.2.1 < a.2.1 := by
  exact links_lt (swapped.mp h)

theorem forbid_count (s : Size) :
    (forbid s).card = (s false + s true) + 2 * ((s false - 1)+(s true - 1)) := by
  have d1 : Disjoint (same s) (links s ∪ (links s).image Prod.swap) := by
    rw [disjoint_left]
    rintro a h g
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact (mem_union.mp g).elim (fun x ↦ (lt_irrefl _) (links_lt x))
      (fun x ↦ (lt_irrefl _) (links_gt x))
  have d2 : Disjoint (links s) ((links s).image Prod.swap) := by
    rw [disjoint_left]
    rintro ⟨a,b⟩ h g
    exact (lt_asymm (links_lt h)) (links_gt g)
  have inj : Function.Injective (fun p : Box ↦ (p,p)) := fun _ _ h ↦ congrArg Prod.fst h
  rw [forbid,card_union_of_disjoint d1,card_union_of_disjoint d2,same,
    card_image_of_injective _ inj,peaks_card,summit_rank,
    card_image_of_injective _ Prod.swap_injective, links_count, two_mul]

theorem slots_card (t : Threshold q s) :
    (slots s).card + ((rho q + 1) + 2 * (rho q - 1)) = (rho q+1)^2 := by
  have sub : forbid s ⊆ peaks (summit s) ×ˢ peaks (summit s) := by
    rintro ⟨u,v⟩ h
    obtain ⟨a,b,_⟩ := forbid_spec.mp h
    exact mem_product.mpr ⟨a,b⟩
  have h := card_sdiff_add_card_eq_card sub
  rw [forbid_count,card_product,peaks_card,t.rk] at h
  have he := t.rk
  rw [summit_rank] at he
  have f := t.pos false
  have g := t.pos true
  rw [slots,pow_two]
  omega

end
end P10
