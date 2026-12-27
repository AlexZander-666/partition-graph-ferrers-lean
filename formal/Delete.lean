import Summit

/-! Deleting one terminal cell, including last rows and empty components. -/
namespace P10
open YoungDiagram Finset
noncomputable section

variable {q : ℕ} {s : Size} {x y z : Duo} {p u v : Box}

theorem terminal {b : Bool} {i j k l : ℕ} (h : (b,i,j) ∈ peaks x)
    (g : (k,l) ∈ x b) (le : (i,j) ≤ (k,l)) : i=k ∧ j=l := by
  obtain ⟨_,e,a⟩ := mem_tips.mp (peak_mem.mp h)
  rw [Prod.mk_le_mk] at le
  constructor
  · by_contra h'
    exact a ((x b).up_left_mem (by omega) le.2 g)
  · by_contra h'
    exact e ((x b).up_left_mem le.1 (by omega) g)

def cut (s : Size) (u : Box) (h : u ∈ peaks (summit s)) : Duo :=
  fun b ↦ {
    cells := ((summit s) b).cells.filter fun a ↦ (b,a) ≠ u
    isLowerSet := by
      rintro ⟨i,j⟩ ⟨k,l⟩ le hm
      rw [mem_coe,mem_filter,mem_cells] at hm ⊢
      refine ⟨((summit s) b).isLowerSet le hm.1,?_⟩
      intro eq
      subst u
      obtain ⟨rfl,rfl⟩ := terminal h hm.1 le
      exact hm.2 rfl }

theorem cut_boxes (h : u ∈ peaks (summit s)) :
    boxes (cut s u h) = (boxes (summit s)).erase u := by
  ext ⟨b,i,j⟩
  rw [box_mem,mem_erase,box_mem,← mem_cells]
  exact mem_filter.trans and_comm

theorem cut_le (h : u ∈ peaks (summit s)) : cut s u h ≤ summit s := by
  rw [← boxes_le,cut_boxes]
  exact erase_subset _ _

theorem cut_mass (h : u ∈ peaks (summit s)) :
    mass (cut s u h)+1 = mass (summit s) := by
  rw [← boxes_card,← boxes_card (summit s),cut_boxes]
  exact card_erase_add_one (peak_iff.mp h).1

theorem survives (le : x ≤ y) (hp : p ∈ peaks y) (hx : p ∈ boxes x) : p ∈ peaks x := by
  rw [peak_iff] at hp ⊢
  exact ⟨hx,mt (fun h ↦ boxes_le.mpr le h) hp.2.1, mt (fun h ↦ boxes_le.mpr le h) hp.2.2⟩

theorem internal (le : x ≤ summit s) (hx : p ∈ peaks x) (hn : p ∉ peaks (summit s)) :
    east p ∈ boxes (summit s) ∧ south p ∈ boxes (summit s) := by
  have g := in_summit.mp (boxes_le.mpr le (peak_iff.mp hx).1)
  rw [peak_summit] at hn
  rw [in_summit,in_summit]
  simp only [depth, east, south] at *
  omega

theorem split_dirs (p : Box) : east p ≠ south p :=
  fun e ↦ Nat.ne_of_lt (Nat.lt_succ_self p.2.1) (congrArg (fun w : Box ↦ w.2.1) e)

theorem cut_peaks (h : u ∈ peaks (summit s)) :
    peaks (cut s u h) = (peaks (summit s)).erase u := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨g,a,b⟩ := peak_iff.mp hp
    rw [cut_boxes] at g a b
    refine mem_erase.mpr ⟨(mem_erase.mp g).1,?_⟩
    by_contra hn
    obtain ⟨he,hs⟩ := internal (cut_le h) hp hn
    have e : east p = u := by by_contra ne; exact a (mem_erase.mpr ⟨ne,he⟩)
    have f : south p = u := by by_contra ne; exact b (mem_erase.mpr ⟨ne,hs⟩)
    exact split_dirs p (e.trans f.symm)
  · intro p hp
    obtain ⟨ne,g⟩ := mem_erase.mp hp
    apply survives (cut_le h) g
    rw [cut_boxes]
    exact mem_erase.mpr ⟨ne,(peak_iff.mp g).1⟩

theorem cut_rank (h : u ∈ peaks (summit s)) :
    rank (cut s u h)+1 = rank (summit s) := by
  rw [← peaks_card,← peaks_card (summit s),cut_peaks]
  exact card_erase_add_one h

def child (t : Threshold q s) (u : Box) (h : u ∈ peaks (summit s)) : V q :=
  ⟨cut s u h, Nat.succ.inj ((cut_mass h).trans t.wt), Nat.succ.inj ((cut_rank h).trans t.rk)⟩

theorem cut_inj {hu : u ∈ peaks (summit s)} {hv : v ∈ peaks (summit s)}
    (e : cut s u hu = cut s v hv) : u=v := by
  have a := congrArg peaks e
  rw [cut_peaks, cut_peaks] at a
  by_contra ne
  have g : u ∈ (peaks (summit s)).erase v := mem_erase.mpr ⟨ne,hu⟩
  rw [← a] at g
  exact notMem_erase _ _ g

theorem cut_join {hu : u ∈ peaks (summit s)} {hv : v ∈ peaks (summit s)} (ne : u ≠ v) :
    cut s u hu ⊔ cut s v hv = summit s := by
  apply boxes_inj
  rw [boxes_join,cut_boxes,cut_boxes]
  ext p
  simp only [mem_union,mem_erase]
  by_cases e : p=u
  · subst p
    simp [ne]
  · simp [e]

theorem in_double {hu : u ∈ peaks (summit s)} {hv : v ∈ peaks (summit s)} :
    p ∈ boxes (cut s u hu ⊓ cut s v hv) ↔
      (p ≠ u ∧ p ≠ v) ∧ p ∈ boxes (summit s) := by
  rw [boxes_meet,mem_inter,cut_boxes,cut_boxes,mem_erase,mem_erase]
  tauto

theorem cut_adj (t : Threshold q s) {hu : u ∈ peaks (summit s)}
    {hv : v ∈ peaks (summit s)} (ne : u ≠ v) : adj (cut s u hu) (cut s v hv) := by
  have hx := (child t u hu).property.1
  have hy := (child t v hv).property.1
  have m := modular (cut s u hu) (cut s v hv)
  change mass (cut s u hu)=q at hx
  change mass (cut s v hv)=q at hy
  rw [adj_meet hx hy]
  rw [cut_join ne,t.wt,hx,hy] at m
  omega

theorem cut_of_le (t : Threshold q s) (hx : valid q x) (le : x ≤ summit s) :
    ∃ u, ∃ h : u ∈ peaks (summit s), cut s u h = x := by
  obtain ⟨u,nu,h⟩ := one_diff le (hx.1 ▸ t.wt.symm)
  refine ⟨u,diff_peak h nu,boxes_inj ?_⟩
  rw [cut_boxes,h,erase_insert nu]

end
end P10
