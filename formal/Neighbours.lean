import Delete

/-! The sole overlap with the ordinary graph is a pair of consecutive deletions. -/
namespace P10
open YoungDiagram Finset
noncomputable section

def Near (u v : Box) : Prop :=
  ∃ p, (u=east p ∧ v=south p) ∨ (v=east p ∧ u=south p)

variable {q : ℕ} {s : Size} {x y z : Duo} {p u v : Box}

theorem inner_iff {hu : u ∈ peaks (summit s)} {hv : v ∈ peaks (summit s)} :
    (∃ p, p ∈ peaks (cut s u hu ⊓ cut s v hv) ∧ p ∉ peaks (summit s)) ↔ Near u v := by
  constructor
  · rintro ⟨p,h,hn⟩
    obtain ⟨he,hs⟩ := internal (inf_le_left.trans (cut_le hu)) h hn
    obtain ⟨_,a,b⟩ := peak_iff.mp h
    rw [in_double] at a b
    have e : east p = u ∨ east p = v := by
      by_contra! g
      exact a ⟨g,he⟩
    have f : south p = u ∨ south p = v := by
      by_contra! g
      exact b ⟨g,hs⟩
    refine ⟨p,?_⟩
    rcases e with e|e <;> rcases f with f|f
    · exact (split_dirs p (e.trans f.symm)).elim
    · exact Or.inl ⟨e.symm,f.symm⟩
    · exact Or.inr ⟨e.symm,f.symm⟩
    · exact (split_dirs p (e.trans f.symm)).elim
  · rintro ⟨p,h⟩
    have he : east p ∈ peaks (summit s) := by
      rcases h with ⟨e,_⟩ | ⟨e,_⟩
      · exact e ▸ hu
      · exact e ▸ hv
    have e : depth p+2=s p.1 := (peak_summit.mp he : depth (east p)+1=s (east p).1)
    have hn : p ∉ peaks (summit s) := by rw [peak_summit]; omega
    refine ⟨p,peak_iff.mpr ⟨?_,?_,?_⟩,hn⟩
    · rw [in_double,in_summit]
      exact ⟨⟨fun eq ↦ hn (eq.symm ▸ hu),fun eq ↦ hn (eq.symm ▸ hv)⟩,by omega⟩
    · rw [in_double]
      intro g
      exact h.elim (fun l ↦ g.1.1 l.1.symm) (fun r ↦ g.1.2 r.1.symm)
    · rw [in_double]
      intro g
      exact h.elim (fun l ↦ g.1.2 l.2.symm) (fun r ↦ g.1.1 r.2.symm)

theorem cut_regular (t : Threshold q s) {hu : u ∈ peaks (summit s)}
    {hv : v ∈ peaks (summit s)} (ne : u ≠ v) :
    Regular q (cut s u hu) (cut s v hv) ↔ Near u v := by
  have hx : mass (cut s u hu)=q := (child t u hu).property.1
  have hy : mass (cut s v hv)=q := (child t v hv).property.1
  have a : adj (cut s u hu) (cut s v hv) := cut_adj t ne
  rw [reg_iff hx hy, and_iff_right a, ← inner_iff (hu:=hu) (hv:=hv)]
  let w := cut s u hu ⊓ cut s v hv
  let rem := ((peaks (summit s)).erase u).erase v
  have e : rem.card+2 = rho q+1 := by
    have h1 := card_erase_add_one hu
    have h2 := card_erase_add_one (mem_erase.mpr ⟨ne.symm,hv⟩ :
      v ∈ (peaks (summit s)).erase u)
    rw [peaks_card,t.rk] at h1
    unfold rem
    omega
  have sub : rem ⊆ peaks w := by
    intro p hp
    obtain ⟨nv,pu⟩ := mem_erase.mp hp
    obtain ⟨nu,ps⟩ := mem_erase.mp pu
    apply survives (inf_le_left.trans (cut_le hu)) ps
    exact in_double.mpr ⟨⟨nu,nv⟩,(peak_iff.mp ps).1⟩
  constructor
  · intro g
    by_contra! bad
    have le : peaks w ⊆ rem := by
      intro p hp
      have h := bad p hp
      have hbox := (peak_iff.mp hp).1
      obtain ⟨⟨nu,nv⟩,_⟩ := in_double.mp hbox
      exact mem_erase.mpr ⟨nv,mem_erase.mpr ⟨nu,h⟩⟩
    have := card_le_card le
    rw [peaks_card] at this
    change rank w = rho q at g
    omega
  · rintro ⟨p,hp,hn⟩
    have np : p ∉ rem := fun g ↦ hn (mem_erase.mp (mem_erase.mp g).2).2
    have h1 := card_le_card (insert_subset hp sub)
    rw [card_insert_of_notMem np,peaks_card] at h1
    change rem.card+1 ≤ rank w at h1
    have hw : mass w+1=q := (adj_meet hx hy).mp a
    have h2 := rank_le w
    have h3 := Nat.sqrt_le_sqrt (show 4*mass w+1 ≤ 4*q+1 by omega)
    change rank w = rho q
    unfold rho at *
    omega

end
end P10
