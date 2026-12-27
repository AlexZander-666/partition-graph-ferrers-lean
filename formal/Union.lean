import Deck

/-! Two rank-increasing extensions force a minimum-weight union. -/
namespace P10
open Finset
noncomputable section
variable {x y z w : Duo} {p u v : Box} {q : ℕ}

theorem one_diff (h : x ≤ y) (m : mass x + 1 = mass y) :
    ∃ p, p ∉ boxes x ∧ boxes y = insert p (boxes x) := by
  have a := card_sdiff_add_card_eq_card (boxes_le.mpr h)
  rw [boxes_card,boxes_card] at a
  obtain ⟨p,e⟩ := card_eq_one.mp (show (boxes y \ boxes x).card = 1 by omega)
  have hp : p ∈ boxes y ∧ p ∉ boxes x := mem_sdiff.mp (e.symm ▸ mem_singleton_self p)
  refine ⟨p,hp.2,?_⟩
  ext b
  have hi : b ∈ boxes y ∧ b ∉ boxes x ↔ b=p := by
    rw [← mem_sdiff, e, mem_singleton]
  rw [mem_insert]
  by_cases hb : b ∈ boxes x
  · exact iff_of_true (boxes_le.mpr h hb) (Or.inr hb)
  · simpa [hb] using hi

theorem step_peaks (h : boxes y = insert p (boxes x)) :
    peaks y ⊆ insert p (peaks x) := by
  intro a ha
  rw [peak_iff, h, mem_insert] at ha
  rcases ha with ⟨ha|ha,hr,hs⟩
  · exact mem_insert.mpr (Or.inl ha)
  · exact mem_insert.mpr (Or.inr (peak_iff.mpr ⟨ha,fun e ↦ hr (mem_insert_of_mem e),
      fun s ↦ hs (mem_insert_of_mem s)⟩))

theorem step_rise (h : boxes y = insert p (boxes x)) (lt : rank x < rank y) :
    peaks y = insert p (peaks x) := by
  apply eq_of_subset_of_card_le (step_peaks h)
  have hh := card_insert_le p (peaks x)
  rw [peaks_card] at hh ⊢
  omega

theorem diff_peak (h : boxes y = insert p (boxes x)) (hp : p ∉ boxes x) : p ∈ peaks y := by
  rw [peak_iff,h]
  have ne : east p ≠ p := fun e ↦ Nat.succ_ne_self _ (congrArg (fun a : Box ↦ a.2.2) e)
  have ns : south p ≠ p := fun e ↦ Nat.succ_ne_self _ (congrArg (fun a : Box ↦ a.2.1) e)
  exact ⟨mem_insert_self _ _,fun e ↦ hp (boxes_east ((mem_insert.mp e).resolve_left ne)),
    fun e ↦ hp (boxes_south ((mem_insert.mp e).resolve_left ns))⟩

theorem tip_new (tp : p ∈ peaks x) (ny : p ∉ boxes y) : p ∈ peaks (x ⊔ y) := by
  rw [peak_iff,boxes_join]
  obtain ⟨mem,e,s⟩ := peak_iff.mp tp
  exact ⟨mem_union_left _ mem,
    fun t ↦ (mem_union.mp t).elim e (fun h ↦ ny (boxes_east h)),
    fun t ↦ (mem_union.mp t).elim s (fun h ↦ ny (boxes_south h))⟩

theorem tip_common (tx : p ∈ peaks x) (ty : p ∈ peaks y) : p ∈ peaks (x ⊔ y) := by
  rw [peak_iff,boxes_join]
  rw [peak_iff] at tx ty
  exact ⟨mem_union_left _ tx.1,fun e ↦ (mem_union.mp e).elim tx.2.1 ty.2.1,
    fun e ↦ (mem_union.mp e).elim tx.2.2 ty.2.2⟩

theorem added_rank (hx : valid q x) (hy : valid q y) (adjxy : adj x y)
    (bad : ¬Regular q x y) : rho q + 1 ≤ rank (x ⊔ y) := by
  let w := x ⊓ y
  have mw : mass w + 1 = q := (adj_meet hx.1 hy.1).mp adjxy
  have rwlt : rank w < rho q := by
    have le := rank_le w
    have hs := Nat.sqrt_le_sqrt (show 4*mass w+1 ≤ 4*q+1 by omega)
    have ne : rank w ≠ rho q :=
      fun e ↦ bad ((reg_iff hx.1 hy.1).mpr ⟨adjxy,e⟩)
    unfold rho at *
    omega
  obtain ⟨u,uw,ux⟩ := one_diff (inf_le_left : w ≤ x) (mw.trans hx.1.symm)
  obtain ⟨v,vw,vy⟩ := one_diff (inf_le_right : w ≤ y) (mw.trans hy.1.symm)
  have ex := step_rise ux (rwlt.trans_eq hx.2.symm)
  have ey := step_rise vy (rwlt.trans_eq hy.2.symm)
  have hu : u ∈ peaks x := ex.symm ▸ mem_insert_self _ _
  have hv : v ∈ peaks y := ey.symm ▸ mem_insert_self _ _
  have vx : v ∉ boxes x := by
    intro h
    exact vw (by rw [boxes_meet]
                 exact mem_inter.mpr ⟨h,(peak_iff.mp hv).1⟩)
  have uy : u ∉ boxes y := by
    intro h
    exact uw (by rw [boxes_meet]
                 exact mem_inter.mpr ⟨(peak_iff.mp hu).1,h⟩)
  have subset : insert v (peaks x) ⊆ peaks (x ⊔ y) := by
    intro p hp
    rw [mem_insert] at hp
    rcases hp with rfl | hp
    · rw [sup_comm]
      exact tip_new hv vx
    · rcases mem_insert.mp (ex ▸ hp : p ∈ insert u (peaks w)) with rfl | g
      · exact tip_new hu uy
      · exact tip_common hp (by rw [ey]; exact mem_insert_of_mem g)
  have res := card_le_card subset
  have nv : v ∉ peaks x := fun h ↦ vx (peak_iff.mp h).1
  rwa [card_insert_of_notMem nv, peaks_card, peaks_card, hx.2] at res

theorem join_mass (hx : valid q x) (hy : valid q y) (h : adj x y) : mass (x ⊔ y) = q+1 := by
  have := (adj_meet hx.1 hy.1).mp h
  have m := modular x y
  rw [hx.1,hy.1] at m
  omega

theorem pair_sq (x : Duo) : (rank x+1)^2 ≤ 4*mass x+1 := by
  have h := pair_bound (d (x false)) (d (x true))
  unfold rank mass
  have := weight_lower (x false)
  have := weight_lower (x true)
  omega

def Stable (q : ℕ) : Prop := 4*(q+1)+1 < (rho q+2)^2

theorem stable_iff (s : Stable q) (hx : valid q x) (hy : valid q y) :
    adj x y ↔ Regular q x y := by
  refine ⟨fun h ↦ ?_,fun h ↦ ((reg_iff hx.1 hy.1).mp h).1⟩
  by_contra bad
  have hr := added_rank hx hy h bad
  have hle := Nat.pow_le_pow_left (show rho q+2 ≤ rank (x ⊔ y)+1 by omega) 2
  have hu := pair_sq (x ⊔ y)
  rw [join_mass hx hy h] at hu
  exact (Nat.not_le.mpr s) (hle.trans hu)

theorem stable_next (q : ℕ) : Stable (nextQ q) := by
  unfold Stable
  rw [rho_next]
  exact next_strict q

theorem step_iso (s : Stable q) : Iso q (nextQ q) := by
  obtain ⟨e,g⟩ := regular_equiv q
  refine ⟨e,fun x y ↦ ?_⟩
  rw [stable_iff s x.property y.property, g,
    stable_iff (stable_next q) (e x).property (e y).property]

theorem stable_count (s : Stable q) : Nat.card (Arcs q) = Nat.card (Plain q) := by
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun a ↦
    stable_iff s a.1.property a.2.property)

end
end P10
