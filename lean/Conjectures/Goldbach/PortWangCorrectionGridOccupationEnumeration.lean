import Mathlib

theorem Conjectures.Goldbach.PortWangCorrectionGridOccupationEnumeration : (by
  classical
  exact
    let compositions : ℕ → ℕ → List (List ℕ) := fun total width =>
        (Nat.rec (motive := fun _ => ℕ → List (List ℕ))
          (fun t => if t = 0 then [[]] else [])
          (fun _ prev t => (List.range (t + 1)).flatMap (fun k => (prev (t - k)).map (k :: ·)))
          width) total
    let cases : List (ℕ × List ℕ) :=
      (List.range 9).flatMap (fun k => (compositions (k + 3) 5).map (k + 3, ·))
    show Prop from
      (∀ (rank : ℕ) (v : List ℕ),
        (rank, v) ∈ cases ↔ 3 ≤ rank ∧ rank ≤ 11 ∧ v.length = 5 ∧ v.sum = rank) ∧ cases.Nodup) := by
  intro comps entries
  have spec : ∀ w t : ℕ, (∀ v : List ℕ, v ∈ comps t w ↔ v.length = w ∧ v.sum = t) ∧
      (comps t w).Nodup := by
    intro w
    induction w with
    | zero =>
      intro t
      change (∀ v : List ℕ, v ∈ (if t = 0 then [[]] else []) ↔ _) ∧ _
      cases t <;> simp [comps]
    | succ w ih =>
      intro t
      have eq : comps t (w+1) = (List.range (t+1)).flatMap
          (fun k => (comps (t-k) w).map (k :: ·)) := by rfl
      rw [eq]
      constructor
      · intro v
        simp only [List.mem_flatMap, List.mem_range, List.mem_map]
        constructor
        · rintro ⟨k, hk, u, hu, rfl⟩
          obtain ⟨hlen, hsum⟩ := (ih (t-k)).1 u |>.mp hu
          simp only [List.length_cons, List.sum_cons]
          omega
        · cases v with
          | nil => simp
          | cons k u =>
            simp only [List.length_cons, List.sum_cons]
            rintro ⟨h1,h2⟩
            exact ⟨k, by omega, u, ((ih (t-k)).1 u).mpr (by omega), rfl⟩
      · apply List.nodup_flatMap.mpr
        constructor
        · exact fun k _ => (ih (t-k)).2.map (by intro u v h; exact (List.cons.inj h).2)
        · refine List.pairwise_lt_range.imp ?_
          intro i j hij
          apply List.disjoint_left.mpr
          intro z hi hj
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hi
          obtain ⟨v, _, e⟩ := List.mem_map.mp hj
          exact hij.ne (List.cons.inj e).1.symm
  constructor
  · intro r v
    unfold entries
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨k,hk,u,hu,rfl,rfl⟩
      exact ⟨by omega, by omega, ((spec 5 (k+3)).1 u).mp hu⟩
    · rintro ⟨ha,hb,hv⟩
      exact ⟨r-3, by omega, v, ((spec 5 (r-3+3)).1 v).mpr (by rw [Nat.sub_add_cancel ha]; exact hv),
        Nat.sub_add_cancel ha, rfl⟩
  · unfold entries
    apply List.nodup_flatMap.mpr
    constructor
    · exact fun k _ => (spec 5 (k+3)).2.map (by intro u v h; exact (Prod.mk.inj h).2)
    · refine List.pairwise_lt_range.imp ?_
      intro i j hij
      apply List.disjoint_left.mpr
      intro z hi hj
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hi
      obtain ⟨v, _, e⟩ := List.mem_map.mp hj
      have := (Prod.mk.inj e).1
      omega
