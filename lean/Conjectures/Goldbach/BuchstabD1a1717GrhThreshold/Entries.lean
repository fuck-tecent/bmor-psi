import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Values

/- Adapted from Goldbach-Proofs, PortWangCorrectionGridOccupationEnumeration, Apache-2.0. -/
namespace Wedge717.Pack
def entries := (List.range 9).flatMap fun k => (comps 5 (k+3)).map (k+3, ·)
def patterns := entries.toFinset

theorem enumeration :
    (∀ (rank : ℕ) (v : List ℕ),
        (rank, v) ∈ entries ↔ 3 ≤ rank ∧ rank ≤ 11 ∧ v.length = 5 ∧ v.sum = rank) ∧ entries.Nodup := by
  let make := fun t w => comps w t
  have spec : ∀ w t : ℕ, (∀ v : List ℕ, v ∈ make t w ↔ v.length = w ∧ v.sum = t) ∧
      (make t w).Nodup := by
    intro w
    induction w with
    | zero =>
      intro t
      change (∀ v : List ℕ, v ∈ (if t = 0 then [[]] else []) ↔ _) ∧ _
      cases t <;> simp [make,comps]
    | succ w ih =>
      intro t
      have eq : make t (w+1) = (List.range (t+1)).flatMap
          (fun k => (make (t-k) w).map (k :: ·)) := by rfl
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

theorem total_fee :
    ∑ c ∈ patterns, fee (c.1-1) c.2 = ((List.range 9).map fun k => cost (k+2)).sum := by
  rw [patterns,List.sum_toFinset _ enumeration.2,entries,List.map_flatMap]
  generalize List.range 9 = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.sum_append,ih,List.map_cons,List.sum_cons,List.map_map]
    rfl

end Wedge717.Pack
