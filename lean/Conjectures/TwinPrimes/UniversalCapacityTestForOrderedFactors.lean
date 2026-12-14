import Mathlib

theorem Conjectures.TwinPrimes.UniversalCapacityTestForOrderedFactors : (by
  classical
  exact
    ∀ (n k : ℕ) (v : Fin n → ℝ) (D : ℝ), 1 ≤ k → 0 ≤ D →
    Antitone v → (∀ i, 0 ≤ v i) →
    ((∀ c : Fin k → ℝ, (∀ j, 0 ≤ c j) → (∑ j, c j) = D →
      ∃ f : Fin n → Fin k, ∀ j, (∑ i, if f i = j then v i else 0) ≤ c j) ↔
     (∀ i, (∑ s ∈ Finset.univ.filter (fun s : Fin n => s < i), v s) + (k:ℝ) * v i ≤ D))) := by
  classical
  intro n k v D hk hD hv hn
  let z : Fin k := ⟨0, hk⟩
  have kp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  have mass (S : Finset (Fin n)) (f : Fin n → Fin k) :
      (∑ j : Fin k, ∑ i ∈ S, if f i = j then v i else 0) = ∑ i ∈ S, v i := by
    rw [Finset.sum_comm]
    simp
  constructor
  · intro pack i
    let A := Finset.univ.filter (fun s : Fin n => s < i)
    let P := ∑ s ∈ A, v s
    have p0 : 0 ≤ P := Finset.sum_nonneg fun s _ => hn s
    have pd : P ≤ D := by
      let b := fun j : Fin k => if j = z then D else (0 : ℝ)
      have bs : ∑ j, b j = D := by simp [b]
      obtain ⟨g, hg⟩ := pack b (by intro j; unfold b; split <;> positivity) bs
      calc
        P ≤ ∑ s, v s := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ A) (fun s _ _ => hn s)
        _ = (∑ j : Fin k, ∑ s, if g s = j then v s else 0) := (mass Finset.univ g).symm
        _ ≤ ∑ j, b j := Finset.sum_le_sum fun j _ => hg j
        _ = D := bs
    let t := (D - P) / (k : ℝ)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr pd) kp.le
    have kt : (k : ℝ) * t = D - P := by
      unfold t
      field_simp
    let c := fun j : Fin k => t + if j = z then P else 0
    have cs : ∑ j, c j = D := by
      simp [c, Finset.sum_add_distrib, kt]
    have cn : ∀ j, 0 ≤ c j := by
      intro j
      unfold c
      split <;> positivity
    obtain ⟨f, hf⟩ := pack c cn cs
    change P + (k : ℝ) * v i ≤ D
    by_contra! bad
    have lt : t < v i := by
      by_contra! h
      linarith [mul_le_mul_of_nonneg_left h kp.le]
    have nonneg (s : Fin n) (j : Fin k) : 0 ≤ (if f s = j then v s else 0) := by
      split
      · exact hn s
      · exact le_rfl
    have forced (s : Fin n) (hs : s ≤ i) : f s = z := by
      by_contra ne
      have h : v s ≤ c (f s) := by
        have u := Finset.single_le_sum
          (f := fun a => if f a = f s then v a else 0)
          (fun a _ => nonneg a (f s)) (Finset.mem_univ s)
        simpa using u.trans (hf (f s))
      simp [c, ne] at h
      exact (not_le.mpr lt) ((hv hs).trans h)
    have ia : i ∉ A := by simp [A]
    have bound : v i + P ≤ c z := by
      calc
        v i + P = ∑ s ∈ insert i A, v s := by
          rw [Finset.sum_insert ia]
        _ = ∑ s ∈ insert i A, if f s = z then v s else 0 := by
          refine Finset.sum_congr rfl fun s hs => ?_
          have hsi : s ≤ i := by
            rcases Finset.mem_insert.mp hs with rfl | h
            · exact le_rfl
            · exact le_of_lt (show s < i from (Finset.mem_filter.mp h).2)
          simp [forced s hsi]
        _ ≤ ∑ s, if f s = z then v s else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun s _ _ => nonneg s z)
        _ ≤ c z := hf z
    exact (not_le.mpr lt) (by simpa [c] using bound)
  · intro test c hc hsum
    have aux (m : ℕ) : ∀ S : Finset (Fin n), S.card ≤ m →
        ∃ f : Fin n → Fin k, ∀ j, (∑ s ∈ S, if f s = j then v s else 0) ≤ c j := by
      induction m with
      | zero =>
        intro S hS
        have e := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
        exact ⟨fun _ => z, by simpa [e] using hc⟩
      | succ m ih =>
        intro S hS
        by_cases h : S.Nonempty
        · let i := S.max' h
          have hi : i ∈ S := S.max'_mem h
          let A := S.erase i
          have ha : A.card ≤ m := by
            have eq : A.card = S.card - 1 := Finset.card_erase_of_mem hi
            omega
          obtain ⟨f, hf⟩ := ih A ha
          have sub : A ⊆ Finset.univ.filter (fun s : Fin n => s < i) := by
            intro s hs
            obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hs
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne
              (Finset.le_max' S s mem) ne⟩
          have budget : (∑ s ∈ A, v s) + (k : ℝ) * v i ≤ D :=
            le_trans (add_le_add (Finset.sum_le_sum_of_subset_of_nonneg sub (fun s _ _ => hn s)) le_rfl) (test i)
          have room : ∃ j : Fin k, (∑ s ∈ A, if f s = j then v s else 0) + v i ≤ c j := by
            by_contra! no
            have u := Finset.sum_lt_sum_of_nonempty
              (show (Finset.univ : Finset (Fin k)).Nonempty from ⟨z, Finset.mem_univ _⟩)
              (fun j _ => no j)
            rw [hsum, Finset.sum_add_distrib, mass A f, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at u
            exact (not_lt_of_ge budget) u
          obtain ⟨j, hj⟩ := room
          let g := fun s => if s = i then j else f s
          refine ⟨g, fun l => ?_⟩
          have eq : (∑ s ∈ A, if g s = l then v s else 0) =
              ∑ s ∈ A, if f s = l then v s else 0 := by
            refine Finset.sum_congr rfl fun s hs => ?_
            simp [g, (Finset.mem_erase.mp hs).1]
          have e : insert i A = S := Finset.insert_erase hi
          have ni : i ∉ A := Finset.notMem_erase _ _
          rw [← e, Finset.sum_insert ni, eq]
          by_cases jl : j = l
          · subst l
            simpa [g, add_comm] using hj
          · simpa [g, jl] using hf l
        · have e := Finset.not_nonempty_iff_eq_empty.mp h
          exact ⟨fun _ => z, by simpa [e] using hc⟩
    exact aux _ Finset.univ le_rfl
