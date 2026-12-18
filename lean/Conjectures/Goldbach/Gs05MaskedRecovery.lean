import Mathlib

private abbrev BoxR := Set.Icc (0 : ℝ) 1

private noncomputable def stepR (a x y z : ℝ) := x + (y+z+(a-3)*x-x^2)/5

private theorem monoR {a x X y Y z Z : ℝ} (ha : 0 ≤ a)
    (hx : x ≤ X) (hX : X ≤ 1) (hy : y ≤ Y) (hz : z ≤ Z) :
    stepR a x y z ≤ stepR a X Y Z := by
  unfold stepR
  linarith only [hy, hz, mul_nonneg (sub_nonneg.mpr hx)
    (show 0 ≤ a + 2 - X - x by linarith)]

private theorem boundR {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 2)
    (x y z : BoxR) : stepR a x y z ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · have e := monoR ha.1 x.property.1 x.property.2 y.property.1 z.property.1
    unfold stepR at *
    linarith only [e]
  · have e := monoR ha.1 x.property.2 le_rfl y.property.2 z.property.2
    unfold stepR at *
    linarith only [e, ha.2]

private theorem peakR {x y z a : ℝ} (hx : 1/4 ≤ x) (hy : y ≤ x) (hz : z ≤ x)
    (he : y+z+(a-3)*x-x^2 = 0) : 1 < a := by
  by_contra! h
  have hp : 0 < x := by linarith
  linarith [mul_le_mul_of_nonneg_right h hp.le, sq_pos_of_pos hp]

theorem Conjectures.Goldbach.Gs05MaskedRecovery : (by
  classical
  exact
    let D := fun h x y z : ℝ => y+z+(h-3)*x-x^2; ∀ n : ℕ, 65536 ≤ n → Even n → let P := (Finset.Ico 3 n).filter Nat.Prime; let h := fun i : ℕ => (if i ∈ P then 1 else 0 : ℝ)+(if n-i ∈ P then 1 else 0 : ℝ); ∀ B : Finset ℕ, B.card ≤ 2 → let g := fun i => if i ∈ B then (0:ℝ) else h i; (∃ u : ℕ → ℝ, (∀ i < n, u i ∈ Set.Icc (0:ℝ) 1) ∧ (∀ i < n, D (g i) (u i) (u ((i+30) % n)) (u ((i+n-30) % n)) = 0) ∧ ∃ i < n, 1/4 ≤ u i) → (∃ u : ℕ → ℝ, (∀ i < n, u i ∈ Set.Icc (0:ℝ) 1) ∧ (∀ i < n, D (h i) (u i) (u ((i+30) % n)) (u ((i+n-30) % n)) = 0) ∧ ∃ i < n, 1/4 ≤ u i) ∧ ∃ i < n, i ∉ B ∧ Nat.Prime i ∧ Nat.Prime (n-i) ∧ i+(n-i)=n) := by
  classical
  intro D n hn _ P h B _ g hu
  obtain ⟨u, ub, ue, k, hk, uk⟩ := hu
  have hn0 : 0 < n := by omega
  have hb (i : ℕ) : h i ∈ Set.Icc (0 : ℝ) 2 := by
    unfold h
    split_ifs <;> norm_num [Set.mem_Icc]
  constructor
  · let F : (ℕ → BoxR) →o (ℕ → BoxR) :=
      { toFun := fun v i => ⟨_, boundR (hb i) (v i) (v ((i+30) % n)) (v ((i+n-30) % n))⟩
        monotone' := by
          intro v w hv i
          exact monoR (hb i).1 (hv i) (w i).property.2 (hv _) (hv _) }
    let v : ℕ → BoxR := fun i => if hi : i < n then ⟨u i, ub i hi⟩ else ⟨0, by norm_num [Set.mem_Icc]⟩
    have hv : v ≤ F v := by
      intro i
      by_cases hi : i < n
      · change (v i).val ≤ stepR (h i) (v i) (v ((i+30) % n)) (v ((i+n-30) % n))
        simp only [v, dite_eq_left hi, dite_eq_left (Nat.mod_lt _ hn0)]
        have hg : g i ≤ h i := by
          unfold g
          split
          · exact (hb i).1
          · exact le_rfl
        have e := ue i hi
        unfold D at e
        unfold stepR
        linarith only [e, mul_le_mul_of_nonneg_right hg (ub i hi).1]
      · have zero : (v i).val = 0 := by simp [v, hi]
        exact zero.le.trans (F v i).property.1
    refine ⟨fun i => (F.gfp i).val, fun i _ => (F.gfp i).property, ?_, k, hk, ?_⟩
    · intro i _
      have e := congrArg (fun w : ℕ → BoxR => (w i).val) F.map_gfp
      change stepR (h i) (F.gfp i) (F.gfp ((i+30) % n)) (F.gfp ((i+n-30) % n)) =
        (F.gfp i).val at e
      unfold D
      unfold stepR at e
      linarith only [e]
    · have e : (v k).val ≤ (F.gfp k).val := F.le_gfp hv k
      simp only [v, dite_eq_left hk] at e
      exact uk.trans e
  · obtain ⟨i, hi, hm⟩ := Finset.exists_max_image (Finset.range n) u
      ⟨k, Finset.mem_range.mpr hk⟩
    have lt := Finset.mem_range.mp hi
    have mx (j : ℕ) := hm (j % n) (Finset.mem_range.mpr (Nat.mod_lt _ hn0))
    have e : 1 < g i := peakR (uk.trans (hm k (Finset.mem_range.mpr hk)))
      (mx (i+30)) (mx (i+n-30)) (ue i lt)
    have bi : i ∉ B := by
      intro b
      norm_num [g, b] at e
    have both : i ∈ P ∧ n-i ∈ P := by
      simp only [g, ite_eq_right bi, h] at e
      split_ifs at e <;> first | constructor <;> assumption | norm_num at e
    exact ⟨i, lt, bi, (Finset.mem_filter.mp both.1).2, (Finset.mem_filter.mp both.2).2,
      Nat.add_sub_of_le lt.le⟩
