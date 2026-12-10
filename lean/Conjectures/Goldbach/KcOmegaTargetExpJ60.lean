import Mathlib
import Conjectures.Goldbach.KcOmegaTargetBetahat

namespace KcOmegaExpJ60

open Finset Filter
open scoped BigOperators

/-! ### 1. Exact `Nat` certificate table for normalized initial multinomial weights `K = 21` -/

private def Utab : List (List ℕ) :=
  [ [1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000],
    [1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 983667],
    [1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 998138, 912387],
    [1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 999543, 981742, 806362],
    [1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 999833, 994010, 939505, 685017],
    [1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 999922, 997416, 974802, 868630, 561795],
    [1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 999958, 998665, 987321, 933986, 773516, 445771],
    [1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 999975, 999218, 992721, 962190, 867981, 662833, 342624],
    [1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 999984, 999498, 995399, 976165, 915801, 778742, 546650, 255274],
    [1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 999989, 999655, 996873, 983844, 942463, 845722, 672820, 434186, 184459],
    [1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 999992, 999750, 997752, 988415, 958498, 887043, 754342, 559234, 332424, 129327],
    [1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 999994, 999811, 998311, 991313, 968743, 913948, 809236, 648130, 447160, 245579, 88014],
    [1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 999996, 999852, 998685, 993247, 975618, 932271, 847582, 712750, 535761, 344147, 175231, 58168],
    [1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 999997, 999881, 998945, 994593, 980424, 945227, 875242, 760804, 604663, 425980, 255157, 120889, 37349],
    [1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 999998, 999902, 999133, 995562, 983900, 954685, 895759, 797318, 658856, 493555, 325900, 182432, 80713, 23310] ]

private def Uval (k s : ℕ) : ℕ :=
  (Utab.getD (k - 7) []).getD s 1000000

private def checkRow (k : ℕ) : Bool :=
  (List.range (k + 1)).all fun t =>
    let a := (k - 6) * (k + 3)
    let b := (k - 5) * (k + 2)
    let lhs := ((List.range (min k (t + 1))).map fun s =>
      Nat.choose t s * Uval k s * a ^ s * 8 ^ (t - s)).sum
    lhs ≤ Uval (k + 1) t * b ^ t

private theorem checkRow_7_13 : (List.range 7).all (fun m => checkRow (7 + m)) = true := by decide
private theorem checkRow_14_20 : (List.range 7).all (fun m => checkRow (14 + m)) = true := by decide

private theorem Uval_seven (s : ℕ) (hs : s < 7) : Uval 7 s = 1000000 := by
  have h : (List.range 7).all (fun t => decide (Uval 7 t = 1000000)) = true := by decide
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h s (List.mem_range.mpr hs))

private theorem Uval_21_le (s : ℕ) (hs : s < 21) : Uval 21 s ≤ 1000000 := by
  have h : (List.range 21).all (fun t => decide (Uval 21 t ≤ 1000000)) = true := by decide
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h s (List.mem_range.mpr hs))

private theorem list_sum_map_range (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private theorem Uval_step_nat (k t : ℕ) (hk7 : 7 ≤ k) (hk20 : k ≤ 20) (ht : t < k + 1) :
    ∑ s ∈ Finset.range (min k (t + 1)),
      Nat.choose t s * Uval k s * ((k - 6) * (k + 3)) ^ s * 8 ^ (t - s) ≤
      Uval (k + 1) t * ((k - 5) * (k + 2)) ^ t := by
  have hrow : checkRow k = true := by
    by_cases h14 : k < 14
    · have h := List.all_eq_true.mp checkRow_7_13 (k - 7) (List.mem_range.mpr (by omega))
      rwa [show 7 + (k - 7) = k by omega] at h
    · have h := List.all_eq_true.mp checkRow_14_20 (k - 14) (List.mem_range.mpr (by omega))
      rwa [show 14 + (k - 14) = k by omega] at h
  unfold checkRow at hrow
  have ht' := List.all_eq_true.mp hrow t (List.mem_range.mpr ht)
  have hle := of_decide_eq_true ht'
  simpa only [list_sum_map_range] using hle

private def checkEvalRange (lo len : ℕ) : Bool :=
  (List.range len).all fun i =>
    let n := lo + i
    let lhs := ((List.range 21).map fun s =>
      Nat.choose n s * Uval 21 s * 15 ^ s * 31 ^ (n - s)).sum
    lhs * 2000 ^ 50 ≤ 1000000 * 46 ^ n * (2000 - (n + 1)) ^ 50

private theorem checkEval_59_70 : checkEvalRange 59 12 = true := by decide
private theorem checkEval_71_82 : checkEvalRange 71 12 = true := by decide
private theorem checkEval_83_94 : checkEvalRange 83 12 = true := by decide

private theorem tail_base_nat : 2 ^ 20 * 77 ^ 95 * 40 ^ 96 ≤ 39 ^ 96 * 92 ^ 95 := by decide

/-! ### 2. Initial multinomial sum `badInitSum` and exact recurrence -/

private noncomputable def badInitSet (k s : ℕ) : Finset (Fin k → ℕ) :=
  @Finset.filter _ (fun v => (∑ i : Fin k, v i) = s ∧ ∀ K' ∈ Finset.Icc 1 k,
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => (i : ℕ) < K'), v i < K')
    (Classical.decPred _)
    (Fintype.piFinset (fun _ : Fin k => Finset.range (s + 1)))

private theorem mem_badInitSet {k s : ℕ} {v : Fin k → ℕ} :
    v ∈ badInitSet k s ↔
      (∀ i : Fin k, v i < s + 1) ∧ (∑ i : Fin k, v i) = s ∧
      ∀ K' ∈ Finset.Icc 1 k,
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => (i : ℕ) < K'), v i < K' := by
  unfold badInitSet
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  simp only [Fintype.mem_piFinset, Finset.mem_range]

private theorem sum_filter_lt_eq_sum_fin {n k : ℕ} (hkn : k ≤ n) (f : Fin n → ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), f i =
      ∑ j : Fin k, f ⟨j.1, lt_of_lt_of_le j.2 hkn⟩ := by
  refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro j _
    exact ⟨⟨j.1, lt_of_lt_of_le j.2 hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
  · intro _ _; rfl

private theorem sum_filter_lt_castSucc {k K' : ℕ} (hK' : K' ≤ k) (f : Fin (k + 1) → ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => (i : ℕ) < K'), f i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => (j : ℕ) < K'), f j.castSucc := by
  refine Finset.sum_bij (fun i hi => ⟨i.1, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hK'⟩) ?_ ?_ ?_ ?_
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro j hj
    exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩
  · intro _ _; rfl

private theorem sum_filter_lt_embed {n k K' : ℕ} (hkn : k ≤ n) (hK' : K' ≤ k) (f : Fin n → ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < K'), f i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => (j : ℕ) < K'), f ⟨j.1, lt_of_lt_of_le j.2 hkn⟩ := by
  refine Finset.sum_bij (fun i hi => ⟨i.1, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hK'⟩) ?_ ?_ ?_ ?_
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro j hj
    exact ⟨⟨j.1, lt_of_lt_of_le j.2 hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩
  · intro _ _; rfl

private theorem fin_sum_split {n k : ℕ} (hkn : k ≤ n) (f : Fin n → ℕ) :
    ∑ i : Fin n, f i =
      (∑ i : Fin k, f ⟨i.1, lt_of_lt_of_le i.2 hkn⟩) +
      (∑ j : Fin (n - k), f ⟨k + j.1, by omega⟩) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => (i : ℕ) < k) f]
  congr 1
  · exact sum_filter_lt_eq_sum_fin hkn f
  · refine Finset.sum_bij (fun i hi => ⟨i.1 - k, by have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      have hv : i₁.1 - k = i₂.1 - k := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro j _
      exact ⟨⟨k + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
    · intro i hi
      have h1 := (Finset.mem_filter.mp hi).2
      congr 1; exact Fin.ext (by dsimp; omega)

private theorem fin_prod_split {n k : ℕ} (hkn : k ≤ n) (f : Fin n → ℝ) :
    ∏ i : Fin n, f i =
      (∏ i : Fin k, f ⟨i.1, lt_of_lt_of_le i.2 hkn⟩) *
      (∏ j : Fin (n - k), f ⟨k + j.1, by omega⟩) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => (i : ℕ) < k) f]
  congr 1
  · refine Finset.prod_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j _
      exact ⟨⟨j.1, lt_of_lt_of_le j.2 hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
    · intro _ _; rfl
  · refine Finset.prod_bij (fun i hi => ⟨i.1 - k, by have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      have hv : i₁.1 - k = i₂.1 - k := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro j _
      exact ⟨⟨k + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
    · intro i hi
      have h1 := (Finset.mem_filter.mp hi).2
      congr 1; exact Fin.ext (by dsimp; omega)

noncomputable section

private def badInitSum (k s : ℕ) : ℝ :=
  ∑ v ∈ badInitSet k s,
    ((Nat.factorial s : ℝ) / ∏ i : Fin k, (Nat.factorial (v i) : ℝ)) *
      ∏ i : Fin k, (KcOmegaBH.gamma ((i : ℕ) + 1) - KcOmegaBH.gamma (i : ℕ)) ^ (v i)

private theorem gamma_diff_nonneg (i : ℕ) :
    0 ≤ KcOmegaBH.gamma (i + 1) - KcOmegaBH.gamma i := by
  linarith [KcOmegaBH.gamma_mono (Nat.le_succ i)]

private theorem badInitSum_seven (s : ℕ) (hs : s < 7) :
    badInitSum 7 s = (KcOmegaBH.gamma 7) ^ s := by
  unfold badInitSum
  let v0 : Fin 7 → ℕ := fun i => if (i : ℕ) = 6 then s else 0
  have hv0_sum : ∑ i : Fin 7, v0 i = s := by
    have h := Finset.sum_eq_single (⟨6, by omega⟩ : Fin 7) (f := v0)
      (fun i _ hne => by dsimp [v0]; rw [ite_eq_right (fun h => hne (Fin.ext h))])
      (fun h => absurd (Finset.mem_univ _) h)
    simpa [v0] using h
  have hv0_mem : v0 ∈ badInitSet 7 s := by
    refine mem_badInitSet.mpr ⟨fun i => ?_, hv0_sum, fun K' hK' => ?_⟩
    · dsimp [v0]; split_ifs <;> omega
    · obtain ⟨h1, h7⟩ := Finset.mem_Icc.mp hK'
      by_cases h6 : 6 < K'
      · have hle : ∑ i ∈ Finset.univ.filter (fun i : Fin 7 => (i : ℕ) < K'), v0 i ≤ ∑ i : Fin 7, v0 i :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        omega
      · have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin 7 => (i : ℕ) < K'), v0 i = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have := (Finset.mem_filter.mp hi).2
            dsimp [v0]; rw [ite_eq_right (by omega)]
        omega
  rw [Finset.sum_eq_single v0]
  · have hpf : ∏ i : Fin 7, (Nat.factorial (v0 i) : ℝ) = (Nat.factorial s : ℝ) := by
      rw [Finset.prod_eq_single (⟨6, by omega⟩ : Fin 7)]
      · simp [v0]
      · intro i _ hne; dsimp [v0]; rw [ite_eq_right (fun h => hne (Fin.ext h))]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    have hpg : ∏ i : Fin 7, (KcOmegaBH.gamma ((i : ℕ) + 1) - KcOmegaBH.gamma (i : ℕ)) ^ (v0 i) =
        (KcOmegaBH.gamma 7) ^ s := by
      rw [Finset.prod_eq_single (⟨6, by omega⟩ : Fin 7)]
      · have hg6 : KcOmegaBH.gamma 6 = 0 := by unfold KcOmegaBH.gamma; norm_num
        simp [v0, hg6]
      · intro i _ hne; dsimp [v0]; rw [ite_eq_right (fun h => hne (Fin.ext h))]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpf, hpg, div_self (by positivity), one_mul]
  · intro v hv hne
    have hsum := (mem_badInitSet.mp hv).2.1
    have hex : ∃ i : Fin 7, (i : ℕ) < 6 ∧ 0 < v i := by
      by_contra hall; push Not at hall
      have h0 : ∀ i : Fin 7, (i : ℕ) ≠ 6 → v i = 0 := fun i hi => Nat.eq_zero_of_le_zero (hall i (by omega))
      have h6 : v ⟨6, by omega⟩ = s := by
        rw [← hsum, Finset.sum_eq_single (⟨6, by omega⟩ : Fin 7)]
        · intro i _ hne'; exact h0 i (fun h => hne' (Fin.ext h))
        · intro h; exact absurd (Finset.mem_univ _) h
      apply hne; ext i
      by_cases hi : (i : ℕ) = 6
      · have hidx : i = ⟨6, by omega⟩ := Fin.ext hi
        rw [hidx, h6]; simp [v0]
      · simp [v0, hi, h0 i hi]
    obtain ⟨i0, hi0, hvpos⟩ := hex
    have hg0 : KcOmegaBH.gamma ((i0 : ℕ) + 1) - KcOmegaBH.gamma (i0 : ℕ) = 0 := by
      unfold KcOmegaBH.gamma; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    have hzero : ∏ i : Fin 7, (KcOmegaBH.gamma ((i : ℕ) + 1) - KcOmegaBH.gamma (i : ℕ)) ^ (v i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i0) (by rw [hg0, zero_pow hvpos.ne'])
    rw [hzero, mul_zero]
  · intro h; exact absurd hv0_mem h

private theorem badInitSum_succ (k t : ℕ) (hk : 0 < k) (ht : t < k + 1) :
    badInitSum (k + 1) t =
      ∑ s ∈ Finset.range (min k (t + 1)),
        (Nat.choose t s : ℝ) * badInitSum k s * (KcOmegaBH.gamma (k + 1) - KcOmegaBH.gamma k) ^ (t - s) := by
  unfold badInitSum
  have hmap : ∀ v ∈ badInitSet (k + 1) t, (∑ i : Fin k, v i.castSucc) ∈ Finset.range (min k (t + 1)) := by
    intro v hv
    obtain ⟨_, hsum, hbad⟩ := mem_badInitSet.mp hv
    rw [Fin.sum_univ_castSucc] at hsum
    rw [Finset.mem_range, lt_min_iff]
    refine ⟨?_, by omega⟩
    have hbk := hbad k (Finset.mem_Icc.mpr ⟨hk, Nat.le_succ k⟩)
    rw [sum_filter_lt_eq_sum_fin (Nat.le_succ k) v] at hbk
    exact hbk
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_lt : s < min k (t + 1) := Finset.mem_range.mp hs
  have hst : s ≤ t := by omega
  have hsk : s < k := by omega
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_nbij' (fun v => fun i : Fin k => v i.castSucc) (fun u => Fin.snoc u (t - s)) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hvS, hvs⟩ := Finset.mem_filter.mp hv
    obtain ⟨_, _, hbad⟩ := mem_badInitSet.mp hvS
    refine mem_badInitSet.mpr ⟨fun i => ?_, hvs, fun K' hK' => ?_⟩
    · have hle : v i.castSucc ≤ ∑ j : Fin k, v j.castSucc :=
        Finset.single_le_sum (f := fun j : Fin k => v j.castSucc) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · have hK1 := Finset.mem_Icc.mp hK'
      have hb := hbad K' (Finset.mem_Icc.mpr ⟨hK1.1, by omega⟩)
      rw [sum_filter_lt_castSucc hK1.2 v] at hb
      exact hb
  · intro u hu
    obtain ⟨_, hus, hubad⟩ := mem_badInitSet.mp hu
    refine Finset.mem_filter.mpr ⟨mem_badInitSet.mpr ⟨fun i => ?_, ?_, fun K' hK' => ?_⟩, ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; omega
      · simp only [Fin.snoc_castSucc]
        have := Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j); omega
    · rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; omega
    · obtain ⟨h1, hk1⟩ := Finset.mem_Icc.mp hK'
      by_cases hkeq : K' = k + 1
      · subst hkeq
        have hall : Finset.univ.filter (fun i : Fin (k + 1) => (i : ℕ) < k + 1) = Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.2
        rw [hall, Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; omega
      · have hb := hubad K' (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
        rw [sum_filter_lt_castSucc (by omega : K' ≤ k)]
        simpa only [Fin.snoc_castSucc] using hb
    · simp only [Fin.snoc_castSucc]; exact hus
  · intro v hv
    obtain ⟨hvS, hvs⟩ := Finset.mem_filter.mp hv
    have hsum := (mem_badInitSet.mp hvS).2.1
    rw [Fin.sum_univ_castSucc] at hsum
    ext i; refine Fin.lastCases ?_ (fun j => by simp) i
    simp only [Fin.snoc_last]; omega
  · intro u _; ext j; simp
  · intro v hv
    obtain ⟨hvS, hvs⟩ := Finset.mem_filter.mp hv
    have hsum := (mem_badInitSet.mp hvS).2.1
    rw [Fin.sum_univ_castSucc] at hsum
    have hlast : v (Fin.last k) = t - s := by omega
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, hlast]
    have hch : (Nat.choose t s : ℝ) = (Nat.factorial t : ℝ) / ((Nat.factorial s : ℝ) * (Nat.factorial (t - s) : ℝ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hst
      rw [eq_div_iff (by positivity : (Nat.factorial s : ℝ) * (Nat.factorial (t - s) : ℝ) ≠ 0), ← mul_assoc]
      exact_mod_cast hnat
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hch]
    have hf1 : (Nat.factorial s : ℝ) ≠ 0 := by positivity
    have hf2 : (Nat.factorial (t - s) : ℝ) ≠ 0 := by positivity
    have hf3 : (∏ i : Fin k, (Nat.factorial (v i.castSucc) : ℝ)) ≠ 0 := by positivity
    field_simp [hf1, hf2, hf3]

private theorem multinomBad_le_badInitSum {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    KcOmegaBH.multinomBad n KcOmegaBH.gamma ≤
      ∑ s ∈ Finset.range k,
        (Nat.choose n s : ℝ) * badInitSum k s * (1 - KcOmegaBH.gamma k) ^ (n - s) := by
  classical
  unfold KcOmegaBH.multinomBad
  rw [← Finset.sum_filter]
  let B := (Fintype.piFinset (fun _ : Fin n => Finset.range (n + 1))).filter (KcOmegaBH.isBadOcc n)
  let w : Fin n → ℝ := fun i => KcOmegaBH.gamma ((i : ℕ) + 1) - KcOmegaBH.gamma (i : ℕ)
  change ∑ v ∈ B, KcOmegaBH.multinomTerm n w (1 - KcOmegaBH.gamma n) v ≤ _
  have hmap : ∀ v ∈ B, (∑ i : Fin k, v ⟨i.1, lt_of_lt_of_le i.2 hkn⟩) ∈ Finset.range k := by
    intro v hv
    have hbad := (Finset.mem_filter.mp hv).2.2
    rw [Finset.mem_range]
    have hb := hbad k (Finset.mem_Icc.mpr ⟨hk, hkn⟩)
    rw [sum_filter_lt_eq_sum_fin hkn v] at hb
    exact hb
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_le_sum fun s hs => ?_
  have hsk : s < k := Finset.mem_range.mp hs
  have hsn : s ≤ n := by omega
  let m := n - k
  let Vs := (Fintype.piFinset (fun _ : Fin m => Finset.range (n - s + 1))).filter
    (fun v' => (∑ j : Fin m, v' j) ≤ n - s)
  let ws : Fin m → ℝ := fun j => KcOmegaBH.gamma (k + (j : ℕ) + 1) - KcOmegaBH.gamma (k + (j : ℕ))
  let mapPair : (Fin n → ℕ) → (Fin k → ℕ) × (Fin m → ℕ) :=
    fun v => (fun i => v ⟨i.1, lt_of_lt_of_le i.2 hkn⟩, fun j => v ⟨k + j.1, by omega⟩)
  have hterm_eq : ∀ v ∈ B.filter (fun v => (∑ i : Fin k, v ⟨i.1, lt_of_lt_of_le i.2 hkn⟩) = s),
      KcOmegaBH.multinomTerm n w (1 - KcOmegaBH.gamma n) v =
        (Nat.choose n s : ℝ) *
          (((Nat.factorial s : ℝ) / ∏ i : Fin k, (Nat.factorial ((mapPair v).1 i) : ℝ)) *
            ∏ i : Fin k, (KcOmegaBH.gamma ((i : ℕ) + 1) - KcOmegaBH.gamma (i : ℕ)) ^ ((mapPair v).1 i)) *
          (((Nat.factorial (n - s) : ℝ) / ((∏ j : Fin m, (Nat.factorial ((mapPair v).2 j) : ℝ)) *
              (Nat.factorial ((n - s) - ∑ j : Fin m, (mapPair v).2 j) : ℝ))) *
            (∏ j : Fin m, (ws j) ^ ((mapPair v).2 j)) *
            (1 - KcOmegaBH.gamma n) ^ ((n - s) - ∑ j : Fin m, (mapPair v).2 j)) := by
    intro v hv
    obtain ⟨_, hvs⟩ := Finset.mem_filter.mp hv
    have hsplit_sum : ∑ i : Fin n, v i = s + ∑ j : Fin m, (mapPair v).2 j := by
      rw [fin_sum_split hkn v, hvs]
    unfold KcOmegaBH.multinomTerm
    rw [hsplit_sum, fin_prod_split hkn (fun i => (Nat.factorial (v i) : ℝ)),
      fin_prod_split hkn (fun i => (w i) ^ (v i)), Nat.sub_add_eq]
    have hch : (Nat.choose n s : ℝ) = (Nat.factorial n : ℝ) / ((Nat.factorial s : ℝ) * (Nat.factorial (n - s) : ℝ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hsn
      rw [eq_div_iff (by positivity : (Nat.factorial s : ℝ) * (Nat.factorial (n - s) : ℝ) ≠ 0), ← mul_assoc]
      exact_mod_cast hnat
    rw [hch]
    have hf1 : (Nat.factorial s : ℝ) ≠ 0 := by positivity
    have hf2 : (Nat.factorial (n - s) : ℝ) ≠ 0 := by positivity
    have hf3 : (∏ i : Fin k, (Nat.factorial ((mapPair v).1 i) : ℝ)) ≠ 0 := by positivity
    have hf4 : (∏ j : Fin m, (Nat.factorial ((mapPair v).2 j) : ℝ)) ≠ 0 := by positivity
    have hf5 : (Nat.factorial (n - s - ∑ j : Fin m, (mapPair v).2 j) : ℝ) ≠ 0 := by positivity
    dsimp only [mapPair, w, ws]
    field_simp [hf1, hf2, hf3, hf4, hf5]; ring
  -- Embed fiber into `badInitSet k s ×ˢ Vs` injectively
  let F := B.filter (fun v => (∑ i : Fin k, v ⟨i.1, lt_of_lt_of_le i.2 hkn⟩) = s)
  have hmaps : ∀ v ∈ F, mapPair v ∈ badInitSet k s ×ˢ Vs := by
    intro v hv
    obtain ⟨hvB, hvs⟩ := Finset.mem_filter.mp hv
    obtain ⟨_, hsum_le, hbad⟩ := Finset.mem_filter.mp hvB
    rw [Finset.mem_product]
    constructor
    · refine mem_badInitSet.mpr ⟨fun i => ?_, hvs, fun K' hK' => ?_⟩
      · dsimp only [mapPair]
        have hle := Finset.single_le_sum (f := fun i : Fin k => v ⟨i.1, lt_of_lt_of_le i.2 hkn⟩)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      · have hK1 := Finset.mem_Icc.mp hK'
        have hb := hbad K' (Finset.mem_Icc.mpr ⟨hK1.1, by omega⟩)
        rw [sum_filter_lt_embed hkn hK1.2 v] at hb
        exact hb
    · have hsum_suf : ∑ j : Fin m, (mapPair v).2 j ≤ n - s := by
        have htot : ∑ i : Fin n, v i = s + ∑ j : Fin m, (mapPair v).2 j := by
          rw [fin_sum_split hkn v, hvs]
        omega
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr ?_, hsum_suf⟩
      have := Finset.single_le_sum (f := (mapPair v).2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
  have hinj : Set.InjOn mapPair (↑F : Set (Fin n → ℕ)) := fun v₁ _ v₂ _ heq => by
    ext i
    by_cases hi : (i : ℕ) < k
    · have h1 := congrFun (congrArg Prod.fst heq) ⟨i.1, hi⟩
      simpa [mapPair] using h1
    · have h2 := congrFun (congrArg Prod.snd heq) ⟨i.1 - k, by omega⟩
      have hidx : (⟨k + (i.1 - k), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      simpa [mapPair, hidx] using h2
  let fpair : (Fin k → ℕ) × (Fin m → ℕ) → ℝ := fun p =>
    (Nat.choose n s : ℝ) *
      (((Nat.factorial s : ℝ) / ∏ i : Fin k, (Nat.factorial (p.1 i) : ℝ)) *
        ∏ i : Fin k, (KcOmegaBH.gamma ((i : ℕ) + 1) - KcOmegaBH.gamma (i : ℕ)) ^ (p.1 i)) *
      (((Nat.factorial (n - s) : ℝ) / ((∏ j : Fin m, (Nat.factorial (p.2 j) : ℝ)) *
          (Nat.factorial ((n - s) - ∑ j : Fin m, p.2 j) : ℝ))) *
        (∏ j : Fin m, (ws j) ^ (p.2 j)) *
        (1 - KcOmegaBH.gamma n) ^ ((n - s) - ∑ j : Fin m, p.2 j))
  have hf_nn : ∀ p, 0 ≤ fpair p := fun p => by
    have h1gn : 0 ≤ 1 - KcOmegaBH.gamma n := by linarith [KcOmegaBH.gamma_lt_half n]
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => pow_nonneg (gamma_diff_nonneg i) _)))
      (mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => pow_nonneg (gamma_diff_nonneg (k + j)) _))
        (pow_nonneg h1gn _))
  calc ∑ v ∈ F, KcOmegaBH.multinomTerm n w (1 - KcOmegaBH.gamma n) v
      = ∑ v ∈ F, fpair (mapPair v) := Finset.sum_congr rfl hterm_eq
    _ = ∑ p ∈ F.image mapPair, fpair p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ badInitSet k s ×ˢ Vs, fpair p :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp; exact hmaps v hv) (fun p _ _ => hf_nn p)
    _ = (Nat.choose n s : ℝ) * badInitSum k s *
        (∑ v' ∈ Vs, ((Nat.factorial (n - s) : ℝ) / ((∏ j : Fin m, (Nat.factorial (v' j) : ℝ)) *
            (Nat.factorial ((n - s) - ∑ j : Fin m, v' j) : ℝ))) *
          (∏ j : Fin m, (ws j) ^ (v' j)) * (1 - KcOmegaBH.gamma n) ^ ((n - s) - ∑ j : Fin m, v' j)) := by
        rw [Finset.sum_product]; dsimp only [fpair]; unfold badInitSum
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (Nat.choose n s : ℝ) * badInitSum k s * (1 - KcOmegaBH.gamma k) ^ (n - s) := by
        rw [KcOmegaBH.sum_multinom_general m (n - s) ws (1 - KcOmegaBH.gamma n)]
        congr 2
        have htel : ∑ j : Fin m, ws j = KcOmegaBH.gamma n - KcOmegaBH.gamma k := by
          rw [Fin.sum_univ_eq_sum_range (fun j => KcOmegaBH.gamma (k + j + 1) - KcOmegaBH.gamma (k + j)) m]
          have h := Finset.sum_range_sub (fun j => KcOmegaBH.gamma (k + j)) m
          simp only [Nat.add_zero, show k + m = n by omega] at h
          simpa only [Nat.add_assoc] using h
        rw [htel]; ring

/-! ### 3. Inductive certificate bound `badInitSum k s ≤ (Uval k s / 10^6) * (gamma k)^s` -/

private theorem badInitSum_le_U (m : ℕ) (hm : m ≤ 14) :
    ∀ s < 7 + m, badInitSum (7 + m) s ≤ ((Uval (7 + m) s : ℝ) / 1000000) * (KcOmegaBH.gamma (7 + m)) ^ s := by
  induction m with
  | zero =>
    intro s hs
    rw [Nat.add_zero, badInitSum_seven s hs, Uval_seven s hs]; norm_num
  | succ m ih =>
    intro t ht
    let k := 7 + m
    have hk7 : 7 ≤ k := by omega
    have hk20 : k ≤ 20 := by omega
    have hgk_pos : 0 < KcOmegaBH.gamma k := by
      unfold KcOmegaBH.gamma; rw [ite_eq_left hk7]
      have : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
      exact div_pos (by linarith) (by positivity)
    have hgk1_pos : 0 < KcOmegaBH.gamma (k + 1) := by
      unfold KcOmegaBH.gamma; rw [ite_eq_left (by omega : 7 ≤ k + 1)]
      have : (7 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast show 7 ≤ k + 1 by omega
      exact div_pos (by linarith) (by positivity)
    let a : ℕ := (k - 6) * (k + 3)
    let b : ℕ := (k - 5) * (k + 2)
    have hb_pos : (0 : ℝ) < (b : ℝ) := by
      dsimp [b]
      have : 0 < (k - 5) * (k + 2) := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have hr_eq : KcOmegaBH.gamma k = ((a : ℝ) / (b : ℝ)) * KcOmegaBH.gamma (k + 1) := by
      unfold KcOmegaBH.gamma; rw [ite_eq_left hk7, ite_eq_left (by omega : 7 ≤ k + 1)]
      dsimp [a, b]
      have hk6 : ((k - 6 : ℕ) : ℝ) = (k : ℝ) - 6 := Nat.cast_sub (by omega)
      have hk5 : ((k - 5 : ℕ) : ℝ) = (k : ℝ) - 5 := Nat.cast_sub (by omega)
      push_cast; rw [hk6, hk5]
      have hk7r : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
      have h1 : (2 : ℝ) * (k : ℝ) + 4 ≠ 0 := by positivity
      have h2 : (2 : ℝ) * ((k : ℝ) + 1) + 4 ≠ 0 := by positivity
      have h3 : (k : ℝ) - 5 ≠ 0 := by linarith
      have h4 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h1, h2, h3, h4]; ring
    have hq_eq : KcOmegaBH.gamma (k + 1) - KcOmegaBH.gamma k = ((8 : ℝ) / (b : ℝ)) * KcOmegaBH.gamma (k + 1) := by
      rw [hr_eq]
      have hba : (b : ℝ) - (a : ℝ) = 8 := by
        dsimp [a, b]
        have hk6 : ((k - 6 : ℕ) : ℝ) = (k : ℝ) - 6 := Nat.cast_sub (by omega)
        have hk5 : ((k - 5 : ℕ) : ℝ) = (k : ℝ) - 5 := Nat.cast_sub (by omega)
        push_cast; rw [hk6, hk5]; ring
      field_simp [hb_pos.ne']; linarith [hba]
    rw [show 7 + (m + 1) = k + 1 by omega, badInitSum_succ k t (by omega) (by omega)]
    calc ∑ s ∈ Finset.range (min k (t + 1)),
            (Nat.choose t s : ℝ) * badInitSum k s * (KcOmegaBH.gamma (k + 1) - KcOmegaBH.gamma k) ^ (t - s)
        ≤ ∑ s ∈ Finset.range (min k (t + 1)),
            (Nat.choose t s : ℝ) * (((Uval k s : ℝ) / 1000000) * (KcOmegaBH.gamma k) ^ s) *
              (KcOmegaBH.gamma (k + 1) - KcOmegaBH.gamma k) ^ (t - s) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hsk : s < k := by have := Finset.mem_range.mp hs; omega
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (ih (by omega) s hsk) (Nat.cast_nonneg _))
            (pow_nonneg (gamma_diff_nonneg k) _)
      _ = ((∑ s ∈ Finset.range (min k (t + 1)),
            ((Nat.choose t s * Uval k s * a ^ s * 8 ^ (t - s) : ℕ) : ℝ)) / (1000000 * (b : ℝ) ^ t)) *
            (KcOmegaBH.gamma (k + 1)) ^ t := by
          rw [Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hst : s ≤ t := by have := Finset.mem_range.mp hs; omega
          rw [hq_eq, hr_eq, mul_pow, mul_pow, div_pow, div_pow]
          have hpow1 : (KcOmegaBH.gamma (k + 1)) ^ s * (KcOmegaBH.gamma (k + 1)) ^ (t - s) =
              (KcOmegaBH.gamma (k + 1)) ^ t := by rw [← pow_add, Nat.add_sub_of_le hst]
          have hpow2 : (b : ℝ) ^ s * (b : ℝ) ^ (t - s) = (b : ℝ) ^ t := by rw [← pow_add, Nat.add_sub_of_le hst]
          push_cast
          field_simp [hb_pos.ne']
          rw [← hpow1, ← hpow2]; ring
      _ ≤ (((Uval (k + 1) t * b ^ t : ℕ) : ℝ) / (1000000 * (b : ℝ) ^ t)) * (KcOmegaBH.gamma (k + 1)) ^ t := by
          have hnat : (∑ s ∈ Finset.range (min k (t + 1)),
              (Nat.choose t s * Uval k s * a ^ s * 8 ^ (t - s) : ℕ)) ≤ Uval (k + 1) t * b ^ t :=
            Uval_step_nat k t hk7 hk20 (by omega)
          have hreal : (∑ s ∈ Finset.range (min k (t + 1)),
              ((Nat.choose t s * Uval k s * a ^ s * 8 ^ (t - s) : ℕ) : ℝ)) ≤
              ((Uval (k + 1) t * b ^ t : ℕ) : ℝ) := by
            rw [← Nat.cast_sum]; exact_mod_cast hnat
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hreal (by positivity))
            (pow_nonneg hgk1_pos.le _)
      _ = ((Uval (k + 1) t : ℝ) / 1000000) * (KcOmegaBH.gamma (k + 1)) ^ t := by
          push_cast; field_simp [hb_pos.ne']

/-! ### 4. Proof of `1 - betaHat n ≤ exp(-(n + 1) / 40)` for all `n ≥ 59` -/

private theorem eval_59_94_nat (n : ℕ) (hlo : 59 ≤ n) (hhi : n ≤ 94) :
    (∑ s ∈ Finset.range 21, Nat.choose n s * Uval 21 s * 15 ^ s * 31 ^ (n - s)) * 2000 ^ 50 ≤
      1000000 * 46 ^ n * (2000 - (n + 1)) ^ 50 := by
  have hchk : ∀ lo len, checkEvalRange lo len = true → lo ≤ n → n < lo + len →
      (∑ s ∈ Finset.range 21, Nat.choose n s * Uval 21 s * 15 ^ s * 31 ^ (n - s)) * 2000 ^ 50 ≤
        1000000 * 46 ^ n * (2000 - (n + 1)) ^ 50 := by
    intro lo len hC h1 h2
    unfold checkEvalRange at hC
    have hmem := List.all_eq_true.mp hC (n - lo) (List.mem_range.mpr (by omega))
    have hle := of_decide_eq_true hmem
    rw [show lo + (n - lo) = n by omega] at hle
    simpa only [list_sum_map_range] using hle
  by_cases h71 : n < 71
  · exact hchk 59 12 checkEval_59_70 hlo h71
  · by_cases h83 : n < 83
    · exact hchk 71 12 checkEval_71_82 (by omega) h83
    · exact hchk 83 12 checkEval_83_94 (by omega) (by omega)

private theorem one_sub_betaHat_le_exp_of_ge_59 (n : ℕ) (hn : 59 ≤ n) :
    1 - KcOmegaBH.betaHat n ≤ Real.exp (-((n + 1 : ℕ) : ℝ) / 40) := by
  rw [KcOmegaBH.one_sub_betaHat_eq_multinomBad (by omega : 7 ≤ n)]
  have hg21 : KcOmegaBH.gamma 21 = 15 / 46 := by unfold KcOmegaBH.gamma; norm_num
  have hcut := multinomBad_le_badInitSum (n := n) (k := 21) (by omega) (by omega)
  have hU21 := badInitSum_le_U 14 le_rfl
  have hle_U : KcOmegaBH.multinomBad n KcOmegaBH.gamma ≤
      ∑ s ∈ Finset.range 21,
        (Nat.choose n s : ℝ) * (((Uval 21 s : ℝ) / 1000000) * ((15 : ℝ) / 46) ^ s) *
          ((31 : ℝ) / 46) ^ (n - s) := by
    refine hcut.trans ?_
    rw [hg21, show (1 : ℝ) - 15 / 46 = 31 / 46 by norm_num]
    refine Finset.sum_le_sum fun s hs => ?_
    have h := hU21 s (Finset.mem_range.mp hs)
    rw [show 7 + 14 = 21 by norm_num, hg21] at h
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (by positivity)
  by_cases h94 : n ≤ 94
  · -- Finite range `59 ≤ n ≤ 94`: exact `Nat` certificate vs `(1 - (n+1)/2000)^50 ≤ exp(-(n+1)/40)`
    have hsum_eq : ∑ s ∈ Finset.range 21,
          (Nat.choose n s : ℝ) * (((Uval 21 s : ℝ) / 1000000) * ((15 : ℝ) / 46) ^ s) *
            ((31 : ℝ) / 46) ^ (n - s) =
        ((∑ s ∈ Finset.range 21, (Nat.choose n s * Uval 21 s * 15 ^ s * 31 ^ (n - s) : ℕ) : ℕ) : ℝ) /
          (1000000 * (46 : ℝ) ^ n) := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsn : s ≤ n := by have := Finset.mem_range.mp hs; omega
      rw [div_pow, div_pow]
      have h46 : (46 : ℝ) ^ s * (46 : ℝ) ^ (n - s) = (46 : ℝ) ^ n := by rw [← pow_add, Nat.add_sub_of_le hsn]
      push_cast; field_simp; rw [← h46]; ring
    have hnat : ((∑ s ∈ Finset.range 21, (Nat.choose n s * Uval 21 s * 15 ^ s * 31 ^ (n - s) : ℕ) : ℕ) : ℝ) /
          (1000000 * (46 : ℝ) ^ n) ≤ ((2000 - ((n + 1 : ℕ) : ℝ)) / 2000) ^ 50 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsub : ((2000 - (n + 1) : ℕ) : ℝ) = 2000 - ((n + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [← hsub, mul_comm (((2000 - (n + 1) : ℕ) : ℝ) ^ 50)]
      exact_mod_cast eval_59_94_nat n hn h94
    have hexp : ((2000 - ((n + 1 : ℕ) : ℝ)) / 2000) ^ 50 ≤ Real.exp (-((n + 1 : ℕ) : ℝ) / 40) := by
      have h1 : (2000 - ((n + 1 : ℕ) : ℝ)) / 2000 ≤ Real.exp (-((n + 1 : ℕ) : ℝ) / 2000) := by
        have := Real.add_one_le_exp (-((n + 1 : ℕ) : ℝ) / 2000)
        linarith [show -((n + 1 : ℕ) : ℝ) / 2000 + 1 = (2000 - ((n + 1 : ℕ) : ℝ)) / 2000 by ring]
      have hnn : 0 ≤ (2000 - ((n + 1 : ℕ) : ℝ)) / 2000 := by
        have : ((n + 1 : ℕ) : ℝ) ≤ 95 := by exact_mod_cast show n + 1 ≤ 95 by omega
        linarith
      calc _ ≤ (Real.exp (-((n + 1 : ℕ) : ℝ) / 2000)) ^ 50 := pow_le_pow_left₀ hnn h1 50
        _ = Real.exp ((50 : ℕ) * (-((n + 1 : ℕ) : ℝ) / 2000)) := (Real.exp_nat_mul _ 50).symm
        _ = Real.exp (-((n + 1 : ℕ) : ℝ) / 40) := by congr 1; push_cast; ring
    exact hle_U.trans (hsum_eq.le.trans (hnat.trans hexp))
  · -- Tail `95 ≤ n`: binomial Chernoff `2^20 * (77/92)^n ≤ (39/40)^(n+1) ≤ exp(-(n+1)/40)`
    have hn95 : 95 ≤ n := by omega
    have hch : KcOmegaBH.multinomBad n KcOmegaBH.gamma ≤ (2 : ℝ) ^ 20 * ((77 : ℝ) / 92) ^ n := by
      refine hle_U.trans ?_
      have h1 : ∑ s ∈ Finset.range 21,
            (Nat.choose n s : ℝ) * (((Uval 21 s : ℝ) / 1000000) * ((15 : ℝ) / 46) ^ s) *
              ((31 : ℝ) / 46) ^ (n - s) ≤
          ∑ s ∈ Finset.range 21,
            (2 : ℝ) ^ 20 * ((Nat.choose n s : ℝ) * ((15 : ℝ) / 92) ^ s * ((31 : ℝ) / 46) ^ (n - s)) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hs21 : s < 21 := Finset.mem_range.mp hs
        have hU1 : (Uval 21 s : ℝ) / 1000000 ≤ 1 := by
          rw [div_le_one (by norm_num)]; exact_mod_cast Uval_21_le s hs21
        have h2s : (1 : ℝ) ≤ (2 : ℝ) ^ (20 - s) := one_le_pow₀ (by norm_num)
        have hpow_eq : (2 : ℝ) ^ 20 * ((15 : ℝ) / 92) ^ s = (2 : ℝ) ^ (20 - s) * ((15 : ℝ) / 46) ^ s := by
          rw [show (15 : ℝ) / 92 = ((15 : ℝ) / 46) / 2 by ring, div_pow,
            show (2 : ℝ) ^ 20 = (2 : ℝ) ^ (20 - s) * (2 : ℝ) ^ s by rw [← pow_add, Nat.sub_add_cancel (by omega)]]
          field_simp
        have hterm_nn : 0 ≤ (Nat.choose n s : ℝ) * ((15 : ℝ) / 46) ^ s * ((31 : ℝ) / 46) ^ (n - s) := by positivity
        calc (Nat.choose n s : ℝ) * (((Uval 21 s : ℝ) / 1000000) * ((15 : ℝ) / 46) ^ s) * ((31 : ℝ) / 46) ^ (n - s)
            ≤ (Nat.choose n s : ℝ) * (1 * ((15 : ℝ) / 46) ^ s) * ((31 : ℝ) / 46) ^ (n - s) := by gcongr
          _ = 1 * ((Nat.choose n s : ℝ) * ((15 : ℝ) / 46) ^ s * ((31 : ℝ) / 46) ^ (n - s)) := by ring
          _ ≤ (2 : ℝ) ^ (20 - s) * ((Nat.choose n s : ℝ) * ((15 : ℝ) / 46) ^ s * ((31 : ℝ) / 46) ^ (n - s)) :=
              mul_le_mul_of_nonneg_right h2s hterm_nn
          _ = (Nat.choose n s : ℝ) * ((2 : ℝ) ^ (20 - s) * ((15 : ℝ) / 46) ^ s) * ((31 : ℝ) / 46) ^ (n - s) := by ring
          _ = (2 : ℝ) ^ 20 * ((Nat.choose n s : ℝ) * ((15 : ℝ) / 92) ^ s * ((31 : ℝ) / 46) ^ (n - s)) := by
              rw [← hpow_eq]; ring
      refine h1.trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ s ∈ Finset.range 21, (Nat.choose n s : ℝ) * ((15 : ℝ) / 92) ^ s * ((31 : ℝ) / 46) ^ (n - s)
          ≤ ∑ s ∈ Finset.range (n + 1), (Nat.choose n s : ℝ) * ((15 : ℝ) / 92) ^ s * ((31 : ℝ) / 46) ^ (n - s) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by positivity
        _ = ((15 : ℝ) / 92 + (31 : ℝ) / 46) ^ n := by
            rw [add_pow]; refine Finset.sum_congr rfl fun s _ => by ring
        _ = ((77 : ℝ) / 92) ^ n := by norm_num
    have htail : (2 : ℝ) ^ 20 * ((77 : ℝ) / 92) ^ n ≤ ((39 : ℝ) / 40) ^ (n + 1) := by
      have hbase : (2 : ℝ) ^ 20 * ((77 : ℝ) / 92) ^ 95 ≤ ((39 : ℝ) / 40) ^ 96 := by
        rw [div_pow, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast tail_base_nat
      have hstep : ((77 : ℝ) / 92) ^ (n - 95) ≤ ((39 : ℝ) / 40) ^ (n - 95) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) (n - 95)
      calc (2 : ℝ) ^ 20 * ((77 : ℝ) / 92) ^ n
          = ((2 : ℝ) ^ 20 * ((77 : ℝ) / 92) ^ 95) * ((77 : ℝ) / 92) ^ (n - 95) := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hn95]
        _ ≤ ((39 : ℝ) / 40) ^ 96 * ((39 : ℝ) / 40) ^ (n - 95) :=
            mul_le_mul hbase hstep (by positivity) (by positivity)
        _ = ((39 : ℝ) / 40) ^ (n + 1) := by rw [← pow_add, show 96 + (n - 95) = n + 1 by omega]
    have hexp : ((39 : ℝ) / 40) ^ (n + 1) ≤ Real.exp (-((n + 1 : ℕ) : ℝ) / 40) := by
      have h1 : (39 : ℝ) / 40 ≤ Real.exp (-(1 : ℝ) / 40) := by
        linarith [Real.add_one_le_exp (-(1 : ℝ) / 40)]
      calc ((39 : ℝ) / 40) ^ (n + 1) ≤ (Real.exp (-(1 : ℝ) / 40)) ^ (n + 1) :=
            pow_le_pow_left₀ (by norm_num) h1 (n + 1)
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * (-(1 : ℝ) / 40)) := (Real.exp_nat_mul _ (n + 1)).symm
        _ = Real.exp (-((n + 1 : ℕ) : ℝ) / 40) := by congr 1; ring
    exact hch.trans (htail.trans hexp)

end

end KcOmegaExpJ60

theorem Conjectures.Goldbach.KcOmegaTargetExpJ60 : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun N => 2 * C₂ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let H : ℕ → ℕ → ℝ := fun j N => S N * (N:ℝ) * (Real.log (Real.log (N:ℝ)))^(j-1) / (((Nat.factorial (j-1)):ℝ) * (Real.log (N:ℝ))^2)
    let piJ : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card
    let piJb : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card
    (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re ≤ β₀) →
    ∀ j : ℕ, 60 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (1 - Real.exp (-(j:ℝ)/40) - ε) * H j N ≤ (piJb j N : ℝ) ∧ (piJb j N : ℝ) ≤ (piJ j N : ℝ) ∧
      (piJ j N : ℝ) ≤ (1 + 3 * Real.exp (-(j:ℝ)/40) + ε) * H j N) := by
  dsimp only
  intro hGRH j hj ε hε
  obtain ⟨N₁, hN₁⟩ := Conjectures.Goldbach.KcOmegaTargetBetahat hGRH j (by omega) ε hε
  have hll : Filter.Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hll.eventually (Filter.eventually_ge_atTop (1 : ℝ)))
  have hbh := KcOmegaExpJ60.one_sub_betaHat_le_exp_of_ge_59 (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at hbh
  refine ⟨max N₁ N₂, fun N hN hev => ?_⟩
  obtain ⟨hlo, hmid, hhi⟩ := hN₁ N ((le_max_left _ _).trans hN) hev
  have hll1 := hN₂ N ((le_max_right _ _).trans hN)
  have hHnn : 0 ≤ KcOmegaBH.Hval j N := by
    unfold KcOmegaBH.Hval; have := KcOmegaBH.Sval_pos N; positivity
  change (KcOmegaBH.betaHat (j - 1) - ε) * KcOmegaBH.Hval j N ≤ _ at hlo
  change _ ≤ (4 - 3 * KcOmegaBH.betaHat (j - 1) + ε) * KcOmegaBH.Hval j N at hhi
  change (1 - Real.exp (-(j : ℝ) / 40) - ε) * KcOmegaBH.Hval j N ≤ _ ∧ _ ∧
    _ ≤ (1 + 3 * Real.exp (-(j : ℝ) / 40) + ε) * KcOmegaBH.Hval j N
  refine ⟨?_, hmid, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith [hbh]) hHnn).trans hlo
  · exact hhi.trans (mul_le_mul_of_nonneg_right (by linarith [hbh]) hHnn)
