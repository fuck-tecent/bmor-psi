import Mathlib

open Real MeasureTheory Filter Set

private lemma massSeries (N d : ℕ → ℝ)
    (hn : ∀ i, 16 ≤ N i) (hm : Monotone N) (hc : ∀ i, N (i+1) = 4*N i)
    (B : ℕ → ℝ → ℝ) (hb : ∀ i, B i = (Ioc (N i/2-1) (N i/2)).indicator (fun _ => d i))
    (g : ℝ → ℝ) (hg : ∀ x, g x = if x < 2 then -1 else (∑' i, B i x))
    (j : ℕ) :
    (∫ x in (1:ℝ)..N j, ∫ y in (1:ℝ)..(N j-x), g x*g y) =
      (-1 + ∑ i ∈ Finset.range (j+1), d i)^2 := by
  let s := Finset.range (j+1)
  let A := (Ioo (1:ℝ) 2).indicator (fun _ => (-1:ℝ))
  have hN := hn j
  have ht (x : ℝ) (hx : x ≤ N j) : ∑' i, B i x = ∑ i ∈ s, B i x := by
    refine tsum_eq_sum (fun i hi => ?_)
    have hji : j+1 ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
    have hne : x ∉ Ioc (N i/2-1) (N i/2) := fun h =>
      (by linarith [h.1, hm hji,hc j])
    rw [hb,indicator_of_notMem hne]
  have hev (x : ℝ) (hx : 1 < x) (hx' : x ≤ N j) :
      g x = A x + ∑ i ∈ s, B i x := by
    rw [hg]
    by_cases h : x < 2
    · have hh (i : ℕ) : B i x = 0 := by
        rw [hb,indicator_of_notMem (show x ∉ Ioc (N i/2-1) (N i/2) from
          fun hz => by linarith [hz.1,hn i])]
      unfold A
      rw [ite_eq_left h, indicator_of_mem (show x ∈ Ioo (1:ℝ) 2 from ⟨hx,h⟩)]
      simp [hh]
    · unfold A
      rw [ite_eq_right h,indicator_of_notMem (show x ∉ Ioo (1:ℝ) 2 from fun he => h he.2),
        zero_add,ht x hx']
  have hm' (i : ℕ) (hi : i ∈ s) : N i ≤ N j := hm (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  let T := -1 + ∑ i ∈ s, d i
  have mass (b : ℝ) (hl : N j/2 ≤ b) (hu : b ≤ N j) : (∫ x in (1:ℝ)..b, g x) = T := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have he : EqOn g (fun x => A x + ∑ i ∈ s, B i x) (Ioc 1 b) :=
      fun x hx => hev x hx.1 (hx.2.trans hu)
    have ia : IntegrableOn A (Ioc 1 b) volume := (integrableOn_const (by rw [Real.volume_Ioc]; finiteness)).indicator measurableSet_Ioo
    have ib (i : ℕ) (_ : i ∈ s) : Integrable (B i) (volume.restrict (Ioc 1 b)) := by
      rw [hb]
      exact (integrableOn_const (by rw [Real.volume_Ioc]; finiteness)).indicator measurableSet_Ioc
    rw [setIntegral_congr_fun measurableSet_Ioc he, integral_add ia (integrable_finsetSum s ib),
      integral_finsetSum s ib]
    have ha : Ioo (1:ℝ) 2 ⊆ Ioc 1 b := fun x hx => ⟨hx.1,by linarith [hx.2]⟩
    unfold A T
    rw [setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right ha,
      setIntegral_const, Real.volume_real_Ioo, smul_eq_mul]
    congr 1
    · norm_num
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      have ha' : Ioc (N i/2-1) (N i/2) ⊆ Ioc 1 b :=
        Ioc_subset_Ioc (by linarith [hn i]) (by linarith [hm' i hi])
      rw [hb, setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right ha',
        setIntegral_const, Real.volume_real_Ioc, smul_eq_mul]
      ring_nf
      norm_num
  have he : EqOn (fun x => ∫ y in (1:ℝ)..(N j-x), g x*g y) (fun x => g x*T) (uIcc 1 (N j)) := by
    rw [uIcc_of_le (by linarith)]
    intro x hx
    dsimp only
    rw [intervalIntegral.integral_const_mul]
    by_cases h : x ≤ N j/2
    · rw [mass _ (by linarith) (by linarith [hx.1])]
    · have hh (i : ℕ) (hi : i ∈ s) : B i x = 0 := by
        rw [hb,indicator_of_notMem (show x ∉ Ioc (N i/2-1) (N i/2) from
          fun hz => by linarith [hz.2,hm' i hi])]
      rw [hg,ite_eq_right (by linarith : ¬ x < 2),ht x hx.2,Finset.sum_eq_zero hh,zero_mul,zero_mul]
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_mul_const,mass _ (by linarith) le_rfl]
  exact (sq T).symm

theorem Conjectures.TriangleLogSaving.B05c : (∃ (f : ℝ → ℝ) (Nseq : ℕ → ℝ),
  Filter.Tendsto Nseq Filter.atTop Filter.atTop ∧
  (∀ t : ℝ, 2 ≤ t → 0 ≤ f t) ∧
  (∀ j : ℕ, 16 ≤ Nseq j) ∧
  let g : ℝ → ℝ := fun t => if t < 2 then -1 else f t - 1
  let Sfixed : ℝ → ℝ := fun N =>
    ∫ x in (1 : ℝ)..N, ∫ y in (1 : ℝ)..(N - x), g x * g y
  Filter.Tendsto
    (fun j : ℕ =>
      |Sfixed (Nseq j) - Nseq j * (Real.log (Nseq j)) ^ 3 / (8 * Real.pi)| /
        (Nseq j * (Real.log (Nseq j)) ^ 3))
    Filter.atTop (nhds 0)) := by

  let N := fun j : ℕ => (16:ℝ)*4^j
  have hn (j : ℕ) : 16 ≤ N j := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  have hm : Monotone N := fun i j hij => by unfold N; gcongr; norm_num
  have hc (j : ℕ) : N (j+1) = 4*N j := by unfold N; rw [pow_succ]; ring
  let T := fun j => N j * (log (N j))^3 / (8 * π)
  have ht (j : ℕ) : 0 ≤ T j := by
    have h := log_nonneg (show 1 ≤ N j by linarith [hn j])
    have h' : 0 ≤ N j := by linarith [hn j]
    unfold T
    positivity
  have hs : Monotone T := by
    intro i j hij
    have hi : 1 ≤ N i := by linarith [hn i]
    have hi' : 0 < N i := by linarith
    have hl := log_nonneg hi
    have he := hm hij
    unfold T
    gcongr
  let q : ℕ → ℝ := fun n => Nat.casesOn n 0 (fun i => 1 + √(T i))
  let d := fun i => q (i+1)-q i
  have hd (i : ℕ) : 0 ≤ d i := by
    apply sub_nonneg.mpr
    cases i with
    | zero => change (0:ℝ) ≤ 1 + √(T 0); positivity
    | succ i =>
      change 1 + √(T i) ≤ 1 + √(T (i+1))
      exact add_le_add_right (Real.sqrt_le_sqrt (hs (Nat.le_succ i))) _
  let B := fun i => (Ioc (N i/2-1) (N i/2)).indicator (fun _ => d i)
  let f := fun x => 1 + ∑' i, B i x
  refine ⟨f,N,Tendsto.const_mul_atTop (by norm_num)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)), ?_,hn,?_⟩
  · intro x _
    exact add_nonneg zero_le_one (tsum_nonneg fun i =>
      Set.indicator_nonneg (fun _ _ => hd i) x)
  · intro g S
    have hg (x : ℝ) : g x = if x < 2 then -1 else (∑' i, B i x) := by simp [g,f]
    have he (j : ℕ) : S (N j) = T j := by
      unfold S
      rw [massSeries N d hn hm hc B (fun _ => rfl) g hg j,Finset.sum_range_sub q]
      change (-1 + (1 + √(T j) - 0))^2 = T j
      simpa using Real.sq_sqrt (ht j)
    apply Tendsto.congr' _ (tendsto_const_nhds (x := (0:ℝ)))
    exact Eventually.of_forall (fun j => by dsimp only; rw [he]; simp [T])