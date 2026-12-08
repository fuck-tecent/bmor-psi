import Conjectures.TwinPrimes.ChenAllRangeGrh.Core1H

namespace SwitchedMainTermProto
open Real Finset MeasureTheory Set Filter
open scoped BigOperators Classical Topology
theorem abel_sum_Ioc {A B : ℕ} (_hA : 1 ≤ A) (hAB : A ≤ B) (g : ℕ → ℝ) (f : ℝ → ℝ) :
    (∑ n ∈ Finset.Ioc A B, (g n - g (n - 1)) * f (n : ℝ)) =
      g B * f (B : ℝ) - g A * f (A : ℝ) -
        ∑ n ∈ Finset.Ico A B, g n * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIoc : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hIco : Finset.Ico A (k + 1) = insert k (Finset.Ico A k) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot1 : k + 1 ∉ Finset.Ioc A k := by simp
    have hnot2 : k ∉ Finset.Ico A k := by simp
    rw [hIoc, Finset.sum_insert hnot1, ih, hIco, Finset.sum_insert hnot2, Nat.add_sub_cancel]
    ring
noncomputable def piN (n : ℕ) : ℝ := (((Finset.range (n + 1)).filter Nat.Prime).card : ℝ)
noncomputable def liN (v : ℝ) : ℝ :=
  (∫ t in (2 : ℝ)..v, 1 / Real.log t) + SchoenfeldPiAssembly.li2Val
theorem piN_diff_eq (n : ℕ) (hn : 1 ≤ n) :
    piN n - piN (n - 1) = if n.Prime then 1 else 0 := by
  classical
  unfold piN
  have hsub : (Finset.range n).filter Nat.Prime ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
    intro p hp; simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢; exact ⟨by omega, hp.2⟩
  have hrange : Finset.range (n + 1) = insert n (Finset.range n) := Finset.range_add_one
  have hnot : n ∉ Finset.range n := Finset.notMem_range_self
  rw [Nat.sub_add_cancel hn]
  by_cases hp : n.Prime
  · have hfilt : (Finset.range (n + 1)).filter Nat.Prime = insert n ((Finset.range n).filter Nat.Prime) := by
      rw [hrange, Finset.filter_insert, ite_eq_left hp]
    have hnot' : n ∉ (Finset.range n).filter Nat.Prime := fun h => hnot (Finset.mem_filter.mp h).1
    rw [hfilt, Finset.card_insert_of_notMem hnot', Nat.cast_add, Nat.cast_one, ite_eq_left hp]; ring
  · have hfilt : (Finset.range (n + 1)).filter Nat.Prime = (Finset.range n).filter Nat.Prime := by
      rw [hrange, Finset.filter_insert, ite_eq_right hp]
    rw [hfilt, ite_eq_right hp, sub_self]
theorem sum_prime_Ioc_eq_abel {A B : ℕ} (hA : 1 ≤ A) (_hAB : A ≤ B) (f : ℝ → ℝ) :
    (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, f (p : ℝ)) =
      ∑ n ∈ Finset.Ioc A B, (piN n - piN (n - 1)) * f (n : ℝ) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
  rw [piN_diff_eq n hn1]
  split_ifs <;> ring
theorem abs_piN_sub_liN_le (H : ChenMidRange.GRH) {n : ℕ} (hn : 2657 ≤ n) :
    |piN n - liN (n : ℝ)| ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) / (8 * Real.pi) := by
  have h := Conjectures.Goldbach.RhSchoenfeldPiAssembly H (n : ℝ) (by exact_mod_cast hn)
  unfold piN liN
  simpa [one_div, Nat.floor_natCast, SchoenfeldPiAssembly.li2Val] using h
theorem intervalIntegrable_inv_log {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  exact continuousOn_const.div (Real.continuousOn_log.mono fun t ht => show t ≠ 0 by linarith [ht.1])
    fun t ht => (Real.log_pos (ha.trans_le ht.1)).ne'
theorem liN_hasDerivAt {v : ℝ} (hv : 2 < v) : HasDerivAt liN (1 / Real.log v) v := by
  unfold liN
  have hcont : ContinuousAt (fun t : ℝ => 1 / Real.log t) v :=
    continuousAt_const.div (Real.continuousAt_log (by linarith)) (Real.log_pos (by linarith)).ne'
  have hint : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume 2 v :=
    intervalIntegrable_inv_log (by norm_num) hv.le
  have hsm : StronglyMeasurableAtFilter (fun t : ℝ => 1 / Real.log t) (𝓝 v) volume :=
    (measurable_const.div Real.measurable_log).stronglyMeasurable.stronglyMeasurableAtFilter
  have hd := intervalIntegral.integral_hasDerivAt_right hint hsm hcont
  simpa using hd.add_const SchoenfeldPiAssembly.li2Val
theorem liN_sub_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    0 ≤ liN b - liN a ∧ liN b - liN a ≤ (b - a) / Real.log a := by
  have h1 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume 2 a :=
    intervalIntegrable_inv_log (by norm_num) ha
  have h2 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume a b :=
    intervalIntegrable_inv_log (by linarith) hab
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hdiff : liN b - liN a = ∫ t in a..b, 1 / Real.log t := by unfold liN; linarith
  rw [hdiff]
  have hlog_pos : 0 < Real.log a := Real.log_pos (by linarith)
  constructor
  · exact intervalIntegral.integral_nonneg hab fun t ht =>
      div_nonneg zero_le_one (Real.log_nonneg (by linarith [ht.1]))
  · have hmono := intervalIntegral.integral_mono_on hab h2
      (intervalIntegrable_const (μ := volume) (c := 1 / Real.log a)) fun t ht =>
        one_div_le_one_div_of_le hlog_pos (Real.log_le_log (by linarith) ht.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono.trans_eq (by ring)
theorem sum_intervalIntegral_Ico (A B : ℕ) (hAB : A ≤ B) (g : ℝ → ℝ)
    (hg : ∀ n ∈ Finset.Ico A B, IntervalIntegrable g volume (n : ℝ) ((n + 1 : ℕ) : ℝ)) :
    (∑ n ∈ Finset.Ico A B, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), g t) = ∫ t in (A : ℝ)..(B : ℝ), g t := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIco : Finset.Ico A (k + 1) = insert k (Finset.Ico A k) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    have hprev := ih fun n hn => hg n (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hn).1, by have := (Finset.mem_Ico.mp hn).2; omega⟩)
    rw [hprev]
    have h1 : IntervalIntegrable g volume (A : ℝ) (k : ℝ) := by
      clear hprev hIco ih
      induction k, hk using Nat.le_induction with
      | base => exact IntervalIntegrable.refl
      | succ m hm ihm =>
        have hstep := hg m (Finset.mem_Ico.mpr ⟨hm, by omega⟩)
        exact (ihm fun n hn => hg n (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hn).1, by have := (Finset.mem_Ico.mp hn).2; omega⟩)).trans hstep
    have h2 : IntervalIntegrable g volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      hg k (Finset.mem_Ico.mpr ⟨hk, by omega⟩)
    rw [add_comm, intervalIntegral.integral_add_adjacent_intervals h1 h2]
theorem sum_Ico_sub_telescope (A B : ℕ) (hAB : A ≤ B) (F : ℕ → ℝ) :
    (∑ n ∈ Finset.Ico A B, (F (n + 1) - F n)) = F B - F A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have hIco : Finset.Ico A (k + 1) = insert k (Finset.Ico A k) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ih]; ring
theorem liN_continuousOn {a b : ℝ} (ha : 2 < a) (_hab : a ≤ b) : ContinuousOn liN (Set.Icc a b) :=
  fun _ ht => (liN_hasDerivAt (ha.trans_le ht.1)).continuousAt.continuousWithinAt
theorem prime_sum_inc_rh (H : ChenMidRange.GRH) {A B : ℕ} (hA : 2657 ≤ A) (hAB : A ≤ B)
    (f f' : ℝ → ℝ)
    (hf_nn : ∀ t ∈ Set.Icc (A : ℝ) (B : ℝ), 0 ≤ f t)
    (hf'_nn : ∀ t ∈ Set.Icc (A : ℝ) (B : ℝ), 0 ≤ f' t)
    (hf'_cont : ContinuousOn f' (Set.Icc (A : ℝ) (B : ℝ)))
    (hderiv : ∀ t ∈ Set.Icc (A : ℝ) (B : ℝ), HasDerivAt f (f' t) t) :
    |(∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, f (p : ℝ)) - ∫ t in (A : ℝ)..(B : ℝ), f t / Real.log t| ≤
      (f (B : ℝ) - f (A : ℝ)) / Real.log (A : ℝ) +
      (Real.log (B : ℝ) / (8 * Real.pi)) *
        (Real.sqrt (B : ℝ) * f (B : ℝ) + Real.sqrt (A : ℝ) * f (A : ℝ) +
          ∫ t in (A : ℝ)..(B : ℝ), Real.sqrt t * f' t) := by
  have hA1 : 1 ≤ A := by omega
  have hA2 : (2 : ℝ) < (A : ℝ) := by exact_mod_cast (show 2 < A by omega)
  have hAB_R : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  have hf_cont : ContinuousOn f (Set.Icc (A : ℝ) (B : ℝ)) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hli_cont : ContinuousOn liN (Set.Icc (A : ℝ) (B : ℝ)) := liN_continuousOn hA2 hAB_R
  have hlog_ne : ∀ t ∈ Set.Icc (A : ℝ) (B : ℝ), Real.log t ≠ 0 :=
    fun t ht => (Real.log_pos (by linarith [ht.1])).ne'
  have hlog_cont : ContinuousOn Real.log (Set.Icc (A : ℝ) (B : ℝ)) :=
    Real.continuousOn_log.mono fun t ht => show t ≠ 0 by linarith [ht.1]
  have hibp : ∫ t in (A : ℝ)..(B : ℝ), f t / Real.log t =
      liN (B : ℝ) * f (B : ℝ) - liN (A : ℝ) * f (A : ℝ) - ∫ t in (A : ℝ)..(B : ℝ), liN t * f' t := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := liN) (u' := fun t => 1 / Real.log t) (v := f) (v' := f')
      (fun t ht => liN_hasDerivAt (hA2.trans_le ((Set.uIcc_of_le hAB_R ▸ ht).1)))
      (fun t ht => hderiv t (Set.uIcc_of_le hAB_R ▸ ht))
      ((continuousOn_const.div hlog_cont hlog_ne).intervalIntegrable_of_Icc hAB_R)
      (hf'_cont.intervalIntegrable_of_Icc hAB_R)
    have hrew : (∫ t in (A : ℝ)..(B : ℝ), (1 / Real.log t) * f t) = ∫ t in (A : ℝ)..(B : ℝ), f t / Real.log t :=
      intervalIntegral.integral_congr fun t _ => by ring
    linarith
  rw [sum_prime_Ioc_eq_abel hA1 hAB f, abel_sum_Ioc hA1 hAB piN f, hibp]
  set E : ℕ → ℝ := fun n => piN n - liN (n : ℝ)
  have hdecomp :
      (piN B * f (B : ℝ) - piN A * f (A : ℝ) - ∑ n ∈ Finset.Ico A B, piN n * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ))) -
      (liN (B : ℝ) * f (B : ℝ) - liN (A : ℝ) * f (A : ℝ) - ∫ t in (A : ℝ)..(B : ℝ), liN t * f' t) =
      ((∫ t in (A : ℝ)..(B : ℝ), liN t * f' t) - ∑ n ∈ Finset.Ico A B, liN (n : ℝ) * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ))) +
      (E B * f (B : ℝ) - E A * f (A : ℝ) - ∑ n ∈ Finset.Ico A B, E n * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ))) := by
    have hsum_sub : (∑ n ∈ Finset.Ico A B, piN n * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ))) -
        (∑ n ∈ Finset.Ico A B, liN (n : ℝ) * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ))) =
        ∑ n ∈ Finset.Ico A B, E n * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ => by dsimp [E]; ring
    dsimp [E] at hsum_sub ⊢; linarith
  rw [hdecomp]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  ·
    have hsub_int : ∀ n ∈ Finset.Ico A B,
        IntervalIntegrable (fun t => liN t * f' t) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := fun n hn => by
      have hn1 : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      have hn2 : ((n + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).2
      have hsub : Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Icc (A : ℝ) (B : ℝ) :=
        fun t ht => ⟨hn1.trans ht.1, ht.2.trans hn2⟩
      exact ((hli_cont.mono hsub).mul (hf'_cont.mono hsub)).intervalIntegrable_of_Icc (by push_cast; linarith)
    rw [← sum_intervalIntegral_Ico A B hAB (fun t => liN t * f' t) hsub_int, ← Finset.sum_sub_distrib]
    have hstep : ∀ n ∈ Finset.Ico A B,
        0 ≤ (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), liN t * f' t) -
            liN (n : ℝ) * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) ∧
        (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), liN t * f' t) -
            liN (n : ℝ) * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) ≤
          (1 / Real.log (A : ℝ)) * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) := fun n hn => by
      have hn1 : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      have hn2 : ((n + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).2
      have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hsub : Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Icc (A : ℝ) (B : ℝ) :=
        fun t ht => ⟨hn1.trans ht.1, ht.2.trans hn2⟩
      have hf'_int : IntervalIntegrable f' volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
        (hf'_cont.mono hsub).intervalIntegrable_of_Icc hle
      have hftc : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), f' t = f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hderiv t (hsub (Set.uIcc_of_le hle ▸ ht))) hf'_int
      have hsub_eq : (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), liN t * f' t) -
            liN (n : ℝ) * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) =
          ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (liN t - liN (n : ℝ)) * f' t := by
        rw [← hftc, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (hsub_int n hn) (hf'_int.const_mul _)]
        exact intervalIntegral.integral_congr fun t _ => by ring
      rw [hsub_eq]
      constructor
      · refine intervalIntegral.integral_nonneg hle fun t ht => ?_
        have hli := (liN_sub_le (by linarith : (2 : ℝ) ≤ (n : ℝ)) ht.1).1
        exact mul_nonneg hli (hf'_nn t (hsub ht))
      · have hhi : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
            (liN t - liN (n : ℝ)) * f' t ≤ (1 / Real.log (A : ℝ)) * f' t := fun t ht => by
          have hli := (liN_sub_le (by linarith : (2 : ℝ) ≤ (n : ℝ)) ht.1).2
          have htn : t - (n : ℝ) ≤ 1 := by push_cast at ht; linarith [ht.2]
          have hlogA : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
          have hlogn : Real.log (A : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by linarith) hn1
          have h1 : (t - (n : ℝ)) / Real.log (n : ℝ) ≤ 1 / Real.log (A : ℝ) :=
            div_le_div₀ zero_le_one htn hlogA hlogn
          exact mul_le_mul_of_nonneg_right (hli.trans h1) (hf'_nn t (hsub ht))
        have hint_lhs : IntervalIntegrable (fun t => (liN t - liN (n : ℝ)) * f' t) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
          ((hli_cont.mono hsub).sub continuousOn_const).mul (hf'_cont.mono hsub) |>.intervalIntegrable_of_Icc hle
        have hmono := intervalIntegral.integral_mono_on hle hint_lhs (hf'_int.const_mul _) hhi
        rw [intervalIntegral.integral_const_mul, hftc] at hmono
        exact hmono
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.Ico A B,
        ((∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), liN t * f' t) -
          liN (n : ℝ) * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ))) :=
      Finset.sum_nonneg fun n hn => (hstep n hn).1
    rw [abs_of_nonneg hsum_nn]
    have hsum_le : (∑ n ∈ Finset.Ico A B,
        ((∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), liN t * f' t) -
          liN (n : ℝ) * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)))) ≤
        (1 / Real.log (A : ℝ)) * ∑ n ∈ Finset.Ico A B, (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n hn => (hstep n hn).2
    have htele : (∑ n ∈ Finset.Ico A B, (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ))) = f (B : ℝ) - f (A : ℝ) :=
      sum_Ico_sub_telescope A B hAB (fun n => f (n : ℝ))
    rw [htele] at hsum_le
    exact hsum_le.trans_eq (by ring)
  ·
    have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_natCast_nonneg B
    have h8pi : (0 : ℝ) < 8 * Real.pi := by positivity
    have hE_le : ∀ n : ℕ, A ≤ n → n ≤ B → |E n| ≤ (Real.log (B : ℝ) / (8 * Real.pi)) * Real.sqrt (n : ℝ) :=
      fun n hAn hnB => by
        have h1 := abs_piN_sub_liN_le H (hA.trans hAn)
        have hln : Real.log (n : ℝ) ≤ Real.log (B : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hnB)
        refine h1.trans ?_
        have h2 := mul_le_mul_of_nonneg_left hln (Real.sqrt_nonneg (n : ℝ))
        exact (div_le_div_of_nonneg_right h2 h8pi.le).trans_eq (by ring)
    have hfB_nn : 0 ≤ f (B : ℝ) := hf_nn (B : ℝ) ⟨hAB_R, le_rfl⟩
    have hfA_nn : 0 ≤ f (A : ℝ) := hf_nn (A : ℝ) ⟨le_rfl, hAB_R⟩
    have htri : |E B * f (B : ℝ) - E A * f (A : ℝ) -
          ∑ n ∈ Finset.Ico A B, E n * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ))| ≤
        |E B| * f (B : ℝ) + |E A| * f (A : ℝ) +
          ∑ n ∈ Finset.Ico A B, |E n| * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) := by
      have h1 : |E B * f (B : ℝ) - E A * f (A : ℝ) -
            ∑ n ∈ Finset.Ico A B, E n * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ))| ≤
          |E B * f (B : ℝ) - E A * f (A : ℝ)| +
            |∑ n ∈ Finset.Ico A B, E n * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ))| := abs_sub _ _
      have h2 : |E B * f (B : ℝ) - E A * f (A : ℝ)| ≤ |E B| * f (B : ℝ) + |E A| * f (A : ℝ) := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hfB_nn, abs_of_nonneg hfA_nn]
      have h3 : |∑ n ∈ Finset.Ico A B, E n * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ))| ≤
          ∑ n ∈ Finset.Ico A B, |E n| * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun n hn => ?_)
        have hn1 : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
        have hn2 : ((n + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).2
        have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hsub : Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Icc (A : ℝ) (B : ℝ) :=
          fun t ht => ⟨hn1.trans ht.1, ht.2.trans hn2⟩
        have hftc : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), f' t = f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht => hderiv t (hsub (Set.uIcc_of_le hle ▸ ht)))
            ((hf'_cont.mono hsub).intervalIntegrable_of_Icc hle)
        have hdiff_nn : 0 ≤ f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) := by
          rw [← hftc]; exact intervalIntegral.integral_nonneg hle fun t ht => hf'_nn t (hsub ht)
        rw [abs_mul, abs_of_nonneg hdiff_nn]
      linarith
    refine htri.trans ?_
    have hsqrt_int : ∀ n ∈ Finset.Ico A B,
        IntervalIntegrable (fun t => Real.sqrt t * f' t) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := fun n hn => by
      have hn1 : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      have hn2 : ((n + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).2
      have hsub : Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Icc (A : ℝ) (B : ℝ) :=
        fun t ht => ⟨hn1.trans ht.1, ht.2.trans hn2⟩
      exact (Real.continuous_sqrt.continuousOn.mul (hf'_cont.mono hsub)).intervalIntegrable_of_Icc (by push_cast; linarith)
    have hsum_le : (∑ n ∈ Finset.Ico A B, |E n| * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ))) ≤
        (Real.log (B : ℝ) / (8 * Real.pi)) * ∫ t in (A : ℝ)..(B : ℝ), Real.sqrt t * f' t := by
      rw [← sum_intervalIntegral_Ico A B hAB (fun t => Real.sqrt t * f' t) hsqrt_int, Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      have hn2 : ((n + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).2
      have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hsub : Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Icc (A : ℝ) (B : ℝ) :=
        fun t ht => ⟨hn1.trans ht.1, ht.2.trans hn2⟩
      have hf'_int : IntervalIntegrable f' volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
        (hf'_cont.mono hsub).intervalIntegrable_of_Icc hle
      have hftc : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), f' t = f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hderiv t (hsub (Set.uIcc_of_le hle ▸ ht))) hf'_int
      have hdiff_nn : 0 ≤ f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) := by
        rw [← hftc]; exact intervalIntegral.integral_nonneg hle fun t ht => hf'_nn t (hsub ht)
      have hstep1 := mul_le_mul_of_nonneg_right
        (hE_le n (Finset.mem_Ico.mp hn).1 (by have := (Finset.mem_Ico.mp hn).2; omega)) hdiff_nn
      have hstep2 : Real.sqrt (n : ℝ) * (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)) ≤
          ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), Real.sqrt t * f' t := by
        rw [← hftc, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hle (hf'_int.const_mul _) (hsqrt_int n hn) fun t ht =>
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.1) (hf'_nn t (hsub ht))
      have hstep3 := mul_le_mul_of_nonneg_left hstep2 (div_nonneg hlogB_nn h8pi.le)
      linarith
    have hB_le := mul_le_mul_of_nonneg_right (hE_le B hAB le_rfl) hfB_nn
    have hA_le := mul_le_mul_of_nonneg_right (hE_le A le_rfl hAB) hfA_nn
    linarith
noncomputable def asympPrim (k : ℕ) (t : ℝ) : ℝ :=
  let m : ℝ := (k + 1 : ℝ)
  let L := Real.log t
  (t ^ (k + 1) / m) * (1 / L + 1 / (m * L ^ 2) + 2 / (m ^ 2 * L ^ 3) + 6 / (m ^ 3 * L ^ 4))
theorem hasDerivAt_asympPrim (k : ℕ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (asympPrim k) (t ^ k / Real.log t - (24 : ℝ) / ((k + 1 : ℝ) ^ 4) * (t ^ k / (Real.log t) ^ 5)) t := by
  have ht0 : 0 < t := by linarith
  have hL0 : 0 < Real.log t := Real.log_pos ht
  set m : ℝ := (k + 1 : ℝ)
  have hm0 : m ≠ 0 := by positivity
  have hterm : ∀ (r : ℕ), 1 ≤ r →
      HasDerivAt (fun u : ℝ => u ^ (k + 1) / (m * (Real.log u) ^ r))
        (t ^ k / (Real.log t) ^ r - ((r : ℝ) / m) * (t ^ k / (Real.log t) ^ (r + 1))) t := fun r hr => by
    have hpow : HasDerivAt (fun u : ℝ => u ^ (k + 1)) (m * t ^ k) t := by
      have h := hasDerivAt_pow (k + 1) t
      simpa [m] using h
    have hlog : HasDerivAt (fun u : ℝ => Real.log u) t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have hlogr : HasDerivAt (fun u : ℝ => (Real.log u) ^ r) ((r : ℝ) * (Real.log t) ^ (r - 1) * t⁻¹) t :=
      hlog.pow r
    have hden : HasDerivAt (fun u : ℝ => m * (Real.log u) ^ r) (m * ((r : ℝ) * (Real.log t) ^ (r - 1) * t⁻¹)) t :=
      hlogr.const_mul m
    have hden_ne : m * (Real.log t) ^ r ≠ 0 := mul_ne_zero hm0 (pow_ne_zero r hL0.ne')
    have hdiv := hpow.div hden hden_ne
    refine hdiv.congr_deriv ?_
    have hr_sub : (Real.log t) ^ r = (Real.log t) ^ (r - 1) * Real.log t := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    have ht_pow : t ^ (k + 1) * t⁻¹ = t ^ k := by rw [pow_succ, mul_assoc, mul_inv_cancel₀ ht0.ne', mul_one]
    rw [pow_succ (Real.log t) r]
    field_simp [hm0, hL0.ne', ht0.ne']
    rw [pow_succ t k, hr_sub]
    ring
  have h1 := hterm 1 (by omega)
  have h2 := (hterm 2 (by omega)).const_mul (1 / m)
  have h3 := (hterm 3 (by omega)).const_mul (2 / m ^ 2)
  have h4 := (hterm 4 (by omega)).const_mul (6 / m ^ 3)
  have hall := ((h1.add h2).add h3).add h4
  have hev : asympPrim k =ᶠ[𝓝 t]
      ((((fun u : ℝ => u ^ (k + 1) / (m * (Real.log u) ^ 1)) +
      fun y => (1 / m) * (y ^ (k + 1) / (m * (Real.log y) ^ 2))) +
      fun y => (2 / m ^ 2) * (y ^ (k + 1) / (m * (Real.log y) ^ 3))) +
      fun y => (6 / m ^ 3) * (y ^ (k + 1) / (m * (Real.log y) ^ 4))) := by
    filter_upwards [(isOpen_Ioi (a := (1 : ℝ))).mem_nhds (Set.mem_Ioi.mpr ht)] with u hu
    have huL : Real.log u ≠ 0 := (Real.log_pos (Set.mem_Ioi.mp hu)).ne'
    unfold asympPrim; dsimp only [Pi.add_apply, m]
    field_simp [hm0, huL]
  refine (hall.congr_of_eventuallyEq hev).congr_deriv ?_
  push_cast
  field_simp [hm0, hL0.ne']
  ring
theorem integral_pow_div_log_bounds (k : ℕ) (hk : 1 ≤ k) {A U : ℝ} (hA : 2657 ≤ A) (hAU : A ≤ U)
    (hU16 : 16 ≤ Real.log U) :
    let d : ℝ := ((k + 1 : ℕ) : ℝ) * Real.log U
    let common : ℝ := (1 + 1 / d + 2 / d ^ 2) / d
    common + 6 / d ^ 4 - asympPrim k A / U ^ (k + 1) ≤
      (∫ t in A..U, t ^ k / Real.log t) / U ^ (k + 1) ∧
    (∫ t in A..U, t ^ k / Real.log t) / U ^ (k + 1) ≤
      common + 8 / d ^ 4 := by
  intro d common
  have hA1 : 1 < A := by linarith
  have hU_pos : 0 < U := by linarith
  have hm_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hLU_pos : 0 < Real.log U := by linarith
  have hd_pos : 0 < d := by dsimp [d]; push_cast; positivity
  have hlogA_ge : (7 : ℝ) ≤ Real.log A := by
    have h1 : Real.exp 7 < 2657 := by
      have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
      have hpow := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by omega : 7 ≠ 0)
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have hint_main : IntervalIntegrable (fun t : ℝ => t ^ k / Real.log t) volume A U := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hAU]
    exact ((continuous_pow k).continuousOn.div (Real.continuousOn_log.mono fun t ht => show t ≠ 0 by linarith [ht.1])
      fun t ht => (Real.log_pos (by linarith [ht.1])).ne')
  have hint_rem : IntervalIntegrable (fun t : ℝ => t ^ k / (Real.log t) ^ 5) volume A U := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hAU]
    exact ((continuous_pow k).continuousOn.div
      ((Real.continuousOn_log.mono fun t ht => show t ≠ 0 by linarith [ht.1]).pow 5)
      fun t ht => pow_ne_zero 5 (Real.log_pos (by linarith [ht.1])).ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_asympPrim k (by linarith [(Set.uIcc_of_le hAU ▸ ht).1]))
    (hint_main.sub (hint_rem.const_mul _))
  rw [intervalIntegral.integral_sub hint_main (hint_rem.const_mul _),
    intervalIntegral.integral_const_mul] at hftc
  have hrem_nn : 0 ≤ ∫ t in A..U, t ^ k / (Real.log t) ^ 5 :=
    intervalIntegral.integral_nonneg hAU fun t ht =>
      div_nonneg (pow_nonneg (by linarith [ht.1]) k) (pow_nonneg (Real.log_nonneg (by linarith [ht.1])) 5)
  have hasymp_U : asympPrim k U / U ^ (k + 1) = common + 6 / d ^ 4 := by
    unfold asympPrim
    have hU_ne : U ^ (k + 1) ≠ 0 := pow_ne_zero _ hU_pos.ne'
    dsimp only [common, d]; push_cast
    field_simp [hU_ne, hm_pos.ne', hLU_pos.ne']
  have hasymp_A_nn : 0 ≤ asympPrim k A := by
    unfold asympPrim
    have hLA : 0 < Real.log A := by linarith
    positivity
  constructor
  · have hge : asympPrim k U - asympPrim k A ≤ ∫ t in A..U, t ^ k / Real.log t := by
      have : 0 ≤ (24 : ℝ) / (k + 1 : ℝ) ^ 4 * ∫ t in A..U, t ^ k / (Real.log t) ^ 5 := by positivity
      linarith
    have hdiv := div_le_div_of_nonneg_right hge (pow_nonneg hU_pos.le (k + 1))
    rw [sub_div, hasymp_U] at hdiv
    exact hdiv
  · have hrem_deriv : ∀ t ∈ Set.uIcc A U,
        HasDerivAt (fun u : ℝ => u ^ (k + 1) / ((k + 1 : ℝ) * (Real.log u) ^ 5))
          (t ^ k / (Real.log t) ^ 5 * (1 - 5 / ((k + 1 : ℝ) * Real.log t))) t := fun t ht => by
      have ht1 : 1 < t := by linarith [(Set.uIcc_of_le hAU ▸ ht).1]
      have ht0 : 0 < t := by linarith
      have hL0 : 0 < Real.log t := Real.log_pos ht1
      have hpow : HasDerivAt (fun u : ℝ => u ^ (k + 1)) ((k + 1 : ℝ) * t ^ k) t := by
        simpa using hasDerivAt_pow (k + 1) t
      have hden : HasDerivAt (fun u : ℝ => (k + 1 : ℝ) * (Real.log u) ^ 5)
          ((k + 1 : ℝ) * (5 * (Real.log t) ^ 4 * t⁻¹)) t := by
        simpa using ((Real.hasDerivAt_log ht0.ne').pow 5).const_mul (k + 1 : ℝ)
      refine (hpow.div hden (mul_ne_zero hm_pos.ne' (pow_ne_zero 5 hL0.ne'))).congr_deriv ?_
      field_simp [hm_pos.ne', hL0.ne', ht0.ne']
      rw [pow_succ t k]; ring
    have hrem_upper : ∫ t in A..U, t ^ k / (Real.log t) ^ 5 ≤
        (8 / 5 : ℝ) * (U ^ (k + 1) / ((k + 1 : ℝ) * (Real.log U) ^ 5)) := by
      have hint_g : IntervalIntegrable (fun t : ℝ => t ^ k / (Real.log t) ^ 5 * (1 - 5 / ((k + 1 : ℝ) * Real.log t))) volume A U := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hAU]
        refine ((continuous_pow k).continuousOn.div
          ((Real.continuousOn_log.mono fun t ht => show t ≠ 0 by linarith [ht.1]).pow 5)
          fun t ht => pow_ne_zero 5 (Real.log_pos (by linarith [ht.1])).ne').mul ?_
        exact continuousOn_const.sub (continuousOn_const.div
          (continuousOn_const.mul (Real.continuousOn_log.mono fun t ht => show t ≠ 0 by linarith [ht.1]))
          fun t ht => mul_ne_zero hm_pos.ne' (Real.log_pos (by linarith [ht.1])).ne')
      have hpt : ∀ t ∈ Set.Icc A U,
          t ^ k / (Real.log t) ^ 5 ≤ (8 / 5 : ℝ) * (t ^ k / (Real.log t) ^ 5 * (1 - 5 / ((k + 1 : ℝ) * Real.log t))) :=
        fun t ht => by
          have hlt : 7 ≤ Real.log t := hlogA_ge.trans (Real.log_le_log (by linarith) ht.1)
          have hm2 : (2 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast (show 2 ≤ k + 1 by omega)
          have hml : (14 : ℝ) ≤ (k + 1 : ℝ) * Real.log t := by nlinarith
          have h5 : 5 / ((k + 1 : ℝ) * Real.log t) ≤ 5 / 14 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hml
          have hfac : (1 : ℝ) ≤ (8 / 5 : ℝ) * (1 - 5 / ((k + 1 : ℝ) * Real.log t)) := by linarith
          have hnn : 0 ≤ t ^ k / (Real.log t) ^ 5 := div_nonneg (pow_nonneg (by linarith [ht.1]) k) (by positivity)
          nlinarith
      have hmono := intervalIntegral.integral_mono_on hAU hint_rem (hint_g.const_mul _) hpt
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hrem_deriv hint_g] at hmono
      have hA_term_nn : 0 ≤ A ^ (k + 1) / ((k + 1 : ℝ) * (Real.log A) ^ 5) := by
        have hLA : 0 < Real.log A := by linarith
        positivity
      linarith
    have htotal : ∫ t in A..U, t ^ k / Real.log t ≤
        asympPrim k U + (192 / 5 : ℝ) / ((k + 1 : ℝ) ^ 5) * (U ^ (k + 1) / (Real.log U) ^ 5) := by
      have h1 := mul_le_mul_of_nonneg_left hrem_upper (show (0 : ℝ) ≤ 24 / (k + 1 : ℝ) ^ 4 by positivity)
      have h2 : (24 : ℝ) / (k + 1 : ℝ) ^ 4 * ((8 / 5 : ℝ) * (U ^ (k + 1) / ((k + 1 : ℝ) * (Real.log U) ^ 5))) =
          (192 / 5 : ℝ) / (k + 1 : ℝ) ^ 5 * (U ^ (k + 1) / (Real.log U) ^ 5) := by
        field_simp [hm_pos.ne', hLU_pos.ne']; ring
      linarith
    have hdiv := div_le_div_of_nonneg_right htotal (pow_nonneg hU_pos.le (k + 1))
    rw [add_div, hasymp_U] at hdiv
    have h36 : (192 / 5 : ℝ) / (k + 1 : ℝ) ^ 5 * (U ^ (k + 1) / (Real.log U) ^ 5) / U ^ (k + 1) = (192 / 5 : ℝ) / d ^ 5 := by
      have hU_ne : U ^ (k + 1) ≠ 0 := pow_ne_zero _ hU_pos.ne'
      dsimp [d]; push_cast; field_simp [hU_ne, hm_pos.ne', hLU_pos.ne']
    rw [h36] at hdiv
    have hd32 : (32 : ℝ) ≤ d := by
      have hm2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 1 by omega)
      dsimp [d]; nlinarith
    have h36_le : (192 / 5 : ℝ) / d ^ 5 ≤ 2 / d ^ 4 := by
      rw [pow_succ d 4, ← div_div]
      have h1 : (192 / 5 : ℝ) / d ^ 4 / d ≤ (192 / 5 : ℝ) / d ^ 4 / 32 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hd32
      have h2 : (192 / 5 : ℝ) / d ^ 4 / 32 ≤ 2 / d ^ 4 := by
        rw [div_le_iff₀ (by norm_num), div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    have h628 : 6 / d ^ 4 + 2 / d ^ 4 = 8 / d ^ 4 := by ring
    linarith
private theorem sum_odd_pow1 (n : ℕ) : ∑ k ∈ Finset.range n, (2 * k + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring
private theorem sum_odd_pow2 (n : ℕ) : 3 * ∑ k ∈ Finset.range n, (2 * k + 1) ^ 2 = n * (4 * n ^ 2 - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases m with _ | m'
    · norm_num
    · have h1 : 1 ≤ 4 * (m' + 1) ^ 2 := by nlinarith
      have h2 : 1 ≤ 4 * (m' + 1 + 1) ^ 2 := by nlinarith
      zify [h1, h2]; ring
private theorem sum_primes_Icc_pow1_le (N : ℕ) :
    (∑ p ∈ (Finset.Icc (2 : ℕ) (2 * N + 1)).filter Nat.Prime, (p : ℝ)) ≤ 2 + ((N + 1 : ℕ) : ℝ) ^ 2 := by
  have hsub : (Finset.Icc (2 : ℕ) (2 * N + 1)).filter Nat.Prime ⊆
      insert 2 ((Finset.range (N + 1)).image fun k => 2 * k + 1) := by
    intro p hp
    have hm := Finset.mem_filter.mp hp
    have hle := Finset.mem_Icc.mp hm.1
    by_cases h2 : p = 2
    · subst h2; exact Finset.mem_insert_self 2 _
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
      obtain ⟨k, hk⟩ := hm.2.odd_of_ne_two h2
      exact ⟨k, Finset.mem_range.mpr (by omega), by omega⟩
  have hle_nat : (∑ p ∈ (Finset.Icc (2 : ℕ) (2 * N + 1)).filter Nat.Prime, p) ≤
      2 + ∑ k ∈ Finset.range (N + 1), (2 * k + 1) := by
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    have hnot : 2 ∉ (Finset.range (N + 1)).image (fun k => 2 * k + 1) := by
      simp only [Finset.mem_image]; rintro ⟨k, _, hk⟩; omega
    rw [Finset.sum_insert hnot, Finset.sum_image (fun a _ b _ h => by omega)]
  rw [sum_odd_pow1] at hle_nat
  rw [← Nat.cast_sum]
  exact_mod_cast hle_nat
private theorem sum_primes_Icc_pow2_le (N : ℕ) :
    3 * (∑ p ∈ (Finset.Icc (2 : ℕ) (2 * N + 1)).filter Nat.Prime, (p : ℝ) ^ 2) ≤
      12 + ((N + 1 : ℕ) : ℝ) * (4 * ((N + 1 : ℕ) : ℝ) ^ 2 - 1) := by
  have hsub : (Finset.Icc (2 : ℕ) (2 * N + 1)).filter Nat.Prime ⊆
      insert 2 ((Finset.range (N + 1)).image fun k => 2 * k + 1) := by
    intro p hp
    have hm := Finset.mem_filter.mp hp
    have hle := Finset.mem_Icc.mp hm.1
    by_cases h2 : p = 2
    · subst h2; exact Finset.mem_insert_self 2 _
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
      obtain ⟨k, hk⟩ := hm.2.odd_of_ne_two h2
      exact ⟨k, Finset.mem_range.mpr (by omega), by omega⟩
  have hle_nat : (∑ p ∈ (Finset.Icc (2 : ℕ) (2 * N + 1)).filter Nat.Prime, p ^ 2) ≤
      4 + ∑ k ∈ Finset.range (N + 1), (2 * k + 1) ^ 2 := by
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    have hnot : 2 ∉ (Finset.range (N + 1)).image (fun k => 2 * k + 1) := by
      simp only [Finset.mem_image]; rintro ⟨k, _, hk⟩; omega
    rw [Finset.sum_insert hnot, Finset.sum_image (fun a _ b _ h => by omega)]; norm_num
  have h3 := sum_odd_pow2 (N + 1)
  have hmul : 3 * (∑ p ∈ (Finset.Icc (2 : ℕ) (2 * N + 1)).filter Nat.Prime, p ^ 2) ≤
      12 + (N + 1) * (4 * (N + 1) ^ 2 - 1) := by
    calc 3 * (∑ p ∈ (Finset.Icc (2 : ℕ) (2 * N + 1)).filter Nat.Prime, p ^ 2)
        ≤ 3 * (4 + ∑ k ∈ Finset.range (N + 1), (2 * k + 1) ^ 2) := Nat.mul_le_mul_left 3 hle_nat
      _ = 12 + 3 * ∑ k ∈ Finset.range (N + 1), (2 * k + 1) ^ 2 := by ring
      _ = 12 + (N + 1) * (4 * (N + 1) ^ 2 - 1) := by rw [h3]
  have h1le : 1 ≤ 4 * (N + 1) ^ 2 := by nlinarith
  have hR : ((3 * ∑ p ∈ (Finset.Icc (2 : ℕ) (2 * N + 1)).filter Nat.Prime, p ^ 2 : ℕ) : ℝ) ≤
      ((12 + (N + 1) * (4 * (N + 1) ^ 2 - 1) : ℕ) : ℝ) := by exact_mod_cast hmul
  push_cast [h1le] at hR
  simpa [Nat.cast_add, Nat.cast_one] using hR
private theorem small_primes_pow1_le :
    (∑ p ∈ (Finset.Icc (2 : ℕ) 2657).filter Nat.Prime, (p : ℝ)) ≤ 1767000 := by
  have h := sum_primes_Icc_pow1_le 1328
  exact h.trans (by norm_num)
private theorem small_primes_pow2_le :
    (∑ p ∈ (Finset.Icc (2 : ℕ) 2657).filter Nat.Prime, (p : ℝ) ^ 2) ≤ 3130000000 := by
  have h := sum_primes_Icc_pow2_le 1328
  have hnum : (12 : ℝ) + ((1328 + 1 : ℕ) : ℝ) * (4 * ((1328 + 1 : ℕ) : ℝ) ^ 2 - 1) ≤ 3 * 3130000000 := by norm_num
  linarith only [h, hnum]
private theorem exp_eight_bounds : (2980 : ℝ) < Real.exp 8 ∧ Real.exp 8 < (2982 : ℝ) := by
  constructor
  · have h1 : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hp := pow_lt_pow_left₀ h1 (by positivity) (by omega : 8 ≠ 0)
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
  · have h1 : Real.exp 1 < (2718281829 / 1000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hp := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by omega : 8 ≠ 0)
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
private theorem integral_sqrt_mul_pow (k : ℕ) (hk : 1 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, Real.sqrt t * ((k : ℝ) * t ^ (k - 1)) =
      (2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * (Real.sqrt b * b ^ k - Real.sqrt a * a ^ k) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ => (2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * u ^ ((k : ℝ) + 1 / 2))
        (Real.sqrt t * ((k : ℝ) * t ^ (k - 1))) t := fun t ht => by
    have ht0 : 0 < t := ha.trans_le (Set.uIcc_of_le hab ▸ ht).1
    have hd := (Real.hasDerivAt_rpow_const (p := (k : ℝ) + 1 / 2) (Or.inl ht0.ne')).const_mul
      (2 * (k : ℝ) / (2 * (k : ℝ) + 1))
    refine hd.congr_deriv ?_
    have hexp : (k : ℝ) + 1 / 2 - 1 = (1 / 2 : ℝ) + ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk, Nat.cast_one]; ring
    rw [hexp, Real.rpow_add ht0, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    have hne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  have hint : IntervalIntegrable (fun t : ℝ => Real.sqrt t * ((k : ℝ) * t ^ (k - 1))) volume a b :=
    (Real.continuous_sqrt.mul (continuous_const.mul (continuous_pow (k - 1)))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hrew : ∀ u : ℝ, 0 < u → u ^ ((k : ℝ) + 1 / 2) = Real.sqrt u * u ^ k := fun u hu => by
    rw [add_comm, Real.rpow_add hu, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  rw [hrew b (ha.trans_le hab), hrew a ha]; ring
private theorem integral_sqrt_mul_pow_log (k : ℕ) (hk : 1 ≤ k) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, Real.sqrt t * ((k : ℝ) * t ^ (k - 1) * Real.log t + t ^ (k - 1)) =
      ((2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * (Real.sqrt b * b ^ k * Real.log b) +
        (2 / (2 * (k : ℝ) + 1) ^ 2) * (Real.sqrt b * b ^ k)) -
      ((2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * (Real.sqrt a * a ^ k * Real.log a) +
        (2 / (2 * (k : ℝ) + 1) ^ 2) * (Real.sqrt a * a ^ k)) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ =>
        (2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * (u ^ ((k : ℝ) + 1 / 2) * Real.log u) +
        (2 / (2 * (k : ℝ) + 1) ^ 2) * u ^ ((k : ℝ) + 1 / 2))
        (Real.sqrt t * ((k : ℝ) * t ^ (k - 1) * Real.log t + t ^ (k - 1))) t := fun t ht => by
    have ht1 : 1 < t := ha.trans_le (Set.uIcc_of_le hab ▸ ht).1
    have ht0 : 0 < t := by linarith
    have hrp := Real.hasDerivAt_rpow_const (p := (k : ℝ) + 1 / 2) (Or.inl ht0.ne')
    have hlog := Real.hasDerivAt_log ht0.ne'
    have hmul := (hrp.mul hlog).const_mul (2 * (k : ℝ) / (2 * (k : ℝ) + 1))
    have h2 := hrp.const_mul (2 / (2 * (k : ℝ) + 1) ^ 2)
    refine (hmul.add h2).congr_deriv ?_
    have hexp1 : (k : ℝ) + 1 / 2 - 1 = (1 / 2 : ℝ) + ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk, Nat.cast_one]; ring
    have hexp2 : t ^ ((k : ℝ) + 1 / 2) * t⁻¹ = Real.sqrt t * t ^ (k - 1) := by
      rw [show (k : ℝ) + 1 / 2 = (1 / 2 : ℝ) + ((k - 1 : ℕ) : ℝ) + 1 by
        rw [Nat.cast_sub hk, Nat.cast_one]; ring,
        Real.rpow_add ht0, Real.rpow_one, mul_assoc, mul_inv_cancel₀ ht0.ne', mul_one,
        Real.rpow_add ht0, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    rw [hexp1, Real.rpow_add ht0, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    have hne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    calc
      (2 * (k : ℝ) / (2 * (k : ℝ) + 1)) *
          ((((k : ℝ) + 1 / 2) * (Real.sqrt t * t ^ (k - 1))) * Real.log t +
            t ^ ((k : ℝ) + 1 / 2) * t⁻¹) +
          (2 / (2 * (k : ℝ) + 1) ^ 2) * (((k : ℝ) + 1 / 2) * (Real.sqrt t * t ^ (k - 1)))
        = (2 * (k : ℝ) / (2 * (k : ℝ) + 1)) *
          ((((k : ℝ) + 1 / 2) * (Real.sqrt t * t ^ (k - 1))) * Real.log t +
            Real.sqrt t * t ^ (k - 1)) +
          (2 / (2 * (k : ℝ) + 1) ^ 2) * (((k : ℝ) + 1 / 2) * (Real.sqrt t * t ^ (k - 1))) := by
          rw [hexp2]
      _ = Real.sqrt t * ((k : ℝ) * t ^ (k - 1) * Real.log t + t ^ (k - 1)) := by
          field_simp [hne]; ring
  have hint : IntervalIntegrable (fun t : ℝ =>
      Real.sqrt t * ((k : ℝ) * t ^ (k - 1) * Real.log t + t ^ (k - 1))) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact Real.continuous_sqrt.continuousOn.mul
      (((continuousOn_const.mul (continuous_pow (k - 1)).continuousOn).mul
        (Real.continuousOn_log.mono fun t ht => show t ≠ 0 by linarith [ht.1])).add (continuous_pow (k - 1)).continuousOn)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hrew : ∀ u : ℝ, 0 < u → u ^ ((k : ℝ) + 1 / 2) = Real.sqrt u * u ^ k := fun u hu => by
    rw [add_comm, Real.rpow_add hu, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  rw [hrew b (by linarith), hrew a (by linarith)]
theorem prime_pow_sum_bounds (H : ChenMidRange.GRH) (k : ℕ) (hk : k = 1 ∨ k = 2)
    {U : ℝ} (hU_pos : 0 < U) (hU16 : 16 ≤ Real.log U) :
    let t := Real.log U
    let d := ((k + 1 : ℕ) : ℝ) * t
    let common := (1 + 1 / d + 2 / d ^ 2) / d
    let err := (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * t / 25 * Real.exp (-(1 / 2 : ℝ) * t) +
               2 * Real.exp (-((k + 1 : ℕ) : ℝ) * (t - 8))
    let S := (∑ p ∈ (Finset.Icc (2 : ℕ) ⌊U⌋₊).filter Nat.Prime, (p : ℝ) ^ k) / U ^ (k + 1)
    common + 6 / d ^ 4 - err ≤ S ∧ S ≤ common + 8 / d ^ 4 + err := by
  intro t d common err S
  have hk1 : 1 ≤ k := by omega
  have hU_ge_e16 : Real.exp 16 ≤ U := (Real.le_log_iff_exp_le hU_pos).mp hU16
  have he8 := exp_eight_bounds
  have he16_gt : (8880400 : ℝ) < Real.exp 16 := by
    have : Real.exp 16 = (Real.exp 8) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [he8.1]
  set B := ⌊U⌋₊
  have hB_le_U : (B : ℝ) ≤ U := Nat.floor_le hU_pos.le
  have hU_sub1_lt_B : U - 1 < (B : ℝ) := by linarith [Nat.lt_floor_add_one U]
  have hA_le_B : 2657 ≤ B := Nat.le_floor (by norm_num; linarith)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hUk1_pos : 0 < U ^ (k + 1) := pow_pos hU_pos (k + 1)
  have hsplit_sum : ∑ p ∈ (Finset.Icc (2 : ℕ) B).filter Nat.Prime, (p : ℝ) ^ k =
      (∑ p ∈ (Finset.Icc (2 : ℕ) 2657).filter Nat.Prime, (p : ℝ) ^ k) +
      (∑ p ∈ (Finset.Ioc 2657 B).filter Nat.Prime, (p : ℝ) ^ k) := by
    have hun : Finset.Icc (2 : ℕ) B = Finset.Icc (2 : ℕ) 2657 ∪ Finset.Ioc 2657 B := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint ((Finset.Icc (2 : ℕ) 2657).filter Nat.Prime) ((Finset.Ioc 2657 B).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      omega
    rw [hun, Finset.filter_union, Finset.sum_union hdisj]
  have hrh := prime_sum_inc_rh H (A := 2657) (B := B) le_rfl hA_le_B
    (fun u : ℝ => u ^ k) (fun u : ℝ => (k : ℝ) * u ^ (k - 1))
    (fun u hu => pow_nonneg (by linarith [hu.1]) k)
    (fun u hu => mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (by linarith [hu.1]) (k - 1)))
    (continuous_const.mul (continuous_pow (k - 1))).continuousOn
    (fun u _ => hasDerivAt_pow k u)
  rw [integral_sqrt_mul_pow k hk1 (by norm_num) (by exact_mod_cast hA_le_B)] at hrh
  have hint_BU : IntervalIntegrable (fun u : ℝ => u ^ k / Real.log u) volume (B : ℝ) U := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hB_le_U]
    exact (continuous_pow k).continuousOn.div
      (Real.continuousOn_log.mono fun u hu => show u ≠ 0 by linarith [hu.1])
      fun u hu => (Real.log_pos (by linarith [hu.1])).ne'
  have hint_AB : IntervalIntegrable (fun u : ℝ => u ^ k / Real.log u) volume (2657 : ℝ) (B : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by exact_mod_cast hA_le_B)]
    exact (continuous_pow k).continuousOn.div
      (Real.continuousOn_log.mono fun u hu => show u ≠ 0 by linarith [hu.1])
      fun u hu => (Real.log_pos (by linarith [hu.1])).ne'
  have hint_split := intervalIntegral.integral_add_adjacent_intervals hint_AB hint_BU
  have hBU_nn : 0 ≤ ∫ u in (B : ℝ)..U, u ^ k / Real.log u :=
    intervalIntegral.integral_nonneg hB_le_U fun u hu =>
      div_nonneg (pow_nonneg (by linarith [hu.1]) k) (Real.log_nonneg (by linarith [hu.1]))
  have hlog2657_gt7 : (7 : ℝ) < Real.log (2657 : ℝ) := by
    have h1 : Real.exp 7 < 2657 := by
      have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
      have hp := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by omega : 7 ≠ 0)
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h1
  have hBU_le : ∫ u in (B : ℝ)..U, u ^ k / Real.log u ≤ U ^ k / 7 := by
    have h1 := intervalIntegral.integral_mono_on hB_le_U hint_BU
      (intervalIntegrable_const (μ := volume) (c := U ^ k / 7)) fun u hu => by
        have hlu : 7 ≤ Real.log u :=
          hlog2657_gt7.le.trans (Real.log_le_log (by norm_num) (by linarith [hu.1, (show (2657 : ℝ) ≤ (B : ℝ) by exact_mod_cast hA_le_B)]))
        exact div_le_div₀ (pow_nonneg hU_pos.le k) (pow_le_pow_left₀ (by linarith [hu.1]) hu.2 k) (by norm_num) hlu
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hdiff_le : U - (B : ℝ) ≤ 1 := by linarith
    exact h1.trans ((mul_le_mul_of_nonneg_right hdiff_le (div_nonneg (pow_nonneg hU_pos.le k) (by norm_num))).trans_eq (one_mul _))
  have hsmall_nn : 0 ≤ ∑ p ∈ (Finset.Icc (2 : ℕ) 2657).filter Nat.Prime, (p : ℝ) ^ k :=
    Finset.sum_nonneg fun p _ => pow_nonneg (Nat.cast_nonneg p) k
  have hsmall_le : (∑ p ∈ (Finset.Icc (2 : ℕ) 2657).filter Nat.Prime, (p : ℝ) ^ k) + asympPrim k 2657 ≤
      2 * (Real.exp 8) ^ (k + 1) := by
    have hLA : (7 : ℝ) ≤ Real.log (2657 : ℝ) := hlog2657_gt7.le
    have hLA2 : (49 : ℝ) ≤ (Real.log (2657 : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7) hLA 2; norm_num at this; exact this
    have hLA3 : (343 : ℝ) ≤ (Real.log (2657 : ℝ)) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7) hLA 3; norm_num at this; exact this
    have hLA4 : (2401 : ℝ) ≤ (Real.log (2657 : ℝ)) ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7) hLA 4; norm_num at this; exact this
    rcases hk with rfl | rfl
    · have hs : ∑ p ∈ (Finset.Icc (2 : ℕ) 2657).filter Nat.Prime, (p : ℝ) ^ 1 ≤ 1767000 := by
        simpa only [pow_one] using small_primes_pow1_le
      have hasymp : asympPrim 1 2657 ≤ 1000000 := by
        unfold asympPrim; dsimp only
        have h1 : 1 / Real.log (2657 : ℝ) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) hLA
        have h2 : 1 / (((1 : ℕ) + 1 : ℝ) * (Real.log (2657 : ℝ)) ^ 2) ≤ 1 / (2 * 49) :=
          one_div_le_one_div_of_le (by norm_num) (by norm_num; linarith only [hLA2])
        have h3 : 2 / (((1 : ℕ) + 1 : ℝ) ^ 2 * (Real.log (2657 : ℝ)) ^ 3) ≤ 2 / (4 * 343) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by norm_num; linarith only [hLA3])
        have h4 : 6 / (((1 : ℕ) + 1 : ℝ) ^ 3 * (Real.log (2657 : ℝ)) ^ 4) ≤ 6 / (8 * 2401) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by norm_num; linarith only [hLA4])
        have hsum : 1 / Real.log (2657 : ℝ) + 1 / (((1 : ℕ) + 1 : ℝ) * (Real.log (2657 : ℝ)) ^ 2) +
            2 / (((1 : ℕ) + 1 : ℝ) ^ 2 * (Real.log (2657 : ℝ)) ^ 3) +
            6 / (((1 : ℕ) + 1 : ℝ) ^ 3 * (Real.log (2657 : ℝ)) ^ 4) ≤ 1 / 5 := by linarith only [h1, h2, h3, h4]
        have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ (2657 : ℝ) ^ (1 + 1) / ((1 : ℕ) + 1 : ℝ) by norm_num)
        refine hmul.trans (by norm_num)
      have hsq : (2980 : ℝ) ^ 2 < (Real.exp 8) ^ 2 := pow_lt_pow_left₀ he8.1 (by norm_num) (by omega)
      norm_num at hs hsq ⊢; linarith only [hs, hasymp, hsq]
    · have hs : ∑ p ∈ (Finset.Icc (2 : ℕ) 2657).filter Nat.Prime, (p : ℝ) ^ 2 ≤ 3130000000 :=
        small_primes_pow2_le
      have hasymp : asympPrim 2 2657 ≤ 1500000000 := by
        unfold asympPrim; dsimp only
        have h1 : 1 / Real.log (2657 : ℝ) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) hLA
        have h2 : 1 / (((2 : ℕ) + 1 : ℝ) * (Real.log (2657 : ℝ)) ^ 2) ≤ 1 / (3 * 49) :=
          one_div_le_one_div_of_le (by norm_num) (by norm_num; linarith only [hLA2])
        have h3 : 2 / (((2 : ℕ) + 1 : ℝ) ^ 2 * (Real.log (2657 : ℝ)) ^ 3) ≤ 2 / (9 * 343) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by norm_num; linarith only [hLA3])
        have h4 : 6 / (((2 : ℕ) + 1 : ℝ) ^ 3 * (Real.log (2657 : ℝ)) ^ 4) ≤ 6 / (27 * 2401) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by norm_num; linarith only [hLA4])
        have hsum : 1 / Real.log (2657 : ℝ) + 1 / (((2 : ℕ) + 1 : ℝ) * (Real.log (2657 : ℝ)) ^ 2) +
            2 / (((2 : ℕ) + 1 : ℝ) ^ 2 * (Real.log (2657 : ℝ)) ^ 3) +
            6 / (((2 : ℕ) + 1 : ℝ) ^ 3 * (Real.log (2657 : ℝ)) ^ 4) ≤ 1 / 5 := by linarith only [h1, h2, h3, h4]
        have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ (2657 : ℝ) ^ (2 + 1) / ((2 : ℕ) + 1 : ℝ) by norm_num)
        refine hmul.trans (by norm_num)
      have hcube : (2980 : ℝ) ^ 3 < (Real.exp 8) ^ 3 := pow_lt_pow_left₀ he8.1 (by norm_num) (by omega)
      norm_num at hcube ⊢; linarith only [hs, hasymp, hcube]
  have hasymp_nn : 0 ≤ asympPrim k 2657 := by
    unfold asympPrim; dsimp only
    have hL : 0 < Real.log (2657 : ℝ) := by linarith
    have hm : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    positivity
  have hexp_k : (Real.exp 8) ^ (k + 1) / U ^ (k + 1) = Real.exp (-((k + 1 : ℕ) : ℝ) * (t - 8)) := by
    rw [← Real.exp_nat_mul, show U = Real.exp t from (Real.exp_log hU_pos).symm,
      ← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1; push_cast; ring
  have hexp_half : Real.sqrt U / U = Real.exp (-(1 / 2 : ℝ) * t) := by
    rw [show U = Real.exp t from (Real.exp_log hU_pos).symm, Real.sqrt_eq_rpow,
      ← Real.exp_mul, ← Real.exp_sub]
    congr 1; ring
  have h8pi_gt : (2513 / 100 : ℝ) < 8 * Real.pi := by linarith [Real.pi_gt_d4]
  have hrh_err_div :
      (((B : ℝ) ^ k - (2657 : ℝ) ^ k) / Real.log (2657 : ℝ) + U ^ k / 7 +
        (Real.log (B : ℝ) / (8 * Real.pi)) *
          (Real.sqrt (B : ℝ) * (B : ℝ) ^ k + Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k +
            (2 * (k : ℝ) / (2 * (k : ℝ) + 1)) *
              (Real.sqrt (B : ℝ) * (B : ℝ) ^ k - Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k))) / U ^ (k + 1) ≤
      (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * t / 25 * Real.exp (-(1 / 2 : ℝ) * t) := by
    have hlogB_le : Real.log (B : ℝ) ≤ t := Real.log_le_log hB_pos hB_le_U
    have hBk_le : (B : ℝ) ^ k ≤ U ^ k := pow_le_pow_left₀ hB_pos.le hB_le_U k
    have hsB_le : Real.sqrt (B : ℝ) ≤ Real.sqrt U := Real.sqrt_le_sqrt hB_le_U
    have hsBk_le : Real.sqrt (B : ℝ) * (B : ℝ) ^ k ≤ Real.sqrt U * U ^ k :=
      mul_le_mul hsB_le hBk_le (pow_nonneg hB_pos.le k) (Real.sqrt_nonneg U)
    have hc_le : 1 - 2 * (k : ℝ) / (2 * (k : ℝ) + 1) = 1 / (2 * (k : ℝ) + 1) := by
      field_simp [show 2 * (k : ℝ) + 1 ≠ 0 by positivity]; ring
    have h2657_le : Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k ≤ (1 / 1000 : ℝ) * (Real.sqrt U * U ^ k) := by
      have h1 : (2657 : ℝ) ≤ (1 / 1000 : ℝ) * U := by linarith
      have h2 : Real.sqrt (2657 : ℝ) ≤ Real.sqrt U := Real.sqrt_le_sqrt (by linarith)
      have h3 : (2657 : ℝ) ^ k ≤ (1 / 1000 : ℝ) * U ^ k := by
        rcases hk with rfl | rfl
        · simpa using h1
        · have hp2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2657) h1 2
          rw [mul_pow] at hp2
          have h1000 : (1 / 1000 : ℝ) ^ 2 ≤ 1 / 1000 := by norm_num
          exact hp2.trans (mul_le_mul_of_nonneg_right h1000 (sq_nonneg U))
      exact (mul_le_mul h2 h3 (pow_nonneg (by norm_num) k) (Real.sqrt_nonneg U)).trans_eq (by ring)
    have hmain_rh :
        Real.sqrt (B : ℝ) * (B : ℝ) ^ k + Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k +
          (2 * (k : ℝ) / (2 * (k : ℝ) + 1)) *
            (Real.sqrt (B : ℝ) * (B : ℝ) ^ k - Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k) ≤
        (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 1000) * (Real.sqrt U * U ^ k) := by
      have hrearr : Real.sqrt (B : ℝ) * (B : ℝ) ^ k + Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k +
          (2 * (k : ℝ) / (2 * (k : ℝ) + 1)) *
            (Real.sqrt (B : ℝ) * (B : ℝ) ^ k - Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k) =
          (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * (Real.sqrt (B : ℝ) * (B : ℝ) ^ k) +
          (1 / (2 * (k : ℝ) + 1)) * (Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k) := by
        rw [← hc_le]; ring
      rw [hrearr]
      have hfrac_le1 : 1 / (2 * (k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith)
      have h1 := mul_le_mul_of_nonneg_left hsBk_le (show 0 ≤ 1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) by positivity)
      have h2 := mul_le_mul hfrac_le1 h2657_le (by positivity) (by norm_num)
      linarith
    have hdisc : ((B : ℝ) ^ k - (2657 : ℝ) ^ k) / Real.log (2657 : ℝ) + U ^ k / 7 ≤ (2 / 7 : ℝ) * U ^ k := by
      have h1 : ((B : ℝ) ^ k - (2657 : ℝ) ^ k) / Real.log (2657 : ℝ) ≤ U ^ k / 7 :=
        div_le_div₀ (pow_nonneg hU_pos.le k) (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2657) k])
          (by norm_num) hlog2657_gt7.le
      linarith
    have hUk_div : U ^ k / U ^ (k + 1) = U⁻¹ := by
      rw [pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero k hU_pos.ne'), one_div]
    have hsUk_div : (Real.sqrt U * U ^ k) / U ^ (k + 1) = Real.exp (-(1 / 2 : ℝ) * t) := by
      rw [mul_div_assoc, hUk_div, ← div_eq_mul_inv, hexp_half]
    have hUinv_le : U⁻¹ ≤ (1 / 2980 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t) := by
      rw [← hexp_half, show U⁻¹ = (1 / Real.sqrt U) * (Real.sqrt U / U) by
        field_simp [hU_pos.ne', (Real.sqrt_pos.mpr hU_pos).ne']]
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.sqrt_nonneg U) hU_pos.le)
      refine one_div_le_one_div_of_le (by norm_num) (Real.le_sqrt_of_sq_le ?_)
      have h2980 : (2980 : ℝ) ^ 2 ≤ 8880400 := by norm_num
      linarith only [h2980, he16_gt, hU_ge_e16]
    have htot_num :
        ((B : ℝ) ^ k - (2657 : ℝ) ^ k) / Real.log (2657 : ℝ) + U ^ k / 7 +
        (Real.log (B : ℝ) / (8 * Real.pi)) *
          (Real.sqrt (B : ℝ) * (B : ℝ) ^ k + Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k +
            (2 * (k : ℝ) / (2 * (k : ℝ) + 1)) *
              (Real.sqrt (B : ℝ) * (B : ℝ) ^ k - Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k)) ≤
        (2 / 7 : ℝ) * U ^ k +
        (t / (2513 / 100 : ℝ)) * ((1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 1000) * (Real.sqrt U * U ^ k)) := by
      have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_natCast_nonneg B
      have hdiv_le : Real.log (B : ℝ) / (8 * Real.pi) ≤ t / (2513 / 100 : ℝ) :=
        div_le_div₀ (by linarith) hlogB_le (by norm_num) h8pi_gt.le
      have hmul := mul_le_mul hdiv_le hmain_rh
        (by
          have h1 : 0 ≤ (2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * (Real.sqrt (B : ℝ) * (B : ℝ) ^ k - Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr (mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hA_le_B))
              (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hA_le_B) k) (by positivity) (Real.sqrt_nonneg _)))
          positivity)
        (by positivity)
      linarith
    have hdiv := div_le_div_of_nonneg_right htot_num hUk1_pos.le
    conv_rhs at hdiv => rw [add_div, mul_div_assoc, hUk_div, mul_div_assoc, mul_div_assoc, hsUk_div]
    refine hdiv.trans ?_
    have hexp_nn : 0 ≤ Real.exp (-(1 / 2 : ℝ) * t) := (Real.exp_pos _).le
    have h27 : (2 / 7 : ℝ) * U⁻¹ ≤ (1 / 10000 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t) := by
      have hm := mul_le_mul_of_nonneg_left hUinv_le (by norm_num : (0 : ℝ) ≤ 2 / 7)
      have hc : (2 / 7 : ℝ) * (1 / 2980 : ℝ) ≤ 1 / 10000 := by norm_num
      exact hm.trans ((mul_le_mul_of_nonneg_right hc hexp_nn).trans_eq' (by ring))
    have hcoeff : (1 / 10000 : ℝ) + (t / (2513 / 100 : ℝ)) * (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 1000) ≤
        (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * t / 25 := by
      rcases hk with rfl | rfl <;> norm_num <;> linarith only [hU16]
    have hfin := mul_le_mul_of_nonneg_right hcoeff hexp_nn
    linarith only [h27, hfin]
  have hint_bds := integral_pow_div_log_bounds k hk1 (A := 2657) le_rfl (by linarith) hU16
  have hrh_abs := abs_le.mp hrh
  have hS_lo : common + 6 / d ^ 4 - err ≤ S := by
    have h1 : (∫ u in (2657 : ℝ)..U, u ^ k / Real.log u) -
        (((B : ℝ) ^ k - (2657 : ℝ) ^ k) / Real.log (2657 : ℝ) + U ^ k / 7 +
          (Real.log (B : ℝ) / (8 * Real.pi)) *
            (Real.sqrt (B : ℝ) * (B : ℝ) ^ k + Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k +
              (2 * (k : ℝ) / (2 * (k : ℝ) + 1)) *
                (Real.sqrt (B : ℝ) * (B : ℝ) ^ k - Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k))) ≤
        ∑ p ∈ (Finset.Icc (2 : ℕ) B).filter Nat.Prime, (p : ℝ) ^ k := by
      rw [hsplit_sum]; linarith [hrh_abs.1, hint_split, hBU_le, hsmall_nn]
    have hdiv := div_le_div_of_nonneg_right h1 hUk1_pos.le
    rw [sub_div] at hdiv
    have hasymp_div : asympPrim k 2657 / U ^ (k + 1) ≤ 2 * Real.exp (-((k + 1 : ℕ) : ℝ) * (t - 8)) := by
      rw [← hexp_k]
      exact (div_le_div_of_nonneg_right (by linarith only [hsmall_le, hsmall_nn] :
        asympPrim k 2657 ≤ 2 * (Real.exp 8) ^ (k + 1)) hUk1_pos.le).trans_eq (mul_div_assoc _ _ _)
    dsimp only [S, err]
    linarith [hint_bds.1, hdiv, hrh_err_div, hasymp_div]
  have hS_hi : S ≤ common + 8 / d ^ 4 + err := by
    have h1 : ∑ p ∈ (Finset.Icc (2 : ℕ) B).filter Nat.Prime, (p : ℝ) ^ k ≤
        (∫ u in (2657 : ℝ)..U, u ^ k / Real.log u) +
        (∑ p ∈ (Finset.Icc (2 : ℕ) 2657).filter Nat.Prime, (p : ℝ) ^ k) +
        (((B : ℝ) ^ k - (2657 : ℝ) ^ k) / Real.log (2657 : ℝ) + U ^ k / 7 +
          (Real.log (B : ℝ) / (8 * Real.pi)) *
            (Real.sqrt (B : ℝ) * (B : ℝ) ^ k + Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k +
              (2 * (k : ℝ) / (2 * (k : ℝ) + 1)) *
                (Real.sqrt (B : ℝ) * (B : ℝ) ^ k - Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k))) := by
      rw [hsplit_sum]; linarith [hrh_abs.2, hint_split, hBU_nn, pow_nonneg hU_pos.le k]
    have hdiv := div_le_div_of_nonneg_right h1 hUk1_pos.le
    rw [add_div, add_div] at hdiv
    have hsm_div : (∑ p ∈ (Finset.Icc (2 : ℕ) 2657).filter Nat.Prime, (p : ℝ) ^ k) / U ^ (k + 1) ≤
        2 * Real.exp (-((k + 1 : ℕ) : ℝ) * (t - 8)) := by
      rw [← hexp_k]
      exact (div_le_div_of_nonneg_right (by linarith only [hsmall_le, hasymp_nn]) hUk1_pos.le).trans_eq (mul_div_assoc _ _ _)
    dsimp only [S, err]
    linarith [hint_bds.2, hdiv, hrh_err_div, hsm_div]
  exact ⟨hS_lo, hS_hi⟩
theorem prime_pow_log_sum_bounds (H : ChenMidRange.GRH) (k : ℕ) (hk : k = 1 ∨ k = 2)
    {U : ℝ} (hU_pos : 0 < U) (hU16 : 16 ≤ Real.log U) :
    let t := Real.log U
    let main := (1 : ℝ) / ((k + 1 : ℕ) : ℝ)
    let err := (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) * t ^ 2 / 25 * Real.exp (-(1 / 2 : ℝ) * t) +
               2 * Real.exp (-((k + 1 : ℕ) : ℝ) * (t - 8))
    let S := (∑ p ∈ (Finset.Icc (2 : ℕ) ⌊U⌋₊).filter Nat.Prime, (p : ℝ) ^ k * Real.log (p : ℝ)) / U ^ (k + 1)
    main - err ≤ S ∧ S ≤ main + err := by
  intro t main err S
  have hk1 : 1 ≤ k := by omega
  have hU_ge_e16 : Real.exp 16 ≤ U := (Real.le_log_iff_exp_le hU_pos).mp hU16
  have he8 := exp_eight_bounds
  have he16_gt : (8880400 : ℝ) < Real.exp 16 := by
    have : Real.exp 16 = (Real.exp 8) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [he8.1]
  set B := ⌊U⌋₊
  have hB_le_U : (B : ℝ) ≤ U := Nat.floor_le hU_pos.le
  have hU_sub1_lt_B : U - 1 < (B : ℝ) := by linarith [Nat.lt_floor_add_one U]
  have hA_le_B : 2657 ≤ B := Nat.le_floor (by norm_num; linarith)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hUk1_pos : 0 < U ^ (k + 1) := pow_pos hU_pos (k + 1)
  have hlog2657_gt7 : (7 : ℝ) < Real.log (2657 : ℝ) := by
    have h1 : Real.exp 7 < 2657 := by
      have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
      have hp := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by omega : 7 ≠ 0)
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h1
  have hlog2657_lt8 : Real.log (2657 : ℝ) < 8 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [he8.1])
  have hsplit_sum : ∑ p ∈ (Finset.Icc (2 : ℕ) B).filter Nat.Prime, (p : ℝ) ^ k * Real.log (p : ℝ) =
      (∑ p ∈ (Finset.Icc (2 : ℕ) 2657).filter Nat.Prime, (p : ℝ) ^ k * Real.log (p : ℝ)) +
      (∑ p ∈ (Finset.Ioc 2657 B).filter Nat.Prime, (p : ℝ) ^ k * Real.log (p : ℝ)) := by
    have hun : Finset.Icc (2 : ℕ) B = Finset.Icc (2 : ℕ) 2657 ∪ Finset.Ioc 2657 B := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint ((Finset.Icc (2 : ℕ) 2657).filter Nat.Prime) ((Finset.Ioc 2657 B).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      omega
    rw [hun, Finset.filter_union, Finset.sum_union hdisj]
  have hderiv_plog : ∀ u ∈ Set.Icc (2657 : ℝ) (B : ℝ),
      HasDerivAt (fun v : ℝ => v ^ k * Real.log v) ((k : ℝ) * u ^ (k - 1) * Real.log u + u ^ (k - 1)) u :=
    fun u hu => by
      have hu0 : 0 < u := by linarith [hu.1]
      have hd := (hasDerivAt_pow k u).mul (Real.hasDerivAt_log hu0.ne')
      refine hd.congr_deriv ?_
      have hpow : u ^ k * u⁻¹ = u ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        rw [mul_assoc, mul_inv_cancel₀ hu0.ne', mul_one]
      rw [hpow]
  have hcont_f' : ContinuousOn (fun u : ℝ => (k : ℝ) * u ^ (k - 1) * Real.log u + u ^ (k - 1))
      (Set.Icc (2657 : ℝ) (B : ℝ)) :=
    ((continuousOn_const.mul (continuous_pow (k - 1)).continuousOn).mul
      (Real.continuousOn_log.mono fun u hu => show u ≠ 0 by linarith [hu.1])).add (continuous_pow (k - 1)).continuousOn
  have hrh := prime_sum_inc_rh H (A := 2657) (B := B) le_rfl hA_le_B
    (fun u : ℝ => u ^ k * Real.log u) (fun u : ℝ => (k : ℝ) * u ^ (k - 1) * Real.log u + u ^ (k - 1))
    (fun u hu => mul_nonneg (pow_nonneg (by norm_num at hu; linarith [hu.1]) k) (Real.log_nonneg (by norm_num at hu; linarith [hu.1])))
    (fun u hu => add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (by norm_num at hu; linarith [hu.1]) (k - 1)))
      (Real.log_nonneg (by norm_num at hu; linarith [hu.1]))) (pow_nonneg (by norm_num at hu; linarith [hu.1]) (k - 1)))
    (by simpa using hcont_f') (by simpa using hderiv_plog)
  rw [integral_sqrt_mul_pow_log k hk1 (by norm_num) (by exact_mod_cast hA_le_B)] at hrh
  have hAB_R' : (2657 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hA_le_B
  have hmain_int : ∫ u in (2657 : ℝ)..(B : ℝ), u ^ k * Real.log u / Real.log u =
      ((B : ℝ) ^ (k + 1) - (2657 : ℝ) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) := by
    have hcongr : ∫ u in (2657 : ℝ)..(B : ℝ), u ^ k * Real.log u / Real.log u =
        ∫ u in (2657 : ℝ)..(B : ℝ), u ^ k := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hlu : Real.log u ≠ 0 := (Real.log_pos (by linarith [(Set.uIcc_of_le hAB_R' ▸ hu).1])).ne'
      exact mul_div_cancel_right₀ _ hlu
    rw [hcongr, integral_pow]
    push_cast; ring
  norm_num at hrh
  rw [hmain_int] at hrh
  have hUB_diff : U ^ (k + 1) - (B : ℝ) ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * U ^ k := by
    have hdiff1 : U - (B : ℝ) ≤ 1 := by linarith only [hU_sub1_lt_B]
    rcases hk with rfl | rfl
    · have hfac : U ^ 2 - (B : ℝ) ^ 2 = (U - (B : ℝ)) * (U + (B : ℝ)) := by ring
      have h1 : (U - (B : ℝ)) * (U + (B : ℝ)) ≤ 1 * (2 * U) :=
        mul_le_mul hdiff1 (by linarith only [hB_le_U]) (by linarith only [hU_pos, hB_pos]) zero_le_one
      norm_num; linarith only [hfac, h1]
    · have hfac : U ^ 3 - (B : ℝ) ^ 3 = (U - (B : ℝ)) * (U ^ 2 + U * (B : ℝ) + (B : ℝ) ^ 2) := by ring
      have hBU : U * (B : ℝ) ≤ U ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hB_le_U hU_pos.le
      have hB2 : (B : ℝ) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hB_pos.le hB_le_U 2
      have h1 : (U - (B : ℝ)) * (U ^ 2 + U * (B : ℝ) + (B : ℝ) ^ 2) ≤ 1 * (3 * U ^ 2) :=
        mul_le_mul hdiff1 (by linarith only [hBU, hB2])
          (by linarith only [sq_nonneg U, sq_nonneg (B : ℝ), mul_nonneg hU_pos.le hB_pos.le]) zero_le_one
      norm_num; linarith only [hfac, h1]
  have hUB_nn : 0 ≤ U ^ (k + 1) - (B : ℝ) ^ (k + 1) :=
    sub_nonneg.mpr (pow_le_pow_left₀ hB_pos.le hB_le_U (k + 1))
  have hsmall_nn : 0 ≤ ∑ p ∈ (Finset.Icc (2 : ℕ) 2657).filter Nat.Prime, (p : ℝ) ^ k * Real.log (p : ℝ) :=
    Finset.sum_nonneg fun p _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg p) k) (Real.log_natCast_nonneg p)
  have hsmall_le : (∑ p ∈ (Finset.Icc (2 : ℕ) 2657).filter Nat.Prime, (p : ℝ) ^ k * Real.log (p : ℝ)) +
      (2657 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ≤ 2 * (Real.exp 8) ^ (k + 1) := by
    have hlog_le : ∀ p ∈ (Finset.Icc (2 : ℕ) 2657).filter Nat.Prime, Real.log (p : ℝ) ≤ 8 := fun p hp => by
      have hp1 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
      have hp2 : (p : ℝ) ≤ 2657 := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      exact (Real.log_le_log hp1 hp2).trans hlog2657_lt8.le
    have hsum_le8 : ∑ p ∈ (Finset.Icc (2 : ℕ) 2657).filter Nat.Prime, (p : ℝ) ^ k * Real.log (p : ℝ) ≤
        8 * ∑ p ∈ (Finset.Icc (2 : ℕ) 2657).filter Nat.Prime, (p : ℝ) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
      exact (mul_le_mul_of_nonneg_left (hlog_le p hp) (pow_nonneg (Nat.cast_nonneg p) k)).trans_eq (mul_comm _ _)
    rcases hk with rfl | rfl
    · have hs : ∑ p ∈ (Finset.Icc (2 : ℕ) 2657).filter Nat.Prime, (p : ℝ) ^ 1 ≤ 1767000 := by
        simpa only [pow_one] using small_primes_pow1_le
      have hsq : (2980 : ℝ) ^ 2 < (Real.exp 8) ^ 2 := pow_lt_pow_left₀ he8.1 (by norm_num) (by omega)
      norm_num at hs hsum_le8 hsq ⊢; linarith only [hs, hsum_le8, hsq]
    · have hs : ∑ p ∈ (Finset.Icc (2 : ℕ) 2657).filter Nat.Prime, (p : ℝ) ^ 2 ≤ 3130000000 :=
        small_primes_pow2_le
      have hcube : (2980 : ℝ) ^ 3 < (Real.exp 8) ^ 3 := pow_lt_pow_left₀ he8.1 (by norm_num) (by omega)
      norm_num at hsum_le8 hcube ⊢; linarith only [hs, hsum_le8, hcube]
  have hexp_k : (Real.exp 8) ^ (k + 1) / U ^ (k + 1) = Real.exp (-((k + 1 : ℕ) : ℝ) * (t - 8)) := by
    rw [← Real.exp_nat_mul, show U = Real.exp t from (Real.exp_log hU_pos).symm,
      ← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1; push_cast; ring
  have hexp_half : Real.sqrt U / U = Real.exp (-(1 / 2 : ℝ) * t) := by
    rw [show U = Real.exp t from (Real.exp_log hU_pos).symm, Real.sqrt_eq_rpow,
      ← Real.exp_mul, ← Real.exp_sub]
    congr 1; ring
  have h8pi_gt : (2513 / 100 : ℝ) < 8 * Real.pi := by linarith [Real.pi_gt_d4]
  have hUk_div : U ^ k / U ^ (k + 1) = U⁻¹ := by
    rw [pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero k hU_pos.ne'), one_div]
  have hsUk_div : (Real.sqrt U * U ^ k) / U ^ (k + 1) = Real.exp (-(1 / 2 : ℝ) * t) := by
    rw [mul_div_assoc, hUk_div, ← div_eq_mul_inv, hexp_half]
  have hUinv_le : U⁻¹ ≤ (1 / 2980 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t) := by
    rw [← hexp_half, show U⁻¹ = (1 / Real.sqrt U) * (Real.sqrt U / U) by
      field_simp [hU_pos.ne', (Real.sqrt_pos.mpr hU_pos).ne']]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.sqrt_nonneg U) hU_pos.le)
    refine one_div_le_one_div_of_le (by norm_num) (Real.le_sqrt_of_sq_le ?_)
    have h2980 : (2980 : ℝ) ^ 2 ≤ 8880400 := by norm_num
    linarith only [h2980, he16_gt, hU_ge_e16]
  set rh_err := ((B : ℝ) ^ k * Real.log (B : ℝ) - (2657 : ℝ) ^ k * Real.log (2657 : ℝ)) / Real.log (2657 : ℝ) +
    (Real.log (B : ℝ) / (8 * Real.pi)) *
      (Real.sqrt (B : ℝ) * ((B : ℝ) ^ k * Real.log (B : ℝ)) +
       Real.sqrt (2657 : ℝ) * ((2657 : ℝ) ^ k * Real.log (2657 : ℝ)) +
       ((2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * (Real.sqrt (B : ℝ) * (B : ℝ) ^ k * Real.log (B : ℝ)) +
        (2 / (2 * (k : ℝ) + 1) ^ 2) * (Real.sqrt (B : ℝ) * (B : ℝ) ^ k) -
        ((2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * (Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k * Real.log (2657 : ℝ)) +
         (2 / (2 * (k : ℝ) + 1) ^ 2) * (Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k))))
  have hrh_err_le : (rh_err + U ^ k) / U ^ (k + 1) ≤
      (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) * t ^ 2 / 25 * Real.exp (-(1 / 2 : ℝ) * t) := by
    have hlogB_le : Real.log (B : ℝ) ≤ t := Real.log_le_log hB_pos hB_le_U
    have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_natCast_nonneg B
    have hBk_le : (B : ℝ) ^ k ≤ U ^ k := pow_le_pow_left₀ hB_pos.le hB_le_U k
    have hsBk_le : Real.sqrt (B : ℝ) * (B : ℝ) ^ k ≤ Real.sqrt U * U ^ k :=
      mul_le_mul (Real.sqrt_le_sqrt hB_le_U) hBk_le (pow_nonneg hB_pos.le k) (Real.sqrt_nonneg U)
    have h2657_le : Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k ≤ (1 / 1000 : ℝ) * (Real.sqrt U * U ^ k) := by
      have h1 : (2657 : ℝ) ≤ (1 / 1000 : ℝ) * U := by linarith
      have h2 : Real.sqrt (2657 : ℝ) ≤ Real.sqrt U := Real.sqrt_le_sqrt (by linarith)
      have h3 : (2657 : ℝ) ^ k ≤ (1 / 1000 : ℝ) * U ^ k := by
        rcases hk with rfl | rfl
        · simpa using h1
        · have hp2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2657) h1 2
          rw [mul_pow] at hp2
          have h1000 : (1 / 1000 : ℝ) ^ 2 ≤ 1 / 1000 := by norm_num
          exact hp2.trans (mul_le_mul_of_nonneg_right h1000 (sq_nonneg U))
      exact (mul_le_mul h2 h3 (pow_nonneg (by norm_num) k) (Real.sqrt_nonneg U)).trans_eq (by ring)
    have hdisc : ((B : ℝ) ^ k * Real.log (B : ℝ) - (2657 : ℝ) ^ k * Real.log (2657 : ℝ)) / Real.log (2657 : ℝ) ≤
        U ^ k * t / 7 := by
      have h1 : (B : ℝ) ^ k * Real.log (B : ℝ) ≤ U ^ k * t :=
        mul_le_mul hBk_le hlogB_le hlogB_nn (pow_nonneg hU_pos.le k)
      have h2 : 0 ≤ (2657 : ℝ) ^ k * Real.log (2657 : ℝ) := by positivity
      exact div_le_div₀ (by positivity) (by linarith) (by norm_num) hlog2657_gt7.le
    have hinner :
        Real.sqrt (B : ℝ) * ((B : ℝ) ^ k * Real.log (B : ℝ)) +
        Real.sqrt (2657 : ℝ) * ((2657 : ℝ) ^ k * Real.log (2657 : ℝ)) +
        ((2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * (Real.sqrt (B : ℝ) * (B : ℝ) ^ k * Real.log (B : ℝ)) +
         (2 / (2 * (k : ℝ) + 1) ^ 2) * (Real.sqrt (B : ℝ) * (B : ℝ) ^ k) -
         ((2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * (Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k * Real.log (2657 : ℝ)) +
          (2 / (2 * (k : ℝ) + 1) ^ 2) * (Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k))) ≤
        ((1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 1000) * t + 2 / (2 * (k : ℝ) + 1) ^ 2) *
          (Real.sqrt U * U ^ k) := by
      have hneg_nn : 0 ≤ (2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * (Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k * Real.log (2657 : ℝ)) +
          (2 / (2 * (k : ℝ) + 1) ^ 2) * (Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k) := by positivity
      have hsBk_log : Real.sqrt (B : ℝ) * (B : ℝ) ^ k * Real.log (B : ℝ) ≤ (Real.sqrt U * U ^ k) * t :=
        mul_le_mul hsBk_le hlogB_le hlogB_nn (by positivity)
      have h2657_log : Real.sqrt (2657 : ℝ) * ((2657 : ℝ) ^ k * Real.log (2657 : ℝ)) ≤
          (1 / 1000 : ℝ) * (Real.sqrt U * U ^ k) * t := by
        have hlt : Real.log (2657 : ℝ) ≤ t := by linarith
        have := mul_le_mul h2657_le hlt (by positivity) (by positivity)
        linarith
      have hc1 : 0 ≤ 1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) := by positivity
      have hc2 : 0 ≤ 2 / (2 * (k : ℝ) + 1) ^ 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_left hsBk_log hc1
      have h2 := mul_le_mul_of_nonneg_left hsBk_le hc2
      linarith
    have hdiv_le : Real.log (B : ℝ) / (8 * Real.pi) ≤ t / (2513 / 100 : ℝ) :=
      div_le_div₀ (by linarith) hlogB_le (by norm_num) h8pi_gt.le
    have hinner_nn : 0 ≤ Real.sqrt (B : ℝ) * ((B : ℝ) ^ k * Real.log (B : ℝ)) +
        Real.sqrt (2657 : ℝ) * ((2657 : ℝ) ^ k * Real.log (2657 : ℝ)) +
        ((2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * (Real.sqrt (B : ℝ) * (B : ℝ) ^ k * Real.log (B : ℝ)) +
         (2 / (2 * (k : ℝ) + 1) ^ 2) * (Real.sqrt (B : ℝ) * (B : ℝ) ^ k) -
         ((2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * (Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k * Real.log (2657 : ℝ)) +
          (2 / (2 * (k : ℝ) + 1) ^ 2) * (Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k))) := by
      have h1 : Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k * Real.log (2657 : ℝ) ≤
          Real.sqrt (B : ℝ) * (B : ℝ) ^ k * Real.log (B : ℝ) :=
        mul_le_mul (mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hA_le_B))
          (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hA_le_B) k) (by positivity) (Real.sqrt_nonneg _))
          (Real.log_le_log (by norm_num) (by exact_mod_cast hA_le_B)) (by positivity) (by positivity)
      have h2 : Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k ≤ Real.sqrt (B : ℝ) * (B : ℝ) ^ k :=
        mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hA_le_B))
          (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hA_le_B) k) (by positivity) (Real.sqrt_nonneg _)
      have hc1 : 0 ≤ 2 * (k : ℝ) / (2 * (k : ℝ) + 1) := by positivity
      have hc2 : 0 ≤ 2 / (2 * (k : ℝ) + 1) ^ 2 := by positivity
      have hd1 : 0 ≤ (2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * (Real.sqrt (B : ℝ) * (B : ℝ) ^ k * Real.log (B : ℝ) -
          Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k * Real.log (2657 : ℝ)) := mul_nonneg hc1 (sub_nonneg.mpr h1)
      have hd2 : 0 ≤ (2 / (2 * (k : ℝ) + 1) ^ 2) * (Real.sqrt (B : ℝ) * (B : ℝ) ^ k -
          Real.sqrt (2657 : ℝ) * (2657 : ℝ) ^ k) := mul_nonneg hc2 (sub_nonneg.mpr h2)
      have ha1 : 0 ≤ Real.sqrt (B : ℝ) * ((B : ℝ) ^ k * Real.log (B : ℝ)) :=
        mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (pow_nonneg hB_pos.le k) hlogB_nn)
      have ha2 : 0 ≤ Real.sqrt (2657 : ℝ) * ((2657 : ℝ) ^ k * Real.log (2657 : ℝ)) :=
        mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (pow_nonneg (by norm_num) k) (by linarith))
      linarith only [hd1, hd2, ha1, ha2]
    have hrh_bound : rh_err + U ^ k ≤
        (U ^ k * t / 7 + U ^ k) +
        (t / (2513 / 100 : ℝ)) *
          (((1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 1000) * t + 2 / (2 * (k : ℝ) + 1) ^ 2) *
            (Real.sqrt U * U ^ k)) := by
      have hm := mul_le_mul hdiv_le hinner hinner_nn (by positivity)
      dsimp only [rh_err]; linarith
    have hdiv := div_le_div_of_nonneg_right hrh_bound hUk1_pos.le
    conv_rhs at hdiv =>
      rw [add_div, add_div,
        show U ^ k * t / 7 / U ^ (k + 1) = (t / 7) * (U ^ k / U ^ (k + 1)) by ring,
        mul_div_assoc, mul_div_assoc, hUk_div, hsUk_div]
    refine hdiv.trans ?_
    have hexp_nn : 0 ≤ Real.exp (-(1 / 2 : ℝ) * t) := (Real.exp_pos _).le
    have hu1 : (t / 7) * U⁻¹ + U⁻¹ ≤ ((t / 7 + 1) / 2980) * Real.exp (-(1 / 2 : ℝ) * t) := by
      have : (t / 7) * U⁻¹ + U⁻¹ = (t / 7 + 1) * U⁻¹ := by ring
      rw [this]
      exact (mul_le_mul_of_nonneg_left hUinv_le (by linarith)).trans_eq (by ring)
    have hcoeff : (t / 7 + 1) / 2980 +
        (t / (2513 / 100 : ℝ)) * ((1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 1000) * t + 2 / (2 * (k : ℝ) + 1) ^ 2) ≤
        (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) * t ^ 2 / 25 := by
      rcases hk with rfl | rfl <;> norm_num <;> nlinarith only [hU16]
    have hfin := mul_le_mul_of_nonneg_right hcoeff hexp_nn
    linarith only [hu1, hfin]
  have hrh_abs := abs_le.mp hrh
  have hmain_eq : U ^ (k + 1) / ((k + 1 : ℕ) : ℝ) / U ^ (k + 1) = main := by
    dsimp [main]; field_simp [hUk1_pos.ne']
  have h2657_div : (2657 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) / U ^ (k + 1) ≤
      2 * Real.exp (-((k + 1 : ℕ) : ℝ) * (t - 8)) := by
    rw [← hexp_k]
    exact (div_le_div_of_nonneg_right (by linarith only [hsmall_le, hsmall_nn]) hUk1_pos.le).trans_eq (mul_div_assoc _ _ _)
  have hsm_div : (∑ p ∈ (Finset.Icc (2 : ℕ) 2657).filter Nat.Prime, (p : ℝ) ^ k * Real.log (p : ℝ)) / U ^ (k + 1) ≤
      2 * Real.exp (-((k + 1 : ℕ) : ℝ) * (t - 8)) := by
    rw [← hexp_k]
    have h2657_nn : (0 : ℝ) ≤ (2657 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by positivity
    exact (div_le_div_of_nonneg_right (by linarith only [hsmall_le, h2657_nn]) hUk1_pos.le).trans_eq (mul_div_assoc _ _ _)
  constructor
  · have hlo : U ^ (k + 1) / ((k + 1 : ℕ) : ℝ) - (2657 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) - (rh_err + U ^ k) ≤
        ∑ p ∈ (Finset.Icc (2 : ℕ) B).filter Nat.Prime, (p : ℝ) ^ k * Real.log (p : ℝ) := by
      have hdiv_UB : (U ^ (k + 1) - (B : ℝ) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) ≤ U ^ k := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
        linarith
      rw [hsplit_sum]
      have hsub1 : ((B : ℝ) ^ (k + 1) - (2657 : ℝ) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) =
          U ^ (k + 1) / ((k + 1 : ℕ) : ℝ) - (U ^ (k + 1) - (B : ℝ) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) -
          (2657 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by ring
      linarith [hrh_abs.1, hsub1, hdiv_UB, hsmall_nn]
    have hdiv := div_le_div_of_nonneg_right hlo hUk1_pos.le
    rw [sub_div, sub_div, hmain_eq] at hdiv
    dsimp only [S, err]; linarith
  · have hhi : ∑ p ∈ (Finset.Icc (2 : ℕ) B).filter Nat.Prime, (p : ℝ) ^ k * Real.log (p : ℝ) ≤
        U ^ (k + 1) / ((k + 1 : ℕ) : ℝ) +
        (∑ p ∈ (Finset.Icc (2 : ℕ) 2657).filter Nat.Prime, (p : ℝ) ^ k * Real.log (p : ℝ)) +
        (rh_err + U ^ k) := by
      rw [hsplit_sum]
      have hle_B : ((B : ℝ) ^ (k + 1) - (2657 : ℝ) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) ≤
          U ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2657) (k + 1)]
      linarith [hrh_abs.2, hle_B, pow_nonneg hU_pos.le k]
    have hdiv := div_le_div_of_nonneg_right hhi hUk1_pos.le
    rw [add_div, add_div, hmain_eq] at hdiv
    dsimp only [S, err]; linarith
theorem prime_recip_sum_rh (H : ChenMidRange.GRH) {A B : ℕ} (hA : 2657 ≤ A) (hAB : A ≤ B) :
    |(∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ))| ≤
      1 / ((A : ℝ) * Real.log (A : ℝ)) + Real.log (B : ℝ) / (5 * Real.sqrt (A : ℝ)) := by
  have hA1 : 1 ≤ A := by omega
  have hA2 : (2 : ℝ) < (A : ℝ) := by exact_mod_cast (show 2 < A by omega)
  have hAB_R : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  have hLA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
  have hLB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
  have hloglog_int : ∫ t in (A : ℝ)..(B : ℝ), 1 / (t * Real.log t) =
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by
    have hderiv : ∀ t ∈ Set.uIcc (A : ℝ) (B : ℝ),
        HasDerivAt (fun u : ℝ => Real.log (Real.log u)) (1 / (t * Real.log t)) t := fun t ht => by
      have ht2 : 2 < t := hA2.trans_le (Set.uIcc_of_le hAB_R ▸ ht).1
      have h1 := (Real.hasDerivAt_log (Real.log_pos (by linarith)).ne').comp t (Real.hasDerivAt_log (by linarith))
      refine h1.congr_deriv ?_; ring
    have hint : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t)) volume (A : ℝ) (B : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hAB_R]
      exact continuousOn_const.div (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht => show t ≠ 0 by linarith [ht.1]))
        fun t ht => mul_ne_zero (by linarith [ht.1]) (Real.log_pos (by linarith [ht.1])).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      Real.log_div hLB_pos.ne' hLA_pos.ne']
  rw [← hloglog_int]
  have hli_cont : ContinuousOn liN (Set.Icc (A : ℝ) (B : ℝ)) := liN_continuousOn hA2 hAB_R
  have hibp : ∫ t in (A : ℝ)..(B : ℝ), 1 / (t * Real.log t) =
      liN (B : ℝ) * ((1 : ℝ) / (B : ℝ)) - liN (A : ℝ) * ((1 : ℝ) / (A : ℝ)) +
        ∫ t in (A : ℝ)..(B : ℝ), liN t / t ^ 2 := by
    have hu'_int : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume (A : ℝ) (B : ℝ) :=
      intervalIntegrable_inv_log (by linarith) hAB_R
    have hv'_int : IntervalIntegrable (fun t : ℝ => -(1 / t ^ 2)) volume (A : ℝ) (B : ℝ) := by
      have hpos : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t ^ 2) volume (A : ℝ) (B : ℝ) :=
        ((continuousOn_const (c := (1 : ℝ))).div (continuous_pow 2).continuousOn fun t ht =>
          (pow_pos (show (0 : ℝ) < t by linarith [ht.1]) 2).ne').intervalIntegrable_of_Icc hAB_R
      exact hpos.neg
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := liN) (u' := fun t => 1 / Real.log t)
      (v := fun t => (1 : ℝ) / t) (v' := fun t => -(1 / t ^ 2))
      (fun t ht => liN_hasDerivAt (hA2.trans_le (Set.uIcc_of_le hAB_R ▸ ht).1))
      (fun t ht => by
        have ht0 : t ≠ 0 := by linarith [(Set.uIcc_of_le hAB_R ▸ ht).1]
        have hd := hasDerivAt_inv ht0
        simpa [one_div] using hd)
      hu'_int hv'_int
    have hl : ∫ t in (A : ℝ)..(B : ℝ), (1 / Real.log t) * ((1 : ℝ) / t) =
        ∫ t in (A : ℝ)..(B : ℝ), 1 / (t * Real.log t) :=
      intervalIntegral.integral_congr fun t _ => by ring
    have hr : ∫ t in (A : ℝ)..(B : ℝ), liN t * -(1 / t ^ 2) =
        -(∫ t in (A : ℝ)..(B : ℝ), liN t / t ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ => by ring
    linarith
  rw [sum_prime_Ioc_eq_abel hA1 hAB (fun u => (1 : ℝ) / u),
    abel_sum_Ioc hA1 hAB piN (fun u => (1 : ℝ) / u), hibp]
  set E : ℕ → ℝ := fun n => piN n - liN (n : ℝ)
  have hdecomp :
      (piN B * ((1 : ℝ) / (B : ℝ)) - piN A * ((1 : ℝ) / (A : ℝ)) -
        ∑ n ∈ Finset.Ico A B, piN n * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ))) -
      (liN (B : ℝ) * ((1 : ℝ) / (B : ℝ)) - liN (A : ℝ) * ((1 : ℝ) / (A : ℝ)) +
        ∫ t in (A : ℝ)..(B : ℝ), liN t / t ^ 2) =
      ((∑ n ∈ Finset.Ico A B, liN (n : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))) -
        ∫ t in (A : ℝ)..(B : ℝ), liN t / t ^ 2) +
      (E B / (B : ℝ) - E A / (A : ℝ) +
        ∑ n ∈ Finset.Ico A B, E n * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
    have hs : (∑ n ∈ Finset.Ico A B, piN n * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ))) =
        -(∑ n ∈ Finset.Ico A B, liN (n : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))) -
        ∑ n ∈ Finset.Ico A B, E n * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      rw [← neg_add', ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => by dsimp [E]; ring
    rw [hs]; dsimp only [E]; ring
  rw [hdecomp]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  ·
    have hsub_int : ∀ n ∈ Finset.Ico A B,
        IntervalIntegrable (fun t => liN t / t ^ 2) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := fun n hn => by
      have hn1 : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      have hn2 : ((n + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).2
      have hsub : Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Icc (A : ℝ) (B : ℝ) :=
        fun t ht => ⟨hn1.trans ht.1, ht.2.trans hn2⟩
      exact ((hli_cont.mono hsub).div (continuous_pow 2).continuousOn fun t ht =>
        (pow_pos (show (0 : ℝ) < t by linarith [hn1, ht.1]) 2).ne').intervalIntegrable_of_Icc (by push_cast; linarith)
    rw [← sum_intervalIntegral_Ico A B hAB (fun t => liN t / t ^ 2) hsub_int,
      ← abs_neg, neg_sub, ← Finset.sum_sub_distrib]
    have hinv_int : ∀ n : ℕ, 1 ≤ n →
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (1 : ℝ) / t ^ 2 = (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) :=
      fun n hn => by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hle_n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hderiv : ∀ t ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
            HasDerivAt (fun u : ℝ => -(1 / u)) (1 / t ^ 2) t := fun t ht => by
          have ht0 : t ≠ 0 := by linarith [(Set.uIcc_of_le hle_n ▸ ht).1]
          have hd : HasDerivAt (fun u : ℝ => -(u⁻¹)) (-(-(t ^ 2)⁻¹)) t := (hasDerivAt_inv ht0).neg
          simpa [one_div] using hd
        have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t ^ 2) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
          (continuousOn_const.div (continuous_pow 2).continuousOn fun t ht =>
            (pow_pos (show (0 : ℝ) < t by linarith [ht.1]) 2).ne').intervalIntegrable_of_Icc hle_n
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring
    have hstep : ∀ n ∈ Finset.Ico A B,
        0 ≤ (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), liN t / t ^ 2) -
            liN (n : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ∧
        (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), liN t / t ^ 2) -
            liN (n : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
          (1 / Real.log (A : ℝ)) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := fun n hn => by
      have hnA : A ≤ n := (Finset.mem_Ico.mp hn).1
      have hn1 : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnA
      have hn2 : ((n + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).2
      have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hsub : Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Icc (A : ℝ) (B : ℝ) :=
        fun t ht => ⟨hn1.trans ht.1, ht.2.trans hn2⟩
      have hi1 : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t ^ 2) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
        (continuousOn_const.div (continuous_pow 2).continuousOn fun t ht =>
          (pow_pos (show (0 : ℝ) < t by linarith [hn1, ht.1]) 2).ne').intervalIntegrable_of_Icc hle
      have hsub_eq : (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), liN t / t ^ 2) -
            liN (n : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) =
          ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (liN t - liN (n : ℝ)) * (1 / t ^ 2) := by
        rw [← hinv_int n (by omega), ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (hsub_int n hn) (hi1.const_mul _)]
        exact intervalIntegral.integral_congr fun t _ => by ring
      rw [hsub_eq]
      constructor
      · refine intervalIntegral.integral_nonneg hle fun t ht =>
          mul_nonneg (liN_sub_le (by linarith : (2 : ℝ) ≤ (n : ℝ)) ht.1).1 (by positivity)
      · have hint_lhs : IntervalIntegrable (fun t => (liN t - liN (n : ℝ)) * (1 / t ^ 2)) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
          ((hli_cont.mono hsub).sub continuousOn_const).mul
            (continuousOn_const.div (continuous_pow 2).continuousOn fun t ht =>
              (pow_pos (show (0 : ℝ) < t by linarith [hn1, ht.1]) 2).ne') |>.intervalIntegrable_of_Icc hle
        have hmono := intervalIntegral.integral_mono_on hle hint_lhs (hi1.const_mul _) fun t ht => by
          have hli := (liN_sub_le (by linarith : (2 : ℝ) ≤ (n : ℝ)) ht.1).2
          have htn : t - (n : ℝ) ≤ 1 := by push_cast at ht; linarith [ht.2]
          have hlogn : Real.log (A : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hA_pos hn1
          have h1 : (t - (n : ℝ)) / Real.log (n : ℝ) ≤ 1 / Real.log (A : ℝ) :=
            div_le_div₀ zero_le_one htn hLA_pos hlogn
          exact mul_le_mul_of_nonneg_right (hli.trans h1) (by positivity)
        rw [intervalIntegral.integral_const_mul, hinv_int n (by omega)] at hmono
        exact hmono
    rw [abs_of_nonneg (Finset.sum_nonneg fun n hn => (hstep n hn).1)]
    have hsum_le : (∑ n ∈ Finset.Ico A B,
        ((∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), liN t / t ^ 2) -
          liN (n : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)))) ≤
        (1 / Real.log (A : ℝ)) * ∑ n ∈ Finset.Ico A B, ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n hn => (hstep n hn).2
    have htele : (∑ n ∈ Finset.Ico A B, ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))) =
        (1 : ℝ) / (A : ℝ) - (1 : ℝ) / (B : ℝ) := by
      have h := sum_Ico_sub_telescope A B hAB (fun n => -(1 : ℝ) / (n : ℝ))
      have hrew : (∑ n ∈ Finset.Ico A B, ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))) =
          ∑ n ∈ Finset.Ico A B, (-(1 : ℝ) / ((n + 1 : ℕ) : ℝ) - -(1 : ℝ) / (n : ℝ)) :=
        Finset.sum_congr rfl fun n _ => by ring
      rw [hrew, h]; ring
    rw [htele] at hsum_le
    refine hsum_le.trans ?_
    have h1 : (1 : ℝ) / (A : ℝ) - (1 : ℝ) / (B : ℝ) ≤ 1 / (A : ℝ) := by
      linarith [show (0 : ℝ) ≤ 1 / (B : ℝ) by positivity]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  ·
    have hE_le : ∀ n : ℕ, A ≤ n → n ≤ B → |E n| ≤ (Real.log (B : ℝ) / (8 * Real.pi)) * Real.sqrt (n : ℝ) :=
      fun n hAn hnB => by
        have h1 := abs_piN_sub_liN_le H (hA.trans hAn)
        have hln : Real.log (n : ℝ) ≤ Real.log (B : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hnB)
        exact h1.trans ((div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hln (Real.sqrt_nonneg (n : ℝ))) (by positivity)).trans_eq (by ring))
    have htri : |E B / (B : ℝ) - E A / (A : ℝ) +
          ∑ n ∈ Finset.Ico A B, E n * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))| ≤
        |E B| / (B : ℝ) + |E A| / (A : ℝ) +
          ∑ n ∈ Finset.Ico A B, |E n| * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      have h1 : |E B / (B : ℝ) - E A / (A : ℝ) +
            ∑ n ∈ Finset.Ico A B, E n * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))| ≤
          (|E B / (B : ℝ)| + |E A / (A : ℝ)|) +
            ∑ n ∈ Finset.Ico A B, |E n * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (Finset.abs_sum_le_sum_abs _ _))
      rw [abs_div, abs_of_pos hB_pos, abs_div, abs_of_pos hA_pos] at h1
      refine h1.trans_eq ?_; congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by have := (Finset.mem_Ico.mp hn).1; omega)
      have hdiff_nn : 0 ≤ (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hn_pos (by push_cast; linarith))
      rw [abs_mul, abs_of_nonneg hdiff_nn]
    refine htri.trans ?_
    have hstep_sqrt : ∀ n : ℕ, 1 ≤ n →
        Real.sqrt (n : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
          3 * (1 / Real.sqrt (n : ℝ) - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) := fun n hn => by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hsn1 : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn1_pos
      have hmul_id : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
          (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
        have h1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) + 1 := by
          rw [Real.sq_sqrt hn1_pos.le]; push_cast; rfl
        have h2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        have hd : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
            (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) =
            Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (n : ℝ) ^ 2 := by ring
        linarith only [hd, h1, h2]
      have hsum_le : Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) ≤ 3 * Real.sqrt (n : ℝ) := by
        have h1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          rw [mul_pow, Real.sq_sqrt hn_pos.le]
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          push_cast; linarith only [this]
        linarith only [h1]
      have hdiff_ge : 1 / (3 * Real.sqrt (n : ℝ)) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hdiff_nn : 0 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ) :=
          sub_nonneg.mpr (Real.sqrt_le_sqrt (by push_cast; linarith : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)))
        have hm := mul_le_mul_of_nonneg_left hsum_le hdiff_nn
        linarith only [hmul_id, hm]
      have hlhs : Real.sqrt (n : ℝ) * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) =
          1 / (Real.sqrt (n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        field_simp [hn_pos.ne', hn1_pos.ne', hsn.ne']
        have h1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
        rw [h1, mul_one, Real.sq_sqrt hn_pos.le]
      have hrhs : 3 * (1 / Real.sqrt (n : ℝ) - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) =
          3 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
        field_simp [hsn.ne', hsn1.ne']
      rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3ge : 1 ≤ 3 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by
        have := (div_le_iff₀ (by positivity)).mp hdiff_ge; linarith only [this]
      have hprod_le : Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        calc Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)
            ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by push_cast; linarith)) hsn1.le
          _ = ((n + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hn1_pos.le
      calc 1 * (Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ))
          ≤ 1 * ((n + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hprod_le zero_le_one
        _ ≤ (3 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ)) *
              ((n + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right h3ge hn1_pos.le
        _ = 3 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by ring
    have hsum_le : (∑ n ∈ Finset.Ico A B, |E n| * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))) ≤
        (Real.log (B : ℝ) / (8 * Real.pi)) * (3 / Real.sqrt (A : ℝ)) := by
      have h1 : (∑ n ∈ Finset.Ico A B, |E n| * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))) ≤
          (Real.log (B : ℝ) / (8 * Real.pi)) *
            ∑ n ∈ Finset.Ico A B, 3 * (1 / Real.sqrt (n : ℝ) - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn => ?_
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by have := (Finset.mem_Ico.mp hn).1; omega)
        have hdiff_nn : 0 ≤ (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) :=
          sub_nonneg.mpr (one_div_le_one_div_of_le hn_pos (by push_cast; linarith))
        have he := mul_le_mul_of_nonneg_right
          (hE_le n (Finset.mem_Ico.mp hn).1 (by have := (Finset.mem_Ico.mp hn).2; omega)) hdiff_nn
        have hs := mul_le_mul_of_nonneg_left (hstep_sqrt n (by have := (Finset.mem_Ico.mp hn).1; omega))
          (div_nonneg hLB_pos.le (by positivity : (0 : ℝ) ≤ 8 * Real.pi))
        linarith
      have htele : (∑ n ∈ Finset.Ico A B, 3 * (1 / Real.sqrt (n : ℝ) - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ))) =
          3 * (1 / Real.sqrt (A : ℝ) - 1 / Real.sqrt (B : ℝ)) := by
        rw [← Finset.mul_sum]; congr 1
        have h := sum_Ico_sub_telescope A B hAB (fun n => -(1 : ℝ) / Real.sqrt (n : ℝ))
        have hrew : (∑ n ∈ Finset.Ico A B, (1 / Real.sqrt (n : ℝ) - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ))) =
            ∑ n ∈ Finset.Ico A B, (-(1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) - -(1 : ℝ) / Real.sqrt (n : ℝ)) :=
          Finset.sum_congr rfl fun n _ => by ring
        rw [hrew, h]; ring
      rw [htele] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have : 0 ≤ 1 / Real.sqrt (B : ℝ) := by positivity
      linarith [show 3 * (1 / Real.sqrt (A : ℝ)) = 3 / Real.sqrt (A : ℝ) by ring]
    have hEB : |E B| / (B : ℝ) ≤ (Real.log (B : ℝ) / (8 * Real.pi)) * (1 / Real.sqrt (A : ℝ)) := by
      have h1 := div_le_div_of_nonneg_right (hE_le B hAB le_rfl) hB_pos.le
      have h2 : Real.sqrt (B : ℝ) / (B : ℝ) = 1 / Real.sqrt (B : ℝ) := by
        have hsq : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) := Real.mul_self_sqrt hB_pos.le
        field_simp [hB_pos.ne', (Real.sqrt_pos.mpr hB_pos).ne']; linarith
      have h3 : 1 / Real.sqrt (B : ℝ) ≤ 1 / Real.sqrt (A : ℝ) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr hA_pos) (Real.sqrt_le_sqrt hAB_R)
      calc
        |E B| / (B : ℝ) ≤ (Real.log (B : ℝ) / (8 * Real.pi)) * (Real.sqrt (B : ℝ) / (B : ℝ)) := by
          linarith [show (Real.log (B : ℝ) / (8 * Real.pi)) * Real.sqrt (B : ℝ) / (B : ℝ) =
            (Real.log (B : ℝ) / (8 * Real.pi)) * (Real.sqrt (B : ℝ) / (B : ℝ)) by ring]
        _ = (Real.log (B : ℝ) / (8 * Real.pi)) * (1 / Real.sqrt (B : ℝ)) := by rw [h2]
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    have hEA : |E A| / (A : ℝ) ≤ (Real.log (B : ℝ) / (8 * Real.pi)) * (1 / Real.sqrt (A : ℝ)) := by
      have h1 := div_le_div_of_nonneg_right (hE_le A le_rfl hAB) hA_pos.le
      have h2 : Real.sqrt (A : ℝ) / (A : ℝ) = 1 / Real.sqrt (A : ℝ) := by
        have hsq : Real.sqrt (A : ℝ) * Real.sqrt (A : ℝ) = (A : ℝ) := Real.mul_self_sqrt hA_pos.le
        field_simp [hA_pos.ne', (Real.sqrt_pos.mpr hA_pos).ne']; linarith
      calc
        |E A| / (A : ℝ) ≤ (Real.log (B : ℝ) / (8 * Real.pi)) * (Real.sqrt (A : ℝ) / (A : ℝ)) := by
          linarith [show (Real.log (B : ℝ) / (8 * Real.pi)) * Real.sqrt (A : ℝ) / (A : ℝ) =
            (Real.log (B : ℝ) / (8 * Real.pi)) * (Real.sqrt (A : ℝ) / (A : ℝ)) by ring]
        _ = _ := by rw [h2]
    have h8pi_gt : (25 : ℝ) < 8 * Real.pi := by linarith [Real.pi_gt_d4]
    have hcomb : |E B| / (B : ℝ) + |E A| / (A : ℝ) +
        ∑ n ∈ Finset.Ico A B, |E n| * ((1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
        (Real.log (B : ℝ) / (8 * Real.pi)) * (5 / Real.sqrt (A : ℝ)) := by
      have h135 : (Real.log (B : ℝ) / (8 * Real.pi)) * (1 / Real.sqrt (A : ℝ)) +
          (Real.log (B : ℝ) / (8 * Real.pi)) * (1 / Real.sqrt (A : ℝ)) +
          (Real.log (B : ℝ) / (8 * Real.pi)) * (3 / Real.sqrt (A : ℝ)) =
          (Real.log (B : ℝ) / (8 * Real.pi)) * (5 / Real.sqrt (A : ℝ)) := by ring
      linarith only [hEB, hEA, hsum_le, h135]
    refine hcomb.trans ?_
    have hrew : (Real.log (B : ℝ) / (8 * Real.pi)) * (5 / Real.sqrt (A : ℝ)) =
        (Real.log (B : ℝ) / Real.sqrt (A : ℝ)) * (5 / (8 * Real.pi)) := by ring
    have hrhs : Real.log (B : ℝ) / (5 * Real.sqrt (A : ℝ)) =
        (Real.log (B : ℝ) / Real.sqrt (A : ℝ)) * (1 / 5 : ℝ) := by ring
    rw [hrew, hrhs]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
noncomputable def normPkLo (t : ℝ) (k : ℕ) : ℝ :=
  let d := ((k + 1 : ℕ) : ℝ) * t
  (1 + 1 / d + 2 / d ^ 2) / d + 6 / d ^ 4 -
    ((1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * t / 25 * Real.exp (-(1 / 2 : ℝ) * t) +
      2 * Real.exp (-((k + 1 : ℕ) : ℝ) * (t - 8)))
noncomputable def normPkHi (t : ℝ) (k : ℕ) : ℝ :=
  let d := ((k + 1 : ℕ) : ℝ) * t
  (1 + 1 / d + 2 / d ^ 2) / d + 8 / d ^ 4 +
    ((1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * t / 25 * Real.exp (-(1 / 2 : ℝ) * t) +
      2 * Real.exp (-((k + 1 : ℕ) : ℝ) * (t - 8)))
noncomputable def normQkLo (t : ℝ) (k : ℕ) : ℝ :=
  (1 : ℝ) / ((k + 1 : ℕ) : ℝ) -
    ((1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) * t ^ 2 / 25 * Real.exp (-(1 / 2 : ℝ) * t) +
      2 * Real.exp (-((k + 1 : ℕ) : ℝ) * (t - 8)))
noncomputable def normQkHi (t : ℝ) (k : ℕ) : ℝ :=
  (1 : ℝ) / ((k + 1 : ℕ) : ℝ) +
    ((1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) * t ^ 2 / 25 * Real.exp (-(1 / 2 : ℝ) * t) +
      2 * Real.exp (-((k + 1 : ℕ) : ℝ) * (t - 8)))
noncomputable def twinMomentUpper (t b : ℝ) : ℝ :=
  (normPkHi t 1 - normPkLo t 2) * (1 - t / b) + (normQkHi t 1 - normQkLo t 2) / b
noncomputable def twinPrefixLowerAt (r u b : ℝ) : ℝ :=
  let e := Real.exp (r - u)
  let plain := max 0 (e ^ 2 * (normPkLo r 1 - e * normPkHi r 2))
  let logged := max 0 (e ^ 2 * (normQkLo r 1 - e * normQkHi r 2))
  max 0 (plain * (1 - u / b) + logged / b)
private theorem prime_pow_sum_bounds_norm (H : ChenMidRange.GRH) (k : ℕ) (hk : k = 1 ∨ k = 2)
    {U : ℝ} (hU_pos : 0 < U) (hU16 : 16 ≤ Real.log U) :
    normPkLo (Real.log U) k ≤ (∑ p ∈ (Finset.Icc (2 : ℕ) ⌊U⌋₊).filter Nat.Prime, (p : ℝ) ^ k) / U ^ (k + 1) ∧
    (∑ p ∈ (Finset.Icc (2 : ℕ) ⌊U⌋₊).filter Nat.Prime, (p : ℝ) ^ k) / U ^ (k + 1) ≤ normPkHi (Real.log U) k :=
  prime_pow_sum_bounds H k hk hU_pos hU16
private theorem prime_pow_log_sum_bounds_norm (H : ChenMidRange.GRH) (k : ℕ) (hk : k = 1 ∨ k = 2)
    {U : ℝ} (hU_pos : 0 < U) (hU16 : 16 ≤ Real.log U) :
    normQkLo (Real.log U) k ≤ (∑ p ∈ (Finset.Icc (2 : ℕ) ⌊U⌋₊).filter Nat.Prime, (p : ℝ) ^ k * Real.log (p : ℝ)) / U ^ (k + 1) ∧
    (∑ p ∈ (Finset.Icc (2 : ℕ) ⌊U⌋₊).filter Nat.Prime, (p : ℝ) ^ k * Real.log (p : ℝ)) / U ^ (k + 1) ≤ normQkHi (Real.log U) k :=
  prime_pow_log_sum_bounds H k hk hU_pos hU16
theorem sum_profile_full_le (H : ChenMidRange.GRH) {x a : ℕ} {b : ℝ}
    (hx : 1 < x) (ha : 0 < a) (hb : Real.log (x : ℝ) ≤ b)
    (hU16 : 16 ≤ Real.log ((x : ℝ) / (a : ℝ))) :
    let U := (x : ℝ) / (a : ℝ)
    (∑ p ∈ (Finset.Icc (2 : ℕ) ⌊U⌋₊).filter Nat.Prime, ChenMidRange.profile x b (a * p)) ≤
      U * Real.log (x : ℝ) * twinMomentUpper (Real.log U) b := by
  intro U
  have hx0 : 0 < x := by omega
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hU_pos : 0 < U := div_pos hxR haR
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast hx)
  have hb_pos : 0 < b := hlogx_pos.trans_le hb
  have hU_le_x : U ≤ (x : ℝ) := by
    dsimp [U]; exact div_le_self hxR.le (by exact_mod_cast ha)
  have hlogU_le_b : Real.log U ≤ b := (Real.log_le_log hU_pos hU_le_x).trans hb
  have h1_sub_nn : 0 ≤ 1 - Real.log U / b := sub_nonneg.mpr ((div_le_one hb_pos).mpr hlogU_le_b)
  have hP : ∀ p ∈ (Finset.Icc (2 : ℕ) ⌊U⌋₊).filter Nat.Prime, 0 < p ∧ a * p ≤ x := fun p hp => by
    have hmem := Finset.mem_filter.mp hp
    have hle : (p : ℝ) ≤ U := (Nat.le_floor_iff hU_pos.le).mp (Finset.mem_Icc.mp hmem.1).2
    have hmul : (a : ℝ) * (p : ℝ) ≤ (x : ℝ) := by
      have := (le_div_iff₀ haR).mp hle; linarith
    exact ⟨hmem.2.pos, by exact_mod_cast hmul⟩
  have hmom := ChenMidRange.profile_moments x a hx0 ha b hb_pos.ne' _ hP
  dsimp only at hmom
  have hp1 := (prime_pow_sum_bounds_norm H 1 (Or.inl rfl) hU_pos hU16).2
  have hp2 := (prime_pow_sum_bounds_norm H 2 (Or.inr rfl) hU_pos hU16).1
  have hq1 := (prime_pow_log_sum_bounds_norm H 1 (Or.inl rfl) hU_pos hU16).2
  have hq2 := (prime_pow_log_sum_bounds_norm H 2 (Or.inr rfl) hU_pos hU16).1
  simp only [pow_one] at hp1 hq1
  rw [mul_assoc, ← div_le_iff₀' hU_pos, hmom]
  refine mul_le_mul_of_nonneg_left ?_ hlogx_pos.le
  unfold twinMomentUpper
  have h1 : (∑ p ∈ (Finset.Icc (2 : ℕ) ⌊U⌋₊).filter Nat.Prime, (p : ℝ)) / U ^ 2 -
      (∑ p ∈ (Finset.Icc (2 : ℕ) ⌊U⌋₊).filter Nat.Prime, (p : ℝ) ^ 2) / U ^ 3 ≤
      normPkHi (Real.log U) 1 - normPkLo (Real.log U) 2 := sub_le_sub hp1 hp2
  have h2 : (∑ p ∈ (Finset.Icc (2 : ℕ) ⌊U⌋₊).filter Nat.Prime, (p : ℝ) * Real.log (p : ℝ)) / U ^ 2 -
      (∑ p ∈ (Finset.Icc (2 : ℕ) ⌊U⌋₊).filter Nat.Prime, (p : ℝ) ^ 2 * Real.log (p : ℝ)) / U ^ 3 ≤
      normQkHi (Real.log U) 1 - normQkLo (Real.log U) 2 := sub_le_sub hq1 hq2
  have hm1 := mul_le_mul_of_nonneg_right h1 h1_sub_nn
  have hm2 := div_le_div_of_nonneg_right h2 hb_pos.le
  change (1 - Real.log U / b) * _ + (1 / b) * _ ≤ _
  rw [mul_comm (1 - Real.log U / b), one_div_mul_eq_div]
  exact add_le_add hm1 hm2
theorem sum_profile_Ioc_le (H : ChenMidRange.GRH) {x a r_nat : ℕ} {b : ℝ}
    (hx : 1 < x) (ha : 0 < a) (hb : Real.log (x : ℝ) ≤ b)
    (hr16 : 16 ≤ Real.log (r_nat : ℝ)) (hr_le : (r_nat : ℝ) ≤ (x : ℝ) / (a : ℝ)) :
    let U := (x : ℝ) / (a : ℝ)
    (∑ p ∈ (Finset.Ioc r_nat ⌊U⌋₊).filter Nat.Prime, ChenMidRange.profile x b (a * p)) ≤
      U * Real.log (x : ℝ) * (twinMomentUpper (Real.log U) b - twinPrefixLowerAt (Real.log (r_nat : ℝ)) (Real.log U) b) := by
  intro U
  have hx0 : 0 < x := by omega
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hU_pos : 0 < U := div_pos hxR haR
  have hr_pos_nat : 2 ≤ r_nat := by
    by_contra hlt
    have : r_nat = 0 ∨ r_nat = 1 := by omega
    rcases this with rfl | rfl <;> simp at hr16 <;> linarith
  have hr_pos : (0 : ℝ) < (r_nat : ℝ) := by exact_mod_cast (show 0 < r_nat by omega)
  have hU16 : 16 ≤ Real.log U := hr16.trans (Real.log_le_log hr_pos hr_le)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast hx)
  have hb_pos : 0 < b := hlogx_pos.trans_le hb
  have hlogU_le_b : Real.log U ≤ b :=
    (Real.log_le_log hU_pos (div_le_self hxR.le (by exact_mod_cast ha))).trans hb
  have h1_sub_nn : 0 ≤ 1 - Real.log U / b := sub_nonneg.mpr ((div_le_one hb_pos).mpr hlogU_le_b)
  have hr_le_floor : r_nat ≤ ⌊U⌋₊ := Nat.le_floor hr_le
  have hsplit : ∑ p ∈ (Finset.Icc (2 : ℕ) ⌊U⌋₊).filter Nat.Prime, ChenMidRange.profile x b (a * p) =
      (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, ChenMidRange.profile x b (a * p)) +
      (∑ p ∈ (Finset.Ioc r_nat ⌊U⌋₊).filter Nat.Prime, ChenMidRange.profile x b (a * p)) := by
    have hun : Finset.Icc (2 : ℕ) ⌊U⌋₊ = Finset.Icc (2 : ℕ) r_nat ∪ Finset.Ioc r_nat ⌊U⌋₊ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint ((Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime) ((Finset.Ioc r_nat ⌊U⌋₊).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      omega
    rw [hun, Finset.filter_union, Finset.sum_union hdisj]
  have hfull := sum_profile_full_le H hx ha hb hU16
  have hpref_ge : U * Real.log (x : ℝ) * twinPrefixLowerAt (Real.log (r_nat : ℝ)) (Real.log U) b ≤
      ∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, ChenMidRange.profile x b (a * p) := by
    have hP : ∀ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, 0 < p ∧ a * p ≤ x := fun p hp => by
      have hmem := Finset.mem_filter.mp hp
      have hle : (p : ℝ) ≤ U := (show (p : ℝ) ≤ (r_nat : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hmem.1).2).trans hr_le
      have hmul : (a : ℝ) * (p : ℝ) ≤ (x : ℝ) := by have := (le_div_iff₀ haR).mp hle; linarith
      exact ⟨hmem.2.pos, by exact_mod_cast hmul⟩
    have hpref_nn : 0 ≤ ∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, ChenMidRange.profile x b (a * p) :=
      Finset.sum_nonneg fun p hp =>
        ChenMidRange.SwitchedRows.profile_nonneg hx (Nat.mul_pos ha (hP p hp).1) hb
    unfold twinPrefixLowerAt
    set e := Real.exp (Real.log (r_nat : ℝ) - Real.log U)
    have he_eq : e = (r_nat : ℝ) / U := by
      dsimp [e]; rw [Real.exp_sub, Real.exp_log hr_pos, Real.exp_log hU_pos]
    have hmom := ChenMidRange.profile_moments x a hx0 ha b hb_pos.ne' _ hP
    dsimp only at hmom
    have hp1 := (prime_pow_sum_bounds_norm H 1 (Or.inl rfl) hr_pos hr16).1
    have hp2 := (prime_pow_sum_bounds_norm H 2 (Or.inr rfl) hr_pos hr16).2
    have hq1 := (prime_pow_log_sum_bounds_norm H 1 (Or.inl rfl) hr_pos hr16).1
    have hq2 := (prime_pow_log_sum_bounds_norm H 2 (Or.inr rfl) hr_pos hr16).2
    simp only [Nat.floor_natCast, pow_one] at hp1 hp2 hq1 hq2
    have hplain_nn : 0 ≤ (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ)) / U ^ 2 -
        (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) ^ 2) / U ^ 3 := by
      rw [sub_nonneg, div_le_div_iff₀ (pow_pos hU_pos 3) (pow_pos hU_pos 2)]
      have h1 : (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) ^ 2) ≤
          (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ)) * U := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun p hp => ?_
        have hle : (p : ℝ) ≤ U := (show (p : ℝ) ≤ (r_nat : ℝ) by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans hr_le
        rw [sq]; exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg p)
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg U)).trans_eq (by ring)
    have hlogged_nn : 0 ≤ (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) * Real.log (p : ℝ)) / U ^ 2 -
        (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) ^ 2 * Real.log (p : ℝ)) / U ^ 3 := by
      rw [sub_nonneg, div_le_div_iff₀ (pow_pos hU_pos 3) (pow_pos hU_pos 2)]
      have h1 : (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) ^ 2 * Real.log (p : ℝ)) ≤
          (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) * Real.log (p : ℝ)) * U := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun p hp => ?_
        have hle : (p : ℝ) ≤ U := (show (p : ℝ) ≤ (r_nat : ℝ) by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans hr_le
        have hnn : 0 ≤ (p : ℝ) * Real.log (p : ℝ) := mul_nonneg (Nat.cast_nonneg p) (Real.log_natCast_nonneg p)
        exact (mul_le_mul_of_nonneg_left hle hnn).trans_eq' (by ring)
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg U)).trans_eq (by ring)
    have hplain_ge : e ^ 2 * (normPkLo (Real.log (r_nat : ℝ)) 1 - e * normPkHi (Real.log (r_nat : ℝ)) 2) ≤
        (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ)) / U ^ 2 -
        (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) ^ 2) / U ^ 3 := by
      have h1 : (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ)) / U ^ 2 =
          e ^ 2 * ((∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ)) / (r_nat : ℝ) ^ 2) := by
        rw [he_eq]; field_simp [hU_pos.ne', hr_pos.ne']
      have h2 : (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) ^ 2) / U ^ 3 =
          e ^ 2 * (e * ((∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) ^ 2) / (r_nat : ℝ) ^ 3)) := by
        rw [he_eq]; field_simp [hU_pos.ne', hr_pos.ne']
      rw [h1, h2, ← mul_sub]
      have he_nn : 0 ≤ e := by dsimp [e]; exact (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left (sub_le_sub hp1 (mul_le_mul_of_nonneg_left hp2 he_nn)) (sq_nonneg e)
    have hlogged_ge : e ^ 2 * (normQkLo (Real.log (r_nat : ℝ)) 1 - e * normQkHi (Real.log (r_nat : ℝ)) 2) ≤
        (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) * Real.log (p : ℝ)) / U ^ 2 -
        (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) ^ 2 * Real.log (p : ℝ)) / U ^ 3 := by
      have h1 : (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) * Real.log (p : ℝ)) / U ^ 2 =
          e ^ 2 * ((∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) * Real.log (p : ℝ)) / (r_nat : ℝ) ^ 2) := by
        rw [he_eq]; field_simp [hU_pos.ne', hr_pos.ne']
      have h2 : (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) ^ 2 * Real.log (p : ℝ)) / U ^ 3 =
          e ^ 2 * (e * ((∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) ^ 2 * Real.log (p : ℝ)) / (r_nat : ℝ) ^ 3)) := by
        rw [he_eq]; field_simp [hU_pos.ne', hr_pos.ne']
      rw [h1, h2, ← mul_sub]
      have he_nn : 0 ≤ e := by dsimp [e]; exact (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left (sub_le_sub hq1 (mul_le_mul_of_nonneg_left hq2 he_nn)) (sq_nonneg e)
    have hmax1 : max 0 (e ^ 2 * (normPkLo (Real.log (r_nat : ℝ)) 1 - e * normPkHi (Real.log (r_nat : ℝ)) 2)) ≤
        (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ)) / U ^ 2 -
        (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) ^ 2) / U ^ 3 :=
      max_le hplain_nn hplain_ge
    have hmax2 : max 0 (e ^ 2 * (normQkLo (Real.log (r_nat : ℝ)) 1 - e * normQkHi (Real.log (r_nat : ℝ)) 2)) ≤
        (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) * Real.log (p : ℝ)) / U ^ 2 -
        (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) ^ 2 * Real.log (p : ℝ)) / U ^ 3 :=
      max_le hlogged_nn hlogged_ge
    have hcomb_ge : max 0 (max 0 (e ^ 2 * (normPkLo (Real.log (r_nat : ℝ)) 1 - e * normPkHi (Real.log (r_nat : ℝ)) 2)) *
          (1 - Real.log U / b) +
          max 0 (e ^ 2 * (normQkLo (Real.log (r_nat : ℝ)) 1 - e * normQkHi (Real.log (r_nat : ℝ)) 2)) / b) ≤
        ((1 - Real.log U / b) * ((∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ)) / U ^ 2 -
          (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) ^ 2) / U ^ 3) +
         (1 / b) * ((∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) * Real.log (p : ℝ)) / U ^ 2 -
          (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) ^ 2 * Real.log (p : ℝ)) / U ^ 3)) := by
      have hm1 := mul_le_mul_of_nonneg_right hmax1 h1_sub_nn
      have hm2 := div_le_div_of_nonneg_right hmax2 hb_pos.le
      have hrhs_nn : 0 ≤ (1 - Real.log U / b) * ((∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ)) / U ^ 2 -
          (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) ^ 2) / U ^ 3) +
         (1 / b) * ((∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) * Real.log (p : ℝ)) / U ^ 2 -
          (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) ^ 2 * Real.log (p : ℝ)) / U ^ 3) := add_nonneg (mul_nonneg h1_sub_nn hplain_nn) (mul_nonneg (by positivity) hlogged_nn)
      refine max_le hrhs_nn ?_
      rw [mul_comm (1 - Real.log U / b), one_div_mul_eq_div]
      exact add_le_add hm1 hm2
    have hmul := mul_le_mul_of_nonneg_left hcomb_ge (mul_nonneg hU_pos.le hlogx_pos.le)
    have hmom_mul : ∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, ChenMidRange.profile x b (a * p) =
        U * Real.log (x : ℝ) * ((1 - Real.log U / b) *
          ((∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ)) / U ^ 2 -
           (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) ^ 2) / U ^ 3) +
         (1 / b) * ((∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) * Real.log (p : ℝ)) / U ^ 2 -
           (∑ p ∈ (Finset.Icc (2 : ℕ) r_nat).filter Nat.Prime, (p : ℝ) ^ 2 * Real.log (p : ℝ)) / U ^ 3)) := by
      have := (div_eq_iff hU_pos.ne').mp hmom
      rw [this, mul_comm _ U, mul_assoc]
    rw [hmom_mul]; exact hmul
  linarith only [hsplit, hfull, hpref_ge]
end SwitchedMainTermProto
namespace SwitchedFold19Proto
open Real Complex Finset
open ChenSections.UpperSupportProof ChenSections.UpperMassProof ChenSections.UpperMass
open ChenMidRange ChenMidRange.OrdinaryRows
open scoped BigOperators Classical
def smallPs19 : List ℕ := [19, 17, 13, 11, 7, 5, 3]
def M19 : ℕ := 4849845
theorem smallPs19_prod : smallPs19.prod = M19 := by decide +kernel
theorem smallPs19_nodup : smallPs19.Nodup := by decide +kernel
theorem smallPs19_prime : ∀ p ∈ smallPs19, p.Prime := by decide +kernel
theorem smallPs19_sorted : smallPs19.Pairwise (· > ·) := by decide +kernel
theorem M19_odd : Odd M19 := ⟨2424922, by norm_num [M19]⟩
theorem M19_sqfree : Squarefree M19 := by
  have h : M19 = smallPs19.prod := smallPs19_prod.symm
  rw [h]
  have aux : ∀ L : List ℕ, L.Nodup → (∀ p ∈ L, p.Prime) → Squarefree L.prod := fun L hnd hpr => by
    induction L with
    | nil => simp
    | cons p t ih =>
      obtain ⟨hpt, ht_nd⟩ := List.nodup_cons.mp hnd
      have hp := hpr p (by simp)
      have ht_pr : ∀ q ∈ t, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
      have hcop : p.Coprime t.prod := hp.coprime_iff_not_dvd.mpr fun hd =>
        hpt (prime_dvd_list_product p hp t ht_pr hd)
      rw [List.prod_cons, Nat.squarefree_mul hcop]
      exact ⟨hp.squarefree, ih ht_nd ht_pr⟩
  exact aux smallPs19 smallPs19_nodup smallPs19_prime
theorem list_eq_filter_gt_append_le (T : ℕ) :
    ∀ L : List ℕ, L.Pairwise (· ≥ ·) →
      L = L.filter (fun p => decide (T < p)) ++ L.filter (fun p => decide (p ≤ T)) := by
  intro L hsort
  induction L with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.pairwise_cons.mp hsort
    by_cases hT : T < a
    · simp only [List.filter_cons, decide_eq_true_eq, hT, ↓reduceIte,
        show ¬ a ≤ T by omega, List.cons_append]
      congr 1; exact ih ht
    · have haT : a ≤ T := by omega
      have hall_le : ∀ x ∈ t, x ≤ T := fun x hx => (hat x hx).trans haT
      have hgt_nil : t.filter (fun p => decide (T < p)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by simp; have := hall_le x hx; omega
      have hle_all : t.filter (fun p => decide (p ≤ T)) = t :=
        List.filter_eq_self.mpr fun x hx => by simp [hall_le x hx]
      simp only [List.filter_cons, decide_eq_true_eq, hT, haT, ↓reduceIte, hgt_nil, hle_all, List.nil_append]
theorem list_eq_of_pairwise_gt_mem_iff :
    ∀ L1 L2 : List ℕ, L1.Pairwise (· > ·) → L2.Pairwise (· > ·) →
      (∀ x, x ∈ L1 ↔ x ∈ L2) → L1 = L2 := by
  intro L1
  induction L1 with
  | nil =>
    intro L2 _ _ hiff
    cases L2 with
    | nil => rfl
    | cons b t => exact absurd ((hiff b).mpr List.mem_cons_self) (by simp)
  | cons a t1 ih =>
    intro L2 h1 h2 hiff
    cases L2 with
    | nil => exact absurd ((hiff a).mp List.mem_cons_self) (by simp)
    | cons b t2 =>
      obtain ⟨ha1, ht1⟩ := List.pairwise_cons.mp h1
      obtain ⟨hb2, ht2⟩ := List.pairwise_cons.mp h2
      have hab : a = b := by
        have ha_in : a ∈ b :: t2 := (hiff a).mp List.mem_cons_self
        have hb_in : b ∈ a :: t1 := (hiff b).mpr List.mem_cons_self
        rcases List.mem_cons.mp ha_in with rfl | ha_t2
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb_t1
          · rfl
          · have := hb2 a ha_t2; have := ha1 b hb_t1; omega
      subst hab
      congr 1
      refine ih t2 ht1 ht2 fun x => ?_
      have hx := hiff x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxt1
        have hne : x ≠ a := fun he => by subst he; exact (ha1 x hxt1).ne rfl
        exact (hx.mp (Or.inr hxt1)).resolve_left hne
      · intro hxt2
        have hne : x ≠ a := fun he => by subst he; exact (hb2 x hxt2).ne rfl
        exact (hx.mpr (Or.inr hxt2)).resolve_left hne
end SwitchedFold19Proto
