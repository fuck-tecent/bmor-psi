import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomBasic

namespace OrdinaryPairInput
open Finset Filter Topology

private theorem totalU (X : ℝ) (hX : 1 < X) (n : ℕ) (hn : 0 < n) (hnX : (n:ℝ) ≤ X) :
    (∑ p ∈ n.primeFactors, (n.factorization p:ℝ) * u X p) ≤ 1 := by
  have he : (∏ p ∈ n.primeFactors, (p:ℝ) ^ n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Nat.cast_pow] using
      congrArg (fun x : ℕ => (x:ℝ)) (Nat.prod_factorization_pow_eq_self hn.ne')
  have hl := Real.log_prod (s:=n.primeFactors) (f:=fun p => (p:ℝ)^n.factorization p)
    (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero))
  rw [he] at hl
  simp only [Real.log_pow] at hl
  simp only [u, ← mul_div_assoc, ← sum_div, ← hl]
  exact (div_le_one (Real.log_pos hX)).mpr (Real.log_le_log (by positivity) hnX)

private theorem factorOne {n p : ℕ} (hp : p ∈ n.primeFactors) :
    1 ≤ (n.factorization p:ℝ) := by
  obtain ⟨h,d,z⟩ := Nat.mem_primeFactors.mp hp
  exact_mod_cast (show 1 ≤ n.factorization p from h.factorization_pos_of_dvd z d)

theorem S_bounds (X : ℝ) (hX : 1 < X) (n : ℕ) (hn : 0 < n) (hnX : (n:ℝ) ≤ X) :
    0 ≤ S X n ∧ S X n ≤ Z X n + 1/2 ∧ Z X n + 1/2 ≤ 1 := by
  unfold Z S
  rw [sub_add_cancel]
  refine ⟨sum_nonneg fun p _ => ?_, sum_le_sum fun p hp => ?_,
    le_trans (sum_le_sum fun p hp => ?_) (totalU X hX n hn hnX)⟩
  · unfold wt
    split <;> positivity
  · unfold wt
    split
    · exact le_mul_of_one_le_left (sq_nonneg _) (factorOne hp)
    · positivity
  · have h := Nat.prime_of_mem_primeFactors hp
    have h₀ : 0 ≤ u X p := div_nonneg (Real.log_nonneg (by exact_mod_cast h.one_lt.le))
      (Real.log_pos hX).le
    have h₁ : u X p ≤ 1 := (div_le_one (Real.log_pos hX)).mpr
      (Real.log_le_log (by exact_mod_cast h.pos)
        (le_trans (by exact_mod_cast Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)) hnX))
    exact mul_le_mul_of_nonneg_left (sq_le h₀ h₁) (by positivity)

private noncomputable def rep (X : ℝ) (p n : ℕ) : ℝ :=
  if Real.sqrt (Real.log X) < Real.log (p:ℝ) ∧ p^2 ∣ n then 1 else 0

private noncomputable def term (X : ℝ) (p : ℕ) : ℝ :=
  if Real.sqrt (Real.log X) < Real.log (p:ℝ) then 1 / (p:ℝ)^2 else 0

private theorem err (X : ℝ) (hx : 1 < X) (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ ⌊X⌋₊) :
    |Z X n + 1/2 - S X n| ≤ 1 / Real.sqrt (Real.log X) +
      ∑ p ∈ Icc 1 ⌊X⌋₊, rep X p n := by
  have hnX := le_trans (Nat.cast_le.mpr hn') (Nat.floor_le (by linarith : 0 ≤ X))
  obtain ⟨hs,hz,ht⟩ := S_bounds X hx n hn hnX
  rw [abs_of_nonneg (sub_nonneg.mpr hz)]
  have hr : ∀ p, 0 ≤ rep X p n := by intro p; unfold rep; split <;> norm_num
  have l := Real.log_pos hx
  by_cases he : ∃ p ∈ n.primeFactors, Real.sqrt (Real.log X) < Real.log (p:ℝ) ∧ p^2 ∣ n
  · obtain ⟨p,hp,h⟩ := he
    have hmem : p ∈ Icc 1 ⌊X⌋₊ := mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
      le_trans (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)) hn'⟩
    have hh := single_le_sum (f:=fun q => rep X q n) (fun q _ => hr q) hmem
    have eq : rep X p n = 1 := ite_eq_left h
    linarith [show 0 ≤ 1 / Real.sqrt (Real.log X) by positivity]
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun p _ => hr p)
  unfold Z S
  rw [sub_add_cancel, ← sum_sub_distrib]
  refine le_trans ?_ (mul_le_of_le_one_right (by positivity : 0 ≤ 1 / Real.sqrt (Real.log X))
    (totalU X hx n hn hnX))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have h₀ : 0 ≤ u X p := div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)) l.le
  unfold wt
  split
  next h =>
    have hh : n.factorization p < 2 := lt_of_not_ge fun h2 => he
      ⟨p,hp,h,(hpr.pow_dvd_iff_le_factorization (by omega)).mpr h2⟩
    have h1 : n.factorization p = 1 := le_antisymm (by omega) (by exact_mod_cast factorOne hp)
    rw [h1, Nat.cast_one, one_mul, sub_self]
    positivity
  next h =>
    have hu : u X p ≤ 1 / Real.sqrt (Real.log X) := by
      unfold u
      rw [div_le_div_iff₀ l (Real.sqrt_pos.mpr l), one_mul]
      exact (mul_le_mul_of_nonneg_right (le_of_not_gt h) (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt l.le)
    rw [sub_zero, sq, ← mul_assoc, mul_comm (1 / _)]
    exact mul_le_mul_of_nonneg_left hu (by positivity)

private theorem rep_count (X : ℝ) (hx : 1 < X) (p : ℕ) (hp : 1 ≤ p) :
    (∑ n ∈ Icc 1 ⌊X⌋₊, rep X p n) ≤ X * term X p := by
  by_cases h : Real.sqrt (Real.log X) < Real.log (p:ℝ)
  · have he : Icc 1 ⌊X⌋₊ = Ioc 0 ⌊X⌋₊ := by ext; simp; omega
    simp only [rep, term, h, true_and, ite_true, he, ← sum_filter, sum_const,
      Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_one, ← mul_div_assoc]
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (by exact_mod_cast Nat.div_mul_le_self ⌊X⌋₊ (p^2)) (Nat.floor_le (by linarith))
  · simp [rep, term, h]

private theorem term_bound (X : ℝ) (p : ℕ) : ‖term X p‖ ≤ 1 / (p:ℝ)^2 := by
  unfold term
  split
  · exact le_of_eq (Real.norm_of_nonneg (by positivity))
  · rw [norm_zero]; positivity

theorem S_approx :
    Tendsto (fun X : ℝ => avg X (fun n => |Z X n + 1/2 - S X n|)) atTop (𝓝 0) := by
  have hl := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have hs : Summable (fun p : ℕ => 1 / (p:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  have ht : Tendsto (fun X => ∑' p, term X p) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (f:=term) (g:=fun _ => 0) hs
      (𝓕:=atTop) (by
        intro p
        apply tendsto_const_nhds.congr'
        filter_upwards [hl.eventually (eventually_ge_atTop (Real.log (p:ℝ)))] with X hx
        exact (ite_eq_right (not_lt.mpr hx) : term X p = 0).symm)
      (Eventually.of_forall term_bound)
    simpa using h
  have hlim := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hl).add ht
  rw [zero_add] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by linarith)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx
  have xp : 0 < X := by linarith
  have hv : Summable (term X) := Summable.of_norm_bounded hs (term_bound X)
  unfold avg
  rw [div_le_iff₀ xp, mul_comm _ X, mul_add]
  refine (sum_le_sum fun n hn => err X hx n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, sum_comm]
  refine add_le_add (mul_le_mul_of_nonneg_right (Nat.floor_le xp.le) (by positivity)) ?_
  refine (sum_le_sum fun p hp => rep_count X hx p (mem_Icc.mp hp).1).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hv.sum_le_tsum _ (by
    intro p _
    unfold term
    split <;> positivity)) xp.le

end OrdinaryPairInput
