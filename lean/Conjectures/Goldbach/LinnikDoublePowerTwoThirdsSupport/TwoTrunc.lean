import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressureRowsLevel

/- TwoTruncFinite -/
section

/-! Bounding the squared inclusion-exclusion tail by an elementary divisor moment. -/
namespace Lin2.Trunc
open Finset
noncomputable section

private theorem sift_eq (y n : ℕ) :
    sift y n = ∑ s ∈ (n.primeFactors.filter fun p => p < y).powerset, (-1 : ℝ)^s.card := by
  let A := n.primeFactors.filter fun p => p < y
  have h : ∑ s ∈ A.powerset, (-1 : ℝ)^s.card = (0 : ℝ)^A.card := by
    simpa using (prod_add_one (f := fun _ => (-1 : ℝ)) A).symm
  rw [h]
  unfold sift
  split
  · rename_i ha
    have hA : A = ∅ := by
      exact filter_eq_empty_iff.mpr fun p hp => not_lt.mpr (ha p hp)
    simp [hA]
  · rename_i ha
    push Not at ha
    obtain ⟨p,hp,hpy⟩ := ha
    have hA : A.Nonempty := ⟨p, mem_filter.mpr ⟨hp,hpy⟩⟩
    rw [zero_pow (card_pos.mpr hA).ne']

private theorem error_le (y j n : ℕ) :
    (2 : ℝ)^j * (sift y n - partialSum y j n)^2 ≤ 8^n.primeFactors.card := by
  let A := n.primeFactors.filter fun p => p < y
  let B := A.powerset.filter fun s => ¬s.card < j
  have he : sift y n - partialSum y j n = ∑ s ∈ B, (-1 : ℝ)^s.card := by
    rw [sift_eq, sub_eq_iff_eq_add', ← sum_filter_add_sum_filter_not A.powerset
      (fun s => s.card < j) (fun s => (-1 : ℝ)^s.card)]
    rfl
  rw [he]
  by_cases h : j ≤ n.primeFactors.card
  · have hb : B.card ≤ 2^n.primeFactors.card := by
      refine (card_le_card (filter_subset _ _)).trans ?_
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide) (card_le_card (filter_subset _ _))
    have hu : |∑ s ∈ B, (-1 : ℝ)^s.card| ≤ (2 : ℝ)^n.primeFactors.card := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa [abs_pow] using (show (B.card : ℝ) ≤ (2 : ℝ)^n.primeFactors.card by exact_mod_cast hb)
    rw [← sq_abs]
    calc
      _ ≤ (2 : ℝ)^n.primeFactors.card * ((2 : ℝ)^n.primeFactors.card)^2 := by gcongr; norm_num
      _ = _ := by rw [← pow_mul, mul_comm n.primeFactors.card, pow_mul, ← mul_pow]; norm_num
  · have hb : B = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro s hs hj
      exact hj (lt_of_le_of_lt (card_le_card ((mem_powerset.mp hs).trans
        (filter_subset _ _))) (lt_of_not_ge h))
    rw [hb, sum_empty, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    positivity

private theorem moment_step (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∑ n ∈ Icc 1 N, (t + 1)^n.primeFactors.card / (n : ℝ)) ≤
      (∑ d ∈ Icc 1 N, t^d.primeFactors.card / (d : ℝ)) * ∑ m ∈ Icc 1 N, (m : ℝ)⁻¹ := by
  let A := (Icc 1 N).sigma fun n => n.primeFactors.powerset
  let D (s : Finset ℕ) := ∏ p ∈ s, p
  let f (x : Σ _ : ℕ, Finset ℕ) := (D x.2, x.1 / D x.2)
  let w (x : ℕ × ℕ) := t^x.1.primeFactors.card / (x.1 : ℝ) * (x.2 : ℝ)⁻¹
  have aux {x : Σ _ : ℕ, Finset ℕ} (hx : x ∈ A) :
      x.1 ∈ Icc 1 N ∧ (D x.2).primeFactors = x.2 ∧ D x.2 ∣ x.1 := by
    obtain ⟨hn,hs⟩ := mem_sigma.mp hx
    have hsub := mem_powerset.mp hs
    exact ⟨hn, Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hsub hp),
      (prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)⟩
  have hf {x : Σ _ : ℕ, Finset ℕ} (hx : x ∈ A) : (f x).1 * (f x).2 = x.1 :=
    Nat.mul_div_cancel' (aux hx).2.2
  have hi : Set.InjOn f A := by
    intro x hx y hy he
    have he1 : x.1 = y.1 := by rw [← hf hx,he,hf hy]
    have he2 : x.2 = y.2 := by
      rw [← (aux hx).2.1, ← (aux hy).2.1]
      exact congrArg Nat.primeFactors (congrArg Prod.fst he)
    exact Sigma.ext he1 (heq_of_eq he2)
  have hs : A.image f ⊆ Icc 1 N ×ˢ Icc 1 N := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    have hn := mem_Icc.mp (aux hx).1
    have hd : 0 < (f x).1 * (f x).2 := by rw [hf hx]; exact hn.1
    have hp := Nat.pos_of_mul_pos_right hd
    have hq := Nat.pos_of_mul_pos_left hd
    have hl : (f x).1 * (f x).2 ≤ N := by rw [hf hx]; exact hn.2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hp, (Nat.le_mul_of_pos_right _ hq).trans hl⟩,
      mem_Icc.mpr ⟨hq, (Nat.le_mul_of_pos_left _ hp).trans hl⟩⟩
  calc
    _ = ∑ x ∈ A, t^x.2.card / (x.1 : ℝ) := by
      unfold A
      rw [sum_sigma]
      refine sum_congr rfl fun n _ => ?_
      change _ = ∑ s ∈ n.primeFactors.powerset, t^s.card / (n : ℝ)
      rw [← sum_div]
      congr 1
      simpa using prod_add_one (f := fun _ => t) n.primeFactors
    _ = ∑ x ∈ A.image f, w x := by
      rw [sum_image hi]
      refine sum_congr rfl fun x hx => ?_
      have hc : (f x).1.primeFactors = x.2 := (aux hx).2.1
      unfold w
      rw [hc, ← hf hx, Nat.cast_mul, div_mul_eq_div_div, div_eq_mul_inv _ ((f x).2 : ℝ)]
    _ ≤ ∑ x ∈ Icc 1 N ×ˢ Icc 1 N, w x := by
      exact sum_le_sum_of_subset_of_nonneg hs fun x _ _ => by unfold w; positivity
    _ = _ := by rw [sum_product, sum_mul_sum]

theorem moment (N k : ℕ) :
    (∑ n ∈ Icc 1 N, ((k : ℝ)+1)^n.primeFactors.card / (n : ℝ)) ≤
      (1 + Real.log N)^(k+1) := by
  have hm : (∑ n ∈ Icc 1 N, (n : ℝ)⁻¹) ≤ 1 + Real.log N := by
    simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log N
  have hl := Real.log_natCast_nonneg N
  induction k with
  | zero => simpa [one_div] using hm
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ _ (k+1)]
    refine (moment_step N ((k : ℝ)+1) (by positivity)).trans ?_
    exact mul_le_mul ih hm (by positivity) (by positivity)

theorem mass_le (N y j : ℕ) (hn : 0 < N) :
    mass N N (fun n => sift y n - partialSum y j n) ≤
      2 * (1 + Real.log N)^8 / (2 : ℝ)^j := by
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have hm : (∑ n ∈ Icc 1 N, (8 : ℝ)^n.primeFactors.card / (n : ℝ)) ≤
      (1 + Real.log N)^8 := by
    convert moment N 7 using 1; norm_num
  unfold mass mean
  apply (le_div_iff₀' (by positivity : (0 : ℝ) < 2^j)).mpr
  rw [← mul_assoc, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hn']
  calc
    _ = 2 * ∑ n ∈ Icc 1 N, (2 : ℝ)^j * (sift y n - partialSum y j n)^2 := by
      rw [← mul_sum]; ring
    _ ≤ 2 * ∑ n ∈ Icc 1 N, ((8 : ℝ)^n.primeFactors.card / (n : ℝ)) * N := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun n h => ?_) (by norm_num)
      have hl : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from (mem_Icc.mp h).1)
      refine (error_le y j n).trans ?_
      exact (div_le_iff₀ hn').mp (div_le_div_of_nonneg_left (by positivity)
        hl (by exact_mod_cast (mem_Icc.mp h).2))
    _ ≤ _ := by rw [← sum_mul, ← mul_assoc]; gcongr

end
end Lin2.Trunc

end

/- TwoTrunc -/
section

/-! Subpower size of the inclusion-exclusion support and rapid decay of its remainder. -/
namespace Lin2.Trunc
open Filter Real
open scoped Topology
noncomputable section

theorem y_pos (N : ℕ) : 0 < y N :=
  Nat.ceil_pos.mpr (exp_pos _)

private theorem log_top : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem log_cut (k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun N : ℕ => log (N : ℝ)^k / exp (b * log (N : ℝ)^a)) atTop (𝓝 0) := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop ((k : ℝ)/a) hb).tendsto_div_nhds_zero
  apply (h.comp ((tendsto_rpow_atTop ha).comp log_top)).congr
  intro N
  simp only [Function.comp_apply, ← Real.rpow_mul (Real.log_natCast_nonneg N),
    mul_div_cancel₀ _ ha.ne', Real.rpow_natCast]

theorem log_div_y (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => log (N : ℝ)^k / (y N : ℝ)^ε) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (log_cut k (a := 0.6) (by norm_num) hε) ?_ ?_
  · exact Eventually.of_forall fun N => div_nonneg (pow_nonneg (log_natCast_nonneg N) _)
      (Real.rpow_nonneg (by positivity) _)
  filter_upwards with N
  apply div_le_div_of_nonneg_left (pow_nonneg (log_natCast_nonneg N) _) (exp_pos _)
  rw [mul_comm, Real.exp_mul]
  exact Real.rpow_le_rpow (exp_pos _).le (Nat.le_ceil _) hε.le

theorem j_pos : ∀ᶠ N : ℕ in atTop, 0 < j N := by
  filter_upwards [log_top.eventually (eventually_gt_atTop (0 : ℝ))] with N hN
  exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN _)

theorem yj_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (y N : ℝ)^j N ≤ (N : ℝ)^ε := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), log_top.eventually (eventually_ge_atTop (1 : ℝ)),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.2)).comp log_top).eventually
      (eventually_ge_atTop (4/ε))] with N hN hL hbig
  let L := log (N : ℝ)
  change 1 ≤ L at hL
  change 4/ε ≤ L^(0.2 : ℝ) at hbig
  have hl : 0 < L := zero_lt_one.trans_le hL
  have h6 : 1 ≤ L^(0.6 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have h2 : 1 ≤ L^(0.2 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hj : (j N : ℝ) ≤ 2 * L^(0.2 : ℝ) := by
    refine (Nat.ceil_lt_add_one (zero_le_one.trans h2)).le.trans ?_
    linarith
  have hy : (y N : ℝ) ≤ exp (2 * L^(0.6 : ℝ)) := by
    refine (Nat.ceil_lt_add_one (exp_pos (L^(0.6 : ℝ))).le).le.trans ?_
    rw [two_mul, exp_add]
    have ht : 2 ≤ exp (L^(0.6 : ℝ)) := by linarith [add_one_le_exp (L^(0.6 : ℝ))]
    nlinarith
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  calc
    _ ≤ exp (2 * L^(0.6 : ℝ)) ^ j N := by gcongr
    _ = exp ((j N : ℝ) * (2 * L^(0.6 : ℝ))) := (Real.exp_nat_mul _ _).symm
    _ ≤ exp ((2 * L^(0.2 : ℝ)) * (2 * L^(0.6 : ℝ))) := by gcongr
    _ = exp (4 * L^(0.8 : ℝ)) := by
      rw [show (0.8 : ℝ) = 0.2 + 0.6 by norm_num, Real.rpow_add hl]
      ring_nf
    _ ≤ exp ((L^(0.2 : ℝ) * ε) * L^(0.8 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hbig) (by positivity)
    _ = _ := by
      rw [show L^(0.2 : ℝ) * ε * L^(0.8 : ℝ) = (L^(0.2 : ℝ) * L^(0.8 : ℝ)) * ε by ring,
        ← Real.rpow_add hl, show (0.2 : ℝ)+0.8 = 1 by norm_num, Real.rpow_one,
        Real.exp_mul, Real.exp_log hN']

theorem y_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (y N : ℝ) ≤ (N : ℝ)^ε := by
  filter_upwards [j_pos, yj_le hε] with N hj hy
  exact (le_self_pow₀ (by exact_mod_cast (show 1 ≤ y N from y_pos N)) hj.ne').trans hy

theorem mass_tendsto (k : ℕ) :
    Tendsto (fun N : ℕ => log (N : ℝ)^k * mass N N
      (fun n => sift (y N) n - partialSum (y N) (j N) n)) atTop (𝓝 0) := by
  have ht := (log_cut (k+8) (a := 0.2) (by norm_num) (log_pos (by norm_num : (1 : ℝ) < 2))).const_mul
    (2 * 2^8 : ℝ)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards with N
    have := log_natCast_nonneg N
    unfold mass mean
    positivity
  filter_upwards [eventually_gt_atTop (0 : ℕ), log_top.eventually (eventually_ge_atTop (1 : ℝ))]
    with N hN hL
  have hl := log_natCast_nonneg N
  have hj : exp (log 2 * log (N : ℝ)^(0.2 : ℝ)) ≤ (2 : ℝ)^j N := by
    calc
      _ ≤ exp (log 2 * (j N : ℝ)) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (log_pos (by norm_num : (1 : ℝ) < 2)).le)
      _ = _ := by rw [mul_comm, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ log (N : ℝ)^k * (2 * (1 + log N)^8 / (2 : ℝ)^j N) :=
      mul_le_mul_of_nonneg_left (mass_le _ _ _ hN) (by positivity)
    _ ≤ log (N : ℝ)^k * (2 * (2 * log N)^8 / exp (log 2 * log (N : ℝ)^(0.2 : ℝ))) := by
      gcongr
      linarith
    _ = _ := by rw [pow_add]; ring

end
end Lin2.Trunc

end
