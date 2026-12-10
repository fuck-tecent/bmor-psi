import Mathlib

open Finset Filter
open scoped Topology

noncomputable section

private def thirdCosh (t : ℝ) : ℝ := Real.cosh t ^ (1 / 3 : ℝ)

private theorem thirdCosh_pos (t : ℝ) : 0 < thirdCosh t :=
  Real.rpow_pos_of_pos (Real.cosh_pos t) _

private theorem thirdCosh_cube (t : ℝ) : thirdCosh t ^ 3 = Real.cosh t := by
  unfold thirdCosh
  rw [← Real.rpow_mul_natCast (Real.cosh_pos t).le]
  norm_num

private theorem thirdCosh_deriv (t : ℝ) :
    HasDerivAt thirdCosh (Real.sinh t / (3 * thirdCosh t ^ 2)) t := by
  have h := (Real.hasDerivAt_cosh t).rpow_const (p := (1 / 3 : ℝ)) (Or.inl (Real.cosh_pos t).ne')
  have hr : Real.cosh t ^ ((1 / 3 : ℝ) - 1) = (thirdCosh t ^ 2)⁻¹ := by
    unfold thirdCosh
    rw [← Real.rpow_mul_natCast (Real.cosh_pos t).le, ← Real.rpow_neg (Real.cosh_pos t).le]
    congr 1
    norm_num
  convert h using 1
  · rfl
  · rw [hr]
    field_simp [(thirdCosh_pos t).ne']

private theorem sinh_cube_bound {t : ℝ} (ht : 0 ≤ t) :
    t ^ 3 * Real.cosh t ≤ Real.sinh t ^ 3 := by
  let f := fun u : ℝ => Real.sinh u / thirdCosh u - u
  have hd (u : ℝ) := ((Real.hasDerivAt_sinh u).div (thirdCosh_deriv u)
    (thirdCosh_pos u).ne').sub (hasDerivAt_id u)
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg (fun u => (hd u).differentiableAt)
    intro u
    rw [(hd u).deriv]
    have hc := thirdCosh_cube u
    have hp := thirdCosh_pos u
    have hs := Real.cosh_sq_sub_sinh_sq u
    have hpoly : 0 ≤ (thirdCosh u ^ 2 - 1) ^ 2 * (2 * thirdCosh u ^ 2 + 1) := by positivity
    have hp' : 0 < 3 * thirdCosh u ^ 2 := by positivity
    rw [sub_nonneg, le_div_iff₀ (by positivity : 0 < thirdCosh u ^ 2), one_mul]
    have he : (Real.cosh u * thirdCosh u - Real.sinh u *
        (Real.sinh u / (3 * thirdCosh u ^ 2))) * (3 * thirdCosh u ^ 2) =
        3 * Real.cosh u ^ 2 - Real.sinh u ^ 2 := by
      field_simp [hp.ne']
      rw [hc]
      ring
    refine (le_of_mul_le_mul_right ?_ hp')
    rw [he]
    rw [← hc] at hs ⊢
    nlinarith only [hpoly, hs]
  have hf0 : f 0 = 0 := by simp [f]
  have hle : t ≤ Real.sinh t / thirdCosh t := by
    have hh := hm ht
    rw [hf0] at hh
    exact sub_nonneg.mp hh
  have hpow := pow_le_pow_left₀ (mul_nonneg ht (thirdCosh_pos t).le)
    ((le_div_iff₀ (thirdCosh_pos t)).mp hle) 3
  simpa only [mul_pow, thirdCosh_cube] using hpow

private theorem exp_square_series_bound {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) * (1 + Real.exp (-y)) / (1 - Real.exp (-y)) ^ 3 ≤ 2 / y ^ 3 := by
  let t := y / 2
  let e := Real.exp (-t)
  have ht : 0 < t := by dsimp [t]; positivity
  have he : 0 < e := Real.exp_pos _
  have hq : Real.exp (-y) = e ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    dsimp [t]
    ring
  have hprod : e * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hsin : 1 - e ^ 2 = 2 * e * Real.sinh t := by
    rw [Real.sinh_eq]
    change 1 - e ^ 2 = 2 * e * ((Real.exp t - e) / 2)
    nlinarith only [hprod]
  have hcos : 1 + e ^ 2 = 2 * e * Real.cosh t := by
    rw [Real.cosh_eq]
    change 1 + e ^ 2 = 2 * e * ((Real.exp t + e) / 2)
    nlinarith only [hprod]
  have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hz : y = 2 * t := by dsimp [t]; ring
  calc
    _ = Real.cosh t / (4 * Real.sinh t ^ 3) := by
      rw [hq, hsin, hcos]
      field_simp [he.ne', hs.ne']
      ring
    _ ≤ 2 / y ^ 3 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have hh := mul_le_mul_of_nonneg_left (sinh_cube_bound ht.le) (by norm_num : (0 : ℝ) ≤ 8)
      rw [hz]
      nlinarith only [hh]

private def budgetW (s x : ℝ) (k : ℕ) : ℝ :=
  (s * ((k + 1 : ℕ) : ℝ)) ^ 2 * Real.exp (-(s * ((k + 1 : ℕ) : ℝ)) / x)

private theorem budgetW_nonneg (s x : ℝ) (k : ℕ) : 0 ≤ budgetW s x k :=
  mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)

private theorem budgetW_hasSum {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    HasSum (budgetW s x) (s ^ 2 *
      ((Real.exp (-(s / x)) * (1 + Real.exp (-(s / x)))) /
        (1 - Real.exp (-(s / x))) ^ 3)) := by
  let q := Real.exp (-(s / x))
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hs hx))
  have hh := ((hasSum_sq_mul_geometric_of_norm_lt_one hq).mul_left (s ^ 2))
  rw [← hasSum_nat_add_iff' 1] at hh
  simp only [sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, mul_zero, sub_zero] at hh
  convert hh using 1
  funext k
  have he : -(s * ((k + 1 : ℕ) : ℝ)) / x = ((k + 1 : ℕ) : ℝ) * -(s / x) := by ring
  simp only [budgetW, mul_pow, q, ← Real.exp_nat_mul, he, mul_assoc]

private theorem budgetW_limit_bound {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    (∑' k : ℕ, budgetW s x k) ≤ 2 * x ^ 3 / s := by
  rw [(budgetW_hasSum hs hx).tsum_eq]
  refine (mul_le_mul_of_nonneg_left (exp_square_series_bound (div_pos hs hx)) (sq_nonneg s)).trans ?_
  apply le_of_eq
  field_simp [hx.ne', hs.ne']

private def oddPrimesUpTo (K : ℕ) : Finset ℕ := (Icc 3 K).filter Nat.Prime

private def divisorFromPrimes (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

private def primeReciprocals (s : Finset ℕ) : ℝ := ∏ p ∈ s, ((p : ℝ) - 1)⁻¹

private def localFactor (p : ℕ) : ℝ := ((p : ℝ) - 1)⁻¹ / (p : ℝ)

private theorem primeReciprocals_nonneg (s : Finset ℕ) (hs : ∀ p ∈ s, 3 ≤ p) :
    0 ≤ primeReciprocals s := by
  apply Finset.prod_nonneg
  intro p hp
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hs p hp
  exact inv_nonneg.mpr (by linarith)

private theorem divisorFromPrimes_pos (s : Finset ℕ) (hs : ∀ p ∈ s, 3 ≤ p) :
    0 < divisorFromPrimes s := Finset.prod_pos fun p hp => by
  have := hs p hp
  omega

private theorem totient_ratio_product (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / n.totient = ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have hp (p : ℕ) (hmem : p ∈ n.primeFactors) : (2 : ℝ) ≤ p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hmem).two_le
  have hd : 0 < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) :=
    Finset.prod_pos fun p hmem => by linarith [hp p hmem]
  have hφ : 0 < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have he : (n.totient : ℝ) * (∏ p ∈ n.primeFactors, (p : ℝ)) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have hh := congrArg (fun n : ℕ => (n : ℝ)) (Nat.totient_mul_prod_primeFactors n)
    simp only [Nat.cast_mul, Nat.cast_prod] at hh
    rw [hh]
    congr 1
    exact Finset.prod_congr rfl fun p hmem => Nat.cast_sub (Nat.prime_of_mem_primeFactors hmem).one_le
  rw [Finset.prod_div_distrib]
  apply (div_eq_div_iff hφ.ne' hd.ne').2
  linarith only [he]

private theorem totient_ratio_divisor_sum {n K : ℕ} (hn : 0 < n) (hK : n ≤ K) :
    ((4 * n : ℕ) : ℝ) / ((4 * n : ℕ).totient : ℝ) =
      2 * ∑ s ∈ (oddPrimesUpTo K).powerset with divisorFromPrimes s ∣ n, primeReciprocals s := by
  let T := n.primeFactors.erase 2
  have hprime (p : ℕ) (hmem : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hmem).2
  have hT (p : ℕ) (hmem : p ∈ T) : 3 ≤ p := by
    have h2 := (hprime p hmem).two_le
    have hne := (Finset.mem_erase.mp hmem).1
    omega
  have hfact : (4 * n).primeFactors = insert 2 T := by
    rw [Nat.primeFactors_mul (by decide : (4 : ℕ) ≠ 0) hn.ne',
      show (4 : ℕ).primeFactors = {2} from
        Nat.primeFactors_prime_pow (by decide : (2 : ℕ) ≠ 0) Nat.prime_two]
    ext p
    simp [T]
  have hpower : T.powerset =
      ((oddPrimesUpTo K).powerset.filter fun s => divisorFromPrimes s ∣ n) := by
    ext s
    simp only [Finset.mem_powerset, Finset.mem_filter]
    constructor
    · intro hs
      refine ⟨?_, ?_⟩
      · intro p hp
        have h := Nat.mem_primeFactors.mp (Finset.mem_erase.mp (hs hp)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hT p (hs hp),
          (Nat.le_of_dvd hn h.2.1).trans hK⟩, h.1⟩
      · exact (Finset.prod_dvd_prod_of_subset s n.primeFactors id
          (fun p hp => (Finset.mem_erase.mp (hs hp)).2)).trans (Nat.prod_primeFactors_dvd n)
    · rintro ⟨hs, hd⟩ p hp
      have h := Finset.mem_filter.mp (hs hp)
      have h3 := (Finset.mem_Icc.mp h.1).1
      have hpd := (Finset.dvd_prod_of_mem id hp).trans hd
      exact Finset.mem_erase.mpr ⟨by omega, Nat.mem_primeFactors.mpr ⟨h.2, hpd, hn.ne'⟩⟩
  rw [totient_ratio_product _ (by positivity), hfact,
      Finset.prod_insert (Finset.notMem_erase _ _)]
  simp only [Nat.cast_ofNat, show (2 : ℝ) / (2 - 1) = 2 by norm_num]
  rw [← hpower]
  unfold primeReciprocals
  rw [← Finset.prod_one_add]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hT p hp
  field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
  ring

private theorem localFactor_sum_le (K : ℕ) :
    ∑ p ∈ oddPrimesUpTo K, localFactor p ≤ 1 / 2 := by
  have hnonneg (p : ℕ) : 0 ≤ localFactor p := by
    unfold localFactor
    by_cases h : p = 0
    · simp [h]
    · have hp : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      exact div_nonneg (inv_nonneg.mpr (by linarith)) (Nat.cast_nonneg p)
  calc
    _ ≤ ∑ p ∈ Icc 3 K, localFactor p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => hnonneg p)
    _ = ∑ i ∈ range (K + 1 - 3), (((i : ℝ) + 2)⁻¹ - ((i : ℝ) + 3)⁻¹) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      unfold localFactor
      push_cast
      have hi : 0 ≤ (i : ℝ) := by positivity
      rw [show (3 : ℝ) + i - 1 = i + 2 by ring, add_comm (3 : ℝ) (i : ℝ)]
      field_simp [show (i : ℝ) + 2 ≠ 0 by linarith, show (i : ℝ) + 3 ≠ 0 by linarith]
      ring
    _ ≤ 1 / 2 := by
      have he (i : ℕ) : (↑(i + 1) + 2 : ℝ) = (i : ℝ) + 3 := by push_cast; ring
      simp_rw [← he]
      rw [Finset.sum_range_sub' (fun i : ℕ => ((i : ℝ) + 2)⁻¹)]
      have hp : 0 ≤ (((K + 1 - 3 : ℕ) : ℝ) + 2)⁻¹ := by positivity
      norm_num at *
      linarith

private theorem localFactor_subset_sum_le (K : ℕ) :
    ∑ s ∈ (oddPrimesUpTo K).powerset, ∏ p ∈ s, localFactor p ≤ (7 / 4 : ℝ) := by
  rw [← Finset.prod_one_add]
  have hn (p : ℕ) : 0 ≤ localFactor p := by
    unfold localFactor
    by_cases h : p = 0
    · simp [h]
    · have hp : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      exact div_nonneg (inv_nonneg.mpr (by linarith)) (Nat.cast_nonneg p)
  refine (Real.prod_one_add_le_exp_sum _ hn).trans ((Real.exp_le_exp.mpr (localFactor_sum_le K)).trans ?_)
  have hsq : (Real.exp (1 / 2)) ^ 2 < 3 := by
    rw [pow_two, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
    exact Real.exp_one_lt_three
  nlinarith [sq_nonneg (Real.exp (1 / 2) - 7 / 4)]

private theorem budget_multiple_sum {d K : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 < x) :
    ∑ k ∈ range K with d ∣ k + 1, budgetW 4 x k ≤ 2 * x ^ 3 / (4 * (d : ℝ)) := by
  let S := (range K).filter fun k => d ∣ k + 1
  let j := fun k : ℕ => (k + 1) / d - 1
  have hmul (k : ℕ) (hk : k ∈ S) : d * (j k + 1) = k + 1 := by
    have dvd := (Finset.mem_filter.mp hk).2
    have hp : 0 < (k + 1) / d := Nat.div_pos (Nat.le_of_dvd (by omega) dvd) hd
    have he : j k + 1 = (k + 1) / d := by dsimp [j]; omega
    rw [he, Nat.mul_div_cancel' dvd]
  have hn : Set.InjOn j S := by
    intro k hk l hl hkl
    have he := congrArg (fun m : ℕ => d * (m + 1)) hkl
    rw [hmul k hk, hmul l hl] at he
    omega
  calc
    _ = ∑ k ∈ S, budgetW (4 * (d : ℝ)) x (j k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have he : (d : ℝ) * ((j k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast hmul k hk
      unfold budgetW
      rw [mul_assoc, he]
    _ = ∑ m ∈ S.image j, budgetW (4 * (d : ℝ)) x m := (Finset.sum_image hn).symm
    _ ≤ ∑' m : ℕ, budgetW (4 * (d : ℝ)) x m :=
      (budgetW_hasSum (by positivity) hx).summable.sum_le_tsum _ (fun m _ => budgetW_nonneg _ _ m)
    _ ≤ _ := budgetW_limit_bound (by positivity) hx

private def budgetTW (x : ℝ) (k : ℕ) : ℝ :=
  budgetW 4 x k * (((4 * (k + 1) : ℕ) : ℝ) / ((4 * (k + 1) : ℕ).totient : ℝ))

private theorem budgetTW_nonneg (x : ℝ) (k : ℕ) : 0 ≤ budgetTW x k := by
  unfold budgetTW
  exact mul_nonneg (budgetW_nonneg _ _ _) (by positivity)

private theorem budgetTW_partial {x : ℝ} (hx : 0 < x) (K : ℕ) :
    ∑ k ∈ range K, budgetTW x k ≤ x ^ 3 * (7 / 4 : ℝ) := by
  let P := (oddPrimesUpTo K).powerset
  have hp3 (s : Finset ℕ) (hs : s ∈ P) (p : ℕ) (hp : p ∈ s) : 3 ≤ p :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp hs) hp)).1).1
  calc
    _ = ∑ k ∈ range K, ∑ s ∈ P,
        if divisorFromPrimes s ∣ k + 1 then (2 * primeReciprocals s) * budgetW 4 x k else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [budgetTW, totient_ratio_divisor_sum (Nat.succ_pos _) (Finset.mem_range.mp hk),
        Finset.sum_filter, ← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      split_ifs <;> ring
    _ = ∑ s ∈ P, (2 * primeReciprocals s) *
        ∑ k ∈ range K with divisorFromPrimes s ∣ k + 1, budgetW 4 x k := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
    _ ≤ ∑ s ∈ P, x ^ 3 * ∏ p ∈ s, localFactor p := by
      apply Finset.sum_le_sum
      intro s hs
      have hd : 0 < divisorFromPrimes s := divisorFromPrimes_pos s (hp3 s hs)
      have hd' : 0 < (divisorFromPrimes s : ℝ) := by exact_mod_cast hd
      have hr := primeReciprocals_nonneg s (hp3 s hs)
      have hf : (∏ p ∈ s, localFactor p) = primeReciprocals s / (divisorFromPrimes s : ℝ) := by
        rw [divisorFromPrimes, Nat.cast_prod, primeReciprocals, ← Finset.prod_div_distrib]
        rfl
      calc
        _ ≤ (2 * primeReciprocals s) * (2 * x ^ 3 / (4 * (divisorFromPrimes s : ℝ))) :=
          mul_le_mul_of_nonneg_left (budget_multiple_sum hd hx) (by positivity)
        _ = _ := by
          rw [hf]
          field_simp [hd'.ne']
          ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (localFactor_subset_sum_le K) (by positivity)

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtFourMultipleTotientLaplaceBudget : (by
  classical
  exact
    let W := fun (x : ℝ) (k : ℕ) =>
      ((4*(k+1) : ℕ) : ℝ)^2*Real.exp (-((4*(k+1) : ℕ) : ℝ)/x)
    let totientWeight := fun x : ℝ => fun k : ℕ =>
      W x k*((4*(k+1) : ℕ) : ℝ)/(((4*(k+1) : ℕ).totient : ℕ) : ℝ)
    (∀ x : ℝ, 0 < x → Summable (W x) ∧ Summable (totientWeight x)) ∧
    (∀ᶠ x : ℝ in Filter.atTop,
      (∑' k : ℕ, W x k)/x^3 ≤ 1 ∧
      (∑' k : ℕ, totientWeight x k)/x^3 ≤ 7/4)) := by
  classical
  dsimp only
  let W (x : ℝ) (k : ℕ) :=
    ((4 * (k + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-((4 * (k + 1) : ℕ) : ℝ) / x)
  let T (x : ℝ) (k : ℕ) := W x k * ((4 * (k + 1) : ℕ) : ℝ) / ((4 * (k + 1) : ℕ).totient : ℝ)
  change (∀ x : ℝ, 0 < x → Summable (W x) ∧ Summable (T x)) ∧
    ∀ᶠ x : ℝ in atTop, (∑' k : ℕ, W x k) / x ^ 3 ≤ 1 ∧
      (∑' k : ℕ, T x k) / x ^ 3 ≤ (7 / 4 : ℝ)
  have hW (x : ℝ) : W x = budgetW 4 x := by
    funext k
    simp only [W, budgetW, Nat.cast_mul, Nat.cast_ofNat]
  have hT (x : ℝ) : T x = budgetTW x := by
    funext k
    simp only [T, hW x, budgetTW, mul_div_assoc]
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [hW x, hT x]
    exact ⟨(budgetW_hasSum (by norm_num) hx).summable,
      summable_of_sum_range_le (budgetTW_nonneg x) (budgetTW_partial hx)⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [hW x, hT x]
    have hx3 : 0 < x ^ 3 := pow_pos hx _
    constructor
    · apply (div_le_iff₀ hx3).mpr
      have h := budgetW_limit_bound (show (0 : ℝ) < 4 by norm_num) hx
      linarith
    · apply (div_le_iff₀ hx3).mpr
      simpa only [mul_comm] using Real.tsum_le_of_sum_range_le (budgetTW_nonneg x) (budgetTW_partial hx)
