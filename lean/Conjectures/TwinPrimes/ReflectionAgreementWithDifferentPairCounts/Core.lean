import Mathlib
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev

namespace R06Rankin
open Real Finset Filter

private theorem log_factors (m : ℕ) (hm : m ≠ 0) :
    ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * log (p : ℝ) = log (m : ℝ) := by
  have he : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self hm
  have he' : (∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p) = (m : ℝ) := by
    exact_mod_cast he
  calc
    _ = ∑ p ∈ m.primeFactors, log ((p : ℝ) ^ m.factorization p) := by
      simp only [Real.log_pow]
    _ = log (∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p) := by
      refine (Real.log_prod ?_).symm
      intro p hp
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
    _ = _ := by rw [he']

private theorem legendre_lower {p n : ℕ} (hp : Nat.Prime p) (hpn : p ≤ n) :
    (n : ℝ) * (log (p : ℝ) / p) ≤ 2 * ((n.factorial.factorization p : ℝ) * log (p : ℝ)) := by
  have hd : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (b := Nat.log p n + 2) (by omega)]
    simpa only [pow_one] using Finset.single_le_sum (f := fun i : ℕ => n / p ^ i)
      (fun i _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p n + 2) by simp)
  have hb : n ≤ 2 * n.factorial.factorization p * p := by
    have h1 := Nat.mul_le_mul_left p hd
    have h2 : p ≤ p * (n / p) := Nat.le_mul_of_pos_right _ (Nat.div_pos hpn hp.pos)
    have h3 := Nat.mod_lt n hp.pos
    have h4 := Nat.div_add_mod n p
    rw [mul_assoc, Nat.mul_comm (n.factorial.factorization p)]
    omega
  have hb' : (n : ℝ) ≤ 2 * (n.factorial.factorization p : ℝ) * p := by exact_mod_cast hb
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  calc
    _ = (n : ℝ) / p * log (p : ℝ) := by ring
    _ ≤ 2 * (n.factorial.factorization p : ℝ) * log (p : ℝ) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hp').mpr hb') (Real.log_natCast_nonneg p)
    _ = _ := by ring

theorem prime_log_sum_le (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (y : ℝ) (hy : 0 ≤ y) (ht : ∀ p ∈ S, log (p : ℝ) ≤ y) :
    ∑ p ∈ S, log (p : ℝ) / p ≤ 2 * y := by
  let n := ⌊exp y⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_exp_iff.mpr hy)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hpn : ∀ p ∈ S, p ≤ n := by
    intro p hp
    exact Nat.le_floor ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr (hS p hp).pos)).mp (ht p hp))
  have hf : n.factorial ≠ 0 := (Nat.factorial_pos n).ne'
  have hsub : S ⊆ n.factorial.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨hS p hp, (hS p hp).dvd_factorial.mpr (hpn p hp), hf⟩
  have hlog : log (n : ℝ) ≤ y :=
    (Real.log_le_iff_le_exp hn').mpr (Nat.floor_le (Real.exp_pos y).le)
  apply le_of_mul_le_mul_left _ hn'
  calc
    _ ≤ 2 * ∑ p ∈ S, (n.factorial.factorization p : ℝ) * log (p : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum (fun p hp => legendre_lower (hS p hp) (hpn p hp))
    _ ≤ 2 * ∑ p ∈ n.factorial.primeFactors, (n.factorial.factorization p : ℝ) * log (p : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    _ = 2 * log (n.factorial : ℝ) := by rw [log_factors _ hf]
    _ ≤ 2 * log ((n : ℝ) ^ n) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos n)) (by exact_mod_cast Nat.factorial_le_pow n)
    _ = (n : ℝ) * (2 * log (n : ℝ)) := by rw [Real.log_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by norm_num)) hn'.le

private theorem prime_shell (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (a : ℝ) (ha : 0 < a) (hl : ∀ p ∈ S, a ≤ log (p : ℝ))
    (hh : ∀ p ∈ S, log (p : ℝ) ≤ 2 * a) :
    ∑ p ∈ S, (1 : ℝ) / p ≤ 4 := by
  apply le_of_mul_le_mul_left _ ha
  calc
    _ ≤ ∑ p ∈ S, log (p : ℝ) / p := by
      rw [Finset.mul_sum]
      refine sum_le_sum ?_
      intro p hp
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (hl p hp) (Nat.cast_nonneg _)
    _ ≤ 2 * (2 * a) := prime_log_sum_le S hS _ (by positivity) hh
    _ = _ := by ring

private theorem prime_dyadic (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (k : ℕ) (ht : ∀ p ∈ S, log (p : ℝ) ≤ 2 ^ k) :
    ∑ p ∈ S, (1 : ℝ) / p ≤ 4 * ((k : ℝ) + 1) := by
  induction k generalizing S with
  | zero =>
    rw [Nat.cast_zero, zero_add, mul_one]
    apply prime_shell S hS (1 / 2) (by norm_num)
    · intro p hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
      exact le_trans (by linarith only [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) h2)
    · intro p hp
      rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num]
      simpa only [pow_zero] using ht p hp
  | succ k ih =>
    let P := fun p : ℕ => log (p : ℝ) ≤ 2 ^ k
    rw [← Finset.sum_filter_add_sum_filter_not S P]
    have h₁ := ih (S.filter P) (fun p hp => hS p (mem_filter.mp hp).1)
      (fun p hp => (mem_filter.mp hp).2)
    have h₂ := prime_shell (S.filter fun p => ¬ P p) (fun p hp => hS p (mem_filter.mp hp).1)
      (2 ^ k) (by positivity) (fun p hp => le_of_not_ge (mem_filter.mp hp).2)
      (fun p hp => by simpa only [pow_succ'] using ht p (mem_filter.mp hp).1)
    push_cast
    linarith only [h₁, h₂]

theorem prime_reciprocal_sum_le (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L : ℝ) (hL : 0 < L) (hu : 1 ≤ log L) (ht : ∀ p ∈ S, log (p : ℝ) ≤ 2 * L) :
    ∑ p ∈ S, (1 : ℝ) / p ≤ 24 * log L := by
  let k := ⌈4 * log L⌉₊
  have hk : 4 * log L ≤ (k : ℝ) := Nat.le_ceil _
  have hk' : (k : ℝ) < 4 * log L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hb : 2 * L ≤ (2 : ℝ) ^ k := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by norm_num) hL.ne',
      Real.log_pow]
    have hm := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) k)
    linarith only [hm, Real.log_two_lt_d9, hk, hu]
  exact (prime_dyadic S hS k (fun p hp => (ht p hp).trans hb)).trans (by linarith only [hk', hu])

private theorem convex_weight {p u y : ℝ} (hu : 0 < u) (hy : 0 < y)
    (hl : 0 ≤ log p) (hh : log p ≤ y) :
    exp (log p * (log u / y)) ≤ 1 + (u / y) * log p := by
  have h0 : 0 ≤ log p / y := div_nonneg hl hy.le
  have h1 : log p / y ≤ 1 := (div_le_iff₀ hy).mpr (by simpa using hh)
  have hc := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (log u))
    (sub_nonneg.mpr h1) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_log hu] at hc
  rw [show log p * (log u / y) = log p / y * log u by ring]
  refine hc.trans ?_
  rw [show u / y * log p = log p / y * u by ring]
  linarith only [h0]

theorem prime_rankin_sum_le (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L y : ℝ) (hL : 0 < L) (hu : 1 ≤ log L) (hy : 0 < y) (hy' : y ≤ 2 * L)
    (ht : ∀ p ∈ S, log (p : ℝ) ≤ y) :
    ∑ p ∈ S, 16 * exp (log (p : ℝ) * (log (log L) / y)) / p ≤ 416 * log L := by
  have hu' : 0 < log L := by linarith
  have hl := prime_log_sum_le S hS y hy.le ht
  have hr := prime_reciprocal_sum_le S hS L hL hu (fun p hp => (ht p hp).trans hy')
  calc
    _ ≤ 16 * ((∑ p ∈ S, (1 : ℝ) / p) + (log L / y) * ∑ p ∈ S, log (p : ℝ) / p) := by
      rw [Finset.mul_sum S (fun p => log (p : ℝ) / p), ← sum_add_distrib, mul_sum]
      refine sum_le_sum ?_
      intro p hp
      have hw := convex_weight hu' hy (Real.log_natCast_nonneg p) (ht p hp)
      calc
        _ ≤ 16 * (1 + log L / y * log (p : ℝ)) / p := by gcongr
        _ = _ := by ring
    _ ≤ 16 * (24 * log L + (log L / y) * (2 * y)) := by gcongr
    _ = _ := by field_simp; ring

noncomputable def tail (S : Finset ℕ) (R : ℝ) : ℝ :=
  ∑ d ∈ (∏ p ∈ S, p).divisors.filter (fun d : ℕ => R < (d : ℝ)), (d.divisors.card : ℝ) ^ 4 / d

private theorem factor_weight (t : Finset ℕ) (ht : ∀ p ∈ t, Nat.Prime p) (s : ℝ) :
    ((∏ p ∈ t, p).divisors.card : ℝ) ^ 4 / (∏ p ∈ t, p : ℕ) * exp (log (∏ p ∈ t, p : ℕ) * s) =
      ∏ p ∈ t, 16 * exp (log (p : ℝ) * s) / p := by
  have hc : (∏ p ∈ t, p).divisors.card = ∏ _p ∈ t, 2 := by
    rw [← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.isMultiplicative_sigma.map_prod_of_subset_primeFactors
        (∏ p ∈ t, p) t (by rw [Nat.primeFactors_prod ht])]
    refine prod_congr rfl ?_
    intro p hp
    rw [ArithmeticFunction.sigma_zero_apply]
    exact card_eq_two.mpr ⟨1, p, (ht p hp).ne_one.symm, (ht p hp).divisors⟩
  have hn : ∀ p ∈ t, (p : ℝ) ≠ 0 := fun p hp => Nat.cast_ne_zero.mpr (ht p hp).ne_zero
  have hpow : ((2 : ℝ) ^ t.card) ^ 4 = (16 : ℝ) ^ t.card := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [hc, Nat.cast_prod, Nat.cast_prod, Real.log_prod hn, sum_mul, Real.exp_sum,
    Finset.prod_div_distrib, Finset.prod_mul_distrib]
  simp only [Nat.cast_ofNat, prod_const, hpow, div_mul_eq_mul_div]

theorem tail_mul_exp_le (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (R s : ℝ) (hR : 0 < R) (hs : 0 ≤ s) :
    tail S R * exp (log R * s) ≤ exp (∑ p ∈ S, 16 * exp (log (p : ℝ) * s) / p) := by
  let D := (∏ p ∈ S, p).divisors.filter (fun d : ℕ => R < (d : ℝ))
  let g := fun p : ℕ => 16 * exp (log (p : ℝ) * s) / p
  have hsq : Squarefree (∏ p ∈ S, p) := by
    simpa only [Nat.primeFactors_prod hS] using Nat.squarefree_prod_primeFactors (∏ p ∈ S, p)
  have hfac : ∀ d ∈ D, d.primeFactors ⊆ S ∧ (∏ p ∈ d.primeFactors, p) = d ∧ R < (d : ℝ) := by
    intro d hd
    obtain ⟨hm, hr⟩ := mem_filter.mp hd
    obtain ⟨hdv, hn⟩ := Nat.mem_divisors.mp hm
    have hu := Nat.primeFactors_mono hdv hn
    rw [Nat.primeFactors_prod hS] at hu
    have hf : Squarefree d := by
      intro x hx
      exact hsq x (dvd_trans hx hdv)
    exact ⟨hu, Nat.prod_primeFactors_of_squarefree hf, hr⟩
  have hinj : Set.InjOn Nat.primeFactors ↑D := by
    intro a ha b hb hab
    exact (hfac a ha).2.1.symm.trans ((congrArg (fun t : Finset ℕ => ∏ p ∈ t, p) hab).trans
      (hfac b hb).2.1)
  have hsub : D.image Nat.primeFactors ⊆ S.powerset := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr (hfac d hd).1
  have hg : ∀ p, 0 ≤ g p := by intro p; dsimp [g]; positivity
  calc
    _ ≤ ∑ t ∈ S.powerset, ∏ p ∈ t, g p := by
      unfold tail
      rw [sum_mul]
      refine sum_le_sum_of_injOn Nat.primeFactors hinj hsub ?_ ?_
      · intro d hd
        obtain ⟨_, he, hgt⟩ := hfac d hd
        have hw := factor_weight d.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) s
        rw [he] at hw
        refine le_trans ?_ hw.le
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (Real.log_le_log hR hgt.le) hs)) (by positivity)
      · exact fun _ _ _ => prod_nonneg (fun i _ => hg i)
    _ = ∏ p ∈ S, (1 + g p) := (prod_one_add S).symm
    _ ≤ _ := Real.prod_one_add_le_exp_sum S hg

set_option maxHeartbeats 800000 in
theorem tail_bound (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (N : ℕ) (A : ℝ) (hN : 1 < N) (hu : 1 < log (log (N : ℝ)))
    (hroot : 200 * (A + 416) ≤ √(log (log (log (N : ℝ)))))
    (ht : ∀ p ∈ S, (p : ℝ) ≤ exp (2 * log (N : ℝ) * √(log (log (log (N : ℝ)))) / log (log (N : ℝ)))) :
    tail S ((N : ℝ) ^ (1 / 100 : ℝ)) ≤ 1 / log (N : ℝ) ^ A := by
  let L := log (N : ℝ)
  let u := log L
  let v := log u
  let y := 2 * L * √v / u
  let R := (N : ℝ) ^ (1 / 100 : ℝ)
  have hN' : 1 < (N : ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by linarith only [hN']
  have hL : 0 < L := Real.log_pos hN'
  change 1 < u at hu
  have hu0 : 0 < u := by linarith only [hu]
  have hv : 0 < v := Real.log_pos hu
  have hv' : 0 < √v := Real.sqrt_pos_of_pos hv
  have hys : √v ≤ u := Real.sqrt_le_iff.mpr ⟨hu0.le,
    (Real.log_le_sub_one_of_pos hu0).trans (by nlinarith only [hu])⟩
  have hy : 0 < y := by dsimp [y]; positivity
  have hy' : y ≤ 2 * L := (div_le_iff₀ hu0).mpr (mul_le_mul_of_nonneg_left hys (by positivity))
  have hR : 0 < R := Real.rpow_pos_of_pos hN0 _
  have ht' : ∀ p ∈ S, log (p : ℝ) ≤ y := fun p hp =>
    (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (hS p hp).pos)).mpr (ht p hp)
  have he : log R * (v / y) = u * √v / 200 := by
    dsimp [R]
    rw [Real.log_rpow hN0]
    change (1 / 100 : ℝ) * L * (v / (2 * L * √v / u)) = _
    field_simp
    nlinarith only [Real.sq_sqrt hv.le]
  have hb : tail S R * exp (log R * (v / y)) ≤ exp (416 * u) :=
    (tail_mul_exp_le S hS R (v / y) hR (div_nonneg hv.le hy.le)).trans
      (Real.exp_le_exp.mpr (prime_rankin_sum_le S hS L y hL hu.le hy hy' ht'))
  change 200 * (A + 416) ≤ √v at hroot
  calc
    tail S R ≤ exp (416 * u) / exp (log R * (v / y)) := (le_div_iff₀ (Real.exp_pos _)).mpr hb
    _ = exp (416 * u - u * √v / 200) := by rw [← Real.exp_sub, he]
    _ ≤ exp (0 - u * A) := by
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left hroot hu0.le]
    _ = 1 / L ^ A := by rw [Real.exp_sub, Real.exp_zero, Real.rpow_def_of_pos hL]

theorem rankin_uniform (A : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      let L := log (N : ℝ)
      let u := log L
      let v := log u
      let z := exp (2 * L * √v / u)
      let R := (N : ℝ) ^ (1 / 100 : ℝ)
      ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, (p : ℝ) ≤ z) → tail S R ≤ 1 / L ^ A := by
  have hL : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := Real.tendsto_log_atTop.comp hL
  have hv := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hu)
  filter_upwards [eventually_gt_atTop (1 : ℕ), hu.eventually (eventually_gt_atTop 1),
    hv.eventually_ge_atTop (200 * (A + 416))] with N hN hu' hv'
  exact fun S hS ht => tail_bound S hS N A hN hu' hv' ht

theorem rankin_estimate (A : ℝ) (_hA : 0 < A) :
    ∀ᶠ N : ℕ in atTop,
      let L := log (N : ℝ)
      let u := log L
      let v := log u
      let z := exp (2 * L * √v / u)
      let R := (N : ℝ) ^ (1 / 100 : ℝ)
      (∑ d ∈ (∏ p ∈ (Icc 2 ⌊z⌋₊).filter Nat.Prime, p).divisors.filter (fun d : ℕ => R < (d : ℝ)),
        (d.divisors.card : ℝ) ^ 4 / d) ≤ 1 / L ^ A := by
  filter_upwards [rankin_uniform A] with N hn
  let z := exp (2 * log (N : ℝ) * √(log (log (log (N : ℝ)))) / log (log (N : ℝ)))
  refine hn ((Icc 2 ⌊z⌋₊).filter Nat.Prime) (fun _ hp => (mem_filter.mp hp).2) ?_
  intro p hp
  exact (Nat.le_floor_iff (Real.exp_pos _).le).mp (mem_Icc.mp (mem_filter.mp hp).1).2

end R06Rankin

namespace TwinR06Trunc

open Finset
noncomputable section

def trunc (P : ℕ) (R : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) ≤ R),
    if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0

def rough (P n : ℕ) : ℝ := if Nat.Coprime P n then 1 else 0

theorem rough_eq_sum (P n : ℕ) :
    rough P n = ∑ d ∈ (P.gcd n).divisors, (ArithmeticFunction.moebius d : ℝ) := by
  rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta]
  simp only [rough, Nat.coprime_iff_gcd_eq_one, ArithmeticFunction.one_apply,
    Int.cast_ite, Int.cast_one, Int.cast_zero]

theorem trunc_eq_sum {P : ℕ} (hP : 1 ≤ P) (R : ℝ) (n : ℕ) :
    trunc P R n = ∑ d ∈ (P.gcd n).divisors.filter (fun d : ℕ => (d : ℝ) ≤ R),
      (ArithmeticFunction.moebius d : ℝ) := by
  unfold trunc
  rw [← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext d
  simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨⟨hdP, _⟩, hR⟩, hdn⟩
    exact ⟨⟨⟨hdP, hdn⟩, (Nat.gcd_pos_of_pos_left n hP).ne'⟩, hR⟩
  · rintro ⟨⟨⟨hdP, hdn⟩, _⟩, hR⟩
    exact ⟨⟨⟨hdP, Nat.ne_of_gt hP⟩, hR⟩, hdn⟩

theorem error_eq_sum {P : ℕ} (hP : 1 ≤ P) (R : ℝ) (n : ℕ) :
    rough P n - trunc P R n =
      ∑ d ∈ (P.gcd n).divisors.filter (fun d : ℕ => R < (d : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) := by
  rw [rough_eq_sum, trunc_eq_sum hP]
  apply sub_eq_iff_eq_add.mpr
  simpa only [not_le, add_comm] using
    (sum_filter_add_sum_filter_not (P.gcd n).divisors (fun d : ℕ => (d : ℝ) ≤ R)
      (fun d : ℕ => (ArithmeticFunction.moebius d : ℝ))).symm

theorem error_eq_zero {P n : ℕ} {R : ℝ} (hP : 1 ≤ P) (h : (P.gcd n : ℝ) ≤ R) :
    rough P n - trunc P R n = 0 := by
  rw [error_eq_sum hP]
  apply sum_eq_zero
  intro d hd
  obtain ⟨hd, hlt⟩ := mem_filter.mp hd
  have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n hP) (Nat.mem_divisors.mp hd).1
  exact (hlt.not_ge ((Nat.cast_le.mpr hle).trans h)).elim

theorem abs_error_le {P : ℕ} (hP : 1 ≤ P) (R : ℝ) (n : ℕ) :
    |rough P n - trunc P R n| ≤ ((P.gcd n).divisors.card : ℝ) := by
  rw [error_eq_sum hP]
  let S := (P.gcd n).divisors.filter (fun d : ℕ => R < (d : ℝ))
  calc
    _ ≤ ∑ d ∈ S, |(ArithmeticFunction.moebius d : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ S, (1 : ℝ) := by
      refine sum_le_sum fun d _ => ?_
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    _ = (S.card : ℝ) := by simp
    _ ≤ _ := Nat.cast_le.mpr (card_filter_le _ _)

theorem error_four_le_charge {P : ℕ} (hP : 1 ≤ P) (R : ℝ) (n : ℕ) :
    |rough P n - trunc P R n| ^ 4 ≤
      ∑ d ∈ P.divisors.filter (fun d : ℕ => R < (d : ℝ)),
        if d ∣ n then (d.divisors.card : ℝ) ^ 4 else 0 := by
  have hn (d : ℕ) : 0 ≤ if d ∣ n then (d.divisors.card : ℝ) ^ 4 else 0 := by
    split <;> positivity
  by_cases h : (P.gcd n : ℝ) ≤ R
  · rw [error_eq_zero hP h, abs_zero, zero_pow (by decide : 4 ≠ 0)]
    exact sum_nonneg (fun d _ => hn d)
  have hmem : P.gcd n ∈ P.divisors.filter (fun d : ℕ => R < (d : ℝ)) :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left P n, Nat.ne_of_gt hP⟩, not_le.mp h⟩
  have hc := single_le_sum (f := fun d : ℕ => if d ∣ n then (d.divisors.card : ℝ) ^ 4 else 0)
    (fun d _ => hn d) hmem
  rw [if_pos (Nat.gcd_dvd_right P n)] at hc
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_error_le hP R n) 4).trans hc

theorem card_multiples_le (M : ℕ) {d : ℕ} (hd : 0 < d) :
    ((Icc 1 M).filter (fun n => d ∣ n)).card ≤ M / d := by
  have hc : ((Icc 1 M).filter (fun n => d ∣ n)).card ≤ (Icc 1 (M / d)).card := by
    apply card_le_card_of_injOn (fun n => n / d)
    · intro n hn
      obtain ⟨hn, hdvd⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnM⟩ := mem_Icc.mp hn
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hd, Nat.div_le_div_right hnM⟩
    · intro x hx y hy h
      change x / d = y / d at h
      have hmul := congrArg (· * d) h
      rwa [Nat.div_mul_cancel (mem_filter.mp hx).2, Nat.div_mul_cancel (mem_filter.mp hy).2] at hmul
  simpa [Nat.card_Icc] using hc

theorem sum_error_four_le {P : ℕ} (hP : 1 ≤ P) (R : ℝ) (M : ℕ) :
    (∑ n ∈ Icc 1 M, |rough P n - trunc P R n| ^ 4) ≤
      (M : ℝ) * ∑ d ∈ P.divisors.filter (fun d : ℕ => R < (d : ℝ)),
        (d.divisors.card : ℝ) ^ 4 / (d : ℝ) := by
  refine (sum_le_sum (fun n _ => error_four_le_charge hP R n)).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hdpos := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
  have hc : (((Icc 1 M).filter (fun n => d ∣ n)).card : ℝ) ≤ (M : ℝ) / d :=
    (Nat.cast_le.mpr (card_multiples_le M hdpos)).trans Nat.cast_div_le
  calc
    _ ≤ (M : ℝ) / d * (d.divisors.card : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [div_mul_eq_mul_div, mul_div_assoc]

theorem error_sq_le_four {P : ℕ} (hP : 1 ≤ P) (R : ℝ) (n : ℕ) :
    (rough P n - trunc P R n) ^ 2 ≤ |rough P n - trunc P R n| ^ 4 := by
  have hi (a : ℤ) : (a : ℝ) ^ 2 ≤ |(a : ℝ)| ^ 4 := by
    by_cases ha : a = 0
    · simp [ha]
    have hone : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
    rw [← sq_abs]
    exact pow_le_pow_right₀ hone (by decide : 2 ≤ 4)
  rw [error_eq_sum hP, ← Int.cast_sum]
  exact hi _

theorem product_sq_le_four {P Q : ℕ} {R S : ℝ} (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hR : 1 ≤ R) (hS : 1 ≤ S) (n m : ℕ) :
    (rough P n * rough Q m - trunc P R n * trunc Q S m) ^ 2 ≤
      |rough P n - trunc P R n| ^ 4 + |rough Q m - trunc Q S m| ^ 4 := by
  by_cases hn : P.Coprime n
  · have he := error_eq_zero (n := n) (R := R) hP (by simpa [hn.gcd_eq_one] using hR)
    have hr : rough P n = 1 := if_pos hn
    rw [← sub_eq_zero.mp he, hr, one_mul, one_mul, sub_self, abs_zero,
      zero_pow (by decide : 4 ≠ 0), zero_add]
    exact error_sq_le_four hQ S m
  by_cases hm : Q.Coprime m
  · have he := error_eq_zero (n := m) (R := S) hQ (by simpa [hm.gcd_eq_one] using hS)
    have hr : rough Q m = 1 := if_pos hm
    rw [← sub_eq_zero.mp he, hr, mul_one, mul_one, sub_self, abs_zero,
      zero_pow (by decide : 4 ≠ 0), add_zero]
    exact error_sq_le_four hP R n
  have haux (a b : ℝ) : (a * b) ^ 2 ≤ |a| ^ 4 + |b| ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul |a|, pow_mul |b|, sq_abs, sq_abs]
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a * b)]
  simp only [rough, if_neg hn, if_neg hm, zero_mul, zero_sub, neg_sq, abs_neg]
  exact haux _ _

theorem sum_error_four_le_of_injOn {ι : Type*} {s : Finset ι} {f : ι → ℕ} {P M : ℕ}
    (hP : 1 ≤ P) (R : ℝ) (hf : Set.InjOn f ↑s) (hM : ∀ i ∈ s, f i ∈ Icc 1 M) :
    (∑ i ∈ s, |rough P (f i) - trunc P R (f i)| ^ 4) ≤
      (M : ℝ) * ∑ d ∈ P.divisors.filter (fun d : ℕ => R < (d : ℝ)),
        (d.divisors.card : ℝ) ^ 4 / (d : ℝ) := by
  refine le_trans ?_ (sum_error_four_le hP R M)
  refine sum_le_sum_of_injOn f hf ?_ (fun _ _ => le_rfl) (fun _ _ _ => by positivity)
  intro n hn
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
  exact hM i hi

theorem sum_product_sq_le {ι : Type*} {s : Finset ι} {f g : ι → ℕ}
    {P Q M N : ℕ} {R S : ℝ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hS : 1 ≤ S)
    (hf : Set.InjOn f ↑s) (hg : Set.InjOn g ↑s)
    (hM : ∀ i ∈ s, f i ∈ Icc 1 M) (hN : ∀ i ∈ s, g i ∈ Icc 1 N) :
    (∑ i ∈ s, (rough P (f i) * rough Q (g i) - trunc P R (f i) * trunc Q S (g i)) ^ 2) ≤
      (M : ℝ) * (∑ d ∈ P.divisors.filter (fun d : ℕ => R < (d : ℝ)),
        (d.divisors.card : ℝ) ^ 4 / (d : ℝ)) +
      (N : ℝ) * (∑ d ∈ Q.divisors.filter (fun d : ℕ => S < (d : ℝ)),
        (d.divisors.card : ℝ) ^ 4 / (d : ℝ)) := by
  refine (sum_le_sum (fun i _ => product_sq_le_four hP hQ hR hS (f i) (g i))).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (sum_error_four_le_of_injOn hP R hf hM) (sum_error_four_le_of_injOn hQ S hg hN)

theorem sum_reflected_sq_le {s : Finset ℕ} {P M t : ℕ} {R : ℝ}
    (hP : 1 ≤ P) (hR : 1 ≤ R) (hs : s ⊆ Icc 1 M) (ht : ∀ n ∈ s, t - n ∈ Icc 1 M) :
    (∑ n ∈ s, (rough P n * rough P (t - n) - trunc P R n * trunc P R (t - n)) ^ 2) ≤
      2 * (M : ℝ) * ∑ d ∈ P.divisors.filter (fun d : ℕ => R < (d : ℝ)),
        (d.divisors.card : ℝ) ^ 4 / (d : ℝ) := by
  have hf : Set.InjOn (fun n : ℕ => n) ↑s := fun _ _ _ _ h => h
  have hg : Set.InjOn (fun n : ℕ => t - n) ↑s := by
    intro x hx y hy h
    have hx' := (mem_Icc.mp (ht x hx)).1
    have hy' := (mem_Icc.mp (ht y hy)).1
    change t - x = t - y at h
    omega
  rw [mul_assoc, two_mul]
  exact sum_product_sq_le hP hP hR hR hf hg (fun _ h => hs h) ht

theorem weighted_reflected_sq_le {s : Finset ℕ} {P M t : ℕ} {R : ℝ}
    (hP : 1 ≤ P) (hR : 1 ≤ R) (hs : s ⊆ Icc 1 M) (ht : ∀ n ∈ s, t - n ∈ Icc 1 M)
    (w : ℕ → ℝ) :
    (∑ n ∈ s, w n * (rough P n * rough P (t - n) - trunc P R n * trunc P R (t - n))) ^ 2 ≤
      (∑ n ∈ s, w n ^ 2) * (2 * (M : ℝ) * ∑ d ∈ P.divisors.filter (fun d : ℕ => R < (d : ℝ)),
        (d.divisors.card : ℝ) ^ 4 / (d : ℝ)) := by
  refine (sum_mul_sq_le_sq_mul_sq s w _).trans ?_
  exact mul_le_mul_of_nonneg_left (sum_reflected_sq_le hP hR hs ht) (sum_nonneg fun _ _ => sq_nonneg _)

end
end TwinR06Trunc

namespace Ref06Proj

open Finset
open scoped RealInnerProductSpace

noncomputable def clamp (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem clamp_abs (x : ℝ) : |clamp x| ≤ 1 := by
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp_dist {s : ℝ} (hs : |s| ≤ 1) (x : ℝ) : |clamp x - s| ≤ |x - s| := by
  obtain ⟨hl, hu⟩ := abs_le.mp hs
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr ?_, sub_le_iff_le_add'.mpr ?_⟩
  · exact max_le (hl.trans (le_add_of_nonneg_left (abs_nonneg _)))
      ((min_le_right _ _).trans (sub_le_iff_le_add.mp (le_abs_self _)))
  · rw [← sub_le_iff_le_add]
    exact le_max_of_le_right (le_min (le_trans (sub_le_self _ (abs_nonneg _)) hu)
      (sub_le_comm.mp (by rw [abs_sub_comm]; exact le_abs_self _)))

theorem clamp_excess (x : ℝ) : |clamp x - x| ≤ max 0 (|x| - 1) := by
  unfold clamp
  rcases le_total x (-1) with hx | hx
  · rw [max_eq_left ((min_le_right _ _).trans hx), abs_of_nonneg (sub_nonneg.mpr hx),
      abs_of_nonpos (by linarith : x ≤ 0)]
    exact le_max_of_le_right (by linarith)
  rcases le_total x 1 with hy | hy
  · rw [min_eq_right hy, max_eq_right hx, sub_self, abs_zero]
    exact le_max_left _ _
  · rw [min_eq_left hy, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
      abs_of_nonpos (sub_nonpos.mpr hy), abs_of_nonneg (by linarith : 0 ≤ x)]
    exact le_max_of_le_right (by linarith)

theorem excess_le_sq {δ : ℝ} (hd : 0 < δ) (w : ℝ) :
    max 0 (|w| - δ) ≤ w ^ 2 / δ := by
  refine max_le (div_nonneg (sq_nonneg _) hd.le) ((le_div_iff₀ hd).mpr ?_)
  nlinarith only [sq_abs w, sq_nonneg (|w| - δ), mul_nonneg hd.le (abs_nonneg w)]

theorem clamp_move {δ s : ℝ} (hd : 0 < δ) (hu : δ < 1) (hs : |s| ≤ 1) (w : ℝ) :
    |clamp ((1 - δ) * (s - w)) - s| ≤ δ + |w| := by
  refine (clamp_dist hs _).trans ?_
  rw [show (1 - δ) * (s - w) - s = -(δ * s + (1 - δ) * w) by ring, abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hd, abs_of_pos (sub_pos.mpr hu)]
  exact add_le_add (mul_le_of_le_one_right hd.le hs)
    (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hd.le))

theorem clamp_error {δ s : ℝ} (hd : 0 < δ) (hu : δ < 1) (hs : |s| ≤ 1) (w : ℝ) :
    |clamp ((1 - δ) * (s - w)) - (1 - δ) * (s - w)| ≤ w ^ 2 / δ := by
  refine (clamp_excess _).trans ((max_le_max le_rfl ?_).trans (excess_le_sq hd w))
  have hsw : |s - w| ≤ 1 + |w| := by
    refine le_trans ?_ (add_le_add_left hs |w|)
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le s 0 w
  rw [abs_mul, abs_of_pos (sub_pos.mpr hu)]
  nlinarith only [mul_le_mul_of_nonneg_left hsw (sub_nonneg.mpr hu.le),
    mul_nonneg hd.le (abs_nonneg w)]

variable {ι : Type*}

noncomputable def sign (ω : ι → Bool) (i : ι) : ℝ := if ω i then 1 else -1

theorem sign_abs (ω : ι → Bool) (i : ι) : |sign ω i| = 1 := by
  unfold sign
  split <;> simp

noncomputable def correction (δ : ℝ) (ξ w : ι → ℝ) (i : ι) : ℝ :=
  clamp ((1 - δ) * (ξ i - w i))

theorem correction_abs (δ : ℝ) (ξ w : ι → ℝ) (i : ι) : |correction δ ξ w i| ≤ 1 :=
  clamp_abs _

variable [Fintype ι]

theorem correction_move {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) {ξ : ι → ℝ}
    (hs : ∀ i, |ξ i| ≤ 1) (w : ι → ℝ) :
    ∑ i, |correction δ ξ w i - ξ i| ≤
      δ * (Fintype.card ι : ℝ) + Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, w i ^ 2) := by
  calc
    _ ≤ ∑ i, (δ + |w i|) := sum_le_sum fun i _ => clamp_move hd hu (hs i) (w i)
    _ = δ * (Fintype.card ι : ℝ) + ∑ i, |w i| := by simp [sum_add_distrib, mul_comm]
    _ ≤ _ := by
      refine add_le_add le_rfl ?_
      simpa using Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : ι => (1 : ℝ)) (fun i => |w i|)

theorem correction_error {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) {ξ : ι → ℝ}
    (hs : ∀ i, |ξ i| ≤ 1) (w : ι → ℝ) :
    ∑ i, |correction δ ξ w i - (1 - δ) * (ξ i - w i)| ≤ (∑ i, w i ^ 2) / δ := by
  rw [sum_div]
  exact sum_le_sum fun i _ => clamp_error hd hu (hs i) (w i)

theorem correction_test {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) {ξ : ι → ℝ}
    (hs : ∀ i, |ξ i| ≤ 1) (w v : ι → ℝ) {B : ℝ} (hv : ∀ i, |v i| ≤ B) :
    |∑ i, correction δ ξ w i * v i| ≤
      |∑ i, (ξ i - w i) * v i| + B * (∑ i, w i ^ 2) / δ := by
  let a := ∑ i, (ξ i - w i) * v i
  have h : |(1 - δ) * a| ≤ |a| := by
    rw [abs_mul, abs_of_pos (sub_pos.mpr hu)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hd.le)
  have he : (∑ i, correction δ ξ w i * v i) = (1 - δ) * a +
      ∑ i, (correction δ ξ w i - (1 - δ) * (ξ i - w i)) * v i := by
    unfold a
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add h ((abs_sum_le_sum_abs _ _).trans ?_))
  rw [mul_sum, sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul, mul_div_assoc, mul_comm B]
  exact mul_le_mul (clamp_error hd hu (hs i) (w i)) (hv i) (abs_nonneg _)
    (div_nonneg (sq_nonneg _) hd.le)

noncomputable def project (E : Submodule ℝ (EuclideanSpace ℝ ι)) (ξ : ι → ℝ) : ι → ℝ :=
  (E.starProjection (WithLp.toLp 2 ξ)).ofLp

theorem inner_as_sum (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

theorem residual_identity (E : Submodule ℝ (EuclideanSpace ℝ ι)) (ξ v : ι → ℝ) :
    (∑ i, (ξ i - project E ξ i) * v i) = ∑ i, ξ i * (v i - project E v i) := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 ξ
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have h : ⟪x - E.starProjection x, y⟫ = ⟪x, y - E.starProjection y⟫ := by
    rw [inner_sub_left, inner_sub_right, E.inner_starProjection_left_eq_right]
  rw [inner_as_sum, inner_as_sum] at h
  exact h

theorem residual_min (E : Submodule ℝ (EuclideanSpace ℝ ι)) (v e : ι → ℝ)
    (he : (WithLp.toLp 2 e : EuclideanSpace ℝ ι) ∈ E) :
    (∑ i, (v i - project E v i) ^ 2) ≤ ∑ i, (v i - e i) ^ 2 := by
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  let z : E := ⟨WithLp.toLp 2 e, he⟩
  have h : ‖y - E.starProjection y‖ ≤ ‖y - (z : EuclideanSpace ℝ ι)‖ := by
    rw [Submodule.starProjection_minimal]
    refine ciInf_le ?_ z
    exact ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2
  exact h2

theorem exists_residual (E : Submodule ℝ (EuclideanSpace ℝ ι)) (v : ι → ℝ) {R : ℝ}
    (h : ∃ e : ι → ℝ, (WithLp.toLp 2 e : EuclideanSpace ℝ ι) ∈ E ∧
      (∑ i, (v i - e i) ^ 2) ≤ R) :
    ∃ v' : ι → ℝ, (∑ i, v' i ^ 2) ≤ R ∧ ∀ ξ : ι → ℝ,
      (∑ i, (ξ i - project E ξ i) * v i) = ∑ i, ξ i * v' i := by
  obtain ⟨e, he, hR⟩ := h
  exact ⟨fun i => v i - project E v i, (residual_min E v e he).trans hR,
    fun ξ => residual_identity E ξ v⟩

theorem exists_corrected_test (E : Submodule ℝ (EuclideanSpace ℝ ι)) (v : ι → ℝ)
    {R B : ℝ} (hv : ∀ i, |v i| ≤ B)
    (h : ∃ e : ι → ℝ, (WithLp.toLp 2 e : EuclideanSpace ℝ ι) ∈ E ∧
      (∑ i, (v i - e i) ^ 2) ≤ R) :
    ∃ v' : ι → ℝ, (∑ i, v' i ^ 2) ≤ R ∧ ∀ ξ : ι → ℝ, (∀ i, |ξ i| ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ < 1 →
      |∑ i, correction δ ξ (project E ξ) i * v i| ≤
        |∑ i, ξ i * v' i| + B * (∑ i, project E ξ i ^ 2) / δ := by
  obtain ⟨v', hsq, heq⟩ := exists_residual E v h
  refine ⟨v', hsq, fun ξ hs δ hd hu => ?_⟩
  rw [← heq ξ]
  exact correction_test hd hu hs (project E ξ) v hv

theorem projection_energy (E : Submodule ℝ (EuclideanSpace ℝ ι)) (ξ : ι → ℝ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) :
    (∑ i, project E ξ i ^ 2) = ∑ j, (∑ i, ξ i * (b j : EuclideanSpace ℝ ι) i) ^ 2 := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 ξ
  let y := E.orthogonalProjectionOnto x
  calc
    _ = ‖E.starProjection x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
    _ = ‖y‖ ^ 2 := by rw [Submodule.starProjection_apply]; rfl
    _ = ∑ j, ⟪y, b j⟫ * ⟪b j, y⟫ := by rw [b.sum_inner_mul_inner, real_inner_self_eq_norm_sq]
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      have h : ⟪y, b j⟫ = ∑ i, ξ i * (b j : EuclideanSpace ℝ ι) i :=
        (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (b j) x).trans
          (inner_as_sum x (b j))
      rw [real_inner_comm y (b j), h, sq]

variable [DecidableEq ι]

theorem sum_sign_pair (i j : ι) :
    (∑ ω : ι → Bool, sign ω i * sign ω j) =
      if i = j then (Fintype.card (ι → Bool) : ℝ) else 0 := by
  by_cases hij : i = j
  · subst j
    simp [← sq, ← sq_abs, sign_abs]
  rw [ite_eq_right hij]
  let flip := fun (ω : ι → Bool) (k : ι) => if k = i then !(ω k) else ω k
  have hflip : Function.Involutive flip := by
    intro ω
    funext k
    by_cases hk : k = i <;> simp [flip, hk]
  have hneg (ω : ι → Bool) : sign (flip ω) i = -sign ω i := by
    cases h : ω i <;> simp [sign, flip, h]
  have hfix (ω : ι → Bool) : sign (flip ω) j = sign ω j := by simp [sign, flip, Ne.symm hij]
  have h := Equiv.sum_comp (hflip.toPerm flip) (fun ω => sign ω i * sign ω j)
  change (∑ ω, sign (flip ω) i * sign (flip ω) j) = ∑ ω, sign ω i * sign ω j at h
  simp only [hneg, hfix, neg_mul, sum_neg_distrib] at h
  linarith only [h]

theorem sum_sign_test_sq (v : ι → ℝ) :
    (∑ ω : ι → Bool, (∑ i, sign ω i * v i) ^ 2) =
      (Fintype.card (ι → Bool) : ℝ) * ∑ i, v i ^ 2 := by
  calc
    _ = ∑ i, ∑ j, ∑ ω : ι → Bool, (sign ω i * sign ω j) * (v i * v j) := by
      simp only [sq, sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun ω _ => by ring
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [← sum_mul, sum_sign_pair, ite_mul, zero_mul]
      simp [sq]

theorem sum_residual_test_sq_le (E : Submodule ℝ (EuclideanSpace ℝ ι)) (v : ι → ℝ) {R : ℝ}
    (h : ∃ e : ι → ℝ, (WithLp.toLp 2 e : EuclideanSpace ℝ ι) ∈ E ∧
      (∑ i, (v i - e i) ^ 2) ≤ R) :
    (∑ ω : ι → Bool, (∑ i, (sign ω i - project E (sign ω) i) * v i) ^ 2) ≤
      (Fintype.card (ι → Bool) : ℝ) * R := by
  obtain ⟨v', hsq, heq⟩ := exists_residual E v h
  simp_rw [heq, sum_sign_test_sq]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

theorem sum_project_energy (E : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (∑ ω : ι → Bool, ∑ i, project E (sign ω) i ^ 2) =
      (Fintype.card (ι → Bool) : ℝ) * Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  simp_rw [fun ω : ι → Bool => projection_energy E (sign ω) b]
  rw [sum_comm]
  have hb (j : Fin (Module.finrank ℝ E)) :
      (∑ i, (b j : EuclideanSpace ℝ ι) i ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    change ‖b j‖ ^ 2 = 1
    rw [b.orthonormal.norm_eq_one, one_pow]
  simp_rw [sum_sign_test_sq, hb]
  simp [mul_comm]

theorem avg_project_energy (E : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (∑ ω : ι → Bool, ∑ i, project E (sign ω) i ^ 2) / (Fintype.card (ι → Bool) : ℝ) =
      Module.finrank ℝ E := by
  have hc : (0 : ℝ) < Fintype.card (ι → Bool) := by exact_mod_cast Fintype.card_pos
  rw [sum_project_energy, mul_comm, mul_div_cancel_right₀ _ hc.ne']

end Ref06Proj

namespace Ref06Max

open Finset
open scoped BigOperators

noncomputable section

variable {ι α : Type*}

def rad (b : Bool) : ℝ := if b then 1 else -1

theorem rad_not (b : Bool) : rad (!b) = -rad b := by cases b <;> simp [rad]

theorem rad_sq (b : Bool) : rad b ^ 2 = 1 := by cases b <;> norm_num [rad]

def flipAt (P : ι → Prop) [DecidablePred P] : (ι → Bool) ≃ (ι → Bool) where
  toFun w i := if P i then !(w i) else w i
  invFun w i := if P i then !(w i) else w i
  left_inv w := by funext i; by_cases h : P i <;> simp [h]
  right_inv w := by funext i; by_cases h : P i <;> simp [h]

theorem flipAt_apply (P : ι → Prop) [DecidablePred P] (w : ι → Bool) (i : ι) :
    flipAt P w i = if P i then !(w i) else w i := rfl

def step (c : ι × ι → ℝ) (w : ι → Bool) (p : ι × ι) : ℝ :=
  c p * rad (w p.1) * rad (w p.2)

theorem step_sq (c : ι × ι → ℝ) (w : ι → Bool) (p : ι × ι) :
    step c w p ^ 2 = c p ^ 2 := by simp [step, mul_pow, rad_sq]

def rising (f : α → ℝ) : List α → ℝ
  | [] => 0
  | p :: l => max 0 (f p + rising f l)

theorem rising_congr {f g : α → ℝ} {l : List α} (h : ∀ p ∈ l, f p = g p) :
    rising f l = rising g l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.forall_mem_cons] at h
    rw [rising, rising, h.1, ih h.2]

theorem take_le_rising (f : α → ℝ) (l : List α) (n : ℕ) :
    ((l.take n).map f).sum ≤ rising f l := by
  induction l generalizing n with
  | nil => simp [rising]
  | cons p l ih =>
    cases n with
    | zero => simp only [List.take_zero, List.map_nil, List.sum_nil, rising]; exact le_max_left _ _
    | succ n =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, rising]
      exact (add_le_add_right (ih n) _).trans (le_max_right _ _)

def apart (p q : ι × ι) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

theorem right_ne_left {l : List (ι × ι)} (hl : l.Pairwise apart)
    (hd : ∀ p ∈ l, p.1 ≠ p.2) : ∀ p ∈ l, ∀ q ∈ l, q.1 ≠ p.2 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.pairwise_cons] at hl
    rw [List.forall_mem_cons] at hd
    simp only [List.forall_mem_cons]
    exact ⟨⟨hd.1, fun q hq => (hl.1 q hq).2.2.1.symm⟩,
      fun p hp => ⟨(hl.1 p hp).2.1, ih hl.2 hd.2 p hp⟩⟩

variable [Fintype ι] [DecidableEq ι]

theorem head_ortho (c : ι × ι → ℝ) (p : ι × ι) (l : List (ι × ι))
    (hp : p.1 ≠ p.2) (hl : ∀ q ∈ l, apart p q) :
    (𝔼 w, step c w p * rising (step c w) l) = 0 := by
  let P := fun i => i = p.1
  let H := fun w => step c w p * rising (step c w) l
  have h : (𝔼 w, H w) = 𝔼 w, -H w := by
    apply Fintype.expect_equiv (flipAt P)
    intro w
    have h₁ : rising (step c (flipAt P w)) l = rising (step c w) l := by
      apply rising_congr
      intro q hq
      simp [step, flipAt_apply, P, (hl q hq).1.symm, (hl q hq).2.1.symm]
    have h₂ : step c (flipAt P w) p = -step c w p := by
      simp [step, flipAt_apply, P, hp.symm, rad_not]
    dsimp only [H]
    rw [h₁, h₂, neg_mul, neg_neg]
  rw [expect_neg_distrib] at h
  change (𝔼 w, H w) = 0
  linarith

theorem max_zero_sq (x y a : ℝ) (hx : x ^ 2 = a ^ 2) :
    (max 0 (x+y))^2 ≤ a^2 + y^2 + 2 * (x*y) := by
  rcases le_total 0 (x+y) with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith [sq_nonneg (x+y)]

theorem rising_energy (c : ι × ι → ℝ) (l : List (ι × ι)) (hl : l.Pairwise apart)
    (hd : ∀ p ∈ l, p.1 ≠ p.2) :
    (𝔼 w, rising (step c w) l ^ 2) ≤ (l.map (fun p => c p ^ 2)).sum := by
  induction l with
  | nil => simp [rising]
  | cons p l ih =>
    rw [List.pairwise_cons] at hl
    rw [List.forall_mem_cons] at hd
    simp only [rising, List.map_cons, List.sum_cons]
    calc
      _ ≤ 𝔼 w, (c p ^ 2 + rising (step c w) l ^ 2 +
          2 * (step c w p * rising (step c w) l)) :=
        expect_le_expect fun w _ => max_zero_sq _ _ _ (step_sq c w p)
      _ ≤ _ := by
        rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, ← mul_expect,
          head_ortho c p l hd.1 hl.1, mul_zero, add_zero]
        exact add_le_add_right (ih hl.2 hd.2) _

def peak (d : ℝ) (f : α → ℝ) (l : List α) : ℝ :=
  (range (l.length+1)).sup' (nonempty_range_iff.mpr (by omega))
    fun n => |d + ((l.take n).map f).sum|

theorem le_peak (d : ℝ) (f : α → ℝ) (l : List α) {n : ℕ} (hn : n ≤ l.length) :
    |d + ((l.take n).map f).sum| ≤ peak d f l :=
  le_sup' (fun j => |d + ((l.take j).map f).sum|) (mem_range.mpr (Nat.lt_succ_of_le hn))

theorem peak_nonneg (d : ℝ) (f : α → ℝ) (l : List α) : 0 ≤ peak d f l :=
  (abs_nonneg _).trans (le_peak d f l (Nat.zero_le _))

theorem peak_sq_le (d : ℝ) (f : α → ℝ) (l : List α) :
    peak d f l ^ 2 ≤ (d + rising f l)^2 + (-d + rising (fun p => -f p) l)^2 := by
  obtain ⟨n, _, hn⟩ := exists_mem_eq_sup' (s := range (l.length+1))
    (nonempty_range_iff.mpr (by omega)) (fun n => |d + ((l.take n).map f).sum|)
  unfold peak
  rw [hn, sq_abs]
  have h := take_le_rising f l n
  have hh : -((l.take n).map f).sum ≤ rising (fun p => -f p) l := by
    rw [List.sum_neg, List.map_map]
    exact take_le_rising (fun p => -f p) l n
  rcases le_total 0 (d + ((l.take n).map f).sum) with hp | hp
  · refine le_trans ?_ (le_add_of_nonneg_right (sq_nonneg _))
    apply sq_le_sq' <;> linarith
  · refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
    apply sq_le_sq' <;> linarith

theorem peak_energy (d : ℝ) (c : ι × ι → ℝ) (l : List (ι × ι)) (hl : l.Pairwise apart)
    (hd : ∀ p ∈ l, p.1 ≠ p.2) :
    (𝔼 w, peak d (step c w) l ^ 2) ≤
      2 * d ^ 2 + 2 * (l.map (fun p => c p ^ 2)).sum := by
  classical
  let P := fun i => ∃ p ∈ l, p.1 = i
  have hsym : (𝔼 w, (-d + rising (fun p => -step c w p) l)^2) =
      𝔼 w, (-d + rising (step c w) l)^2 := by
    apply Fintype.expect_equiv (flipAt P)
    intro w
    have hh : rising (fun p => -step c w p) l = rising (step c (flipAt P w)) l := by
      apply rising_congr
      intro p hp
      have hx : P p.1 := ⟨p, hp, rfl⟩
      have hy : ¬P p.2 := by
        rintro ⟨q, hq, h⟩
        exact right_ne_left hl hd p hp q hq h
      simp [step, flipAt_apply, hx, hy, rad_not]
    rw [hh]
  calc
    _ ≤ 𝔼 w, ((d + rising (step c w) l)^2 +
        (-d + rising (fun p => -step c w p) l)^2) :=
      expect_le_expect fun w _ => peak_sq_le d (step c w) l
    _ = 𝔼 w, (2 * d ^ 2 + 2 * rising (step c w) l ^ 2) := by
      rw [expect_add_distrib, hsym, ← expect_add_distrib]
      apply expect_congr rfl
      intro w _
      ring
    _ ≤ _ := by
      rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (rising_energy c l hl hd) (by norm_num)) _

theorem maximal_pairs (c : ι × ι → ℝ) (l : List (ι × ι)) (hl : l.Pairwise apart)
    (hd : ∀ p ∈ l, p.1 ≠ p.2) :
    (𝔼 w, ((range (l.length + 1)).sup' (nonempty_range_iff.mpr (by omega))
      fun n => |((l.take n).map (step c w)).sum|)^2) ≤ 2 * (l.map (fun p => c p ^ 2)).sum := by
  simpa [peak] using peak_energy 0 c l hl hd

theorem take_kept (P : α → Prop) [DecidablePred P] (f : α → ℝ) (l : List α)
    (h : l.Pairwise (fun p q => P q → P p)) :
    ∃ n ≤ l.length, (l.map (fun p => if P p then f p else 0)).sum = ((l.take n).map f).sum := by
  induction l with
  | nil => exact ⟨0, le_rfl, rfl⟩
  | cons p l ih =>
    rw [List.pairwise_cons] at h
    by_cases hp : P p
    · obtain ⟨n, hn, he⟩ := ih h.2
      exact ⟨n+1, Nat.succ_le_succ hn, by simp only [List.map_cons, List.sum_cons, ite_eq_left hp,
        List.take_succ_cons, he]⟩
    · refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [List.take_zero, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons,
        ite_eq_right hp, zero_add]
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
      exact ite_eq_right (mt (h.1 q hq) hp)

theorem order_pairs {W : Finset ℕ} (s : Finset (↥W × ↥W)) :
    ∃ l : List (↥W × ↥W), l.toFinset = s ∧ l.Nodup ∧ l.Pairwise (fun p q => q.1 ≤ p.1) := by
  classical
  let r := fun p q : ↥W × ↥W => toLex q ≤ toLex p
  let : IsTrans _ r := ⟨fun _ _ _ h k => le_trans k h⟩
  let : Std.Antisymm r := ⟨fun _ _ h k => toLex.injective (le_antisymm k h)⟩
  let : Std.Total r := ⟨fun p q => le_total (toLex q) (toLex p)⟩
  refine ⟨s.sort r, s.sort_toFinset r, s.sort_nodup r, ?_⟩
  exact (s.pairwise_sort r).imp fun {p q} h => (Prod.Lex.le_iff'.mp h).1

def fiber (W : Finset ℕ) (t : ℕ) : Finset (↥W × ↥W) :=
  univ.filter (fun p => p.1.val + p.2.val = t)

def outer (W : Finset ℕ) (t : ℕ) := (fiber W t).filter (fun p => p.1.val < p.2.val)

def center (W : Finset ℕ) (t : ℕ) := (fiber W t).filter (fun p => p.1.val = p.2.val)

def wt (W : Finset ℕ) (a : ℕ → ℝ) (p : ↥W × ↥W) : ℝ := a p.1.val * a p.2.val

def isWindow (W U : Finset ℕ) : Prop :=
  ∀ x y : ↥W, x.val ∈ U → y.val ∈ U → ∀ z : ↥W, x.val ≤ z.val → z.val ≤ y.val → z.val ∈ U

def windows (W : Finset ℕ) : Finset (Finset ℕ) := by
  classical
  exact W.powerset.filter (isWindow W)

theorem mem_windows {W U : Finset ℕ} : U ∈ windows W ↔ U ⊆ W ∧ isWindow W U := by
  classical
  simp [windows]

theorem windows_nonempty (W : Finset ℕ) : (windows W).Nonempty :=
  ⟨∅, mem_windows.mpr ⟨empty_subset _, by simp [isWindow]⟩⟩

def corr (W : Finset ℕ) (a : ℕ → ℝ) (w : ↥W → Bool) (U : Finset ℕ) (t : ℕ) : ℝ :=
  ∑ p ∈ fiber W t, if p.1.val ∈ U ∧ p.2.val ∈ U then step (wt W a) w p else 0

def intervalPeak (W : Finset ℕ) (a : ℕ → ℝ) (w : ↥W → Bool) (t : ℕ) : ℝ :=
  (windows W).sup' (windows_nonempty W) fun U => |corr W a w U t|

theorem split_fiber (W : Finset ℕ) (t : ℕ) (F : ↥W × ↥W → ℝ) (hs : ∀ p, F p = F p.swap) :
    ∑ p ∈ fiber W t, F p = (∑ p ∈ center W t, F p) + 2 * ∑ p ∈ outer W t, F p := by
  have he : (∑ p ∈ fiber W t with p.2.val < p.1.val, F p) =
      ∑ p ∈ fiber W t with p.1.val < p.2.val, F p := by
    apply sum_equiv (Equiv.prodComm _ _)
    · intro p; simp [fiber, Nat.add_comm]
    · exact fun p _ => hs p
  calc
    _ = ∑ p ∈ fiber W t, ((if p.1.val = p.2.val then F p else 0) +
        (if p.1.val < p.2.val then F p else 0) + (if p.2.val < p.1.val then F p else 0)) := by
      apply sum_congr rfl
      intro p _
      rcases lt_trichotomy p.1.val p.2.val with h|h|h
      · simp [h, h.ne, h.not_gt]
      · simp [h]
      · simp [h, h.ne', h.not_gt]
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter, he]
      unfold center outer
      ring

theorem center_sq (W : Finset ℕ) (t : ℕ) (F : ↥W × ↥W → ℝ) :
    (∑ p ∈ center W t, F p)^2 = ∑ p ∈ center W t, F p ^ 2 := by
  rcases (center W t).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · simp [h]
  have he : center W t = {p} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨hp, ?_⟩
    intro q hq
    simp only [center, fiber, mem_filter, mem_univ, true_and] at hp hq
    exact Prod.ext (Subtype.ext (by omega)) (Subtype.ext (by omega))
  simp [he]

theorem outer_mem {W : Finset ℕ} {t : ℕ} {l : List (↥W × ↥W)} (hl : l.toFinset = outer W t)
    {p : ↥W × ↥W} (hp : p ∈ l) : p.1.val + p.2.val = t ∧ p.1.val < p.2.val := by
  have h := List.mem_toFinset.mpr hp
  simpa only [hl, outer, fiber, mem_filter, mem_univ, true_and] using h

theorem outer_apart {W : Finset ℕ} {t : ℕ} {l : List (↥W × ↥W)} (hl : l.toFinset = outer W t)
    (hn : l.Nodup) : l.Pairwise apart := by
  apply hn.pairwise_of_forall_ne
  intro p hp q hq hpq
  obtain ⟨h₁, h₂⟩ := outer_mem hl hp
  obtain ⟨h₃, h₄⟩ := outer_mem hl hq
  have hne : p.1.val ≠ q.1.val := fun h => hpq (Prod.ext (Subtype.ext h) (Subtype.ext (by omega)))
  unfold apart
  simp only [Ne, ← Subtype.val_inj]
  omega

theorem window_take {W U : Finset ℕ} {t : ℕ} (hU : isWindow W U) (F : ↥W × ↥W → ℝ)
    {l : List (↥W × ↥W)} (hl : l.toFinset = outer W t) (hn : l.Nodup)
    (ho : l.Pairwise (fun p q => q.1 ≤ p.1)) :
    ∃ n ≤ l.length, 2 * (∑ p ∈ outer W t, if p.1.val ∈ U ∧ p.2.val ∈ U then F p else 0) =
      ((l.take n).map (fun p => 2 * F p)).sum := by
  let P := fun p : ↥W × ↥W => p.1.val ∈ U ∧ p.2.val ∈ U
  have h : l.Pairwise (fun p q => P q → P p) := by
    apply ho.imp_of_mem
    intro p q hp hq hle hi
    obtain ⟨h₁, h₂⟩ := outer_mem hl hp
    obtain ⟨h₃, _⟩ := outer_mem hl hq
    change q.1.val ≤ p.1.val at hle
    exact ⟨hU q.1 q.2 hi.1 hi.2 p.1 hle (by omega),
      hU q.1 q.2 hi.1 hi.2 p.2 (by omega) (by omega)⟩
  obtain ⟨n, hk, he⟩ := take_kept P (fun p => 2 * F p) l h
  refine ⟨n, hk, ?_⟩
  rw [← he, ← List.sum_toFinset _ hn, hl, mul_sum]
  exact sum_congr rfl fun p _ => by simp [P, mul_ite]

theorem window_center {W U : Finset ℕ} {t : ℕ} (hU : isWindow W U)
    (a : ℕ → ℝ) (w : ↥W → Bool) {q : ↥W × ↥W} (hq : q ∈ fiber W t)
    (hi : q.1.val ∈ U ∧ q.2.val ∈ U) :
    (∑ p ∈ center W t, if p.1.val ∈ U ∧ p.2.val ∈ U then step (wt W a) w p else 0) =
      ∑ p ∈ center W t, wt W a p := by
  apply sum_congr rfl
  intro p hp
  simp only [center, fiber, mem_filter, mem_univ, true_and] at hp hq
  have he : p.1 = p.2 := Subtype.ext hp.2
  have him : p.2.val ∈ U := by
    rcases le_total q.1.val q.2.val with h | h
    · exact hU q.1 q.2 hi.1 hi.2 p.2 (by omega) (by omega)
    · exact hU q.2 q.1 hi.2 hi.1 p.2 (by omega) (by omega)
  rw [he, if_pos ⟨him, him⟩]
  unfold step
  rw [he, mul_assoc, ← pow_two, rad_sq, mul_one]

theorem corr_le_peak (W : Finset ℕ) (a : ℕ → ℝ) (w : ↥W → Bool) (t : ℕ)
    {l : List (↥W × ↥W)} (hl : l.toFinset = outer W t) (hn : l.Nodup)
    (ho : l.Pairwise (fun p q => q.1 ≤ p.1)) {U : Finset ℕ} (hU : isWindow W U) :
    |corr W a w U t| ≤ peak (∑ p ∈ center W t, wt W a p)
      (step (fun p => 2 * wt W a p) w) l := by
  by_cases hex : ∃ q ∈ fiber W t, q.1.val ∈ U ∧ q.2.val ∈ U
  · obtain ⟨q, hq, hi⟩ := hex
    obtain ⟨n, hk, he⟩ := window_take hU (step (wt W a) w) hl hn ho
    have hs : ∀ p : ↥W × ↥W, (if p.1.val ∈ U ∧ p.2.val ∈ U then step (wt W a) w p else 0) =
        (if p.swap.1.val ∈ U ∧ p.swap.2.val ∈ U then step (wt W a) w p.swap else 0) := by
      intro p
      simp only [Prod.fst_swap, Prod.snd_swap, and_comm, step, wt]
      split <;> ring
    have hh : (fun p => 2 * step (wt W a) w p) = step (fun p => 2 * wt W a p) w := by
      funext p; unfold step; ring
    unfold corr
    rw [split_fiber W t _ hs, window_center hU a w hq hi, he, hh]
    exact le_peak _ _ _ hk
  · have hz : corr W a w U t = 0 := by
      apply sum_eq_zero
      exact fun p hp => if_neg (fun h => hex ⟨p, hp, h⟩)
    rw [hz, abs_zero]
    exact peak_nonneg _ _ _

theorem maximal_fiber (W : Finset ℕ) (a : ℕ → ℝ) (t : ℕ) :
    (𝔼 w, intervalPeak W a w t ^ 2) ≤ 4 * ∑ p ∈ fiber W t, wt W a p ^ 2 := by
  obtain ⟨l, hl, hn, ho⟩ := order_pairs (outer W t)
  let b := fun p => 2 * wt W a p
  let d := ∑ p ∈ center W t, wt W a p
  have hd : ∀ p ∈ l, p.1 ≠ p.2 := fun p hp he =>
    (outer_mem hl hp).2.ne (congrArg Subtype.val he)
  calc
    _ ≤ 𝔼 w, peak d (step b w) l ^ 2 := by
      apply expect_le_expect
      intro w _
      obtain ⟨U, hU, he⟩ := exists_mem_eq_sup' (windows_nonempty W) (fun U => |corr W a w U t|)
      unfold intervalPeak
      rw [he]
      exact (sq_le_sq₀ (abs_nonneg _) (peak_nonneg _ _ _)).mpr
        (corr_le_peak W a w t hl hn ho (mem_windows.mp hU).2)
    _ ≤ 2 * d ^ 2 + 2 * (l.map (fun p => b p ^ 2)).sum :=
      peak_energy d b l (outer_apart hl hn) hd
    _ ≤ _ := by
      have hsym : ∀ p : ↥W × ↥W, wt W a p ^ 2 = wt W a p.swap ^ 2 := by
        intro p; simp [wt, mul_comm]
      have hb : (∑ p ∈ outer W t, b p ^ 2) = 4 * ∑ p ∈ outer W t, wt W a p ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun p _ => by dsimp [b]; ring
      have hpos : 0 ≤ ∑ p ∈ center W t, wt W a p ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      unfold d
      rw [center_sq, ← List.sum_toFinset _ hn, hl, hb, split_fiber W t _ hsym]
      linarith

theorem maximal_energy (W : Finset ℕ) (a : ℕ → ℝ) (T : Finset ℕ) :
    (𝔼 w, ∑ t ∈ T, intervalPeak W a w t ^ 2) ≤ 4 * (∑ n ∈ W, a n ^ 2)^2 := by
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ t ∈ T, 4 * ∑ p ∈ fiber W t, wt W a p ^ 2 := sum_le_sum fun t _ => maximal_fiber W a t
    _ = 4 * ∑ p : ↥W × ↥W with p.1.val + p.2.val ∈ T, wt W a p ^ 2 := by
      rw [← mul_sum]
      exact congrArg (fun z : ℝ => 4 * z) (sum_fiberwise_eq_sum_filter univ T
        (fun p : ↥W × ↥W => p.1.val + p.2.val) (fun p => wt W a p ^ 2))
    _ ≤ 4 * ∑ p : ↥W × ↥W, wt W a p ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ = _ := by
      rw [Fintype.sum_prod_type, pow_two (∑ n ∈ W, a n ^ 2),
        sum_subtype W (p := fun n => n ∈ W) (F := (inferInstance : Fintype ↥W))
          (fun _ => Iff.rfl), sum_mul_sum]
      simp [wt, mul_pow]

theorem maximal_energy_bound (W : Finset ℕ) (a : ℕ → ℝ) (T : Finset ℕ) (L : ℝ)
    (ha : ∀ n ∈ W, |a n| ≤ L) :
    (𝔼 w, ∑ t ∈ T, intervalPeak W a w t ^ 2) ≤ 4 * (W.card : ℝ)^2 * L^4 := by
  have h : (∑ n ∈ W, a n ^ 2) ≤ (W.card : ℝ) * L^2 := by
    calc
      _ ≤ ∑ _n ∈ W, L ^ 2 := sum_le_sum fun n hn => sq_le_sq.mpr ((ha n hn).trans (le_abs_self _))
      _ = _ := by simp
  calc
    _ ≤ 4 * (∑ n ∈ W, a n ^ 2)^2 := maximal_energy W a T
    _ ≤ 4 * ((W.card : ℝ) * L^2)^2 := by
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) (by positivity)).mpr h) (by norm_num)
    _ = _ := by ring

theorem corr_le_intervalPeak (W : Finset ℕ) (a : ℕ → ℝ) (w : ↥W → Bool) (t : ℕ)
    (I : Finset ℕ) (hi : (I : Set ℕ).OrdConnected) : |corr W a w I t| ≤ intervalPeak W a w t := by
  have hw : W ∩ I ∈ windows W := by
    refine mem_windows.mpr ⟨inter_subset_left, ?_⟩
    intro x y hx hy z hxz hzy
    exact mem_inter.mpr ⟨z.property, hi.out (mem_inter.mp hx).2 (mem_inter.mp hy).2 ⟨hxz, hzy⟩⟩
  have he : corr W a w I t = corr W a w (W ∩ I) t := by
    apply sum_congr rfl
    intro p _
    simp [p.1.property, p.2.property]
  rw [he]
  exact le_sup' (fun U => |corr W a w U t|) hw

def signed (W : Finset ℕ) (a : ℕ → ℝ) (w : ↥W → Bool) (n : ℕ) : ℝ :=
  if h : n ∈ W then a n * rad (w ⟨n, h⟩) else 0

theorem corr_eq_sum (W : Finset ℕ) (a : ℕ → ℝ) (w : ↥W → Bool) (I : Finset ℕ) (t : ℕ) :
    corr W a w I t = ∑ n ∈ I, if n ≤ t ∧ t - n ∈ I then
      signed W a w n * signed W a w (t-n) else 0 := by
  let S := I.filter (fun n => n ∈ W ∧ n ≤ t ∧ t-n ∈ W ∧ t-n ∈ I)
  calc
    _ = ∑ n ∈ S, signed W a w n * signed W a w (t-n) := by
      unfold corr
      rw [← sum_filter]
      apply sum_bij (fun p _ => p.1.val)
      · intro p hp
        simp only [mem_filter, fiber, mem_univ, true_and] at hp
        have ht : t - p.1.val = p.2.val := by omega
        exact mem_filter.mpr ⟨hp.2.1, p.1.property, by omega, ht.symm ▸ p.2.property, ht.symm ▸ hp.2.2⟩
      · intro p hp q hq he
        simp only [mem_filter, fiber, mem_univ, true_and] at hp hq
        exact Prod.ext (Subtype.ext he) (Subtype.ext (by omega))
      · intro n hn
        obtain ⟨hnI, hnW, hnt, hmW, hmI⟩ := mem_filter.mp hn
        refine ⟨(⟨n, hnW⟩, ⟨t-n, hmW⟩), ?_, rfl⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Nat.add_sub_of_le hnt⟩, hnI, hmI⟩
      · intro p hp
        simp only [mem_filter, fiber, mem_univ, true_and] at hp
        have ht : t - p.1.val = p.2.val := by omega
        rw [ht]
        simp [signed, p.1.property, p.2.property, step, wt]
        ring
    _ = _ := by
      unfold S
      rw [sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn : n ∈ W <;> by_cases hm : t-n ∈ W <;> simp [hn, hm, signed]

theorem exists_simultaneous (W : Finset ℕ) (a : ℕ → ℝ) (L : ℝ) (ha : ∀ n ∈ W, |a n| ≤ L) :
    ∃ w : ↥W → Bool, ∀ T : Finset ℕ, ∀ I : ℕ → Finset ℕ, (∀ t ∈ T, (I t : Set ℕ).OrdConnected) →
      (∑ t ∈ T, (∑ n ∈ I t, if n ≤ t ∧ t - n ∈ I t then
        signed W a w n * signed W a w (t-n) else 0)^2) ≤ 4 * (W.card : ℝ)^2 * L^4 := by
  let S := univ.image (fun p : ↥W × ↥W => p.1.val + p.2.val)
  obtain ⟨w, _, hw⟩ := exists_le_of_expect_le univ_nonempty (maximal_energy_bound W a S L ha)
  refine ⟨w, ?_⟩
  intro T I hi
  simp_rw [← corr_eq_sum]
  calc
    _ = ∑ t ∈ T ∩ S, corr W a w (I t) t ^ 2 := by
      symm
      apply sum_subset inter_subset_left
      intro t ht hts
      have he : fiber W t = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact hts (mem_inter.mpr ⟨ht, mem_image.mpr ⟨p, mem_univ _, (mem_filter.mp hp).2⟩⟩)
      simp [corr, he]
    _ ≤ ∑ t ∈ T ∩ S, intervalPeak W a w t ^ 2 := by
      apply sum_le_sum
      intro t ht
      exact sq_le_sq.mpr ((corr_le_intervalPeak W a w t (I t) (hi t (mem_inter.mp ht).1)).trans
        (le_abs_self _))
    _ ≤ ∑ t ∈ S, intervalPeak W a w t ^ 2 :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => sq_nonneg _
    _ ≤ _ := hw

end

end Ref06Max

namespace Ref06Conv

noncomputable def pairs {α : Type} [DecidableEq α] (I : Finset ℕ)
    (p : ℕ → ℕ → α) (u v : ℕ → ℝ) (t : α) : ℝ :=
  ∑ x ∈ I, ∑ y ∈ I, if p x y = t then u x * v y else 0

noncomputable def conv (I : Finset ℕ) (u v : ℕ → ℝ) (t : ℕ) : ℝ :=
  pairs I (fun x y => x + y) u v t

noncomputable def energy (I J : Finset ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ t ∈ J, conv I u u t ^ 2

def shifts (I : Finset ℕ) : Finset ℤ :=
  I.biUnion fun x : ℕ => I.image fun y : ℕ => (x : ℤ) - y

noncomputable def corr (I : Finset ℕ) (u : ℕ → ℝ) (d : ℤ) : ℝ :=
  pairs I (fun x y => (x : ℤ) - y) u u d

theorem mem_shifts (I : Finset ℕ) (x : ℕ) (hx : x ∈ I) (y : ℕ) (hy : y ∈ I) :
    (x : ℤ) - y ∈ shifts I :=
  Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩

theorem pairs_against {α : Type} [DecidableEq α] (I : Finset ℕ) (J : Finset α)
    (p : ℕ → ℕ → α) (u v : ℕ → ℝ) (g : α → ℝ)
    (hJ : ∀ x ∈ I, ∀ y ∈ I, p x y ∈ J) :
    ∑ t ∈ J, pairs I p u v t * g t = ∑ x ∈ I, ∑ y ∈ I, u x * v y * g (p x y) := by
  simp only [pairs, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y hy =>
    Finset.sum_ite_eq_of_mem J (p x y) (fun t => u x * v y * g t) (hJ x hx y hy)

theorem pairs_dot {α : Type} [DecidableEq α] (I : Finset ℕ) (J : Finset α)
    (p : ℕ → ℕ → α) (u v w z : ℕ → ℝ)
    (hJ : ∀ x ∈ I, ∀ y ∈ I, p x y ∈ J) :
    ∑ t ∈ J, pairs I p u v t * pairs I p w z t =
      ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, ∑ d ∈ I,
        if p c d = p a b then u a * v b * (w c * z d) else 0 := by
  rw [pairs_against I J p u v (pairs I p w z) hJ]
  simp only [pairs, Finset.mul_sum, mul_ite, mul_zero]

theorem conv_sq_eq_corr {I J : Finset ℕ} (hJ : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ J)
    (u v : ℕ → ℝ) :
    ∑ t ∈ J, conv I u v t ^ 2 = ∑ d ∈ shifts I, corr I u d * corr I v d := by
  simp only [conv, corr, sq]
  rw [pairs_dot I J (fun x y => x + y) u v u v hJ,
    pairs_dot I (shifts I) (fun x y => (x : ℤ) - y) u u v v (mem_shifts I)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : c + d = a + b
  · rw [ite_eq_left h, ite_eq_left (show (d : ℤ) - b = (a : ℤ) - c by omega)]
    ring
  · rw [ite_eq_right h, ite_eq_right (show (d : ℤ) - b ≠ (a : ℤ) - c by omega)]

theorem energy_eq_corr_sq {I J : Finset ℕ} (hJ : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ J)
    (u : ℕ → ℝ) : energy I J u = ∑ d ∈ shifts I, corr I u d ^ 2 := by
  rw [energy, conv_sq_eq_corr hJ]
  simp only [sq]

theorem conv_sq_le {I J : Finset ℕ} (hJ : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ J)
    (u v : ℕ → ℝ) :
    (∑ t ∈ J, conv I u v t ^ 2) ≤ Real.sqrt (∑ t ∈ J, conv I u u t ^ 2) *
      Real.sqrt (∑ t ∈ J, conv I v v t ^ 2) := by
  rw [conv_sq_eq_corr hJ u v, ← energy, ← energy, energy_eq_corr_sq hJ u,
    energy_eq_corr_sq hJ v]
  exact Real.sum_mul_le_sqrt_mul_sqrt (shifts I) (corr I u) (corr I v)

theorem sum_corr (I : Finset ℕ) (u : ℕ → ℝ) :
    ∑ d ∈ shifts I, corr I u d = (∑ x ∈ I, u x) ^ 2 := by
  have h := pairs_against I (shifts I) (fun x y => (x : ℤ) - y) u u (fun _ => 1)
    (mem_shifts I)
  simp only [mul_one] at h
  rw [show (∑ d ∈ shifts I, corr I u d) = ∑ x ∈ I, ∑ y ∈ I, u x * u y from h]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, sq]

theorem abs_corr_le_corr_abs (I : Finset ℕ) (u : ℕ → ℝ) (d : ℤ) :
    |corr I u d| ≤ corr I (fun x => |u x|) d := by
  unfold corr pairs
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  split <;> simp [abs_mul]

private theorem fiber_le (I : Finset ℕ) (f : ℕ → ℤ) (hf : Function.Injective f)
    (d : ℤ) (r : ℝ) (hr : 0 ≤ r) : (∑ i ∈ I, if f i = d then r else 0) ≤ r := by
  by_cases h : ∃ i ∈ I, f i = d
  · obtain ⟨i, hi, rfl⟩ := h
    simp [hf.eq_iff, hi]
  · rw [Finset.sum_eq_zero (fun i hi => ite_eq_right (fun h' => h ⟨i, hi, h'⟩))]
    exact hr

theorem corr_le (I : Finset ℕ) (u : ℕ → ℝ) (d : ℤ) :
    corr I u d ≤ ∑ x ∈ I, u x ^ 2 := by
  have hx : (∑ x ∈ I, ∑ y ∈ I, if (x : ℤ) - y = d then u x ^ 2 else 0) ≤
      ∑ x ∈ I, u x ^ 2 := by
    refine Finset.sum_le_sum fun x _ => ?_
    refine fiber_le I (fun y => (x : ℤ) - y) ?_ d _ (sq_nonneg _)
    intro a b h
    change (x : ℤ) - a = (x : ℤ) - b at h
    omega
  have hy : (∑ x ∈ I, ∑ y ∈ I, if (x : ℤ) - y = d then u y ^ 2 else 0) ≤
      ∑ y ∈ I, u y ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    refine fiber_le I (fun x => (x : ℤ) - y) ?_ d _ (sq_nonneg _)
    intro a b h
    change (a : ℤ) - y = (b : ℤ) - y at h
    omega
  suffices hh : 2 * corr I u d ≤ (∑ x ∈ I, u x ^ 2) + ∑ x ∈ I, u x ^ 2 by
    linarith only [hh]
  refine le_trans ?_ (add_le_add hx hy)
  simp only [corr, pairs, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  split
  · rw [← mul_assoc]
    exact two_mul_le_add_sq _ _
  · simp

theorem abs_corr_le (I : Finset ℕ) (u : ℕ → ℝ) (d : ℤ) :
    |corr I u d| ≤ ∑ x ∈ I, u x ^ 2 := by
  refine (abs_corr_le_corr_abs I u d).trans ?_
  simpa only [sq_abs] using corr_le I (fun x => |u x|) d

theorem young (I J : Finset ℕ) (u v : ℕ → ℝ) :
    (∑ t ∈ J, conv I u v t ^ 2) ≤ (∑ x ∈ I, |u x|) ^ 2 * ∑ x ∈ I, v x ^ 2 := by
  let T := J ∪ I.biUnion (fun x => I.image fun y => x + y)
  have hT : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ T := fun x hx y hy =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩)
  calc
    _ ≤ ∑ t ∈ T, conv I u v t ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left) (fun _ _ _ => sq_nonneg _)
    _ = ∑ d ∈ shifts I, corr I u d * corr I v d := conv_sq_eq_corr hT u v
    _ ≤ ∑ d ∈ shifts I, corr I (fun x => |u x|) d * (∑ x ∈ I, v x ^ 2) := by
      refine Finset.sum_le_sum fun d _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (abs_corr_le_corr_abs I u d) (abs_corr_le I v d) (abs_nonneg _)
        ((abs_nonneg _).trans (abs_corr_le_corr_abs I u d))
    _ = _ := by rw [← Finset.sum_mul, sum_corr]

theorem young_self (I J : Finset ℕ) (e : ℕ → ℝ) :
    energy I J e ≤ (∑ x ∈ I, |e x|) ^ 2 * ∑ x ∈ I, e x ^ 2 := young I J e e

theorem energy_edits (I J : Finset ℕ) (e : ℕ → ℝ) {k B : ℝ}
    (hk : ((I.filter fun x => e x ≠ 0).card : ℝ) ≤ k)
    (hb : ∀ x ∈ I, |e x| ≤ B) : energy I J e ≤ k ^ 3 * B ^ 4 := by
  let S := I.filter fun x => e x ≠ 0
  have hs : S ⊆ I := Finset.filter_subset _ _
  have hz : ∀ x ∈ I, x ∉ S → e x = 0 := by
    intro x hx hn
    by_contra h
    exact hn (Finset.mem_filter.mpr ⟨hx, h⟩)
  have h₁ : ∑ x ∈ I, |e x| ≤ k * |B| := by
    calc
      _ = ∑ x ∈ S, |e x| := (Finset.sum_subset hs (fun x hx hn => by
        rw [hz x hx hn, abs_zero])).symm
      _ ≤ ∑ _x ∈ S, |B| := Finset.sum_le_sum fun x hx => (hb x (hs hx)).trans (le_abs_self _)
      _ = (S.card : ℝ) * |B| := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  have h₂ : ∑ x ∈ I, e x ^ 2 ≤ k * B ^ 2 := by
    calc
      _ = ∑ x ∈ S, e x ^ 2 := (Finset.sum_subset hs (fun x hx hn => by
        rw [hz x hx hn]; norm_num)).symm
      _ ≤ ∑ _x ∈ S, B ^ 2 := Finset.sum_le_sum fun x hx =>
        sq_le_sq.mpr ((hb x (hs hx)).trans (le_abs_self _))
      _ = (S.card : ℝ) * B ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  have h₀ : 0 ≤ ∑ x ∈ I, |e x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ ≤ _ := young_self I J e
    _ ≤ (k * |B|) ^ 2 * (k * B ^ 2) := mul_le_mul ((sq_le_sq₀ h₀ (h₀.trans h₁)).mpr h₁)
      h₂ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    _ = _ := by rw [mul_pow, sq_abs]; ring

theorem conv_comm (I : Finset ℕ) (u v : ℕ → ℝ) (t : ℕ) :
    conv I u v t = conv I v u t := by
  simp only [conv, pairs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : y + x = t
  · rw [ite_eq_left h, ite_eq_left (show x + y = t by omega), mul_comm]
  · rw [ite_eq_right h, ite_eq_right (show x + y ≠ t by omega)]

theorem conv_add_left (I : Finset ℕ) (u v w : ℕ → ℝ) (t : ℕ) :
    conv I (u + v) w t = conv I u w t + conv I v w t := by
  simp only [conv, pairs, Pi.add_apply, add_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split <;> simp

theorem conv_add_right (I : Finset ℕ) (u v w : ℕ → ℝ) (t : ℕ) :
    conv I u (v + w) t = conv I u v t + conv I u w t := by
  rw [conv_comm, conv_add_left, conv_comm I v u, conv_comm I w u]

theorem conv_sub_left (I : Finset ℕ) (u v w : ℕ → ℝ) (t : ℕ) :
    conv I (u - v) w t = conv I u w t - conv I v w t := by
  simp only [conv, pairs, Pi.sub_apply, sub_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split <;> simp

theorem conv_diff (I : Finset ℕ) (u v : ℕ → ℝ) (t : ℕ) :
    conv I u u t - conv I v v t = conv I (u - v) (u + v) t := by
  rw [conv_sub_left, conv_add_right, conv_add_right, conv_comm I v u]
  ring

theorem energy_nonneg (I J : Finset ℕ) (u : ℕ → ℝ) : 0 ≤ energy I J u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_congr {I : Finset ℕ} (J : Finset ℕ) {u v : ℕ → ℝ}
    (h : ∀ x ∈ I, u x = v x) : energy I J u = energy I J v := by
  unfold energy conv pairs
  refine Finset.sum_congr rfl fun t _ => congrArg (fun r : ℝ => r ^ 2) ?_
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [h x hx, h y hy]

private theorem four_sq (a b c : ℝ) :
    (a + b + (b + c)) ^ 2 ≤ 4 * (a ^ 2 + c ^ 2 + 2 * b ^ 2) := by
  linarith only [sq_nonneg (a - c), sq_nonneg (a - b), sq_nonneg (c - b)]

theorem energy_add {I J : Finset ℕ} (hJ : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ J)
    (u v : ℕ → ℝ) : energy I J (u + v) ≤ 8 * (energy I J u + energy I J v) := by
  have h : energy I J (u + v) ≤
      4 * (energy I J u + energy I J v + 2 * (∑ t ∈ J, conv I u v t ^ 2)) := by
    simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [conv_add_left, conv_add_right, conv_add_right, conv_comm I v u]
    exact four_sq _ _ _
  have hcs : (∑ t ∈ J, conv I u v t ^ 2) ≤
      Real.sqrt (energy I J u) * Real.sqrt (energy I J v) := conv_sq_le hJ u v
  have ham := two_mul_le_add_sq (Real.sqrt (energy I J u)) (Real.sqrt (energy I J v))
  rw [Real.sq_sqrt (energy_nonneg I J u), Real.sq_sqrt (energy_nonneg I J v)] at ham
  linarith only [h, hcs, ham]

theorem energy_le_uniform (I J : Finset ℕ) (u : ℕ → ℝ) {W : ℝ}
    (hu : ∀ t ∈ J, |conv I u u t| ≤ W) : energy I J u ≤ J.card * W ^ 2 := by
  calc
    _ ≤ ∑ _t ∈ J, W ^ 2 := Finset.sum_le_sum fun t ht =>
      sq_le_sq.mpr ((hu t ht).trans (le_abs_self _))
    _ = _ := by simp

theorem energy_corrected_blocks {I J : Finset ℕ} (hJ : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ J)
    (u v e f : ℕ → ℝ) {R k B : ℝ}
    (hu : energy I J u ≤ R) (hv : energy I J v ≤ R)
    (he : ((I.filter fun x => e x ≠ 0).card : ℝ) ≤ k) (heB : ∀ x ∈ I, |e x| ≤ B)
    (hf : ((I.filter fun x => f x ≠ 0).card : ℝ) ≤ k) (hfB : ∀ x ∈ I, |f x| ≤ B) :
    energy I J ((u + e) + (v + f)) ≤ 128 * (R + k ^ 3 * B ^ 4) := by
  linarith only [hu, hv, energy_edits I J e he heB, energy_edits I J f hf hfB,
    energy_add hJ u e, energy_add hJ v f, energy_add hJ (u + e) (v + f)]

theorem energy_corrected_blocks_uniform {I J : Finset ℕ}
    (hJ : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ J) (u v e f : ℕ → ℝ) {W k B : ℝ}
    (hu : ∀ t ∈ J, |conv I u u t| ≤ W) (hv : ∀ t ∈ J, |conv I v v t| ≤ W)
    (he : ((I.filter fun x => e x ≠ 0).card : ℝ) ≤ k) (heB : ∀ x ∈ I, |e x| ≤ B)
    (hf : ((I.filter fun x => f x ≠ 0).card : ℝ) ≤ k) (hfB : ∀ x ∈ I, |f x| ≤ B) :
    energy I J ((u + e) + (v + f)) ≤ 128 * (J.card * W ^ 2 + k ^ 3 * B ^ 4) :=
  energy_corrected_blocks hJ u v e f (energy_le_uniform I J u hu) (energy_le_uniform I J v hv)
    he heB hf hfB

theorem conv_eq_sum_sub (I : Finset ℕ) (u v : ℕ → ℝ) (t : ℕ)
    (hv : ∀ y, y ∉ I → v y = 0) (ht : ∀ x ∈ I, x ≤ t) :
    conv I u v t = ∑ x ∈ I, u x * v (t - x) := by
  simp only [conv, pairs]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxt := ht x hx
  by_cases hm : t - x ∈ I
  · rw [Finset.sum_eq_single_of_mem (t - x) hm, ite_eq_left (by omega : x + (t - x) = t)]
    intro y _ hy
    exact ite_eq_right (by omega)
  · rw [hv _ hm, mul_zero]
    refine Finset.sum_eq_zero fun y hy => ite_eq_right ?_
    intro h
    exact hm ((show y = t - x by omega) ▸ hy)

theorem window_add (X : ℕ) : ∀ x ∈ Finset.Ioc X (2 * X),
    ∀ y ∈ Finset.Ioc X (2 * X), x + y ∈ Finset.Ioc (2 * X) (4 * X) := by
  simp only [Finset.mem_Ioc]
  omega

theorem reflection_energy (X : ℕ) (u v : ℕ → ℝ)
    (hu : ∀ x, x ∉ Finset.Ioc X (2 * X) → u x = 0)
    (hv : ∀ x, x ∉ Finset.Ioc X (2 * X) → v x = 0) :
    let I := Finset.Ioc X (2 * X)
    let J := Finset.Ioc (2 * X) (4 * X)
    (∑ t ∈ J, ((∑ x ∈ I, u x * u (t - x)) - (∑ x ∈ I, v x * v (t - x))) ^ 2) =
      ∑ t ∈ J, conv I (u - v) (u + v) t ^ 2 := by
  intro I J
  refine Finset.sum_congr rfl fun t ht => ?_
  have hxt : ∀ x ∈ I, x ≤ t := by
    intro x hx
    have hx' := (Finset.mem_Ioc.mp hx).2
    have ht' := (Finset.mem_Ioc.mp ht).1
    omega
  rw [← conv_eq_sum_sub I u u t hu hxt, ← conv_eq_sum_sub I v v t hv hxt, conv_diff]

theorem reflection_bound (X : ℕ) (u v : ℕ → ℝ)
    (hu : ∀ x, x ∉ Finset.Ioc X (2 * X) → u x = 0)
    (hv : ∀ x, x ∉ Finset.Ioc X (2 * X) → v x = 0) :
    let I := Finset.Ioc X (2 * X)
    let J := Finset.Ioc (2 * X) (4 * X)
    (∑ t ∈ J, ((∑ x ∈ I, u x * u (t - x)) - (∑ x ∈ I, v x * v (t - x))) ^ 2) ≤
      Real.sqrt (energy I J (u - v)) * Real.sqrt (energy I J (u + v)) := by
  intro I J
  exact (reflection_energy X u v hu hv).trans_le (conv_sq_le (window_add X) _ _)

end Ref06Conv

namespace Ref06Round

private noncomputable def face (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def mass (c : ℝ) (b : Bool) : ℝ := (1 + face b * c) / 2

private theorem face_abs (b : Bool) : |face b| = 1 := by
  cases b <;> simp [face]

private theorem mass_nonneg {c : ℝ} (hc : |c| ≤ 1) (b : Bool) : 0 ≤ mass c b := by
  have h : |face b * c| ≤ 1 := by rw [abs_mul, face_abs, one_mul]; exact hc
  unfold mass
  linarith [(abs_le.mp h).1]

private theorem dist_sign {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| = 1) :
    |a - b| = 1 - a * b := by
  rcases (abs_eq zero_le_one).mp hb with rfl | rfl
  · rw [abs_of_nonpos (sub_nonpos.mpr (abs_le.mp ha).2)]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (abs_le.mp ha).1)]
    ring

private theorem face_mgf {c ξ u t : ℝ} (hc : |c| ≤ 1) (hξ : |ξ| = 1)
    (hu : |u| ≤ t) (ht : 2 * t ≤ 1) :
    (∑ b : Bool, mass c b * Real.exp ((face b - c) * u)) ≤
      Real.exp (2 * t ^ 2 * |c - ξ|) := by
  have ht0 : 0 ≤ t := (abs_nonneg _).trans hu
  have hvar : 1 - c ^ 2 ≤ 2 * |c - ξ| := by
    have hsq : ξ ^ 2 = 1 := by rw [← sq_abs, hξ, one_pow]
    rw [dist_sign hc hξ]
    nlinarith only [hsq, sq_nonneg (c - ξ)]
  have hvar0 : 0 ≤ 1 - c ^ 2 := by
    have h := sq_le_sq.mpr (show |c| ≤ |(1 : ℝ)| by simpa using hc)
    simpa using sub_nonneg.mpr h
  calc
    _ ≤ ∑ b : Bool, mass c b * (1 + (face b - c) * u + ((face b - c) * u) ^ 2) := by
      apply Finset.sum_le_sum
      intro b _
      apply mul_le_mul_of_nonneg_left _ (mass_nonneg hc b)
      have hb : |(face b - c) * u| ≤ 1 := by
        rw [abs_mul]
        have hd : |face b - c| ≤ 2 := by linarith [abs_sub (face b) c, face_abs b]
        exact (mul_le_mul hd hu (abs_nonneg _) (by norm_num)).trans ht
      linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hb)).2]
    _ = (1 - c ^ 2) * u ^ 2 + 1 := by
      rw [Fintype.sum_bool]
      simp only [mass, face, ite_true, Bool.false_eq_true, ite_false]
      ring
    _ ≤ 2 * t ^ 2 * |c - ξ| + 1 := by
      have hu2 : u ^ 2 ≤ t ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg ht0]; exact hu)
      have h := mul_le_mul hvar hu2 (sq_nonneg _) (hvar0.trans hvar)
      linarith only [h]
    _ ≤ _ := Real.add_one_le_exp _

variable {ι J : Type*} [Fintype ι]

private noncomputable def weight (c : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i, mass (c i) (x i)

private theorem weight_sum [DecidableEq ι] (c : ι → ℝ) :
    ∑ x : ι → Bool, weight c x = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i b => mass (c i) b)]
  apply Finset.prod_eq_one
  intro i _
  rw [Fintype.sum_bool]
  simp only [mass, face, ite_true, Bool.false_eq_true, ite_false]
  ring

private theorem product_mgf [DecidableEq ι] (c ξ v : ι → ℝ) {k t : ℝ}
    (hc : ∀ i, |c i| ≤ 1) (hξ : ∀ i, |ξ i| = 1) (hk : ∑ i, |c i - ξ i| ≤ k)
    (hv : ∀ i, |v i| ≤ 1) (ht0 : 0 ≤ t) (ht : 2 * t ≤ 1) :
    (∑ x : ι → Bool, weight c x * Real.exp (t * ∑ i, (face (x i) - c i) * v i)) ≤
      Real.exp (2 * t ^ 2 * k) := by
  let f : ι → Bool → ℝ := fun i b =>
    mass (c i) b * Real.exp ((face b - c i) * (t * v i))
  calc
    _ = ∏ i, ∑ b : Bool, f i b := by
      rw [Fintype.prod_sum (κ := fun _ : ι => Bool) f]
      apply Finset.sum_congr rfl
      intro x _
      unfold weight f
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∏ i, Real.exp (2 * t ^ 2 * |c i - ξ i|) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact Finset.sum_nonneg fun b _ =>
          mul_nonneg (mass_nonneg (hc i) b) (Real.exp_pos _).le
      · intro i _
        have hu : |t * v i| ≤ t := by
          rw [abs_mul, abs_of_nonneg ht0]
          exact mul_le_of_le_one_right ht0 (hv i)
        exact face_mgf (hc i) (hξ i) hu ht
    _ ≤ _ := by
      rw [← Real.exp_sum, ← Finset.mul_sum, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left hk (by positivity)

private theorem simultaneous {Ω : Type*} [Fintype Ω] [Fintype J]
    (p : Ω → ℝ) (z : Ω → J → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    {D : ℝ} (hD : (Fintype.card J : ℝ) < D)
    (hz : ∀ j, ∑ x, p x * Real.exp (z x j) ≤ Real.exp (2 * Real.log D)) :
    ∃ x, ∀ j, z x j ≤ 3 * Real.log D := by
  have hD0 : 0 < D := (Nat.cast_nonneg _).trans_lt hD
  by_contra! h
  have hlt : Real.exp (3 * Real.log D) < Real.exp (3 * Real.log D) := by
    calc
      _ = ∑ x, p x * Real.exp (3 * Real.log D) := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ ∑ x, ∑ j, p x * Real.exp (z x j) := by
        apply Finset.sum_le_sum
        intro x _
        obtain ⟨j, hj⟩ := h x
        apply le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hj.le) (hp x))
        exact Finset.single_le_sum (f := fun a => p x * Real.exp (z x a))
          (fun a _ => mul_nonneg (hp x) (Real.exp_pos _).le) (Finset.mem_univ j)
      _ ≤ ∑ _j : J, Real.exp (2 * Real.log D) := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun j _ => hz j
      _ = (Fintype.card J : ℝ) * Real.exp (2 * Real.log D) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ < D * Real.exp (2 * Real.log D) := mul_lt_mul_of_pos_right hD (Real.exp_pos _)
      _ = _ := by
        rw [show 3 * Real.log D = Real.log D + 2 * Real.log D by ring,
          Real.exp_add, Real.exp_log hD0]
  exact lt_irrefl _ hlt

private theorem one_sided [Fintype J] (c ξ : ι → ℝ) (v : J → ι → ℝ) {k D : ℝ}
    (hc : ∀ i, |c i| ≤ 1) (hξ : ∀ i, |ξ i| = 1) (hk : ∑ i, |c i - ξ i| ≤ k)
    (hv : ∀ j i, |v j i| ≤ 1) (hD : (Fintype.card J : ℝ) < D) (hD1 : 1 < D) :
    ∃ σ : ι → ℝ, (∀ i, |σ i| = 1) ∧
      ∀ j, ∑ i, (σ i - c i) * v j i ≤ min k (3 * Real.sqrt (k * Real.log D)) := by
  classical
  let d := Real.sqrt (k * Real.log D)
  by_cases hs : k ≤ 3 * d
  · refine ⟨ξ, hξ, fun j => ?_⟩
    rw [min_eq_left hs]
    refine le_trans (Finset.sum_le_sum ?_) hk
    intro i _
    apply le_trans (le_abs_self _)
    rw [abs_mul, abs_sub_comm]
    exact mul_le_of_le_one_right (abs_nonneg _) (hv j i)
  have hlarge := lt_of_not_ge hs
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hk0 : 0 < k := by linarith only [hlarge, hd0]
  have hL : 0 < Real.log D := Real.log_pos hD1
  have hd : 0 < d := Real.sqrt_pos_of_pos (mul_pos hk0 hL)
  have hd2 : d ^ 2 = k * Real.log D := Real.sq_sqrt (mul_pos hk0 hL).le
  let t := d / k
  have ht : 0 < t := div_pos hd hk0
  have hsmall : 2 * t ≤ 1 := by
    unfold t
    rw [← mul_div_assoc, div_le_one hk0]
    linarith only [hd, hlarge]
  have htd : t * d = Real.log D := by
    unfold t
    rw [div_mul_eq_mul_div, div_eq_iff hk0.ne']
    linarith only [hd2]
  have htk : 2 * t ^ 2 * k = 2 * Real.log D := by
    rw [show 2 * t ^ 2 * k = 2 * (t * (t * k)) by ring,
      show t * k = d from div_mul_cancel₀ _ hk0.ne', htd]
  let z := fun (x : ι → Bool) (j : J) => t * ∑ i, (face (x i) - c i) * v j i
  have hp : ∀ x, 0 ≤ weight c x := fun x =>
    Finset.prod_nonneg fun i _ => mass_nonneg (hc i) (x i)
  have hz : ∀ j, ∑ x, weight c x * Real.exp (z x j) ≤ Real.exp (2 * Real.log D) := by
    intro j
    rw [← htk]
    exact product_mgf c ξ (v j) hc hξ hk (hv j) ht.le hsmall
  obtain ⟨x, hx⟩ := simultaneous (weight c) z hp (weight_sum c) hD hz
  refine ⟨fun i => face (x i), fun i => face_abs _, fun j => ?_⟩
  rw [min_eq_right hlarge.le]
  apply le_of_mul_le_mul_left _ ht
  calc
    _ ≤ 3 * Real.log D := hx j
    _ = t * (3 * d) := by rw [← htd]; ring

theorem biased_rounding_strong [Fintype J] (c ξ : ι → ℝ) (v : J → ι → ℝ) {k B : ℝ}
    (hc : ∀ i, |c i| ≤ 1) (hξ : ∀ i, |ξ i| = 1) (hk : ∑ i, |c i - ξ i| ≤ k)
    (hB : 0 ≤ B) (hv : ∀ j i, |v j i| ≤ B) :
    ∃ σ : ι → ℝ, (∀ i, |σ i| = 1) ∧ (∑ i, |σ i - ξ i| ≤ 2 * k) ∧
      ∀ j, |∑ i, (σ i - c i) * v j i| ≤
        3 * B * Real.sqrt (k * Real.log (4 * (Fintype.card J : ℝ) + 4)) := by
  have hk0 : 0 ≤ k := (Finset.sum_nonneg fun i _ => abs_nonneg (c i - ξ i)).trans hk
  rcases hB.eq_or_lt with he | hB
  · subst B
    refine ⟨ξ, hξ, by simpa using (show 0 ≤ 2 * k by positivity), fun j => ?_⟩
    have hz : ∀ i, v j i = 0 := fun i =>
      abs_eq_zero.mp (le_antisymm (hv j i) (abs_nonneg _))
    simp [hz]
  let D : ℝ := 4 * (Fintype.card J : ℝ) + 4
  let w : Option (J × Bool) → ι → ℝ
    | none, i => -ξ i
    | some (j, true), i => v j i / B
    | some (j, false), i => -(v j i / B)
  have hw : ∀ a i, |w a i| ≤ 1 := by
    have hu : ∀ j i, |v j i / B| ≤ 1 := by
      intro j i
      rw [abs_div, abs_of_pos hB, div_le_one hB]
      exact hv j i
    rintro (_ | ⟨j, b⟩) i
    · simp [w, hξ i]
    · cases b <;> simpa [w] using hu j i
  have hD : (Fintype.card (Option (J × Bool)) : ℝ) < D := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_bool]
    unfold D
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card J)]
  have hD1 : 1 < D := by
    unfold D
    linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card J)]
  obtain ⟨σ, hσ, h⟩ := one_sided c ξ w hc hξ hk hw hD hD1
  refine ⟨σ, hσ, ?_, fun j => ?_⟩
  · calc
      _ = ∑ i, (|c i - ξ i| + (σ i - c i) * w none i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [dist_sign (hσ i).le (hξ i), dist_sign (hc i) (hξ i)]
        change 1 - σ i * ξ i = 1 - c i * ξ i + (σ i - c i) * -ξ i
        ring
      _ ≤ 2 * k := by
        rw [Finset.sum_add_distrib, two_mul]
        exact add_le_add hk ((h none).trans (min_le_left _ _))
  · have hu : |∑ i, (σ i - c i) * (v j i / B)| ≤ 3 * Real.sqrt (k * Real.log D) := by
      apply abs_le'.mpr
      constructor
      · exact (h (some (j, true))).trans (min_le_right _ _)
      · simpa only [w, mul_neg, Finset.sum_neg_distrib] using
          (h (some (j, false))).trans (min_le_right _ _)
    simp only [← mul_div_assoc, ← Finset.sum_div, abs_div, abs_of_pos hB] at hu
    exact (div_le_iff₀ hB).mp hu |>.trans_eq (by unfold D; ring)

theorem biased_rounding [Fintype J] (c ξ : ι → ℝ) (v : J → ι → ℝ) {k B : ℝ}
    (hc : ∀ i, |c i| ≤ 1) (hξ : ∀ i, |ξ i| = 1) (hk : ∑ i, |c i - ξ i| ≤ k)
    (hB : 0 ≤ B) (hv : ∀ j i, |v j i| ≤ B) :
    ∃ σ : ι → ℝ, (∀ i, |σ i| = 1) ∧ (∑ i, |σ i - ξ i| ≤ 4 * k) ∧
      ∀ j, |∑ i, (σ i - c i) * v j i| ≤
        10 * B * Real.sqrt (k * Real.log (4 * (Fintype.card J : ℝ) + 4)) := by
  have hk0 : 0 ≤ k := (Finset.sum_nonneg fun i _ => abs_nonneg (c i - ξ i)).trans hk
  obtain ⟨σ, hσ, he, ht⟩ := biased_rounding_strong c ξ v hc hξ hk hB hv
  refine ⟨σ, hσ, he.trans ?_, fun j => (ht j).trans ?_⟩
  · linarith only [hk0]
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hB)
      (Real.sqrt_nonneg _)

end Ref06Round

namespace Ref06Edges
open scoped Classical

variable {R W E : Set ℕ} {s : ℕ → ℝ}

def Mask (R : Set ℕ) : Prop := ∀ n ∈ R, 3 < n ∧ n.Coprime 6

def Eligible (R : Set ℕ) (m : ℕ) : Prop := m % 6 = 5 ∧ m ∈ R ∧ m + 2 ∈ R

def Active (R W : Set ℕ) : Prop := ∀ m ∈ W, Eligible R m

def Background (R W E : Set ℕ) : Prop := E ⊆ R ∧
    (∀ m ∈ W, m ∉ E ∧ m + 2 ∉ E) ∧ (∀ m, m % 6 = 5 → m ∈ E → m + 2 ∉ E)

def Signed (W : Set ℕ) (s : ℕ → ℝ) : Prop := ∀ m ∈ W, s m = 1 ∨ s m = -1

def shifted (W : Set ℕ) (j n : ℕ) : Prop := j ≤ n ∧ n - j ∈ W

def A (W E : Set ℕ) (s : ℕ → ℝ) : Set ℕ :=
  {n | n ∈ E ∨ (n ∈ W ∧ s n ≠ 1) ∨ (shifted W 2 n ∧ s (n - 2) = 1)}

def B (W E : Set ℕ) (s : ℕ → ℝ) : Set ℕ :=
  {n | n ∈ E ∨ (n ∈ W ∧ s n = 1) ∨ (shifted W 2 n ∧ s (n - 2) = 1)}

theorem residue (hR : Mask R) {n : ℕ} (hn : n ∈ R) : n % 6 = 1 ∨ n % 6 = 5 := by
  have hh : Nat.gcd (n % 6) 6 = 1 := by
    rw [← Nat.gcd_rec]
    exact Nat.coprime_comm.mp (hR n hn).2
  have ht : ∀ k : Fin 6, Nat.gcd k.val 6 = 1 → k.val = 1 ∨ k.val = 5 := by decide
  exact ht ⟨n % 6, Nat.mod_lt _ (by decide)⟩ hh

theorem pair_residue (hR : Mask R) {n : ℕ} (h0 : n ∈ R) (h2 : n + 2 ∈ R) :
    n % 6 = 5 := by
  have := residue hR h0
  have := residue hR h2
  omega

theorem no_shift (hW : Active R W) {n : ℕ} (hn : n % 6 = 5) : ¬ shifted W 2 n := by
  intro h
  have := (hW _ h.2).1
  omega

theorem right_mem (hW : Active R W) {n : ℕ} (hn : shifted W 2 n) : n ∈ R := by
  simpa only [Nat.sub_add_cancel hn.1] using (hW _ hn.2).2.2

theorem subsets (hW : Active R W) (hE : Background R W E) (s : ℕ → ℝ) :
    A W E s ⊆ R ∧ B W E s ⊆ R := by
  constructor <;> intro n hn <;> rcases hn with he | hl | hr
  · exact hE.1 he
  · exact (hW n hl.1).2.1
  · exact right_mem hW hr.1
  · exact hE.1 he
  · exact (hW n hl.1).2.1
  · exact right_mem hW hr.1

theorem zero_not_mem (hR : Mask R) (hW : Active R W) (hE : Background R W E) (s : ℕ → ℝ) :
    0 ∉ A W E s ∧ 0 ∉ B W E s := by
  have hr : 0 ∉ R := fun h => (by decide : ¬ 3 < (0 : ℕ)) (hR 0 h).1
  obtain ⟨ha, hb⟩ := subsets hW hE s
  exact ⟨fun h => hr (ha h), fun h => hr (hb h)⟩

theorem pairs (hR : Mask R) (hW : Active R W) (hE : Background R W E) (s : ℕ → ℝ) (n : ℕ) :
    (n ∈ A W E s → n + 2 ∉ A W E s) ∧
    (n ∈ B W E s ∧ n + 2 ∈ B W E s ↔ n ∈ W ∧ s n = 1) := by
  by_cases hn : n % 6 = 5
  · have hl := no_shift hW hn
    have hr : n + 2 ∉ W := by
      intro h
      have := (hW _ h).1
      omega
    have hs : shifted W 2 (n + 2) ↔ n ∈ W := by simp [shifted]
    simp only [A, B, Set.mem_ofPred_eq, hl, hr, hs, Nat.add_sub_cancel]
    by_cases hw : n ∈ W
    · obtain ⟨h0, h2⟩ := hE.2.1 n hw
      simp [hw, h0, h2]
    · simpa [hw] using hE.2.2 n hn
  · obtain ⟨ha, hb⟩ := subsets hW hE s
    exact ⟨fun h k => hn (pair_residue hR (ha h) (ha k)),
      fun h => (hn (pair_residue hR (hb h.1) (hb h.2))).elim,
      fun h => (hn (hW n h.1).1).elim⟩

theorem A_gap_free (hR : Mask R) (hW : Active R W) (hE : Background R W E) (s : ℕ → ℝ) :
    ∀ n ∈ A W E s, n + 2 ∉ A W E s := fun n => (pairs hR hW hE s n).1

theorem diff_iff (hW : Active R W) (hE : Background R W E) (s : ℕ → ℝ) (n : ℕ) :
    (¬ (n ∈ A W E s ↔ n ∈ B W E s)) ↔ n ∈ W := by
  by_cases hw : n ∈ W
  · have hl := no_shift hW (hW n hw).1
    have he := (hE.2.1 n hw).1
    by_cases h : s n = 1 <;> simp [A, B, hw, hl, he, h]
  · simp [A, B, hw]

theorem symmDiff_eq (hW : Active R W) (hE : Background R W E) (s : ℕ → ℝ) :
    symmDiff (A W E s) (B W E s) = W := by
  ext n
  rw [Set.mem_symmDiff, ← diff_iff hW hE s n]
  tauto

theorem diff_filter (hW : Active R W) (hE : Background R W E) (s : ℕ → ℝ) (I : Finset ℕ) :
    (I.filter fun n => ¬ (n ∈ A W E s ↔ n ∈ B W E s)) = I.filter fun n => n ∈ W := by
  ext n
  simp only [Finset.mem_filter, diff_iff hW hE s]

noncomputable def f (I : Finset ℕ) (U : Set ℕ) (n : ℕ) : ℝ :=
  if n ∈ I ∧ n ∈ U then Real.log n else 0

noncomputable def g (I : Finset ℕ) (W E : Set ℕ) (n : ℕ) : ℝ :=
  if n ∈ W ∨ shifted W 2 n then (if n ∈ I then Real.log n else 0) / 2 else f I E n

noncomputable def d (I : Finset ℕ) (W : Set ℕ) (s : ℕ → ℝ) (j n : ℕ) : ℝ :=
  if n ∈ I ∧ shifted W j n then s (n - j) * Real.log n else 0

theorem d_shift (I : Finset ℕ) (W : Set ℕ) (s : ℕ → ℝ) (j m : ℕ) :
    d I W s j (m + j) = if m + j ∈ I ∧ m ∈ W then s m * Real.log (m + j : ℕ) else 0 := by
  simp [d, shifted]

theorem B_product (hR : Mask R) (hW : Active R W) (hE : Background R W E)
    (s : ℕ → ℝ) (I : Finset ℕ) (n : ℕ) :
    f I (B W E s) n * f I (B W E s) (n + 2) =
      if n ∈ I ∧ n + 2 ∈ I ∧ n ∈ W ∧ s n = 1 then
        Real.log n * Real.log (n + 2 : ℕ) else 0 := by
  have hp := (pairs hR hW hE s n).2
  by_cases h : n ∈ I ∧ n + 2 ∈ I ∧ n ∈ W ∧ s n = 1
  · obtain ⟨ha, hb⟩ := hp.mpr h.2.2
    rw [ite_eq_left h]
    simp [f, h.1, h.2.1, ha, hb]
  · rw [ite_eq_right h]
    by_cases ha : n ∈ I ∧ n ∈ B W E s
    · have hb : ¬ (n + 2 ∈ I ∧ n + 2 ∈ B W E s) :=
        fun k => h ⟨ha.1, k.1, hp.mp ⟨ha.2, k.2⟩⟩
      simp [f, hb]
    · simp [f, ha]

theorem B_sum (hR : Mask R) (hW : Active R W) (hE : Background R W E)
    (s : ℕ → ℝ) (I : Finset ℕ) :
    (∑ n ∈ I, f I (B W E s) n * f I (B W E s) (n + 2)) =
    ∑ n ∈ I.filter (fun n => n + 2 ∈ I ∧ n ∈ W ∧ s n = 1),
      Real.log n * Real.log (n + 2 : ℕ) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  rw [B_product hR hW hE]
  simp [hn]

theorem decomposition (hW : Active R W) (hE : Background R W E) (hs : Signed W s)
    (I : Finset ℕ) (n : ℕ) :
    f I (A W E s) n = g I W E n + (d I W s 2 n - d I W s 0 n) / 2 ∧
    f I (B W E s) n = g I W E n + (d I W s 2 n + d I W s 0 n) / 2 := by
  have h0 : shifted W 0 n ↔ n ∈ W := by simp [shifted]
  by_cases hi : n ∈ I
  · by_cases hw : n ∈ W
    · have hl := no_shift hW (hW n hw).1
      have he := (hE.2.1 n hw).1
      rcases hs n hw with h | h <;>
        norm_num [f, g, d, A, B, hi, hw, hl, h0, he, h] <;> ring
    · by_cases hr : shifted W 2 n
      · have he : n ∉ E := by
          simpa only [Nat.sub_add_cancel hr.1] using (hE.2.1 _ hr.2).2
        rcases hs _ hr.2 with h | h <;>
          norm_num [f, g, d, A, B, hi, hw, hr, h0, he, h]
        ring
      · simp [f, g, d, A, B, hi, hw, hr, h0]
  · simp [f, g, d, hi]

abbrev Label := Fin 5

noncomputable def mass (p : ℝ) (i : Label) : ℝ :=
  ![1 - 2 * p, p - p ^ 2, p - p ^ 2, p ^ 2, p ^ 2] i

theorem mass_sum (p : ℝ) : ∑ i, mass p i = 1 := by
  simp [Fin.sum_univ_succ, mass]
  ring

theorem mass_nonneg {p : ℝ} (h : 0 ≤ p) (hp : p ≤ 1 / 2) (i : Label) : 0 ≤ mass p i := by
  have ht : 0 ≤ p - p ^ 2 := by nlinarith
  fin_cases i <;> norm_num [mass] <;> nlinarith [sq_nonneg p]

def Star (i : Label) : Prop := i = 3 ∨ i = 4

def side (n : ℕ) (i : Label) : Prop :=
  if n % 6 = 5 then i = 1 ∨ i = 3 else i = 2 ∨ i = 4

def start (n : ℕ) : ℕ := if n % 6 = 5 then n else n - 2

theorem start_pair {m : ℕ} (hm : m % 6 = 5) :
    start m = m ∧ start (m + 2) = m ∧ (m + 2) % 6 ≠ 5 := by
  have h : (m + 2) % 6 ≠ 5 := by omega
  simp [start, hm, h]

theorem start_active (hW : Active R W) (n : ℕ) :
    (n ∈ W ∨ shifted W 2 n) ↔ start n ∈ W := by
  by_cases h : n % 6 = 5
  · simp [start, h, no_shift hW h]
  · have hn : n ∉ W := fun hw => h (hW _ hw).1
    simp only [hn, false_or, shifted, start, ite_eq_right h]
    exact ⟨And.right, fun hw => ⟨by have := (hW _ hw).1; omega, hw⟩⟩

def active (R : Set ℕ) (a : ℕ → Label) : Set ℕ := {m | Eligible R m ∧ Star (a m)}

def background (R : Set ℕ) (a : ℕ → Label) : Set ℕ :=
  {n | n ∈ R ∧ start n ∉ active R a ∧ side n (a (start n))}

theorem active_ok (R : Set ℕ) (a : ℕ → Label) : Active R (active R a) := fun _ h => h.1

theorem background_ok (R : Set ℕ) (a : ℕ → Label) :
    Background R (active R a) (background R a) := by
  refine ⟨fun _ h => h.1, ?_, ?_⟩
  · intro m hm
    obtain ⟨h0, h2, _⟩ := start_pair hm.1.1
    exact ⟨fun h => h.2.1 (h0.symm ▸ hm), fun h => h.2.1 (h2.symm ▸ hm)⟩
  · intro m hm hl hr
    obtain ⟨h0, h2, hne⟩ := start_pair hm
    have l := hl.2.2
    have r := hr.2.2
    simp only [side, hm, hne, h0, h2, ite_true, ite_false] at l r
    have h : ∀ i : Label, (i = 1 ∨ i = 3) → (i = 2 ∨ i = 4) → False := by decide
    exact h (a m) l r

noncomputable def selection (R : Set ℕ) (n : ℕ) (i : Label) : ℝ :=
  if Eligible R (start n) ∧ Star i then 1 / 2 else if side n i then 1 else 0

theorem selection_mean (p : ℝ) (R : Set ℕ) (n : ℕ) :
    ∑ i, mass p i * selection R n i = p := by
  by_cases h : Eligible R (start n) <;> by_cases hn : n % 6 = 5 <;>
    norm_num [Fin.sum_univ_succ, mass, selection, Star, side, h, hn] <;> ring

theorem g_local (I : Finset ℕ) (R : Set ℕ) (a : ℕ → Label) (n : ℕ) :
    g I (active R a) (background R a) n = selection R n (a (start n)) * f I R n := by
  have hW := active_ok R a
  simp only [g, start_active hW]
  by_cases h : start n ∈ active R a
  · have hr : n ∈ R := by
      rcases (start_active hW n).mpr h with hw | hw
      · exact (hW n hw).2.1
      · exact right_mem hW hw
    have hj : Eligible R (start n) ∧ Star (a (start n)) := h
    rw [ite_eq_left h]
    by_cases hi : n ∈ I <;> simp [selection, hj, f, hi, hr]
    ring
  · have hj : ¬ (Eligible R (start n) ∧ Star (a (start n))) := h
    rw [ite_eq_right h]
    by_cases hs : side n (a (start n)) <;> simp [selection, hj, hs, f, background, h]

section
variable {ι : Type} [Fintype ι]

noncomputable def weight (p : ι → ℝ) (a : ι → Label) : ℝ := ∏ i, mass (p i) (a i)

theorem weight_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 / 2) (a : ι → Label) :
    0 ≤ weight p a := Finset.prod_nonneg fun i _ => mass_nonneg (hp i).1 (hp i).2 _

variable [DecidableEq ι]

theorem weight_sum (p : ι → ℝ) : ∑ a, weight p a = 1 := by
  have h := Fintype.prod_sum (κ := fun _ : ι => Label) (fun i j => mass (p i) j)
  simpa [mass_sum, weight] using h.symm

theorem expectation_prod (p : ι → ℝ) (q : ι → Label → ℝ) :
    (∑ a : ι → Label, weight p a * ∏ i, q i (a i)) = ∏ i, ∑ l, mass (p i) l * q i l := by
  rw [Fintype.prod_sum (κ := fun _ => Label) (fun i j => mass (p i) j * q i j)]
  simp [weight, Finset.prod_mul_distrib]

theorem expectation_eval (p : ι → ℝ) (i : ι) (F : Label → ℝ) :
    (∑ a : ι → Label, weight p a * F (a i)) = ∑ l, mass (p i) l * F l := by
  have h := expectation_prod p (fun k l => if i = k then F l else 1)
  simp only [Fintype.prod_ite_eq] at h
  rw [h]
  calc
    _ = ∏ k, if i = k then (∑ l, mass (p k) l * F l) else 1 := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : i = k <;> simp [hk, mass_sum]
    _ = _ := Fintype.prod_ite_eq i (fun k => ∑ l, mass (p k) l * F l)

theorem expectation_pair (p : ι → ℝ) {i j : ι} (hij : i ≠ j) (F G : Label → ℝ) :
    (∑ a : ι → Label, weight p a * (F (a i) * G (a j))) =
    (∑ l, mass (p i) l * F l) * (∑ l, mass (p j) l * G l) := by
  have h := expectation_prod p (fun k l =>
    (if i = k then F l else 1) * (if j = k then G l else 1))
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq] at h
  rw [h]
  calc
    _ = ∏ k, ((if i = k then (∑ l, mass (p k) l * F l) else 1) *
        (if j = k then (∑ l, mass (p k) l * G l) else 1)) := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases hi : i = k
      · subst k
        simp [Ne.symm hij]
      · by_cases hj : j = k
        · subst k
          simp [hij]
        · simp [hi, hj, mass_sum]
    _ = _ := by rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq, Fintype.prod_ite_eq]
end

variable {D : Finset ℕ}

def extend (a : D → Label) (m : ℕ) : Label := if h : m ∈ D then a ⟨m, h⟩ else 0

theorem g_expect (p : ℕ → ℝ) (I : Finset ℕ) (R : Set ℕ) (n : ℕ)
    (hD : n ∈ I → n ∈ R → start n ∈ D) :
    (∑ a : D → Label, weight (fun i : D => p i) a *
      g I (active R (extend a)) (background R (extend a)) n) = p (start n) * f I R n := by
  simp_rw [g_local, ← mul_assoc]
  rw [← Finset.sum_mul]
  by_cases h : start n ∈ D
  · simp only [extend, dite_eq_left h]
    rw [expectation_eval (fun i : D => p i) ⟨start n, h⟩ (selection R n), selection_mean]
  · have hz : ¬ (n ∈ I ∧ n ∈ R) := fun k => h (hD k.1 k.2)
    simp [f, hz]

theorem g_expect_pair (p : ℕ → ℝ) (I : Finset ℕ) (R : Set ℕ) (n m : ℕ)
    (hn : start n ∈ D) (hm : start m ∈ D) (hne : start n ≠ start m) :
    (∑ a : D → Label, weight (fun i : D => p i) a *
      (g I (active R (extend a)) (background R (extend a)) n *
       g I (active R (extend a)) (background R (extend a)) m)) =
    (p (start n) * f I R n) * (p (start m) * f I R m) := by
  have h : (⟨start n, hn⟩ : D) ≠ ⟨start m, hm⟩ := fun e => hne (congrArg Subtype.val e)
  have hp := expectation_pair (fun i : D => p i) h
    (fun i => selection R n i * f I R n) (fun i => selection R m i * f I R m)
  simp only [g_local, extend, dite_eq_left hn, dite_eq_left hm]
  rw [hp]
  simp_rw [← mul_assoc, ← Finset.sum_mul, selection_mean]
  ring

theorem active_expect (p : ℕ → ℝ) (R : Set ℕ) (m : ℕ) (hm : m ∈ D) :
    (∑ a : D → Label, weight (fun i : D => p i) a *
      (if m ∈ active R (extend a) then 1 else 0)) =
    if Eligible R m then 2 * p m ^ 2 else 0 := by
  simp only [active, Set.mem_ofPred_eq, extend, dite_eq_left hm]
  rw [expectation_eval (fun i : D => p i) ⟨m, hm⟩
    (fun i => if Eligible R m ∧ Star i then (1 : ℝ) else 0)]
  by_cases h : Eligible R m <;> norm_num [Fin.sum_univ_succ, mass, Star, h]
  ring

noncomputable def starSign (a : ℕ → Label) (m : ℕ) : ℝ := if a m = 4 then 1 else -1

theorem starSign_signed (a : ℕ → Label) (W : Set ℕ) : Signed W (starSign a) := by
  intro m _
  by_cases h : a m = 4 <;> simp [starSign, h]

noncomputable def sampleB (R : Set ℕ) (a : ℕ → Label) : Set ℕ :=
  B (active R a) (background R a) (starSign a)

theorem B_product_expect (hR : Mask R) (p : ℕ → ℝ) (I : Finset ℕ) (m : ℕ) (hm : m ∈ D) :
    (∑ a : D → Label, weight (fun i : D => p i) a *
      (f I (sampleB R (extend a)) m * f I (sampleB R (extend a)) (m + 2))) =
    p m ^ 2 * (f I R m * f I R (m + 2)) := by
  let q : Label → ℝ := fun i => if i = 4 then 1 else 0
  have hq : (∑ a : D → Label, weight (fun i : D => p i) a * q (a ⟨m, hm⟩)) = p m ^ 2 := by
    rw [expectation_eval _ _ q]
    norm_num [Fin.sum_univ_succ, mass, q]
  rw [← hq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  unfold sampleB
  rw [B_product hR (active_ok R (extend a)) (background_ok R (extend a)), mul_assoc]
  congr 1
  by_cases hi : m ∈ I ∧ m ∈ R
  · by_cases hj : m + 2 ∈ I ∧ m + 2 ∈ R
    · have he : Eligible R m := ⟨pair_residue hR hi.2 hj.2, hi.2, hj.2⟩
      by_cases h : a ⟨m, hm⟩ = 4 <;>
        norm_num [f, hi.1, hi.2, hj.1, hj.2, active, he, Star, starSign, extend, hm, q, h]
    · have ht : ¬ (m ∈ I ∧ m + 2 ∈ I ∧ m ∈ active R (extend a) ∧
          starSign (extend a) m = 1) := fun h => hj ⟨h.2.1, h.2.2.1.1.2.2⟩
      simp [f, ht, hj]
  · have ht : ¬ (m ∈ I ∧ m + 2 ∈ I ∧ m ∈ active R (extend a) ∧
        starSign (extend a) m = 1) := fun h => hi ⟨h.1, h.2.2.1.1.2.1⟩
    simp [f, ht, hi]

end Ref06Edges

namespace TwinR06Terminal

open Filter

noncomputable section

abbrev Kernel := ℤ → ℝ

def I (X : ℕ) := Finset.Ioc X (2 * X)

def J (X : ℕ) := Finset.Ioc (2 * X) (4 * X)

def D (X t : ℕ) := (I X).filter (fun n => t - n ∈ I X)

def S : ℝ := 2 * ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else (1 : ℝ)

def sing (t : ℕ) : ℝ :=
  if Even t then S * ∏ p ∈ t.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / (p - 2 : ℝ) else 0

def target (X t : ℕ) := sing t * (D X t).card

def Y (X : ℕ) : ℝ :=
  let L := Real.log (X : ℝ)
  (X : ℝ) ^ (Real.sqrt (Real.log (Real.log L)) / Real.log L)

def Supported (X : ℕ) (A B : Set ℕ) : Prop :=
  ∀ n ∈ I X, n ∈ A ∪ B → ∀ p ∈ n.primeFactors, Y X < (p : ℝ)

def disparity (X : ℕ) (A B : Set ℕ) : ℝ := by
  classical
  exact (((I X).filter (fun n => ¬(n ∈ A ↔ n ∈ B))).card : ℝ)

def f (X : ℕ) (U : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact if n ∈ I X ∧ n ∈ U then Real.log n else 0

def twinMean (X : ℕ) (B : Set ℕ) :=
  (∑ n ∈ I X, f X B n * f X B (n + 2)) / (S * X)

def R (X : ℕ) (U : Set ℕ) (t : ℕ) := ∑ n ∈ I X, f X U n * f X U (t - n)

def conv (X : ℕ) (u v : Kernel) (t : ℕ) := ∑ n ∈ D X t, u n * v ↑(t - n)

def win (X : ℕ) (v : Kernel) (m : ℤ) := if (X : ℤ) < m ∧ m ≤ 2 * (X : ℤ) then v m else 0

theorem conv_integer (X : ℕ) (u v : Kernel) (t : ℕ) :
    conv X u v t = ∑ n ∈ I X, u n * win X v ((t : ℤ) - n) := by
  unfold conv D
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  have he : (t - n ∈ I X) ↔ ((X : ℤ) < (t : ℤ) - n ∧ (t : ℤ) - n ≤ 2 * (X : ℤ)) := by
    rw [I, Finset.mem_Ioc]
    omega
  unfold win
  by_cases h : t - n ∈ I X
  · have hh := he.mp h
    have hc : ((t - n : ℕ) : ℤ) = (t : ℤ) - n := by omega
    rw [if_pos h, if_pos hh, hc]
  · rw [if_neg h, if_neg (mt he.mpr h), mul_zero]

theorem conv_comm (X : ℕ) (u v : Kernel) (t : ℕ) : conv X u v t = conv X v u t := by
  have hinv : ∀ n ∈ D X t, t - (t - n) = n := by
    intro n hn
    have hp := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).2
    omega
  have hmem : ∀ n ∈ D X t, t - n ∈ D X t := by
    intro n hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).2,
      (hinv n hn).symm ▸ (Finset.mem_filter.mp hn).1⟩
  unfold conv
  refine Finset.sum_nbij' (fun n => t - n) (fun n => t - n) hmem hmem hinv hinv ?_
  intro n hn
  rw [hinv n hn, mul_comm]

theorem R_eq (X t : ℕ) (U : Set ℕ) (u : Kernel) (hu : ∀ n ∈ I X, f X U n = u n) :
    R X U t = conv X u u t := by
  classical
  unfold R conv
  symm
  calc
    _ = ∑ n ∈ D X t, f X U n * f X U (t - n) := by
      apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hn
      rw [hu n h₁, hu (t - n) h₂]
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro n hn h
      have hout : t - n ∉ I X := fun hm => h (Finset.mem_filter.mpr ⟨hn, hm⟩)
      simp [f, hout]

def blend (g q r : Kernel) (s : ℝ) : Kernel := fun n => g n + (q n + s * r n) / 2

theorem split_right (X : ℕ) (u g q r : Kernel) (s : ℝ) (t : ℕ) :
    conv X u (blend g q r s) t = conv X u g t + (conv X u q t + s * conv X u r t) / 2 := by
  unfold conv
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  unfold blend
  ring

theorem split_left (X : ℕ) (u g q r : Kernel) (s : ℝ) (t : ℕ) :
    conv X (blend g q r s) u t = conv X g u t + (conv X q u t + s * conv X r u t) / 2 := by
  rw [conv_comm X _ u, split_right, conv_comm X u g, conv_comm X u q, conv_comm X u r]

def Split (X : ℕ) (A B : Set ℕ) (g q r : Kernel) : Prop :=
  ∀ n ∈ I X, f X A n = g n + (q n - r n) / 2 ∧ f X B n = g n + (q n + r n) / 2

def center (X : ℕ) (g q r : Kernel) (t : ℕ) :=
  conv X g g t + conv X g q t + (conv X q q t + conv X r r t) / 4

def shift (X : ℕ) (g q r : Kernel) (t : ℕ) := conv X g r t + conv X q r t / 2

theorem expand {X : ℕ} {A B : Set ℕ} {g q r : Kernel}
    (h : Split X A B g q r) (t : ℕ) :
    R X A t = center X g q r t - shift X g q r t ∧
    R X B t = center X g q r t + shift X g q r t := by
  have ha : ∀ n ∈ I X, f X A n = blend g q r (-1) n := by
    intro n hn
    rw [(h n hn).1, blend]
    ring
  have hb : ∀ n ∈ I X, f X B n = blend g q r 1 n := by
    intro n hn
    rw [(h n hn).2, blend, one_mul]
  rw [R_eq X t A _ ha, R_eq X t B _ hb]
  unfold center shift
  constructor <;>
    rw [split_left, split_right, split_right, split_right, conv_comm X q g,
      conv_comm X r g, conv_comm X r q] <;> ring

theorem difference {X : ℕ} {A B : Set ℕ} {g q r : Kernel}
    (h : Split X A B g q r) (t : ℕ) :
    R X A t - R X B t = -2 * conv X g r t - conv X q r t := by
  rw [(expand h t).1, (expand h t).2, shift]
  ring

def energy (X : ℕ) (u v : Kernel) := ∑ t ∈ J X, (conv X u v t)^2

theorem energy_transfer {X : ℕ} {A B : Set ℕ} {g q r : Kernel} {K : ℝ}
    (h : Split X A B g q r)
    (hu : energy X g r ≤ K * (X : ℝ)^2) (hv : energy X q r ≤ K * (X : ℝ)^2) :
    (∑ t ∈ J X, (R X A t - R X B t)^2) ≤ 9 * K * (X : ℝ)^2 := by
  calc
    _ ≤ ∑ t ∈ J X, (6 * (conv X g r t)^2 + 3 * (conv X q r t)^2) := by
      apply Finset.sum_le_sum
      intro t _
      rw [difference h]
      nlinarith only [sq_nonneg (conv X g r t - conv X q r t)]
    _ = 6 * energy X g r + 3 * energy X q r := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rfl
    _ ≤ 6 * (K * (X : ℝ)^2) + 3 * (K * (X : ℝ)^2) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num))
        (mul_le_mul_of_nonneg_left hv (by norm_num))
    _ = _ := by ring

def power (X : ℕ) := (X : ℝ) ^ (0.99999 : ℝ)

def Small (X : ℕ) (g q r : Kernel) : Prop :=
  ∀ t ∈ J X, |conv X g q t| ≤ power X ∧ |conv X g r t| ≤ power X ∧
    |conv X q q t| ≤ power X ∧ |conv X r r t| ≤ power X ∧ |conv X q r t| ≤ power X

theorem scalar_error {a b x y z d : ℝ} (ha : |a| ≤ d) (hb : |b| ≤ d)
    (hx : |x| ≤ d) (hy : |y| ≤ d) (hz : |z| ≤ d) (w : ℝ) :
    |w + a + (x + y) / 4 - (b + z / 2) - w| ≤ 3 * d ∧
    |w + a + (x + y) / 4 + (b + z / 2) - w| ≤ 3 * d := by
  rw [abs_le] at ha hb hx hy hz
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem uniform_transfer {X : ℕ} {A B : Set ℕ} {g q r : Kernel}
    (h : Split X A B g q r) (hs : Small X g q r) (t : ℕ) (ht : t ∈ J X) :
    |R X A t - conv X g g t| ≤ 3 * power X ∧ |R X B t - conv X g g t| ≤ 3 * power X := by
  rw [(expand h t).1, (expand h t).2]
  obtain ⟨ha, hb, hx, hy, hz⟩ := hs t ht
  exact scalar_error ha hb hx hy hz (conv X g g t)

theorem absorb (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, power X ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ C := by
  have he : ∀ᶠ X : ℕ in atTop,
      ‖Real.log (X : ℝ) ^ C‖ ≤ 1 * ‖(X : ℝ) ^ (0.00001 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_rpow_atTop C (show (0 : ℝ) < 0.00001 by norm_num)).bound
        (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [he, eventually_gt_atTop (1 : ℕ)] with X hx hX
  have hx1 : (1 : ℝ) < X := by exact_mod_cast hX
  have hpos : (0 : ℝ) < X := zero_lt_one.trans hx1
  have hl := Real.rpow_pos_of_pos (Real.log_pos hx1) C
  rw [Real.norm_eq_abs, abs_of_pos hl, one_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hpos.le _)] at hx
  apply (le_div_iff₀ hl).mpr
  unfold power
  calc
    _ ≤ (X : ℝ) ^ (0.99999 : ℝ) * (X : ℝ) ^ (0.00001 : ℝ) :=
      mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hpos.le _)
    _ = (X : ℝ) := by
      rw [← Real.rpow_add hpos, show (0.99999 : ℝ) + 0.00001 = 1 by norm_num, Real.rpow_one]

theorem combine {a b c d M x l : ℝ} (ha : |a - b| ≤ 3 * d) (hb : |b - c| ≤ M * x / l)
    (hd : d ≤ x / l) : |a - c| ≤ (M + 3) * x / l := by
  calc
    _ ≤ |a - b| + |b - c| := abs_sub_le a b c
    _ ≤ 3 * (x / l) + M * x / l :=
      (add_le_add (ha.trans (mul_le_mul_of_nonneg_left hd (by norm_num))) hb)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem assemble (A B : Set ℕ) (K : ℝ) (g d₂ d₀ : ℕ → Kernel)
    (hA : 0 ∉ A) (hB : 0 ∉ B) (hgap : ∀ n ∈ A, n + 2 ∉ A) (hK : 0 < K)
    (hsupport : ∀ᶠ X : ℕ in atTop, Supported X A B)
    (hcount : ∀ᶠ X : ℕ in atTop, disparity X A B ≤ K * X / (Real.log (X : ℝ))^2)
    (htwin : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, |twinMean X B - 1| ≤ ε)
    (hbase : ∀ C : ℝ, 0 < C → ∃ M : ℝ, 0 < M ∧ ∀ᶠ X : ℕ in atTop,
      ∀ t ∈ J X, |conv X (g X) (g X) t - target X t| ≤ M * X / (Real.log (X : ℝ)) ^ C)
    (hsplit : ∀ᶠ X : ℕ in atTop, Split X A B (g X) (d₂ X) (d₀ X))
    (hsmall : ∀ᶠ X : ℕ in atTop, Small X (g X) (d₂ X) (d₀ X))
    (heg : ∀ᶠ X : ℕ in atTop, energy X (g X) (d₀ X) ≤ K * (X : ℝ)^2)
    (hed : ∀ᶠ X : ℕ in atTop, energy X (d₂ X) (d₀ X) ≤ K * (X : ℝ)^2) : (by
  classical
  exact
    let S := 2 * ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else (1 : ℝ)
    let big := fun (y : ℝ) (n : ℕ) => ∀ p ∈ n.primeFactors, y < (p : ℝ)
    let sing := fun t : ℕ => if Even t then S*∏ p ∈ t.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ) else 0
    ∃ A B : Set ℕ, 0 ∉ A ∧ 0 ∉ B ∧ (∀ n ∈ A, n+2 ∉ A) ∧ ∃ K : ℝ, 0 < K ∧
    ∀ C : ℝ, 0 < C → ∃ M : ℝ, 0 < M ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let I := Finset.Ioc X (2*X)
    let L := Real.log (X : ℝ)
    let Y := (X:ℝ)^(Real.sqrt (Real.log (Real.log L))/Real.log L)
    let f := fun (U : Set ℕ) (n : ℕ) => if n ∈ I ∧ n ∈ U then Real.log n else 0
    let J := Finset.Ioc (2*X) (4*X)
    let R := fun (U : Set ℕ) (t : ℕ) => ∑ n ∈ I, f U n*f U (t-n)
    (∀ n ∈ I, n ∈ A ∪ B → big Y n) ∧
    ((I.filter (fun n => ¬(n ∈ A ↔ n ∈ B))).card:ℝ) ≤ K*X/L^2 ∧
    |(∑ n ∈ I, f B n*f B (n+2))/(S*X)-1| ≤ ε ∧
    (∑ t ∈ J, (R A t-R B t)^2) ≤ K*(X:ℝ)^2 ∧
    ∀ t ∈ J, ∀ U ∈ ({A,B}:Finset (Set ℕ)), |R U t-sing t*(I.filter (fun n => t-n ∈ I)).card| ≤ M*X/L^C) := by
  classical
  refine ⟨A, B, hA, hB, hgap, 9 * K, by positivity, ?_⟩
  intro C hC
  obtain ⟨M, hM, hm⟩ := hbase C hC
  refine ⟨M + 3, by positivity, ?_⟩
  intro ε hε
  apply eventually_atTop.mp
  filter_upwards [hsupport, hcount, htwin ε hε, hm, hsplit, hsmall, heg, hed, absorb C]
    with X hs hc ht hb hsplitX hsmallX hg hd hp
  refine ⟨hs, ?_, ht, energy_transfer hsplitX hg hd, ?_⟩
  · exact hc.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show K ≤ 9 * K by linarith only [hK]) (Nat.cast_nonneg X)) (sq_nonneg _))
  · intro t hJ U hU
    obtain ⟨ha, hu⟩ := uniform_transfer hsplitX hsmallX t hJ
    rcases Finset.mem_insert.mp hU with rfl | hU
    · exact combine ha (hb t hJ) hp
    · rw [Finset.mem_singleton.mp hU]
      exact combine hu (hb t hJ) hp

end

end TwinR06Terminal
