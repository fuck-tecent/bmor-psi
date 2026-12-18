import Mathlib

section
open MeasureTheory
noncomputable section
namespace TriD04cV2Proof

def P (U v : ℝ) : ℝ := U/(Real.pi*(1+U^2*v^2))

def densN (U : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    let v := Real.log ((n:ℝ)/x)
    if |v| ≤ 1 then ArithmeticFunction.vonMangoldt n * P U v * Real.exp (-v/2)/x else 0

def bg (U : ℝ) : ℝ := ∫ v in Set.Icc (-1:ℝ) 1, P U v * Real.exp (v/2)

def dens (U : ℝ) (N : ℕ) (x : ℝ) : ℝ := densN U N x - bg U

def D (N : ℕ) (u v w : ℝ) : ℝ :=
  let I := Finset.Icc 1 N
  let A : ℝ → ℕ → ℝ := fun r n => (n:ℝ)*Real.exp (-r)
  let B : ℝ → ℕ → ℝ := fun r n =>
    if 2 ≤ A r n then ArithmeticFunction.vonMangoldt n else 0
  (∑ n ∈ I, ∑ m ∈ I, if A v n + A w m ≤ u then B v n * B w m else 0)
   - Real.exp w*(∑ n ∈ I, B v n * max 0 (u-A v n-2))
   - Real.exp v*(∑ m ∈ I, B w m * max 0 (u-A w m-2))
   + Real.exp (v+w)*(max 0 (u-4))^2/2

def W (U : ℝ) (N : ℕ) (u v w : ℝ) : ℝ :=
  P U v*P U w*Real.exp (-(v+w)/2)*D N u v w

def S (U : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  ∫ v in Set.Icc (-1:ℝ) 1, ∫ w in Set.Icc (-1:ℝ) 1, W U N u v w

end TriD04cV2Proof
end
end

section
namespace TriD04cV2Proof
open MeasureTheory ArithmeticFunction

noncomputable def dens_cauchy (U n x : ℝ) : ℝ :=
  let y := U / (3 * n)
  27 * (y / (1 + (y * (x - n)) ^ 2))

theorem dens_cauchy_nonneg {U n : ℝ} (hU : 0 < U) (hn : 0 < n) (x : ℝ) :
    0 ≤ dens_cauchy U n x := by
  unfold dens_cauchy
  dsimp only
  positivity

theorem dens_cauchy_cont (U n : ℝ) : Continuous (dens_cauchy U n) := by
  unfold dens_cauchy
  dsimp only
  fun_prop (disch := intros; positivity)

theorem dens_cauchy_int (U n : ℝ) {a b : ℝ} (h : a ≤ b) :
    (∫ x in Set.Ioc a b, dens_cauchy U n x) ≤ 108 := by
  let y := U / (3 * n)
  let F := fun x : ℝ => 27 * Real.arctan (y * (x - n))
  have hd (x : ℝ) (_hx : x ∈ Set.uIcc a b) : HasDerivAt F (dens_cauchy U n x) x := by
    have d := ((Real.hasDerivAt_arctan _).comp x
      (((hasDerivAt_id' x).sub_const n).const_mul y)).const_mul (27 : ℝ)
    convert d using 1
    · rfl
    unfold dens_cauchy
    dsimp [y]
    ring
  rw [← intervalIntegral.integral_of_le h, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((dens_cauchy_cont U n).intervalIntegrable a b)]
  dsimp [F]
  linarith [Real.arctan_lt_pi_div_two (y * (b - n)),
    Real.neg_pi_div_two_lt_arctan (y * (a - n)), Real.pi_lt_four]

theorem dens_exp3 {v : ℝ} (hv : v ≤ 1) : Real.exp v ≤ 3 := by
  exact (Real.exp_le_exp.mpr hv).trans (by linarith [Real.exp_one_lt_d9])

theorem dens_cutoff {n x : ℝ} (hn : 0 < n) (hx : 0 < x)
    (hv : Real.log (n / x) ≤ 1) : n ≤ 3 * x := by
  have e := dens_exp3 hv
  rw [Real.exp_log (div_pos hn hx)] at e
  exact (div_le_iff₀ hx).mp e

theorem dens_log_sep {n x : ℝ} (hn : 0 < n) (hx : 0 < x)
    (hv : |Real.log (n / x)| ≤ 1) : |x - n| ≤ 3 * n * |Real.log (n / x)| := by
  let v := Real.log (n / x)
  have inv : Real.log (x / n) = -v := by
    dsimp [v]
    rw [Real.log_div hx.ne' hn.ne', Real.log_div hn.ne' hx.ne']
    ring
  have hxn : x ≤ 3 * n := dens_cutoff hx hn (by rw [inv]; exact neg_le.mp (abs_le.mp hv).1)
  have h : v + 1 ≤ n / x := by linarith [Real.log_le_sub_one_of_pos (div_pos hn hx)]
  have k : -v + 1 ≤ x / n := by
    have r := Real.log_le_sub_one_of_pos (div_pos hx hn)
    rw [inv] at r
    linarith
  apply abs_le.mpr
  constructor
  · have w := (le_div_iff₀ hn).mp k
    have m := mul_le_mul_of_nonneg_left (le_abs_self v) hn.le
    have p := mul_nonneg hn.le (abs_nonneg v)
    change -(3 * n * |v|) ≤ x - n
    linarith
  · have w := (le_div_iff₀ hx).mp h
    have m := mul_le_mul_of_nonneg_right (neg_le_abs v) hx.le
    have p := mul_le_mul_of_nonneg_left hxn (abs_nonneg v)
    change x - n ≤ 3 * n * |v|
    linarith

theorem dens_cmp {U n x : ℝ} (hU : 0 < U) (hn : 0 < n) (hx : 0 < x)
    (hv : |Real.log (n / x)| ≤ 1) :
    P U (Real.log (n / x)) * Real.exp (-Real.log (n / x) / 2) / x ≤ dens_cauchy U n x := by
  let v := Real.log (n / x)
  let y := U / (3 * n)
  have hy : 0 < y := by dsimp [y]; positivity
  have hs : |y * (x - n)| ≤ U * |v| := by
    rw [abs_mul, abs_of_pos hy]
    calc
      _ ≤ y * (3 * n * |v|) := mul_le_mul_of_nonneg_left (dens_log_sep hn hx hv) hy.le
      _ = _ := by dsimp [y]; field_simp
  have hd : 1 + (y * (x - n)) ^ 2 ≤ 1 + U ^ 2 * v ^ 2 := by
    have s := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs, mul_pow U, sq_abs] at s
    exact add_le_add_right s _
  have hv' : |v| ≤ 1 := hv
  have he : Real.exp (-v / 2) ≤ 3 := dens_exp3 (by linarith [(abs_le.mp hv').1])
  have hn' := dens_cutoff hn hx (abs_le.mp hv).2
  have hl : n * Real.exp (-v / 2) ≤ 9 * x * Real.pi := by
    nlinarith [Real.pi_gt_three, mul_le_mul_of_nonneg_left he hn.le]
  have hu : U * Real.exp (-v / 2) / (x * Real.pi) ≤ 27 * y := by
    dsimp [y]
    field_simp
    rw [neg_div] at hl
    linarith
  calc
    _ = (U * Real.exp (-v / 2) / (x * Real.pi)) / (1 + U ^ 2 * v ^ 2) := by
      unfold P
      dsimp [v]
      field_simp
    _ ≤ 27 * y / (1 + (y * (x - n)) ^ 2) := le_trans
      (div_le_div_of_nonneg_right hu (by positivity))
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hd)
    _ = _ := by unfold dens_cauchy; dsimp [y]; ring

theorem dens_maj {U u : ℝ} (hU : 0 < U) (N : ℕ) {x : ℝ} (hx : 0 < x) (hxu : x ≤ u) :
    ‖densN U N x‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊3 * u⌋₊, vonMangoldt n * dens_cauchy U n x := by
  unfold densN
  refine le_trans (norm_sum_le _ _) ?_
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N,
        if (n : ℝ) ≤ 3 * u then vonMangoldt n * dens_cauchy U n x else 0 := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn' : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hm : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
      dsimp only
      by_cases hv : |Real.log ((n : ℝ) / x)| ≤ 1
      · have hnu : (n : ℝ) ≤ 3 * u := by linarith [dens_cutoff hn' hx (abs_le.mp hv).2]
        rw [ite_eq_left hv, ite_eq_left hnu, Real.norm_eq_abs, abs_of_nonneg (by unfold P; positivity)]
        exact (by
          rw [mul_assoc, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (dens_cmp hU hn' hx hv) hm)
      · rw [ite_eq_right hv, norm_zero]
        split
        · exact mul_nonneg hm (dens_cauchy_nonneg hU hn' x)
        · exact le_rfl
    _ ≤ _ := by
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨inN, hnu⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp inN).1, Nat.le_floor hnu⟩
      · intro n hn _
        have hn' : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        exact mul_nonneg vonMangoldt_nonneg (dens_cauchy_nonneg hU hn' x)

theorem dens_int_maj {U u a : ℝ} (hU : 0 < U) (N : ℕ) (ha : 0 < a) :
    (∫ x in Set.Ioc a u, ‖densN U N x‖) ≤
      ∑ n ∈ Finset.Icc 1 ⌊3 * u⌋₊, vonMangoldt n * (∫ x in Set.Ioc a u, dens_cauchy U n x) := by
  let f := fun (n : ℕ) (x : ℝ) => vonMangoldt n * dens_cauchy U n x
  let s := Finset.Icc 1 ⌊3 * u⌋₊
  have hi : ∀ n ∈ s, Integrable (f n) (volume.restrict (Set.Ioc a u)) := by
    intro n _
    exact (dens_cauchy_cont U n).integrableOn_Ioc.const_mul _
  calc
    _ ≤ ∫ x in Set.Ioc a u, ∑ n ∈ s, f n x := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
        (integrable_finsetSum s hi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact dens_maj hU N (ha.trans hx.1) hx.2
    _ = _ := by
      rw [integral_finsetSum s hi]
      exact Finset.sum_congr rfl fun n _ => integral_const_mul _ _

theorem dens_psi {u : ℝ} (hu : 0 ≤ u) :
    (∑ n ∈ Finset.Icc 1 ⌊3 * u⌋₊, vonMangoldt n) ≤ 24 * u := by
  have h := Chebyshev.psi_le_const_mul_self (x := 3 * u) (by positivity)
  have hset : Finset.Icc 1 ⌊3 * u⌋₊ = Finset.Ioc 0 ⌊3 * u⌋₊ := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hset]
  refine le_trans h ?_
  nlinarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]

theorem dens_far_pt {U n u x : ℝ} (hU : 0 < U) (hn : 0 < n) (hnu : n ≤ 3 * u)
    (hx : x ∈ Set.Ioc (max 2 (u - 2)) u) (hfar : 3 ≤ |u - n|) :
    dens_cauchy U n x ≤ 243 * u / U := by
  let y := U / (3 * n)
  have hy : 0 < y := by dsimp [y]; positivity
  have hd : 1 ≤ (x - n) ^ 2 := by
    have hx1 : u - 2 < x := lt_of_le_of_lt (le_max_right _ _) hx.1
    have hx2 := hx.2
    rcases le_abs.mp hfar with h | h
    · nlinarith [show 1 ≤ x - n by linarith]
    · nlinarith [show x - n ≤ -1 by linarith]
  have hw : y / (1 + (y * (x - n)) ^ 2) ≤ 1 / y := by
    rw [div_le_div_iff₀ (by positivity) hy, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg y)]
  calc
    _ ≤ 27 * (1 / y) := mul_le_mul_of_nonneg_left hw (by norm_num)
    _ = 81 * n / U := by dsimp [y]; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hU.le

theorem dens_far_int {U n u : ℝ} (hU : 0 < U) (hu : 3 ≤ u) (hn : 0 < n)
    (hnu : n ≤ 3 * u) (hfar : 3 ≤ |u - n|) :
    (∫ x in Set.Ioc (max 2 (u - 2)) u, dens_cauchy U n x) ≤ 486 * u / U := by
  have ha : max 2 (u - 2) ≤ u := max_le (by linarith) (by linarith)
  calc
    _ ≤ ∫ _x in Set.Ioc (max 2 (u - 2)) u, 243 * u / U := by
      apply setIntegral_mono_on (dens_cauchy_cont U n).integrableOn_Ioc
        continuous_const.integrableOn_Ioc measurableSet_Ioc
      exact fun _ hx => dens_far_pt hU hn hnu hx hfar
    _ ≤ _ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le ha, smul_eq_mul]
      have up : 0 < u := by linarith
      calc
        _ ≤ 2 * (243 * u / U) := mul_le_mul_of_nonneg_right
          (by linarith [le_max_right (2 : ℝ) (u - 2)]) (by positivity)
        _ = _ := by ring

theorem dens_near {u : ℝ} (hu : 3 ≤ u) {n : ℕ} (hn : |u - (n : ℝ)| < 3) :
    n ∈ Finset.Icc (⌊u⌋₊ - 3) (⌊u⌋₊ + 4) := by
  have f := Nat.floor_le (show 0 ≤ u by linarith)
  have g := Nat.lt_floor_add_one u
  obtain ⟨l, r⟩ := abs_lt.mp hn
  have a : ⌊u⌋₊ ≤ n + 3 := by
    exact_mod_cast (show (⌊u⌋₊ : ℝ) ≤ n + 3 by linarith)
  have b : n ≤ ⌊u⌋₊ + 4 := by
    exact_mod_cast (show (n : ℝ) ≤ ⌊u⌋₊ + 4 by linarith)
  exact Finset.mem_Icc.mpr ⟨by omega, b⟩

theorem dens_split_pt {u U : ℝ} (hU : 0 < U) (hu : 3 ≤ u) {n : ℕ}
    (hn : n ∈ Finset.Icc 1 ⌊3 * u⌋₊) :
    vonMangoldt n * (∫ x in Set.Ioc (max 2 (u - 2)) u, dens_cauchy U n x) ≤
      vonMangoldt n * (486 * u / U) +
      if n ∈ Finset.Icc (⌊u⌋₊ - 3) (⌊u⌋₊ + 4) then 216 * Real.log u else 0 := by
  have hp : 0 < u := by linarith
  have hl : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hm : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  obtain ⟨hnl, hnr⟩ := Finset.mem_Icc.mp hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hnl
  have hn' : (n : ℝ) ≤ 3 * u := (Nat.le_floor_iff (by positivity)).mp hnr
  by_cases h : 3 ≤ |u - (n : ℝ)|
  · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (dens_far_int hU hu hpos hn' h) hm) ?_
    split <;> positivity
  · rw [ite_eq_left (dens_near hu (lt_of_not_ge h))]
    have hlm : vonMangoldt n ≤ 2 * Real.log u := by
      refine vonMangoldt_le_log.trans ((Real.log_le_log hpos hn').trans ?_)
      rw [Real.log_mul (by norm_num) hp.ne']
      linarith [Real.log_le_log (by norm_num) hu]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have ha : max 2 (u - 2) ≤ u := max_le (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_left (dens_cauchy_int U n ha) hm).trans (by linarith)

theorem dens_near_card {u : ℝ} (hu : 3 ≤ u) :
    (∑ n ∈ Finset.Icc 1 ⌊3 * u⌋₊, if n ∈ Finset.Icc (⌊u⌋₊ - 3) (⌊u⌋₊ + 4)
      then 216 * Real.log u else 0) ≤ 1728 * Real.log u := by
  let t := Finset.Icc (⌊u⌋₊ - 3) (⌊u⌋₊ + 4)
  let s := (Finset.Icc 1 ⌊3 * u⌋₊).filter fun n => n ∈ t
  have hc : s.card ≤ 8 := by
    have hsub : s ⊆ t := fun i hi => (Finset.mem_filter.mp hi).2
    refine (Finset.card_le_card hsub).trans ?_
    unfold t
    rw [Nat.card_Icc]
    omega
  have hl : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ 8 * (216 * Real.log u) := mul_le_mul_of_nonneg_right
      (show (s.card : ℝ) ≤ 8 by exact_mod_cast hc) (by positivity)
    _ = _ := by ring

theorem densN_meas (U : ℝ) (N : ℕ) : Measurable (densN U N) := by
  unfold densN
  apply Finset.measurable_fun_sum
  intro n _
  dsimp only
  refine Measurable.ite (measurableSet_le ?_ measurable_const) ?_ measurable_const
  · fun_prop
  · unfold P
    fun_prop

theorem densN_nonneg (U : ℝ) (hU : 1 ≤ U) (N : ℕ) (x : ℝ) (hx : 2 ≤ x) :
    0 ≤ densN U N x := by
  have hp : 0 < U := by linarith
  have hp' : 0 < x := by linarith
  unfold densN
  refine Finset.sum_nonneg fun n _ => ?_
  have hm : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  dsimp only
  split
  · unfold P
    positivity
  · exact le_rfl

theorem dens_mass : ∃ C : ℝ, 0 < C ∧ ∀ (X N : ℕ) (u : ℝ),
    3 ≤ X → 3 ≤ u → u ≤ (X : ℝ) ^ 2 + 1 →
    (∫ x in Set.Ioc (2 : ℝ) u, ‖densN ((X : ℝ) ^ 4) N x‖) ≤ C * u ∧
    (∫ x in Set.Ioc (max 2 (u - 2)) u, ‖densN ((X : ℝ) ^ 4) N x‖) ≤ C * Real.log u := by
  refine ⟨50000, by norm_num, ?_⟩
  intro X N u hX hu hub
  have hx : 3 ≤ (X : ℝ) := by exact_mod_cast hX
  have hup : 0 < u := by linarith
  have hxp : 0 < (X : ℝ) := by linarith
  let U := (X : ℝ) ^ 4
  have hU : 0 < U := by unfold U; positivity
  have hψ := dens_psi hup.le
  let s := Finset.Icc 1 ⌊3 * u⌋₊
  constructor
  · refine (dens_int_maj hU N (by norm_num : (0 : ℝ) < 2)).trans ?_
    calc
      _ ≤ ∑ n ∈ s, vonMangoldt n * 108 := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact mul_le_mul_of_nonneg_left (dens_cauchy_int _ _ (by linarith)) vonMangoldt_nonneg
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        unfold s
        linarith
  · have hl : 1 ≤ Real.log u := by
      rw [← Real.exp_le_exp, Real.exp_log hup]
      linarith [Real.exp_one_lt_d9]
    have hs : u ^ 2 ≤ 4 * U := by
      have hl' : u ≤ 2 * (X : ℝ) ^ 2 := by nlinarith
      have ht := pow_le_pow_left₀ hup.le hl' 2
      unfold U
      linarith
    have hi : (∑ n ∈ s, vonMangoldt n) * (486 * u / U) ≤ 46656 := by
      rw [← mul_div_assoc, div_le_iff₀ hU]
      unfold s
      nlinarith [mul_le_mul_of_nonneg_right hψ hup.le]
    have ha : 0 < max 2 (u - 2) := lt_max_of_lt_left (by norm_num)
    refine (dens_int_maj hU N ha).trans ?_
    refine (Finset.sum_le_sum (fun n hn => dens_split_pt hU hu hn)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    exact (add_le_add hi (dens_near_card hu)).trans (by linarith)

end TriD04cV2Proof
end

section
namespace TriD04cV2Proof
open MeasureTheory ArithmeticFunction
theorem sd_kernel_cmp {U v : ℝ} (hU : 0 < U) :
    P U v ≤ U / (1 + (U * v) ^ 2) := by
  unfold P
  rw [mul_pow]
  refine div_le_div_of_nonneg_left hU.le (by positivity) ?_
  exact le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])

theorem bg_bound : ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U → |bg U| ≤ C := by
  refine ⟨12, by norm_num, ?_⟩
  intro U hU
  have hu : 0 < U := by linarith
  let F := fun v : ℝ => 3 * Real.arctan (U * v)
  let f := fun v : ℝ => 3 * (U / (1 + (U * v) ^ 2))
  have hc : Continuous f := by unfold f; fun_prop (disch := intros; positivity)
  have hd (v : ℝ) (_hv : v ∈ Set.uIcc (-1 : ℝ) 1) : HasDerivAt F (f v) v := by
    have d := ((Real.hasDerivAt_arctan _).comp v
      ((hasDerivAt_id' v).const_mul U)).const_mul (3 : ℝ)
    convert d using 1
    · rfl
    dsimp [f]
    ring
  unfold bg
  rw [integral_Icc_eq_integral_Ioc, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ v in Set.Ioc (-1 : ℝ) 1, f v := by
      refine norm_integral_le_of_norm_le hc.integrableOn_Ioc ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold P; positivity), mul_comm]
      exact mul_le_mul (dens_exp3 (by linarith [hv.2])) (sd_kernel_cmp hu)
        (by unfold P; positivity) (by norm_num)
    _ ≤ _ := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
      dsimp [F]
      linarith [Real.arctan_lt_pi_div_two (U * 1),
        Real.neg_pi_div_two_lt_arctan (U * -1), Real.pi_lt_four]

theorem sd_P_far {U v : ℝ} (hU : 0 < U) (hv : 1 / 4 ≤ |v|) :
    P U v ≤ 16 / U := by
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hv 2
  rw [sq_abs] at hs
  refine (sd_kernel_cmp hU).trans ?_
  rw [div_le_div_iff₀ (by positivity) hU, mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg U)]

theorem sd_cutoff {n x : ℝ} (hn : 0 < n) (hx : 0 < x)
    (hv : Real.log (n / x) ≤ 1 / 2) : n ≤ 2 * x := by
  have he : Real.exp (1 / 2) ≤ 2 := by
    have h : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_one_lt_d9]
  have e := (Real.exp_le_exp.mpr hv).trans he
  rw [Real.exp_log (div_pos hn hx)] at e
  exact (div_le_iff₀ hx).mp e

theorem sd_cut_err {U v w : ℝ} (hU : 0 < U) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hw1 : |v| ≤ 1 / 4 → w = 1) :
    |P U v * (1 - w)| ≤ 16 / U := by
  by_cases h : |v| ≤ 1 / 4
  · rw [hw1 h, sub_self, mul_zero, abs_zero]
    positivity
  · have hp : 0 ≤ P U v := by unfold P; positivity
    rw [abs_of_nonneg (mul_nonneg hp (by linarith))]
    exact (mul_le_of_le_one_right hp (by linarith)).trans (sd_P_far hU (le_of_not_ge h))

theorem sd_bg_err (ω : ℝ → ℝ)
    (hw : ∀ v : ℝ, 0 ≤ ω v ∧ ω v ≤ 1 ∧ (|v| ≤ 1 / 4 → ω v = 1) ∧ (1 / 2 ≤ |v| → ω v = 0))
    (hc : Continuous ω) {U : ℝ} (hu : 0 < U) :
    |bg U - (∫ v : ℝ, P U v * ω v * Real.exp (v / 2))| ≤ 96 / U := by
  let f := fun v : ℝ => P U v * Real.exp (v / 2)
  let g := fun v : ℝ => P U v * ω v * Real.exp (v / 2)
  let s := Set.Icc (-1 : ℝ) 1
  have hcf : Continuous f := by unfold f P; fun_prop (disch := intros; positivity)
  have hcg : Continuous g := by unfold g P; fun_prop (disch := intros; positivity)
  have hout : ∀ v ∉ s, g v = 0 := by
    intro v hv
    have ht : 1 / 2 ≤ |v| := by
      by_contra! hl
      exact hv (abs_le.mp (by linarith : |v| ≤ 1))
    dsimp [g]
    rw [(hw v).2.2.2 ht, mul_zero, zero_mul]
  have ht : ∀ v ∈ s, ‖f v - g v‖ ≤ 48 / U := by
    intro v hv
    have herr := sd_cut_err hu (hw v).1 (hw v).2.1 (hw v).2.2.1
    have he : Real.exp (v / 2) ≤ 3 := dens_exp3 (by linarith [hv.2])
    rw [Real.norm_eq_abs,
      show f v - g v = P U v * (1 - ω v) * Real.exp (v / 2) by dsimp [f,g]; ring,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul herr he (Real.exp_pos _).le (by positivity)).trans (le_of_eq (by ring))
  change |(∫ v in s, f v) - (∫ v : ℝ, g v)| ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout, ← integral_sub
    hcf.integrableOn_Icc hcg.integrableOn_Icc, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (by simp [s]) ht).trans ?_
  dsimp [s]
  rw [Real.volume_real_Icc_of_le (by norm_num)]
  exact le_of_eq (by ring)

noncomputable def sd_raw (U x : ℝ) (n : ℕ) : ℝ :=
  let v := Real.log ((n : ℝ) / x)
  if |v| ≤ 1 then vonMangoldt n * P U v * Real.exp (-v / 2) / x else 0

noncomputable def sd_smooth (ω : ℝ → ℝ) (U x : ℝ) (n : ℕ) : ℝ :=
  let v := Real.log ((n : ℝ) / x)
  vonMangoldt n * (P U v * ω v) * Real.exp (-v / 2) / x

theorem sd_err_one (ω : ℝ → ℝ)
    (hw : ∀ v : ℝ, 0 ≤ ω v ∧ ω v ≤ 1 ∧ (|v| ≤ 1 / 4 → ω v = 1) ∧ (1 / 2 ≤ |v| → ω v = 0))
    {U x : ℝ} (hU : 0 < U) (hx : 0 < x) {n : ℕ} (hn : 0 < (n : ℝ)) :
    |sd_raw U x n - sd_smooth ω U x n| ≤ if (n : ℝ) ≤ 3 * x then 144 / U else 0 := by
  let v := Real.log ((n : ℝ) / x)
  by_cases hv : |v| ≤ 1
  · have hn' := dens_cutoff hn hx (abs_le.mp hv).2
    rw [ite_eq_left hn']
    have he : Real.exp (-v / 2) ≤ 3 := dens_exp3 (by linarith [(abs_le.mp hv).1])
    have hl : vonMangoldt n ≤ 3 * x := by
      refine vonMangoldt_le_log.trans ?_
      linarith [Real.log_le_sub_one_of_pos hn]
    have herr := sd_cut_err hU (hw v).1 (hw v).2.1 (hw v).2.2.1
    have e : sd_raw U x n - sd_smooth ω U x n =
        vonMangoldt n * (P U v * (1 - ω v)) * Real.exp (-v / 2) / x := by
      unfold sd_raw sd_smooth
      dsimp only
      rw [ite_eq_left hv]
      dsimp [v]
      ring
    rw [e, abs_div, abs_of_pos hx, abs_mul, abs_mul, abs_of_nonneg vonMangoldt_nonneg,
      abs_of_pos (Real.exp_pos _)]
    have m := mul_le_mul hl herr (abs_nonneg _) (by positivity)
    have t := mul_le_mul m he (Real.exp_pos _).le (by positivity)
    exact (div_le_div_of_nonneg_right t hx.le).trans (le_of_eq (by field_simp; ring))
  · have hov := (hw v).2.2.2 (by linarith)
    unfold sd_raw sd_smooth
    dsimp only
    rw [ite_eq_right hv, hov, mul_zero, mul_zero, zero_mul, zero_div, sub_zero, abs_zero]
    split <;> positivity

theorem sd_sum_err (ω : ℝ → ℝ)
    (hw : ∀ v : ℝ, 0 ≤ ω v ∧ ω v ≤ 1 ∧ (|v| ≤ 1 / 4 → ω v = 1) ∧ (1 / 2 ≤ |v| → ω v = 0))
    {U x : ℝ} (hU : 0 < U) (hx : 0 < x) {N : ℕ} (hN : 2 * x ≤ (N : ℝ)) :
    |densN U N x - ∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊, sd_smooth ω U x n| ≤ 432 * x / U := by
  let s := Finset.Icc 1 N
  let t := Finset.Icc 1 ⌊2 * x⌋₊
  have hs : t ⊆ s := by
    intro n hn
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨a, b.trans (Nat.floor_le_of_le hN)⟩
  have hk : ∀ n ∈ s, n ∉ t → sd_smooth ω U x n = 0 := by
    intro n hn hnt
    have hne := (Finset.mem_Icc.mp hn).1
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hne
    have hgt : 1 / 2 ≤ |Real.log ((n : ℝ) / x)| := by
      by_contra! hbad
      have hle := sd_cutoff hn' hx ((le_abs_self _).trans hbad.le)
      exact hnt (Finset.mem_Icc.mpr ⟨hne, Nat.le_floor hle⟩)
    unfold sd_smooth
    dsimp only
    rw [(hw _).2.2.2 hgt, mul_zero, mul_zero, zero_mul, zero_div]
  change |(∑ n ∈ s, sd_raw U x n) - ∑ n ∈ t, sd_smooth ω U x n| ≤ _
  rw [Finset.sum_subset hs hk, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ s, if (n : ℝ) ≤ 3 * x then 144 / U else 0 := by
      apply Finset.sum_le_sum
      intro n hn
      exact sd_err_one ω hw hU hx (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
    _ ≤ _ := by
      let s' := s.filter fun n : ℕ => (n : ℝ) ≤ 3 * x
      have hsub : s' ⊆ Finset.Icc 1 ⌊3 * x⌋₊ := by
        intro n hn
        obtain ⟨a,b⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp a).1, Nat.le_floor b⟩
      have hc : s'.card ≤ ⌊3 * x⌋₊ := by
        refine (Finset.card_le_card hsub).trans ?_
        rw [Nat.card_Icc]
        omega
      have hc' : (s'.card : ℝ) ≤ 3 * x := (Nat.le_floor_iff (by positivity)).mp hc
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ 144 / U)).trans
        (le_of_eq (by ring))

theorem smooth_cut : ∃ C : ℝ, 0 < C ∧ ∀ (ω : ℝ → ℝ), Continuous ω →
    (∀ v : ℝ, 0 ≤ ω v ∧ ω v ≤ 1 ∧ (|v| ≤ 1 / 4 → ω v = 1) ∧ (1 / 2 ≤ |v| → ω v = 0)) →
    ∀ (U x : ℝ) (N : ℕ), 1 ≤ U → 2 ≤ x → 2 * x ≤ N →
    let B := fun v => P U v * ω v
    let d := (∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊,
      let v := Real.log ((n : ℝ) / x)
      vonMangoldt n * B v * Real.exp (-v / 2) / x) - (∫ v : ℝ, B v * Real.exp (v / 2))
    |dens U N x - d| ≤ C * x / U := by
  refine ⟨480, by norm_num, ?_⟩
  intro ω hc hw U x N hU hx hN
  have hp : 0 < U := by linarith
  have hxp : 0 < x := by linarith
  let a := ∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊, sd_smooth ω U x n
  let b := ∫ v : ℝ, P U v * ω v * Real.exp (v / 2)
  change |densN U N x - bg U - (a - b)| ≤ _
  rw [show densN U N x - bg U - (a - b) = (densN U N x - a) - (bg U - b) by ring]
  refine (abs_sub _ _).trans ((add_le_add (sd_sum_err ω hw hp hxp hN)
    (sd_bg_err ω hw hc hp)).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hp.le

end TriD04cV2Proof
end

section
namespace TriD04cV2Proof
open MeasureTheory ArithmeticFunction

theorem densN_integrable {U u a : ℝ} (N : ℕ) (hU : 0 < U) (ha : 0 < a) :
    IntegrableOn (densN U N) (Set.Ioc a u) := by
  let f := fun (n : ℕ) (x : ℝ) => vonMangoldt n * dens_cauchy U n x
  let s := Finset.Icc 1 ⌊3 * u⌋₊
  have hi : ∀ n ∈ s, Integrable (f n) (volume.restrict (Set.Ioc a u)) := by
    intro n _
    exact (dens_cauchy_cont U n).integrableOn_Ioc.const_mul _
  refine (integrable_finsetSum s hi).mono' (densN_meas U N).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact dens_maj hU N (ha.trans hx.1) hx.2

theorem dens_aux {U u a : ℝ} (N : ℕ) (hU : 0 < U) (ha : 0 < a) (hau : a ≤ u) :
    (∫ x in Set.Ioc a u, ‖(dens U N x : ℂ)‖) ≤
      (∫ x in Set.Ioc a u, ‖densN U N x‖) + (u - a) * |bg U| := by
  have hi : Integrable (densN U N) (volume.restrict (Set.Ioc a u)) := densN_integrable N hU ha
  have hb : Integrable (fun _ : ℝ => |bg U|) (volume.restrict (Set.Ioc a u)) :=
    continuous_const.integrableOn_Ioc
  calc
    _ ≤ ∫ x in Set.Ioc a u, ‖densN U N x‖ + |bg U| := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hi.norm.add hb) ?_
      apply Filter.Eventually.of_forall
      intro x
      change ‖(dens U N x : ℂ)‖ ≤ ‖densN U N x‖ + |bg U|
      rw [Complex.norm_real, dens, ← Real.norm_eq_abs]
      exact norm_sub_le _ _
    _ = _ := by
      rw [integral_add hi.norm hb, setIntegral_const, Real.volume_real_Ioc_of_le hau, smul_eq_mul]

theorem dens_final : ∃ C : ℝ, 0 < C ∧ ∀ (X N : ℕ) (u : ℝ),
    3 ≤ X → (X : ℝ) ≤ u → u ≤ (X : ℝ) ^ 2 + 1 →
    let f := fun x => (dens ((X : ℝ) ^ 4) N x : ℂ)
    IntegrableOn f (Set.Ioc 2 u) ∧ (∫ x in Set.Ioc (2 : ℝ) u, ‖f x‖) ≤ C * u ∧
    (∫ x in Set.Ioc (max 2 (u - 2)) u, ‖f x‖) ≤ C * Real.log X := by
  obtain ⟨M,hm,hmass⟩ := dens_mass
  obtain ⟨B,hb,hbg⟩ := bg_bound
  refine ⟨3 * M + 2 * B, by positivity, ?_⟩
  intro X N u hX hu hu'
  have hx : 3 ≤ (X : ℝ) := by exact_mod_cast hX
  have hp := hx.trans hu
  have hxp : 0 < (X : ℝ) := by linarith
  have hup : 0 < u := by linarith
  let U := (X : ℝ) ^ 4
  have hU : 0 < U := by unfold U; positivity
  have hv : 1 ≤ U := one_le_pow₀ (by linarith)
  have hl : 1 ≤ Real.log (X : ℝ) := by
    rw [← Real.exp_le_exp, Real.exp_log hxp]
    linarith [Real.exp_one_lt_d9]
  have hl' : Real.log u ≤ 3 * Real.log (X : ℝ) := by
    have h := Real.log_le_log hup (show u ≤ (X : ℝ) ^ 3 by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (X : ℝ))])
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hb' := hbg U hv
  obtain ⟨ha,hc⟩ := hmass X N u hX hp hu'
  refine ⟨?_, ?_, ?_⟩
  · have i : Integrable (densN U N) (volume.restrict (Set.Ioc 2 u)) :=
      densN_integrable N hU (by norm_num)
    have j : Integrable (fun _ : ℝ => bg U) (volume.restrict (Set.Ioc 2 u)) :=
      continuous_const.integrableOn_Ioc
    exact (i.sub j).ofReal
  · refine (dens_aux N hU (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ u)).trans ?_
    have k := mul_le_mul (show u - 2 ≤ u by linarith) hb' (abs_nonneg _) hup.le
    unfold U at k ⊢
    nlinarith [mul_pos hm hup, mul_pos hb hup]
  · have h1 : 0 < max 2 (u - 2) := lt_max_of_lt_left (by norm_num)
    have h2 : max 2 (u - 2) ≤ u := max_le (by linarith) (by linarith)
    refine (dens_aux N hU h1 h2).trans ?_
    have k := mul_le_mul (show u - max 2 (u - 2) ≤ 2 by linarith [le_max_right (2 : ℝ) (u - 2)])
      hb' (abs_nonneg _) (by norm_num)
    unfold U at k ⊢
    linarith [mul_le_mul_of_nonneg_left hl' hm.le, mul_le_mul_of_nonneg_left hl hb.le]

end TriD04cV2Proof
end

section
open MeasureTheory
namespace TriD04cV2Proof

noncomputable def conv (a b u : ℝ) (f g : ℝ → ℂ) : ℂ :=
  ∫ x in Set.Ioc a u, f x * (∫ y in Set.Ioc b (u - x), g y)

noncomputable def convK (u : ℝ) (f g : ℝ → ℂ) : ℝ × ℝ → ℂ :=
  Set.indicator {p : ℝ × ℝ | p.1 + p.2 ≤ u} (fun p => f p.1 * g p.2)

theorem convK_int {a b u : ℝ} {f g : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Ioc a u)) (hg : IntegrableOn g (Set.Ioc b u)) :
    Integrable (convK u f g) ((volume.restrict (Set.Ioc a u)).prod (volume.restrict (Set.Ioc b u))) := by
  exact (Integrable.mul_prod hf hg).indicator
    (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)

theorem convK_inner {b u x : ℝ} (hx : 0 ≤ x) (f g : ℝ → ℂ) :
    (∫ y in Set.Ioc b u, convK u f g (x, y)) = f x * (∫ y in Set.Ioc b (u - x), g y) := by
  have h : (fun y : ℝ => convK u f g (x, y)) =
      Set.indicator (Set.Iic (u - x)) (fun y => f x * g y) := by
    funext y
    simp only [convK, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iic]
    simp only [show x + y ≤ u ↔ y ≤ u - x by constructor <;> intro h <;> linarith]
  have hs : Set.Ioc b u ∩ Set.Iic (u - x) = Set.Ioc b (u - x) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, by linarith [h.2]⟩,h.2⟩⟩
  rw [h, setIntegral_indicator measurableSet_Iic, hs, integral_const_mul]

theorem conv_int {a b u : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b)
    {f g : ℝ → ℂ} (hf : IntegrableOn f (Set.Ioc a u)) (hg : IntegrableOn g (Set.Ioc b u)) :
    IntegrableOn (fun x => f x * (∫ y in Set.Ioc b (u - x), g y)) (Set.Ioc a u) := by
  refine (convK_int hf hg).integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact convK_inner (ha.trans hx.1.le) f g

theorem conv_eq_prod {a b u : ℝ} (ha : 0 ≤ a) {f g : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Ioc a u)) (hg : IntegrableOn g (Set.Ioc b u)) :
    conv a b u f g =
      ∫ p, convK u f g p ∂(volume.restrict (Set.Ioc a u)).prod (volume.restrict (Set.Ioc b u)) := by
  rw [integral_prod _ (convK_int hf hg)]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ hx => (convK_inner (ha.trans hx.1.le) f g).symm

theorem conv_comm {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f g : ℝ → ℂ} (hf : IntegrableOn f (Set.Ioc a u)) (hg : IntegrableOn g (Set.Ioc b u)) :
    conv a b u f g = conv b a u g f := by
  rw [conv_eq_prod ha hf hg, conv_eq_prod hb hg hf, integral_prod _ (convK_int hf hg),
    integral_prod _ (convK_int hg hf)]
  rw [integral_integral_swap (f := fun x y => convK u f g (x,y)) (convK_int hf hg)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y _
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  simp only [convK, Set.indicator_apply, Set.mem_ofPred_eq, add_comm x y, mul_comm (f x) (g y)]

theorem conv_bound {a b u : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b)
    {f g : ℝ → ℂ} (hf : IntegrableOn f (Set.Ioc a u)) (hg : IntegrableOn g (Set.Ioc b u)) :
    ‖conv a b u f g‖ ≤ (∫ x in Set.Ioc a u, ‖f x‖) * (∫ x in Set.Ioc b u, ‖g x‖) := by
  rw [conv_eq_prod ha hf hg, ← integral_prod_mul (fun x => ‖f x‖) (fun y => ‖g y‖)]
  refine norm_integral_le_of_norm_le (Integrable.mul_prod (Integrable.norm hf) (Integrable.norm hg)) ?_
  refine Filter.Eventually.of_forall fun p => ?_
  simp only [convK, Set.indicator_apply, Set.mem_ofPred_eq]
  split
  · exact (norm_mul _ _).le
  · rw [norm_zero]
    positivity

theorem conv_add_right {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {f g h : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Ioc a u)) (hg : IntegrableOn g (Set.Ioc b u))
    (hh : IntegrableOn h (Set.Ioc b u)) :
    conv a b u f (fun x => g x + h x) = conv a b u f g + conv a b u f h := by
  unfold conv
  rw [← integral_add (conv_int ha hb hf hg) (conv_int ha hb hf hh)]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro x hx
  have hs : Set.Ioc b (u - x) ⊆ Set.Ioc b u :=
    Set.Ioc_subset_Ioc le_rfl (by linarith [hx.1])
  dsimp only
  rw [integral_add (hg.mono_set hs) (hh.mono_set hs), mul_add]

theorem conv_diff {a u : ℝ} (ha : 0 ≤ a) {f g : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Ioc a u)) (hg : IntegrableOn g (Set.Ioc a u)) :
    ‖conv a a u f f - conv a a u g g‖ ≤
      ((∫ x in Set.Ioc a u, ‖f x‖) + (∫ x in Set.Ioc a u, ‖g x‖)) *
        (∫ x in Set.Ioc a u, ‖f x + g x‖) := by
  let h := fun x => f x + g x
  have hi : IntegrableOn h (Set.Ioc a u) := hf.add hg
  have e : conv a a u f f - conv a a u g g = conv a a u f h - conv a a u g h := by
    unfold h
    rw [conv_add_right ha ha hf hf hg, conv_add_right ha ha hg hf hg, conv_comm ha ha hf hg]
    abel
  rw [e, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (conv_bound ha ha hf hi) (conv_bound ha ha hg hi))

end TriD04cV2Proof
end

section
open MeasureTheory Set
namespace TriD04cV2Proof
noncomputable section

namespace Chg

def A (n : ℕ) (v : ℝ) := (n:ℝ) * Real.exp (-v)
def B (n : ℕ) (v : ℝ) := if 2 ≤ A n v then ArithmeticFunction.vonMangoldt n else 0
def t (U v : ℝ) := P U v * Real.exp (-v / 2)
def b (U v : ℝ) := P U v * Real.exp (v / 2)
def d (U : ℝ) (n : ℕ) (x : ℝ) :=
  let v := Real.log ((n:ℝ)/x)
  if |v| ≤ 1 then ArithmeticFunction.vonMangoldt n * P U v * Real.exp (-v/2)/x else 0
def orb (U : ℝ) (N : ℕ) (f : ℝ → ℝ) (v : ℝ) :=
  t U v * ∑ n ∈ Finset.Icc 1 N, B n v * f (A n v)
def step (u x : ℝ) := if x ≤ u then (1:ℝ) else 0
def ramp (u x : ℝ) := max 0 (u-x-2)
def cum (U : ℝ) (N : ℕ) (u : ℝ) := ∫ x in Ioc (2:ℝ) u, dens U N x
def area (u : ℝ) := (max 0 (u-4))^2 / 2

lemma p_cont (U : ℝ) : Continuous (P U) := by
  unfold P
  fun_prop (disch := intro x; positivity)

lemma t_cont (U : ℝ) : Continuous (t U) := by
  have := p_cont U
  unfold t
  fun_prop

lemma b_int (U : ℝ) : IntegrableOn (b U) (Icc (-1:ℝ) 1) := by
  have := p_cont U
  exact (show Continuous (b U) by unfold b; fun_prop).integrableOn_Icc

lemma invA {n : ℕ} (hn : 0 < n) (v : ℝ) :
    Real.log ((n:ℝ)/A n v) = v := by
  have h : (n:ℝ) ≠ 0 := by positivity
  unfold A
  rw [Real.exp_neg, div_mul_eq_div_div, div_self h, one_div, inv_inv, Real.log_exp]

lemma d_int (U a : ℝ) (n : ℕ) (hn : 0 < n) :
    IntegrableOn (d U n) (Ioc 2 a) := by
  let f : ℝ → ℝ := fun x => ArithmeticFunction.vonMangoldt n * P U (Real.log ((n:ℝ)/x)) *
    Real.exp (-(Real.log ((n:ℝ)/x))/2)/x
  have h : ContinuousOn f (Icc 2 a) := by
    have := p_cont U
    unfold f
    have hp : ∀ x ∈ Icc (2:ℝ) a, x ≠ 0 := fun x hx => ne_of_gt (by linarith [hx.1])
    have hw : ContinuousOn (fun x : ℝ => Real.log ((n:ℝ)/x)) (Icc 2 a) :=
      ((show ContinuousOn (fun _ : ℝ => (n:ℝ)) (Icc 2 a) from continuousOn_const).div continuousOn_id hp).log (fun x hx => div_ne_zero (show (n:ℝ) ≠ 0 by positivity) (hp x hx))
    exact (continuousOn_const.mul ((p_cont U).comp_continuousOn hw) |>.mul
      ((hw.neg.div_const 2).rexp)).div continuousOn_id hp
  have hi : IntegrableOn f (Ioc 2 a) := (h.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hm : MeasurableSet {x : ℝ | |Real.log ((n:ℝ)/x)| ≤ 1} :=
    measurableSet_le (by fun_prop) measurable_const
  exact hi.indicator hm

lemma dn_int (U : ℝ) (N : ℕ) (a : ℝ) : IntegrableOn (densN U N) (Ioc 2 a) := by
  exact integrable_finsetSum (f := d U) (Finset.Icc 1 N) fun n hn =>
    d_int U a n (Finset.mem_Icc.mp hn).1

lemma dens_int (U : ℝ) (N : ℕ) (a : ℝ) : IntegrableOn (dens U N) (Ioc 2 a) := by
  exact (dn_int U N a).sub (integrableOn_const (by rw [Real.volume_Ioc]; finiteness))

lemma d_meas (U : ℝ) (N : ℕ) : Measurable (dens U N) := by
  refine Measurable.sub (Finset.measurable_fun_sum (f := d U) (Finset.Icc 1 N) fun i _ => ?_) measurable_const
  unfold d P
  dsimp only
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (by fun_prop) measurable_const


lemma change_one (U a : ℝ) (n : ℕ) (hn : 0 < n) (f : ℝ → ℝ)
    (ha : ∀ x, a < x → f x = 0) :
    (∫ v in Icc (-1:ℝ) 1, t U v * (B n v * f (A n v))) =
      ∫ x in Ioc 2 a, d U n x * f x := by
  let g := fun x => if 2 ≤ x then d U n x * f x else 0
  have hd : ∀ v ∈ Icc (-1:ℝ) 1, HasDerivWithinAt (A n) (-A n v) (Icc (-1:ℝ) 1) v := by
    intro v _
    unfold A
    have h := (((hasDerivAt_id' v).neg.exp).const_mul (n:ℝ)).hasDerivWithinAt
      (s := Icc (-1:ℝ) 1)
    simpa using h
  have hi : InjOn (A n) (Icc (-1:ℝ) 1) := by
    intro v _ w _ h
    rw [← invA hn v, h, invA hn w]
  have h1 : ∀ x ∉ A n '' Icc (-1:ℝ) 1, g x = 0 := by
    intro x hx
    unfold g d
    dsimp only
    split_ifs with h2 h3
    · apply False.elim
      apply hx
      refine ⟨Real.log ((n:ℝ)/x), abs_le.mp h3, ?_⟩
      have hx' : 0 < x := by linarith
      unfold A
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
    · exact zero_mul _
    · rfl
  have h2 : ∀ x ∉ Icc 2 a, g x = 0 := by
    intro x hx
    unfold g
    split_ifs with h
    · rw [ha x (lt_of_not_ge fun h' => hx ⟨h, h'⟩), mul_zero]
    · rfl
  calc
    _ = ∫ v in Icc (-1:ℝ) 1, |-A n v| • g (A n v) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro v hv
      have hp : 0 < A n v := by unfold A; positivity
      unfold B g d t
      dsimp only
      rw [abs_neg, abs_of_pos hp, smul_eq_mul, invA hn v, ite_eq_left (abs_le.mpr hv)]
      split_ifs with h
      · field_simp
      · ring
    _ = ∫ x in A n '' Icc (-1:ℝ) 1, g x :=
      (integral_image_eq_integral_abs_deriv_smul (f' := fun v => -A n v)
        measurableSet_Icc hd hi g).symm
    _ = ∫ x : ℝ, g x := setIntegral_eq_integral_of_forall_compl_eq_zero h1
    _ = ∫ x in Icc 2 a, g x := (setIntegral_eq_integral_of_forall_compl_eq_zero h2).symm
    _ = ∫ x in Icc 2 a, d U n x * f x := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      exact ite_eq_left hx.1
    _ = _ := integral_Icc_eq_integral_Ioc


lemma orb_int (U : ℝ) (N : ℕ) (a : ℝ) (f : ℝ → ℝ)
    (hm : Measurable f) (hbound : ∃ C : ℝ, ∀ x, 0 ≤ x → ‖f x‖ ≤ C)
    (ha : ∀ x, a < x → f x = 0) :
    IntegrableOn (orb U N f) (Icc (-1:ℝ) 1) ∧
    (∫ v in Icc (-1:ℝ) 1, orb U N f v) = (∫ x in Ioc 2 a, densN U N x * f x) := by
  obtain ⟨C, hC⟩ := hbound
  have hsum : ∀ n ∈ Finset.Icc 1 N, IntegrableOn
      (fun v => t U v * (B n v * f (A n v))) (Icc (-1:ℝ) 1) := by
    intro n _
    have ham : Measurable (A n) := by unfold A; fun_prop
    have hbm : Measurable (B n) :=
      Measurable.ite (measurableSet_le measurable_const ham) measurable_const measurable_const
    refine ((t_cont U).integrableOn_Icc).mul_bdd
      (c := ‖ArithmeticFunction.vonMangoldt n‖ * C)
      (hbm.mul (hm.comp ham)).aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_mul]
    apply mul_le_mul _ (hC _ (by unfold A; positivity)) (norm_nonneg _) (norm_nonneg _)
    unfold B
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have hx : ∀ n ∈ Finset.Icc 1 N, IntegrableOn
      (fun x => d U n x * f x) (Ioc 2 a) := by
    intro n hn
    apply (d_int U a n (Finset.mem_Icc.mp hn).1).mul_bdd (c := C) hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hC x (by linarith [hx.1])
  have he : orb U N f = fun v =>
      ∑ n ∈ Finset.Icc 1 N, t U v * (B n v * f (A n v)) := by
    funext v
    exact Finset.mul_sum _ _ _
  rw [he]
  refine ⟨integrable_finsetSum _ hsum, ?_⟩
  simp only [show densN U N = (fun x => ∑ n ∈ Finset.Icc 1 N, d U n x) from rfl, Finset.sum_mul]
  rw [integral_finsetSum _ hsum, integral_finsetSum _ hx]
  exact Finset.sum_congr rfl fun n hn => change_one U a n (Finset.mem_Icc.mp hn).1 f ha


lemma cut_int (f : ℝ → ℝ) {u y : ℝ} (hy : y ≤ u) :
    (∫ x in Ioc 2 u, if x ≤ y then f x else 0) =
      ∫ x in Ioc 2 y, f x := by
  change (∫ x in Ioc 2 u, (Iic y).indicator f x) = _
  rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, inf_eq_right.mpr hy]

lemma ramp_int (u : ℝ) : (∫ x in Ioc 2 u, ramp u x) = area u := by
  have h : ramp u = (fun x => if x ≤ u - 2 then (u-2)-x else 0) := by
    funext x
    unfold ramp
    split_ifs with hx
    · rw [max_eq_right (by linarith : 0 ≤ u-x-2)]
      ring
    · exact max_eq_left (by linarith)
  rw [h, cut_int (fun x => (u-2)-x) (by linarith : u-2 ≤ u)]
  unfold area
  by_cases h4 : 4 ≤ u
  · rw [max_eq_right (by linarith : 0 ≤ u-4),
      ← intervalIntegral.integral_of_le (by linarith : 2 ≤ u-2),
      intervalIntegral.integral_sub intervalIntegrable_const ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  · rw [Ioc_eq_empty_of_le (by linarith : u-2 ≤ 2), setIntegral_empty,
      max_eq_left (by linarith : u-4 ≤ 0)]
    norm_num

lemma cum_swap (U : ℝ) (N : ℕ) (u : ℝ) :
    (∫ x in Ioc 2 u, cum U N (u-x)) = (∫ y in Ioc 2 u, dens U N y * ramp u y) := by
  let G : ℝ → ℝ → ℝ := fun x y => if y ≤ u-x then dens U N y else 0
  let μ : Measure ℝ := volume.restrict (Ioc 2 u)
  have hG : Integrable (Function.uncurry G) (μ.prod μ) := by
    have h1 : Integrable (fun _ => (1:ℝ)) μ :=
      integrableOn_const (by rw [Real.volume_Ioc]; finiteness)
    have h2 : Integrable (fun z : ℝ × ℝ => dens U N z.2) (μ.prod μ) := by
      simpa using h1.mul_prod (dens_int U N u)
    have hz : MeasurableSet {z : ℝ × ℝ | z.2 ≤ u-z.1} :=
      measurableSet_le measurable_snd (measurable_const.sub measurable_fst)
    exact h2.indicator hz
  calc
    _ = ∫ x in Ioc 2 u, ∫ y in Ioc 2 u, G x y := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      exact (cut_int (dens U N) (by linarith [hx.1] : u-x ≤ u)).symm
    _ = ∫ y in Ioc 2 u, ∫ x in Ioc 2 u, G x y := integral_integral_swap (f := G) hG
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro y hy
      have hg : (fun x => G x y) = (fun x : ℝ => if x ≤ u-y then dens U N y else 0) := by
        funext x
        unfold G
        simp only [show y ≤ u-x ↔ x ≤ u-y by constructor <;> intro h <;> linarith]
      dsimp only
      rw [hg, cut_int (fun _ => dens U N y) (by linarith [hy.1] : u-y ≤ u),
        setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, max_comm, mul_comm]
      rfl


lemma step_result (U : ℝ) (N : ℕ) (a : ℝ) :
    IntegrableOn (fun w => orb U N (step a) w - b U w * max 0 (a-2)) (Icc (-1:ℝ) 1) ∧
    (∫ w in Icc (-1:ℝ) 1, orb U N (step a) w - b U w * max 0 (a-2)) =
      cum U N a := by
  have hm : Measurable (step a) :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const
  obtain ⟨hi, h⟩ := orb_int U N a (step a) hm
    ⟨1, by intro x _; unfold step; split_ifs <;> simp⟩
    (fun x hx => ite_eq_right (not_le.mpr hx))
  have h' : (∫ x in Ioc 2 a, densN U N x * step a x) =
      (∫ x in Ioc 2 a, densN U N x) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    dsimp only
    unfold step
    rw [ite_eq_left hx.2, mul_one]
  have hconst : IntegrableOn (fun _ => bg U) (Ioc 2 a) :=
    integrableOn_const (by rw [Real.volume_Ioc]; finiteness)
  refine ⟨hi.sub ((b_int U).mul_const _), ?_⟩
  unfold cum dens
  rw [integral_sub hi ((b_int U).mul_const _), integral_mul_const, h, h',
    integral_sub (dn_int U N a) hconst, setIntegral_const, Real.volume_real_Ioc, smul_eq_mul,
    max_comm, mul_comm (max (a-2) 0)]
  rfl

lemma ramp_result (U : ℝ) (N : ℕ) (u : ℝ) :
    IntegrableOn (fun w => orb U N (ramp u) w - b U w * area u) (Icc (-1:ℝ) 1) ∧
    (∫ w in Icc (-1:ℝ) 1, orb U N (ramp u) w - b U w * area u) =
      ∫ x in Ioc 2 u, cum U N (u-x) := by
  have hc : Continuous (ramp u) := by unfold ramp; fun_prop
  obtain ⟨hi, h⟩ := orb_int U N u (ramp u) hc.measurable
    ⟨max 0 u, by
      intro x hx
      unfold ramp
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le_max le_rfl (by linarith)⟩
    (fun x hx => max_eq_left (by linarith : u-x-2 ≤ 0))
  have hi1 : IntegrableOn (fun x => densN U N x * ramp u x) (Ioc 2 u) := by
    apply (dn_int U N u).mul_bdd (c := max 0 u) hc.measurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    unfold ramp
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le_max le_rfl (by linarith [hx.1])
  have hi2 : IntegrableOn (fun x => bg U * ramp u x) (Ioc 2 u) :=
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _
  refine ⟨hi.sub ((b_int U).mul_const _), ?_⟩
  rw [integral_sub hi ((b_int U).mul_const _), integral_mul_const, h, cum_swap]
  simp only [dens, sub_mul]
  rw [integral_sub hi1 hi2, integral_const_mul, ramp_int]
  rfl


lemma prefix_meas (g : ℝ × ℝ → ℝ) (hg : Measurable g) :
    Measurable (fun u => ∫ y in Ioc 2 u, g (u,y)) := by
  let F : ℝ × ℝ → ℝ := fun z => (Ioc 2 z.1).indicator (fun y => g (z.1,y)) z.2
  have hf : Measurable F := by
    have hs : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Ioc 2 z.1} :=
      (measurableSet_lt (show Measurable (fun _ : ℝ × ℝ => (2:ℝ)) from measurable_const)
        measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
    exact Measurable.ite hs hg measurable_const
  have he : (fun u => ∫ y in Ioc 2 u, g (u,y)) = (fun x => ∫ y : ℝ, F (x,y)) := by
    funext x
    exact (integral_indicator measurableSet_Ioc).symm
  rw [he]
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

lemma cum_meas (U : ℝ) (N : ℕ) : Measurable (cum U N) :=
  prefix_meas (fun z => dens U N z.2) ((d_meas U N).comp measurable_snd)


lemma cum_result (U : ℝ) (N : ℕ) (u : ℝ) :
    IntegrableOn (fun v => orb U N (fun x => cum U N (u-x)) v -
      b U v * (∫ x in Ioc 2 u, cum U N (u-x))) (Icc (-1:ℝ) 1) ∧
    (∫ v in Icc (-1:ℝ) 1, orb U N (fun x => cum U N (u-x)) v -
      b U v * (∫ x in Ioc 2 u, cum U N (u-x))) =
      ∫ x in Ioc 2 u, dens U N x * cum U N (u-x) := by
  let f : ℝ → ℝ := fun x => cum U N (u-x)
  have hm : Measurable f := (cum_meas U N).comp (show Measurable (fun x : ℝ => u-x) by fun_prop)
  let C := ∫ y in Ioc 2 u, ‖dens U N y‖
  have hC : ∀ x, 0 ≤ x → ‖f x‖ ≤ C := by
    intro x hx
    apply (norm_integral_le_integral_norm _).trans
    apply setIntegral_mono_set (dens_int U N u).norm (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    exact Filter.Eventually.of_forall (Ioc_subset_Ioc_right (show u-x ≤ u by linarith))
  obtain ⟨hi,h⟩ := orb_int U N u f hm ⟨C,hC⟩ (by
    intro x hx
    unfold f cum
    rw [Ioc_eq_empty_of_le (by linarith : u-x ≤ 2), setIntegral_empty])
  have hi1 : IntegrableOn (fun x => densN U N x * f x) (Ioc 2 u) := by
    apply (dn_int U N u).mul_bdd (c := C) hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hC x (by linarith [hx.1])
  have hi2 : IntegrableOn (fun x => bg U * f x) (Ioc 2 u) := by
    have hb : IntegrableOn (fun _ => bg U) (Ioc 2 u) :=
      integrableOn_const (by rw [Real.volume_Ioc]; finiteness)
    apply hb.mul_bdd (c := C) hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hC x (by linarith [hx.1])
  refine ⟨hi.sub ((b_int U).mul_const _), ?_⟩
  change (∫ v in Icc (-1:ℝ) 1, orb U N f v - b U v * (∫ x in Ioc 2 u, f x)) =
    ∫ x in Ioc 2 u, dens U N x * f x
  rw [integral_sub hi ((b_int U).mul_const _), integral_mul_const, h]
  simp only [dens, sub_mul]
  rw [integral_sub hi1 hi2, integral_const_mul]
  rfl


lemma b_form (U v : ℝ) : b U v = t U v * Real.exp v := by
  unfold b t
  rw [mul_assoc, ← Real.exp_add, show -v/2+v = v/2 by ring]

lemma W_split (U : ℝ) (N : ℕ) (u v w : ℝ) :
    W U N u v w =
      t U v * (∑ n ∈ Finset.Icc 1 N, B n v *
        (orb U N (step (u - A n v)) w - b U w * max 0 (u - A n v - 2))) -
      b U v * (orb U N (ramp u) w - b U w * area u) := by
  let J := Finset.Icc 1 N
  let L := fun n => ∑ m ∈ J, if A n v + A m w ≤ u then B n v * B m w else 0
  have hL (n : ℕ) : B n v * orb U N (step (u - A n v)) w = t U w * L n := by
    unfold orb L step
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> first | ring1 | linarith
  have hm :
      (∑ n ∈ J, B n v * (orb U N (step (u - A n v)) w - b U w * max 0 (u - A n v - 2))) =
      t U w * (∑ n ∈ J, L n) - b U w * (∑ n ∈ J, B n v * ramp u (A n v)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [mul_sub, hL n]
    unfold ramp
    ring
  rw [hm, b_form U v, b_form U w]
  change (P U v * P U w * Real.exp (-(v+w)/2)) *
    ((∑ n ∈ J, L n) - Real.exp w * (∑ n ∈ J, B n v * ramp u (A n v)) -
      Real.exp v * (∑ m ∈ J, B m w * ramp u (A m w)) +
      Real.exp (v+w) * (max 0 (u-4))^2 / 2) = _
  unfold area orb t
  rw [Real.exp_add, show -(v+w)/2 = -v/2 + -w/2 by ring, Real.exp_add]
  unfold J
  ring


lemma W_result (U : ℝ) (N : ℕ) (u v : ℝ) :
    IntegrableOn (W U N u v) (Icc (-1:ℝ) 1) ∧
    (∫ w in Icc (-1:ℝ) 1, W U N u v w) =
      orb U N (fun x => cum U N (u-x)) v -
      b U v * (∫ x in Ioc 2 u, cum U N (u-x)) := by
  let H : ℕ → ℝ → ℝ := fun n w => B n v *
    (orb U N (step (u - A n v)) w - b U w * max 0 (u - A n v - 2))
  have hh : ∀ n ∈ Finset.Icc 1 N, IntegrableOn (H n) (Icc (-1:ℝ) 1) :=
    fun n _ => (step_result U N (u - A n v)).1.const_mul _
  have hs := integrable_finsetSum (Finset.Icc 1 N) hh
  have hr := (ramp_result U N u).1
  have h : W U N u v = (fun w => t U v * (∑ n ∈ Finset.Icc 1 N, H n w) -
      b U v * (orb U N (ramp u) w - b U w * area u)) := funext (W_split U N u v)
  rw [h]
  refine ⟨(hs.const_mul _).sub (hr.const_mul _), ?_⟩
  rw [integral_sub (hs.const_mul _) (hr.const_mul _), integral_const_mul,
    integral_const_mul, integral_finsetSum _ hh, (ramp_result U N u).2]
  unfold orb
  congr 2
  apply Finset.sum_congr rfl
  intro n _
  unfold H
  rw [integral_const_mul, (step_result U N _).2]

end Chg

theorem change_all (U : ℝ) (N : ℕ) (u : ℝ) :
    ((∀ v ∈ Set.Icc (-1:ℝ) 1, IntegrableOn (W U N u v) (Set.Icc (-1:ℝ) 1)) ∧
      IntegrableOn (fun v => ∫ w in Set.Icc (-1:ℝ) 1, W U N u v w) (Set.Icc (-1:ℝ) 1)) ∧
    S U N u = (∫ x in Set.Ioc (2:ℝ) u, dens U N x * (∫ y in Set.Ioc (2:ℝ) (u-x), dens U N y)) := by
  have h := Chg.cum_result U N u
  have he := funext (fun v => (Chg.W_result U N u v).2)
  unfold S
  rw [he]
  exact ⟨⟨fun v _ => (Chg.W_result U N u v).1, h.1⟩, h.2⟩

theorem change (U : ℝ) (_hU : 1 ≤ U) (N : ℕ) (u : ℝ) (_hu : 3 ≤ u) :
    ((∀ v ∈ Set.Icc (-1:ℝ) 1, IntegrableOn (W U N u v) (Set.Icc (-1:ℝ) 1)) ∧
      IntegrableOn (fun v => ∫ w in Set.Icc (-1:ℝ) 1, W U N u v w) (Set.Icc (-1:ℝ) 1)) ∧
    S U N u = (∫ x in Set.Ioc (2:ℝ) u, dens U N x * (∫ y in Set.Ioc (2:ℝ) (u-x), dens U N y)) :=
  change_all U N u

theorem S_meas (U : ℝ) (N : ℕ) : Measurable (S U N) := by
  have he : S U N = (fun u => ∫ x in Ioc 2 u, dens U N x * Chg.cum U N (u-x)) :=
    funext (fun u => (change_all U N u).2)
  rw [he]
  exact Chg.prefix_meas (fun z => dens U N z.2 * Chg.cum U N (z.1-z.2))
    (((Chg.d_meas U N).comp measurable_snd).mul
      ((Chg.cum_meas U N).comp (measurable_fst.sub measurable_snd)))

end
end TriD04cV2Proof
end
