import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMFejerBase
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMTorus

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace CMGold

theorem circleE_neg (x : ℝ) : circleE (-x) = conj (circleE x) := by
  rw [circleE, circleE, AddCircle.coe_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

theorem circleE_sub (x y : ℝ) : circleE (x-y) = circleE x * conj (circleE y) := by
  rw [sub_eq_add_neg, circleE_add, circleE_neg]

theorem circleE_int (n : ℤ) : circleE (n : ℝ) = 1 := by
  have h : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨n, by simp⟩
  simp [circleE, h]

theorem circleE_pow (x : ℝ) (n : ℕ) : circleE x ^ n = circleE (n*x) := by
  induction n with
  | zero => simp [circleE_zero]
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, circleE_add]

namespace Fejer

def dist0 (x : ℝ) : ℝ := ‖(x : AddCircle (1:ℝ))‖

lemma dist0_nonneg (x : ℝ) : 0 ≤ dist0 x := norm_nonneg _

lemma chord (x : ℝ) : 4 * dist0 x ≤ ‖circleE x - 1‖ := by
  let u := (x : AddCircle (1:ℝ))
  have ha : circleE x = Complex.exp (Complex.I * ((2 * Real.pi * liftAngle u : ℝ) : ℂ)) := by
    change (AddCircle.toCircle u : ℂ) = _
    conv_lhs => rw [← liftAngle_coe u]
    rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, mul_comm]
  rw [ha, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * liftAngle u / 2 = Real.pi * liftAngle u by ring]
  have hb : |Real.pi * liftAngle u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_liftAngle]
    have h := AddCircle.norm_le_half_period 1 (x := u) one_ne_zero
    rw [abs_one] at h
    nlinarith [Real.pi_pos]
  have hs := Real.mul_abs_le_abs_sin hb
  rw [abs_mul, abs_of_pos Real.pi_pos, abs_liftAngle,
    ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hs
  change 4 * ‖u‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

variable {M : ℕ}

def pt (j : Fin M) : ℝ := (j.val : ℝ) / M

lemma pt_lt (j : Fin M) : pt j < 1 := by
  have hM : (0:ℝ) < M := by exact_mod_cast j.pos
  exact (div_lt_one hM).mpr (by exact_mod_cast j.isLt)

lemma pt_nonneg (j : Fin M) : 0 ≤ pt j := by unfold pt; positivity

lemma pt_inj {i k : Fin M} (h : circleE (pt k - pt i) = 1) : i = k := by
  have hh : ((pt k - pt i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    simpa [circleE] using h
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff _).mp hh
  have he : (m : ℝ) = pt k - pt i := by simpa using hm
  have hl : (-1:ℝ) < m := by linarith [pt_nonneg k, pt_lt i]
  have hu : (m:ℝ) < 1 := by linarith [pt_nonneg i, pt_lt k]
  have h0 : m = 0 := by
    have : (-1:ℤ) < m := by exact_mod_cast hl
    have : m < (1:ℤ) := by exact_mod_cast hu
    omega
  have ht : pt i = pt k := by rw [h0, Int.cast_zero] at he; linarith
  have hM : (0:ℝ) < M := by exact_mod_cast i.pos
  unfold pt at ht
  exact Fin.ext (by exact_mod_cast (div_left_inj₀ hM.ne').mp ht)

lemma grid_orthog (i k : Fin M) (x : ℝ) :
    (∑ j : Fin M, circleE ((i.val : ℝ) * (x - pt j)) *
        conj (circleE ((k.val : ℝ) * (x - pt j)))) =
      if i = k then (M : ℂ) else 0 := by
  have hM : (0:ℝ) < M := by exact_mod_cast i.pos
  have hh (j : Fin M) :
      circleE ((i.val : ℝ) * (x - pt j)) * conj (circleE ((k.val : ℝ) * (x - pt j))) =
      circleE (((i.val:ℝ) - k.val) * x) * (circleE (pt k - pt i))^j.val := by
    rw [← circleE_sub, circleE_pow, ← circleE_add]
    congr 1
    unfold pt
    ring
  simp_rw [hh]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => (circleE (pt k - pt i))^j)]
  by_cases h : i = k
  · subst k
    simp [circleE_zero]
  · have hpow : circleE (pt k - pt i) ^ M = 1 := by
      rw [circleE_pow, show (M : ℝ) * (pt k - pt i) = ((↑k.val - ↑i.val : ℤ) : ℝ) by
        unfold pt; push_cast; field_simp, circleE_int]
    rw [ite_eq_right h, geom_sum_eq (mt pt_inj h), hpow, sub_self, zero_div, mul_zero]

def kernel (M : ℕ) (x : ℝ) : ℝ :=
  ‖∑ i : Fin M, circleE ((i.val : ℝ) * x)‖ ^ 2 / (M : ℝ) ^ 2

lemma kernel_nonneg (M : ℕ) (x : ℝ) : 0 ≤ kernel M x := by unfold kernel; positivity

lemma kernel_expand (M : ℕ) (x : ℝ) :
    (kernel M x : ℂ) =
      (∑ i : Fin M, ∑ k : Fin M, circleE ((i.val:ℝ)*x) *
        conj (circleE ((k.val:ℝ)*x))) / (M:ℂ)^2 := by
  unfold kernel
  rw [← Complex.normSq_eq_norm_sq, Complex.ofReal_div, ← Complex.mul_conj, map_sum]
  simp_rw [← mul_sum, ← sum_mul]
  push_cast
  rfl

lemma kernel_partition (hM : 0 < M) (x : ℝ) :
    ∑ j : Fin M, kernel M (x - pt j) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  simp_rw [kernel_expand]
  rw [← sum_div, sum_comm]
  have row (i : Fin M) : (∑ j : Fin M, ∑ k : Fin M,
      circleE ((i.val:ℝ) * (x - pt j)) * conj (circleE ((k.val:ℝ) * (x - pt j)))) = (M:ℂ) := by
    rw [sum_comm]
    simp_rw [grid_orthog]
    simp
  simp_rw [row]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← sq, div_self (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hM.ne' : (M:ℂ) ≠ 0))]

lemma kernel_decay (M : ℕ) (x : ℝ) :
    dist0 x ^ 2 * kernel M x ≤ 1 / (M : ℝ)^2 := by
  let z := ∑ i : Fin M, circleE ((i.val:ℝ)*x)
  have hgeo : z * (circleE x - 1) = circleE x ^ M - 1 := by
    dsimp [z]
    simp_rw [← circleE_pow]
    rw [Fin.sum_univ_eq_sum_range (fun i => circleE x ^ i)]
    exact geom_sum_mul _ _
  have hl : ‖z‖ * (4 * dist0 x) ≤ 2 := by
    calc
      _ ≤ ‖z‖ * ‖circleE x - 1‖ := mul_le_mul_of_nonneg_left (chord x) (norm_nonneg _)
      _ = ‖circleE x ^ M - 1‖ := by rw [← norm_mul, hgeo]
      _ ≤ ‖circleE x ^ M‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_circleE, one_pow, norm_one]; norm_num
  have hd : dist0 x * ‖z‖ ≤ 1 := by nlinarith only [hl]
  change dist0 x ^ 2 * (‖z‖^2 / (M:ℝ)^2) ≤ _
  rw [← mul_div_assoc, ← mul_pow]
  exact div_le_div_of_nonneg_right (by
    simpa using pow_le_pow_left₀ (mul_nonneg (dist0_nonneg x) (norm_nonneg z)) hd 2)
    (sq_nonneg _)

lemma kernel_mean (hM : 0 < M) (x : ℝ) :
    ∑ j : Fin M, kernel M (x - pt j) * dist0 (x - pt j) ≤ 1 / Real.sqrt M := by
  have hp : (0:ℝ) < M := by exact_mod_cast hM
  have hq := Real.sqrt_pos.mpr hp
  have hs (y : ℝ) : kernel M y * dist0 y * Real.sqrt M ≤
      kernel M y / 2 + 1 / (2 * M : ℝ) := by
    have h1 : kernel M y * (dist0 y * Real.sqrt M) ^ 2 ≤ 1 / (M:ℝ) := by
      rw [mul_pow, Real.sq_sqrt hp.le, ← mul_assoc, mul_comm (kernel M y)]
      refine (mul_le_mul_of_nonneg_right (kernel_decay M y) hp.le).trans_eq ?_
      field_simp
    rw [show 1 / (2 * M : ℝ) = (1 / (M : ℝ)) / 2 by ring]
    nlinarith only [h1, mul_nonneg (kernel_nonneg M y) (sq_nonneg (dist0 y * Real.sqrt M - 1))]
  rw [le_div_iff₀ hq, sum_mul]
  refine (sum_le_sum (fun j _ => hs (x-pt j))).trans_eq ?_
  rw [sum_add_distrib, ← sum_div, kernel_partition hM, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

variable {ι : Type} [Fintype ι]

def grid (u : ι → Fin M) : ι → ℝ := fun i => pt (u i)

def weight (u : ι → Fin M) (x : ι → ℝ) : ℝ :=
  ∏ i, kernel M (x i - pt (u i))

lemma weight_nonneg (u : ι → Fin M) (x : ι → ℝ) : 0 ≤ weight u x :=
  prod_nonneg fun _ _ => kernel_nonneg _ _

lemma weight_sum (hM : 0 < M) (x : ι → ℝ) : ∑ u : ι → Fin M, weight u x = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun i (j : Fin M) => kernel M (x i - pt j))]
  simp [kernel_partition hM]

lemma weight_dist (hM : 0 < M) (x : ι → ℝ) (i : ι) :
    ∑ u : ι → Fin M, weight u x * dist0 (x i - grid u i) ≤ 1 / Real.sqrt M := by
  let f (k : ι) (j : Fin M) :=
    kernel M (x k - pt j) * if i = k then dist0 (x k - pt j) else 1
  have hw (u : ι → Fin M) :
      weight u x * dist0 (x i - grid u i) = ∏ k, f k (u k) := by
    simp only [weight, grid, f, prod_mul_distrib, Fintype.prod_ite_eq]
  have row (k : ι) :
      ∑ j, f k j = if i = k then ∑ j : Fin M,
        kernel M (x k - pt j) * dist0 (x k - pt j) else 1 := by
    by_cases h : i = k
    · simp [f, h]
    · simp [f, h, kernel_partition hM]
  simp_rw [hw]
  rw [← Fintype.prod_sum f]
  simp_rw [row]
  rw [Fintype.prod_ite_eq]
  exact kernel_mean hM _

lemma periodic_lip (F : (ι → ℝ) → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 → ‖F x - F y‖ ≤ L * ‖x-y‖)
    (hper : ∀ x (n : ι → ℤ), F (x + fun i => (n i : ℝ)) = F x)
    (x y : ι → ℝ) (hy : ‖y‖ ≤ 1) :
    ‖F x - F y‖ ≤ L * ∑ i, dist0 (x i - y i) := by
  let n (i : ι) := -round (x i - y i)
  let v := x + fun i => (n i : ℝ)
  have hdiff (i : ι) : ‖(v-y) i‖ = dist0 (x i - y i) := by
    simp only [v,n,Pi.sub_apply,Pi.add_apply,Int.cast_neg,Real.norm_eq_abs,dist0,
      UnitAddCircle.norm_eq]
    congr 1
    ring
  have hv : ‖v-y‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [hdiff, dist0]
    have h := AddCircle.norm_le_half_period 1 (x := ((x i-y i : ℝ) : AddCircle (1:ℝ))) one_ne_zero
    rw [abs_one] at h
    linarith
  have hv' : ‖v‖ ≤ 2 := by
    have hu := norm_add_le (v-y) y
    rw [sub_add_cancel] at hu
    linarith
  rw [← hper x n]
  refine (hlip v y hv' (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ hL)
  apply (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ => dist0_nonneg _)).mpr
  intro i
  rw [hdiff]
  exact single_le_sum (f := fun i => dist0 (x i-y i)) (fun _ _ => dist0_nonneg _) (mem_univ i)

lemma norm_grid (u : ι → Fin M) : ‖grid u‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [grid, Real.norm_of_nonneg (pt_nonneg (u i))]
  exact (pt_lt (u i)).le

def approx (M : ℕ) (F : (ι → ℝ) → ℂ) (x : ι → ℝ) : ℂ :=
  ∑ u : ι → Fin M, (weight u x : ℂ) * F (grid u)

lemma approximation (hM : 0 < M) (F : (ι → ℝ) → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 → ‖F x - F y‖ ≤ L * ‖x-y‖)
    (hper : ∀ x (n : ι → ℤ), F (x + fun i => (n i : ℝ)) = F x)
    (x : ι → ℝ) :
    ‖F x - approx M F x‖ ≤ L * (Fintype.card ι : ℝ) / Real.sqrt M := by
  have hu : ∑ u : ι → Fin M, (weight u x : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, weight_sum hM, Complex.ofReal_one]
  have he : F x - approx M F x =
      ∑ u : ι → Fin M, (weight u x : ℂ) * (F x - F (grid u)) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hu, one_mul]
    rfl
  have hsub (u : ι → Fin M) :
      ‖(weight u x : ℂ) * (F x - F (grid u))‖ ≤
        L * ∑ i, weight u x * dist0 (x i - grid u i) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg u x), ← mul_sum,
      mul_left_comm L]
    exact mul_le_mul_of_nonneg_left (periodic_lip F hL hlip hper x (grid u)
      (norm_grid u)) (weight_nonneg u x)
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun u _ => hsub u).trans ?_)
  rw [← mul_sum, sum_comm, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hL
  refine (sum_le_sum (fun i _ => weight_dist hM x i)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one]

def freq (u : ι → Fin M × Fin M) : ι → ℤ :=
  fun i => ((u i).1.val:ℤ) - (u i).2.val

lemma freq_mem (u : ι → Fin M × Fin M) : freq u ∈ freqBox ι M := by
  rw [freqBox, Fintype.mem_piFinset]
  intro i
  rw [freq, mem_Icc]
  have h := (u i).1.isLt
  have h' := (u i).2.isLt
  omega

lemma freq_card (M : ℕ) (m : ι → ℤ) :
    ((univ : Finset (ι → Fin M × Fin M)).filter (fun u => freq u = m)).card ≤
      M ^ Fintype.card ι := by
  have h : Fintype.card (ι → Fin M) = M ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_fin]
  rw [← h, ← card_univ]
  refine card_le_card_of_injOn (fun u i => (u i).1) (fun _ _ => mem_univ _) ?_
  intro u hu v hv he
  have hf := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  funext i
  have h1 : (u i).1 = (v i).1 := congrFun he i
  refine Prod.ext h1 (Fin.ext ?_)
  have hi := congrFun hf i
  simp only [freq, h1] at hi
  omega

lemma circleE_sum (a : ι → ℝ) : circleE (∑ i, a i) = ∏ i, circleE (a i) := by
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simp [circleE_zero]
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, circleE_add, ih]

lemma kernel_pair (M : ℕ) (x : ℝ) :
    (kernel M x : ℂ) = (∑ p : Fin M × Fin M,
      circleE (((p.1.val : ℝ) - p.2.val) * x)) / (M : ℂ) ^ 2 := by
  rw [kernel_expand, Fintype.sum_prod_type]
  simp_rw [sub_mul, circleE_sub]

lemma weight_expand (M : ℕ) (v : ι → Fin M) (x : ι → ℝ) :
    (weight v x : ℂ) =
      (∑ u : ι → Fin M × Fin M, fourierWave (freq u) (x - grid v)) /
        ((M : ℂ)^Fintype.card ι)^2 := by
  unfold weight
  rw [Complex.ofReal_prod]
  simp_rw [kernel_pair]
  rw [prod_div_distrib, prod_const, card_univ, ← pow_mul, Nat.mul_comm 2, pow_mul]
  rw [Fintype.prod_sum (f := fun i (p : Fin M × Fin M) =>
    circleE (((p.1.val : ℝ) - p.2.val) * (x i - pt (v i))))]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [fourierWave, circleE_sum]
  simp only [freq, grid, Pi.sub_apply, Int.cast_sub, Int.cast_natCast]

lemma fourier_sub (m : ι → ℤ) (x y : ι → ℝ) :
    fourierWave m (x-y) = fourierWave m x * conj (fourierWave m y) := by
  simp only [fourierWave, Pi.sub_apply, mul_sub, sum_sub_distrib, circleE_sub]

def fiber (M : ℕ) (m : ι → ℤ) :=
  (univ : Finset (ι → Fin M × Fin M)).filter (fun u => freq u = m)

lemma weight_fourier (M : ℕ) (v : ι → Fin M) (x : ι → ℝ) :
    (weight v x : ℂ) =
      ∑ m ∈ freqBox ι M, ((fiber M m).card:ℂ) *
        (fourierWave m x * conj (fourierWave m (grid v))) /
        ((M : ℂ)^Fintype.card ι)^2 := by
  rw [weight_expand, ← sum_div]
  have hfreq : ∀ u ∈ (univ : Finset (ι → Fin M × Fin M)), freq u ∈ freqBox ι M :=
    fun u _ => freq_mem u
  congr 1
  rw [← sum_fiberwise_of_maps_to hfreq]
  refine sum_congr rfl fun m _ => ?_
  calc
    _ = ∑ _u ∈ fiber M m, fourierWave m (x-grid v) := by
      apply sum_congr rfl
      intro u hu
      rw [(mem_filter.mp hu).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul, fourier_sub]

def coeff (M : ℕ) (F : (ι → ℝ) → ℂ) (m : ι → ℤ) : ℂ :=
  ((fiber M m).card : ℂ) * (∑ v : ι → Fin M, conj (fourierWave m (grid v)) * F (grid v)) /
    ((M:ℂ)^Fintype.card ι)^2

lemma coeff_bound (hM : 0 < M) (F : (ι → ℝ) → ℂ) {B : ℝ} (_hB : 0 ≤ B)
    (hbound : ∀ x, ‖x‖ ≤ 2 → ‖F x‖ ≤ B) (m : ι → ℤ) : ‖coeff M F m‖ ≤ B := by
  have hsum : ‖∑ v : ι → Fin M, conj (fourierWave m (grid v)) * F (grid v)‖ ≤
      (M:ℝ)^Fintype.card ι * B := by
    refine (norm_sum_le _ _).trans ?_
    have hterm (v : ι → Fin M) : ‖conj (fourierWave m (grid v)) * F (grid v)‖ ≤ B := by
      rw [norm_mul, RCLike.norm_conj, norm_fourierWave, one_mul]
      exact hbound _ ((norm_grid v).trans (by norm_num))
    refine (sum_le_sum (fun v _ => hterm v)).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have hcard : ((fiber M m).card:ℝ) ≤ (M:ℝ)^Fintype.card ι := by
    exact_mod_cast freq_card M m
  rw [coeff, norm_div, norm_mul, Complex.norm_natCast, norm_pow, norm_pow, Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul hcard hsum (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

lemma approx_fourier (M : ℕ) (F : (ι → ℝ) → ℂ) (x : ι → ℝ) :
    approx M F x = ∑ m ∈ freqBox ι M, coeff M F m * fourierWave m x := by
  unfold approx
  simp_rw [weight_fourier, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff, mul_sum, sum_div, sum_mul]
  refine sum_congr rfl fun v _ => ?_
  ring

end Fejer

theorem fejer_approx {ι : Type} [Fintype ι] (F : (ι → ℝ) → ℂ) {B L : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hbound : ∀ x, ‖x‖ ≤ 2 → ‖F x‖ ≤ B)
    (hlip : ∀ x y, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 → ‖F x - F y‖ ≤ L * ‖x-y‖)
    (hper : ∀ x (n : ι → ℤ), F (x + fun i => (n i : ℝ)) = F x)
    (M : ℕ) (hM : 0 < M) :
    ∃ c : (ι → ℤ) → ℂ, (∀ m ∈ freqBox ι M, ‖c m‖ ≤ B) ∧
      ∀ x : ι → ℝ, ‖F x - ∑ m ∈ freqBox ι M, c m * fourierWave m x‖ ≤
        L * (Fintype.card ι : ℝ) / Real.sqrt M := by
  refine ⟨Fejer.coeff M F,fun m _ => Fejer.coeff_bound hM F hB hbound m,?_⟩
  intro x
  rw [← Fejer.approx_fourier]
  exact Fejer.approximation hM F hL hlip hper x

end CMGold
end
