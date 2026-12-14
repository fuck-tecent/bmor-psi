import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.TopBandReduction
import Mathlib.RingTheory.RootsOfUnity.Complex
import Conjectures.Goldbach.Jacobi1829TwoSquaresRepresentationFormula.AuthorJacobi
import Mathlib.Analysis.Real.Pi.Leibniz

/-!
# Huxley endpoint: simultaneous unconditional mean square and density-one ranges

The pointwise 131/416 assertion for every epsilon and every N is NOT proved.
Theorems named frozen_of_* have explicit input hypotheses.
Theorems moment_total, exception_count, exception_density_zero and
frozen_on_proved_ranges use no unproved mathematical hypotheses.
-/

/- SharpKernel -/
noncomputable section
open Finset
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

def grid (q j : ℕ) : ℝ := (j : ℝ) / (q : ℝ)
def ph (q p j : ℕ) : ℂ := e ((p:ℝ) * grid q j)
def wave (K q j : ℕ) : ℂ := ∑ i ∈ range K, ph q i j
def kernel (K q j : ℕ) : ℝ := ‖wave K q j‖ ^ 2

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have h : 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem ph_power (q p j : ℕ) :
    ph q p j = (Complex.exp (2 * Real.pi * Complex.I / (q:ℂ)) ^ p) ^ j := by
  unfold ph grid e
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem ph_pair (q p r : ℕ) (hp : p < q) (hr : r < q) :
    (∑ j ∈ range q, ph q p j * star (ph q r j)) =
      if p = r then (q:ℂ) else 0 := by
  let z := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / q)
  have hz : IsPrimitiveRoot z q := Complex.isPrimitiveRoot_exp q (by omega)
  have hzunit : z ^ r * star (z ^ r) = 1 := by
    have he : (z ^ r) = ph q r 1 := by rw [ph_power, pow_one]
    rw [he]
    change ph q r 1 * (starRingEnd ℂ) (ph q r 1) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ph, norm_e]
    norm_num
  simp_rw [ph_power]
  have hrew (j : ℕ) : (z^p)^j * star ((z^r)^j) = (z^p * star (z^r))^j := by
    rw [star_pow,mul_pow]
  change (∑ j ∈ range q, (z^p)^j * star ((z^r)^j)) = _
  simp_rw [hrew]
  change (∑ j ∈ range q, (z ^ p * star (z ^ r)) ^ j) = _
  by_cases hpr : p = r
  · rw [hpr,hzunit]; simp
  rw [ite_eq_right hpr]
  have ha : z ^ p * star (z ^ r) ≠ 1 := by
    intro he
    have hne : star (z ^ r) ≠ 0 := by
      intro hx
      rw [hx, mul_zero] at hzunit
      exact zero_ne_one hzunit
    exact hpr (hz.pow_inj hp hr (mul_right_cancel₀ hne (he.trans hzunit.symm)))
  have ht : (z ^ p * star (z ^ r)) ^ q = 1 := by
    rw [mul_pow, ← star_pow, ← pow_mul, ← pow_mul, Nat.mul_comm p q, Nat.mul_comm r q,
      pow_mul, pow_mul, hz.pow_eq_one]
    simp
  have hg := geom_sum_mul (z ^ p * star (z ^ r)) q
  rw [ht, sub_self] at hg
  exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr ha)

theorem kernel_nonneg (K q j : ℕ) : 0 ≤ kernel K q j := sq_nonneg _

theorem kernel_mul (K q j n : ℕ) :
    (kernel K q j : ℂ) * ph q n j =
      ∑ i ∈ range K, ∑ r ∈ range K, ph q (i+n) j * star (ph q r j) := by
  have hx : (kernel K q j : ℂ) = wave K q j * star (wave K q j) := by
    change (↑(‖wave K q j‖ ^ 2) : ℂ) = wave K q j * starRingEnd ℂ (wave K q j)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hx, mul_right_comm]
  unfold wave
  rw [star_sum, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [ph, Nat.cast_add, add_mul, e_add]

theorem kernel_fourier {K q n : ℕ} (hk : K + n ≤ q) :
    (∑ j ∈ range q, (kernel K q j : ℂ) * ph q n j) =
      ∑ i ∈ range K, ∑ r ∈ range K, if i+n = r then (q : ℂ) else 0 := by
  simp_rw [kernel_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  exact ph_pair q (i+n) r (by simp only [Finset.mem_range] at hi; omega)
    (by simp only [Finset.mem_range] at hr; omega)

theorem kernel_mass {K q : ℕ} (hk : K ≤ q) :
    ∑ j ∈ range q, kernel K q j = (K:ℝ)*q := by
  have hh := kernel_fourier (K := K) (q := q) (n := 0) (by omega)
  have hp (j : ℕ) : ph q 0 j = 1 := by simp [ph,e]
  simp only [hp, mul_one, add_zero] at hh
  have hr : (∑ i ∈ range K, ∑ r ∈ range K, if i = r then (q:ℂ) else 0) = (K:ℂ)*q := by
    trans ∑ _i ∈ range K, (q:ℂ)
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_ite_eq, ite_eq_left hi]
    · simp [nsmul_eq_mul]
  rw [hr] at hh
  exact_mod_cast hh

theorem kernel_high {K q n : ℕ} (hk : K + n ≤ q) (hn : K ≤ n) :
    ∑ j ∈ range q, (kernel K q j : ℂ) * ph q n j = 0 := by
  rw [kernel_fourier hk]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun r hr => ?_
  exact ite_eq_right (by simp only [Finset.mem_range] at hr; omega)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SharpWeighted -/
noncomputable section
open Finset
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums
open Sierpinski1906GaussCircleOneThirdBoundAux.AnalyticTools.Summation

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

variable {ι : Type*}

theorem weighted_bernoulli (s : Finset ι) (w t : ι → ℝ) (H : ℕ) (h : ℝ) :
    |∑ i ∈ s, w i * (bernoulliKernelFourierSum H (t i + h) -
        bernoulliKernelFourierSum H (t i))| ≤
      (∑ n ∈ Icc 1 H, ‖e (n * h) - 1‖ * ‖∑ i ∈ s, (w i : ℂ) * e (n * t i)‖ / (n : ℝ) ^ 2) /
        (2 * Real.pi ^ 2) := by
  have hre (u : ℝ) : (e u).re = Real.cos (2 * Real.pi * u) := by
    unfold e
    rw [← Complex.exp_ofReal_mul_I_re]
    push_cast
    rfl
  have hcos (n : ℕ) :
      ∑ i ∈ s, w i * (Real.cos (2 * Real.pi * n * (t i + h)) - Real.cos (2 * Real.pi * n * t i)) =
        ((e (n * h) - 1) * ∑ i ∈ s, (w i : ℂ) * e (n * t i)).re := by
    rw [Finset.mul_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm (e _ - 1), Complex.re_ofReal_mul, sub_mul, one_mul,
      Complex.sub_re, ← e_add, hre, hre]
    rw [show 2 * Real.pi * n * (t i + h) = 2 * Real.pi * (n * h + n * t i) by ring,
      mul_assoc (2 * Real.pi) (n : ℝ) (t i)]
  simp only [bernoulliKernelFourierSum, ← sub_div, ← Finset.sum_sub_distrib,
    ← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  rw [← Finset.sum_div]
  rw [hcos, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa only [norm_mul] using Complex.abs_re_le_norm
    ((e (n * h) - 1) * ∑ i ∈ s, (w i : ℂ) * e (n * t i))

theorem weighted_saw_raw (s : Finset ι) (w t : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {H : ℕ} (hH : 1 ≤ H) {h : ℝ} (hh : 0 < h) (h1 : h < 1) :
    h * |∑ i ∈ s, w i * saw (t i)| ≤
      (∑ i ∈ s, w i) * ((H : ℝ)⁻¹ / Real.pi ^ 2 + h ^ 2 / 2) +
        (∑ n ∈ Icc 1 H, ‖e (n * h) - 1‖ * ‖∑ i ∈ s, (w i : ℂ) * e (n * t i)‖ / (n : ℝ) ^ 2) /
          (2 * Real.pi ^ 2) := by
  let T := bernoulliKernelFourierSum H
  let R := (H : ℝ)⁻¹ / Real.pi ^ 2 + h ^ 2 / 2
  have hup := sum_le_sum (s := s) (fun i _ =>
    show h * (w i * saw (t i)) ≤ -(w i * (T (t i - h) - T (t i))) + w i * R by
      have hraw := mul_le_mul_of_nonneg_left (sawtooth_fourier_enclosure (t i) hH hh h1).2 (hw i)
      dsimp only [T, R, saw, sawtooth] at *
      linarith only [hraw])
  have hlo := sum_le_sum (s := s) (fun i _ =>
    show w i * (T (t i + h) - T (t i)) - w i * R ≤ h * (w i * saw (t i)) by
      have hraw := mul_le_mul_of_nonneg_left (sawtooth_fourier_enclosure (t i) hH hh h1).1 (hw i)
      dsimp only [T, R, saw, sawtooth] at *
      linarith only [hraw])
  rw [← mul_sum, sum_add_distrib, sum_neg_distrib, ← Finset.sum_mul] at hup
  rw [← mul_sum, sum_sub_distrib, ← Finset.sum_mul] at hlo
  have hpos := (abs_le.mp (weighted_bernoulli s w t H h)).1
  have hneg := (abs_le.mp (weighted_bernoulli s w t H (-h))).1
  have he (n : ℕ) : ‖e (n * -h) - 1‖ = ‖e (n * h) - 1‖ := by
    rw [mul_neg, norm_sub_rev, norm_one_sub_e, distToInt_neg, ← norm_one_sub_e, norm_sub_rev]
  simp only [he, ← sub_eq_add_neg] at hneg
  dsimp only [T, R] at hup hlo
  rw [← abs_of_pos hh, ← abs_mul, abs_of_pos hh, abs_le]
  constructor <;> linarith only [hup, hlo, hpos, hneg]

theorem weighted_saw (s : Finset ι) (w t : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {K : ℕ} (hK : 2 ≤ K) :
    |∑ i ∈ s, w i * saw (t i)| ≤
      (∑ i ∈ s, w i) / K * (1 / Real.pi ^ 2 + 1 / 2) +
        (1 / Real.pi) * ∑ n ∈ Icc 1 (K^2),
          1 / (n:ℝ) * ‖∑ i ∈ s, (w i : ℂ) * e (n * t i)‖ := by
  have hKpos : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hK1 : (1:ℝ) < K := by exact_mod_cast hK
  have hraw := weighted_saw_raw s w t hw (H:=K^2) (by nlinarith)
    (inv_pos.mpr hKpos) (inv_lt_one_of_one_lt₀ hK1)
  have hmul := mul_le_mul_of_nonneg_left hraw hKpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul, mul_add] at hmul
  refine hmul.trans (add_le_add ?_ ?_)
  · apply le_of_eq
    push_cast
    field_simp
  · rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hw0 := (fourier_weight_le K n (by omega) (Finset.mem_Icc.mp hn).1).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    let Y := ‖∑ i ∈ s, (w i : ℂ) * e (n * t i)‖
    have hY : (0:ℝ) ≤ Y := norm_nonneg _
    calc
      _ = (K * ‖e (↑n * (K:ℝ)⁻¹) - 1‖ / (n:ℝ)^2) * Y / (2 * Real.pi^2) := by
        dsimp only [Y]
        ring
      _ ≤ (2 * Real.pi * (1 / (n:ℝ))) * Y / (2 * Real.pi^2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw0 hY) (by positivity)
      _ = _ := by
        dsimp only [Y]
        field_simp [Real.pi_ne_zero]

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SharpTail -/
noncomputable section
open Finset
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

theorem dist_lower (x : ℝ) : min x (1-x) ≤ distToInt x := by
  unfold distToInt
  by_cases h : round x ≤ 0
  · have h' : (round x : ℝ) ≤ 0 := by exact_mod_cast h
    exact (min_le_left _ _).trans ((by linarith : x ≤ x - round x).trans (le_abs_self _))
  · have h' : (1:ℝ) ≤ round x := by exact_mod_cast (show (1:ℤ) ≤ round x by omega)
    exact (min_le_right _ _).trans ((by linarith : 1 - x ≤ -(x - round x)).trans
      (neg_le_abs _))

theorem char_lower (x : ℝ) : 4 * min x (1-x) ≤ ‖e x - 1‖ := by
  rw [norm_sub_rev, norm_one_sub_e]
  have hm : Real.pi * distToInt x ≤ Real.pi / 2 := by
    nlinarith [distToInt_le_half x, Real.pi_pos]
  have hs := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (distToInt_nonneg x)) hm
  rw [← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hs
  linarith [dist_lower x]

theorem wave_bound (K q j : ℕ) :
    ‖wave K q j‖ * ‖e (grid q j) - 1‖ ≤ 2 := by
  have he (i : ℕ) : ph q i j = e (grid q j) ^ i := by
    unfold ph e
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  unfold wave
  simp_rw [he]
  rw [← norm_mul, geom_sum_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,norm_e, one_pow,norm_one]
  norm_num

theorem kernel_bound (K q j : ℕ) (hj : 0 < j) (hjq : j < q) :
    kernel K q j ≤ ((q:ℝ)^2 / 4) *
      (1 / (j:ℝ)^2 + 1 / ((q-j:ℕ):ℝ)^2) := by
  have hq : (0:ℝ) < q := by exact_mod_cast (hj.trans hjq)
  have hj0 : (0:ℝ) < j := by positivity
  have hd : (0:ℝ) < ((q-j:ℕ):ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hjq)
  let m := min (j:ℝ) ((q-j:ℕ):ℝ)
  have hm : 0 < m := lt_min hj0 hd
  have ht : min (grid q j) (1 - grid q j) = m / (q:ℝ) := by
    dsimp [grid,m]
    rw [← min_div_div_right hq.le, Nat.cast_sub hjq.le, sub_div, div_self hq.ne']
  have hb := char_lower (grid q j)
  rw [ht] at hb
  have h1 : ‖wave K q j‖ ≤ (q:ℝ) / (2*m) := by
    have h2 := (mul_le_mul_of_nonneg_left hb (norm_nonneg (wave K q j))).trans
      (wave_bound K q j)
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hq] at h2
    rw [le_div_iff₀ (by positivity : 0 < 2*m)]
    linarith
  calc kernel K q j ≤ ((q:ℝ) / (2*m))^2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (q:ℝ)^2 / 4 * (1 / m^2) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp [m]
      rcases le_total (j:ℝ) ((q-j:ℕ):ℝ) with hl|hl
      · rw [min_eq_left hl]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right hl]
        exact le_add_of_nonneg_left (by positivity)

theorem inv_sq_range_bound (B q : ℕ) (hB : 1 ≤ B) :
    ∑ j ∈ Finset.Ioo B (q-B), 1 / (j:ℝ)^2 ≤ (B:ℝ)⁻¹ := by
  let g := fun j : ℕ => 1 / (j:ℝ)^2
  have hsum : Summable (fun k : ℕ => 1 / ((k + (B+1) : ℕ):ℝ)^2) :=
    (summable_nat_add_iff (B+1)).mpr summable_one_div_sq
  have hbij : ∑ j ∈ Finset.Ioo B (q-B), g j =
      ∑ j ∈ Finset.range (q-B-(B+1)), g (j+(B+1)) := by
    symm
    refine Finset.sum_bij (fun j _ => j+(B+1)) ?_ ?_ ?_ (by intros; rfl)
    · intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_Ioo]
      omega
    · intro i hi j hj h
      omega
    · intro j hj
      simp only [Finset.mem_Ioo] at hj
      exact ⟨j-(B+1),Finset.mem_range.mpr (by omega),by omega⟩
  refine hbij.le.trans ?_
  exact (hsum.sum_le_tsum _ (fun _ _ => by positivity)).trans (tail_sum_one_div_sq_le hB)

theorem kernel_tail (K q B : ℕ) (hB : 1 ≤ B) :
    ∑ j ∈ Finset.Ioo B (q-B), kernel K q j ≤ (q:ℝ)^2 / (2 * B) := by
  have hrev : (∑ j ∈ Finset.Ioo B (q-B), 1 / ((q-j:ℕ):ℝ)^2) =
      ∑ j ∈ Finset.Ioo B (q-B), 1 / (j:ℝ)^2 := by
    refine Finset.sum_bij (fun j _ => q-j) ?_ ?_ ?_ (by intros; rfl)
    · intro j hj
      simp only [Finset.mem_Ioo] at hj ⊢
      omega
    · intro i hi j hj h
      simp only [Finset.mem_Ioo] at hi hj
      omega
    · intro j hj
      simp only [Finset.mem_Ioo] at hj
      exact ⟨q-j,Finset.mem_Ioo.mpr (by omega),by omega⟩
  calc
    _ ≤ ∑ j ∈ Finset.Ioo B (q-B), ((q:ℝ)^2 / 4) *
        (1 / (j:ℝ)^2 + 1 / ((q-j:ℕ):ℝ)^2) := by
      refine Finset.sum_le_sum fun j hj => ?_
      simp only [Finset.mem_Ioo] at hj
      exact kernel_bound K q j (by omega) (by omega)
    _ = (q:ℝ)^2 / 4 * ((∑ j ∈ Finset.Ioo B (q-B), 1 / (j:ℝ)^2) +
        (∑ j ∈ Finset.Ioo B (q-B), 1 / (j:ℝ)^2)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hrev]
    _ ≤ (q:ℝ)^2 / 4 * ((B:ℝ)⁻¹ + (B:ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add (inv_sq_range_bound B q hB)
        (inv_sq_range_bound B q hB)) (by positivity)
    _ = _ := by ring

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SharpConvolution -/
noncomputable section
open Finset
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

def discrepancy (s : Finset ℕ) (t : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, saw (t i + x)

def lowSum (s : Finset ℕ) (t : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 K, 1 / (n:ℝ) * ‖∑ i ∈ s, e (n * t i)‖

def bound (s : Finset ℕ) (t : ℕ → ℝ) (K : ℕ) : ℝ :=
  s.card / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2) + 1 / Real.pi * lowSum s t K

def convolvedSum (s : Finset ℕ) (t : ℕ → ℝ) (K q : ℕ) (y : ℝ) (n : ℕ) : ℂ :=
  ∑ ji ∈ (range q) ×ˢ s, (kernel K q ji.1 : ℂ) * e (n * (t ji.2 + (y + grid q ji.1)))

theorem convolvedSum_eq (s : Finset ℕ) (t : ℕ → ℝ) (K q : ℕ) (y : ℝ) (n : ℕ) :
    convolvedSum s t K q y n =
      (∑ j ∈ range q, (kernel K q j : ℂ) * ph q n j) *
        e (n * y) * ∑ i ∈ s, e (n * t i) := by
  unfold convolvedSum
  rw [Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [mul_add,e_add,ph]
  ring

theorem convolvedSum_norm (s : Finset ℕ) (t : ℕ → ℝ) {K q : ℕ} (hKq : K ≤ q)
    (y : ℝ) (n : ℕ) :
    ‖convolvedSum s t K q y n‖ ≤ (K:ℝ)*q * ‖∑ i ∈ s, e (n * t i)‖ := by
  rw [convolvedSum_eq, norm_mul, norm_mul, norm_e, mul_one]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  rw [← kernel_mass hKq]
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg K q j),
    ph,norm_e,mul_one]

theorem convolution_le (s : Finset ℕ) (t : ℕ → ℝ) {K q : ℕ}
    (hK : 2 ≤ K) (hKq : K + K^2 ≤ q) (y : ℝ) :
    |∑ j ∈ range q, kernel K q j * discrepancy s t (y + grid q j)| ≤
      (K:ℝ) * q * bound s t K := by
  have hm := kernel_mass (K:=K) (q:=q) (by omega)
  have hraw := weighted_saw ((range q) ×ˢ s) (fun ji => kernel K q ji.1)
    (fun ji => t ji.2 + (y + grid q ji.1)) (fun ji => kernel_nonneg K q ji.1) hK
  have hw : ∑ ji ∈ (range q) ×ˢ s, kernel K q ji.1 = (s.card:ℝ) * ((K:ℝ)*q) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hm]
  have hd : ∑ ji ∈ (range q) ×ˢ s,
      kernel K q ji.1 * saw (t ji.2 + (y + grid q ji.1)) =
      ∑ j ∈ range q, kernel K q j * discrepancy s t (y + grid q j) := by
    rw [Finset.sum_product]
    simp only [discrepancy,Finset.mul_sum]
  rw [hd, hw] at hraw
  have hcrop : (∑ n ∈ Icc 1 (K^2), 1 / (n:ℝ) * ‖convolvedSum s t K q y n‖) =
      ∑ n ∈ Icc 1 K, 1 / (n:ℝ) * ‖convolvedSum s t K q y n‖ := by
    symm
    apply Finset.sum_subset
    · exact Finset.Icc_subset_Icc le_rfl (by nlinarith)
    · intro n hn hn'
      simp only [Finset.mem_Icc] at hn hn'
      rw [convolvedSum_eq, kernel_high (by omega) (by omega), zero_mul,zero_mul,norm_zero,mul_zero]
  have hlow : (∑ n ∈ Icc 1 (K^2), 1 / (n:ℝ) * ‖convolvedSum s t K q y n‖) ≤
      (K:ℝ) * q * lowSum s t K := by
    rw [hcrop, lowSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [mul_left_comm ((K:ℝ) * q)]
    exact mul_le_mul_of_nonneg_left (convolvedSum_norm s t (by omega) y n) (by positivity)
  refine hraw.trans ?_
  calc
    _ ≤ (s.card:ℝ) * ((K:ℝ)*q) / K * (1 / Real.pi ^ 2 + 1 / 2) +
        (1 / Real.pi) * ((K:ℝ) * q * lowSum s t K) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hlow (by positivity))
    _ = (K:ℝ)*q*bound s t K := by unfold bound; ring

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SharpDiscrepancy -/
noncomputable section
open Finset
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

theorem discrepancy_agrowth (s : Finset ℕ) (t : ℕ → ℝ) {x y : ℝ} (hxy : x ≤ y) :
    discrepancy s t y - discrepancy s t x ≤ (s.card:ℝ) * (y-x) := by
  unfold discrepancy
  rw [← sum_sub_distrib]
  trans ∑ _i ∈ s, (y - x)
  · refine Finset.sum_le_sum fun i _ => ?_
    have hh : (⌊t i+x⌋:ℝ) ≤ ⌊t i+y⌋ :=
      by exact_mod_cast Int.floor_mono (add_le_add_right hxy (t i))
    unfold saw Int.fract
    linarith
  · rw [Finset.sum_const,nsmul_eq_mul]

theorem discrepancy_periodic (s : Finset ℕ) (t : ℕ → ℝ) (y : ℝ) :
    discrepancy s t (y-1) = discrepancy s t y := by
  unfold discrepancy
  apply Finset.sum_congr rfl
  intro i hi
  simp only [saw,← add_sub_assoc,Int.fract_sub_one]

theorem discrepancy_bdd (s : Finset ℕ) (t : ℕ → ℝ) :
    BddAbove (Set.range (fun x => |discrepancy s t x|)) := by
  refine ⟨(s.card:ℝ)*(1/2), ?_⟩
  rintro _ ⟨x,rfl⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  trans ∑ _i ∈ s, (1 / 2:ℝ)
  · exact Finset.sum_le_sum fun i _ => abs_saw_le _
  · simp [nsmul_eq_mul]

theorem near_step (s : Finset ℕ) (t : ℕ → ℝ) (x : ℝ) {q B j : ℕ}
    (hq : 0 < q) (hj : j < q) (hnear : j ∉ Finset.Ioo B (q-B)) :
    discrepancy s t x - discrepancy s t (x - grid q B + grid q j) ≤
      (s.card:ℝ) * (2 * grid q B) ∧
    discrepancy s t (x + grid q B + grid q j) - discrepancy s t x ≤
      (s.card:ℝ) * (2 * grid q B) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have aux (z : ℝ) (hlo : -grid q B ≤ z) (hhi : z ≤ grid q B) :
      discrepancy s t x - discrepancy s t (x - grid q B + z) ≤
        (s.card:ℝ) * (2 * grid q B) ∧
      discrepancy s t (x + grid q B + z) - discrepancy s t x ≤
        (s.card:ℝ) * (2 * grid q B) := by
    constructor
    · refine (discrepancy_agrowth s t (by linarith : x - grid q B + z ≤ x)).trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · refine (discrepancy_agrowth s t (by linarith : x ≤ x + grid q B + z)).trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  simp only [Finset.mem_Ioo] at hnear
  by_cases h : j ≤ B
  · exact aux (grid q j)
      (le_trans (neg_nonpos.mpr (by unfold grid; positivity)) (by unfold grid; positivity))
      (div_le_div_of_nonneg_right (by exact_mod_cast h) hq'.le)
  · have hjlo : q ≤ j + B := by omega
    have hu : grid q j - 1 ≤ grid q B := by
      have hu' : grid q j ≤ 1 := (div_le_one hq').mpr (by exact_mod_cast hj.le)
      have hh : 0 ≤ grid q B := by unfold grid; positivity
      linarith
    have hl : -grid q B ≤ grid q j - 1 := by
      have hh : 1 ≤ grid q j + grid q B := by
        unfold grid
        rw [← add_div,one_le_div hq']
        exact_mod_cast hjlo
      linarith
    have ha := aux (grid q j - 1) hl hu
    simpa only [← add_sub_assoc,discrepancy_periodic] using ha

theorem sum_overshoot {K q B : ℕ} (hB : 1 ≤ B) (hq : 0 < q)
    (hkq : K ≤ q) (hKB : 2*q ≤ K*B)
    (g : ℕ → ℝ) {D R : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hall : ∀ j ∈ range q, g j ≤ 2*D)
    (hnear : ∀ j ∈ range q, j ∉ Finset.Ioo B (q-B) → g j ≤ R) :
    ∑ j ∈ range q, kernel K q j * g j ≤ (K:ℝ) * q * (R + D/2) := by
  let far := Finset.Ioo B (q-B)
  have hfar : far ⊆ range q := by
    intro j hj
    simp only [far,Finset.mem_Ioo] at hj
    exact Finset.mem_range.mpr (by omega)
  have htail : (∑ j ∈ far, kernel K q j) ≤ (K:ℝ)*q/4 := by
    refine (kernel_tail K q B hB).trans ?_
    have hB' : (0:ℝ) < B := by exact_mod_cast hB
    have hKB' : 2*(q:ℝ) ≤ K*(B:ℝ) := by exact_mod_cast hKB
    rw [div_le_iff₀ (by positivity : 0 < 2*(B:ℝ))]
    nlinarith [mul_le_mul_of_nonneg_left hKB' (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  have hcut : (range q).filter (fun j => j ∈ far) = far := by
    ext j
    exact Finset.mem_filter.trans ⟨And.right,fun h => ⟨hfar h,h⟩⟩
  calc
    _ ≤ ∑ j ∈ range q, (kernel K q j * R +
        if j ∈ far then kernel K q j * (2*D) else 0) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hnn := kernel_nonneg K q j
      by_cases hf : j ∈ far
      · rw [ite_eq_left hf]
        exact (mul_le_mul_of_nonneg_left (hall j hj) hnn).trans
          (le_add_of_nonneg_left (mul_nonneg hnn hR))
      · rw [ite_eq_right hf,add_zero]
        exact mul_le_mul_of_nonneg_left (hnear j hj hf) hnn
    _ = (K:ℝ)*q*R + (∑ j ∈ far, kernel K q j) * (2*D) := by
      rw [sum_add_distrib,← Finset.sum_filter,hcut,← Finset.sum_mul,← Finset.sum_mul,
        kernel_mass hkq]
    _ ≤ (K:ℝ)*q*R + ((K:ℝ)*q/4) * (2*D) := add_le_add le_rfl (mul_le_mul_of_nonneg_right htail (by positivity))
    _ = _ := by ring

theorem sharp_saw (s : Finset ℕ) (t : ℕ → ℝ) {K : ℕ} (hK : 2 ≤ K) :
    |∑ i ∈ s, saw (t i)| ≤ 2 * (bound s t K + 4 * ((s.card:ℝ)/K)) := by
  let q := 2*K^2
  let B := 4*K
  let D := sSup (Set.range (fun x => |discrepancy s t x|))
  have hD (x : ℝ) : |discrepancy s t x| ≤ D :=
    le_csSup (discrepancy_bdd s t) ⟨x,rfl⟩
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hq : 0 < q := by dsimp [q]; positivity
  have hkq : K + K^2 ≤ q := by dsimp [q]; nlinarith
  have hKB : 2*q ≤ K*B := by dsimp [q,B]; nlinarith
  have hK' : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hm : 0 < (K:ℝ)*q := by positivity
  have hR : 0 ≤ (s.card:ℝ) * (2 * grid q B) := by unfold grid; positivity
  have hR' : (s.card:ℝ) * (2 * grid q B) = 4*((s.card:ℝ)/K) := by
    dsimp [grid,q,B]
    push_cast
    field_simp
  have hclose : D ≤ bound s t K + 4 * ((s.card:ℝ)/K) + D/2 := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x,rfl⟩
    have h1 := sum_overshoot hB hq (by omega : K ≤ q) hKB
      (fun j => discrepancy s t x - discrepancy s t (x - grid q B + grid q j)) hD0 hR
      (fun j _ => by linarith [(abs_le.mp (hD x)).2,
        (abs_le.mp (hD (x - grid q B + grid q j))).1])
      (fun j hj hn => (near_step s t x hq (Finset.mem_range.mp hj) hn).1)
    have h2 := sum_overshoot hB hq (by omega : K ≤ q) hKB
      (fun j => discrepancy s t (x + grid q B + grid q j) - discrepancy s t x) hD0 hR
      (fun j _ => by linarith [(abs_le.mp (hD x)).1,
        (abs_le.mp (hD (x + grid q B + grid q j))).2])
      (fun j hj hn => (near_step s t x hq (Finset.mem_range.mp hj) hn).2)
    simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,kernel_mass (by omega : K ≤ q),hR'] at h1 h2
    have hu := (abs_le.mp (convolution_le s t hK hkq (x-grid q B))).2
    have hl := (abs_le.mp (convolution_le s t hK hkq (x+grid q B))).1
    apply abs_le.mpr
    constructor
    · apply le_of_mul_le_mul_left _ hm
      linarith only [h2,hl]
    · apply le_of_mul_le_mul_left _ hm
      linarith only [h1,hu]
  have hstart : discrepancy s t 0 = ∑ i ∈ s, saw (t i) := by simp [discrepancy]
  rw [← hstart]
  linarith [hD 0]

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SharpStrip -/
noncomputable section
open Finset
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

def modes (s : Finset ℕ) (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  ‖∑ i ∈ s, e (n * t i)‖

/-- Only a first moment on the central strip, no quadratic-frequency tail. -/
def Strip (s : Finset ℕ) (t : ℕ → ℝ) (T : ℝ) (K : ℕ) (Y : ℝ) : Prop :=
  ∀ H H' : ℕ, 1 ≤ H → H ≤ H' → H' ≤ 2 * H → H' ≤ K → T < H →
    ∑ n ∈ Icc H H', modes s t n ≤ H * Y

theorem lowSum_le_of_strip (s : Finset ℕ) (t : ℕ → ℝ) {T Y D : ℝ} {K : ℕ}
    (hT : 0 ≤ T) (hD : 0 ≤ D) (hY : 0 ≤ Y)
    (hlow : ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ T → modes s t n ≤ D)
    (hstrip : Strip s t T K Y) :
    lowSum s t K ≤ (2 * D + Y) * ((Nat.log 2 K : ℝ) + 1) := by
  let g := fun n : ℕ => (1 / (n:ℝ)) * modes s t n
  have hg (n : ℕ) : 0 ≤ g n := by dsimp [g,modes]; positivity
  let L := min K ⌊T⌋₊
  have hL : L ≤ K := min_le_left _ _
  have hsplit : Icc 1 K = Icc 1 L ∪ Icc (L+1) K := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdis : Disjoint (Icc 1 L) (Icc (L+1) K) := by
    rw [disjoint_left]
    intro n hn hn'
    simp only [Finset.mem_Icc] at hn hn'
    omega
  have hlo : ∑ n ∈ Icc 1 L, g n ≤ 2*D*((Nat.log 2 K : ℝ)+1) := by
    have hdy := sum_nonneg_Icc_le_of_dyadic g hg 1 le_rfl (2*D) (by positivity) L
    refine (hdy ?_).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · intro H H' hH hHH' h2 hHL
      have hH0 : (0:ℝ) < H := by exact_mod_cast hH
      have hh : ((Icc H H').card:ℝ) ≤ 2*(H:ℝ) := by
        exact_mod_cast (show (Icc H H').card ≤ 2*H by rw [Nat.card_Icc]; omega)
      calc
        _ ≤ ∑ _n ∈ Icc H H', (1 / (H:ℝ)) * D := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨hnH,hnH'⟩ := Finset.mem_Icc.mp hn
          have hnT : (n:ℝ) ≤ T := (by exact_mod_cast
            (hnH'.trans (hHL.trans (min_le_right K ⌊T⌋₊))) : (n:ℝ) ≤ (⌊T⌋₊:ℝ)).trans
              (Nat.floor_le hT)
          exact mul_le_mul (one_div_le_one_div_of_le hH0 (by exact_mod_cast hnH))
            (hlow n (by omega) hnT) (norm_nonneg _) (by positivity)
        _ = ((Icc H H').card:ℝ) * (1/(H:ℝ)*D) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ (2*(H:ℝ)) * (1/(H:ℝ)*D) := mul_le_mul_of_nonneg_right hh (by positivity)
        _ = 2 * D := by field_simp
    · exact add_le_add (by exact_mod_cast (Nat.log_mono_right (b:=2) hL)) le_rfl
  have hhi : ∑ n ∈ Icc (L+1) K, g n ≤ Y*((Nat.log 2 K : ℝ)+1) := by
    apply sum_nonneg_Icc_le_of_dyadic g hg (L+1) (by omega) Y hY K
    intro H H' hH hHH' h2 hHK
    have hH1 : 1 ≤ H := by omega
    have hH0 : (0:ℝ) < H := by exact_mod_cast hH1
    have hfloor : ⌊T⌋₊+1 ≤ H := by dsimp [L] at hH; omega
    have hTH := (Nat.lt_floor_add_one T).trans_le
      (by exact_mod_cast hfloor : (⌊T⌋₊:ℝ)+1 ≤ (H:ℝ))
    calc
      _ ≤ ∑ n ∈ Icc H H', 1/(H:ℝ) * modes s t n := by
        refine Finset.sum_le_sum fun n hn => ?_
        exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hH0
          (by exact_mod_cast (Finset.mem_Icc.mp hn).1)) (norm_nonneg _)
      _ = 1/(H:ℝ) * ∑ n ∈ Icc H H', modes s t n := (Finset.mul_sum _ _ _).symm
      _ ≤ 1/(H:ℝ) * (H * Y) := mul_le_mul_of_nonneg_left
        (hstrip H H' hH1 hHH' h2 hHK hTH) (by positivity)
      _ = Y := by field_simp
  change (∑ n ∈ Icc 1 K, g n) ≤ _
  rw [hsplit,Finset.sum_union hdis,add_mul]
  exact add_le_add hlo hhi

def U (N : ℕ) : ℝ := (N:ℝ) ^ ((131:ℝ)/416)
def cut (N a : ℕ) : ℕ := ⌊(a:ℝ) / U N⌋₊

theorem cut_bounds {N a : ℕ} (hN : 2 ≤ N) (haN : a ≤ N) :
    cut N a ≤ N ∧ (a:ℝ) < ((cut N a:ℝ)+1) * U N := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hU : 1 ≤ U N := Real.one_le_rpow hN1 (by norm_num)
  have hU0 : 0 < U N := by linarith
  constructor
  · have hx : (a:ℝ) / U N ≤ (N:ℝ) :=
      (div_le_self (by positivity) hU).trans (by exact_mod_cast haN)
    exact_mod_cast ((Nat.floor_le (by positivity : 0 ≤ (a:ℝ)/U N)).trans hx)
  · exact (div_lt_iff₀ hU0).mp (Nat.lt_floor_add_one _)

theorem saw_le_strip {N a b : ℕ} (hN : 2 ≤ N) (ha : 1 ≤ a) (hb : b ≤ 2*a)
    (haN : a ≤ N) (t : ℕ → ℝ) {T Y D : ℝ} (hT : 0 ≤ T) (hD : 0 ≤ D) (hY : 0 ≤ Y)
    (hlow : ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ T → modes (Icc a b) t n ≤ D)
    (hstrip : Strip (Icc a b) t T (cut N a) Y) :
    |∑ m ∈ Icc a b, saw (t m)| ≤
      48 * U N + 2 / Real.pi * ((2*D + Y) * (2/Real.log 2 * Real.log (N:ℝ))) := by
  obtain ⟨hkN,haU⟩ := cut_bounds hN haN
  have hU : 0 ≤ U N := by unfold U; positivity
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ N by omega))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hk : 2 ≤ cut N a
  · have hk1 : (1:ℝ) ≤ cut N a := by exact_mod_cast (show 1 ≤ cut N a by omega)
    have hk0 : (0:ℝ) < cut N a := by linarith
    have hcard : ((Icc a b).card:ℝ) ≤ 2*(a:ℝ) := by
      exact_mod_cast (show (Icc a b).card ≤ 2*a by rw [Nat.card_Icc]; omega)
    have hdiv : ((Icc a b).card:ℝ) / cut N a ≤ 4 * U N := by
      rw [div_le_iff₀ hk0]
      nlinarith
    have hsum := (lowSum_le_of_strip (Icc a b) t hT hD hY hlow hstrip).trans
      (mul_le_mul_of_nonneg_left (natLog_add_one_le N (cut N a) hN hkN) (by positivity))
    have hconst : 1/Real.pi^2 + 1/2 ≤ 2 := by
      have hh : 1 / Real.pi^2 ≤ 1 := (div_le_one (by positivity)).mpr
        (by nlinarith [Real.two_le_pi])
      linarith
    have hh := mul_le_mul hdiv hconst (by positivity) (by positivity)
    have ht := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1/Real.pi)
    refine (sharp_saw (Icc a b) t hk).trans ?_
    unfold bound
    rw [show (2:ℝ) / Real.pi = 2*(1/Real.pi) by ring]
    linarith only [hh,ht,hdiv]
  · have hh : (cut N a:ℝ) ≤ 1 := by exact_mod_cast (show cut N a ≤ 1 by omega)
    have hterm : 0 ≤ 2/Real.pi * ((2*D+Y)*(2/Real.log 2 * Real.log (N:ℝ))) := by positivity
    refine (abs_sum_saw_Icc_le_of_small t ha hb).trans ?_
    nlinarith

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SharpClosure -/
noncomputable section
open Finset

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

def StripInput (P : ℕ → ℕ → ℝ) (cap : ℕ → ℕ) (α : ℝ) (T : ℕ → ℕ → ℝ) (Λ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ a b : ℕ, 2 ≤ a → a ≤ b → b ≤ 2 * a →
    b ≤ cap N → (N : ℝ) ^ α < (a : ℝ) →
    Strip (Icc a b) (P N) (T N a) (cut N a) (C * huxleyBound Λ N)

def CircleStrip (Λ : ℝ) : Prop :=
  StripInput circlePhase circleCut (601/1248)
    (fun N a => (a:ℝ)^(-2:ℝ) * (N:ℝ)^((235:ℝ)/208)) Λ

def HyperbolaStrip (Λ : ℝ) : Prop :=
  StripInput hyperbolaPhase Nat.sqrt (167/416)
    (fun N a => (a:ℝ) * (N:ℝ)^(-(77:ℝ)/208)) Λ

theorem dyadic_from_strip {P : ℕ → ℕ → ℝ} {cap : ℕ → ℕ} {α : ℝ} {T : ℕ → ℕ → ℝ}
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hα : 0 ≤ α) (hcap : ∀ N, 2 ≤ N → cap N ≤ N)
    (hT : ∀ N a, 2 ≤ N → 2 ≤ a → 0 ≤ T N a)
    (hsmall : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ 2*a →
      b ≤ cap N → (a:ℝ) ≤ (N:ℝ)^α → |∑ m ∈ Icc a b, saw (P N m)| ≤ C * U N)
    (hlow : ∀ N a b : ℕ, 2 ≤ N → 2 ≤ a → a ≤ b → b ≤ 2*a → b ≤ cap N →
      ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ T N a → modes (Icc a b) (P N) n ≤ 5200 * U N)
    (hstrip : StripInput P cap α T Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ 2*a →
      b ≤ cap N → |∑ m ∈ Icc a b, saw (P N m)| ≤ C * huxleyBound (Λ+1) N := by
  obtain ⟨C0,hC0,H0⟩ := hsmall
  obtain ⟨C,hC,H⟩ := hstrip
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := (Real.log 2)^(-(Λ+1))
  let B := (Real.log 2)^(-Λ)
  let C1 := 48*A + 2/Real.pi * ((2*5200*B + C)*(2/Real.log 2))
  refine ⟨max (C0*A) C1, lt_of_lt_of_le (by dsimp [A]; positivity) (le_max_left _ _),
    fun N hN a b ha hab hb2a hb => ?_⟩
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hU : 0 ≤ U N := by unfold U; positivity
  have hUA : U N ≤ A * huxleyBound (Λ+1) N := rpow_131_le_huxleyBound (by linarith) hN
  have hUB : U N ≤ B * huxleyBound Λ N := rpow_131_le_huxleyBound hΛ hN
  have hnn := huxleyBound_nonneg (Λ+1) N
  by_cases hA : (a:ℝ) ≤ (N:ℝ)^α
  · refine (H0 N hN a b ha hab hb2a hb hA).trans ?_
    refine (mul_le_mul_of_nonneg_left hUA hC0.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
  have htop := lt_of_not_ge hA
  have ha2 : 2 ≤ a := by
    have hh : (1:ℝ) < a := lt_of_le_of_lt (Real.one_le_rpow hN1 hα) htop
    exact_mod_cast hh
  have haN := hab.trans (hb.trans (hcap N hN))
  have htop' := H N hN a b ha2 hab hb2a hb htop
  have hbd := saw_le_strip hN ha hb2a haN (P N) (hT N a hN ha2)
    (by positivity : 0 ≤ 5200*U N) (mul_nonneg hC.le (huxleyBound_nonneg Λ N))
    (hlow N a b hN ha2 hab hb2a hb) htop'
  refine hbd.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn))
  have hln : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg hN1
  calc
    _ ≤ 48 * (A * huxleyBound (Λ+1) N) + 2 / Real.pi *
        ((2 * (5200 * (B * huxleyBound Λ N)) + C * huxleyBound Λ N) *
          (2/Real.log 2 * Real.log (N:ℝ))) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hUA (by norm_num))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUB
            (by norm_num)) (by norm_num)) le_rfl) (by positivity)) (by positivity))
    _ = C1 * huxleyBound (Λ+1) N := by
      rw [huxleyBound_add_one _ _ hN]
      dsimp only [C1]
      ring

theorem circle_of_strip {Λ : ℝ} (hΛ : 0 ≤ Λ) (h : CircleStrip Λ) :
    HuxleyCircleDyadic (Λ+1) := by
  refine dyadic_from_strip (P:=circlePhase) (cap:=circleCut) (α:=601/1248)
    (T:=fun N a => (a:ℝ)^(-2:ℝ) * (N:ℝ)^((235:ℝ)/208))
    hΛ (by norm_num) circleCut_le (by intros; positivity)
    abs_circle_sawSum_block_le_of_le_601over1248 ?_ h
  intro N a b hN ha hab hb2a hb n hn hnT
  refine (norm_circle_expSum_le_of_lowFreq hN (by omega) hab hb2a hb hn hnT).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num : (720:ℝ) ≤ 5200) (by positivity)

theorem hyperbola_of_strip {Λ : ℝ} (hΛ : 0 ≤ Λ) (h : HyperbolaStrip Λ) :
    HuxleyHyperbolaDyadic (Λ+1) := by
  refine dyadic_from_strip (P:=hyperbolaPhase) (cap:=Nat.sqrt) (α:=167/416)
    (T:=fun N a => (a:ℝ) * (N:ℝ)^(-(77:ℝ)/208))
    hΛ (by norm_num) (fun N _ => Nat.sqrt_le_self N) (by intros; positivity)
    abs_hyperbola_sawSum_block_le_of_le_167over416 ?_ h
  intro N a b hN ha hab hb2a hb n hn hnT
  exact norm_hyperbola_expSum_le_of_lowFreq hN ha hab hb2a hb hn hnT

/-- Conditional assembly only: both narrow strips are still needed. -/
theorem frozen_of_sharp_strips {Λ₁ Λ₂ : ℝ} (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂)
    (h₁ : CircleStrip Λ₁) (h₂ : HyperbolaStrip Λ₂) :
    (letI := Classical.propDecidable;
∃ γ : ℝ,
  Filter.Tendsto
    (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 2 ≤ N →
        |(Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} : ℝ) -
          Real.pi * (N : ℝ)| ≤
          C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε) ∧
        |(Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ((Nat.divisors n).card : ℝ))) -
          ((N : ℝ) * Real.log (N : ℝ) + (2 * γ - 1) * (N : ℝ))| ≤
          C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε)) :=
  frozen_of_dyadic (circle_of_strip hΛ₁ h₁) (hyperbola_of_strip hΛ₂ h₂)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SignedMoment -/
noncomputable section
open Finset
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

def freq (s : Finset ℕ) (t : ℕ → ℝ) (n : ℕ) : ℂ :=
  ∑ i ∈ s, e (n * t i)

def Prefix (s : Finset ℕ) (t : ℕ → ℝ) (K : ℕ) (Y : ℝ) : Prop :=
  ∀ L : ℕ, 1 ≤ L → L ≤ K → ‖∑ n ∈ Icc 1 L, freq s t n‖ ≤ (L:ℝ) * Y

def packet (L : ℕ) (x : ℝ) : ℂ := ∑ j ∈ range L, e (j*x)

theorem packet_shift (L : ℕ) (x : ℝ) :
    e x * packet L x = ∑ j ∈ Icc 1 L, e (j*x) := by
  rw [packet,mul_sum]
  refine Finset.sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_range] at hi
    exact mem_Icc.mpr (by omega)
  · intro i hi j hj he
    omega
  · intro j hj
    simp only [mem_Icc] at hj
    exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,e_add,mul_comm]

theorem packet_succ (L : ℕ) (x : ℝ) :
    ‖packet (L+1) x‖^2 =
      ‖packet L x‖^2 + 1 + 2*(∑ j ∈ Icc 1 L, e (j*x)).re := by
  have hr : packet (L+1) x = 1 + e x * packet L x := by
    unfold packet
    rw [sum_range_succ',mul_sum]
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,e_add, Nat.cast_zero,zero_mul]
    have he : e 0 = 1 := by simp [e]
    rw [he,add_comm _ (1:ℂ)]
    apply congrArg (fun z:ℂ => 1+z)
    exact sum_congr rfl (fun i hi => mul_comm _ _)
  have add (z : ℂ) : ‖1+z‖^2 = ‖z‖^2 + 1 + 2*z.re := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
    ring
  rw [hr,add,norm_mul,norm_e,one_mul,packet_shift]

theorem energy_le (s : Finset ℕ) (t : ℕ → ℝ) {K L : ℕ} {Y : ℝ}
    (hY : 0 ≤ Y) (hp : Prefix s t K Y) (hL : L ≤ K) :
    ∑ i ∈ s, ‖packet L (t i)‖^2 ≤ (L:ℝ)*s.card + (L:ℝ)^2 * Y := by
  induction L with
  | zero => simp [packet]
  | succ l ih =>
    have hint := ih (by omega)
    have hh : ‖∑ n ∈ Icc 1 l, freq s t n‖ ≤ (l:ℝ)*Y := by
      by_cases hl : l = 0
      · simp [hl]
      · exact hp l (by omega) (by omega)
    have hr := (Complex.re_le_norm _).trans hh
    have hz : ∑ i ∈ s, (∑ j ∈ Icc 1 l, e (j*t i)).re = (∑ j ∈ Icc 1 l, freq s t j).re := by
      unfold freq
      rw [sum_comm, Complex.re_sum]
    simp_rw [packet_succ]
    rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, hz, sum_const, nsmul_eq_mul]
    push_cast
    linarith

theorem phase_lipschitz (x : ℝ) :
    ‖e x - 1‖ ≤ 2 * Real.pi * distToInt x := by
  rw [norm_sub_rev,norm_one_sub_e,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Real.sin_le (mul_nonneg Real.pi_pos.le (distToInt_nonneg _))) (by norm_num)

theorem distNatMul (n : ℕ) (x : ℝ) :
    distToInt (n*x) ≤ n * distToInt x := by
  refine (distToInt_le_abs_sub_int (n*x) ((n:ℤ)*round x)).trans_eq ?_
  push_cast
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  rfl

theorem packet_lower {L : ℕ} {x : ℝ} (h : (L:ℝ)*distToInt x ≤ 1/16) :
    (L:ℝ)/2 ≤ ‖packet L x‖ := by
  have hd : ‖packet L x - (L:ℂ)‖ ≤ (L:ℝ)/2 := by
    have hsub : packet L x - (L:ℂ) = ∑ j ∈ range L, (e (j*x) - 1) := by
      rw [sum_sub_distrib, sum_const,card_range,nsmul_eq_mul,mul_one,packet]
    rw [hsub]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range L, (1/2:ℝ) := by
        refine sum_le_sum fun j hj => ?_
        refine (phase_lipschitz _).trans ?_
        have hd' := (distNatMul j x).trans
          (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (mem_range.mp hj).le : (j:ℝ) ≤ L) (distToInt_nonneg x))
        have ht := mul_le_mul_of_nonneg_left (hd'.trans h)
          (by positivity : 0 ≤ 2 * Real.pi)
        linarith [Real.pi_le_four]
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring
  have hn := norm_sub_le (packet L x) (packet L x - (L:ℂ))
  rw [sub_sub_cancel,Complex.norm_natCast] at hn
  linarith

def near (s : Finset ℕ) (t : ℕ → ℝ) (δ : ℝ) : Finset ℕ :=
  s.filter (fun i => distToInt (t i) ≤ δ)

theorem near_bound_at (s : Finset ℕ) (t : ℕ → ℝ) {K L : ℕ} {Y δ : ℝ}
    (hY : 0 ≤ Y) (hp : Prefix s t K Y) (hL : L ≤ K) (hL0 : 0 < L)
    (hδ : (L:ℝ) * δ ≤ 1/16) :
    ((near s t δ).card:ℝ) ≤ 4 * (s.card/(L:ℝ)) + 4*Y := by
  have hl : (0:ℝ) < L := by positivity
  have he : ((near s t δ).card:ℝ) * ((L:ℝ)/2)^2 ≤
      (L:ℝ)*s.card + (L:ℝ)^2 * Y := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum (g:=fun i => ‖packet L (t i)‖^2) ?_).trans ?_
    · intro i hi
      have hd := (mem_filter.mp hi).2
      exact pow_le_pow_left₀ (by positivity) (packet_lower
        ((mul_le_mul_of_nonneg_left hd hl.le).trans hδ)) 2
    · exact (sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i hi hn => sq_nonneg _)).trans (energy_le s t hY hp hL)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((L:ℝ)/2)^2)
  refine he.trans_eq ?_
  field_simp
  ring

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SignedNear -/
noncomputable section
open Finset
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

theorem near_bound (s : Finset ℕ) (t : ℕ → ℝ) {K : ℕ} {Y δ : ℝ}
    (hK : 1 ≤ K) (hY : 0 ≤ Y) (hp : Prefix s t K Y) (hδ : 0 ≤ δ) :
    ((near s t δ).card:ℝ) ≤ 4 * (s.card/(K:ℝ)) + 4*Y + 128*s.card*δ := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hs : (0:ℝ) ≤ s.card := by positivity
  by_cases hk : (K:ℝ)*δ ≤ 1/16
  · exact (near_bound_at s t hY hp le_rfl hK hk).trans (le_add_of_nonneg_right (by positivity))
  by_cases hd : 1/16 ≤ δ
  · have hle : ((near s t δ).card:ℝ) ≤ s.card :=
      by exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ s))
    have hor : (0:ℝ) ≤ s.card/(K:ℝ) := by positivity
    nlinarith
  have hd0 : 0 < δ := by
    by_contra! hh
    have hx : δ = 0 := by linarith
    rw [hx,mul_zero] at hk
    norm_num at hk
  let r : ℝ := (1/16)/δ
  let L := ⌊r⌋₊
  have hr : 1 ≤ r := (one_le_div hd0).mpr (by linarith)
  have hL0 : 1 ≤ L := Nat.le_floor (by exact_mod_cast hr)
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL0
  have hL : (L:ℝ) ≤ r := Nat.floor_le (by linarith)
  have hLk : L ≤ K := by
    have hrk : r ≤ (K:ℝ) := (div_le_iff₀ hd0).mpr (by linarith)
    exact_mod_cast hL.trans hrk
  have hLδ : (L:ℝ) * δ ≤ 1/16 := (le_div_iff₀ hd0).mp hL
  have hlow : 1/16 ≤ 2 * L * δ := by
    apply (div_le_iff₀ hd0).mp
    have hr' : r < (L:ℝ)+1 := Nat.lt_floor_add_one r
    change r ≤ _
    linarith
  have hh : 4 * (s.card/(L:ℝ)) ≤ 128*s.card*δ := by
    rw [← mul_div_assoc,div_le_iff₀ (by linarith : (0:ℝ) < L)]
    linarith [mul_le_mul_of_nonneg_left hlow hs]
  have hor : (0:ℝ) ≤ s.card/(K:ℝ) := by positivity
  refine (near_bound_at s t hY hp hLk hL0 hLδ).trans ?_
  linarith

theorem saw_edge (x u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1) :
    |saw (x+u) - saw x| ≤ min u (1-u) +
      if distToInt x ≤ min u (1-u) then (1:ℝ) else 0 := by
  have h0 : 0 ≤ min u (1-u) := le_min hu (by linarith)
  by_cases hn : distToInt x ≤ min u (1-u)
  · rw [ite_eq_left hn]
    refine (abs_sub _ _).trans ?_
    linarith [abs_saw_le (x+u), abs_saw_le x]
  rw [ite_eq_right hn, add_zero]
  have ha : distToInt x ≤ Int.fract x := by
    have hh := distToInt_le_abs_sub_int x ⌊x⌋
    rwa [← Int.fract, abs_of_nonneg (Int.fract_nonneg _)] at hh
  have hb : distToInt x ≤ 1 - Int.fract x := by
    refine (distToInt_le_abs_sub_int x (⌊x⌋+1)).trans_eq ?_
    rw [show x - ((⌊x⌋ + 1 : ℤ):ℝ) = -(1 - Int.fract x) by
          unfold Int.fract; push_cast; ring,
      abs_neg, abs_of_nonneg (by linarith [Int.fract_lt_one x])]
  have hu' : Int.fract u = u := Int.fract_eq_self.mpr ⟨hu,hu1⟩
  unfold saw
  rcases Int.fract_add_eq_or x u with he|he <;> rw [hu'] at he
  · have hlt := Int.fract_lt_one (x+u)
    rw [he] at hlt ⊢
    rcases le_total u (1-u) with hh|hh
    · rw [min_eq_left hh,abs_le]
      constructor <;> linarith
    · rw [min_eq_right hh] at hn
      linarith
  · have hnonneg := Int.fract_nonneg (x+u)
    rw [he] at hnonneg ⊢
    rcases le_total u (1-u) with hh|hh
    · rw [min_eq_left hh] at hn
      linarith
    · rw [min_eq_right hh, abs_le]
      constructor <;> linarith

theorem discrep_edge (s : Finset ℕ) (t : ℕ → ℝ) {K : ℕ} {Y : ℝ}
    (hK : 1 ≤ K) (hY : 0 ≤ Y) (hp : Prefix s t K Y) (u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1) :
    |discrepancy s t u - discrepancy s t 0| ≤
      4 * (s.card/(K:ℝ)) + 4 * Y + 129*s.card * min u (1-u) := by
  let δ := min u (1-u)
  have hδ : 0 ≤ δ := le_min hu (by linarith)
  unfold discrepancy
  simp only [add_zero,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun i _ => saw_edge (t i) u hu hu1)).trans ?_
  rw [sum_add_distrib,← Finset.sum_filter, sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  change (s.card:ℝ) * δ + (near s t δ).card ≤ _ + _ * δ
  linarith [near_bound s t hK hY hp hδ]

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SignedKernel -/
noncomputable section
open Finset
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

def offset (q j : ℕ) : ℝ := min (grid q j) (1-grid q j)

theorem kernel_offset (K q j : ℕ) (hj : 0 < j) (hjq : j < q) :
    kernel K q j * offset q j ≤ (q:ℝ) / 4 *
      (1 / (j:ℝ) + 1 / ((q-j:ℕ):ℝ)) := by
  have hq : (0:ℝ) < q := by exact_mod_cast (hj.trans hjq)
  have hj0 : (0:ℝ) < j := by positivity
  have hd : (0:ℝ) < ((q-j:ℕ):ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hjq)
  have h1 : offset q j = min (grid q j) (((q-j:ℕ):ℝ)/q) := by
    unfold offset grid
    rw [Nat.cast_sub hjq.le,sub_div,div_self hq.ne']
  have h0 : 0 ≤ offset q j := by rw [h1]; unfold grid; positivity
  have hh := mul_le_mul_of_nonneg_right (kernel_bound K q j hj hjq) h0
  refine hh.trans ?_
  rw [mul_assoc,add_mul,h1]
  trans (q:ℝ)^2 / 4 * ((1 / (j:ℝ)^2) * (j/q:ℝ) +
          (1 / ((q-j:ℕ):ℝ)^2) * (((q-j:ℕ):ℝ)/q))
  · exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))) (by positivity)
  · apply le_of_eq
    field_simp

theorem kernel_first_moment (K q : ℕ) (hq : 1 ≤ q) :
    ∑ j ∈ range q, kernel K q j * offset q j ≤
      (q:ℝ)/2 * (1 + Real.log q) := by
  have hsplit : range q = insert 0 (Ioo 0 q) := by
    ext j
    simp only [mem_range,mem_insert,mem_Ioo]
    omega
  have hrev : (∑ j ∈ Ioo 0 q, 1 / ((q-j:ℕ):ℝ)) = ∑ j ∈ Ioo 0 q, 1 / (j:ℝ) := by
    refine Finset.sum_bij (fun j _ => q-j) ?_ ?_ ?_ (by intros; rfl)
    · intro j hj
      simp only [Finset.mem_Ioo] at hj ⊢
      omega
    · intro i hi j hj h
      simp only [Finset.mem_Ioo] at hi hj
      omega
    · intro j hj
      simp only [Finset.mem_Ioo] at hj
      exact ⟨q-j,Finset.mem_Ioo.mpr (by omega),by omega⟩
  have hlog : (∑ j ∈ Ioo 0 q, 1 / (j:ℝ)) ≤ 1 + Real.log q := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)).trans (sum_Icc_inv_le q hq)
    intro i hi
    simp only [mem_Ioo,mem_Icc] at hi ⊢
    omega
  have h0 : offset q 0 = 0 := by simp [offset,grid]
  rw [hsplit,sum_insert (by simp),h0,mul_zero,zero_add]
  refine (sum_le_sum (fun j hj => kernel_offset K q j (mem_Ioo.mp hj).1
    (mem_Ioo.mp hj).2)).trans ?_
  rw [← Finset.mul_sum,sum_add_distrib,hrev]
  nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg q : (0:ℝ) ≤ q)]

theorem kernel_discrepancy (s : Finset ℕ) (t : ℕ → ℝ) {K q : ℕ} {Y : ℝ}
    (hK : 1 ≤ K) (hKq : K ≤ q) (hY : 0 ≤ Y) (hp : Prefix s t K Y) :
    |(K:ℝ)*q * discrepancy s t 0 - ∑ j ∈ range q, kernel K q j * discrepancy s t (grid q j)| ≤
      (K:ℝ)*q * (4 * (s.card/(K:ℝ)) + 4 * Y) +
      129 * s.card * ((q:ℝ)/2 * (1 + Real.log q)) := by
  have hq : (0:ℝ) < q := by exact_mod_cast hK.trans hKq
  rw [← kernel_mass hKq, Finset.sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range q, (kernel K q j * (4 * (s.card/(K:ℝ)) + 4 * Y) +
          (129*s.card) * (kernel K q j * offset q j)) := by
      refine sum_le_sum fun j hj => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (kernel_nonneg K q j),abs_sub_comm]
      have hu : (0:ℝ) ≤ grid q j := by unfold grid;positivity
      have hu1 : grid q j < 1 := (div_lt_one hq).mpr (by exact_mod_cast (mem_range.mp hj))
      refine (mul_le_mul_of_nonneg_left (discrep_edge s t hK hY hp (grid q j) hu hu1)
        (kernel_nonneg K q j)).trans_eq ?_
      unfold offset
      ring
    _ ≤ _ := by
      rw [sum_add_distrib,← Finset.sum_mul, ← Finset.mul_sum]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (kernel_first_moment K q (hK.trans hKq)) (by positivity))

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SignedAbel -/
noncomputable section
open Finset
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

def weight (K n : ℕ) : ℝ := ((K:ℝ) - n) / (n:ℝ)^2
def multiplier (K : ℕ) (h : ℝ) (n : ℕ) : ℂ :=
  (weight K n : ℂ) * (e ((n:ℝ)*h) - 1)

theorem phase_eight (t : ℝ) : ‖e t - 1‖ ≤ 8 * |t| := by
  refine (phase_lipschitz t).trans ?_
  have h := distToInt_le_abs_sub_int t 0
  simp only [Int.cast_zero,sub_zero] at h
  exact mul_le_mul (by linarith [Real.pi_le_four]) h (distToInt_nonneg _) (by norm_num)

theorem weight_variation (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ((y-x)/x^2 - (y-(x+1))/(x+1)^2) * (8*x/y) +
       (y-(x+1))/(x+1)^2 * (8/y) ≤ 32/x^2 := by
  field_simp
  nlinarith [show 0 ≤ y*x^2 by positivity, show 0 ≤ y*x by positivity,
    show 0 ≤ x^3 by positivity]

theorem multiplier_diff {K n : ℕ} {h : ℝ} (hn : 1 ≤ n) (hnK : n < K)
    (hh : |h| = 1/(K:ℝ)) :
    ‖multiplier K h (n+1) - multiplier K h n‖ ≤ 32 / (n:ℝ)^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hn1 : (n:ℝ)+1 ≤ K := by exact_mod_cast hnK
  have h0 : 0 ≤ weight K (n+1) := by
    rw [weight,Nat.cast_succ]
    exact div_nonneg (by linarith) (by positivity)
  have h1 : weight K (n+1) ≤ weight K n := by
    rw [weight,weight,Nat.cast_succ]
    exact div_le_div₀ (by linarith) (by linarith) (by positivity) (by nlinarith)
  have he : ‖e ((n:ℝ)*h) - 1‖ ≤ 8*(n:ℝ)/K := by
    refine (phase_eight _).trans_eq ?_
    rw [abs_mul,abs_of_pos hn',hh]
    ring
  have hstep : ‖e (((n+1:ℕ):ℝ)*h) - e ((n:ℝ)*h)‖ ≤ 8/(K:ℝ) := by
    rw [Nat.cast_succ,add_mul,one_mul,e_add,← mul_sub_one,norm_mul,norm_e,one_mul]
    refine (phase_eight h).trans_eq ?_
    rw [hh]
    ring
  have hdiff :
      multiplier K h (n+1) - multiplier K h n =
      (↑(weight K n - weight K (n+1)):ℂ) * (1 - e ((n:ℝ)*h)) +
      (weight K (n+1):ℂ) * (e (((n+1:ℕ):ℝ)*h) - e ((n:ℝ)*h)) := by
    rw [multiplier,multiplier,Complex.ofReal_sub]
    ring
  rw [hdiff]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg h0,
    norm_sub_rev (1:ℂ)]
  refine (add_le_add (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h1))
    (mul_le_mul_of_nonneg_left hstep h0)).trans ?_
  simp only [weight,Nat.cast_succ]
  exact weight_variation _ _ hn' hk

theorem sum_abel (w g : ℕ → ℂ) {L : ℕ} (hL : 1 ≤ L) :
    ∑ n ∈ Icc 1 L, w n * g n =
      w L * (∑ i ∈ Icc 1 L, g i) -
        ∑ n ∈ Icc 1 (L-1), (w (n+1)-w n) * (∑ i ∈ Icc 1 n, g i) := by
  induction L, hL using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ l+1),ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ l+1),Nat.add_sub_cancel]
    have hlast (F : ℕ → ℂ) : ∑ n ∈ Icc 1 l, F n =
        (∑ n ∈ Icc 1 (l-1), F n) + F l := by
      simpa only [Nat.sub_add_cancel hl] using Finset.sum_Icc_succ_top (f:=F) (by omega : 1 ≤ l-1+1)
    rw [hlast (fun n => (w (n+1)-w n) * (∑ i ∈ Icc 1 n, g i))]
    ring

theorem multiplier_sum (s : Finset ℕ) (t : ℕ → ℝ) {K : ℕ} {Y h : ℝ}
    (hK : 2 ≤ K) (hY : 0 ≤ Y) (hp : Prefix s t K Y) (hh : |h| = 1/(K:ℝ)) :
    ‖∑ n ∈ Icc 1 K, multiplier K h n * freq s t n‖ ≤ 32 * Y * (1 + Real.log K) := by
  have h0 : multiplier K h K = 0 := by simp [multiplier,weight]
  rw [sum_abel _ _ (by omega),h0, zero_mul, zero_sub,norm_neg]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Icc 1 (K-1), 32 * Y * (1/(n:ℝ)) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn1,hnk⟩ := mem_Icc.mp hn
      have hn' : (0:ℝ) < n := by exact_mod_cast hn1
      rw [norm_mul]
      refine (mul_le_mul (multiplier_diff hn1 (by omega : n < K) hh)
        (hp n hn1 (by omega)) (norm_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    _ ≤ ∑ n ∈ Icc 1 K, 32 * Y * (1/(n:ℝ)) := by
      exact sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (by omega))
        (by intros; positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_Icc_inv_le K (by omega)) (by positivity)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SignedProjection -/
noncomputable section
open Finset
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums
open Sierpinski1906GaussCircleOneThirdBoundAux.AnalyticTools.Summation

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

theorem kernel_fourier_low {K q n : ℕ} (hq : K+n ≤ q) (hn : n ≤ K) :
    (∑ j ∈ range q, (kernel K q j : ℂ) * ph q n j) =
      ((K:ℂ)-n)*q := by
  rw [kernel_fourier hq]
  simp_rw [Finset.sum_ite_eq]
  rw [← Finset.sum_filter]
  have hfilter : (range K).filter (fun i => i+n ∈ range K) = range (K-n) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [hfilter,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hn]

def projection {ι : Type*} (s : Finset ι) (w t : ι → ℝ) (H : ℕ) (h : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 H, ((e (n*h)-1) * ∑ i ∈ s, (w i:ℂ) * e (n * t i)) / (↑((n:ℝ)^2):ℂ)

theorem projection_bernoulli {ι : Type*} (s : Finset ι) (w t : ι → ℝ) (H : ℕ) (h : ℝ) :
    (∑ i ∈ s, w i * (bernoulliKernelFourierSum H (t i + h) -
        bernoulliKernelFourierSum H (t i))) =
      (projection s w t H h).re / (2 * Real.pi ^ 2) := by
  have hre (u : ℝ) : (e u).re = Real.cos (2 * Real.pi * u) := by
    unfold e
    rw [← Complex.exp_ofReal_mul_I_re]
    push_cast
    rfl
  have hcos (n : ℕ) :
      ∑ i ∈ s, w i * (Real.cos (2 * Real.pi * n * (t i + h)) - Real.cos (2 * Real.pi * n * t i)) =
        ((e (n * h) - 1) * ∑ i ∈ s, (w i : ℂ) * e (n * t i)).re := by
    rw [Finset.mul_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm (e _ - 1), Complex.re_ofReal_mul, sub_mul, one_mul,
      Complex.sub_re, ← e_add, hre, hre]
    rw [show 2 * Real.pi * n * (t i + h) = 2 * Real.pi * (n * h + n * t i) by ring,
      mul_assoc (2 * Real.pi) (n : ℝ) (t i)]
  simp only [bernoulliKernelFourierSum, ← sub_div, ← Finset.sum_sub_distrib,
    ← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm, projection, Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [← Finset.sum_div,hcos,Complex.div_ofReal_re]

theorem projection_saw {ι : Type*} (s : Finset ι) (w t : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {H : ℕ} (hH : 1 ≤ H) {h : ℝ} (hh : 0 < h) (h1 : h < 1)
    {Z : ℝ} (hproj : ∀ x : ℝ, |x| = h → ‖projection s w t H x‖ ≤ Z) :
    h * |∑ i ∈ s, w i * saw (t i)| ≤
      (∑ i ∈ s, w i) * ((H : ℝ)⁻¹ / Real.pi ^ 2 + h ^ 2 / 2) + Z / (2 * Real.pi ^ 2) := by
  let T := bernoulliKernelFourierSum H
  let R := (H : ℝ)⁻¹ / Real.pi ^ 2 + h ^ 2 / 2
  have hup := sum_le_sum (s := s) (fun i _ =>
    show h * (w i * saw (t i)) ≤ -(w i * (T (t i - h) - T (t i))) + w i * R by
      have hraw := mul_le_mul_of_nonneg_left (sawtooth_fourier_enclosure (t i) hH hh h1).2 (hw i)
      dsimp only [T, R, saw, sawtooth] at *
      linarith only [hraw])
  have hlo := sum_le_sum (s := s) (fun i _ =>
    show w i * (T (t i + h) - T (t i)) - w i * R ≤ h * (w i * saw (t i)) by
      have hraw := mul_le_mul_of_nonneg_left (sawtooth_fourier_enclosure (t i) hH hh h1).1 (hw i)
      dsimp only [T, R, saw, sawtooth] at *
      linarith only [hraw])
  rw [← mul_sum, sum_add_distrib, sum_neg_distrib, ← Finset.sum_mul] at hup
  rw [← mul_sum, sum_sub_distrib, ← Finset.sum_mul] at hlo
  have hproj' (x : ℝ) (hx : |x| = h) :
      -(Z / (2 * Real.pi ^ 2)) ≤
        ∑ i ∈ s, w i * (bernoulliKernelFourierSum H (t i + x) - bernoulliKernelFourierSum H (t i)) := by
    rw [projection_bernoulli,← neg_div]
    exact div_le_div_of_nonneg_right
      (abs_le.mp ((Complex.abs_re_le_norm _).trans (hproj x hx))).1 (by positivity)
  have hpos := hproj' h (abs_of_pos hh)
  have hneg := hproj' (-h) (by rw [abs_neg, abs_of_pos hh])
  simp only [← sub_eq_add_neg] at hneg
  dsimp only [T, R] at hup hlo
  rw [← abs_of_pos hh, ← abs_mul, abs_of_pos hh, abs_le]
  constructor <;> linarith only [hup, hlo, hpos, hneg]

theorem projection_kernel (s : Finset ℕ) (t : ℕ → ℝ) {K q : ℕ}
    (hK : 2 ≤ K) (hKq : K + K^2 ≤ q) (h : ℝ) :
    projection ((range q) ×ˢ s) (fun ji => kernel K q ji.1)
      (fun ji => t ji.2 + (0 + grid q ji.1)) (K^2) h =
    (q:ℂ) * ∑ n ∈ Icc 1 K, multiplier K h n * freq s t n := by
  change (∑ n ∈ Icc 1 (K^2), ((e (n*h)-1) * convolvedSum s t K q 0 n) /
    (↑((n:ℝ)^2):ℂ)) = _
  trans ∑ n ∈ Icc 1 K, ((e (n*h)-1) * convolvedSum s t K q 0 n) / (↑((n:ℝ)^2):ℂ)
  · symm
    apply Finset.sum_subset
    · exact Finset.Icc_subset_Icc le_rfl (by nlinarith)
    · intro n hn hn'
      simp only [mem_Icc] at hn hn'
      rw [convolvedSum_eq, kernel_high (by omega) (by omega), zero_mul,zero_mul,mul_zero,zero_div]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnK := (mem_Icc.mp hn).2
    rw [convolvedSum_eq,kernel_fourier_low (by nlinarith) hnK,mul_zero,
      show e 0 = 1 by simp [e],mul_one,multiplier,weight,freq]
    push_cast
    ring

theorem signed_convolution (s : Finset ℕ) (t : ℕ → ℝ) {K q : ℕ} {Y : ℝ}
    (hK : 2 ≤ K) (hKq : K + K^2 ≤ q) (hY : 0 ≤ Y) (hp : Prefix s t K Y) :
    |∑ j ∈ range q, kernel K q j * discrepancy s t (grid q j)| ≤
      (K:ℝ) * q * (s.card / (K:ℝ) * (1 / Real.pi ^ 2 + 1 / 2) +
        32 * Y * (1 + Real.log K) / (2 * Real.pi ^ 2)) := by
  have hK' : (1:ℝ) < K := by exact_mod_cast hK
  have hK0 : (0:ℝ) < K := by linarith
  have hm := kernel_mass (K:=K) (q:=q) (by omega)
  have hraw := projection_saw ((range q) ×ˢ s) (fun ji => kernel K q ji.1)
    (fun ji => t ji.2 + (0 + grid q ji.1)) (fun ji => kernel_nonneg K q ji.1)
    (H:=K^2) (by nlinarith) (one_div_pos.mpr hK0) ((div_lt_one hK0).mpr hK')
    (Z:=(q:ℝ) * (32 * Y * (1 + Real.log K)))
    (fun h hh => by
      rw [projection_kernel s t hK hKq, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (multiplier_sum s t hK hY hp hh) (Nat.cast_nonneg _))
  have hw : ∑ ji ∈ (range q) ×ˢ s, kernel K q ji.1 = (s.card:ℝ) * ((K:ℝ)*q) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hm]
  have hd : ∑ ji ∈ (range q) ×ˢ s,
      kernel K q ji.1 * saw (t ji.2 + (0 + grid q ji.1)) =
      ∑ j ∈ range q, kernel K q j * discrepancy s t (grid q j) := by
    rw [Finset.sum_product]
    simp only [discrepancy,Finset.mul_sum,zero_add]
  rw [hd,hw,one_div,inv_mul_le_iff₀ hK0] at hraw
  refine hraw.trans_eq ?_
  push_cast
  field_simp
  <;> ring

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SignedSaw -/
noncomputable section
open Finset
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

theorem signed_saw (s : Finset ℕ) (t : ℕ → ℝ) {K : ℕ} {Y : ℝ}
    (hK : 2 ≤ K) (hY : 0 ≤ Y) (hp : Prefix s t K Y) :
    |∑ i ∈ s, saw (t i)| ≤
      (200 * (s.card / (K:ℝ)) + 36 * Y) * (1 + Real.log K) := by
  let q := 2*K^2
  have hq : K + K^2 ≤ q := by dsimp [q];nlinarith
  have h2 : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hK' : (0:ℝ) < K := by linarith
  have hq' : (0:ℝ) < q := by dsimp [q];positivity
  have hm : 0 < (K:ℝ)*q := by positivity
  have he := kernel_discrepancy s t (by omega : 1 ≤ K) (by omega : K ≤ q) hY hp
  have ha := signed_convolution s t hK hq hY hp
  have hz : discrepancy s t 0 = ∑ i ∈ s, saw (t i) := by simp [discrepancy]
  let Z := ∑ j ∈ range q, kernel K q j * discrepancy s t (grid q j)
  have hsum : (K:ℝ)*q * |∑ i ∈ s, saw (t i)| ≤
      (K:ℝ)*q * (4 * (s.card/(K:ℝ)) + 4 * Y) +
      129 * s.card * ((q:ℝ)/2 * (1 + Real.log q)) +
      (K:ℝ) * q * (s.card / (K:ℝ) * (1 / Real.pi ^ 2 + 1 / 2) +
        32 * Y * (1 + Real.log K) / (2 * Real.pi ^ 2)) := by
    rw [← hz, ← abs_of_pos hm, ← abs_mul, abs_of_pos hm]
    refine le_trans ?_ (add_le_add he ha)
    simpa only [sub_add_cancel] using abs_add_le ((K:ℝ)*q * discrepancy s t 0 - Z) Z
  have hlog : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have hqlog : 1+Real.log q ≤ 3*(1+Real.log K) := by
    dsimp [q]
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat]
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) h2]
  have hconst : 1/Real.pi^2 + 1/2 ≤ 2 := by
    have hh : 1 / Real.pi^2 ≤ 1 := (div_le_one (by positivity)).mpr
      (by nlinarith [Real.two_le_pi])
    linarith
  have hfrac : 32 * Y * (1 + Real.log K) / (2 * Real.pi ^ 2) ≤ 32 * Y * (1+Real.log K) :=
    div_le_self (by positivity) (by nlinarith [Real.two_le_pi])
  let M := s.card / (K:ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have htail : 129 * s.card * ((q:ℝ) / 2 * (1 + Real.log q)) =
      (K:ℝ) * q * (129/2*M*(1+Real.log q)) := by
    unfold M
    field_simp
  rw [htail,← mul_add,← mul_add] at hsum
  refine (le_of_mul_le_mul_left hsum hm).trans ?_
  change 4*M + 4*Y + 129/2*M*(1 + Real.log q) +
    (M * (1/Real.pi^2 + 1/2) + 32*Y*(1+Real.log K)/(2*Real.pi^2)) ≤
    (200*M + 36*Y)*(1+Real.log K)
  have htail' := mul_le_mul_of_nonneg_left hqlog (by positivity : 0 ≤ 129/2*M)
  have hcon := mul_le_mul_of_nonneg_left hconst hM
  linarith only [htail',hcon,hfrac,mul_nonneg hM hlog,mul_nonneg hY hlog,hM]

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SignedClosure -/
noncomputable section
open Finset

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

def SignedInput (P : ℕ → ℕ → ℝ) (cap : ℕ → ℕ) (α : ℝ) (T : ℕ → ℕ → ℝ) (Λ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ a b : ℕ, 2 ≤ a → a ≤ b → b ≤ 2 * a →
    b ≤ cap N → (N : ℝ) ^ α < (a : ℝ) →
    ∀ L : ℕ, 1 ≤ L → L ≤ cut N a → T N a < L →
      ‖∑ n ∈ Icc 1 L, freq (Icc a b) (P N) n‖ ≤ (L:ℝ) * (C * huxleyBound Λ N)

def CircleSigned (Λ : ℝ) : Prop :=
  SignedInput circlePhase circleCut (601/1248)
    (fun N a => (a:ℝ)^(-2:ℝ) * (N:ℝ)^((235:ℝ)/208)) Λ

def HyperbolaSigned (Λ : ℝ) : Prop :=
  SignedInput hyperbolaPhase Nat.sqrt (167/416)
    (fun N a => (a:ℝ) * (N:ℝ)^(-(77:ℝ)/208)) Λ

theorem dyadic_from_signed {P : ℕ → ℕ → ℝ} {cap : ℕ → ℕ} {α : ℝ} {T : ℕ → ℕ → ℝ}
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hα : 0 ≤ α) (hcap : ∀ N, 2 ≤ N → cap N ≤ N)
    (hsmall : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ 2*a →
      b ≤ cap N → (a:ℝ) ≤ (N:ℝ)^α → |∑ m ∈ Icc a b, saw (P N m)| ≤ C * U N)
    (hlow : ∀ N a b : ℕ, 2 ≤ N → 2 ≤ a → a ≤ b → b ≤ 2*a → b ≤ cap N →
      ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ T N a → modes (Icc a b) (P N) n ≤ 5200 * U N)
    (hsigned : SignedInput P cap α T Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ 2*a →
      b ≤ cap N → |∑ m ∈ Icc a b, saw (P N m)| ≤ C * huxleyBound (Λ+1) N := by
  obtain ⟨C0,hC0,H0⟩ := hsmall
  obtain ⟨C,hC,H⟩ := hsigned
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := (Real.log 2)^(-(Λ+1))
  let B := (Real.log 2)^(-Λ)
  let C1 := 2*A + (800*B + 36*(5200*B + C))*(1+1/Real.log 2)
  refine ⟨max (C0*A) C1, lt_of_lt_of_le (by dsimp [A]; positivity) (le_max_left _ _),
    fun N hN a b ha hab hb2a hb => ?_⟩
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hU : 0 ≤ U N := by unfold U; positivity
  have hUA : U N ≤ A * huxleyBound (Λ+1) N := rpow_131_le_huxleyBound (by linarith) hN
  have hUB : U N ≤ B * huxleyBound Λ N := rpow_131_le_huxleyBound hΛ hN
  have hnn := huxleyBound_nonneg (Λ+1) N
  by_cases hA : (a:ℝ) ≤ (N:ℝ)^α
  · refine (H0 N hN a b ha hab hb2a hb hA).trans ?_
    refine (mul_le_mul_of_nonneg_left hUA hC0.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
  have htop := lt_of_not_ge hA
  have ha2 : 2 ≤ a := by
    have hh : (1:ℝ) < a := lt_of_le_of_lt (Real.one_le_rpow hN1 hα) htop
    exact_mod_cast hh
  have haN := hab.trans (hb.trans (hcap N hN))
  have htop' := H N hN a b ha2 hab hb2a hb htop
  obtain ⟨hkN,haU⟩ := cut_bounds hN haN
  have hln : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg hN1
  have hnn' := huxleyBound_nonneg Λ N
  have hY : 0 ≤ 5200 * U N + C*huxleyBound Λ N := by positivity
  have hbd : |∑ m ∈ Icc a b, saw (P N m)| ≤
      2*U N + (800*U N + 36*(5200*U N + C*huxleyBound Λ N)) *
        ((1+1/Real.log 2) * Real.log (N:ℝ)) := by
    by_cases hk : 2 ≤ cut N a
    · have hk1 : (1:ℝ) ≤ cut N a := by exact_mod_cast (show 1 ≤ cut N a by omega)
      have hk0 : (0:ℝ) < cut N a := by linarith
      have hcard : ((Icc a b).card:ℝ) ≤ 2*(a:ℝ) := by
        exact_mod_cast (show (Icc a b).card ≤ 2*a by rw [Nat.card_Icc]; omega)
      have hdiv : ((Icc a b).card:ℝ) / cut N a ≤ 4 * U N := by
        rw [div_le_iff₀ hk0]
        nlinarith
      have hp : Prefix (Icc a b) (P N) (cut N a) (5200*U N + C*huxleyBound Λ N) := by
        intro L hL hLk
        by_cases hLT : (L:ℝ) ≤ T N a
        · refine (norm_sum_le _ _).trans ?_
          calc
            _ ≤ ∑ _n ∈ Icc 1 L, 5200 * U N := by
              refine sum_le_sum fun n hn => ?_
              obtain ⟨hn1,hnL⟩ := mem_Icc.mp hn
              exact hlow N a b hN ha2 hab hb2a hb n hn1
                ((by exact_mod_cast hnL : (n:ℝ) ≤ L).trans hLT)
            _ = (L:ℝ) * (5200 * U N) := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc];simp
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
              (by positivity)
        · exact (htop' L hL hLk (lt_of_not_ge hLT)).trans
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
      have hlg : 1 + Real.log (cut N a) ≤ (1 + 1 / Real.log 2) * Real.log (N:ℝ) := by
        have h1 := Real.log_le_log hk0 (by exact_mod_cast hkN : (cut N a:ℝ) ≤ N)
        have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hN : (2:ℝ) ≤ N)
        have h3 := (le_div_iff₀ hl2).mpr (show 1*Real.log 2 ≤ Real.log (N:ℝ) by linarith)
        rw [add_mul,one_mul,one_div,inv_mul_eq_div]
        linarith
      have hlk := Real.log_nonneg hk1
      refine (signed_saw _ _ hk hY hp).trans (le_add_of_nonneg_of_le (by positivity) ?_)
      exact mul_le_mul (add_le_add (by linarith only [hdiv]) le_rfl) hlg
        (by positivity) (by positivity)
    · have hh : (cut N a:ℝ) ≤ 1 := by exact_mod_cast (show cut N a ≤ 1 by omega)
      refine (abs_sum_saw_Icc_le_of_small (P N) ha hb2a).trans
        (le_add_of_le_of_nonneg ?_ (by positivity))
      nlinarith
  refine hbd.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn))
  calc
    _ ≤ 2 * (A * huxleyBound (Λ+1) N) +
        (800*(B * huxleyBound Λ N) + 36*(5200*(B * huxleyBound Λ N) +
          C*huxleyBound Λ N)) * ((1+1/Real.log 2)*Real.log (N:ℝ)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hUA (by norm_num))
        (mul_le_mul_of_nonneg_right (by linarith only [hUB]) (by positivity))
    _ = C1 * huxleyBound (Λ+1) N := by
      rw [huxleyBound_add_one _ _ hN]
      dsimp only [C1]
      ring

theorem circle_of_signed {Λ : ℝ} (hΛ : 0 ≤ Λ) (h : CircleSigned Λ) :
    HuxleyCircleDyadic (Λ+1) := by
  refine dyadic_from_signed (P:=circlePhase) (cap:=circleCut) (α:=601/1248)
    (T:=fun N a => (a:ℝ)^(-2:ℝ) * (N:ℝ)^((235:ℝ)/208))
    hΛ (by norm_num) circleCut_le
    abs_circle_sawSum_block_le_of_le_601over1248 ?_ h
  intro N a b hN ha hab hb2a hb n hn hnT
  refine (norm_circle_expSum_le_of_lowFreq hN (by omega) hab hb2a hb hn hnT).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num : (720:ℝ) ≤ 5200) (by positivity)

theorem hyperbola_of_signed {Λ : ℝ} (hΛ : 0 ≤ Λ) (h : HyperbolaSigned Λ) :
    HuxleyHyperbolaDyadic (Λ+1) := by
  refine dyadic_from_signed (P:=hyperbolaPhase) (cap:=Nat.sqrt) (α:=167/416)
    (T:=fun N a => (a:ℝ) * (N:ℝ)^(-(77:ℝ)/208))
    hΛ (by norm_num) (fun N _ => Nat.sqrt_le_self N)
    abs_hyperbola_sawSum_block_le_of_le_167over416 ?_ h
  intro N a b hN ha hab hb2a hb n hn hnT
  exact norm_hyperbola_expSum_le_of_lowFreq hN ha hab hb2a hb hn hnT

/-- Conditional assembly only: both signed two-dimensional sums are still needed. -/
theorem frozen_of_signed_prefixes {Λ₁ Λ₂ : ℝ} (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂)
    (h₁ : CircleSigned Λ₁) (h₂ : HyperbolaSigned Λ₂) :
    (letI := Classical.propDecidable;
∃ γ : ℝ,
  Filter.Tendsto
    (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 2 ≤ N →
        |(Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} : ℝ) -
          Real.pi * (N : ℝ)| ≤
          C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε) ∧
        |(Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ((Nat.divisors n).card : ℝ))) -
          ((N : ℝ) * Real.log (N : ℝ) + (2 * γ - 1) * (N : ℝ))| ≤
          C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε)) :=
  frozen_of_dyadic (circle_of_signed hΛ₁ h₁) (hyperbola_of_signed hΛ₂ h₂)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
