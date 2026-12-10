import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Progressions
import Mathlib

open Finset Filter Real ArithmeticFunction
open scoped Topology

namespace IwaniecShift

private noncomputable def thetaCoeff (a n : ℕ) : ℝ :=
  if n.Prime ∧ n % 4 = a then Real.log n else 0

private noncomputable def centered (a n : ℕ) : ℝ :=
  thetaCoeff a (n+1) - 1/2

private lemma centered_sum (a n : ℕ) :
    ∑ i ∈ range n, centered a i =
      (∑ p ∈ (Icc 2 n).filter (fun p => p.Prime ∧ p % 4 = a), Real.log p) - n/2 := by
  rw [sum_filter]
  simp only [centered, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [show (n:ℝ) * (1/2) = n/2 by ring]
  congr 1
  have eq := sum_Ico_add' (thetaCoeff a) 0 n 1
  rw [zero_add, Ico_add_one_right_eq_Icc] at eq
  rw [range_eq_Ico, eq]
  cases n with
  | zero => simp
  | succ n =>
    rw [← insert_Icc_add_one_left_eq_Icc (show 1 ≤ n+1 by omega), sum_insert (by simp)]
    simp [thetaCoeff]

private lemma theta_error {a : ℕ} (ha : a = 1 ∨ a = 3) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      |∑ i ∈ range n, centered a i| ≤ B * (n:ℝ)^(3/4:ℝ) := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  have ha4 : a % 4 = a := by rcases ha with rfl | rfl <;> decide
  have hcop : a.Coprime 4 := by rcases ha with rfl | rfl <;> decide
  have hlog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/4)).bound zero_lt_one)
  refine ⟨4*C+2, by positivity, ?_⟩
  filter_upwards [hlog,eventually_ge_atTop (8:ℕ)] with n hn h8
  have hn8 : (8:ℝ) ≤ n := by exact_mod_cast h8
  have hn0 : (0:ℝ) < n := by linarith
  have hl : 1 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).2 (by linarith [Real.exp_one_lt_d9])
  have hlpow : (Real.log n)^2 ≤ (n:ℝ)^(1/4:ℝ) := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log n) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _), one_mul] at hn
    simpa using hn
  have hl8 : Real.log (8*(n:ℝ)) ≤ 2*Real.log n := by
    rw [Real.log_mul (by norm_num) hn0.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<8) hn8]
  have hl8p : 0 ≤ Real.log (8*(n:ℝ)) := Real.log_nonneg (by linarith)
  have hpow : Real.sqrt n * (n:ℝ)^(1/4:ℝ) = (n:ℝ)^(3/4:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]
    norm_num
  rw [centered_sum]
  have hg := h 4 a n (by decide) hcop (by omega)
  rw [show Nat.totient 4 = 2 by decide, ha4] at hg
  norm_num at hg
  have hp := primeCorrection (q := 4) (a := a) (by omega : 1 ≤ n)
  rw [ha4] at hp
  refine (abs_sub_le _ _ _).trans ((add_le_add hp hg).trans ?_)
  have h1 := mul_le_mul_of_nonneg_left ((show Real.log n ≤ (Real.log n)^2 by nlinarith).trans hlpow)
    (show 0 ≤ 2 * Real.sqrt n by positivity)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl8p hl8 2) (show 0 ≤ C * Real.sqrt n by positivity)
  have h3 := mul_le_mul_of_nonneg_left hlpow (show 0 ≤ 4*C*Real.sqrt n by positivity)
  rw [← hpow]
  nlinarith only [h1,h2,h3]


/-- The logarithmic prime sum in either reduced class modulo four has bounded
error after subtracting half the logarithm. -/
theorem mertens_log_mod_four {a : ℕ} (ha : a = 1 ∨ a = 3) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      |(∑ p ∈ (Icc 2 n).filter (fun p => p.Prime ∧ p % 4 = a),
          Real.log p / p) - Real.log n / 2| ≤ K := by
  let A (n : ℕ) := ∑ i ∈ range n, centered a i
  obtain ⟨C,_,hC⟩ := theta_error ha
  have ho : A =O[atTop] (fun n : ℕ => (n:ℝ)^(3/4:ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hC] with n hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), A] using hn
  obtain ⟨B,hB,h⟩ := Asymptotics.bound_of_isBigO_nat_atTop ho
  have hb (n : ℕ) (hn : 0 < n) : |A n| ≤ B*(n:ℝ)^(3/4:ℝ) := by
    have hp := Real.rpow_pos_of_pos (by exact_mod_cast hn : (0:ℝ)<n) (3/4:ℝ)
    simpa only [Real.norm_eq_abs, abs_of_pos hp] using h hp.ne'
  let tail (i : ℕ) : ℝ := ((i:ℝ)+1)^(-(5/4):ℝ)
  have ht : Summable tail := by
    simpa [tail, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : (-(5/4):ℝ) < -1))
  have htpos (i : ℕ) : 0 ≤ tail i := Real.rpow_nonneg (by positivity) _
  have ht0 : 0 ≤ ∑' i, tail i := tsum_nonneg htpos
  refine ⟨B + B * (∑' i, tail i) + 1, by positivity, ?_⟩
  rintro (_|n) hn
  · omega
  let f (i : ℕ) : ℝ := ((i:ℝ)+1)⁻¹
  have hs := sum_range_by_parts (M := ℝ) f (centered a) (n+1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at hs
  change (∑ i ∈ range (n+1), f i * centered a i) =
    f n * A (n+1) - ∑ i ∈ range n, (f (i+1) - f i) * A (i+1) at hs
  have hbound (i : ℕ) : |(f (i+1) - f i) * A (i+1)| ≤ B * tail i := by
    let t : ℝ := i+1
    have ht1 : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) i]
    have ht2 : 0 < t := by linarith
    have hdiff : f (i+1) - f i = -(1/(t*(t+1))) := by
      dsimp [f,t]; push_cast; field_simp; ring
    have hfrac : 1/(t*(t+1)) ≤ 1/(t*t) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have hi : |A (i+1)| ≤ B*t^(3/4:ℝ) := by simpa [t] using hb (i+1) (by omega)
    rw [hdiff, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1/(t*(t+1)))]
    refine (mul_le_mul hfrac hi (abs_nonneg _) (by positivity)).trans_eq ?_
    change 1/(t*t) * (B*t^(3/4:ℝ)) = B*t^(-(5/4):ℝ)
    rw [show 1/(t*t) = t^(-2:ℝ) by rw [Real.rpow_neg ht2.le]; norm_num [sq,one_div]]
    rw [mul_left_comm, ← Real.rpow_add ht2]; norm_num
  have hsum := (Finset.abs_sum_le_sum_abs (fun i => (f (i+1) - f i) * A (i+1)) (range n)).trans (Finset.sum_le_sum fun i _ => hbound i)
  rw [← Finset.mul_sum] at hsum
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_left (ht.sum_le_tsum _ (fun i _ => htpos i)) hB.le)
  have hfirst : |f n * A (n+1)| ≤ B := by
    have hh := hb (n+1) (by omega)
    have hp : (1:ℝ) ≤ n+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hh' : ((n:ℝ)+1)^(3/4:ℝ) ≤ n+1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (3/4:ℝ) ≤ 1)
    simp only [Nat.cast_add, Nat.cast_one] at hh
    rw [abs_mul, abs_of_pos (by dsimp [f]; positivity : 0 < f n)]
    change ((n:ℝ)+1)⁻¹ * _ ≤ B
    rw [inv_mul_le_iff₀ (by positivity)]
    exact (hh.trans (mul_le_mul_of_nonneg_left hh' hB.le)).trans_eq (mul_comm ..)
  have hcenter := (abs_sub _ _).trans (add_le_add hfirst hsum')
  rw [← hs] at hcenter
  have hsplit : (∑ i ∈ range (n+1), f i * centered a i) =
      (∑ p ∈ (Icc 2 (n+1)).filter (fun p => p.Prime ∧ p % 4 = a), Real.log p / p) -
        (harmonic (n+1):ℝ)/2 := by
    simp only [centered, mul_sub, sum_sub_distrib, harmonic, Rat.cast_sum, Rat.cast_inv,
      ← sum_mul, Nat.cast_add_one]
    congr 1
    · rw [range_eq_Ico]
      have he := sum_Ico_add' (fun i : ℕ => (i:ℝ)⁻¹ * thetaCoeff a i) 0 (n+1) 1
      simp only [Nat.cast_add_one,zero_add,Ico_add_one_right_eq_Icc] at he
      rw [show (∑ x ∈ Ico 0 (n+1), f x * thetaCoeff a (x+1)) =
          ∑ i ∈ Icc 1 (n+1), (i:ℝ)⁻¹ * thetaCoeff a i by exact he]
      rw [← insert_Icc_add_one_left_eq_Icc (show 1 ≤ n+1 by omega), sum_insert (by simp), sum_filter]
      simp [thetaCoeff, mul_ite, div_eq_inv_mul]
    · dsimp [f]; push_cast; ring
  rw [hsplit] at hcenter
  have hlow := log_le_harmonic_floor (n+1:ℕ) (Nat.cast_nonneg _)
  rw [Nat.floor_natCast] at hlow
  have hu := harmonic_le_one_add_log (n+1)
  rw [abs_le] at hcenter ⊢
  constructor <;> linarith

end IwaniecShift
