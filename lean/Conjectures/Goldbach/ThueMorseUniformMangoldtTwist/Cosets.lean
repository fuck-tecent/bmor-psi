import Mathlib
import Conjectures.Goldbach.ThueMorseUniformMangoldtTwist.Rates
import Conjectures.Goldbach.ThueMorseUniformMangoldtTwist.Carry

/- Adapted from MauduitRivat2010SumOfDigitsPrimesGelfond in goldbach-proofs,
   Apache-2.0, revision c16c29f20. Uniform linear twist and explicit binary rates. -/
open scoped BigOperators
open Finset
namespace UniformTM
noncomputable section

lemma pot (x : ℝ) :
    s x ^ 2 * (3 + 2 * s (2*x) ^ 2) ≤ 3/4 * (3 + 2*s x ^ 2) := by
  have hx : s (2*x) ^ 2 = 4 * s x ^ 2 * (1 - s x ^ 2) := by
    unfold s
    rw [sq_abs, sq_abs, show Real.pi * (2*x) = 2 * (Real.pi*x) by ring,
      Real.sin_two_mul, ← Real.cos_sq']
    ring
  rw [hx]
  nlinarith only [mul_nonneg (sq_nonneg (s x ^ 2 - 3/4)) (show 0 ≤ 8 * s x ^ 2 + 4 by positivity)]

lemma decay_aux (m : ℕ) (x : ℝ) :
    F m x ^ 2 * 3 ≤ (3/4:ℝ)^m * (3 + 2 * s (x/2^m)^2) := by
  induction m with
  | zero => simp [F,fHatR_zero]; positivity
  | succ m ih =>
    have h := pot (x/2^(m+1))
    rw [show 2 * (x/(2:ℝ)^(m+1)) = x/2^m by rw [pow_succ]; field_simp] at h
    rw [Fs, mul_pow, pow_succ (3/4:ℝ)]
    calc _ = F m x ^ 2 * 3 * s (x/2^(m+1))^2 := by ring
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right ih (sq_nonneg _)).trans ?_
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((mul_comm _ _).le.trans h) (by positivity)

lemma decay (m : ℕ) (x : ℝ) : F m x ^ 2 ≤ 2 * ((2^m:ℕ):ℝ)^(-(2/5:ℝ)) := by
  have h : (3/4:ℝ) ≤ (2:ℝ)^(-(2/5:ℝ)) := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
    rw [← Real.rpow_natCast ((2:ℝ) ^ _) 5, ← Real.rpow_mul (by norm_num),
      show -(2/5:ℝ) * ↑(5:ℕ) = -↑(2:ℕ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hn := pow_le_pow_left₀ (by norm_num) h m
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2:ℝ) m, ← Real.rpow_mul (by norm_num), mul_comm (m:ℝ),
    Real.rpow_mul (by norm_num), Real.rpow_natCast]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2))
  have hs : s (x/2^m)^2 ≤ 1 := by
    unfold s
    rw [sq_abs]
    exact Real.sin_sq_le_one _
  nlinarith only [decay_aux m x, mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (3/4:ℝ)^m),
    show 0 ≤ (3/4:ℝ)^m by positivity]

lemma coset_reindex (u v c : ℕ) (hc : c < 2^u) (g : ℕ → ℝ) :
    ∑ j ∈ (range (2^(u+v))).filter (fun j => j % (2^u) = c), g j =
      ∑ k ∈ range (2^v), g (k * 2^u + c) := by
  rw [sum_filter, pow_add, mul_comm (2^u), sum_range_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single_of_mem c (mem_range.mpr hc)]
  · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc, if_pos rfl]
  · intro b hb hbc
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (mem_range.mp hb), if_neg hbc]

lemma split_term (u v k c : ℕ) (α : ℝ) :
    ‖fHat 2 α (u+v) (↑(k*2^u+c:ℕ))‖ =
      F u (c + (-α * 2^(u+v))) * F v (k + (c + (-α * 2^(u+v))) / 2^u) := by
  rw [twist_hat, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, add_assoc, F_split]

lemma coset_sq (u v c : ℕ) (hc : c < 2^u) (α : ℝ) :
    ∑ j ∈ (range (2^(u+v))).filter (fun j => j % (2^u) = c), ‖fHat 2 α (u+v) j‖^2 =
      F u (c + (-α * 2^(u+v))) ^ 2 := by
  rw [coset_reindex u v c hc]
  simp_rw [split_term, mul_pow, ← mul_sum]
  have hh := sum_norm_fHatR_sq_eq_one (by decide : 2 ≤ 2) (1/2) v
    ((c + (-α * 2^(u+v))) / 2^u)
  unfold F
  rw [hh, mul_one]

lemma coset_l2 (α : ℝ) (m d c : ℕ) (hd : d ∣ 2^m) (h1 : 1 ≤ d) :
    ∑ j ∈ (range (2^m)).filter (fun j => j % d = c % d), ‖fHat 2 α m j‖^2 ≤
      2 * (d:ℝ)^(-(1/6:ℝ)) := by
  obtain ⟨u,hu,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hu
  rw [coset_sq u v _ (Nat.mod_lt _ h1)]
  exact (decay u _).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) (by norm_num)) (by norm_num))

lemma coset_L1 (α : ℝ) (m : ℕ) : CosetBound 2 α m (1/6) := by
  intro d hd c hc
  obtain ⟨u,hu,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hu
  dsimp only
  rw [coset_sq u v c hc, coset_reindex u v c hc]
  simp_rw [split_term, ← mul_sum]
  let x : ℝ := c + (-α * 2^(u+v))
  have hl := pow_le_pow_left₀ (sum_nonneg fun _ _ => Fnn _ _) (L1 v (x / 2^u)) 2
  rw [mul_pow (F u _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (sq_nonneg (F u x))) (Nat.cast_nonneg _)).trans ?_
  have hn : 0 < ((2^v:ℕ):ℝ) := by positivity
  have he : (2 * ((2^v:ℕ):ℝ)^((1-(1:ℝ)/6)/2))^2 =
      4 * ((2^v:ℕ):ℝ) * ((2^v:ℕ):ℝ)^(-(1/6:ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast (((2^v:ℕ):ℝ)^_) 2, ← Real.rpow_mul hn.le,
      show (1-(1:ℝ)/6)/2 * ↑(2:ℕ) = 1 + -(1/6:ℝ) by norm_num, Real.rpow_add hn, Real.rpow_one]
    ring
  rw [he, pow_add (2:ℕ) u v, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity : ((2^u:ℕ):ℝ) ≠ 0)]
  exact le_of_eq (by unfold x; ring)

lemma full_L1 (α : ℝ) (m : ℕ) :
    ∑ j ∈ range (2^m), ‖fHat 2 α m j‖ ≤
      (↑(2:ℕ):ℝ) * ((2^m:ℕ):ℝ)^((1-(1:ℝ)/6)/2) := by
  simp_rw [twist_hat, Nat.cast_ofNat]
  exact L1 m _

end
end UniformTM
