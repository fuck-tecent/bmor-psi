import Conjectures.Goldbach.MarscarponeOriginBv35UniformPrimeCount.Abel
import Conjectures.Goldbach.MarscarponeOriginBv35UniformPrimeCount.Collision

namespace OriginBV
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
noncomputable section

def cutoff (X : ℕ) := ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊

def powers (X : ℕ) := (Ioc 0 (2 * X)).filter fun n => ¬Nat.Prime n

def scale (X : ℕ) := (X : ℝ) ^ (1 / 10 : ℝ)

lemma scale_ten (X : ℕ) : scale X ^ 10 = (X : ℝ) := by
  unfold scale
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma scale_six (X : ℕ) : (cutoff X : ℝ) ≤ scale X ^ 6 := by
  unfold scale
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num
  exact Nat.floor_le (by positivity)

lemma power_mass : ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ,
    ∑ n ∈ powers X, vonMangoldt n ≤ K * scale X ^ 5 := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨(|C| + 1) * √2, by positivity, fun X => ?_⟩
  have h := hC (↑(2 * X : ℕ))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  refine h.trans ?_
  have he : √(X : ℝ) = scale X ^ 5 := by
    unfold scale
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num), he, ← mul_assoc]
  have hs : 0 ≤ scale X := Real.rpow_nonneg (by positivity) _
  gcongr
  linarith [le_abs_self C]

lemma power_class {X : ℕ} {t : ℝ} (ht : t ≤ 2 * X) (q a : ℕ) {H : ℝ} (hH : 0 < H) :
    |psi q a t - theta q a t| ≤ H + energy (powers X) q / H := by
  rw [psi_sub_theta_eq, abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
  let S := (powers X).filter (fun n => Nat.ModEq q n a)
  refine le_trans (b := ∑ n ∈ S, vonMangoldt n)
    (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)) ?_
  · intro n hn
    obtain ⟨hi, hp, ha⟩ := mem_filter.mp hn
    have hh : ⌊t⌋₊ ≤ 2 * X := by
      have hh' := Nat.floor_mono ht
      simpa only [← Nat.cast_ofNat (n := 2) (R := ℝ), ← Nat.cast_mul, Nat.floor_natCast] using hh'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,
      (mem_Ioc.mp hi).2.trans hh⟩, hp⟩, ha⟩
  · have he : (∑ n ∈ S, vonMangoldt n)^2 ≤ energy (powers X) q := class_sq _ q a
    rw [← sub_le_iff_le_add', le_div_iff₀ hH]
    nlinarith [sq_nonneg ((∑ n ∈ S, vonMangoldt n) - H / 2)]

lemma power_energy {K D : ℝ} (hK : 0 < K) (hD : 0 < D)
    (hdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ D * (n : ℝ) ^ (1 / 10 : ℝ))
    {X : ℕ} (hX : 1 ≤ (X : ℝ)) (hl : log X ≤ scale X)
    (hmass : ∑ n ∈ powers X, vonMangoldt n ≤ K * scale X ^ 5) :
    ∑ q ∈ Icc 1 (cutoff X), energy (powers X) q ≤
      K * (2 * D * K + 2) * scale X ^ 12 := by
  let y := scale X
  have hy : 1 ≤ y := Real.one_le_rpow hX (by norm_num)
  have hy0 : 0 < y := by linarith
  have hn (m : ℕ) (hm : m ∈ powers X) : 0 < m ∧ m ≤ 2 * X :=
    mem_Ioc.mp (mem_filter.mp hm).1
  have hd (n : ℕ) (_ : n ∈ powers X) (m : ℕ) (hm : m ∈ powers X) (hlt : n < m) :
      ((m - n).divisors.card : ℝ) ≤ 2 * D * y := by
    have hmn : ((m - n : ℕ) : ℝ) ≤ 2 * X := by
      exact_mod_cast (Nat.sub_le m n).trans (hn m hm).2
    calc
      _ ≤ D * ((m - n : ℕ) : ℝ) ^ (1 / 10 : ℝ) := hdiv _ (by omega)
      _ ≤ D * (2 * (X : ℝ)) ^ (1 / 10 : ℝ) := by gcongr
      _ = D * ((2 : ℝ) ^ (1 / 10 : ℝ) * y) := by rw [Real.mul_rpow (by norm_num) (by positivity)]; rfl
      _ ≤ D * (2 * y) := by
        gcongr
        exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
      _ = _ := by ring
  have hg (m : ℕ) (hm : m ∈ powers X) : vonMangoldt m ≤ 2 * y := by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (hn m hm).1
    have hx : (0 : ℝ) < X := by linarith
    refine vonMangoldt_le_log.trans ((log_le_log hm0
      (show (m : ℝ) ≤ 2 * X by exact_mod_cast (hn m hm).2)).trans ?_)
    rw [log_mul (by norm_num) hx.ne']
    change log X ≤ y at hl
    linarith [Real.log_two_lt_d9]
  have hW : 0 ≤ ∑ n ∈ powers X, vonMangoldt n := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hQ : (cutoff X : ℝ) ≤ y ^ 6 := scale_six _
  change _ ≤ K * y ^ 5 at hmass
  refine (energy_le _ (cutoff X) (by positivity) hd hg).trans ?_
  calc
    _ ≤ K * y ^ 5 * (2 * D * y * (K * y ^ 5) + y ^ 6 * (2 * y)) := by gcongr
    _ = K * (2 * D * K) * y ^ 11 + K * 2 * y ^ 12 := by ring
    _ ≤ K * (2 * D * K) * y ^ 12 + K * 2 * y ^ 12 := by gcongr; norm_num
    _ = _ := by change _ = _ * y ^ 12; ring

end
end OriginBV
