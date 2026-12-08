import Conjectures.Goldbach.KcOmegaSliceBound.Weights

open Finset
open KcSieve

namespace KcSlice

set_option maxHeartbeats 1000000 in
theorem pointwise (b : ℤ) (hb : b ≠ 0) (hbe : Even b)
    (K1 c C u : ℝ) (hK1 : 0 < K1) (hc : 1 ≤ c) (hu : 0 < u)
    (hH : ∀ k a Y : ℕ, 1 ≤ a → Nat.Coprime a b.natAbs →
      ((Nf b a (k+1) Y).card : ℝ) ≤ K1 * CentralSelberg.singular a * (Y:ℝ) /
        (Real.log ((Y:ℝ) + 16))^2 * (Real.log (Real.log ((Y:ℝ) + 16)) + c)^k / (k.factorial : ℝ))
    (x h i Q T d : ℕ) (hQP : Pb b ≤ Q) (hQ1 : 1 ≤ Q) (hT : 1 ≤ T)
    (hTsqrt : T = Nat.sqrt (Nat.sqrt x))
    (hxβ : b.natAbs + 16 ≤ x) (hL2 : 0 < Real.log (Real.log (x : ℝ)))
    (hrC : ((h + i : ℕ) : ℝ) ≤ C * Real.log (Real.log (x : ℝ)))
    (hd : d ∈ Dset b x) :
    let A := 8 * K1 * Real.exp ((c + 1) * C)
    let B := ((if h = 0 then 1 else ((Pb b : ℝ) - 1) / ((Pb b : ℝ) - 2)) * (x : ℝ) /
      ((Pb b : ℝ) ^ h * (Real.log (x : ℝ)) ^ 2)) * Real.exp (u * Real.log (Real.log (x : ℝ))) * u ^ (-(i : ℝ))
    ((Bset b x (h + i) h d).card : ℝ) ≤
      A * B * (CentralSelberg.singular d * u ^ (2 * ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) +
      (if d ≤ T then (1 : ℝ) else 0) +
      ((x + b.natAbs : ℕ) : ℝ) * ((Q : ℝ) ^ (h + i) / (T : ℝ)) * (1 / (d : ℝ)) := by
  classical
  intro A B
  obtain ⟨hdI, hdc, hdP⟩ := Finset.mem_filter.mp hd
  have hd1 := (Finset.mem_Icc.mp hdI).1
  have hd0 : d ≠ 0 := by omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd1
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hP3 := Pb_ge_three b hb hbe
  have hPp := (Pb_mem b hb).1
  have hwh : 0 ≤ (if h = 0 then (1 : ℝ) else ((Pb b : ℝ) - 1) / ((Pb b : ℝ) - 2)) := by
    have hg := g_ge_one (Pb b) hP3
    split_ifs <;> linarith
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hU1 : 0 ≤ A * B * (CentralSelberg.singular d * u ^ (2 * ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) := by
    have hh := CentralSelberg.singular_one_le d
    positivity
  have hU2 : (0 : ℝ) ≤ (if d ≤ T then 1 else 0) := by split_ifs <;> norm_num
  have hU3 : 0 ≤ ((x + b.natAbs : ℕ) : ℝ) * ((Q : ℝ) ^ (h + i) / (T : ℝ)) * (1 / (d : ℝ)) := by positivity
  by_cases hTd : d * Q ^ (h + i) ≤ T
  · have hdT : d ≤ T := (Nat.le_mul_of_pos_right d (pow_pos hQ1 (h + i))).trans hTd
    by_cases hle : h + 2 * ArithmeticFunction.cardFactors d ≤ h + i
    · have h1 := B_main b hb x (h + i) h d hd0 hle
      have hTP : d * (Pb b) ^ (h + i) ≤ T :=
        (Nat.mul_le_mul_left d (Nat.pow_le_pow_left hQP (h + i))).trans hTd
      have h2 := main_term_rho b hb hbe K1 c C hK1 hc hH x (h + i) h d
        (CentralSelberg.singular d) le_rfl hxβ hL2 hrC hd0 hdc hdP
      have hs := tS_bound (Pb b) hP3 u _ hu hL2.le h i (ArithmeticFunction.cardFactors d) (by omega)
      have h2' : ((Bset b x (h + i) h d).card : ℝ) ≤
          A * B * (CentralSelberg.singular d * u ^ (2 * ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) := by
        have h2a := h2 (by rw [← hTsqrt]; exact hTP) hle
        have hs0 := CentralSelberg.singular_one_le d
        have hm := mul_le_mul_of_nonneg_left hs
          (show 0 ≤ 8 * K1 * Real.exp ((c+1) * C) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
            (CentralSelberg.singular d / (d : ℝ) ^ 2) by positivity)
        have h1r : ((Bset b x (h + i) h d).card : ℝ) ≤
            ((Nf b ((Pb b)^h * (d*d)) (h + i - h - 2 * ArithmeticFunction.cardFactors d + 1)
              ((x + b.natAbs) / ((Pb b)^h * (d*d)))).card : ℝ) := by exact_mod_cast h1
        have hh := h1r.trans (h2a.trans hm)
        convert hh using 1 <;> dsimp only [A, B] <;> ring
      linarith
    · have h1 := B_one b hb x (h + i) h d hd0 (not_le.mp hle)
      have h1r : ((Bset b x (h + i) h d).card : ℝ) ≤ 1 := by exact_mod_cast h1
      rw [if_pos hdT]
      linarith
  · have h1 := B_triv b hb x (h + i) h d hd0
    have h1r : ((Bset b x (h + i) h d).card : ℝ) ≤ (((x + b.natAbs) / (d * d) : ℕ) : ℝ) := by exact_mod_cast h1
    have h4 : (((x + b.natAbs) / (d * d) : ℕ) : ℝ) ≤ ((x + b.natAbs : ℕ) : ℝ) / ((d * d : ℕ) : ℝ) := Nat.cast_div_le
    have hTd' : (T : ℝ) < (d : ℝ) * (Q : ℝ) ^ (h + i) := by exact_mod_cast (not_le.mp hTd)
    have h5 : 1 / (d : ℝ) ≤ (Q : ℝ) ^ (h + i) / (T : ℝ) := by
      rw [div_le_div_iff₀ hdr hTr]
      linarith
    have h6 : ((x + b.natAbs : ℕ) : ℝ) / ((d * d : ℕ) : ℝ) =
        ((x + b.natAbs : ℕ) : ℝ) * (1 / (d : ℝ)) * (1 / (d : ℝ)) := by push_cast; field_simp
    have h7 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (x + b.natAbs))) (by positivity : 0 ≤ 1 / (d : ℝ))
    rw [← h6] at h7
    linarith

end KcSlice
