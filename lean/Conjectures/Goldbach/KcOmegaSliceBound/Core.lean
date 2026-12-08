import Conjectures.Goldbach.KcOmegaSliceBound.EulerWeighted
import Conjectures.Goldbach.KcOmegaSliceBound.Pointwise

open Finset
open KcSieve

namespace KcSlice

set_option maxHeartbeats 2000000 in
theorem integer_bound (b : ℤ) (hb : b ≠ 0) (hbe : Even b)
    (C u : ℝ) (hC : 1 ≤ C) (hu : 0 < u) (huP : u < (Pnext b : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x →
      ∀ h i : ℕ, (h : ℝ) ≤ C * Real.log (Real.log (x : ℝ)) →
        (i : ℝ) ≤ C * Real.log (Real.log (x : ℝ)) →
        ((sliceSet b x h i).card : ℝ) ≤
          K * (((if h = 0 then 1 else ((Pb b : ℝ) - 1) / ((Pb b : ℝ) - 2)) * (x : ℝ) /
            ((Pb b : ℝ) ^ h * (Real.log (x : ℝ)) ^ 2)) *
            Real.exp (u * Real.log (Real.log (x : ℝ))) * u ^ (-(i : ℝ))) := by
  classical
  obtain ⟨K1, hK1, c, hc, hH⟩ := hardy b hb hbe
  obtain ⟨M, hM, hEu⟩ := weighted_euler b hb u hu huP
  let Q : ℕ := max (Pb b) (Nat.ceil u)
  have hQP : Pb b ≤ Q := le_max_left _ _
  have hQu : u ≤ (Q : ℝ) := (Nat.le_ceil u).trans (by exact_mod_cast le_max_right (Pb b) (Nat.ceil u))
  have hP3 := Pb_ge_three b hb hbe
  have hQ3 : 3 ≤ Q := hP3.trans hQP
  have hQ1 : 1 ≤ Q := by omega
  obtain ⟨x0, hx0⟩ := big b.natAbs Q hQ3 (2 * C) (by linarith)
  let A : ℝ := 8 * K1 * Real.exp ((c + 1) * (2 * C))
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨A * M + 3, by positivity, x0, ?_⟩
  intro x hx h i hh hi
  obtain ⟨hxβ, hbig⟩ := hx0 x hx
  have hxr : (16 : ℝ) ≤ x := by exact_mod_cast (show 16 ≤ x by omega)
  have hxpos : (0 : ℝ) < x := by linarith
  have hβx : (b.natAbs : ℝ) + 16 ≤ x := by exact_mod_cast hxβ
  have hlog16 : Real.log 16 ≤ Real.log (x : ℝ) := Real.log_le_log (by norm_num) hxr
  have hL1 : 1 ≤ Real.log (x : ℝ) := by linarith [log_sixteen_gt]
  have hLpos : 0 < Real.log (x : ℝ) := by linarith
  have hL2 : 0 < Real.log (Real.log (x : ℝ)) := Real.log_pos (by linarith [log_sixteen_gt])
  have hrC : ((h + i : ℕ) : ℝ) ≤ (2 * C) * Real.log (Real.log (x : ℝ)) := by push_cast; linarith
  have hBIG := hbig (h + i) hrC
  let T := Nat.sqrt (Nat.sqrt x)
  have hR1 : (1 : ℝ) ≤ (Q : ℝ) ^ (h + i) := one_le_pow₀ (by exact_mod_cast hQ1)
  have hT1 : (1 : ℝ) ≤ T := by
    have hL4 : (1 : ℝ) ≤ Real.log (x : ℝ) ^ 4 := one_le_pow₀ hL1
    have hR2 : (1 : ℝ) ≤ ((Q : ℝ) ^ (h + i)) ^ 2 := one_le_pow₀ hR1
    calc
      (1 : ℝ) ≤ 8 * ((b.natAbs : ℝ) + 1) * (2 * C + 2) := by
          have hβ0 : (0 : ℝ) ≤ b.natAbs := Nat.cast_nonneg b.natAbs
          nlinarith
      _ ≤ 8 * ((b.natAbs : ℝ) + 1) * (2 * C + 2) * Real.log (x : ℝ) ^ 4 :=
          le_mul_of_one_le_right (by positivity) hL4
      _ ≤ 8 * ((b.natAbs : ℝ) + 1) * (2 * C + 2) * Real.log (x : ℝ) ^ 4 * ((Q : ℝ) ^ (h + i)) ^ 2 :=
          le_mul_of_one_le_right (by positivity) hR2
      _ ≤ _ := hBIG
  have hTnat : 1 ≤ T := by exact_mod_cast hT1
  have hT4 : (T : ℝ) ^ 4 ≤ x := by
    have hTT : Nat.sqrt (Nat.sqrt x) ^ 2 ≤ Nat.sqrt x := Nat.sqrt_le' (Nat.sqrt x)
    have hSS : Nat.sqrt x ^ 2 ≤ x := Nat.sqrt_le' x
    have hn : T ^ 4 ≤ x := by
      calc
        T ^ 4 = (Nat.sqrt (Nat.sqrt x) ^ 2) ^ 2 := by dsimp only [T]; ring
        _ ≤ (Nat.sqrt x) ^ 2 := Nat.pow_le_pow_left hTT 2
        _ ≤ x := hSS
    exact_mod_cast hn
  let w : ℝ := if h = 0 then 1 else ((Pb b : ℝ) - 1) / ((Pb b : ℝ) - 2)
  have hw : 1 ≤ w := by
    have hg := g_ge_one (Pb b) hP3
    dsimp only [w]
    split_ifs <;> linarith
  let B : ℝ := (w * (x : ℝ) / ((Pb b : ℝ) ^ h * (Real.log (x : ℝ)) ^ 2)) *
    Real.exp (u * Real.log (Real.log (x : ℝ))) * u ^ (-(i : ℝ))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hpt : ∀ d ∈ Dset b x,
      ((Bset b x (h + i) h d).card : ℝ) ≤
        A * B * (CentralSelberg.singular d * u ^ (2 * ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) +
        (if d ≤ T then (1 : ℝ) else 0) +
        ((x + b.natAbs : ℕ) : ℝ) * ((Q : ℝ) ^ (h + i) / (T : ℝ)) * (1 / (d : ℝ)) := by
    intro d hd
    exact pointwise b hb hbe K1 c (2 * C) u hK1 hc hu hH x h i Q T d hQP hQ1 hTnat rfl hxβ hL2 hrC hd
  have hDsub : Dset b x ⊆ Finset.Icc 1 (x + b.natAbs) := Finset.filter_subset _ _
  have hcnt := cnt_le (Dset b x) (x + b.natAbs) T hDsub
  have hharm := harm_le (Dset b x) (x + b.natAbs) hDsub
  have hsum : (∑ d ∈ Dset b x, ((Bset b x (h + i) h d).card : ℝ)) ≤
      A * B * M + (T : ℝ) +
        ((x + b.natAbs : ℕ) : ℝ) * ((Q : ℝ) ^ (h + i) / (T : ℝ)) *
          (1 + Real.log ((x + b.natAbs : ℕ) : ℝ)) := by
    calc
      _ ≤ ∑ d ∈ Dset b x,
        (A * B * (CentralSelberg.singular d * u ^ (2 * ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) +
        (if d ≤ T then (1 : ℝ) else 0) +
        ((x + b.natAbs : ℕ) : ℝ) * ((Q : ℝ) ^ (h + i) / (T : ℝ)) * (1 / (d : ℝ))) :=
          Finset.sum_le_sum hpt
      _ = A * B * (∑ d ∈ Dset b x,
          CentralSelberg.singular d * u ^ (2 * ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) +
          (∑ d ∈ Dset b x, (if d ≤ T then (1 : ℝ) else 0)) +
          ((x + b.natAbs : ℕ) : ℝ) * ((Q : ℝ) ^ (h + i) / (T : ℝ)) *
            (∑ d ∈ Dset b x, 1 / (d : ℝ)) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by
          gcongr
          · exact hEu x
  have hNle : ((x + b.natAbs : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by push_cast; linarith
  have hN1 : (1 : ℝ) ≤ ((x + b.natAbs : ℕ) : ℝ) := by push_cast; linarith
  have hlogN0 : 0 ≤ Real.log ((x + b.natAbs : ℕ) : ℝ) := Real.log_nonneg hN1
  have hlogN : Real.log ((x + b.natAbs : ℕ) : ℝ) ≤ 1 + Real.log (x : ℝ) := by
    have hh := Real.log_le_log (by linarith : (0 : ℝ) < ((x + b.natAbs : ℕ) : ℝ)) hNle
    rw [Real.log_mul (by norm_num) hxpos.ne'] at hh
    linarith [Real.log_two_lt_d9]
  have hrL : ((h + i : ℕ) : ℝ) + 2 ≤ (2 * C + 2) * Real.log (x : ℝ) := by
    have hh := Real.log_le_sub_one_of_pos hLpos
    nlinarith
  have hJ := junk_le ((b.natAbs : ℝ) + 1) (2 * C + 2) (Real.log (x : ℝ))
    ((Q : ℝ) ^ (h + i)) (T : ℝ) (x : ℝ) (((h + i : ℕ) : ℝ) + 2)
    ((x + b.natAbs : ℕ) : ℝ) (1 + Real.log ((x + b.natAbs : ℕ) : ℝ))
    (by have hβ0 : (0 : ℝ) ≤ b.natAbs := Nat.cast_nonneg b.natAbs; linarith) (by linarith) hL1 hR1 hT1 hxpos
    (by positivity) (by positivity) (by linarith) hBIG hT4 hrL hNle (by linarith)
  have hsmall : ((x : ℝ) / Real.log (x : ℝ) ^ 2) * ((Q : ℝ) ^ (h + i))⁻¹ ≤ B :=
    common_lower (Pb b : ℝ) (Q : ℝ) u (Real.log (x : ℝ)) (Real.log (Real.log (x : ℝ)))
      w (x : ℝ) (by have := (Pb_mem b hb).1.pos; exact_mod_cast this) hu hLpos hL2.le
      (Nat.cast_nonneg x) (by exact_mod_cast hQP) hQu hw h i
  have hcov : ((sliceSet b x h i).card : ℝ) ≤ (b.natAbs : ℝ) + 1 +
      ∑ d ∈ Dset b x, ((Bset b x (h + i) h d).card : ℝ) := by
    exact_mod_cast slice_cover b hb x h i
  have herr0 : 0 ≤ ((x + b.natAbs : ℕ) : ℝ) * ((Q : ℝ) ^ (h + i) / (T : ℝ)) *
      (1 + Real.log ((x + b.natAbs : ℕ) : ℝ)) := by positivity
  have hr2 : 1 ≤ ((h + i : ℕ) : ℝ) + 2 := by have h0 : (0 : ℝ) ≤ (h + i : ℕ) := Nat.cast_nonneg _; linarith
  change ((sliceSet b x h i).card : ℝ) ≤ (A * M + 3) * B
  nlinarith [mul_nonneg (by linarith : 0 ≤ ((h + i : ℕ) : ℝ) + 2 - 1) herr0,
    mul_nonneg (by linarith : 0 ≤ ((h + i : ℕ) : ℝ) + 2 - 1) (Nat.cast_nonneg T)]

end KcSlice
