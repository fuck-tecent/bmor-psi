import Mathlib
import Conjectures.Goldbach.KcOmegaSieveBeyondPb.Analytic

/-! Region F, part 3: assembly of the sieve bound (a). -/

open Finset

namespace KcSieve
noncomputable section

set_option maxHeartbeats 1000000 in
/-- the sieve bound (a), with r = j - 1 -/
theorem core_bound (b : ℤ) (hb0 : b ≠ 0) (hbe : Even b) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ C * Real.log (Real.log (x:ℝ)) →
      ((Aset b x r).card : ℝ) ≤
        K * ((x:ℝ) / (Real.log (x:ℝ))^2) * Sr (Pb b) (Real.log (Real.log (x:ℝ))) r := by
  classical
  obtain ⟨K1, hK1, c, hc, hH⟩ := hardy b hb0 hbe
  have hP3 := Pb_ge_three b hb0 hbe
  have hPp := (Pb_mem b hb0).1
  have hP3r : (3:ℝ) ≤ (Pb b : ℝ) := by exact_mod_cast hP3
  have hρ0 : (0:ℝ) ≤ (Pb b : ℝ)/((Pb b : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  have hz0 : (0:ℝ) ≤ (Pb b : ℝ)/((Pb b : ℝ) - 1) * (Pb b : ℝ)^2 := by positivity
  have hz : (Pb b : ℝ)/((Pb b : ℝ) - 1) * (Pb b : ℝ)^2 < ((Pb b : ℝ) + 1)^2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨M, hM, hEu⟩ := euler_bound (Pb b) _ hz0 hz
  obtain ⟨x0, hx0⟩ := big b.natAbs (Pb b) hP3 C hC
  refine ⟨8 * K1 * Real.exp ((c+1) * C) * M + 3, by positivity, x0, ?_⟩
  intro x hx r hr1 hrC
  obtain ⟨hxβ, hbig⟩ := hx0 x hx
  have hBIG := hbig r hrC
  have hC0 : 0 < C := by linarith
  have hr1' : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr1
  have hL2pos : 0 < Real.log (Real.log (x:ℝ)) := by
    by_contra hneg
    rw [not_lt] at hneg
    have : C * Real.log (Real.log (x:ℝ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC0.le hneg
    linarith
  have hL1 : 1 < Real.log (x:ℝ) := by
    by_contra hneg
    rw [not_lt] at hneg
    have h0 : 0 ≤ Real.log (x:ℝ) := Real.log_natCast_nonneg x
    have := Real.log_nonpos h0 hneg
    linarith
  have hLpos : 0 < Real.log (x:ℝ) := by linarith
  have hxr : (16:ℝ) ≤ (x:ℝ) := by exact_mod_cast (by omega : 16 ≤ x)
  have hxpos : (0:ℝ) < (x:ℝ) := by linarith
  have hβn : (0:ℝ) ≤ (b.natAbs:ℝ) := Nat.cast_nonneg _
  have hβx : (b.natAbs:ℝ) + 16 ≤ (x:ℝ) := by exact_mod_cast hxβ
  have hPr1 : (1:ℝ) ≤ (Pb b : ℝ)^r := one_le_pow₀ (by linarith)
  have hT1 : (1:ℝ) ≤ ((Nat.sqrt (Nat.sqrt x) : ℕ) : ℝ) := by
    have hL4 : (1:ℝ) ≤ (Real.log x)^4 := one_le_pow₀ hL1.le
    have hPr2 : (1:ℝ) ≤ ((Pb b : ℝ)^r)^2 := one_le_pow₀ hPr1
    have h8 : (8:ℝ) ≤ 8 * ((b.natAbs:ℝ)+1) * (C+2) := by nlinarith
    calc (1:ℝ) ≤ 8 * ((b.natAbs:ℝ)+1) * (C+2) := by linarith
      _ ≤ 8 * ((b.natAbs:ℝ)+1) * (C+2) * (Real.log x)^4 :=
          le_mul_of_one_le_right (by linarith) hL4
      _ ≤ 8 * ((b.natAbs:ℝ)+1) * (C+2) * (Real.log x)^4 * ((Pb b : ℝ)^r)^2 :=
          le_mul_of_one_le_right (by positivity) hPr2
      _ ≤ _ := hBIG
  have hT0 : (0:ℝ) < ((Nat.sqrt (Nat.sqrt x) : ℕ) : ℝ) := by linarith
  have hT4 : (((Nat.sqrt (Nat.sqrt x) : ℕ) : ℝ))^4 ≤ (x:ℝ) := by
    have hTT : Nat.sqrt (Nat.sqrt x) ^ 2 ≤ Nat.sqrt x := Nat.sqrt_le' (Nat.sqrt x)
    have hSS : Nat.sqrt x ^ 2 ≤ x := Nat.sqrt_le' x
    have h4 : Nat.sqrt (Nat.sqrt x) ^ 4 ≤ x := by
      calc Nat.sqrt (Nat.sqrt x) ^ 4 = (Nat.sqrt (Nat.sqrt x) ^ 2)^2 := by ring
        _ ≤ (Nat.sqrt x)^2 := Nat.pow_le_pow_left hTT 2
        _ ≤ x := hSS
    exact_mod_cast h4
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = 8 * K1 * Real.exp ((c+1) * C) *
    ((x:ℝ) / (Real.log x)^2) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hEdef]
    positivity
  have hcov := cover b hb0 x r
  have hcovR : ((Aset b x r).card : ℝ) ≤ ((b.natAbs:ℝ) + 1) +
      ∑ h ∈ Finset.range (r+2), ∑ d ∈ Dset b x, ((Bset b x r h d).card : ℝ) := by
    exact_mod_cast hcov
  have hpt : ∀ h ∈ Finset.range (r+2), ∀ d ∈ Dset b x, ((Bset b x r h d).card : ℝ) ≤
      E * (((Pb b : ℝ)/((Pb b : ℝ) - 1))^(ArithmeticFunction.cardFactors d) / (d:ℝ)^2) *
        (if h + 2 * ArithmeticFunction.cardFactors d ≤ r then
          tS (Pb b) (Real.log (Real.log x)) (r - 2 * ArithmeticFunction.cardFactors d) h else 0) +
      (if d ≤ Nat.sqrt (Nat.sqrt x) then (1:ℝ) else 0) +
      ((x + b.natAbs : ℕ):ℝ) * ((Pb b:ℝ)^r / ((Nat.sqrt (Nat.sqrt x) : ℕ):ℝ)) * (1 / (d:ℝ)) := by
    intro h hh d hd
    obtain ⟨hdI, hdc, hdP⟩ := Finset.mem_filter.mp hd
    have hd1 := (Finset.mem_Icc.mp hdI).1
    have hd0 : d ≠ 0 := by omega
    have hdr : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd1
    have hU1 : 0 ≤ E * (((Pb b : ℝ)/((Pb b : ℝ) - 1))^(ArithmeticFunction.cardFactors d) /
        (d:ℝ)^2) *
        (if h + 2 * ArithmeticFunction.cardFactors d ≤ r then
          tS (Pb b) (Real.log (Real.log x)) (r - 2 * ArithmeticFunction.cardFactors d) h
            else 0) := by
      apply mul_nonneg (mul_nonneg hE0 (by positivity))
      split_ifs
      · exact tS_nonneg (Pb b) hP3 _ hL2pos.le _ _
      · exact le_rfl
    have hU2 : (0:ℝ) ≤ (if d ≤ Nat.sqrt (Nat.sqrt x) then (1:ℝ) else 0) := by
      split_ifs <;> norm_num
    have hU3 : 0 ≤ ((x + b.natAbs : ℕ):ℝ) *
        ((Pb b:ℝ)^r / ((Nat.sqrt (Nat.sqrt x) : ℕ):ℝ)) * (1 / (d:ℝ)) := by positivity
    by_cases hTd : d * (Pb b)^r ≤ Nat.sqrt (Nat.sqrt x)
    · have hdT : d ≤ Nat.sqrt (Nat.sqrt x) :=
        le_trans (Nat.le_mul_of_pos_right d (pow_pos hPp.pos r)) hTd
      by_cases hle : h + 2 * ArithmeticFunction.cardFactors d ≤ r
      · have h1 := B_main b hb0 x r h d hd0 hle
        have h2 := main_term b hb0 hbe K1 c C hK1 hc hH x r h d hxβ hL2pos hrC hd0 hdc hdP
          hTd hle
        rw [← hEdef] at h2
        have h3 : ((Bset b x r h d).card : ℝ) ≤
            ((Nf b ((Pb b)^h * (d*d)) (r - h - 2 * ArithmeticFunction.cardFactors d + 1)
              ((x + b.natAbs) / ((Pb b)^h * (d*d)))).card : ℝ) := by
          exact_mod_cast h1
        rw [if_pos hle]
        linarith
      · have h1 := B_one b hb0 x r h d hd0 (not_le.mp hle)
        have h3 : ((Bset b x r h d).card : ℝ) ≤ 1 := by exact_mod_cast h1
        rw [if_pos hdT]
        linarith
    · have h1 := B_triv b hb0 x r h d hd0
      have h3 : ((Bset b x r h d).card : ℝ) ≤ (((x + b.natAbs) / (d*d) : ℕ) : ℝ) := by
        exact_mod_cast h1
      have h4 : (((x + b.natAbs) / (d*d) : ℕ) : ℝ) ≤
          ((x + b.natAbs : ℕ):ℝ) / ((d*d : ℕ):ℝ) := Nat.cast_div_le
      have hTd' : ((Nat.sqrt (Nat.sqrt x) : ℕ):ℝ) < (d:ℝ) * (Pb b:ℝ)^r := by
        exact_mod_cast (not_le.mp hTd)
      have h5 : 1 / (d:ℝ) ≤ (Pb b:ℝ)^r / ((Nat.sqrt (Nat.sqrt x) : ℕ):ℝ) := by
        rw [div_le_div_iff₀ hdr hT0]
        linarith
      have h6 : ((x + b.natAbs : ℕ):ℝ) / ((d*d : ℕ):ℝ) =
          ((x + b.natAbs : ℕ):ℝ) * (1/(d:ℝ)) * (1/(d:ℝ)) := by
        push_cast
        field_simp
      have h7 : ((x + b.natAbs : ℕ):ℝ) * (1/(d:ℝ)) * (1/(d:ℝ)) ≤
          ((x + b.natAbs : ℕ):ℝ) * ((Pb b:ℝ)^r / ((Nat.sqrt (Nat.sqrt x) : ℕ):ℝ)) *
            (1/(d:ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
      linarith
  have hDsub : Dset b x ⊆ Finset.Icc 1 (x + b.natAbs) := Finset.filter_subset _ _
  have hMsum : ∑ d ∈ Dset b x, ((Pb b : ℝ)/((Pb b : ℝ) - 1) * (Pb b : ℝ)^2)^
      (ArithmeticFunction.cardFactors d) / (d:ℝ)^2 ≤ M := by
    refine le_trans ?_ (hEu (x + b.natAbs))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨hdI, hdc, hdP⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨hdI, hdP⟩
    · intro d _ _
      positivity
  have hasm := assemble (Dset b x) (fun h d => ((Bset b x r h d).card : ℝ))
    (fun d => ArithmeticFunction.cardFactors d) (Pb b) hP3 (Real.log (Real.log x)) hL2pos.le
    E ((Pb b : ℝ)/((Pb b : ℝ) - 1)) M (x + b.natAbs) (Nat.sqrt (Nat.sqrt x)) r hE0 hρ0
    hDsub hpt hMsum
  have hNle : ((x + b.natAbs : ℕ):ℝ) ≤ 2 * (x:ℝ) := by
    push_cast
    linarith
  have hN1 : (1:ℝ) ≤ ((x + b.natAbs : ℕ):ℝ) := by
    push_cast
    linarith
  have hlogN0 : 0 ≤ Real.log ((x + b.natAbs : ℕ):ℝ) := Real.log_nonneg hN1
  have hlogN : Real.log ((x + b.natAbs : ℕ):ℝ) ≤ 1 + Real.log (x:ℝ) := by
    have h1 : Real.log ((x + b.natAbs : ℕ):ℝ) ≤ Real.log (2 * (x:ℝ)) :=
      Real.log_le_log (by linarith) hNle
    rw [Real.log_mul (by norm_num) hxpos.ne'] at h1
    have h2 := Real.log_two_lt_d9
    linarith
  have hrL : (r:ℝ) + 2 ≤ (C+2) * Real.log (x:ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hLpos
    have h2 : C * Real.log (Real.log (x:ℝ)) ≤ C * Real.log (x:ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) hC0.le
    linarith
  have hjunk := junk_le ((b.natAbs:ℝ)+1) (C+2) (Real.log (x:ℝ)) ((Pb b:ℝ)^r)
    (((Nat.sqrt (Nat.sqrt x) : ℕ)):ℝ) (x:ℝ) ((r:ℝ)+2) ((x + b.natAbs : ℕ):ℝ)
    (1 + Real.log ((x + b.natAbs : ℕ):ℝ)) (by linarith) (by linarith) hL1.le hPr1 hT1 hxpos
    (by linarith) (by linarith) (by linarith) hBIG hT4 hrL hNle (by linarith)
  have hSrge := Sr_ge (Pb b) hP3 (Real.log (Real.log (x:ℝ))) hL2pos.le r
  have hxL0 : (0:ℝ) ≤ (x:ℝ) / (Real.log (x:ℝ))^2 := by positivity
  have hj2 : 3 * ((x:ℝ) / (Real.log (x:ℝ))^2) * ((Pb b:ℝ)^r)⁻¹ ≤
      3 * ((x:ℝ) / (Real.log (x:ℝ))^2) * Sr (Pb b) (Real.log (Real.log (x:ℝ))) r :=
    mul_le_mul_of_nonneg_left hSrge (by positivity)
  have hfin : E * M * Sr (Pb b) (Real.log (Real.log (x:ℝ))) r =
      8 * K1 * Real.exp ((c+1) * C) * M * ((x:ℝ) / (Real.log (x:ℝ))^2) *
        Sr (Pb b) (Real.log (Real.log (x:ℝ))) r := by
    rw [hEdef]
    ring
  have hsplit : (8 * K1 * Real.exp ((c+1) * C) * M + 3) * ((x:ℝ) / (Real.log (x:ℝ))^2) *
      Sr (Pb b) (Real.log (Real.log (x:ℝ))) r =
      8 * K1 * Real.exp ((c+1) * C) * M * ((x:ℝ) / (Real.log (x:ℝ))^2) *
        Sr (Pb b) (Real.log (Real.log (x:ℝ))) r +
      3 * ((x:ℝ) / (Real.log (x:ℝ))^2) * Sr (Pb b) (Real.log (Real.log (x:ℝ))) r := by ring
  have hgroup : ((r:ℝ)+2) * (((x + b.natAbs : ℕ):ℝ) *
      ((Pb b:ℝ)^r / ((Nat.sqrt (Nat.sqrt x) : ℕ):ℝ)) *
        (1 + Real.log ((x + b.natAbs : ℕ):ℝ))) =
      ((r:ℝ)+2) * ((x + b.natAbs : ℕ):ℝ) * ((Pb b:ℝ)^r / ((Nat.sqrt (Nat.sqrt x) : ℕ):ℝ)) *
        (1 + Real.log ((x + b.natAbs : ℕ):ℝ)) := by ring
  rw [hsplit]
  rw [hgroup] at hasm
  rw [hfin] at hasm
  linarith

end
end KcSieve
