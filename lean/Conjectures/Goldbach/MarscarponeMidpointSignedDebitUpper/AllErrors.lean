import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Progression

/-
SPDX-License-Identifier: MIT
Source: https://github.com/Marscarponetomako/goldbach-chen-window/blob/cb9da13f0af6d4e7a08c658a022ef6ef2ed5363d/lean/midpoint-window/MidpointTheta.lean
Adapted from MidpointTheta and MidpointProgressions for the full modulus range.
MIT License

Copyright (c) 2026 Yanhao Huang and Contributors from the Goldbach Open Conjecture

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ”Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ”AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace SignedDebit
open Finset MidpointRows MidpointWindow MidpointSeed
open scoped Classical
noncomputable section

def totalError (N q D : ℕ) [Fact q.Prime] : ℝ :=
  ∑ d ∈ range D, |sliceCount N q d - modelCount N q d|

theorem totalError_of_AP (N q D : ℕ) [Fact q.Prime] (hN : 2 ≤ N)
    (E : ℕ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hAP : ∀ d < D, d.Coprime (N*q) → ∀ a : ZMod (q*d), IsUnit a →
      |primeClass N (q*d) a - primeMass N/((q*d).totient:ℝ)| ≤ E (q*d)) :
    totalError N q D ≤ ((allowed N q).card:ℝ)*(∑ d ∈ range D, E (q*d)) := by
  unfold totalError
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro d hd
  by_cases hc : d.Coprime (N*q)
  · obtain ⟨hdN,hdq⟩ := Nat.coprime_mul_iff_right.mp hc
    let h := hdq.symm
    have hmodel : modelCount N q d = ∑ _b ∈ allowed N q, primeMass N/((q*d).totient:ℝ) := by
      unfold modelCount
      rw [ite_eq_left hc]
      simp only [Nat.totient_mul h, Nat.totient_prime (Fact.out : q.Prime),
        Nat.cast_mul, sum_const, nsmul_eq_mul]
      ring
    rw [slice_eq_classes _ _ _ h,hmodel,← sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    have hx := sum_le_sum (s := allowed N q) (fun b hb => hAP d (mem_range.mp hd) hc
      (primeResidue N q d h b) (compatible_residue h hdN.symm hb))
    simpa using hx
  · have hem : (sample N q).filter (fun n => d ∣ n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨hs,hdiv⟩ := mem_filter.mp hn
      exact hc ((sample_coprime hN hs).of_dvd_left hdiv)
    unfold sliceCount modelCount
    rw [hem,ite_eq_right hc]
    simp only [card_empty, Nat.cast_zero, sub_self, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hE _)

private theorem endpoints {N : ℕ} (hN : 4 ≤ N) : 1 < windowLeft N ∧ 0 ≤ windowLength N := by
  have hh : (0:ℝ) ≤ H N := by positivity
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  unfold windowLeft windowLength
  constructor <;> linarith

private theorem reciprocal_variation {X h : ℝ} (hX : 1 < X) (hh : 0 ≤ h) :
    (Real.log X)⁻¹ - (Real.log (X+h))⁻¹ ≤ h/(X*(Real.log X)^2) := by
  have hx : 0 < X := by linarith
  have hy : 0 < X+h := by linarith
  have hl := Real.log_pos hX
  have hlog := Real.log_le_log hx (show X ≤ X+h by linarith)
  have hm := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hm
  have hy' : 0 < Real.log (X+h) := hl.trans_le hlog
  have hdiff : Real.log (X+h)-Real.log X ≤ h/X := by
    convert hm using 1; field_simp; ring
  calc
    _ = (Real.log (X+h)-Real.log X)/(Real.log X*Real.log (X+h)) := by field_simp
    _ ≤ (h/X)/(Real.log X*Real.log (X+h)) :=
      div_le_div_of_nonneg_right hdiff (mul_nonneg hl.le hy'.le)
    _ ≤ (h/X)/(Real.log X*Real.log X) :=
      div_le_div_of_nonneg_left (div_nonneg hh hx.le) (mul_pos hl hl)
        (mul_le_mul_of_nonneg_left hlog hl.le)
    _ = _ := by ring

private theorem sum_multiples_le {q D : ℕ} (hq : 0 < q) (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m) :
    ∑ d ∈ range D, w (q*d) ≤ ∑ m ∈ range (q*D+1), w m := by
  have hinj : (range D : Set ℕ).InjOn (fun d => q*d) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq h
  have hsub : (range D).image (fun d => q*d) ⊆ range (q*D+1) := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (mem_range.mp hd).le))
  have h := sum_le_sum_of_subset_of_nonneg (f := w) hsub (fun m _ _ => hw m)
  rwa [sum_image hinj] at h

theorem totalError_of_theta_mean (N q D : ℕ) [Fact q.Prime] (hN : 4 ≤ N)
    (E : ℕ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hθ : ∀ m, 0 < m → m ≤ q*D → ∀ a : ZMod m, IsUnit a →
      |thetaClass N m a - windowLength N/(m.totient:ℝ)| ≤ E m) :
    let X := windowLeft N
    let h := windowLength N
    totalError N q D ≤ ((allowed N q).card:ℝ) * (
      (∑ m ∈ range (q*D+1), E m)/Real.log X +
      h^2/(X*(Real.log X)^2) * (1+Real.log (q*D:ℕ))^2) := by
  intro X h
  obtain ⟨hX,hh⟩ := endpoints hN
  change 1 < X at hX
  change 0 ≤ h at hh
  have hL := Real.log_pos hX
  have hq := (Fact.out : q.Prime).pos
  let V := h^2/(X*(Real.log X)^2)
  have hV : 0 ≤ V := div_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  let err := fun m : ℕ => E m/Real.log X + V*(1/(m.totient:ℝ))
  have hem (m : ℕ) : 0 ≤ err m :=
    (add_nonneg) (div_nonneg (hE m) hL.le) (mul_nonneg hV (by positivity))
  have hb := totalError_of_AP N q D (by omega) err hem (by
    intro d hd hdC a ha
    have hdpos : 0 < d := by
      by_contra! h
      have he : d = 0 := by omega
      rw [he,Nat.coprime_zero_left] at hdC
      have hNq := Nat.le_mul_of_pos_right N hq
      omega
    have hp := prime_error_of_theta a hN (Nat.mul_pos hq hdpos)
    have hθ' := hθ (q*d) (Nat.mul_pos hq hdpos) (Nat.mul_le_mul_left q hd.le) a ha
    apply hp.trans
    change _ ≤ E (q*d)/Real.log X + V*(1/((q*d).totient:ℝ))
    apply add_le_add (div_le_div_of_nonneg_right hθ' hL.le)
    calc
      _ ≤ h/((q*d).totient:ℝ)*(h/(X*(Real.log X)^2)) :=
        mul_le_mul_of_nonneg_left (reciprocal_variation hX hh) (div_nonneg hh (by positivity))
      _ = _ := by dsimp [V]; ring)
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change (∑ d ∈ range D, (E (q*d)/Real.log X + V*(1/((q*d).totient:ℝ)))) ≤ _
  rw [sum_add_distrib,← sum_div,← mul_sum]
  apply add_le_add (div_le_div_of_nonneg_right (sum_multiples_le hq E hE) hL.le)
  apply mul_le_mul_of_nonneg_left _ hV
  apply (sum_multiples_le (D := D) hq (fun m => 1/(m.totient:ℝ)) (fun _ => by positivity)).trans
  have hset : range (q*D+1) = insert 0 (Icc 1 (q*D)) := by
    ext m; simp only [mem_range,mem_insert,mem_Icc]; omega
  rw [hset,sum_insert (by simp)]
  simpa using MidpointWorkbench.sum_inv_totient_le (q*D)

theorem total_error_small_of_thetaMean {B : ℝ} {level : ℕ → ℕ} (hθ : ThetaMean B level)
    (hrange : ∀ᶠ N : ℕ in Filter.atTop, ∀ (q : ℕ) [Fact q.Prime],
      eligible B N q → q*level N ≤ N) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, Even N → ∀ (q : ℕ) [Fact q.Prime],
      eligible B N q → totalError N q (level N) ≤ ε*U N := by
  obtain ⟨C,hC,hmean⟩ := hθ
  let κ := 2*twinProduct
  have hκ : 0 < κ := singular_constant_pos
  have hlim := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (2*C/(ε*κ))
  filter_upwards [hmean,hrange,log_variation_small B (ε := ε/2) (by linarith),
    hlim,Filter.eventually_ge_atTop (16:ℕ)] with N hm hr hv hlarge hN
  intro hEven q inst hq
  obtain ⟨E,hE,hap,hsum⟩ := hm hEven q hq
  let h := windowLength N
  let L := Real.log N
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 < L := Real.log_pos (by linarith)
  have hh : 0 ≤ h := by unfold h windowLength; positivity
  have hlogX : 1 ≤ Real.log (windowLeft N) := by
    have hx : (4:ℝ) ≤ windowLeft N := by unfold windowLeft; linarith [show (0:ℝ) ≤ H N by positivity]
    have hx' := Real.log_le_log (by norm_num : 0 < (4:ℝ)) hx
    have h4 : Real.log (4:ℝ) = 2*Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    have half := Real.log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0:ℝ)<2))
    rw [Real.log_inv] at half
    norm_num at half
    linarith
  have hc : ((allowed N q).card:ℝ) ≤ L^B :=
    (show ((allowed N q).card:ℝ) ≤ q by exact_mod_cast
      (by simpa using Finset.card_le_univ (allowed N q) : (allowed N q).card ≤ q)).trans hq.2.1
  have hl : C ≤ ε*κ/2*L := by
    change 2*C/(ε*κ) ≤ L at hlarge
    have hs := (div_le_iff₀ (mul_pos he hκ)).mp hlarge
    linarith only [hs]
  have hf := totalError_of_theta_mean N q (level N) (by omega) E hE hap
  dsimp only at hf
  rw [mul_add] at hf
  have hv' := hv q hq.2.1 (level N) (hr q hq)
  have hfirst : ((allowed N q).card:ℝ)*
      ((∑ m ∈ range (q*level N+1), E m)/Real.log (windowLeft N)) ≤ ε/2*U N := by
    calc
      _ ≤ L^B*(C*h/L^(B+3)) := mul_le_mul hc
        ((div_le_self (sum_nonneg (fun i _ => hE i)) hlogX).trans hsum)
        (div_nonneg (sum_nonneg (fun i _ => hE i)) (by linarith)) (Real.rpow_nonneg hL.le _)
      _ = C*h/L^3 := by rw [Real.rpow_add hL]; norm_num; field_simp [(Real.rpow_pos_of_pos hL B).ne']
      _ ≤ (ε*κ/2*L)*h/L^3 := by gcongr
      _ ≤ ε/2*U N := by
        have hS : κ ≤ singularSeries N := singular_series_lower N
        change _ ≤ ε/2*(singularSeries N*h/L^2)
        calc
          _ = ε/2*(κ*h/L^2) := by field_simp
          _ ≤ _ := by gcongr
  linarith only [hf,hfirst,hv']


theorem total_error_small {B ε : ℝ} (hB : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, Even N → ∀ (q : ℕ) [Fact q.Prime],
      eligible B N q → totalError N q (seedLevel B N) ≤ ε*U N :=
  total_error_small_of_thetaMean (thetaMean_at_seedLevel timofeev hB)
    ((modulus_budget B hB).mono fun _ h q _ hq => (h q hq).2.2) he

end
end SignedDebit
