import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointMarkedSharp.MidpointTimofeev

/-
SPDX-License-Identifier: MIT
Source: https://github.com/Marscarponetomako/goldbach-chen-window/blob/cb9da13f0af6d4e7a08c658a022ef6ef2ed5363d/lean/midpoint-window/MidpointSeed.lean
Adapted to a smaller roughness threshold for the marked rows.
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

def cutoff : ℝ := 1/20

def wideSample (N q : ℕ) [Fact q.Prime] : Finset ℕ :=
  (range (N+1)).filter fun n => (N-n).Prime ∧ inWindow N (N-n) ∧
    (n : ZMod q) ∈ allowed N q ∧ rough n.primeFactors ((N:ℝ)^cutoff)

def wideSeed (N q : ℕ) [Fact q.Prime] :=
  (pool N q).filter fun n => rough n.primeFactors ((N:ℝ)^cutoff)

theorem wideSeed_eq (N q : ℕ) [Fact q.Prime] :
    wideSeed N q = (wideSample N q).filter Squarefree := by
  ext n
  simp [wideSeed, pool, wideSample, and_comm, and_left_comm]

theorem wide_square_loss (N q a : ℕ) [Fact q.Prime] (hN : 2 ≤ N) (ha : 2 ≤ a)
    (haN : (a:ℝ) < (N:ℝ)^cutoff) :
    ((wideSample N q).card:ℝ) - ((wideSeed N q).card:ℝ) ≤
      windowLength N/((a:ℝ)-1) + N.sqrt := by
  let s := wideSample N q
  let bad := s.filter (fun n => ¬ Squarefree n)
  let fibres := fun r : ℕ => s.filter (fun n => r*r ∣ n)
  have hnR : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hH : H N ≤ N := Nat.ceil_le.mpr (by
    calc (N:ℝ)^theta ≤ (N:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [theta])
         _ = _ := Real.rpow_one _)
  have hm {n : ℕ} (hn : n ∈ s) := mem_filter.mp hn
  have hsub : bad ⊆ (Ioc a N.sqrt).biUnion fibres := by
    intro n hn
    obtain ⟨hs,hns⟩ := mem_filter.mp hn
    have h := hm hs
    have hnN : n ≤ N := by have := mem_range.mp h.1; omega
    have hn0 : n ≠ 0 := by
      intro he
      obtain ⟨_,hu⟩ := h.2.2.1
      simp [he] at hu
      have hH' : (H N:ℝ) ≤ N := by exact_mod_cast hH
      linarith
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨r,hr,hr2⟩ := hns
    have hrf : r ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr,dvd_trans (dvd_mul_right r r) hr2,hn0⟩
    have har : a < r := by exact_mod_cast haN.trans_le (h.2.2.2.2 r hrf)
    exact mem_biUnion.mpr ⟨r,mem_Ioc.mpr ⟨har,Nat.le_sqrt.mpr
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hr2).trans hnN)⟩,mem_filter.mpr ⟨hs,hr2⟩⟩
  have hw (n : ℕ) (hn : n ∈ s) (m : ℕ) (hm' : m ∈ s) :
      (n:ℝ)-(m:ℝ) ≤ windowLength N := by
    have hn' := hm hn
    have hm'' := hm hm'
    obtain ⟨nl,_⟩ := hn'.2.2.1
    obtain ⟨_,mu⟩ := hm''.2.2.1
    rw [Nat.cast_sub (by have := mem_range.mp hn'.1; omega)] at nl
    rw [Nat.cast_sub (by have := mem_range.mp hm''.1; omega)] at mu
    unfold windowLength
    linarith
  have hlen : 0 ≤ windowLength N := by unfold windowLength; positivity
  have hf (r : ℕ) (hr : r ∈ Ioc a N.sqrt) :
      ((fibres r).card:ℝ) ≤ windowLength N*(1/(r:ℝ)^2)+1 := by
    have hrpos : 0 < r := by have := (mem_Ioc.mp hr).1; omega
    have t := count_multiples (s := fibres r) (Nat.mul_pos hrpos hrpos) hlen
      (fun n hn m hm' => hw n (mem_filter.mp hn).1 m (mem_filter.mp hm').1)
      (fun n hn => (mem_filter.mp hn).2)
    simpa [Nat.cast_mul,pow_two,div_eq_mul_inv] using t
  have hcnt := (card_le_card hsub).trans card_biUnion_le
  have hc : (bad.card:ℝ) ≤ ∑ r ∈ Ioc a N.sqrt, ((fibres r).card:ℝ) := by exact_mod_cast hcnt
  have hh := sum_le_sum hf
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  have hsq := MidpointWorkbench.sum_inv_sq_Ioc_le a N.sqrt ha
  have hcard : ((Ioc a N.sqrt).card:ℝ) ≤ N.sqrt := by
    exact_mod_cast (by simp [Nat.card_Ioc] : (Ioc a N.sqrt).card ≤ N.sqrt)
  have hpart := Finset.card_filter_add_card_filter_not (s := s) Squarefree
  rw [wideSeed_eq]
  change (s.card:ℝ) - ((s.filter Squarefree).card:ℝ) ≤ _
  have hp : ((s.filter Squarefree).card:ℝ) + bad.card = s.card := by exact_mod_cast hpart
  simp only [sum_const, nsmul_eq_mul, mul_one] at hh
  have ht : windowLength N*(∑ r ∈ Ioc a N.sqrt, 1/(r:ℝ)^2) ≤ windowLength N/((a:ℝ)-1) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hsq hlen
  linarith only [hp,hc,hh,hcard,ht]

private theorem log_sq_small (t η : ℝ) (ht : 0 < t) (he : 0 < η) :
    ∀ᶠ N : ℕ in Filter.atTop, (Real.log N)^2 ≤ η*(N:ℝ)^t := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 ht).comp_tendsto tendsto_natCast_atTop_atTop
  filter_upwards [h.def he] with N hN
  change ‖(Real.log N)^(2:ℝ)‖ ≤ η*‖(N:ℝ)^t‖ at hN
  simpa only [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) t)] using hN

theorem singular_constant_pos : 0 < 2*twinProduct := by
  let κ := 2*twinProduct
  have hκ : 0 < κ := by
    have h := U_pos (N := 2) (by decide)
    have hS : singularSeries 2 = κ := by
      have hnil : (2:ℕ).primeFactors.filter (2 < ·) = ∅ := by
        ext p
        simp [Nat.prime_two.primeFactors]
        omega
      simp [singularSeries,hnil,κ]
    by_contra! hz
    unfold U at h
    rw [hS] at h
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hz (by positivity)) (sq_nonneg _))) h
  exact hκ

theorem wide_loss_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (q : ℕ) [Fact q.Prime],
      ((wideSample N q).card:ℝ) - ((wideSeed N q).card:ℝ) ≤ ε*U N := by
  let κ := 2*twinProduct
  have hκ : 0 < κ := singular_constant_pos
  have h₁ := log_sq_small cutoff (ε*κ/8) (by norm_num [cutoff]) (by positivity)
  have h₂ := log_sq_small (theta-1/2) (ε*κ/16) (by norm_num [theta]) (by positivity)
  have ht := ((tendsto_rpow_atTop (by norm_num [cutoff] : 0 < cutoff)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 8
  filter_upwards [h₁,h₂,ht,Filter.eventually_ge_atTop (2:ℕ)] with N h1 h2 h8 hN
  intro q inst
  change 8 ≤ (N:ℝ)^cutoff at h8
  let a := ⌊(N:ℝ)^cutoff/2⌋₊
  have ha₁ : (a:ℝ) ≤ (N:ℝ)^cutoff/2 := Nat.floor_le (by positivity)
  have ha₂ : (N:ℝ)^cutoff/2 < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have ha : 2 ≤ a := by exact_mod_cast (show (2:ℝ) ≤ a by linarith)
  have hcut := wide_square_loss N q a hN ha (by linarith)
  have hL : 0 < (Real.log N)^2 := sq_pos_of_pos (Real.log_pos (by exact_mod_cast hN : (1:ℝ)<N))
  have hA : 0 < (a:ℝ)-1 := by linarith
  have hz : 0 ≤ windowLength N := by unfold windowLength; positivity
  have hhead : (Real.log N)^2 ≤ (ε*κ/2)*((a:ℝ)-1) := by
    apply h1.trans
    nlinarith only [mul_le_mul_of_nonneg_left
      (show (N:ℝ)^cutoff ≤ 4*((a:ℝ)-1) by linarith) (show 0 ≤ ε*κ/8 by positivity)]
  have hfirst : (windowLength N/((a:ℝ)-1))*(Real.log N)^2 ≤ ε*κ/2*windowLength N := by
    apply (le_trans (mul_le_mul_of_nonneg_left hhead (div_nonneg hz hA.le)))
    field_simp
    linarith
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs : (N.sqrt:ℝ) ≤ (N:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt (by positivity) hn.le |>.2
    exact_mod_cast (by simpa [pow_two] using Nat.sqrt_le N : N.sqrt^2 ≤ N)
  have hprod : (N:ℝ)^(1/2:ℝ)*(N:ℝ)^(theta-1/2) = (N:ℝ)^theta := by
    rw [← Real.rpow_add hn]; congr 1; ring
  have hpow : (N:ℝ)^theta ≤ H N := Nat.le_ceil _
  have hlast : (N.sqrt:ℝ)*(Real.log N)^2 ≤ ε*κ/2*windowLength N := by
    calc
      _ ≤ (N:ℝ)^(1/2:ℝ)*((ε*κ/16)*(N:ℝ)^(theta-1/2)) :=
        mul_le_mul hs h2 hL.le (by positivity)
      _ = ε*κ/16*(N:ℝ)^theta := by rw [← hprod]; ring
      _ ≤ _ := by unfold windowLength; linarith only [mul_le_mul_of_nonneg_left hpow
                                      (show 0 ≤ ε*κ/16 by positivity)]
  have hS := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (singular_series_lower N) he.le) hz
  change ε*κ*windowLength N ≤ ε*singularSeries N*windowLength N at hS
  rw [show ε*U N = (ε*singularSeries N*windowLength N)/(Real.log N)^2 by
    unfold U windowLength; ring]
  apply (le_div_iff₀ hL).2
  have hc := mul_le_mul_of_nonneg_right hcut hL.le
  rw [add_mul] at hc
  linarith only [hc,hfirst,hlast,hS]


end
end SignedDebit
