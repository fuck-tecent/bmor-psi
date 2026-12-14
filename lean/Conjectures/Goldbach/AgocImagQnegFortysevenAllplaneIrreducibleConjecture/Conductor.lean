import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Block
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23Count

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Conductor.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Real

theorem ball_count : ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → ((ball x).card:ℝ) ≤ C*x := by
  obtain ⟨C,hC,h⟩ := CMGold.NP.card_idealBall_le K
  refine ⟨C,hC,fun x hx => (h ⌊x⌋₊).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Nat.floor_le hx) (zero_le_one.trans hC)

namespace Residues

variable {s t : Finset Idl} {p : Idl} {U : Finset (Finset Idl)}
    {C T L a b l : ℝ}

theorem Primes.mem (hs : Primes s) (hp : Prime p) : p ∣ md s ↔ p ∈ s := by
  refine ⟨?_,fun h => dvd_prod_of_mem id h⟩
  intro h
  obtain ⟨q,hq,hd⟩ := hp.exists_mem_finset_dvd (f:=id) h
  have e : p = q := associated_iff_eq.mp (hp.irreducible.associated_of_dvd (hs q hq).irreducible hd)
  exact e.symm ▸ hq

theorem md_inj (hs : Primes s) (ht : Primes t) (h : md s = md t) : s = t := by
  ext p
  by_cases hp : Prime p
  · rw [← hs.mem hp,← ht.mem hp,h]
  · exact iff_of_false (fun he => hp (hs _ he)) (fun he => hp (ht _ he))

theorem md_log (hs : Primes s) : ell (md s) = ∑ p ∈ s, ell p := by
  rw [md,ell,mass_prod,log_prod (fun p hp => (mass_pos (hs p hp).ne_zero).ne')]
  rfl

theorem Block.card (h : Block U T) (ht : 1 ≤ T) (hc : C ≤ T)
    (hb : ∀ x : ℝ, 0 ≤ x → ((ball x).card:ℝ) ≤ C*x) :
    (U.card:ℝ) ≤ T^3 := by
  have ht₀ := zero_le_one.trans ht
  have hh : (U.card:ℝ) ≤ (ball T).card := by
    apply Nat.cast_le.mpr
    exact card_le_card_of_injOn md (fun s hs => (mem_ball ht₀).mpr
      ⟨(h.primes s hs).nz,h.high s hs⟩)
      (fun s hs t ht => md_inj (h.primes s hs) (h.primes t ht))
  refine (hh.trans (hb T ht₀)).trans ?_
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (hc.trans (by nlinarith)) ht₀

theorem log_wide (h₁ : L/3 ≤ a) (h₂ : L/3 ≤ b) (h₃ : 395/100*L ≤ a+b)
    (h₄ : l ≤ 3932/1000*L) (h₅ : 40000 ≤ exp (l/10000)) :
    Wide (exp a) (exp b) (exp l) (exp (l/10000)) := by
  have hl : 0 ≤ l/10000 := one_le_exp_iff.mp (by linarith)
  constructor
  · exact h₅
  · rw [← exp_nat_mul,exp_le_exp]; push_cast; linarith
  · rw [← exp_nat_mul,exp_le_exp]; push_cast; linarith
  · rw [← exp_nat_mul,exp_le_exp]; push_cast; linarith
  · rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]; push_cast; linarith
  · rw [← exp_nat_mul,exp_le_exp]; push_cast; linarith

def toll (s : Finset Idl) : ℝ := 256^s.card

theorem toll_nonneg (s : Finset Idl) : 0 ≤ toll s := by unfold toll; positivity

theorem toll_le (hs : Primes s) (hh : ∀ p ∈ s, 100000 ≤ ell p) :
    toll s ≤ exp (ell (md s) / 10000) := by
  have he : (256:ℝ) ≤ exp 10 := by
    have h₁ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    have h₂ := pow_le_pow_left₀ (by norm_num) h₁ 10
    rw [← exp_nat_mul] at h₂
    norm_num at h₂
    linarith
  refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 256) he s.card).trans ?_
  rw [← exp_nat_mul, exp_le_exp,md_log hs]
  have ht := sum_le_sum (s:=s) hh
  rw [sum_const,nsmul_eq_mul] at ht
  linarith

theorem toll_union : toll (s ∪ t) ≤ toll s * toll t := by
  unfold toll
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (card_union_le ..)

end Residues
end Disc47
