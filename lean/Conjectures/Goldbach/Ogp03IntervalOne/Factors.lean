import Mathlib
import Conjectures.Goldbach.Ogp03IntervalOne.Gcd

open Finset Filter Topology ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace Ogp

open ASingle ArithmeticFunction ChowlaCore
open scoped ArithmeticFunction.Moebius

structure Bdd (G : ℕ → ℂ) : Prop where
  bd : ∀ n, ‖G n‖ ≤ 1
  unit : G 1 = 1
  mul : ∀ m n : ℕ, m.Coprime n → G (m*n) = G m * G n

def Matches (z : ℕ) (G : ℕ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → z < p → G p = -1

lemma prod_rough {z : ℕ} {G : ℕ → ℂ} (hG : Bdd G) (hm : Matches z G)
    (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ z < p) :
    G (∏ p ∈ S, p) = ((moebius (∏ p ∈ S, p) : ℤ) : ℂ) := by
  induction S using Finset.induction_on with
  | empty => simp [hG.unit]
  | @insert p S hps ih =>
    obtain ⟨hp,hz⟩ := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ S, q.Prime ∧ z < q := fun q hq => hs q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hs' q hq).1).mpr (by rintro rfl;exact hps hq)
    rw [prod_insert hps,hG.mul _ _ hc,hm p hp hz,ih hs',
      isMultiplicative_moebius.map_mul_of_coprime hc,moebius_apply_prime hp]
    push_cast
    rfl

lemma on_rough {z r : ℕ} {G : ℕ → ℂ} (hG : Bdd G) (hm : Matches z G)
    (hr : isRough z r) (hs : Squarefree r) : G r = ((moebius r : ℤ) : ℂ) := by
  have he := prod_rough hG hm r.primeFactors fun p hp =>
    ⟨(Nat.mem_primeFactors.mp hp).1,hr.2 p hp⟩
  rwa [Nat.prod_primeFactors_of_squarefree hs] at he

lemma factors {z h : ℕ} {G : ℕ → ℂ} (hG : Bdd G) (hm : Matches z G) (hh : h ≤ z) :
    Uniform z h G := by
  intro d hd
  have hd1 := Nat.pos_of_mem_divisors hd
  have hds : isSmooth z d := by
    refine ⟨hd1,fun p hp => ?_⟩
    exact (Nat.le_of_dvd hd1 (Nat.mem_primeFactors.mp hp).2.1).trans
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1).trans hh)
  refine ⟨fun n => hG.bd _,?_⟩
  intro n hn hx
  let s := smoothPart z n
  let r := roughPart z n
  have hr : isRough z r := roughPart_isRough z n
  have hsr : s * r = n := smoothPart_mul_roughPart z n hn
  have hcop : (d*s).Coprime r := (coprime_of_isSmooth_isRough hds hr).mul_left
    (coprime_of_isSmooth_isRough (smoothPart_isSmooth z n) hr)
  change G (d*n) = G (d*s) * ((moebius r : ℤ) : ℂ)
  rw [← on_rough hG hm hr hx,← hG.mul _ _ hcop,mul_assoc,hsr]

lemma shift_below {ε B : ℝ} (he : 0 < ε) (he1 : ε < 1) (hb : 0 < B) :
    ∀ᶠ H : ℕ in atTop, ∀ h, 1 ≤ h → h ∣ H → (h:ℝ) ≤ (Real.log H)^B →
      h ≤ bigZ ε H ∧ ∀ j < poolB ε H, ∀ p ∈ poolH ε H j, p ≤ bigZ ε H := by
  filter_upwards [ASingle.TI.fund_pool he he1 hb zero_lt_one,big_lower he he1,
    log_up.eventually_ge_atTop 1] with H hf ⟨_,hz,_⟩ hl h hh hd hh'
  have hl0 := zero_le_one.trans hl
  have hv : ASingle.TI.Valid B H H h := by
    refine ⟨hh,hd,hh',?_,le_rfl⟩
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  obtain ⟨_,_,hhz,_,hp⟩ := hf H h hv
  exact ⟨hhz.trans hz,fun j hj p h => (hp j hj p h).2.2.2.trans hz⟩

end Ogp
end
