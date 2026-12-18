import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Density
import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Normalization
import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Suzuki

/-
SPDX-License-Identifier: MIT
https://github.com/Marscarponetomako/goldbach-chen-window/blob/cb9da13f0af6d4e7a08c658a022ef6ef2ed5363d/lean/midpoint-window/MidpointSharpRosser.lean
Adapted for Goldbach.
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


namespace SignedDebit.Sieve
open MathlibNt.SieveTheory MathlibNt.SieveTheory.SwitchingPrinciple
open Finset Filter MidpointSeed MidpointWindow MidpointRows Euler
open scoped Classical Topology
noncomputable section

private def localNu : ArithmeticFunction ℝ := ⟨fun d => ((d.totient:ℝ))⁻¹,by simp⟩
private theorem localNu_prime {p : ℕ} (hp : p.Prime) : localNu p = 1/((p:ℝ)-1) := by
  change ((p.totient:ℝ))⁻¹ = _
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one,one_div]


private theorem active_mem {N q p : ℕ} {X : ℝ} (hp : p ∈ carrier N q X) :
    p.Prime ∧ 2<p ∧ (p:ℝ)<X := mem_odd.mp (mem_filter.mp hp).1

private theorem active_factors (N q : ℕ) (X : ℝ) :
    ((carrier N q X).prod id).primeFactors = carrier N q X :=
  Nat.primeFactors_prod (fun _ h => (active_mem h).1)

private def midpointSieve (N q : ℕ) (X : ℝ) : BoundingSieve where
  support := ∅
  prodPrimes := (carrier N q X).prod id
  prodPrimes_squarefree := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp r hr h
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (active_mem hp).1 (active_mem hr).1).mpr h)
    · intro p hp; exact (active_mem hp).1.squarefree
  weights _ := 1
  weights_nonneg _ := zero_le_one
  totalMass := primeMass N
  nu := localNu
  nu_mult := by
    constructor
    · simp [localNu]
    · intro m n h
      change ((Nat.totient (m*n):ℝ))⁻¹ = ((m.totient:ℝ))⁻¹*((n.totient:ℝ))⁻¹
      rw [Nat.totient_mul h,Nat.cast_mul,mul_inv_rev,mul_comm]
  nu_pos_of_prime p hp _ := by
    rw [localNu_prime hp]
    have : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    positivity
  nu_lt_one_of_prime p hp hd := by
    have hn : 0 < (carrier N q X).prod id := prod_pos fun r hr => (active_mem hr).1.pos
    have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩
    rw [active_factors] at hm
    have ht : (2:ℝ)<p := by exact_mod_cast (active_mem hm).2.1
    rw [localNu_prime hp]
    exact (div_lt_one (by linarith)).mpr (by linarith)

theorem dim :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ N q : ℕ, ∀ X a b : ℝ, 2 ≤ a → a ≤ b →
    ∏ p ∈ (carrier N q X).filter (fun p : ℕ => a ≤ (p:ℝ) ∧ (p:ℝ) < b),
      (localFactor p)⁻¹ ≤ Real.log b/Real.log a*(1+K/Real.log a) := by
  obtain ⟨K,hK,h⟩ := MidpointWorkbench.RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 K,le_max_left ..,?_⟩
  intro N q X a b ha hab
  let P := (carrier N q X).filter (fun p : ℕ => a ≤ (p:ℝ) ∧ (p:ℝ) < b)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2 < p := by
    have hh := active_mem (mem_filter.mp hp).1
    exact ⟨hh.1,hh.2.1⟩
  have h' := h P hP a b ha hab (fun p hp => (mem_filter.mp hp).2)
  have hl : 0 < Real.log a := Real.log_pos (by linarith)
  have hb : 0 < Real.log b := Real.log_pos (by linarith)
  exact h'.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right (le_max_right 2 K) hl.le)) (div_nonneg hb.le hl.le))

private theorem sieve_local {K : ℝ}
    (h : ∀ N q : ℕ, ∀ X a b : ℝ, 2 ≤ a → a ≤ b →
      ∏ p ∈ (carrier N q X).filter (fun p : ℕ => a ≤ (p:ℝ) ∧ (p:ℝ)<b), (localFactor p)⁻¹ ≤
      Real.log b / Real.log a * (1+K/Real.log a)) (N q : ℕ) (X : ℝ) :
    HasDimensionOneLocalProductBound (midpointSieve N q X) K := by
  intro a b ha hab
  change (∏ p ∈ ((carrier N q X).prod id).primeFactors.filter _, (1-localNu p)⁻¹) ≤ _
  rw [active_factors]
  refine le_trans (le_of_eq (prod_congr rfl fun p hp => ?_)) (h N q X a b ha hab)
  rw [localNu_prime (active_mem (mem_filter.mp hp).1).1]; rfl

private theorem totient_prime_set (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    (t.prod id).totient = ∏ p ∈ t, (p-1) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p t hpt ih =>
    have hp := ht p (mem_insert_self _ _)
    have hs : ∀ r ∈ t, r.Prime := fun r hr => ht r (mem_insert_of_mem hr)
    have hc : p.Coprime (t.prod id) := Nat.coprime_prod_right_iff.mpr (fun r hr =>
      (Nat.coprime_primes hp (hs r hr)).mpr (fun e => hpt (by simpa only [e] using hr)))
    simp only [prod_insert hpt,id_eq]
    change (p * t.prod id).totient = (p-1) * ∏ r ∈ t, (r-1)
    rw [Nat.totient_mul hc,Nat.totient_prime hp,ih hs]

lemma density_formula {N q D : ℕ} {X : ℝ} (hev : Even N) (hX : X ≤ N)
    (v : Finset ℕ → ℝ) (hv : ∀ s : Finset ℕ, D ≤ s.prod id → v s = 0) :
    density N q D X v =
      ∑ s ∈ (carrier N q X).powerset, v s * ∏ p ∈ s, localNu p := by
  have hsets : (subsets N D X).filter (fun t => (t.prod id).Coprime (N*q)) =
      (carrier N q X).powerset.filter (fun t => t.prod id < D) := by
    ext t
    simp only [subsets,mem_filter,mem_powerset,Nat.coprime_prod_left_iff,id_eq]
    constructor
    · rintro ⟨⟨ht,hd⟩,hc⟩
      refine ⟨fun p hp => ?_,hd⟩
      have hpr := (mem_filter.mp (ht hp)).2.1
      have hn := hpr.coprime_iff_not_dvd.mp (hc p hp)
      have hn₂ : p≠2 := fun e => hn (e ▸ dvd_mul_of_dvd_left (even_iff_two_dvd.mp hev) q)
      exact mem_filter.mpr ⟨mem_odd.mpr ⟨hpr,by have := hpr.two_le; omega,
        (mem_filter.mp (ht hp)).2.2⟩,hn⟩
    · rintro ⟨ht,hd⟩
      refine ⟨⟨fun p hp => ?_,hd⟩,
        fun p hp => (active_mem (ht hp)).1.coprime_iff_not_dvd.mpr (mem_filter.mp (ht hp)).2⟩
      obtain ⟨hpr,_,hl⟩ := active_mem (ht hp)
      have hpn : p < N := by exact_mod_cast hl.trans_le hX
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),hpr,hl⟩
  unfold density
  simp only [mul_ite,mul_zero,← sum_filter]
  rw [hsets,Finset.sum_filter]
  apply sum_congr rfl
  intro t ht
  by_cases hd : t.prod id < D
  · rw [ite_eq_left hd]
    have hp : ∀ p ∈ t, p.Prime := fun p h => (active_mem (mem_powerset.mp ht h)).1
    rw [totient_prime_set t hp,Nat.cast_prod,one_div,← prod_inv_distrib]
    congr 1
    apply prod_congr rfl
    intro p h
    change _ = ((p.totient:ℝ))⁻¹
    rw [Nat.totient_prime (hp p h)]
  · rw [ite_eq_right hd,hv t (not_lt.mp hd),zero_mul]

def V (N q : ℕ) (X : ℝ) := ∏ p ∈ carrier N q X, localFactor p

private lemma V_eq (N q : ℕ) (X : ℝ) :
    ∏ p ∈ (midpointSieve N q X).prodPrimes.primeFactors,
      (1-(midpointSieve N q X).nu p) = V N q X := by
  change (∏ p ∈ ((carrier N q X).prod id).primeFactors, (1-localNu p)) = _
  rw [active_factors]
  apply prod_congr rfl
  intro p hp
  rw [localNu_prime (active_mem hp).1]
  rfl

def bigF (s : ℝ) :=
  if s ≤ 3 then 2 * Real.exp Real.eulerMascheroniConstant / s
  else 2 * Real.exp Real.eulerMascheroniConstant / s *
    (1 + ∫ t in (2:ℝ)..(s-1), Real.log (t-1)/t)

lemma upper_density {ε : ℝ} (he : 0 < ε) :
    ∃ X₀ : ℝ, ∀ N q : ℕ, Even N → ∀ X : ℝ, X₀ ≤ X → X ≤ N → ∀ D : ℕ,
      ∀ Δ s : ℝ, 0 < Δ → D = ⌊Δ⌋₊+1 → s = Real.log Δ / Real.log X → 3/2 ≤ s → s ≤ 4 →
        density N q D X (upperRosserSetWeight D) ≤ (bigF s+ε)*V N q X := by
  obtain ⟨K,hK,h⟩ := dim
  obtain ⟨Z,hZ⟩ := Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity K ε (by linarith) he
  refine ⟨max Z 2,?_⟩
  intro N q hev X hX hu D Δ s hΔ hD hs h1 h2
  subst D
  have hf : (midpointSieve N q X).prodPrimes.primeFactors = carrier N q X := active_factors N q X
  have ht := hZ (midpointSieve N q X) X Δ s ((le_max_left ..).trans hX) ((le_max_right ..).trans hX)
    hΔ (sieve_local h N q X) (by rw [hf]; exact fun p hp => (active_mem hp).2.2.le) hs h1 h2
  rw [LinearSieve.mainSum_upperRosserWeight_eq_setDensitySum,V_eq,hf] at ht
  rw [density_formula hev hu _ (fun t ht => by unfold upperRosserSetWeight
                                               rw [ite_eq_right (fun e => not_lt.mpr ht e.1)])]
  exact ht

lemma lower_density {ε : ℝ} (he : 0 < ε) :
    ∃ D₀ : ℕ, ∀ N q : ℕ, Even N → ∀ X : ℝ, 2 ≤ X → X ≤ N → ∀ D ≥ D₀,
      ∀ s : ℝ, 2 ≤ s → s ≤ 4 → X ≤ (D:ℝ)^(1/s) →
      (firstFactor s-ε)*V N q X ≤ density N q D X (MidpointWorkbench.lowerRosserSetWeight D) := by
  obtain ⟨K,hK,h⟩ := dim
  obtain ⟨D₀,hD⟩ := lower_window hK he
  refine ⟨D₀,?_⟩
  intro N q hev X hX hu D hd s h1 h2 hx
  let Z := ⌈(D:ℝ)^(1/s)⌉₊
  have hz := hx.trans (Nat.le_ceil _)
  have hf : (midpointSieve N q X).prodPrimes.primeFactors = carrier N q X := active_factors N q X
  have ht := hD D hd s h1 h2 (midpointSieve N q X) (sieve_local h N q X)
    (by exact_mod_cast hX.trans hz)
  dsimp only [suzukiVProduct,suzukiSupportedBelow] at ht
  rw [show ((midpointSieve N q X).prodPrimes.primeFactors.filter (fun p : ℕ => (p:ℝ) < Z)) =
      (midpointSieve N q X).prodPrimes.primeFactors by
        rw [hf]; exact filter_eq_self.mpr fun p hp => (active_mem hp).2.2.trans_le hz,
    V_eq,hf,filter_eq_self.mpr (show ∀ p ∈ carrier N q X, p < Z from
      fun p hp => by exact_mod_cast (active_mem hp).2.2.trans_le hz)] at ht
  rw [density_formula hev hu _ (fun t ht => by unfold MidpointWorkbench.lowerRosserSetWeight
                                               rw [ite_eq_right (fun e => not_lt.mpr ht e.1)])]
  exact ht

end
end SignedDebit.Sieve
