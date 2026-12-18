import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointMarkedSharp.MidpointMarkedSharp

/-
SPDX-License-Identifier: MIT
Adapted from MidpointEuler and MidpointLocalDensity by Yanhao Huang and contributors.
Source  https://github.com/Marscarponetomako/goldbach-chen-window/blob/cb9da13f0af6d4e7a08c658a022ef6ef2ed5363d/lean/midpoint-window/MidpointLocalDensity.lean
Adapted for Goldbach Proofs.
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

namespace SignedDebit.Euler
open Finset Filter MidpointWindow MidpointRows MidpointSeed
open scoped Classical Topology
noncomputable section

def odd (X : ℝ) := (range ⌈X⌉₊).filter fun p : ℕ => p.Prime ∧ 2 < p

lemma mem_odd {X : ℝ} {p : ℕ} : p ∈ odd X ↔ p.Prime ∧ 2 < p ∧ (p:ℝ) < X := by
  rw [odd, mem_filter, mem_range, Nat.lt_ceil]
  tauto

def carrier (N q : ℕ) (X : ℝ) := (odd X).filter fun p => ¬p ∣ N*q

def lost (N : ℕ) (X : ℝ) :=
  (N.primeFactors.filter (2 < ·)).filter fun p : ℕ => X ≤ (p:ℝ)

private theorem odd_factor {p : ℕ} (hp : 2 < p) :
    0 < localFactor p ∧ localFactor p*MidpointSeed.correction p=1 ∧
    (1-1/(p:ℝ))*pairFactor p=localFactor p := by
  have h : (2:ℝ)<p := by exact_mod_cast hp
  have hp₀ : (p:ℝ) ≠ 0 := by linarith
  have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
  have h₂ : (p:ℝ)-2 ≠ 0 := by linarith
  unfold localFactor MidpointSeed.correction pairFactor
  refine ⟨sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)),?_,?_⟩ <;>
    field_simp <;> ring

private theorem corr_cancel (P : Finset ℕ) (f g : ℕ → ℝ)
    (h : ∀ p ∈ P, f p*g p=1) : (∏ p ∈ P, f p)*(∏ p ∈ P, g p)=1 := by
  rw [←prod_mul_distrib]
  exact prod_eq_one h

theorem decompose {N q : ℕ} [Fact q.Prime] {X : ℝ} (hN : 0 < N)
    (hq : q ∈ odd X) (hqn : ¬q ∣ N) :
    (∏ p ∈ carrier N q X, localFactor p) * localFactor q =
      (∏ p ∈ odd X, (1-1/(p:ℝ))) * (∏ p ∈ odd X, pairFactor p) *
      (∏ p ∈ N.primeFactors.filter (2 < ·), MidpointSeed.correction p) *
      ∏ p ∈ lost N X, localFactor p := by
  let P := odd X
  let A := P.filter (fun p => ¬p ∣ N)
  let F := N.primeFactors.filter (2 < ·)
  let S := P.filter (fun p => p ∣ N)
  let T := lost N X
  have hp {p : ℕ} (h : p ∈ P) : p.Prime ∧ 2 < p :=
    ⟨(mem_odd.mp h).1,(mem_odd.mp h).2.1⟩
  have hA : q ∈ A := mem_filter.mpr ⟨hq,hqn⟩
  have hactive : carrier N q X = A.erase q := by
    ext p
    simp only [carrier,mem_filter,mem_erase,A]
    constructor
    · rintro ⟨h,hn⟩
      exact ⟨fun e => hn (e ▸ dvd_mul_left q N),h,fun hd => hn (dvd_mul_of_dvd_left hd q)⟩
    · rintro ⟨hne,h,hnd⟩
      refine ⟨h,fun hd => ?_⟩
      rcases (hp h).1.dvd_mul.mp hd with h'|h'
      · exact hnd h'
      · exact hne ((Nat.prime_dvd_prime_iff_eq (hp h).1 Fact.out).mp h')
  have hST : S = F.filter (fun p : ℕ => (p:ℝ) < X) := by
    ext p
    change p ∈ (odd X).filter _ ↔ _
    simp only [F,mem_filter,mem_odd,Nat.mem_primeFactors,hN.ne',ne_eq,not_false_eq_true]
    tauto
  have hsplit : (∏ p ∈ S, MidpointSeed.correction p)*(∏ p ∈ T, MidpointSeed.correction p) = ∏ p ∈ F, MidpointSeed.correction p := by
    simpa only [hST,T,lost,not_lt,F] using
      prod_filter_mul_prod_filter_not F (fun p : ℕ => (p:ℝ)<X) MidpointSeed.correction
  have hsplit' : (∏ p ∈ S, localFactor p)*(∏ p ∈ A, localFactor p) = ∏ p ∈ P, localFactor p :=
    prod_filter_mul_prod_filter_not P (fun p => p ∣ N) _
  have hs := corr_cancel S localFactor MidpointSeed.correction (fun p ht => (odd_factor (hp (mem_filter.mp ht).1).2).2.1)
  have ht := corr_cancel T localFactor MidpointSeed.correction (fun p h => (odd_factor (mem_filter.mp (mem_filter.mp h).1).2).2.1)
  have hbase : (∏ p ∈ P, (1-1/(p:ℝ)))*(∏ p ∈ P, pairFactor p) = ∏ p ∈ P, localFactor p := by
    rw [←prod_mul_distrib]
    exact prod_congr rfl fun p h => (odd_factor (hp h).2).2.2
  change _ = (∏ p ∈ P, (1-1/(p:ℝ)))*(∏ p ∈ P, pairFactor p)*(∏ p ∈ F, MidpointSeed.correction p)*∏ p ∈ T, localFactor p
  rw [hactive,mul_comm _ (localFactor q),mul_prod_erase _ _ hA,hbase,←hsplit,←hsplit']
  linear_combination -(∏ p ∈ A, localFactor p) * (∏ p ∈ T, MidpointSeed.correction p) * (∏ p ∈ T, localFactor p) * hs -
    (∏ p ∈ A, localFactor p) * ht

theorem lost_card {N : ℕ} {X : ℝ} (hX : (N:ℝ)^(1/20:ℝ) ≤ X) (hN : 2 ≤ N) : (lost N X).card ≤ 20 := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have hsub : lost N X ⊆ N.primeFactors :=
    fun p h => (mem_filter.mp (mem_filter.mp h).1).1
  have hdvd : (lost N X).prod id ∣ N := dvd_trans
    (Finset.prod_dvd_prod_of_subset _ _ id hsub) (Nat.prod_primeFactors_dvd N)
  have hprod : ∏ p ∈ lost N X, (p:ℝ) ≤ N := by
    rw [←Nat.cast_prod]
    exact_mod_cast (Nat.le_of_dvd (show 0<N by omega) hdvd)
  have hl : ((N:ℝ)^(1/20:ℝ))^(lost N X).card ≤ (N:ℝ) := by
    have hh := Finset.prod_le_prod₀ (s := lost N X) (f := fun _ => (N:ℝ)^(1/20:ℝ))
      (g := fun p : ℕ => (p:ℝ)) (fun _ _ => Real.rpow_nonneg hp.le _)
      (fun p h => hX.trans (mem_filter.mp h).2)
    simpa using hh.trans hprod
  by_contra! h
  have h21 := pow_le_pow_right₀ (Real.one_le_rpow hn.le (by norm_num : 0 ≤ (1/20:ℝ)))
    (show 21 ≤ (lost N X).card by omega)
  have hh : 1 < (1/20:ℝ)*(21:ℕ) := by norm_num
  have hh' := Real.rpow_lt_rpow_of_exponent_lt hn hh
  rw [Real.rpow_one,Real.rpow_mul hp.le,Real.rpow_natCast] at hh'
  linarith


private abbrev OddPrime := {p : ℕ // p.Prime ∧ 2 < p}

lemma twin_limit : Tendsto (fun X : ℝ => ∏ p ∈ odd X, pairFactor p) atTop (𝓝 twinProduct) := by
  let f := fun p : OddPrime => 1/((p.val:ℝ)-1)^2
  have hinj : Function.Injective (fun p : OddPrime => p.val-1) := by
    intro p q h
    apply Subtype.ext
    change p.val - 1 = q.val - 1 at h
    have := p.property.2
    have := q.property.2
    omega
  have hs : Summable f := by
    apply ((Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).comp_injective hinj).congr
    intro p
    have hp : 1 ≤ p.val := by have := p.property.2; omega
    simp [f,Nat.cast_sub hp]
  have hm : Multipliable (fun p : OddPrime => pairFactor p.val) := by
    simpa only [pairFactor,f,sub_eq_add_neg,Pi.neg_apply] using Real.multipliable_one_add_of_summable hs.neg
  let emb : OddPrime ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  let T := fun X => (odd X).preimage emb (fun _ _ _ _ h => emb.injective h)
  have ht : Tendsto T atTop atTop := by
    apply tendsto_atTop.mpr
    intro S
    have hev : ∀ᶠ X : ℝ in atTop, ∀ p ∈ S, (p.val:ℝ) < X :=
      (eventually_all_finset S).mpr fun p _ => eventually_gt_atTop _
    filter_upwards [hev] with X h
    intro p hp
    exact mem_preimage.mpr (mem_odd.mpr ⟨p.property.1,p.property.2,h p hp⟩)
  apply (hm.hasProd.comp ht).congr
  intro X
  dsimp only [Function.comp_def,T]
  symm
  apply (show (∏ p ∈ odd X, pairFactor p) =
       ∏ p ∈ (T X).map emb, pairFactor p from ?_).trans
  · unfold T; rw [prod_map]
    rfl
  · congr 1
    ext p
    unfold T; rw [Finset.mem_map]
    exact ⟨fun hp => ⟨⟨p,(mem_odd.mp hp).1,(mem_odd.mp hp).2.1⟩,mem_preimage.mpr hp,rfl⟩,
      fun ⟨q,hq,he⟩ => he ▸ mem_preimage.mp hq⟩

end
end SignedDebit.Euler
