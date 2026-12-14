import Mathlib
import Main
import Conjectures.Goldbach.Ogp03IntervalOne
import Conjectures.Goldbach.Anon03Double

/-!
SPDX-License-Identifier: Apache-2.0
The two-sided split follows Goldbach-Proofs, Anon03Double.Outer.
The previously missed condition is a bounded factor on the smooth
coefficient since the prime pools are below the roughness threshold.
This remains true on every gcd fiber since the shift divides H.
-/

open Finset Filter ASingle ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace Ogp

def missed (ε : ℝ) (H k : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if ¬ Typical ε H k n then f n else 0

lemma uniform_missed {ε : ℝ} {z h H : ℕ} (hd : h ∣ H)
    (hp : ∀ j < poolB ε H, ∀ p ∈ poolH ε H j, p ≤ z)
    {f : ℕ → ℂ} (hf : Uniform z h f) (k : ℕ) :
    Uniform z h (missed ε H k f) := by
  intro g hg
  have hG := hf g hg
  have hgd : g ∣ H := (Nat.mem_divisors.mp hg).1.trans hd
  refine ⟨fun n => ?_,?_⟩
  · unfold missed
    split
    · exact hG.bd n
    · simp
  · intro n hn hsq
    have hm (m : ℕ) : Typical ε H k (g * m) ↔ Typical ε H k m := by
      simp only [Typical, ChowlaLiouvilleTop.hitH_mul_of_dvd_H hgd]
    have ht := ChowlaLiouvilleTop.typ_smooth_rough_iff (k:=k)
      (s:=ChowlaCore.smoothPart z n) hp (ChowlaCore.roughPart_isRough z n)
    rw [ChowlaCore.smoothPart_mul_roughPart z n hn] at ht
    have ht : Typical ε H k n ↔ Typical ε H k (ChowlaCore.smoothPart z n) := ht
    have he := hG.fac n hn hsq
    simp only [missed,hm,ht,ite_mul,zero_mul,he]

theorem rate_both : Rate true 1 := by
  intro ε B D he he' hB hD
  have he1 : ε < 1 := by linarith
  obtain ⟨k,k',_,_,hpr⟩ := progress he he1 hB (show 0 < D+B+1 by positivity)
  filter_upwards [hpr,ADouble.atypical he he1 hB hD k k',shift_below he he1 hB,
    log_up.eventually_ge_atTop 1] with H hp hb hz hl L a T q b h ha hend ht hh hd hh' hq hq'
      f g hf hg hm
  let E := (T:ℝ) / q * L^(-1+ε)
  have hl' : 1 ≤ L := hl
  have heq : (H:ℝ) / L^(D+B+1) ≤ E :=
    pay hl' (by positivity) ht (Nat.cast_pos.mpr hq) hq' le_rfl he
  have he' : (T:ℝ) / q * L^(-1+7*ε/8) ≤ E :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl' (by linarith)) (by positivity)
  obtain ⟨hhz,hpool⟩ := hz h hh hd hh'
  have hw := hp a T q b h ha hend hh hd hh' hq hq'
  change Matches _ f ∧ Matches _ g at hm
  have hf' := uniform_missed hd hpool (factors hf hm.1 hhz) k
  let S := (Ico a (a+T)).filter fun n => n % q = b % q
  let P := Typical ε H k
  let Q := fun n => Typical ε H k' (n+h)
  let U := S.filter (fun n => ¬ P n)
  let F := fun n => f n * g (n+h)
  have hmain : ‖∑ n ∈ S.filter P, F n‖ ≤ 2*E :=
    (hw g f (factors hg hm.2 hhz) hf).1.trans (mul_le_mul_of_nonneg_left heq (by norm_num))
  have hnext : ‖∑ n ∈ U.filter Q, F n‖ ≤ 2*E := by
    have hcomm : U.filter Q = (S.filter Q).filter (fun n => ¬ P n) := by
      ext n
      simp only [U,mem_filter,and_right_comm]
    have hsum : (∑ n ∈ U.filter Q, F n) =
        ∑ n ∈ S.filter Q, missed ε H k f n * g (n+h) := by
      rw [hcomm,sum_filter]
      simp only [F,missed,P,ite_mul,zero_mul]
    rw [hsum]
    exact (hw _ g hf' hg).2.trans (mul_le_mul_of_nonneg_left heq (by norm_num))
  have hlast : ‖∑ n ∈ U.filter (fun n => ¬ Q n), F n‖ ≤ E := by
    refine (trivial_prod _ hf hg h).trans ?_
    simp only [U,S,P,Q,filter_filter]
    exact (hb a T q b h hh hh' hq hq' ht (by omega)).trans he'
  change ‖∑ n ∈ S, F n‖ ≤ 5*E
  rw [← sum_filter_add_sum_filter_not S P]
  refine (norm_add_le _ _).trans ?_
  change _ + ‖∑ n ∈ U, F n‖ ≤ _
  rw [← sum_filter_add_sum_filter_not U Q]
  exact (add_le_add hmain ((norm_add_le _ _).trans (add_le_add hnext hlast))).trans_eq
    (by ring)

end Ogp
end

theorem Conjectures.Goldbach.Ogp03IntervalBoth : (by
  classical
  exact
    let B := fun f : ℕ → ℂ => (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b
    ∀ D K δ ε : ℝ, 0 < D → 0 < K → 0 < δ → δ < 1 → 0 < ε → ε < 1/2 →
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ (X : ℝ) (h b : ℤ) (q : ℕ) (f g : ℕ → ℂ),
    X₀ ≤ X → B f → B g → f 1 = 1 → g 1 = 1 →
    let L := Real.log X
    1 ≤ |h| → (|h| : ℝ) ≤ L^K → 1 ≤ q → (q : ℝ) ≤ L^K →
    let M := fun F : ℕ → ℂ => ∀ p : ℕ, Nat.Prime p → Real.exp (L^(1-δ)) < (p : ℝ) → F p = -1
    M f → M g → ∀ a H : ℝ, X ≤ a → a+H ≤ 2*X → X/L^D ≤ H →
    ∀ S : Finset ℕ, (∀ n : ℕ, (a < n ∧ (n : ℝ) < a+H) → n ∈ S) → (∀ n ∈ S, a ≤ n ∧ (n : ℝ) ≤ a+H) →
    (q : ℝ)/H * ‖∑ n ∈ S.filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)] ∧ 0 < (n : ℤ)+h), f n * g ((n : ℤ)+h).toNat‖ ≤ C * L^(-1+ε)) := by
  dsimp only
  intro D K δ ε hd hk hd0 hd1 he he'
  simpa only [Ogp.Raw,Ogp.Large,Ogp.requireAt,↓reduceIte,Ogp.corr,and_imp] using
    Ogp.interval (by norm_num : (1:ℝ)/2 ≤ 1) Ogp.rate_both hd hk hd0 hd1 he he'
