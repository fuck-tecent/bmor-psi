import Conjectures.Goldbach.OaildGoldRough.FI.FracMomentHolder
import Conjectures.Goldbach.OaildGoldRough.FI.FracDyad

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/FracMoment.lean, Apache-2.0. -/

/-!
# Fourth and sixth moment bounds for the short range

For the physical square in the short range, the second denominator equals
one. Thus each inner term is a rational additive frequency h/r evaluated at
the inverse of the interval variable. The estimate holds for any subset
of the allowed rows and for any positive shift in the stated size range.

The definitions of the physical square and signed frequencies are from
logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 013–015 (Apache-2.0).
-/

noncomputable section
namespace FIGold
open Finset Goldbach.Dyadic2k.HighModulus

namespace FracMoment

def frequencies (B : ℕ) (P : Finset (ℕ × ℕ)) := r3SignedFrequencies B ×ˢ P.image Prod.fst

def coeff (ξ : ℤ → ℕ × ℕ → ℂ) (a : ℤ × ℕ) := ξ a.1 (a.2, 1)

theorem row_bound {X R : ℕ} (hR : 0 < R) {r : ℕ × ℕ} (hr : r ∈ r5PhysP true X R 1) :
    0 < r.1 ∧ r.1 ≤ 2*R ∧ r.2 = 1 := by
  obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp hr).1
  obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp (mem_filter.mp hr).1).1
  exact ⟨hR.trans_le hl, hu.le, mem_singleton.mp hs⟩

theorem frequency_bound {X R B : ℕ} (hR : 0 < R) {P : Finset (ℕ × ℕ)}
    (hP : P ⊆ r5PhysP true X R 1) (a) (ha : a ∈ frequencies B P) :
    0 < a.2 ∧ a.2 ≤ 2*R ∧ 0 < a.1.natAbs ∧ a.1.natAbs ≤ B := by
  obtain ⟨hh,hr⟩ := mem_product.mp ha
  obtain ⟨h₀,h₁⟩ := mem_erase.mp hh
  obtain ⟨hl,hu⟩ := mem_Icc.mp h₁
  obtain ⟨r,hr,he⟩ := mem_image.mp hr
  obtain ⟨hl',hu',_⟩ := row_bound hR (hP hr)
  exact ⟨he ▸ hl', he ▸ hu', by omega, by omega⟩

theorem flip_mem {B : ℕ} {P : Finset (ℕ × ℕ)} (a) (ha : a ∈ frequencies B P) :
    flip a ∈ frequencies B P := by
  obtain ⟨hh,hr⟩ := mem_product.mp ha
  obtain ⟨h₀,h₁⟩ := mem_erase.mp hh
  obtain ⟨hl,hu⟩ := mem_Icc.mp h₁
  refine mem_product.mpr ⟨mem_erase.mpr ⟨?_,mem_Icc.mpr ?_⟩,hr⟩
  · change -a.1 ≠ 0
    omega
  · change -(B:ℤ) ≤ -a.1 ∧ -a.1 ≤ B
    omega

theorem coeff_le {X R B : ℕ} (hR : 0 < R) {P : Finset (ℕ × ℕ)}
    (hP : P ⊆ r5PhysP true X R 1) {ξ : ℤ → ℕ × ℕ → ℂ}
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1)
    (a) (ha : a ∈ frequencies B P) : ‖coeff ξ a‖ ≤ 1 := by
  obtain ⟨hh,hr⟩ := mem_product.mp ha
  obtain ⟨r,hr,he⟩ := mem_image.mp hr
  have he' : (a.2, 1) = r := Prod.ext he.symm (row_bound hR (hP hr)).2.2.symm
  rw [coeff, he']
  exact hξ a.1 hh r hr

theorem inner_eq {X R : ℕ} (hR : 0 < R) (B : ℕ) (A : ℤ)
    (P : Finset (ℕ × ℕ)) (hP : P ⊆ r5PhysP true X R 1)
    (ξ : ℤ → ℕ × ℕ → ℂ) (c v : ℕ) :
    (∑ r ∈ P.filter (fun r => c.Coprime r.1 ∧ v.Coprime r.2),
      ∑ h ∈ r3SignedFrequencies B,
        ξ h r * dispersionInversePhase (c * r.2) (A * h) (v * r.1)) =
      phaseSum A (frequencies B P) (coeff ξ) c v := by
  have hrec (r) (hr : r ∈ P) : (r.1,1) = r :=
    Prod.ext rfl (row_bound hR (hP hr)).2.2.symm
  unfold phaseSum frequencies
  rw [sum_filter, sum_filter, sum_product, sum_comm (s := r3SignedFrequencies B)]
  refine sum_nbij' Prod.fst (fun x => (x,1)) (fun r hr => mem_image_of_mem _ hr)
    ?_ hrec (fun _ _ => rfl) ?_
  · intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    rwa [hrec p hp]
  · intro r hr
    have hr₂ := (row_bound hR (hP hr)).2.2
    simp only [coeff, hr₂, and_iff_left (Nat.coprime_one_right v), mul_one, hrec r hr]
    by_cases hc : c.Coprime r.1
    · simp only [ite_eq_left hc, ite_eq_left hc.symm]
    · simp only [ite_eq_right hc, ite_eq_right (mt Nat.Coprime.symm hc), sum_const_zero]

def energy (X N R B m τ : ℕ) :=
  (4 * (N:ℝ)*R) * ((3 * (τ:ℝ))^(2*m) * (8 * (R:ℝ) * B)^m *
    (1 + Real.log ((X^128:ℕ):ℝ))) + (4 * (R:ℝ) * B)^(2*m) * (τ:ℝ)

theorem layer_average {X N R B m τ : ℕ} {A : ℤ}
    (hX : 2 ≤ X) (hN : 0 < N) (hR : 0 < R) (hRX : R ≤ X) (hB : B ≤ R)
    (hm : 0 < m) (hm' : m ≤ 3) (hA : A ≠ 0) (hAX : A.natAbs ≤ X^4)
    (hτ : ∀ n : ℕ, 0 < n → n ≤ X^128 → n.divisors.card ≤ τ)
    (P : Finset (ℕ × ℕ)) (hP : P ⊆ r5PhysP true X R 1)
    (C : Finset ℕ) (hC : ∀ c ∈ C, N ≤ c ∧ c ≤ 4*N*R) (i : ℕ) :
    (∑ c ∈ C, count m c A ((frequencies B P).filter (fun a => bucket a = i))) ≤
      energy X N R B m τ := by
  let V := (frequencies B P).filter (fun a => bucket a = i)
  have hV (a) (ha : a ∈ V) :
      0 < a.2 ∧ a.2 ≤ 2*R ∧ 0 < a.1.natAbs ∧ a.1.natAbs ≤ B ∧
      2^i ≤ a.1.natAbs.gcd a.2 ∧ a.1.natAbs.gcd a.2 < 2*(2^i) := by
    obtain ⟨ha,hg⟩ := mem_filter.mp ha
    obtain ⟨hr₀,hr,hh₀,hh⟩ := frequency_bound hR hP a ha
    refine ⟨hr₀,hr,hh₀,hh,?_⟩
    rw [← hg, bucket]
    exact ⟨Nat.pow_log_le_self _ (Nat.gcd_pos_of_pos_left _ hh₀).ne',
      by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by decide) _⟩
  refine (frac_average hX hRX hB (by positivity) hm hm' hA hAX hτ V hV C
    (fun c hc => hN.trans_le (hC c hc).1)).trans ?_
  unfold energy
  exact add_le_add_left
    (mul_le_mul_of_nonneg_right (card_moduli hN C hC) (by positivity)) _

end FracMoment

open FracMoment

theorem frac_square_pow_le {X N R B F k m τ A : ℕ}
    (hX : 2 ≤ X) (hN : 0 < N) (hR : 0 < R) (hRX : R ≤ X) (hB : B ≤ R)
    (hk : B ≤ 2^k) (hm : 0 < m) (hm' : m ≤ 3)
    (hA : 0 < A) (hAX : A * F ≤ X^4)
    (hτ : ∀ n : ℕ, 0 < n → n ≤ X^128 → n.divisors.card ≤ τ)
    (P : Finset (ℕ × ℕ)) (hP : P ⊆ r5PhysP true X R 1)
    (ξ : ℤ → ℕ × ℕ → ℂ)
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1) :
    (r3SecondExponentialSquare B 1 (A : ℤ) (Icc 1 F)
      (r3Congruent 1 (r5PhysU true N R 1) (r5MS N)) P ξ
      (fun v => r5Weight N v.2)) ^ m ≤
    (F : ℝ)^m * (12 * (N:ℝ) * R * N)^(m-1) * ((k:ℝ)+1)^(2*m) * (3*(4*(N:ℝ)*R)) *
      ((4 * (N:ℝ)*R) * ((3 * (τ:ℝ))^(2*m) * (8 * (R:ℝ) * B)^m *
        (1 + Real.log ((X^128:ℕ):ℝ))) + (4 * (R:ℝ) * B)^(2*m) * (τ:ℝ)) := by
  let V := frequencies B P
  let C := r5PhysU true N R 1
  let S := (r3Congruent 1 C (r5MS N)).filter (fun p => p.1.Coprime p.2)
  let z (f : ℕ) := ∑ p ∈ S, r5Weight N p.2 *
    ‖phaseSum ((A:ℤ)*f) V (coeff ξ) p.1 p.2‖^2
  have hC (c) (hc : c ∈ C) : N ≤ c ∧ c ≤ 4*N*R := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hc).1
    exact ⟨(Nat.le_mul_of_pos_right N hR).trans hl, hu⟩
  have hV (a) (ha : a ∈ V) : a.1.natAbs ≤ 2^k ∧ 0 < a.1.natAbs := by
    obtain ⟨_,_,hh,hh'⟩ := frequency_bound hR hP a ha
    exact ⟨hh'.trans hk, hh⟩
  have hz (f) (_ : f ∈ Icc 1 F) : 0 ≤ z f :=
    sum_nonneg fun _ _ => mul_nonneg (r5_weight_nonneg _ _) (sq_nonneg _)
  have hz' (f) (hf : f ∈ Icc 1 F) :
      (z f)^m ≤ (12 * (N:ℝ) * R * N)^(m-1) * ((k:ℝ)+1)^(2*m) *
        (3*(4*(N:ℝ)*R)) * energy X N R B m τ := by
    obtain ⟨hf₀,hf⟩ := mem_Icc.mp hf
    have hf' : ((A:ℤ)*f).natAbs ≤ X^4 := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      exact (Nat.mul_le_mul_left A hf).trans hAX
    exact short_holder hN hm C hC ((A:ℤ)*f) V hV flip_mem (coeff ξ) (coeff_le hR hP hξ)
      (fun i _ => layer_average hX hN hR hRX hB hm hm' (by positivity) hf' hτ P hP C hC i)
  unfold r3SecondExponentialSquare
  simp only [Nat.cast_one, mul_one, inner_eq hR B _ P hP]
  refine (pow_sum_bound hm (Icc 1 F) z hz).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hz') (by positivity)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, ← mul_assoc, ← pow_succ,
    Nat.sub_add_cancel hm]
  unfold energy
  ring

end FIGold
