import Conjectures.Goldbach.RefinedChenCount17693.DuetPairs
import Conjectures.Goldbach.RefinedChenCount17693.DuetPrimeHarmonic

/-!
# Bounds for finite pools of ordered prime pairs

SPDX-License-Identifier: Apache-2.0

Both orders and the diagonal are allowed. On large products the identity
log (s*t) = log s + log t permits us to charge one Chebyshev sum to each
coordinate. For the remaining products we can use reciprocal weights alone.
-/
noncomputable section
namespace DuetMass.Prime
open Finset ChenP3
open scoped Classical

def Heavy (N : ℕ) (v : ℕ × ℕ) : Prop :=
  (N:ℝ)^(99999/100000:ℝ) ≤ (v.1:ℝ)*v.2

private theorem reflected_upper {x p q a : ℝ} (hx : 0 < x) (hp : 0 ≤ p)
    (hprod : p*q < x) (hq : x^a ≤ q) : p < x^(1-a) := by
  have h : p*x^a < x^(1-a)*x^a := by
    rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left hq hp).trans_lt hprod
  exact lt_of_mul_lt_mul_right h (Real.rpow_nonneg hx.le _)

private theorem reflected_lower {x p q b : ℝ} (hx : 0 < x) (hp : 0 ≤ p)
    (hprod : x^(99999/100000:ℝ) ≤ p*q) (hq : q ≤ x^b) :
    x^(99999/100000-b) ≤ p := by
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hx b)
  rw [← Real.rpow_add hx, sub_add_cancel]
  exact hprod.trans (mul_le_mul_of_nonneg_left hq hp)

theorem full_cover {N : ℕ} (hN : 1 < (N:ℝ)) {v : ℕ × ℕ} (hv : v ∈ pool N) :
    v.1 ∈ full N ∧ v.2 ∈ full N := by
  obtain ⟨_,hp,hq,hl,hr,hprod⟩ := mem_filter.mp hv
  have h : (v.1:ℝ)*v.2 < N := by exact_mod_cast hprod
  have hpos := zero_lt_one.trans hN
  have hp' := reflected_upper hpos (Nat.cast_nonneg v.1) h hr
  have hq' := reflected_upper hpos (Nat.cast_nonneg v.2) ((mul_comm _ _).trans_lt h) hl
  rw [show (1:ℝ)-42987/100000 = 57013/100000 by norm_num] at hp' hq'
  exact ⟨mem_primeBlock.mpr ⟨hp,hl,hp'⟩,mem_primeBlock.mpr ⟨hq,hr,hq'⟩⟩

theorem fringe_cover {N : ℕ} (hN : 1 < (N:ℝ)) {v : ℕ × ℕ} (hv : v ∈ belt N)
    (hh : Heavy N v) : v.1 ∈ fringe N ∧ v.2 ∈ fringe N := by
  obtain ⟨hv',ht⟩ := mem_filter.mp hv
  obtain ⟨_,hp,hq,_,_,hprod⟩ := mem_filter.mp hv'
  have h : (v.1:ℝ)*v.2 < N := by exact_mod_cast hprod
  have hpos := zero_lt_one.trans hN
  unfold fringe
  rcases ht with ⟨hl,hu⟩ | ⟨hl,hu⟩
  · have hp₁ := reflected_lower hpos (Nat.cast_nonneg v.1) hh hu
    have hp₂ := reflected_upper hpos (Nat.cast_nonneg v.1) h hl
    rw [show (99999:ℝ)/100000-4481/10000 = 55189/100000 by norm_num] at hp₁
    refine ⟨mem_union.mpr (.inr (mem_primeBlock.mpr ⟨hp,hp₁,?_⟩)),
      mem_union.mpr (.inl (mem_primeBlock.mpr ⟨hq,?_,?_⟩))⟩
    · exact hp₂.trans (Real.rpow_lt_rpow_of_exponent_lt hN (by norm_num))
    · exact (Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num)).trans hl
    · exact hu.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hN (by norm_num))
  · have hp₁ := reflected_lower hpos (Nat.cast_nonneg v.1) hh hu
    have hp₂ := reflected_upper hpos (Nat.cast_nonneg v.1) h hl
    rw [show (99999:ℝ)/100000-5653/10000 = 43469/100000 by norm_num] at hp₁
    refine ⟨mem_union.mpr (.inl (mem_primeBlock.mpr ⟨hp,hp₁,?_⟩)),
      mem_union.mpr (.inr (mem_primeBlock.mpr ⟨hq,?_,?_⟩))⟩
    · exact hp₂.trans (Real.rpow_lt_rpow_of_exponent_lt hN (by norm_num))
    · exact (Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num)).trans hl
    · exact hu.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hN (by norm_num))

private theorem row_bound {N : ℕ} (hθ : ThetaRange N) (S : Finset (ℕ × ℕ))
    (hS : S ⊆ pool N) (p : ℕ) :
    (∑ v ∈ S with v.1 = p, Real.log v.2) ≤ (10001/10000)*(N:ℝ)*(1/(p:ℝ)) := by
  let T := S.filter fun v => v.1 = p
  change (∑ v ∈ T, Real.log v.2) ≤ _
  rcases T.eq_empty_or_nonempty with h | h
  · rw [h,sum_empty]
    positivity
  have hspec (v : ℕ × ℕ) (hv : v ∈ T) :
      v.2.Prime ∧ (N:ℝ)^(42987/100000:ℝ) ≤ v.2 ∧ (v.2:ℝ) ≤ N/(p:ℝ) := by
    obtain ⟨hv',hp⟩ := mem_filter.mp hv
    obtain ⟨_,hr,hq,_,hqa,hprod⟩ := mem_filter.mp (hS hv')
    refine ⟨hq,hqa,?_⟩
    rw [← hp]
    apply (le_div_iff₀ (by exact_mod_cast hr.pos : 0 < (v.1:ℝ))).mpr
    rw [mul_comm]
    exact_mod_cast hprod.le
  have hy : (N:ℝ)^(42987/100000:ℝ) ≤ (N:ℝ)/p := by
    obtain ⟨v,hv⟩ := h
    exact (hspec v hv).2.1.trans (hspec v hv).2.2
  have hinj : Set.InjOn Prod.snd (↑T : Set (ℕ × ℕ)) := by
    intro v hv w hw hq
    exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) hq
  have hsub : T.image Prod.snd ⊆ Nat.primesLE ⌊(N:ℝ)/p⌋₊ := by
    intro q hq
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hspec v hv).2.2,(hspec v hv).1⟩
  calc
    _ = ∑ q ∈ T.image Prod.snd, Real.log q :=
      (sum_image (f := fun q : ℕ => Real.log q) hinj).symm
    _ ≤ Chebyshev.theta ((N:ℝ)/p) := by
      rw [Chebyshev.theta_eq_sum_primesLE]
      exact sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => Real.log_natCast_nonneg q
    _ ≤ _ := (hθ _ hy).trans_eq (by ring)

private theorem right_bound {N : ℕ} (hθ : ThetaRange N) (S : Finset (ℕ × ℕ))
    (hS : S ⊆ pool N) (P : Finset ℕ) (hP : ∀ v ∈ S, v.1 ∈ P) :
    (∑ v ∈ S, Real.log v.2) ≤ (10001/10000)*(N:ℝ)*harmonic P := by
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hP, harmonic, mul_sum]
  exact sum_le_sum fun p _ => row_bound hθ S hS p

private theorem left_bound {N : ℕ} (hθ : ThetaRange N) (S : Finset (ℕ × ℕ))
    (hS : S ⊆ pool N) (P : Finset ℕ) (hP : ∀ v ∈ S, v.2 ∈ P) :
    (∑ v ∈ S, Real.log v.1) ≤ (10001/10000)*(N:ℝ)*harmonic P := by
  have hsub : S.image Prod.swap ⊆ pool N := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨hm,hp,hq,hl,hr,hprod⟩ := mem_filter.mp (hS hv)
    have hm' := mem_product.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hm'.2,hm'.1⟩,hq,hp,hr,hl,
      (Nat.mul_comm _ _).trans_lt hprod⟩
  have hh := right_bound hθ _ hsub P (by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact hP _ hv)
  rw [sum_image Prod.swap_injective.injOn] at hh
  exact hh

theorem large_bound {N : ℕ} (hN : 0 < (N:ℝ)) (hθ : ThetaRange N) (S : Finset (ℕ × ℕ))
    (hS : S ⊆ pool N) (P : Finset ℕ)
    (hP : ∀ v ∈ S, Heavy N v → v.1 ∈ P ∧ v.2 ∈ P) :
    ((S.filter (Heavy N)).card:ℝ) * ((99999/100000)*Real.log N) ≤
      2 * (10001/10000) * (N:ℝ) * harmonic P := by
  let T := S.filter (Heavy N)
  have ht : T ⊆ pool N := (filter_subset _ _).trans hS
  have hp (v : ℕ × ℕ) (hv : v ∈ T) : v.1 ∈ P ∧ v.2 ∈ P :=
    hP v (mem_filter.mp hv).1 (mem_filter.mp hv).2
  calc
    _ = ∑ _v ∈ T, (99999/100000)*Real.log N := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ v ∈ T, (Real.log v.1 + Real.log v.2) := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨_,hs,ht',_⟩ := mem_filter.mp (ht hv)
      have hs0 : 0 < (v.1:ℝ) := by exact_mod_cast hs.pos
      have ht0 : 0 < (v.2:ℝ) := by exact_mod_cast ht'.pos
      rw [← Real.log_rpow hN, ← Real.log_mul hs0.ne' ht0.ne']
      exact Real.log_le_log (by positivity) (mem_filter.mp hv).2
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine (add_le_add (left_bound hθ T ht P fun v hv => (hp v hv).2)
        (right_bound hθ T ht P fun v hv => (hp v hv).1)).trans_eq ?_
      ring

theorem small_bound {N : ℕ} (hN : 1 < (N:ℝ)) (S : Finset (ℕ × ℕ))
    (hS : S ⊆ pool N) (hF : harmonic (full N) ≤ 1) :
    ((S.filter fun v => ¬ Heavy N v).card:ℝ) ≤ (N:ℝ)^(99999/100000:ℝ) := by
  let T := S.filter fun v => ¬ Heavy N v
  let P := full N
  let V := (N:ℝ)^(99999/100000:ℝ)
  have hsub : T ⊆ P ×ˢ P := fun _ hv => mem_product.mpr (full_cover hN (hS (mem_filter.mp hv).1))
  have hv0 : 0 ≤ V := Real.rpow_nonneg (Nat.cast_nonneg N) _
  calc
    _ = ∑ _v ∈ T, (1:ℝ) := by simp [T]
    _ ≤ ∑ v ∈ T, V * (1/(v.1:ℝ) * (1/(v.2:ℝ))) := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨hm,ht⟩ := mem_filter.mp hv
      obtain ⟨_,hs,hr,_⟩ := mem_filter.mp (hS hm)
      have h₁ : 0 < (v.1:ℝ) := by exact_mod_cast hs.pos
      have h₂ : 0 < (v.2:ℝ) := by exact_mod_cast hr.pos
      have hprod : (v.1:ℝ)*v.2 ≤ V := (lt_of_not_ge ht).le
      rw [div_mul_div_comm,one_mul,← mul_div_assoc,mul_one,le_div_iff₀ (mul_pos h₁ h₂),one_mul]
      exact hprod
    _ ≤ ∑ v ∈ P ×ˢ P, V * (1/(v.1:ℝ) * (1/(v.2:ℝ))) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = V * (harmonic P * harmonic P) := by
      rw [← mul_sum, sum_product, harmonic, sum_mul]
      simp only [mul_sum]
    _ ≤ _ := by
      have hp : 0 ≤ harmonic P := sum_nonneg fun _ _ => by positivity
      exact mul_le_of_le_one_right hv0 ((mul_le_of_le_one_right hp hF).trans hF)

end DuetMass.Prime
end
