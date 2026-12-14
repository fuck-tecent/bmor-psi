import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenMovingOrthogonalityBase
import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenHyperbolaCutoff
open Finset
open scoped Classical
namespace ChenMoving.Orthogonality

theorem single_sequence (K Q R : ℕ) (w : ℕ → ℝ) (hR : Even R) :
    (∑ d ∈ (Icc 1 Q).filter (fun d => d.Coprime R),
      |(∑ n ∈ Icc 1 K, if n % d = R % d then w n else 0) -
       (1/(d.totient:ℝ)) * (∑ n ∈ Icc 1 K, if n.Coprime d then w n else 0)|) ≤
    ∑ t ∈ Icc 1 Q, (1/(t.totient:ℝ)) *
      ∑ r ∈ Icc 1 Q, (1/(r.totient:ℝ)) *
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
          ‖ChenSourceConvBV.maskSumB K w t ψ‖ := by
  classical
  let E := ChenSourceConvBV.convAPError {2} K w
  have point (d : ℕ) (hd : d ∈ (Icc 1 Q).filter (fun d => d.Coprime R)) :
      |(∑ n ∈ Icc 1 K, if n % d = R % d then w n else 0) -
       (1/(d.totient:ℝ)) * (∑ n ∈ Icc 1 K, if n.Coprime d then w n else 0)| ≤ E d := by
    have hd0 : 0<d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have gcdR := (mem_filter.mp hd).2
    have gcd2 : d.Coprime 2 := gcdR.coprime_dvd_right (even_iff_two_dvd.mp hR)
    have hu : ((2*R) % d).Coprime d := by
      rw [Nat.Coprime, ←Nat.gcd_rec d (2*R)]
      exact (Nat.coprime_mul_iff_right.mpr ⟨gcd2,gcdR⟩)
    have hh := ChenSourceConvBV.abs_conv_sub_main_le_convAPError {2} K w
      (Nat.mod_lt (2*R) hd0) hu
    have ca (n : ℕ) : (2*n) % d=(2*R) % d ↔ n % d=R % d :=
      ⟨Nat.ModEq.cancel_left_of_coprime gcd2, (fun h : n ≡ R [MOD d] => h.mul_left 2)⟩
    have sf : ({2} : Finset ℕ).filter Nat.Prime = {2} := by decide
    rw [sf] at hh
    simp only [Finset.sum_singleton] at hh
    change |(∑ n ∈ Icc 1 K, if (2*n) % d = (2*R) % d then w n else 0) - _| ≤ _ at hh
    have pe (n : ℕ) : Nat.Coprime (2*n) d ↔ n.Coprime d :=
      ⟨fun h => (Nat.coprime_mul_iff_left.mp h).2,fun c => Nat.coprime_mul_iff_left.mpr ⟨gcd2.symm,c⟩⟩
    simpa only [ca,pe] using hh
  have first := (sum_le_sum point).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => ChenSourceConvBV.convAPError_nonneg {2} K w d))
  have orig := ChenSourceConvBV.convAPError_sum_le_primitive {2} K w 0 Q
  simp only [pow_zero,one_mul] at orig
  apply (first.trans orig).trans
  gcongr with t ht r hr ψ hψ
  have scaled : ‖ChenSourceConvBV.maskSumA {2} t ψ‖ ≤ 1 := by
    by_cases h : (2:ℕ).Coprime t
    · have ht : Nat.Prime 2 ∧ Nat.Coprime 2 t := ⟨Nat.prime_two,h⟩
      simpa only [ChenSourceConvBV.maskSumA,Finset.filter_singleton,ite_eq_left ht,sum_singleton,Nat.cast_ofNat] using ψ.norm_le_one (2:ZMod r)
    · have ht : ¬ (Nat.Prime 2 ∧ Nat.Coprime 2 t) := fun hh => h hh.2
      simp only [ChenSourceConvBV.maskSumA,Finset.filter_singleton,ite_eq_right ht,sum_empty,norm_zero,zero_le_one]
  exact mul_le_of_le_one_left (norm_nonneg _) scaled

noncomputable def fiberWeight {ι : Type*} (S : Finset ι) (v : ι → ℕ) (b : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ S, if v i=n then b i else 0

theorem fiber_test {ι : Type*} {F : Type*} [CommSemiring F] (S : Finset ι) (v : ι → ℕ)
    (b : ι → F) (K : ℕ) (hv : ∀ i ∈ S, v i ∈ Icc 1 K) (test : ℕ→F) :
    (∑ n ∈ Icc 1 K, (∑ i ∈ S, if v i=n then b i else 0)*test n) =
      ∑ i ∈ S, b i*test (v i) := by
  classical
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp [ite_mul,hv i hi]

end ChenMoving.Orthogonality
