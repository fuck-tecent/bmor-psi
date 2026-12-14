import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenMovingOrthogonality
open Finset
open scoped Classical
namespace ChenMoving.Orthogonality

private theorem fiber_boolean {ι : Type*} (S : Finset ι) (v : ι→ℕ) (b : ι→ℝ)
    (K : ℕ) (hv : ∀ i ∈ S, v i ∈ Icc 1 K) (P : ℕ→Prop) [DecidablePred P] :
    (∑ n ∈ Icc 1 K, if P n then fiberWeight S v b n else 0) =
      ∑ i ∈ S, if P (v i) then b i else 0 := by
  simpa [fiberWeight,mul_ite] using fiber_test S v b K hv (fun n => if P n then 1 else 0)

private theorem fiber_character {ι : Type*} (S : Finset ι) (v : ι→ℕ) (b : ι→ℝ)
    (K : ℕ) (hv : ∀ i ∈ S, v i ∈ Icc 1 K) (t r : ℕ) (ψ : DirichletCharacter ℂ r) :
    ChenSourceConvBV.maskSumB K (fiberWeight S v b) t ψ =
      ∑ i ∈ S, if (v i).Coprime t then (b i:ℂ)*ψ (v i) else 0 := by
  classical
  unfold ChenSourceConvBV.maskSumB fiberWeight
  rw [sum_filter]
  have e := fiber_test S v (fun i => (b i:ℂ)) K hv (fun n => if n.Coprime t then ψ n else 0)
  push_cast
  simpa only [mul_ite,mul_zero,apply_ite Complex.ofReal,Complex.ofReal_zero] using e

theorem indexed {ι : Type*} (S : Finset ι) (v : ι → ℕ) (b : ι → ℝ) (K Q R : ℕ)
    (hv : ∀ i∈S, v i ∈ Icc 1 K) (hR : Even R) :
    (∑ d ∈ (Icc 1 Q).filter (fun d => d.Coprime R),
      |(∑ i ∈ S, if (v i) % d = R % d then b i else 0) -
       (1/(d.totient:ℝ)) * (∑ i ∈ S, if (v i).Coprime d then b i else 0)|) ≤
    ∑ t ∈ Icc 1 Q, (1/(t.totient:ℝ)) *
      ∑ r ∈ Icc 1 Q, (1/(r.totient:ℝ)) *
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
          ‖∑ i ∈ S, if (v i).Coprime t then (b i:ℂ)*ψ (v i) else 0‖ := by
  have H := single_sequence K Q R (fiberWeight S v b) hR
  simp_rw [fiber_boolean S v b K hv, fiber_character S v b K hv] at H
  exact H

end ChenMoving.Orthogonality
