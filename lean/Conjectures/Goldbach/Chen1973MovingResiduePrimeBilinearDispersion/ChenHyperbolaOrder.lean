import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenHyperbolaLarge
import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenSmallHyperbola
open Finset
namespace ChenMoving

theorem hyperCoefficient_eq_cutoff (X t L U K r : ℕ) (b : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ r) :
    hyperCoefficient X t L U K r (fun θ m=>b m*θ m) ψ =
      Cutoff.cutoffCharacterBilinear
        ((Ioc L U).filter (fun p=>p.Prime ∧ p.Coprime t ∧ p.Coprime X))
        (Icc 1 K) (fun _=>1) b (fun p=>(X-1)/p) r ψ := by
  classical
  let P := (Ioc L U).filter (fun p=>p.Prime ∧ p.Coprime t ∧ p.Coprime X)
  have row (m:ℕ) (hm:m∈Icc 1 K) : hyperPrime X t L (min U ((X-1)/m)) ψ =
      ∑ p∈P, if m≤(X-1)/p then ψ p else 0 := by
    rw [←sum_filter]
    unfold hyperPrime
    congr 1
    ext p
    simp only [P,mem_filter,mem_Ioc,le_min_iff]
    by_cases pp : 0 < p
    · have mm : 0 < m := (mem_Icc.mp hm).1
      rw [Nat.le_div_iff_mul_le mm,Nat.le_div_iff_mul_le pp]
      rw [mul_comm m p]
      tauto
    · have hp : p=0 := by omega
      simp [hp]
  unfold hyperCoefficient
  calc
    _ = ∑ m∈Icc 1 K,∑ p∈P,if m≤(X-1)/p then (b m*ψ m)*ψ p else 0 := by
      refine sum_congr rfl fun m hm => ?_
      rw [row m hm,mul_sum]
      simp only [mul_ite,mul_zero]
    _ = _ := by
      rw [sum_comm]
      unfold Cutoff.cutoffCharacterBilinear Cutoff.characterPolynomial
      refine sum_congr rfl fun p _ => ?_
      rw [sum_filter,mul_sum]
      simp only [one_mul,mul_comm (ψ p),ite_mul,zero_mul]

theorem hyperbola_large_pair_mass {V τ : ℝ} (X t Q R₀ M A L U K k : ℕ)
    (b : ℕ → ℂ) (hM : 1 ≤ M) (hspan : Ioc L U ⊆ Ioc A (A+M)) (hK : K ≤ 2^k)
    (hb : ∀m∈Icc 1 K, ‖b m‖ ≤ 1)
    (hx : 0 ≤ V) (ht : 0 < τ) (hvol : (M:ℝ)*(2^k:ℕ) ≤ V)
    (hsmall : 2 ≤ τ*R₀) (hmlo : 1 ≤ τ*Real.sqrt M)
    (hklo : 1 ≤ τ*Real.sqrt (2^k:ℕ)) (hlarge : (Q:ℝ) ≤ τ*Real.sqrt V) :
    (∑ r∈Ioc R₀ Q, smallPairMass X t L U K r (fun θ m=>b m*θ m)) ≤
      ((k:ℝ)+1)*(Nat.log 2 Q+1:ℕ)*(16*τ*V) := by
  classical
  let S := (Ioc L U).filter (fun p=>p.Prime ∧ p.Coprime t ∧ p.Coprime X)
  have hT : Icc 1 K ⊆ Ioc 0 (0+2^k) := by
    intro n hn
    apply mem_Ioc.mpr
    have := mem_Icc.mp hn
    omega
  have z := hyperbola_large_conductors Q R₀ M A 0 k S (Icc 1 K)
      (fun _=>1) b (fun p=>(X-1)/p) hM ((filter_subset ..).trans hspan) hT
      (fun p _=>by simp) hb hx ht hvol hsmall hmlo hklo hlarge
  simpa only [smallPairMass,hyperCoefficient_eq_cutoff,S,div_eq_inv_mul,mul_one] using z

end ChenMoving
