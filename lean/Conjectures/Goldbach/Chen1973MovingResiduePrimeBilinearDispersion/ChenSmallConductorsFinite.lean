import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenSmallHyperbola
import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenSmallScaleTransfer
import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenSmallPrimeInput
open Finset Filter
open scoped Classical
namespace ChenMoving

theorem hyperPrime_eq_mask {r:ℕ} (X t L U : ℕ) (ψ:DirichletCharacter ℂ r) :
    hyperPrime X t L U ψ = SmallPrimeInput.maskSumA (Ioc L U) (t*X) ψ := by
  unfold hyperPrime SmallPrimeInput.maskSumA
  simp only [Nat.coprime_mul_iff_right]

theorem small_conductors_coprime {X t L U K R:ℕ} (ht:1≤t) (hX:1≤X) (hLU:L≤U)
    (G : (r:ℕ)→DirichletCharacter ℂ r→ℕ→ℂ)
    (hb:∀ r ψ m,m∈Icc 1 K → ‖G r ψ m‖≤1) :
    ∑ r∈Icc 1 R,smallPairMass X t L U K r (G r) ≤ (K:ℝ)*
      (2*(R:ℝ)*(∑r∈Icc 1 R,ChenCore.maxPrimeAPError (U:ℝ) r)+
        (R:ℝ)*(Real.log ((t*X:ℕ):ℝ)/Real.log 2)) := by
  have htx : 1≤t*X := Nat.mul_pos ht hX
  apply small_hyperbola_from_prime G hb (ChenCore.maxPrimeAPError (U:ℝ))
    (SmallPrimeInput.maxPrimeAPError_nonneg _) (by positivity [Real.log_natCast_nonneg (t*X)])
  intro r hr ψ _ hψ v hv
  rw [hyperPrime_eq_mask]
  have h := SmallPrimeInput.norm_maskSumA_Ioc_le L v htx (mem_Icc.mp hr).1 hψ
  apply h.trans
  have hM := SmallPrimeInput.primeAPError_le_maxPrimeAPError (Nat.cast_nonneg v)
    (by exact_mod_cast hv : (v:ℝ)≤(U:ℝ)) r
  have hL := SmallPrimeInput.primeAPError_le_maxPrimeAPError (Nat.cast_nonneg L)
    (by exact_mod_cast hLU : (L:ℝ)≤(U:ℝ)) r
  have e : (if L=0 then 0 else ChenCore.primeAPError (L:ℝ) r)≤ChenCore.maxPrimeAPError (U:ℝ) r := by
    split_ifs
    · exact SmallPrimeInput.maxPrimeAPError_nonneg _ _
    · exact hL
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hM e) (Nat.cast_nonneg r.totient)]

end ChenMoving
