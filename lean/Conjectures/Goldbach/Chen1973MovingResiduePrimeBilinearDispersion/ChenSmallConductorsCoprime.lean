import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenSmallBVTransfer
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
open Finset Filter
open scoped Classical
namespace ChenMoving

theorem small_conductors_bv (A:ℝ) (hA:0<A) :
    ∃ C:ℝ,0<C ∧ ∀ᶠ U:ℕ in atTop,∀ (X t L K R:ℕ),
    1≤t → 1≤X → L≤U → R≤⌊(U:ℝ)^(1/4:ℝ)⌋₊ →
    ∀ G : (r:ℕ)→DirichletCharacter ℂ r→ℕ→ℂ,
    (∀ r ψ m,m∈Icc 1 K → ‖G r ψ m‖≤1) →
    ∑ r∈Icc 1 R,smallPairMass X t L U K r (G r) ≤ (K:ℝ)*
      (2*(R:ℝ)*(C*(U:ℝ)*(Real.log (U:ℝ))^(-A))+
        (R:ℝ)*(Real.log ((t*X:ℕ):ℝ)/Real.log 2)) := by
  apply small_conductors_bv_transfer A hA
  simpa only [pow_zero,one_mul] using
    PrimeBV.max_prime_bv_weighted (1/4:ℝ) (by norm_num) 0 A hA

theorem small_conductors_power_saving {A B η V:ℝ}
    (hA:0<A) (hB:0≤B) (hη:0<η) (hV:0<V) :
    ∃ C:ℝ, 0<C ∧ ∀ᶠ X:ℕ in atTop, ∀ (t L U K R:ℕ), 1≤t → t≤X → L≤U →
      (X:ℝ)^η≤(U:ℝ) → (K:ℝ)*(U:ℝ)≤V*(X:ℝ) → (R:ℝ)≤(Real.log (X:ℝ))^B →
      ∀ G : (r:ℕ)→DirichletCharacter ℂ r→ℕ→ℂ,
        (∀ r ψ m,m∈Icc 1 K → ‖G r ψ m‖≤1) →
        ∑ r∈Icc 1 R,smallPairMass X t L U K r (G r) ≤ C*(X:ℝ)*(Real.log (X:ℝ))^(-A) :=
  small_conductors_of_bv hA hB hη hV small_conductors_bv

end ChenMoving
