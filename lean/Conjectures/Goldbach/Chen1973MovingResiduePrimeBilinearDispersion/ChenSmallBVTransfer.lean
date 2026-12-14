import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenSmallConductorsFinite
open Finset Filter
namespace ChenMoving
 
theorem small_conductors_bv_transfer (A:ℝ) (_hA:0<A)
    (bv:∃ C:ℝ, 0<C ∧ ∀ᶠ u:ℝ in atTop,
      ∑r∈Icc 1 ⌊u^(1/4:ℝ)⌋₊,ChenCore.maxPrimeAPError u r ≤ C*u*(Real.log u)^(-A)) :
    ∃ C:ℝ,0<C ∧ ∀ᶠ U:ℕ in atTop,∀ (X t L K R:ℕ),
    1≤t → 1≤X → L≤U → R≤⌊(U:ℝ)^(1/4:ℝ)⌋₊ →
    ∀ G : (r:ℕ)→DirichletCharacter ℂ r→ℕ→ℂ,
    (∀ r ψ m,m∈Icc 1 K → ‖G r ψ m‖≤1) →
    ∑ r∈Icc 1 R,smallPairMass X t L U K r (G r) ≤ (K:ℝ)*
      (2*(R:ℝ)*(C*(U:ℝ)*(Real.log (U:ℝ))^(-A))+
        (R:ℝ)*(Real.log ((t*X:ℕ):ℝ)/Real.log 2)) := by
  obtain ⟨C,hC,hbv⟩:=bv
  refine ⟨C,hC,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hbv] with U hU
  intro X t L K R ht hX hLU hR G hg
  apply (small_conductors_coprime ht hX hLU G hg).trans
  have hs : ∑r∈Icc 1 R,ChenCore.maxPrimeAPError (U:ℝ) r ≤ C*(U:ℝ)*(Real.log (U:ℝ))^(-A) := by
    apply (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hR) (fun r _ _=>SmallPrimeInput.maxPrimeAPError_nonneg _ r)).trans
    simpa only [pow_zero,one_mul] using hU
  gcongr

end ChenMoving
