import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.SampleData
import Conjectures.Goldbach.PolynomialTripleCollisions.Limit

/- Rent -/
section

/-! A two-field form of the global Jacobian budget. We use the determinant
bound on the field of the exact differential frame. We integrate on the
field containing the primitive integer minors. This adapts Goldbach-Proofs,
PolynomialTripleCollisions.Grid (BLGridBudget.budget), Columns and Limit
(Apache-2.0). -/

namespace MixPow
open Filter MeasureTheory
open scoped Topology
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.Arith

private theorem height_nat_all (n : ℕ) : height (n : ℚ) = Real.log n := by
  by_cases hn : n = 0
  · simp [hn]
  · exact BLArith.height_nat hn

private theorem credit_integral {l : Ultrafilter ℕ} {X p : ℕ → ℕ} {ε : ℝ}
    {F : IntermediateField ℚ (BLLarge.K l)} {P X₀ : F}
    (hX : Tendsto X (l : Filter ℕ) atTop)
    (hP : Germ.ofFun (fun k => (p k : ℚ)) = (P : BLLarge.K l))
    (hXX : Germ.ofFun (fun k => (X k : ℚ)) = (X₀ : BLLarge.K l))
    (hθ : Tendsto (fun k => Real.log (p k) / Real.log (X k)) (l : Filter ℕ) (𝓝 (1+ε)))
    (L : ArithmeticLimit l (fun k => Real.log (X k)) (fun _ => ℚ) (BLArith.embed F))
    (Δ : Fin 2 → F) :
    Integrable (rentCredit L.G P X₀ Δ) L.G.μ ∧
    (∫ v, rentCredit L.G P X₀ Δ v ∂L.G.μ) = ε := by
  obtain ⟨hp,hpl⟩ := BLArith.negative_height_limit L (BLArith.embed_mk F hP)
  obtain ⟨hx,hxl⟩ := BLArith.height_limit L (BLArith.embed_mk F hXX)
  simp_rw [height_nat_all] at hpl hxl
  have hs : Tendsto (fun k => Real.log (X k) / Real.log (X k)) (l : Filter ℕ) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hX.eventually (eventually_gt_atTop 1)] with k hk
    exact (div_self (Real.log_pos (show (1:ℝ) < X k by exact_mod_cast hk)).ne').symm
  have ip := tendsto_nhds_unique hpl hθ
  have ix := tendsto_nhds_unique hxl hs
  have hsub := hp.sub hx
  have hd := hsub.sub (L.G.integrable (Δ 0))
  refine ⟨hd.sub (L.G.integrable (Δ 1)),?_⟩
  unfold rentCredit
  erw [integral_sub hd (L.G.integrable (Δ 1)),integral_sub hsub (L.G.integrable (Δ 0)),
    integral_sub hp hx,L.G.prod_eq,L.G.prod_eq,ip,ix]
  ring

private theorem rent_det {l : Ultrafilter ℕ} {X : ℕ → ℕ}
    {E F : IntermediateField ℚ (BLLarge.K l)} [Countable F]
    (hEF : E ≤ F)
    (L : ArithmeticLimit l (fun k => Real.log (X k)) (fun _ => ℚ) (BLArith.embed F))
    (hj : L.Jacobian) :
    (ArithmeticLimit.restrict L.G (IntermediateField.inclusion hEF).toRingHom).DetBound ℚ L.τ := by
  let σ := IntermediateField.inclusion hEF
  let : Countable E := σ.injective.countable
  obtain ⟨hs,hjac⟩ := hj σ.toRingHom (BLArith.rational_image _ _)
  intro _ _ _ _ _ _ _ hi
  refine hjac.detBound hs (Eventually.of_forall fun v q => ?_) BLUpstream.iso hi
  change L.G.abs v (σ (algebraMap ℚ E q)) ≤ 1
  rw [σ.commutes]
  by_cases hq : q = 0
  · simp [hq]
  · exact ((BLArith.model_of_limit L hj).trivial_rat v q hq).le

theorem rent_contra {l : Ultrafilter ℕ} {X p : ℕ → ℕ} {ε : ℝ}
    {I ι : Type} [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι] {m : ℕ}
    {E F : IntermediateField ℚ (BLLarge.K l)} [Countable F]
    {t : BLDetRows.Index I (Fin 2 × ι) (Fin m) → E}
    {P X₀ : F} {Δ : Fin m → Fin 2 → F}
    (hX : Tendsto X (l : Filter ℕ) atTop)
    (hF : F ≤ BLHeight.growthField hX) (hEF : E ≤ F)
    (ht : IsTranscendenceBasis ℚ t)
    (hP : Germ.ofFun (fun k => (p k : ℚ)) = (P : BLLarge.K l))
    (hXX : Germ.ofFun (fun k => (X k : ℚ)) = (X₀ : BLLarge.K l))
    (hθ : Tendsto (fun k => Real.log (p k) / Real.log (X k)) (l : Filter ℕ) (𝓝 (1+ε)))
    (hpay : 2 * (∑ i, BLArith.H X (t (.inl i) : BLLarge.K l)) < (m:ℝ) * ε)
    (hlocal : ∀ L : ArithmeticLimit l (fun k => Real.log (X k)) (fun _ => ℚ) (BLArith.embed F),
      L.Jacobian → ∀ (v : L.V) (r : Fin m),
      BLJacAggregate.Single (ArithmeticLimit.restrict L.G (IntermediateField.inclusion hEF).toRingHom)
        L.τ (kaehlerBasis ht) v r (rentCredit L.G P X₀ (Δ r) v)) : False := by
  obtain ⟨L,hj⟩ := BLArith.limit_of_bounded BLUpstream.ar hX hF
  let G := ArithmeticLimit.restrict L.G (IntermediateField.inclusion hEF).toRingHom
  have hsum : (∑ i, BLJacBudget.H G (t (.inl i))) =
      ∑ i, BLArith.H X (t (.inl i) : BLLarge.K l) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (BLArith.model_of_limit L hj).H_eq (IntermediateField.inclusion hEF (t (.inl i)))
  let z := fun r => rentCredit L.G P X₀ (Δ r)
  have hi (r : Fin m) : Integrable (z r) G.μ ∧ (∫ v, z r v ∂G.μ) = ε :=
    credit_integral hX hP hXX hθ L (Δ r)
  have hd : G.DetBound ℚ L.τ := by
    intro _ _ _ _ _ _ _ h
    exact rent_det hEF L hj h
  have h := BLJacAggregate.integrate hd t ht.1 (kaehlerBasis ht) (kaehlerBasis_apply ht)
    z (fun r => (hi r).1) (Eventually.of_forall (hlocal L hj))
  rw [BLJacBudget.rent_value,hsum] at h
  simp only [fun r => (hi r).2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  linarith only [h,hpay]

end MixPow

end
