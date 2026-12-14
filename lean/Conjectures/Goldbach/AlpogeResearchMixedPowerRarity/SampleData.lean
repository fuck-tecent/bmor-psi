import Conjectures.Goldbach.PolynomialTripleCollisions.Grid
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.MinorPrimitiveClear
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.SampleDataFrame
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.ChartDeriv

/- RentDefs -/
section

/-! Mixed-power local contribution on the larger of the two fields.
The cost of both primitive minors will disappear by the product formula.
The height convention is that of Goldbach-Proofs, PolynomialTripleCollisions.Grid
and Columns (Apache-2.0). -/

namespace MixPow
open OAI.NumberTheory.Vojta.Geometry
noncomputable section

def rentCredit {F V : Type} [Field F] [MeasurableSpace V]
    (G : GloballyValuedField F V) (P X : F) (Δ : Fin 2 → F) (v : V) : ℝ :=
  max (-Real.log (G.abs v P)) 0 - max (Real.log (G.abs v X)) 0 -
    Real.log (G.abs v (Δ 0)) - Real.log (G.abs v (Δ 1))

end
end MixPow

end

/- LocalColumnsDefs -/
section

/-! Interfaces to the two-field local estimate.  The frame and
differential conventions are those of Goldbach-Proofs,
PolynomialTripleCollisions.Columns (Apache-2.0). -/
namespace MixPow.LocalColumns
open BLJacColumns
noncomputable section

variable {E F ι : Type} [Field E] [Field F] [Fintype ι]

structure Spot (σ : E →+* F) (k₀ : ι) (P : E) (X : F) (a₀ a₁ a₂ : E)
    (t : Fin 2 → ι → E) (z : Fin 2 → Col → E)
    (Δ : Fin 2 → F) (δ : Fin 2 → (ι → Col) → F) (A : AbsoluteValue F ℝ)
    (u : ℝ) : Prop where
  hP : P ≠ 0
  hΔ : ∀ s, Δ s ≠ 0
  hu : 0 ≤ u
  prime : A (σ P) < 1 →
    A (σ a₁) = 1 ∧ (∀ s, A (Δ s) = 1) ∧
    A (σ ((a₀ + a₁*t 0 k₀ + a₂*t 1 k₀)/P)) ≤ 1 ∧ ∀ s k, A (σ (t s k)) ≤ 1
  zero : u = 0 → ∀ s, ∃ J : ι → Col, δ s J ≠ 0 ∧ (∀ k, z s (J k) ≠ 0) ∧
    -1/2 * max (Real.log (A X)) 0 ≤
      Real.log (A (δ s J)) - ∑ k, Real.log (A (σ (z s (J k))))
  pos : 0 < u → ∀ s, ∃ J : ι → Col, A (δ s J) = 1 ∧ ∀ k, A (σ (z s (J k))) ≤ 1

variable {I : Type} {m : ℕ} [DecidableEq ι] [Algebra ℚ E]

structure Data (b : Frame I (Fin 2 × ι) (Fin m) E) (r : Fin m)
    (σ : E →+* F) (k₀ : ι) (P a₀ a₁ a₂ : E)
    (t : Fin 2 → ι → E) (z : Fin 2 → Col → E)
    (Δ : Fin 2 → F) (δ : Fin 2 → (ι → Col) → F) : Prop where
  hP : common b P
  h₀ : common b a₀
  h₁ : common b a₁
  h₂ : common b a₂
  coord : ∀ s k i q, diff b i q (t s k) =
    if i = (s,k) ∧ q = r then 1 else 0
  localize : ∀ s l i k q, i ≠ s ∨ q ≠ r → diff b (i,k) q (z s l) = 0
  ratio : ∀ s (J : ι → Col),
    σ (Matrix.of (fun i k => diff b (s,i) r (z s (J k)))).det = δ s J / Δ s

end
end MixPow.LocalColumns

end

/- SampleData -/
section

/-! The frame derivations are taken before changing the ambient field.
We use the common-field and coordinate formulas of Goldbach-Proofs,
PolynomialTripleCollisions.Columns and Grid (Apache-2.0). -/

namespace MixPow
open BLLarge Filter MvPolynomial BLJacColumns
open OAI.NumberTheory.Transcendence.Fields

private theorem regular_descend {E F ι : Type} [Field E] [Field F]
    {g : Eqns ι E} {t : ι → E} {z : Col → E} (φ : E →+* F)
    (h : Regular (fun j => MvPolynomial.map φ (g j)) (φ ∘ t) (φ ∘ z)) :
    Regular g t z := by
  constructor
  · intro j
    apply φ.injective
    rw [map_zero, MvPolynomial.map_eval, ← ins_map]
    exact h.zero j
  · intro j hz
    apply h.nz j
    rw [Function.comp_apply, ins_map, pderiv_map, ← MvPolynomial.map_eval, hz, map_zero]

variable {s : Finset Index} {I : Type} {m : ℕ}

private theorem slot_diff {E : Type} [Field E] [Algebra ℚ E]
    {b : Frame I (Fin 2 × ↥s) (Fin m) E}
    {r : Fin m} {i : Fin 2} {y : Index → E} {g : Eqns ↥s E}
    (h : Regular g (proj s y) (cols y))
    (hc : ∀ c u, common b ((g c).coeff u))
    (ht : ∀ k j q, diff b j q (proj s y k) = if j = (i,k) ∧ q = r then 1 else 0)
    (c : Col) (j : Fin 2) (k : ↥s) (q : Fin m) :
    diff b (j,k) q (cols y c) =
      if j = i ∧ q = r then chart s g y k c else 0 := by
  rw [h.deriv _ (fun c u => hc c u _ _) c]
  by_cases he : j = i ∧ q = r
  · obtain ⟨rfl,rfl⟩ := he
    simp [ht, chart]
  · rw [ite_eq_right he]
    refine Finset.sum_eq_zero fun u _ => ?_
    have hne : ¬ ((j,k) = (i,u) ∧ q = r) :=
      fun h' => he ⟨congrArg Prod.fst h'.1,h'.2⟩
    rw [ht, ite_eq_right hne, mul_zero]

variable {l : Ultrafilter ℕ} {X p a₀ a₁ a₂ : ℕ → ℕ}
  {hX : Tendsto X (l : Filter ℕ) atTop}
  {f : Eqns ↥s (K l)} {C F : IntermediateField ℚ (K l)}
  {t₀ : I → C} {x : Fin m → PairRow (K l)}

theorem sample_data (W : Params hX p a₀ a₁ a₂ f C)
    (S : ∀ r : Fin m, Sample hX p a₀ a₁ a₂ f (x r))
    (hb : IsTranscendenceBasis ℚ t₀)
    (A : BLRowsFrame.Frame C t₀ x (sel s)) (hEF : A.E ≤ F) (r : Fin m) (k₀ : ↥s)
    {D : Fin 2 → F} {Δ : Fin 2 → (↥s → Col) → F}
    (hD : ∀ i, intG l ((S r).D i) = (D i : K l))
    (hΔ : ∀ i J, intG l ((S r).Δ i J) = (Δ i J : K l)) :
    LocalColumns.Data (kaehlerBasis A.basis) r (IntermediateField.inclusion hEF).toRingHom
      k₀ ⟨_,A.hf W.hP⟩ ⟨_,A.hf W.h₀⟩ ⟨_,A.hf W.h₁⟩ ⟨_,A.hf W.h₂⟩
      (fun i => proj s (side (A.y r) i)) (fun i => cols (side (A.y r) i)) D Δ := by
  let b := kaehlerBasis A.basis
  let inc := (IntermediateField.inclusion A.hf).toRingHom
  let φ := A.E.val.toRingHom
  have hbas : ∀ i, b i = KaehlerDifferential.D ℚ A.E (A.t i) :=
    kaehlerBasis_apply A.basis
  have hc : ∀ u, common b (inc u) :=
    BLRowCert.common_field hb hbas inc (fun i => (A.inl i).symm)
  have ht (i : Fin 2) (k : ↥s) (j : Fin 2 × ↥s) (q : Fin m) :
      diff b j q (proj s (side (A.y r) i) k) = if j = (i,k) ∧ q = r then 1 else 0 := by
    have e := BLJacPrime.diff_row hbas j (i,k) q r
    rw [A.inr] at e
    exact e
  obtain ⟨g,hg⟩ := W.polys
  let g' : Eqns ↥s A.E := fun c => MvPolynomial.map inc (g c)
  have hc' (c u) : common b ((g' c).coeff u) := by
    apply (congrArg (common b) (MvPolynomial.coeff_map inc (g c) u)).mpr
    exact hc _
  have hg' : (fun c => MvPolynomial.map φ (g' c)) = f := by
    funext c
    dsimp only [g']
    rw [MvPolynomial.map_map]
    exact hg c
  have hy (i : Fin 2) : φ ∘ side (A.y r) i = side (x r) i :=
    funext fun c => A.coe_y r (i,c)
  have hr (i : Fin 2) : Regular g' (proj s (side (A.y r) i)) (cols (side (A.y r) i)) := by
    apply regular_descend φ
    change Regular _ (proj s (φ ∘ side (A.y r) i)) (cols (φ ∘ side (A.y r) i))
    rw [hg',hy]
    exact (S r).regular i
  have hd (i : Fin 2) := slot_diff (hr i) hc' (ht i)
  refine ⟨hc ⟨_,W.hP⟩, hc ⟨_,W.h₀⟩, hc ⟨_,W.h₁⟩, hc ⟨_,W.h₂⟩, ht, ?_, ?_⟩
  · intro i c j k q h
    exact (hd i c j k q).trans (ite_eq_right (fun hn => h.elim (· hn.1) (· hn.2)))
  · intro i J
    apply Subtype.ext
    change φ (Matrix.of (fun k u => diff b (i,k) r (cols (side (A.y r) i) (J u)))).det =
      ((Δ i J / D i : F) : K l)
    rw [IntermediateField.coe_div, ← hD, ← hΔ, ← (S r).ratio, RingHom.map_det]
    have hmap : (chart s g' (side (A.y r) i)).map φ = chart s f (side (x r) i) := by
      unfold chart
      rw [← tangent_map, hg']
      change tangent _ (proj s (φ ∘ side (A.y r) i)) (cols (φ ∘ side (A.y r) i)) = _
      rw [hy]
    rw [← hmap]
    apply congrArg Matrix.det
    ext k u
    change φ (diff b (i,k) r (cols (side (A.y r) i) (J u))) =
      φ (chart s g' (side (A.y r) i) k (J u))
    rw [hd, ite_eq_left ⟨rfl,rfl⟩]

end MixPow

end
