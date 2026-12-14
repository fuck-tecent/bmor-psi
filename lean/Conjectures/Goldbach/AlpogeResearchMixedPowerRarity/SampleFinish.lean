import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.SampleData
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.SampleSpot
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.SampleDataFrame
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.Rent

/- LocalColumnsBlock -/
section

/-! The two slots give a lower block triangular matrix. This extends the
single-row determinant comparison in Goldbach-Proofs,
PolynomialTripleCollisions.Columns (Apache-2.0). -/
namespace MixPow.LocalColumns
open OAI.NumberTheory.Vojta.Geometry BLJacColumns BLDetRows KaehlerDifferential
noncomputable section

variable {I E F V ι : Type} {m : ℕ} [MeasurableSpace V]
  [Field E] [Field F] [Algebra ℚ E] [Fintype ι] [DecidableEq ι]
  {G : GloballyValuedField F V} {τ : V → ℝ} {v : V}
  {b : Frame I (Fin 2 × ι) (Fin m) E} {r : Fin m}
  {σ : E →+* F} {R : ℝ}

private def twoSlots (ι : Type) : (ι ⊕ ι) ≃ Fin 2 × ι where
  toFun := Sum.elim (fun k => (0,k)) (fun k => (1,k))
  invFun := fun p => if p.1 = 0 then .inl p.2 else .inr p.2
  left_inv := by intro p; cases p <;> simp
  right_inv := by rintro ⟨i,k⟩; fin_cases i <;> simp

omit [Algebra ℚ E] in
private theorem det_split (A : Matrix (Fin 2 × ι) (Fin 2 × ι) E)
    (h : ∀ i k, A (0,i) (1,k) = 0) :
    A.det = (Matrix.of fun i k => A (0,i) (0,k)).det *
      (Matrix.of fun i k => A (1,i) (1,k)).det := by
  let M (s t : Fin 2) := Matrix.of fun i k => A (s,i) (t,k)
  have he : A.submatrix (twoSlots ι) (twoSlots ι) =
      Matrix.fromBlocks (M 0 0) 0 (M 1 0) (M 1 1) := by
    ext p q
    rcases p with i|i <;> rcases q with k|k
    · rfl
    · exact h i k
    · rfl
    · rfl
  rw [← Matrix.det_submatrix_equiv_self (twoSlots ι) A, he, Matrix.det_fromBlocks_zero₁₂]

def jac (b : Frame I (Fin 2 × ι) (Fin m) E) (r : Fin m) (s : Fin 2)
    (u : ι → E) : Matrix ι ι E := Matrix.of fun i k => diff b (s,i) r (u k)

omit [Algebra ℚ E] in
private theorem det_scale (A : Matrix ι ι E) (c : ι → E) :
    (Matrix.of fun i k => A i k / c k).det = A.det / ∏ k, c k := by
  simpa only [div_eq_inv_mul, Finset.prod_inv_distrib] using
    Matrix.det_mul_row (fun k => (c k)⁻¹) A

def Upper (G : GloballyValuedField F V) (σ : E →+* F) (τ : V → ℝ)
    (b : Frame I (Fin 2 × ι) (Fin m) E) (v : V) (r : Fin m) (R : ℝ) : Prop :=
  ∀ w : Fin 2 × ι → Ω[E⁄ℚ],
    (∀ j, w j ∈ (ArithmeticLimit.restrict G σ).lat ℚ τ v ∧ localized b r (w j)) →
    G.abs v (σ (mat b r w).det) ≤ R

theorem compare (hb : Upper G σ τ b v r R) (u c : Fin 2 → ι → E)
    (hu : ∀ s k, row b r (u s k))
    (hv : ∀ s k, (c s k = 1 ∧ G.abs v (σ (u s k)) ≤ 1) ∨ (c s k = u s k ∧ τ v = 0))
    (hoff : ∀ i k, diff b (0,i) r (u 1 k) = 0) :
    G.abs v (σ ((jac b r 0 (u 0)).det / ∏ k, c 0 k)) *
    G.abs v (σ ((jac b r 1 (u 1)).det / ∏ k, c 1 k)) ≤ R := by
  let A : Matrix (Fin 2 × ι) (Fin 2 × ι) E :=
    Matrix.of fun i k => diff b i r (u k.1 k.2) / c k.1 k.2
  have ha : G.abs v (σ A.det) ≤ R := by
    apply compare_det (G := ArithmeticLimit.restrict G σ) (τ := τ) (v := v) (b := b)
      (r := r) (A := A) hb
    rintro ⟨s,k⟩
    change permits _ _ _ _ _ (fun i => diff b i r (u s k) / c s k)
    rcases hv s k with ⟨hc,hv'⟩ | ⟨hc,hv'⟩
    · simp only [hc, div_one]
      exact integral (hu s k) hv'
    · simp only [hc]
      exact logarithm (hu s k) (.inl hv')
  have hz (i k : ι) : A (0,i) (1,k) = 0 := by simp [A, hoff]
  rw [det_split A hz, map_mul, map_mul] at ha
  simpa only [det_scale] using (show
    G.abs v (σ (Matrix.of fun i k => jac b r 0 (u 0) i k / c 0 k).det) *
    G.abs v (σ (Matrix.of fun i k => jac b r 1 (u 1) i k / c 1 k).det) ≤ R from ha)

end
end MixPow.LocalColumns

end

/- LocalColumnsPrime -/
section

/-! At the chosen prime we replace one basis column by the divided
linear form. The other slot can use its original basis throughout.
The calculation follows the derivation method of Goldbach-Proofs,
PolynomialTripleCollisions.Columns (Apache-2.0). -/
namespace MixPow.LocalColumns
open OAI.NumberTheory.Vojta.Geometry BLJacColumns
noncomputable section

variable {I E F V ι : Type} {m : ℕ} [MeasurableSpace V]
  [Field E] [Field F] [Algebra ℚ E] [Fintype ι] [DecidableEq ι]
  {G : GloballyValuedField F V} {τ : V → ℝ} {v : V}
  {b : Frame I (Fin 2 × ι) (Fin m) E} {r : Fin m}
  {σ : E →+* F} {k₀ : ι} {P a₀ a₁ a₂ : E} {X : F}
  {t : Fin 2 → ι → E} {z : Fin 2 → Col → E}
  {Δ : Fin 2 → F} {δ : Fin 2 → (ι → Col) → F}

private theorem quotient (hd : Data b r σ k₀ P a₀ a₁ a₂ t z Δ δ)
    (i : Fin 2 × ι) (q : Fin m) :
    diff b i q ((a₀ + a₁*t 0 k₀ + a₂*t 1 k₀)/P) =
      (a₁ * diff b i q (t 0 k₀) + a₂ * diff b i q (t 1 k₀)) / P := by
  simp only [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, map_add,
    hd.h₀ i q, hd.h₁ i q, hd.h₂ i q, hd.hP i q, smul_eq_mul]
  ring

theorem at_prime (hd : Data b r σ k₀ P a₀ a₁ a₂ t z Δ δ)
    (hv : Spot σ k₀ P X a₀ a₁ a₂ t z Δ δ (G.abs v) (τ v))
    (hp : G.abs v (σ P) < 1) {R : ℝ} (hb : Upper G σ τ b v r R) :
    Real.exp (rentCredit G (σ P) X Δ v) ≤ R := by
  obtain ⟨ha,hΔ,hint,ht⟩ := hv.prime hp
  let u (s : Fin 2) (k : ι) :=
    if s = 0 ∧ k = k₀ then (a₀ + a₁*t 0 k₀ + a₂*t 1 k₀)/P else t s k
  have hu (s : Fin 2) (k : ι) : row b r (u s k) := by
    intro i q hq
    unfold u
    split <;> simp [quotient hd, hd.coord, hq]
  have hv' (s : Fin 2) (k : ι) : G.abs v (σ (u s k)) ≤ 1 := by
    unfold u
    split
    · exact hint
    · exact ht _ _
  have hoff (i k : ι) : diff b (0,i) r (u 1 k) = 0 := by
    simp [u, hd.coord]
  have hj₀ : jac b r 0 (u 0) =
      Matrix.diagonal (fun k => if k = k₀ then a₁ / P else 1) := by
    ext i k
    by_cases hk : k = k₀
    · subst k
      by_cases hi : i = k₀ <;>
        simp [jac, u, quotient hd, hd.coord, hi]
    · by_cases hi : i = k
      · subst i
        simp [jac, u, hk, hd.coord]
      · simp [jac, u, hk, hi, hd.coord]
  have hj₁ : jac b r 1 (u 1) = 1 := by
    ext i k
    simp [jac, u, hd.coord, Matrix.one_apply]
  have hupp := compare hb u (fun _ _ => 1) hu (fun s k => Or.inl ⟨rfl,hv' s k⟩) hoff
  simp only [hj₀, hj₁, Matrix.det_one, Matrix.det_diagonal, Finset.prod_ite_eq',
    Finset.mem_univ, ite_true, Finset.prod_const_one, div_one, map_one, mul_one,
    map_div₀, ha, one_div] at hupp
  have hp' := (G.abs v).pos ((map_ne_zero σ).mpr hv.hP)
  calc
    _ ≤ Real.exp (-Real.log (G.abs v (σ P))) := by
      apply Real.exp_le_exp.mpr
      rw [rentCredit, hΔ 0, hΔ 1, Real.log_one, sub_zero, sub_zero,
        max_eq_left (neg_nonneg.mpr (Real.log_nonpos hp'.le hp.le))]
      exact sub_le_self _ (le_max_right _ _)
    _ = (G.abs v (σ P))⁻¹ := by rw [Real.exp_neg, Real.exp_log hp']
    _ ≤ _ := hupp

end
end MixPow.LocalColumns

end

/- LocalColumnsOther -/
section

/-! At zero step use logarithmic differentials and at positive step use
integral differentials. Each slot pays half of the height of X. We use
the valuation and lattice conventions of Goldbach-Proofs,
PolynomialTripleCollisions.Columns (Apache-2.0). -/
namespace MixPow.LocalColumns
open OAI.NumberTheory.Vojta.Geometry BLJacColumns
noncomputable section

variable {I E F V ι : Type} {m : ℕ} [MeasurableSpace V]
  [Field E] [Field F] [Algebra ℚ E] [Fintype ι] [DecidableEq ι]
  {G : GloballyValuedField F V} {τ : V → ℝ} {v : V}
  {b : Frame I (Fin 2 × ι) (Fin m) E} {r : Fin m}
  {σ : E →+* F} {k₀ : ι} {P a₀ a₁ a₂ : E} {X : F}
  {t : Fin 2 → ι → E} {z : Fin 2 → Col → E}
  {Δ : Fin 2 → F} {δ : Fin 2 → (ι → Col) → F}

omit [Algebra ℚ E] [DecidableEq ι] in
private theorem select (hv : Spot σ k₀ P X a₀ a₁ a₂ t z Δ δ (G.abs v) (τ v)) (s : Fin 2) :
    ∃ (J : ι → Col) (c : ι → E),
      (∀ k, (c k = 1 ∧ G.abs v (σ (z s (J k))) ≤ 1) ∨ (c k = z s (J k) ∧ τ v = 0)) ∧
      δ s J ≠ 0 ∧ (∀ k, c k ≠ 0) ∧
      -1/2 * max (Real.log (G.abs v X)) 0 ≤
        Real.log (G.abs v (δ s J)) - ∑ k, Real.log (G.abs v (σ (c k))) := by
  rcases hv.hu.eq_or_lt with h | h
  · obtain ⟨J,hJ,hz,he⟩ := hv.zero h.symm s
    exact ⟨J,fun k => z s (J k),fun _ => Or.inr ⟨rfl,h.symm⟩,hJ,hz,he⟩
  obtain ⟨J,hJ,hz⟩ := hv.pos h s
  refine ⟨J,fun _ => 1,fun k => Or.inl ⟨rfl,hz k⟩,?_,fun _ => one_ne_zero,?_⟩
  · intro he
    simp [he] at hJ
  · simp only [map_one, Real.log_one, hJ, Finset.sum_const_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (le_max_right _ _)

omit [Algebra ℚ E] [DecidableEq ι] in
private theorem ratio_bound (A : AbsoluteValue F ℝ) {d n : F} {c : ι → E}
    (hd : d ≠ 0) (hn : n ≠ 0) (hc : ∀ k, c k ≠ 0)
    (hh : -1/2 * max (Real.log (A X)) 0 ≤ Real.log (A d) - ∑ k, Real.log (A (σ (c k)))) :
    Real.exp (-1/2 * max (Real.log (A X)) 0 - Real.log (A n)) ≤
      A (d / n / σ (∏ k, c k)) := by
  have hσ (k : ι) : 0 < A (σ (c k)) := A.pos ((map_ne_zero σ).mpr (hc k))
  have hp : 0 < ∏ k, A (σ (c k)) := Finset.prod_pos fun k _ => hσ k
  have hr := div_pos (A.pos hd) (A.pos hn)
  rw [map_div₀, map_div₀, map_prod, map_prod, ← Real.exp_log (div_pos hr hp),
    Real.exp_le_exp, Real.log_div hr.ne' hp.ne', Real.log_div (A.ne_zero hd) (A.ne_zero hn),
    Real.log_prod (fun k _ => (hσ k).ne')]
  linarith only [hh]

theorem elsewhere (hd : Data b r σ k₀ P a₀ a₁ a₂ t z Δ δ)
    (hv : Spot σ k₀ P X a₀ a₁ a₂ t z Δ δ (G.abs v) (τ v))
    (hp : 1 ≤ G.abs v (σ P)) {R : ℝ} (hb : Upper G σ τ b v r R) :
    Real.exp (rentCredit G (σ P) X Δ v) ≤ R := by
  choose J c hsel using select hv
  let u (s : Fin 2) (k : ι) := z s (J s k)
  have hu (s : Fin 2) (k : ι) : row b r (u s k) := by
    rintro ⟨i,j⟩ q hq
    exact hd.localize _ _ _ _ _ (Or.inr hq)
  have hoff (i k : ι) : diff b (0,i) r (u 1 k) = 0 :=
    hd.localize _ _ _ _ _ (Or.inl (by decide))
  have hupp := compare hb u c hu (fun s => (hsel s).1) hoff
  let credit (s : Fin 2) := -1/2 * max (Real.log (G.abs v X)) 0 - Real.log (G.abs v (Δ s))
  have hcredit (s : Fin 2) :
      Real.exp (credit s) ≤ G.abs v (σ ((jac b r s (u s)).det / ∏ k, c s k)) := by
    have he : σ (jac b r s (u s)).det = δ s (J s) / Δ s := hd.ratio s (J s)
    rw [map_div₀, he]
    exact ratio_bound (G.abs v) (hsel s).2.1 (hv.hΔ s) (hsel s).2.2.1 (hsel s).2.2.2
  have he : rentCredit G (σ P) X Δ v = credit 0 + credit 1 := by
    rw [rentCredit, max_eq_right (neg_nonpos.mpr (Real.log_nonneg hp))]
    unfold credit
    ring
  rw [he, Real.exp_add]
  exact (mul_le_mul (hcredit 0) (hcredit 1) (Real.exp_pos _).le
    ((Real.exp_pos _).le.trans (hcredit 0))).trans hupp

end
end MixPow.LocalColumns

end

/- LocalColumns -/
section

/-! Local input for the integral in Goldbach-Proofs,
PolynomialTripleCollisions.Columns (Apache-2.0). Choose the columns in E
and evaluate their primitive minor ratios in the ambient field F. -/
namespace MixPow.LocalColumns
open OAI.NumberTheory.Vojta.Geometry BLJacColumns BLJacAggregate

variable {I E F V ι : Type} {m : ℕ} [MeasurableSpace V]
  [Field E] [Field F] [Algebra ℚ E] [Fintype ι] [DecidableEq ι]
  {G : GloballyValuedField F V} {τ : V → ℝ} {v : V}
  {b : Frame I (Fin 2 × ι) (Fin m) E} {r : Fin m}
  {σ : E →+* F} {k₀ : ι} {P a₀ a₁ a₂ : E} {X : F}
  {t : Fin 2 → ι → E} {z : Fin 2 → Col → E}
  {Δ : Fin 2 → F} {δ : Fin 2 → (ι → Col) → F}

theorem single (hd : Data b r σ k₀ P a₀ a₁ a₂ t z Δ δ)
    (hv : Spot σ k₀ P X a₀ a₁ a₂ t z Δ δ (G.abs v) (τ v)) :
    Single (ArithmeticLimit.restrict G σ) τ b v r (rentCredit G (σ P) X Δ v) := by
  intro R _ hb
  rcases lt_or_ge (G.abs v (σ P)) 1 with hp | hp
  · exact at_prime hd hv hp hb
  · exact elsewhere hd hv hp hb

end MixPow.LocalColumns

end

/- SampleFinish -/
section

/-! Finite enlargement of the field of the differential frame.
This uses the methods of Goldbach-Proofs, PolynomialTripleCollisions.RowFields
and PolynomialTripleCollisions.Grid (Apache-2.0). -/

namespace MixPow

open Filter BLLarge
open scoped Topology

variable {l : Ultrafilter ℕ} {X p a₀ a₁ a₂ : ℕ → ℕ} {s : Finset Index}
  {f : Eqns ↥s (K l)} {C : IntermediateField ℚ (K l)}

private theorem sample_field {hX : Tendsto X (l : Filter ℕ) atTop}
    {m : ℕ} {x : Fin m → PairRow (K l)}
    (S : ∀ r, Sample hX p a₀ a₁ a₂ f (x r))
    {E : IntermediateField ℚ (K l)} (hE : E.FG) (hbound : E ≤ BLHeight.growthField hX) :
    ∃ F : IntermediateField ℚ (K l), E ≤ F ∧ F ≤ BLHeight.growthField hX ∧ Countable F ∧
      natG l X ∈ F ∧ (∀ r i, intG l ((S r).D i) ∈ F) ∧
      ∀ r i J, intG l ((S r).Δ i J) ∈ F := by
  let d : Fin m × Fin 2 → K l := fun z => intG l ((S z.1).D z.2)
  let δ : Fin m × Fin 2 × (↥s → Col) → K l := fun z => intG l ((S z.1).Δ z.2.1 z.2.2)
  let U := insert (natG l X) (Set.range d ∪ Set.range δ)
  have hU : U.Finite := ((Set.finite_range d).union (Set.finite_range δ)).insert _
  let F := E ⊔ IntermediateField.adjoin ℚ U
  have hfg : F.FG := IntermediateField.fg_sup hE (IntermediateField.fg_adjoin_of_finite hU)
  have hm {z : K l} (hz : z ∈ U) : z ∈ F :=
    (le_sup_right : IntermediateField.adjoin ℚ U ≤ F) (IntermediateField.subset_adjoin ℚ U hz)
  refine ⟨F, le_sup_left, sup_le hbound (IntermediateField.adjoin_le_iff.mpr ?_),
    BLBasisPick.countable_fg F hfg, hm (Set.mem_insert _ _), fun r i => hm ?_, fun r i J => hm ?_⟩
  · rintro z (hz|⟨⟨r,i⟩,rfl⟩|⟨⟨r,i,J⟩,rfl⟩)
    · rw [hz]
      refine (BLHeight.mem_growthField_iff hX _).mpr ⟨1, ?_⟩
      filter_upwards [hX.eventually_ge_atTop 1] with k hk
      simp [BLHeight.Within,hk]
    · exact (S r).boundD i
    · exact (S r).boundΔ i J
  · exact Or.inr (Or.inl ⟨(r,i),rfl⟩)
  · exact Or.inr (Or.inr ⟨(r,i,J),rfl⟩)

theorem sample_contra (hX : Tendsto X (l : Filter ℕ) atTop)
    {δ : ℝ} (hδ : 0 < δ)
    (hp : ∀ᶠ k in l, (p k).Prime) (h1 : ∀ᶠ k in l, ¬p k ∣ a₁ k)
    (hθ : Tendsto (fun k => Real.log (p k) / Real.log (X k)) (l : Filter ℕ) (𝓝 (1+δ)))
    (W : Params hX p a₀ a₁ a₂ f C) (k₀ : ↥s) (hk : k₀.val = none)
    (hs : ∀ m : ℕ, ∃ x : Fin m → PairRow (K l),
      (∀ r, Nonempty (Sample hX p a₀ a₁ a₂ f (x r))) ∧
      AlgebraicIndependent C (fun ij : (Fin 2 × ↥s) × Fin m => x ij.2 (sel s ij.1))) :
    False := by
  classical
  obtain ⟨T,hb⟩ := BLRowsFrame.finite_basis W.fg
  obtain ⟨m,hm⟩ := exists_nat_gt ((2 * ∑ i : ↥T, BLArith.H X (i.val : K l)) / δ)
  obtain ⟨x,hS,hi⟩ := hs m
  let S := fun r => Classical.choice (hS r)
  obtain ⟨A⟩ := sample_frame W hk S hb hi
  have he := A.le W.bound (fun r ij => (S r).bounded ij.1 ij.2)
  obtain ⟨F,hEF,hF,hc,hxx,hD,hΔ⟩ := sample_field S A.fg he
  let : Countable F := hc
  let D := fun r i => (⟨_,hD r i⟩ : F)
  let Δ := fun r i J => (⟨_,hΔ r i J⟩ : F)
  let P : A.E := ⟨_,A.hf W.hP⟩
  let X₀ : F := ⟨_,hxx⟩
  have hpay : 2 * (∑ i : ↥T, BLArith.H X (A.t (.inl i) : K l)) < (m:ℝ) * δ := by
    simp only [A.inl]
    exact (div_lt_iff₀ hδ).mp hm
  apply rent_contra (Δ := D) (P := IntermediateField.inclusion hEF P) (X₀ := X₀)
    hX hF hEF A.basis rfl rfl hθ hpay
  intro L _ v r
  have hd := sample_data W S hb A hEF r k₀ (D := D r) (Δ := Δ r)
    (fun _ => rfl) (fun _ _ => rfl)
  have hv := sample_spot W hp h1 k₀ hk (S r) A.hf hEF (A.y r) (A.coe_y r)
    (X₀ := X₀) (D := D r) (Δ := Δ r) rfl (fun _ => rfl) (fun _ _ => rfl) L v
  exact LocalColumns.single hd hv

end MixPow

end
