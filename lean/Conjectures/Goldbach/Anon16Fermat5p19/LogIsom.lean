import Conjectures.Goldbach.Anon16Fermat5p19.ArchLog

namespace Fermat519.Mixed
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.Units
  NumberField.Units.dirichletUnitTheorem
open scoped Classical Real

variable {K : Type*} [Field K] [NumberField K]

lemma coord_smul (c : ℝ) (x : logSpace K) (v : InfinitePlace K) :
    coord (c • x) v = c * coord x v := by
  unfold coord
  split <;> simp [Finset.mul_sum]

def rad (y : InfinitePlace K → ℝ) := ∑ v, (v.mult : ℝ) * y v

def coordMap (K : Type*) [Field K] [NumberField K] :
    (ℝ × logSpace K) →ₗ[ℝ] (InfinitePlace K → ℝ) where
  toFun p v := p.1 / Module.finrank ℚ K + coord p.2 v / v.mult
  map_add' p q := by
    funext v
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, coord_add, add_div]
    ring
  map_smul' c p := by
    funext v
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, coord_smul, RingHom.id_apply,
      smul_eq_mul]
    ring

lemma coordMap_apply (p : ℝ × logSpace K) (v : InfinitePlace K) :
    coordMap K p v = p.1 / Module.finrank ℚ K + coord p.2 v / v.mult := rfl

lemma rad_coordMap (p : ℝ × logSpace K) : rad (coordMap K p) = p.1 := by
  unfold rad
  simp_rw [coordMap_apply, mul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Nat.cast_sum, sum_mult_eq]
  simp_rw [mul_div_cancel₀ _ (mult_nonzero _), coord_sum]
  rw [add_zero, mul_div_cancel₀ _ dim_nonzero]

def recover (y : InfinitePlace K → ℝ) : ℝ × logSpace K :=
  (rad y, fun v => (v.val.mult : ℝ) * (y v.val - rad y / Module.finrank ℚ K))

lemma recover_coordMap (p : ℝ × logSpace K) : recover (coordMap K p) = p := by
  ext v
  · exact rad_coordMap p
  simp only [recover, rad_coordMap, coordMap_apply, coord_rest, add_sub_cancel_left,
    mul_div_cancel₀ _ (mult_nonzero _)]

lemma coordMap_recover (y : InfinitePlace K → ℝ) : coordMap K (recover y) = y := by
  have h (v : {v : InfinitePlace K // v ≠ w₀}) : coordMap K (recover y) v.val = y v.val := by
    rw [coordMap_apply, coord_rest]
    simp only [recover, mul_div_cancel_left₀ _ (mult_nonzero _), add_sub_cancel]
  funext v
  by_cases hv : v ≠ w₀
  · exact h ⟨v,hv⟩
  obtain rfl := not_not.mp hv
  have he : rad (coordMap K (recover y)) = rad y := rad_coordMap (recover y)
  unfold rad at he
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, Fintype.sum_eq_add_sum_subtype_ne
    (fun w : InfinitePlace K => (w.mult:ℝ)*y w) w₀] at he
  simp_rw [h] at he
  exact mul_left_cancel₀ (mult_nonzero _) (add_right_cancel he)

def κ (K : Type*) [Field K] [NumberField K] :
    (ℝ × logSpace K) ≃L[ℝ] (InfinitePlace K → ℝ) :=
  ({ toLinearMap := coordMap K, invFun := recover,
     left_inv := recover_coordMap, right_inv := coordMap_recover } :
    (ℝ × logSpace K) ≃ₗ[ℝ] (InfinitePlace K → ℝ)).toContinuousLinearEquiv

lemma logProdHaar (K : Type*) [Field K] [NumberField K] :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × logSpace K)) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (logSpace K))

local instance κ_haar (K : Type*) [Field K] [NumberField K] :
    Measure.IsAddHaarMeasure (Measure.map (κ K) volume) := by
  have := logProdHaar K
  exact (κ K).isAddHaarMeasure_map volume


def logJac (K : Type*) [Field K] [NumberField K] : ℝ :=
  ((Measure.map (κ K) volume).addHaarScalarFactor volume : ℝ)

theorem logJac_pos (K : Type*) [Field K] [NumberField K] : 0 < logJac K := by
  exact NNReal.coe_pos.mpr <| Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (Measure.map (κ K) volume) volume

lemma κ_map (K : Type*) [Field K] [NumberField K] :
    Measure.map (κ K) volume = ENNReal.ofReal (logJac K) • volume := by
  simpa only [logJac, ENNReal.ofReal_coe_nnreal, ENNReal.smul_def] using
    Measure.isAddLeftInvariant_eq_smul (Measure.map (κ K) volume) volume

lemma κ_integral (f : (InfinitePlace K → ℝ) → ℂ) :
    (∫ p : ℝ × logSpace K, f (κ K p)) = (logJac K : ℂ) * ∫ y, f y := by
  have he : MeasurableEmbedding (κ K) := (κ K).toHomeomorph.measurableEmbedding
  rw [← he.integral_map f, κ_map,
      integral_smul_measure, ENNReal.toReal_ofReal (logJac_pos K).le,
      Complex.real_smul]

end
end Fermat519.Mixed
