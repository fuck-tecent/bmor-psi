import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithAdele

/- Uses the integral approximation and local ideal radii of OpenAI/math at
0a7d702ba75db81ba09de7600adeefcd637588c1. SPDX-License-Identifier: Apache-2.0. -/

namespace OAI.SevenEighths.IdeleResidue

noncomputable section

open Filter NumberField OAI.NumberTheory.Transcendence.Arith
open scoped RestrictedProduct nonZeroDivisors

private abbrev UnitIdeles (K : Type) [Field K] [NumberField K] :=
  ↥(Idele.level (K := K) (∅ : Set (Place K)))

variable {K : Type} [Field K] [NumberField K]

private def component (x : (UnitIdeles K)) (v : FinPlace K) : v.place.Completion :=
  ((x : Idele K) (.fin v)).val

private theorem norm_component (x : (UnitIdeles K)) (v : FinPlace K) : ‖component x v‖ = 1 :=
  (Place.mem_subgroup_fin v _).mp (Idele.mem_level.mp x.prop _ (by simp))

private def agreesLocally (M : Ideal (𝓞 K)) (x : (UnitIdeles K)) (z : 𝓞 K) : Prop :=
  ∀ v : FinPlace K, ‖algebraMap K v.place.Completion (z : K) - component x v‖ ≤
    v.radius (M : FracIdeal K)

private theorem match_of_supported {M : Ideal (𝓞 K)} {x : (UnitIdeles K)} {z : 𝓞 K}
    (h : ∀ v : FinPlace K, v.radius (M : FracIdeal K) ≠ 1 →
      ‖algebraMap K v.place.Completion (z : K) - component x v‖ ≤
        v.radius (M : FracIdeal K)) : agreesLocally M x z := by
  intro v
  by_cases hv : v.radius (M : FracIdeal K) = 1
  · rw [hv]
    have hz : ‖algebraMap K v.place.Completion (z : K)‖ ≤ 1 := by
      rw [Place.norm_algebraMap]
      exact v.abv_le_one z
    have hdist := IsUltrametricDist.norm_add_le_max
      (algebraMap K v.place.Completion (z : K)) (-component x v)
    rw [← sub_eq_add_neg, norm_neg, norm_component] at hdist
    exact hdist.trans (max_le hz le_rfl)
  · exact h v hv

private theorem exists_rep (M : Ideal (𝓞 K)) (hM : M ≠ ⊥) (x : (UnitIdeles K)) :
    ∃ z : 𝓞 K, agreesLocally M x z := by
  have hF : (M : FracIdeal K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hM
  let support : Set (FinPlace K) := {v | v.radius (M : FracIdeal K) ≠ 1}
  have hsupport : support.Finite :=
    eventually_cofinite.mp (FinPlace.eventually_radius hF)
  obtain ⟨z, hz⟩ := FinPlace.approx_integer_set hsupport (component x)
    (fun v _ => (norm_component x v).le)
    (ε := fun v => v.radius (M : FracIdeal K)) (fun v _ => v.radius_pos hF)
  exact ⟨z, match_of_supported fun v hv => (hz v hv).le⟩

private theorem quotient_eq {M : Ideal (𝓞 K)} {x : (UnitIdeles K)} {z w : 𝓞 K}
    (hz : agreesLocally M x z) (hw : agreesLocally M x w) :
    Ideal.Quotient.mk M z = Ideal.Quotient.mk M w := by
  have hlocal : (algebraMap (𝓞 K) K (z - w)) ∈ (M : FracIdeal K) := by
    apply FinPlace.mem_iff_le_radius.mpr
    intro v
    change v.place.abv (algebraMap (𝓞 K) K (z - w)) ≤ _
    rw [← Place.norm_algebraMap (v := v.place)]
    let f := algebraMap K v.place.Completion
    change ‖f (algebraMap (𝓞 K) K (z - w))‖ ≤ _
    rw [map_sub, map_sub]
    have hdist := IsUltrametricDist.norm_add_le_max
      (f (z : K) - component x v) (-(f (w : K) - component x v))
    rw [show f (z : K) - component x v + -(f (w : K) - component x v) =
      f (z : K) - f (w : K) by ring, norm_neg] at hdist
    exact hdist.trans (max_le (hz v) (hw v))
  obtain ⟨t, ht, htz⟩ := (FractionalIdeal.mem_coeIdeal _).mp hlocal
  have htzw : t = z - w := Subtype.val_injective htz
  have hzero := (Ideal.Quotient.eq_zero_iff_mem).mpr (htzw ▸ ht)
  exact sub_eq_zero.mp (by simpa only [map_sub] using hzero)

private theorem match_one (M : Ideal (𝓞 K)) : agreesLocally M (1 : (UnitIdeles K)) 1 := by
  intro v
  simpa [component] using v.radius_nonneg (M : FracIdeal K)

private theorem match_mul {M : Ideal (𝓞 K)} {x y : (UnitIdeles K)} {z w : 𝓞 K}
    (hz : agreesLocally M x z) (hw : agreesLocally M y w) : agreesLocally M (x * y) (z * w) := by
  intro v
  let f := (algebraMap K v.place.Completion).comp (algebraMap (𝓞 K) K)
  have hm : component (x * y) v = component x v * component y v := rfl
  change ‖f (z * w) - component (x * y) v‖ ≤ _
  rw [map_mul, hm, show f z * f w - component x v * component y v =
    (f z - component x v) * f w + component x v * (f w - component y v) by ring]
  have hw₁ : ‖f w‖ ≤ 1 := by
    change ‖algebraMap K v.place.Completion (w : K)‖ ≤ 1
    rw [Place.norm_algebraMap]
    exact v.abv_le_one w
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw₁).trans (hz v)
  · rw [norm_mul, norm_component, one_mul]
    exact hw v

theorem reduce (M : Ideal (𝓞 K)) (hM : M ≠ ⊥) :
    ∃ r : (UnitIdeles K) →* (𝓞 K ⧸ M)ˣ, IsOpen (r.ker : Set (UnitIdeles K)) ∧
      (∀ x : (UnitIdeles K), ∃ z : 𝓞 K, agreesLocally M x z) ∧
      ∀ (x : (UnitIdeles K)) (z : 𝓞 K), agreesLocally M x z → (r x : 𝓞 K ⧸ M) = Ideal.Quotient.mk M z := by
  classical
  let a : (UnitIdeles K) → 𝓞 K := fun x => (exists_rep M hM x).choose
  have ha (x : (UnitIdeles K)) : agreesLocally M x (a x) := (exists_rep M hM x).choose_spec
  let f : (UnitIdeles K) →* (𝓞 K ⧸ M) := {
    toFun x := Ideal.Quotient.mk M (a x)
    map_one' := (quotient_eq (ha 1) (match_one M)).trans (map_one _)
    map_mul' x y :=
      (quotient_eq (ha (x * y)) (match_mul (ha x) (ha y))).trans (map_mul _ _ _) }
  let r := f.toHomUnits
  have hr (x : (UnitIdeles K)) (z : 𝓞 K) (hz : agreesLocally M x z) : (r x : 𝓞 K ⧸ M) = Ideal.Quotient.mk M z :=
    quotient_eq (ha x) hz
  refine ⟨r, ?_, exists_rep M hM, hr⟩
  have hF : (M : FracIdeal K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hM
  let support : Set (FinPlace K) := {v | v.radius (M : FracIdeal K) ≠ 1}
  have hsupport : support.Finite :=
    eventually_cofinite.mp (FinPlace.eventually_radius hF)
  let _ := hsupport.fintype
  let neighborhood := ⋂ v : support,
    {x : (UnitIdeles K) | ‖component x v - 1‖ < (v : FinPlace K).radius (M : FracIdeal K)}
  have hopen : IsOpen neighborhood := by
    apply isOpen_iInter_of_finite
    intro v
    have hc : Continuous fun x : (UnitIdeles K) => component x v :=
      Units.continuous_val.comp ((Idele.continuous_eval (.fin v.val)).comp continuous_subtype_val)
    exact isOpen_lt (hc.sub continuous_const).norm continuous_const
  have hin : (1 : (UnitIdeles K)) ∈ neighborhood := by
    refine Set.mem_iInter.mpr fun v => ?_
    simpa [component] using (v : FinPlace K).radius_pos hF
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  refine mem_of_superset (hopen.mem_nhds hin) fun x hx => ?_
  change r x = 1
  apply Units.ext
  have hx₁ : agreesLocally M x 1 := match_of_supported fun v hv => by
    have hnear := (Set.mem_iInter.mp hx ⟨v, hv⟩)
    change ‖component x v - 1‖ < v.radius (M : FracIdeal K) at hnear
    simpa only [map_one, norm_sub_rev] using hnear.le
  exact (hr x 1 hx₁).trans (map_one _)

end

end OAI.SevenEighths.IdeleResidue

theorem Conjectures.EmberEdisonNumberTheory.OaiUnitIdelesResidueReduction :
    ∀ (K : Type) [Field K] [NumberField K],
      let O := NumberField.RingOfIntegers K
      let U := ↥(OAI.NumberTheory.Transcendence.Arith.Idele.level (K := K) (∅ : Set (OAI.NumberTheory.Transcendence.Arith.Place K)))
      ∀ M : Ideal O, M ≠ ⊥ →
      let agreesLocally := fun (u : U) (z : O) => ∀ v : OAI.NumberTheory.Transcendence.Arith.FinPlace K,
        ‖algebraMap K v.place.Completion (z : K) -
          (((u : OAI.NumberTheory.Transcendence.Arith.Idele K) (.fin v)) : v.place.Completion)‖ ≤
          v.radius (M : OAI.NumberTheory.Transcendence.Arith.FracIdeal K)
      ∃ r : U →* (O ⧸ M)ˣ, IsOpen (r.ker : Set U) ∧
        (∀ u : U, ∃ z : O, agreesLocally u z) ∧
        ∀ (u : U) (z : O), agreesLocally u z → (r u : O ⧸ M) = Ideal.Quotient.mk M z := by
  intro K _ _ O U M hM agreesLocally
  exact OAI.SevenEighths.IdeleResidue.reduce M hM
