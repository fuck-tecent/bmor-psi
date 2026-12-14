import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomChart

/-!
Finite overlap in a bounded matrix box and change of base point in
a Poincaré series. All finiteness statements on the two supports are
pointwise, even though the composition law on the chart holds a.e.
-/

noncomputable section
namespace Dwork.Tau.Mean.Geom
open MeasureTheory
open scoped ComplexConjugate

private def entries (r : ℕ) (γ : Γ r) : Fin 2 → Fin 2 → ℤ := fun i j => γ.val i j

private theorem entries_inj (r : ℕ) : Function.Injective (entries r) := by
  intro γ δ h
  apply Subtype.ext
  exact Matrix.SpecialLinearGroup.ext _ _ (fun i j => congrFun (congrFun h i) j)

instance countable_Γ (r : ℕ) : Countable (Γ r) := (entries_inj r).countable

theorem Γ_entries_finite (r : ℕ) (C : ℝ) :
    {γ : Γ r | ∀ i j : Fin 2, |realSL γ i j| ≤ C}.Finite := by
  have hf := (Set.finite_Icc (fun _ _ : Fin 2 => -⌈C⌉) (fun _ _ : Fin 2 => ⌈C⌉)).preimage
    (entries_inj r).injOn
  refine hf.subset fun γ hγ => ?_
  have h : ∀ i j, |entries r γ i j| ≤ ⌈C⌉ := by
    intro i j
    have hb := (hγ i j).trans (Int.le_ceil C)
    rw [realSL_apply] at hb
    change |γ.val i j| ≤ ⌈C⌉
    exact_mod_cast hb
  exact ⟨fun i j => (abs_le.mp (h i j)).1, fun i j => (abs_le.mp (h i j)).2⟩

private theorem adj_two_bound {A : Matrix (Fin 2) (Fin 2) ℝ} {a : ℝ}
    (ha : ∀ i j, |A i j| ≤ a) (i j : Fin 2) : |A.adjugate i j| ≤ a := by
  rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact ha 1 1
  · exact (abs_neg _).le.trans (ha 0 1)
  · exact (abs_neg _).le.trans (ha 1 0)
  · exact ha 0 0

variable (r : ℕ) {F G : Point → ℂ}

theorem MatTest.overlap (hF : MatTest F) (hG : MatTest G) :
    ∃ s : Finset (Γ r), ∀ (w : Point), F w ≠ 0 →
      ∀ γ : Γ r, G (act (realSL γ) w) ≠ 0 → γ ∈ s := by
  obtain ⟨A,_,ha⟩ := hF.bounds
  obtain ⟨B,_,hb⟩ := hG.bounds
  have hf := Γ_entries_finite r (2 * (B * A))
  refine ⟨hf.toFinset, fun w hw γ hγ => hf.mem_toFinset.mpr ?_⟩
  obtain ⟨_,hu,ha'⟩ := ha w hw
  obtain ⟨_,hu',hb'⟩ := hb (act (realSL γ) w) hγ
  have he : (realSL γ : Matrix (Fin 2) (Fin 2) ℝ) =
      pointMat (act (realSL γ) w) * (pointMat w).adjugate := by
    rw [← act_image _ _ hu hu', Matrix.mul_assoc, Matrix.mul_adjugate,
      det_pointMat w hu, one_smul, Matrix.mul_one]
  intro i j
  rw [he]
  exact mat_two_bound hb' (adj_two_bound ha') i j

theorem orbit_act_ae (G : Point → ℂ) (γ : Γ r) :
    ∀ᵐ w ∂μ, orbit r G (act (realSL γ) w) = orbit r G w := by
  have hall : ∀ᵐ w ∂μ, ∀ δ : Γ r, act (realSL δ * realSL γ) w =
      act (realSL δ) (act (realSL γ) w) :=
    ae_all_iff.mpr fun δ => act_mul_ae _ _
  filter_upwards [hall] with w hw
  unfold orbit
  rw [← (Equiv.mulRight γ).tsum_eq (fun δ : Γ r => G (act (realSL δ) w))]
  apply tsum_congr
  intro δ
  change G _ = G (act (realSL (δ.val * γ.val)) w)
  rw [map_mul,hw]

theorem MatTest.integrable_orbital (hF : MatTest F) (hG : MatTest G) (g : SL) :
    Integrable (fun w => F w * conj (G (act g w))) μ := by
  obtain ⟨B,_,hB⟩ := hG.uniform
  refine hF.integrable.mul_bdd (c := B) ?_ (Filter.Eventually.of_forall fun w => ?_)
  · exact (hG.measurable.comp_measurable (measurable_act g)).star.aestronglyMeasurable
  · rw [RCLike.norm_conj]
    exact hB _

theorem MatTest.orbit_sum (hF : MatTest F) (hG : MatTest G) :
    ∃ s : Finset (Γ r),
      (∀ γ ∉ s, ∀ w, F w * conj (G (act (realSL γ) w)) = 0) ∧
      (∀ w, F w * conj (orbit r G w) =
        ∑ γ ∈ s, F w * conj (G (act (realSL γ) w))) := by
  obtain ⟨s,h⟩ := hF.overlap r hG
  refine ⟨s, ?_, ?_⟩
  · intro γ hγ w
    by_cases hF' : F w = 0
    · rw [hF',zero_mul]
    · have hg : G (act (realSL γ) w) = 0 := by_contra fun hg => hγ (h w hF' γ hg)
      rw [hg,map_zero,mul_zero]
  · intro w
    by_cases hF' : F w = 0
    · simp [hF']
    · have he : orbit r G w = ∑ γ ∈ s, G (act (realSL γ) w) :=
        tsum_eq_sum fun γ hγ => by_contra fun hg => hγ (h w hF' γ hg)
      rw [he,map_sum,Finset.mul_sum]

theorem MatTest.integrable_dot (hF : MatTest F) (hG : MatTest G) :
    Integrable (fun w => F w * conj (orbit r G w)) μ := by
  obtain ⟨s,_,hs⟩ := hF.orbit_sum r hG
  simp_rw [hs]
  exact integrable_finsetSum _ fun γ _ => hF.integrable_orbital hG _

theorem MatTest.dot_eq_tsum (hF : MatTest F) (hG : MatTest G) :
    dot r F G = ∑' γ : Γ r, ∫ w, F w * conj (G (act (realSL γ) w)) ∂μ := by
  obtain ⟨s,h,hs⟩ := hF.orbit_sum r hG
  unfold dot
  simp_rw [hs]
  rw [integral_finsetSum s fun γ _ => hF.integrable_orbital hG (realSL γ)]
  exact (tsum_eq_sum (s := s) (fun γ hγ => by simp_rw [h γ hγ]; exact integral_zero _ _)).symm

end Dwork.Tau.Mean.Geom
