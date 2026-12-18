import Conjectures.QuantumProblems.SicAllDimensions.P002
import Conjectures.QuantumProblems.SicAllDimensions.P003
import Conjectures.QuantumProblems.SicAllDimensions.P004
import Conjectures.QuantumProblems.SicAllDimensions.P007
import Conjectures.QuantumProblems.SicAllDimensions.P008
import Conjectures.QuantumProblems.SicAllDimensions.P009

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
namespace SIC
open BinaryQF
def principalOneSICDiscriminant (d : ℕ) : ℤ :=
  ((d : ℤ) + 1) * ((d : ℤ) - 3)
@[simp]
lemma principalOneSICDiscriminant_eq_rankOneRadicand (d : ℕ) :
    principalOneSICDiscriminant d = rankOneRadicand d :=
  rfl
def principalOneSICForm (d : ℕ) : BinaryQF :=
  ⟨1, 1 - (d : ℤ), 1⟩
@[simp]
lemma disc_principalOneSICForm (d : ℕ) :
    (principalOneSICForm d).disc = principalOneSICDiscriminant d := by
  simp [principalOneSICForm, principalOneSICDiscriminant, BinaryQF.disc, discrim]
  ring
lemma isAdmissible_principalOneSICForm (d : ℕ) (hd : d > 3) :
    (principalOneSICForm d).IsAdmissible :=
  isAdmissible_of_disc (by simp [principalOneSICForm, BinaryQF.IsPrimitive])
    (by
      rw [disc_principalOneSICForm, principalOneSICDiscriminant_eq_rankOneRadicand]
      exact rankOneRadicand_pos d hd)
    (by
      rw [disc_principalOneSICForm, principalOneSICDiscriminant_eq_rankOneRadicand]
      exact rankOneRadicand_not_square d hd)
lemma isConductor_principalOneSICForm_of_tower (d : ℕ) {Δ₀ : ℤ} {f_j : ℕ}
    (hfund : IsFundamentalDiscriminant Δ₀) (hΔ₀ : 0 < Δ₀) (hfj : 0 < f_j)
    (htower : principalOneSICDiscriminant d = (f_j : ℤ) ^ 2 * Δ₀) :
    (principalOneSICForm d).IsConductor Δ₀ f_j := by
  exact ⟨hfund, hΔ₀, hfj, by simpa using htower⟩
def principalRoot (d : ℕ) : ℝ :=
  rankOneRoot d
@[simp]
lemma rootPlus_principalOneSICForm (d : ℕ) :
    (principalOneSICForm d).rootPlus = principalRoot d := by
  simp only [BinaryQF.rootPlus]
  rw [disc_principalOneSICForm]
  simp [principalOneSICForm, principalRoot, rankOneRoot, principalOneSICDiscriminant,
    rankOneRadicand]
lemma principalRoot_irrational (d : ℕ) (hd : d > 3) : Irrational (principalRoot d) := by
  rw [← rootPlus_principalOneSICForm]
  exact BinaryQF.IsAdmissible.rootPlus_irrational (isAdmissible_principalOneSICForm d hd)
lemma principalRoot_satisfies_quadratic (d : ℕ) (hd : d > 3) :
    principalRoot d ^ 2 - ((d : ℝ) - 1) * principalRoot d + 1 = 0 := by
  simpa [principalRoot] using rankOneRoot_satisfies_quadratic d hd
lemma ofReal_principalRoot_quadratic (d : ℕ) (hd : d > 3) :
    (principalRoot d : ℂ) ^ 2 - ((d : ℂ) - 1) * principalRoot d + 1 = 0 := by
  exact_mod_cast principalRoot_satisfies_quadratic d hd
lemma one_lt_principalRoot (d : ℕ) (hd : d > 3) : 1 < principalRoot d := by
  simpa [principalRoot] using one_lt_rankOneRoot d hd
lemma principalRoot_pos (d : ℕ) (hd : 3 < d) : 0 < principalRoot d :=
  lt_trans zero_lt_one (one_lt_principalRoot d hd)
lemma ofReal_principalRoot_ne_zero (d : ℕ) (hd : 3 < d) :
    (principalRoot d : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (principalRoot_pos d hd))
lemma ofReal_principalRoot_mem_slitPlane (d : ℕ) (hd : 3 < d) :
    (principalRoot d : ℂ) ∈ Complex.slitPlane :=
  Complex.ofReal_mem_slitPlane.mpr (principalRoot_pos d hd)
lemma inv_principalRoot (d : ℕ) (hd : d > 3) :
    (principalRoot d)⁻¹ = (d : ℝ) - 1 - principalRoot d := by
  simpa [principalRoot] using inv_rankOneRoot d hd
lemma ofReal_principalRoot_inv (d : ℕ) (hd : d > 3) :
    (principalRoot d : ℂ)⁻¹ = (d : ℂ) - 1 - principalRoot d := by
  exact_mod_cast inv_principalRoot d hd
lemma principalRoot_add_inv (d : ℕ) (hd : d > 3) :
    principalRoot d + (principalRoot d)⁻¹ = (d : ℝ) - 1 := by
  simpa [principalRoot] using rankOneRoot_add_inv d hd
lemma ofReal_principalRoot_add_inv (d : ℕ) (hd : d > 3) :
    (principalRoot d : ℂ) + (principalRoot d : ℂ)⁻¹ = (d : ℂ) - 1 := by
  exact_mod_cast principalRoot_add_inv d hd
end SIC
end
end

section
noncomputable section
namespace SIC
namespace RealQuadraticUnitData
lemma RankOneLevel.principal_isConductor
    {d : ℕ} {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {T : RealQuadraticUnitData K} (L : T.RankOneLevel d) :
    (principalOneSICForm d).IsConductor (NumberField.discr K) (L.f : ℕ) := by
  apply isConductor_principalOneSICForm_of_tower d T.discr_fundamental T.discr_pos L.f.property
  change ((d : ℤ) + 1) * ((d : ℤ) - 3) =
    (((L.f : ℕ) : ℤ) ^ 2 * NumberField.discr K)
  exact L.radicand_eq
end RealQuadraticUnitData
lemma principalOneSICForm_isConductor_rankOneField (d : RankOneDimension) :
    (principalOneSICForm d).IsConductor (NumberField.discr (RankOneField d))
      (rankOneFieldLevel d).f :=
  (rankOneFieldLevel d).principal_isConductor
noncomputable def principalRankOneAdmissibleTuple (d : RankOneDimension) :
    RankOneAdmissibleTuple where
  triple := (rankOneBundledLevel d).admissibleTriple
  pair := AdmissiblePair.rankOne d d.property
  Q := principalOneSICForm d
  associated := (rankOneBundledLevel d).admissibleTriple_isAssociatedPair
  form_admissible := isAdmissible_principalOneSICForm d d.property
  formConductor := (rankOneFieldLevel d).f
  formConductor_spec := principalOneSICForm_isConductor_rankOneField d
  formConductor_dvd := by
    rw [(rankOneBundledLevel d).admissibleTriple_towerConductor]
    exact dvd_refl _
@[simp]
lemma principalRankOneAdmissibleTuple_d (d : RankOneDimension) :
    (principalRankOneAdmissibleTuple d).d = d :=
  rfl
@[simp]
lemma principalRankOneAdmissibleTuple_Q (d : RankOneDimension) :
    (principalRankOneAdmissibleTuple d).Q = principalOneSICForm d :=
  rfl
lemma principalRankOneAdmissibleTuple_formConductor (d : RankOneDimension) :
    (principalRankOneAdmissibleTuple d).formConductor =
      (principalRankOneAdmissibleTuple d).triple.towerConductor := by
  exact (rankOneBundledLevel d).admissibleTriple_towerConductor.symm
lemma principalRankOneAdmissibleTuple_conductorRatio (d : RankOneDimension) :
    (principalRankOneAdmissibleTuple d).conductorRatio = 1 := by
  rw [RankOneAdmissibleTuple.conductorRatio_eq_one_iff]
  exact congrArg Subtype.val (principalRankOneAdmissibleTuple_formConductor d)
end SIC
end
end

section
noncomputable section
open Real
namespace SIC
def principalDoubleSineArg (d : ℕ) (u v : ℤ) : ℝ :=
  1 + ((u : ℝ) * principalRoot d - (v : ℝ)) / (d : ℝ)
private lemma cast_dim_pos {d : ℕ} (hd : 3 < d) : (0 : ℝ) < (d : ℝ) := by
  have : 0 < d := by omega
  exact_mod_cast this
lemma principalDoubleSineArg_eq_div (d : ℕ) (hd : 3 < d) (u v : ℤ) :
    principalDoubleSineArg d u v =
      ((d : ℝ) + (u : ℝ) * principalRoot d - (v : ℝ)) / (d : ℝ) := by
  have hd0 : ((d : ℝ)) ≠ 0 := ne_of_gt (cast_dim_pos hd)
  rw [principalDoubleSineArg]
  field_simp
  ring
lemma principalDoubleSineArg_pos (d : ℕ) (hd : 3 < d) (u v : ℤ)
    (hu : 0 ≤ u) (hv : v < (d : ℤ)) : 0 < principalDoubleSineArg d u v := by
  have hdpos := cast_dim_pos hd
  have hρ := principalRoot_pos d hd
  have huR : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hvR : (v : ℝ) < (d : ℝ) := by exact_mod_cast hv
  rw [principalDoubleSineArg_eq_div d hd]
  exact div_pos (by nlinarith [mul_nonneg huR hρ.le]) hdpos
lemma principalDoubleSineArg_lt_root_add_one (d : ℕ) (hd : 3 < d) (u v : ℤ)
    (hu : u < (d : ℤ)) (hv : 0 ≤ v) :
    principalDoubleSineArg d u v < principalRoot d + 1 := by
  have hdpos := cast_dim_pos hd
  have hρ := principalRoot_pos d hd
  have huR : (u : ℝ) < (d : ℝ) := by exact_mod_cast hu
  have hvR : (0 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have key : ((u : ℝ) * principalRoot d - (v : ℝ)) / (d : ℝ) < principalRoot d := by
    rw [div_lt_iff₀ hdpos]
    nlinarith [mul_pos (sub_pos.mpr huR) hρ]
  rw [principalDoubleSineArg]
  linarith
lemma principalDoubleSineArg_mem_Ioo (d : ℕ) (hd : 3 < d) (u v : ℤ)
    (hu : 0 ≤ u) (hu' : u < (d : ℤ)) (hv : 0 ≤ v) (hv' : v < (d : ℤ)) :
    principalDoubleSineArg d u v ∈ Set.Ioo 0 (principalRoot d + 1) :=
  ⟨principalDoubleSineArg_pos d hd u v hu hv',
    principalDoubleSineArg_lt_root_add_one d hd u v hu' hv⟩
lemma principalDoubleSineArg_reflect (d : ℕ) (hd : 3 < d) (u v : ℤ) :
    principalDoubleSineArg d ((d : ℤ) - u) ((d : ℤ) - v) =
      principalRoot d + 1 - principalDoubleSineArg d u v := by
  have hd0 : ((d : ℝ)) ≠ 0 := ne_of_gt (cast_dim_pos hd)
  rw [principalDoubleSineArg, principalDoubleSineArg]
  push_cast
  field_simp
  ring
lemma doubleSine_principalDoubleSineArg_mul_reflect (d : ℕ) (hd : 3 < d) (u v : ℤ) :
    doubleSine' (principalDoubleSineArg d ((d : ℤ) - u) ((d : ℤ) - v)) (principalRoot d) *
        doubleSine' (principalDoubleSineArg d u v) (principalRoot d) = 1 := by
  rw [principalDoubleSineArg_reflect d hd]
  exact doubleSine_mul_reflect _ (principalRoot d) 1
lemma doubleSine_principalDoubleSineArg_pos (d : ℕ) (u v : ℤ) :
    0 < doubleSine' (principalDoubleSineArg d u v) (principalRoot d) :=
  doubleSine_pos _ _ _
def principalSignExp (d : ℕ) (p q : ℤ) : ℤ :=
  (d : ℤ) * (p + q) + p * q + min (d : ℤ) (p + q)
def principalThirdIndex (d : ℕ) (p q : ℤ) : ℤ :=
  (-p - q) % (d : ℤ)
def principalTripleDoubleSine (d : ℕ) (p q : ℤ) : ℝ :=
  (-1 : ℝ) ^ principalSignExp d p q *
    (doubleSine' (principalDoubleSineArg d q p) (principalRoot d) *
      doubleSine' (principalDoubleSineArg d p (principalThirdIndex d p q)) (principalRoot d) *
      doubleSine' (principalDoubleSineArg d (principalThirdIndex d p q) q)
        (principalRoot d))⁻¹
lemma principalTripleDoubleSine_ne_zero (d : ℕ) (p q : ℤ) :
    principalTripleDoubleSine d p q ≠ 0 := by
  rw [principalTripleDoubleSine]
  refine mul_ne_zero (zpow_ne_zero _ (by norm_num)) (inv_ne_zero ?_)
  exact ne_of_gt (mul_pos (mul_pos (doubleSine_principalDoubleSineArg_pos d q p)
    (doubleSine_principalDoubleSineArg_pos d p _))
    (doubleSine_principalDoubleSineArg_pos d _ q))
lemma principalDoubleSineArg_fst_add_mul (d : ℕ) (hd : d ≠ 0) (u v k : ℤ) :
    principalDoubleSineArg d (u + (d : ℤ) * k) v =
      principalDoubleSineArg d u v + (k : ℝ) * principalRoot d := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [principalDoubleSineArg, principalDoubleSineArg]
  push_cast
  field_simp
  ring
lemma principalDoubleSineArg_snd_add_mul (d : ℕ) (hd : d ≠ 0) (u v k : ℤ) :
    principalDoubleSineArg d u (v + (d : ℤ) * k) =
      principalDoubleSineArg d u v - (k : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [principalDoubleSineArg, principalDoubleSineArg]
  push_cast
  field_simp
  ring
private lemma principalDoubleSineArg_fst_shift_d (d : ℕ) (hd : 3 < d) (v : ℤ) :
    principalDoubleSineArg d (d : ℤ) v = principalDoubleSineArg d 0 v + principalRoot d := by
  simpa using principalDoubleSineArg_fst_add_mul d (by omega) 0 v 1
private lemma principalDoubleSineArg_snd_shift_d (d : ℕ) (hd : 3 < d) (u : ℤ) :
    principalDoubleSineArg d u (d : ℤ) + 1 = principalDoubleSineArg d u 0 := by
  have h := principalDoubleSineArg_snd_add_mul d (by omega) u 0 1
  simpa using (eq_sub_iff_add_eq.mp h)
lemma doubleSine_zero_boundary_cancel (d : ℕ) (hd : 3 < d) (x : ℤ) (hx0 : 0 < x)
    (hxd : x < (d : ℤ)) :
    doubleSine' (principalDoubleSineArg d 0 x) (principalRoot d) *
        doubleSine' (principalDoubleSineArg d 0 ((d : ℤ) - x)) (principalRoot d) *
        doubleSine' (principalDoubleSineArg d x 0) (principalRoot d) *
        doubleSine' (principalDoubleSineArg d ((d : ℤ) - x) 0) (principalRoot d) = 1 := by
  have hdpos := cast_dim_pos hd
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hdpos
  have hρ := principalRoot_pos d hd
  have hρ0 : principalRoot d ≠ 0 := ne_of_gt hρ
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
  have hxdR : (x : ℝ) < (d : ℝ) := by exact_mod_cast hxd
  have hz1' : principalDoubleSineArg d 0 ((d : ℤ) - x) = (x : ℝ) / d := by
    rw [principalDoubleSineArg_eq_div d hd]; push_cast; ring
  have hz2' : principalDoubleSineArg d ((d : ℤ) - x) (d : ℤ) =
      ((d : ℝ) - x) * principalRoot d / d := by
    rw [principalDoubleSineArg_eq_div d hd]; push_cast; ring
  have hz1pos : 0 < principalDoubleSineArg d 0 ((d : ℤ) - x) := by rw [hz1']; positivity
  have hz1lt : principalDoubleSineArg d 0 ((d : ℤ) - x) < 1 := by
    rw [hz1', div_lt_one hdpos]; exact hxdR
  have hz2pos : 0 < principalDoubleSineArg d ((d : ℤ) - x) (d : ℤ) := by
    rw [hz2']; exact div_pos (mul_pos (by linarith) hρ) hdpos
  have hz2lt : principalDoubleSineArg d ((d : ℤ) - x) (d : ℤ) < principalRoot d := by
    rw [hz2', div_lt_iff₀ hdpos]; nlinarith
  have hspos : 0 < sin (π * (x : ℝ) / d) := by
    apply sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ hdpos]; exact mul_lt_mul_of_pos_left hxdR pi_pos
  have hs0 : sin (π * (x : ℝ) / d) ≠ 0 := ne_of_gt hspos
  have h2s0 : (2 : ℝ) * sin (π * (x : ℝ) / d) ≠ 0 := by positivity
  have hsin1 : sin (π * principalDoubleSineArg d 0 ((d : ℤ) - x)) = sin (π * (x : ℝ) / d) := by
    rw [hz1']; congr 1; ring
  have hsin2 : sin (π * principalDoubleSineArg d ((d : ℤ) - x) (d : ℤ) / principalRoot d) =
      sin (π * (x : ℝ) / d) := by
    rw [hz2', show π * (((d : ℝ) - x) * principalRoot d / d) / principalRoot d =
        π - π * (x : ℝ) / d from by field_simp, sin_pi_sub]
  have hrefl1 := doubleSine_principalDoubleSineArg_mul_reflect d hd 0 x
  have hrefl2 := doubleSine_principalDoubleSineArg_mul_reflect d hd x 0
  simp only [sub_zero] at hrefl1 hrefl2
  have hq1 := doubleSine'_quasiperiod_tau (principalDoubleSineArg d 0 ((d : ℤ) - x))
    (principalRoot d) hρ hz1pos hz1lt
  rw [← principalDoubleSineArg_fst_shift_d d hd, hsin1] at hq1
  have hq2 := doubleSine'_quasiperiod_one (principalDoubleSineArg d ((d : ℤ) - x) (d : ℤ))
    (principalRoot d) hρ hz2pos hz2lt
  rw [principalDoubleSineArg_snd_shift_d d hd, hsin2] at hq2
  have hq2' : doubleSine' (principalDoubleSineArg d ((d : ℤ) - x) 0) (principalRoot d) *
      (2 * sin (π * (x : ℝ) / d)) =
      doubleSine' (principalDoubleSineArg d ((d : ℤ) - x) (d : ℤ)) (principalRoot d) :=
    (eq_div_iff h2s0).mp hq2
  rw [hq1] at hrefl1
  rw [← hq2'] at hrefl2
  have hab : doubleSine' (principalDoubleSineArg d 0 x) (principalRoot d) *
      doubleSine' (principalDoubleSineArg d 0 ((d : ℤ) - x)) (principalRoot d) =
      2 * sin (π * (x : ℝ) / d) := by
    field_simp at hrefl1
    linear_combination hrefl1
  have hce : doubleSine' (principalDoubleSineArg d x 0) (principalRoot d) *
      doubleSine' (principalDoubleSineArg d ((d : ℤ) - x) 0) (principalRoot d) =
      (2 * sin (π * (x : ℝ) / d))⁻¹ := by
    rw [eq_comm, inv_eq_one_div, div_eq_iff h2s0]
    linear_combination -hrefl2
  calc doubleSine' (principalDoubleSineArg d 0 x) (principalRoot d) *
        doubleSine' (principalDoubleSineArg d 0 ((d : ℤ) - x)) (principalRoot d) *
        doubleSine' (principalDoubleSineArg d x 0) (principalRoot d) *
        doubleSine' (principalDoubleSineArg d ((d : ℤ) - x) 0) (principalRoot d)
      = (doubleSine' (principalDoubleSineArg d 0 x) (principalRoot d) *
          doubleSine' (principalDoubleSineArg d 0 ((d : ℤ) - x)) (principalRoot d)) *
        (doubleSine' (principalDoubleSineArg d x 0) (principalRoot d) *
          doubleSine' (principalDoubleSineArg d ((d : ℤ) - x) 0) (principalRoot d)) := by ring
    _ = 2 * sin (π * (x : ℝ) / d) * (2 * sin (π * (x : ℝ) / d))⁻¹ := by rw [hab, hce]
    _ = 1 := by field_simp
private lemma modEq_emod_self (d : ℕ) (y : ℤ) : Int.ModEq (d : ℤ) (y % (d : ℤ)) y :=
  Int.emod_emod_of_dvd _ dvd_rfl
private lemma principalThirdIndex_negRes (d : ℕ) (c0 c1 : ℤ) :
    principalThirdIndex d (negRes d c0) (negRes d c1) =
      negRes d (principalThirdIndex d c0 c1) := by
  change Int.ModEq (d : ℤ) (-(negRes d c0) - negRes d c1) (-(principalThirdIndex d c0 c1))
  unfold principalThirdIndex negRes
  have h0 := modEq_emod_self d (-c0)
  have h1 := modEq_emod_self d (-c1)
  have h2 := modEq_emod_self d (-c0 - c1)
  have step1 := (h0.neg).sub h1
  have step2 := h2.neg
  have e1 : (-(-c0) - -c1 : ℤ) = c0 + c1 := by ring
  have e2 : (-(-c0 - c1) : ℤ) = c0 + c1 := by ring
  rw [e1] at step1
  rw [e2] at step2
  exact step1.trans step2.symm
private lemma sixFactor_eq_one (d : ℕ) (hd : 3 < d) (c0 c1 : ℤ)
    (hc0 : 0 ≤ c0) (hc0' : c0 < (d : ℤ)) (hc1 : 0 ≤ c1) (hc1' : c1 < (d : ℤ))
    (hne : ¬ (c0 = 0 ∧ c1 = 0)) :
    doubleSine' (principalDoubleSineArg d c1 c0) (principalRoot d) *
        doubleSine' (principalDoubleSineArg d c0 (principalThirdIndex d c0 c1))
          (principalRoot d) *
        doubleSine' (principalDoubleSineArg d (principalThirdIndex d c0 c1) c1)
          (principalRoot d) *
      (doubleSine' (principalDoubleSineArg d (negRes d c1) (negRes d c0)) (principalRoot d) *
          doubleSine' (principalDoubleSineArg d (negRes d c0)
            (negRes d (principalThirdIndex d c0 c1))) (principalRoot d) *
          doubleSine' (principalDoubleSineArg d (negRes d (principalThirdIndex d c0 c1))
            (negRes d c1)) (principalRoot d)) = 1 := by
  set r0 := principalThirdIndex d c0 c1 with hr0_def
  have hr0nn : 0 ≤ r0 := Int.emod_nonneg _ (by exact_mod_cast (by omega : d ≠ 0))
  have hr0lt : r0 < (d : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast (by omega : 0 < d))
  rcases eq_or_ne c0 0 with hc0z | hc0nz
  ·
    have hc1nz : c1 ≠ 0 := fun h ↦ hne ⟨hc0z, h⟩
    have hc1pos : 0 < c1 := lt_of_le_of_ne hc1 (Ne.symm hc1nz)
    have hr0eq : r0 = (d : ℤ) - c1 := by
      rw [hr0_def, hc0z]
      unfold principalThirdIndex
      rw [show -(0 : ℤ) - c1 = -c1 from by ring]
      exact negRes_eq_sub c1 hc1pos hc1'
    have hnc0 : negRes d c0 = 0 := by rw [hc0z, negRes_zero]
    have hnc1 : negRes d c1 = r0 := by rw [hr0eq]; exact negRes_eq_sub c1 hc1pos hc1'
    have hnr0 : negRes d r0 = c1 := by
      rw [hr0eq, negRes_eq_sub ((d : ℤ) - c1) (by linarith) (by linarith)]; ring
    rw [hnc0, hnc1, hnr0, hc0z]
    have hpair : doubleSine' (principalDoubleSineArg d r0 c1) (principalRoot d) *
        doubleSine' (principalDoubleSineArg d c1 r0) (principalRoot d) = 1 := by
      have := doubleSine_principalDoubleSineArg_mul_reflect d hd c1 r0
      rwa [show (d : ℤ) - c1 = r0 from hr0eq.symm,
        show (d : ℤ) - r0 = c1 from by rw [hr0eq]; ring] at this
    have hbc := doubleSine_zero_boundary_cancel d hd c1 hc1pos hc1'
    rw [← hr0eq] at hbc
    linear_combination (doubleSine' (principalDoubleSineArg d r0 c1) (principalRoot d) *
        doubleSine' (principalDoubleSineArg d c1 r0) (principalRoot d)) * hbc + hpair
  · rcases eq_or_ne c1 0 with hc1z | hc1nz
    ·
      have hc0pos : 0 < c0 := lt_of_le_of_ne hc0 (Ne.symm hc0nz)
      have hr0eq : r0 = (d : ℤ) - c0 := by
        rw [hr0_def, hc1z]
        unfold principalThirdIndex
        rw [show -c0 - (0 : ℤ) = -c0 from by ring]
        exact negRes_eq_sub c0 hc0pos hc0'
      have hnc1 : negRes d c1 = 0 := by rw [hc1z, negRes_zero]
      have hnc0 : negRes d c0 = r0 := by rw [hr0eq]; exact negRes_eq_sub c0 hc0pos hc0'
      have hnr0 : negRes d r0 = c0 := by
        rw [hr0eq, negRes_eq_sub ((d : ℤ) - c0) (by linarith) (by linarith)]; ring
      rw [hnc1, hnc0, hnr0, hc1z]
      have hpair : doubleSine' (principalDoubleSineArg d c0 r0) (principalRoot d) *
          doubleSine' (principalDoubleSineArg d r0 c0) (principalRoot d) = 1 := by
        have h := doubleSine_principalDoubleSineArg_mul_reflect d hd c0 r0
        rw [show (d : ℤ) - c0 = r0 from hr0eq.symm,
          show (d : ℤ) - r0 = c0 from by rw [hr0eq]; ring] at h
        linear_combination h
      have hbc := doubleSine_zero_boundary_cancel d hd c0 hc0pos hc0'
      rw [← hr0eq] at hbc
      linear_combination (doubleSine' (principalDoubleSineArg d c0 r0) (principalRoot d) *
          doubleSine' (principalDoubleSineArg d r0 c0) (principalRoot d)) * hbc + hpair
    ·
      have hc0pos : 0 < c0 := lt_of_le_of_ne hc0 (Ne.symm hc0nz)
      have hc1pos : 0 < c1 := lt_of_le_of_ne hc1 (Ne.symm hc1nz)
      rcases eq_or_ne r0 0 with hr0z | hr0nz
      ·
        have hsum : c0 + c1 = (d : ℤ) := by
          have h0 : (d : ℤ) ∣ (-c0 - c1) := Int.dvd_of_emod_eq_zero hr0z
          rw [show (-c0 - c1 : ℤ) = -(c0 + c1) from by ring] at h0
          have hdvd : (d : ℤ) ∣ (c0 + c1) := dvd_neg.mp h0
          rcases hdvd with ⟨k, hk⟩
          have hk1 : k = 1 := by nlinarith
          rw [hk1, mul_one] at hk; linarith
        have hnc0 : negRes d c0 = c1 := by
          rw [negRes_eq_sub c0 hc0pos hc0']; linarith
        have hnc1 : negRes d c1 = c0 := by
          rw [negRes_eq_sub c1 hc1pos hc1']; linarith
        have hnr0 : negRes d r0 = 0 := by rw [hr0z, negRes_zero]
        rw [hnc0, hnc1, hnr0, hr0z]
        have hpair : doubleSine' (principalDoubleSineArg d c1 c0) (principalRoot d) *
            doubleSine' (principalDoubleSineArg d c0 c1) (principalRoot d) = 1 := by
          have h := doubleSine_principalDoubleSineArg_mul_reflect d hd c1 c0
          rw [show (d : ℤ) - c1 = c0 from by linarith,
            show (d : ℤ) - c0 = c1 from by linarith] at h
          linear_combination h
        have hbc := doubleSine_zero_boundary_cancel d hd c0 hc0pos hc0'
        rw [show (d : ℤ) - c0 = c1 from by linarith] at hbc
        linear_combination (doubleSine' (principalDoubleSineArg d c1 c0) (principalRoot d) *
            doubleSine' (principalDoubleSineArg d c0 c1) (principalRoot d)) * hbc + hpair
      ·
        have hr0pos : 0 < r0 := lt_of_le_of_ne hr0nn (Ne.symm hr0nz)
        have hnc0 : negRes d c0 = (d : ℤ) - c0 := negRes_eq_sub c0 hc0pos hc0'
        have hnc1 : negRes d c1 = (d : ℤ) - c1 := negRes_eq_sub c1 hc1pos hc1'
        have hnr0 : negRes d r0 = (d : ℤ) - r0 := negRes_eq_sub r0 hr0pos hr0lt
        rw [hnc0, hnc1, hnr0]
        have h1 := doubleSine_principalDoubleSineArg_mul_reflect d hd c1 c0
        have h2 := doubleSine_principalDoubleSineArg_mul_reflect d hd c0 r0
        have h3 := doubleSine_principalDoubleSineArg_mul_reflect d hd r0 c1
        linear_combination
          (doubleSine' (principalDoubleSineArg d c0 r0) (principalRoot d) *
              doubleSine' (principalDoubleSineArg d r0 c1) (principalRoot d) *
              doubleSine' (principalDoubleSineArg d ((d : ℤ) - c0) ((d : ℤ) - r0))
                (principalRoot d) *
              doubleSine' (principalDoubleSineArg d ((d : ℤ) - r0) ((d : ℤ) - c1))
                (principalRoot d)) * h1 +
            (doubleSine' (principalDoubleSineArg d r0 c1) (principalRoot d) *
              doubleSine' (principalDoubleSineArg d ((d : ℤ) - r0) ((d : ℤ) - c1))
                (principalRoot d)) * h2 +
            h3
lemma principalTripleDoubleSine_mul_negRes (d : ℕ) (hd : 3 < d) (c0 c1 : ℤ)
    (hc0 : 0 ≤ c0) (hc0' : c0 < (d : ℤ)) (hc1 : 0 ≤ c1) (hc1' : c1 < (d : ℤ))
    (hne : ¬ (c0 = 0 ∧ c1 = 0)) :
    principalTripleDoubleSine d c0 c1 * principalTripleDoubleSine d (negRes d c0) (negRes d c1) =
      (-1 : ℝ) ^ (principalSignExp d c0 c1 + principalSignExp d (negRes d c0) (negRes d c1)) := by
  have hsix := sixFactor_eq_one d hd c0 c1 hc0 hc0' hc1 hc1' hne
  rw [principalTripleDoubleSine, principalTripleDoubleSine, principalThirdIndex_negRes d c0 c1]
  set A := doubleSine' (principalDoubleSineArg d c1 c0) (principalRoot d) *
      doubleSine' (principalDoubleSineArg d c0 (principalThirdIndex d c0 c1)) (principalRoot d) *
      doubleSine' (principalDoubleSineArg d (principalThirdIndex d c0 c1) c1)
        (principalRoot d) with hA
  set B := doubleSine' (principalDoubleSineArg d (negRes d c1) (negRes d c0)) (principalRoot d) *
      doubleSine' (principalDoubleSineArg d (negRes d c0)
        (negRes d (principalThirdIndex d c0 c1))) (principalRoot d) *
      doubleSine' (principalDoubleSineArg d (negRes d (principalThirdIndex d c0 c1))
        (negRes d c1)) (principalRoot d) with hB
  have hinv : A⁻¹ * B⁻¹ = 1 := by rw [← mul_inv, hsix, inv_one]
  rw [zpow_add₀ (show (-1 : ℝ) ≠ 0 by norm_num)]
  linear_combination ((-1 : ℝ) ^ principalSignExp d c0 c1 *
    (-1 : ℝ) ^ principalSignExp d (negRes d c0) (negRes d c1)) * hinv
lemma principalSignExp_comm (d : ℕ) (p q : ℤ) :
    principalSignExp d p q = principalSignExp d q p := by
  unfold principalSignExp
  rw [add_comm p q, mul_comm p q]
private lemma even_three_d_sq_add_d (d : ℤ) : Even (3 * d ^ 2 + d) := by
  rcases Int.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨6 * k ^ 2 + k, by rw [hk]; ring⟩
  · exact ⟨6 * k ^ 2 + 7 * k + 2, by rw [hk]; ring⟩
lemma reciprocal_sign_even_zero_fst (d : ℕ) (c1 : ℤ) (hc1 : 0 < c1)
    (hc1' : c1 < (d : ℤ)) :
    Even (principalSignExp d 0 c1 + principalSignExp d 0 ((d : ℤ) - c1)) := by
  have h1 : min (d : ℤ) (0 + c1) = c1 := by rw [zero_add]; exact min_eq_right hc1'.le
  have h2 : min (d : ℤ) (0 + ((d : ℤ) - c1)) = (d : ℤ) - c1 := by
    rw [zero_add]; exact min_eq_right (by linarith)
  have heq : principalSignExp d 0 c1 + principalSignExp d 0 ((d : ℤ) - c1) =
      (d : ℤ) * ((d : ℤ) + 1) := by
    unfold principalSignExp; rw [h1, h2]; ring
  rw [heq]; exact Int.even_mul_succ_self d
lemma reciprocal_sign_even_generic (d : ℕ) (c0 c1 : ℤ) :
    Even (((d : ℤ) + 1) * (c0 - c1) +
      (principalSignExp d c0 c1 + principalSignExp d ((d : ℤ) - c0) ((d : ℤ) - c1))) := by
  obtain ⟨v, hv⟩ := even_three_d_sq_add_d (d : ℤ)
  rcases le_total (c0 + c1) (d : ℤ) with hs | hs
  · have h1 : min (d : ℤ) (c0 + c1) = c0 + c1 := min_eq_right hs
    have h2 : min (d : ℤ) (((d : ℤ) - c0) + ((d : ℤ) - c1)) = (d : ℤ) :=
      min_eq_left (by linarith)
    unfold principalSignExp
    rw [h1, h2]
    exact ⟨v + c0 - (d : ℤ) * c1 + c0 * c1, by linear_combination hv⟩
  · have h1 : min (d : ℤ) (c0 + c1) = (d : ℤ) := min_eq_left hs
    have h2 : min (d : ℤ) (((d : ℤ) - c0) + ((d : ℤ) - c1)) = ((d : ℤ) - c0) + ((d : ℤ) - c1) :=
      min_eq_right (by linarith)
    unfold principalSignExp
    rw [h1, h2]
    exact ⟨v + c0 - (d : ℤ) * c1 + c0 * c1 - (c0 + c1 - (d : ℤ)), by linear_combination hv⟩
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
def principalU (d : ℕ) : SL(2, ℤ) :=
  ⟨!![(d : ℤ) - 1, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
@[simp]
lemma coe_principalU (d : ℕ) :
    (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) =
      !![(d : ℤ) - 1, -1; 1, 0] :=
  rfl
lemma coe_principalU_sq (d : ℕ) :
    ((principalU d ^ 2 : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) =
      !![(d : ℤ) ^ 2 - 2 * d, 1 - (d : ℤ); (d : ℤ) - 1, -1] := by
  rw [Matrix.SpecialLinearGroup.coe_pow, coe_principalU]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, mul_comm]
  ring
lemma principalU_eq_T_zpow_mul_S (d : ℕ) :
    principalU d = ModularGroup.T ^ ((d : ℤ) - 1) * ModularGroup.S := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [principalU, ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
lemma principalU_fixes_principalRoot (d : ℕ) (hd : d > 3) :
    (((d : ℝ) - 1) * principalRoot d - 1) / principalRoot d = principalRoot d := by
  have hroot : principalRoot d ≠ 0 := ne_of_gt
    (lt_trans Real.zero_lt_one (one_lt_principalRoot d hd))
  field_simp
  nlinarith [principalRoot_satisfies_quadratic d hd]
theorem fltDenominator_principalU_principalRoot (d : ℕ) :
    fltDenominator (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d) =
      principalRoot d := by
  simp [fltDenominator, coe_principalU]
lemma fltDenominator_principalU_principalRoot_pos (d : ℕ) (hd : 3 < d) :
    0 < fltDenominator (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d) := by
  rw [fltDenominator_principalU_principalRoot]
  exact principalRoot_pos d hd
lemma fltDenominator_principalU_sq_principalRoot (d : ℕ) (hd : 3 < d) :
    fltDenominator ((principalU d ^ 2 : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
      (principalRoot d) = principalRoot d ^ 2 := by
  have hq := principalRoot_satisfies_quadratic d hd
  rw [fltDenominator, coe_principalU_sq]
  norm_num
  linarith
lemma flt_principalU_principalRoot (d : ℕ) (hd : 3 < d) :
    flt ((principalU d : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d) =
      principalRoot d := by
  simpa [flt, coe_principalU, sub_eq_add_neg] using principalU_fixes_principalRoot d hd
lemma flt_principalU_principalRoot_complex (d : ℕ) (hd : 3 < d) :
    flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d : ℂ) = principalRoot d := by
  rw [← ofReal_flt]
  exact_mod_cast flt_principalU_principalRoot d hd
lemma flt_principalU_sq_principalRoot (d : ℕ) (hd : 3 < d) :
    flt ((principalU d ^ 2 : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d) =
      principalRoot d := by
  apply flt_pow_of_flt_eq_self ?_ (flt_principalU_principalRoot d hd)
  rw [fltDenominator_principalU_principalRoot]
  exact (principalRoot_pos d hd).ne'
def principalA (d : ℕ) : SL(2, ℤ) :=
  principalU d ^ 3
lemma principalU_mul_principalA_mul_inv (d : ℕ) :
    principalU d * principalA d * (principalU d)⁻¹ = principalA d := by
  change principalU d * principalU d ^ 3 * (principalU d)⁻¹ = principalU d ^ 3
  group
@[simp]
lemma coe_principalA (d : ℕ) :
    (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) =
      !![((d : ℤ) - 1) * ((d : ℤ) ^ 2 - 2 * d - 1),
          -(d : ℤ) * ((d : ℤ) - 2);
        (d : ℤ) * ((d : ℤ) - 2), 1 - (d : ℤ)] := by
  rw [principalA, Matrix.SpecialLinearGroup.coe_pow, coe_principalU]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring
lemma principalA_lowerLeft_pos (d : ℕ) (hd : 3 < d) : 0 < (principalA d) 1 0 := by
  have hd4 : (4 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  rw [show (principalA d) 1 0 = (d : ℤ) * ((d : ℤ) - 2) from by simp [coe_principalA]]
  nlinarith
lemma principalA_lowerLeft_nonneg (d : ℕ) (hd : 3 < d) : 0 ≤ (principalA d) 1 0 :=
  (principalA_lowerLeft_pos d hd).le
lemma principalA_eq_T_zpow_mul_S_word (d : ℕ) :
    principalA d =
      ModularGroup.T ^ ((d : ℤ) - 1) * ModularGroup.S *
        (ModularGroup.T ^ ((d : ℤ) - 1) * ModularGroup.S) *
        (ModularGroup.T ^ ((d : ℤ) - 1) * ModularGroup.S) := by
  rw [principalA, principalU_eq_T_zpow_mul_S, pow_succ, pow_two]
lemma det_principalA (d : ℕ) :
    (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)).det = 1 :=
  (principalA d).property
lemma trace_principalA (d : ℕ) :
    Matrix.trace (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) =
      (d : ℤ) ^ 2 * ((d : ℤ) - 3) + 2 := by
  rw [coe_principalA, Matrix.trace_fin_two]
  simp
  ring
def principalDilogOrder (d : ℕ) : ℕ :=
  d ^ 2 * (d - 3)
lemma det_principalA_sub_one (d : ℕ) (hd : 3 < d) :
    ((principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).det = -(principalDilogOrder d : ℤ) := by
  unfold principalDilogOrder
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply]
  simp only [Fin.isValue, coe_principalA, neg_mul, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    ↓reduceIte, Matrix.cons_val_one, sub_sub_cancel_left, mul_neg,
    zero_ne_one, sub_zero, one_ne_zero, sub_neg_eq_add,
    Nat.cast_mul, Nat.cast_pow]
  rw [Nat.cast_sub (by omega : 3 ≤ d)]
  ring
lemma zero_lt_trace_principalA (d : ℕ) (hd : d > 3) :
    0 < Matrix.trace (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  rw [trace_principalA]
  have hd3 : 0 ≤ (d : ℤ) - 3 := by omega
  have hnonneg : 0 ≤ (d : ℤ) ^ 2 * ((d : ℤ) - 3) :=
    mul_nonneg (sq_nonneg _) hd3
  omega
def principalJacobiFactor (d : ℕ) : ℝ :=
  (d : ℝ) * ((d : ℝ) - 2) * principalRoot d + (1 - (d : ℝ))
lemma fltDenominator_principalA_principalRoot (d : ℕ) :
    fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d) =
      principalJacobiFactor d := by
  rw [fltDenominator, coe_principalA, principalJacobiFactor]
  simp
lemma one_lt_principalJacobiFactor (d : ℕ) (hd : 3 < d) : 1 < principalJacobiFactor d := by
  have hroot : 1 < principalRoot d := one_lt_principalRoot d hd
  have hdreal : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hfac : 0 < (d : ℝ) * ((d : ℝ) - 2) := by nlinarith
  rw [principalJacobiFactor]
  nlinarith
lemma principalJacobiFactor_pos (d : ℕ) (hd : 3 < d) : 0 < principalJacobiFactor d :=
  lt_trans zero_lt_one (one_lt_principalJacobiFactor d hd)
lemma fltDenominator_principalA_principalRoot_pos (d : ℕ) (hd : 3 < d) :
    0 < fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d) := by
  rw [fltDenominator_principalA_principalRoot]
  exact principalJacobiFactor_pos d hd
lemma principalJacobiFactor_ne_zero (d : ℕ) (hd : 3 < d) : principalJacobiFactor d ≠ 0 :=
  ne_of_gt (principalJacobiFactor_pos d hd)
lemma principalJacobiFactor_eq_principalRoot_pow_three (d : ℕ) (hd : 3 < d) :
    principalJacobiFactor d = principalRoot d ^ 3 := by
  have hq := principalRoot_satisfies_quadratic d hd
  rw [principalJacobiFactor]
  linear_combination -(principalRoot d + (d : ℝ) - 1) * hq
lemma one_lt_principalRoot_pow_three (d : ℕ) (hd : 3 < d) :
    1 < principalRoot d ^ 3 := by
  simpa only [← principalJacobiFactor_eq_principalRoot_pow_three d hd] using
    one_lt_principalJacobiFactor d hd
lemma principalRoot_pow_three_eq (d : ℕ) (hd : 3 < d) :
    principalRoot d ^ 3 =
      (d : ℝ) * ((d : ℝ) - 2) * principalRoot d + (1 - (d : ℝ)) := by
  simpa only [principalJacobiFactor] using
    (principalJacobiFactor_eq_principalRoot_pow_three d hd).symm
lemma principalRoot_pow_three_sub_one_irrational (d : ℕ) (hd : 3 < d) :
    Irrational (principalRoot d ^ 3 - 1) := by
  let c : ℤ := (principalA d) 1 0
  have hc : c ≠ 0 := ne_of_gt (principalA_lowerLeft_pos d hd)
  have hρ : Irrational (principalRoot d) := principalRoot_irrational d hd
  have hlin : principalRoot d ^ 3 - 1 = (c : ℝ) * principalRoot d - d := by
    rw [principalRoot_pow_three_eq d hd]
    simp [c, coe_principalA]
    ring
  rw [hlin]
  exact (hρ.intCast_mul hc).sub_intCast d
lemma fltDenominator_principalA_principalRoot_complex (d : ℕ) (hd : 3 < d) :
    fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d : ℂ) =
      (principalRoot d : ℂ) ^ 3 := by
  rw [← ofReal_fltDenominator, fltDenominator_principalA_principalRoot,
    principalJacobiFactor_eq_principalRoot_pow_three d hd, Complex.ofReal_pow]
lemma fltDenominator_principalA_principalRoot_ne_zero (d : ℕ) (hd : 3 < d) :
    fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d : ℂ) ≠ 0 := by
  rw [fltDenominator_principalA_principalRoot_complex d hd]
  exact pow_ne_zero 3 (ofReal_principalRoot_ne_zero d hd)
lemma flt_principalA_principalRoot (d : ℕ) (hd : 3 < d) :
    flt (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d) = principalRoot d := by
  have hq := principalRoot_satisfies_quadratic d hd
  have hden : fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d) ≠ 0 := by
    rw [fltDenominator_principalA_principalRoot]
    exact principalJacobiFactor_ne_zero d hd
  simp only [flt, fltDenominator, coe_principalA] at hden ⊢
  simp only [neg_mul, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one,
    Int.cast_pow, Int.cast_ofNat, Matrix.cons_val_one, Int.cast_neg] at hden ⊢
  rw [div_eq_iff hden]
  linear_combination (-(d : ℝ) * ((d : ℝ) - 2)) * hq
lemma principalA_numerator_principalRoot (d : ℕ) (hd : 3 < d) :
    ((principalA d) 0 0 : ℝ) * principalRoot d + ((principalA d) 0 1 : ℝ) =
      principalRoot d * principalRoot d ^ 3 := by
  have hden : ((principalA d) 1 0 : ℝ) * principalRoot d +
      ((principalA d) 1 1 : ℝ) = principalRoot d ^ 3 := by
    simpa [coe_principalA, principalJacobiFactor] using
      principalJacobiFactor_eq_principalRoot_pow_three d hd
  have hfix : (((principalA d) 0 0 : ℝ) * principalRoot d +
      ((principalA d) 0 1 : ℝ)) /
      (((principalA d) 1 0 : ℝ) * principalRoot d +
        ((principalA d) 1 1 : ℝ)) = principalRoot d := by
    simpa only [flt, fltDenominator] using flt_principalA_principalRoot d hd
  have hden0 : (((principalA d) 1 0 : ℝ) * principalRoot d +
      ((principalA d) 1 1 : ℝ)) ≠ 0 := by
    rw [hden]
    exact pow_ne_zero 3 (ne_of_gt (principalRoot_pos d hd))
  simpa only [hden] using (div_eq_iff hden0).mp hfix
lemma principalJacobiFactor_quadratic (d : ℕ) (hd : 3 < d) :
    principalJacobiFactor d ^ 2 - ((d : ℝ) ^ 2 * ((d : ℝ) - 3) + 2) * principalJacobiFactor d
        + 1 = 0 := by
  have hq := principalRoot_satisfies_quadratic d hd
  rw [principalJacobiFactor]
  linear_combination ((d : ℝ) * ((d : ℝ) - 2)) ^ 2 * hq
lemma principalJacobiFactor_add_inv (d : ℕ) (hd : 3 < d) :
    principalJacobiFactor d + (principalJacobiFactor d)⁻¹ = (d : ℝ) ^ 2 * ((d : ℝ) - 3) + 2 := by
  have hne := principalJacobiFactor_ne_zero d hd
  have hq := principalJacobiFactor_quadratic d hd
  field_simp
  linear_combination hq
def principalUMod (d : ℕ) : SL(2, ZMod d) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod d)) (principalU d)
@[simp]
lemma coe_principalUMod (d : ℕ) :
    (principalUMod d : (Matrix (Fin 2) (Fin 2) (ZMod d))) = !![-1, -1; 1, 0] := by
  change (principalU d : Matrix (Fin 2) (Fin 2) ℤ).map
    (Int.castRingHom (ZMod d)) = !![-1, -1; 1, 0]
  rw [coe_principalU]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
lemma principalUMod_pow_three (d : ℕ) : principalUMod d ^ 3 = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change ((principalUMod d : (Matrix (Fin 2) (Fin 2) (ZMod d))) ^ 3) i j =
    (1 : (Matrix (Fin 2) (Fin 2) (ZMod d))) i j
  rw [coe_principalUMod]
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
lemma principalA_mem_Gamma (d : ℕ) :
    principalA d ∈ CongruenceSubgroup.Gamma d := by
  rw [CongruenceSubgroup.Gamma_mem']
  rw [principalA, map_pow]
  exact principalUMod_pow_three d
private lemma principalA_dedekindSum (d n : ℕ) (hn2 : 2 ≤ n) (hnd1 : n + 1 = d) :
    dedekindSum (n : ℤ) ((d : ℤ) * ((d : ℤ) - 2)) =
      ((n : ℚ) ^ 3 - 3 * (n : ℚ) ^ 2 + 3) /
        (6 * ((d : ℚ) * ((d : ℚ) - 2))) := by
  have haux : n * n = d * (d - 2) + 1 := by
    rw [← hnd1]
    have h2 : n + 1 - 2 = n - 1 := by omega
    rw [h2]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn2
    subst hk
    have hk1 : 2 + k - 1 = k + 1 := by omega
    rw [hk1]
    ring
  have hnn1 : 1 ≤ n * n := by nlinarith [haux]
  have hkey : (((n * n - 1 : ℕ)) : ℤ) = (d : ℤ) * ((d : ℤ) - 2) := by
    rw [Nat.cast_sub hnn1]
    have : ((n * n : ℕ) : ℤ) = ((d * (d - 2) + 1 : ℕ) : ℤ) := by exact_mod_cast haux
    rw [this]
    push_cast [Nat.cast_sub (show 2 ≤ d by omega)]
    ring
  have hkeyQ : (((n * n - 1 : ℕ)) : ℚ) = (d : ℚ) * ((d : ℚ) - 2) := by
    exact_mod_cast hkey
  rw [← hkey, ← hkeyQ]
  exact dedekindSum_self_sq_sub_one n hn2
lemma rademacherInvariant_principalA (d : ℕ) (hd : 3 < d) :
    rademacherInvariant (principalA d) = 3 * (d : ℚ) - 12 := by
  unfold rademacherInvariant
  rw [coe_principalA]
  simp only [neg_mul, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, ne_eq, mul_eq_zero, Int.natCast_eq_zero, not_or,
    Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_pow,
    Int.cast_ofNat, Int.sign_mul, Int.cast_neg]
  have hcond : ¬d = 0 ∧ ¬((d : ℤ) - 2) = 0 := ⟨by omega, by omega⟩
  rw [ite_eq_left hcond]
  have hd0 : (0 : ℤ) < (d : ℤ) := by omega
  have hd2 : (0 : ℤ) < (d : ℤ) - 2 := by omega
  have htr : (0 : ℤ) < ((d : ℤ) - 1) * ((d : ℤ) ^ 2 - 2 * (d : ℤ) - 1) + (1 - (d : ℤ)) := by
    nlinarith
  rw [Int.sign_eq_one_of_pos hd0, Int.sign_eq_one_of_pos hd2, Int.sign_eq_one_of_pos htr]
  set n := d - 1 with hndef
  clear_value n
  have hn2 : 2 ≤ n := by omega
  have hnd1 : n + 1 = d := by omega
  have hndZ : (n : ℤ) = (d : ℤ) - 1 := by omega
  have hαeq : ((d : ℤ) - 1) * ((d : ℤ) ^ 2 - 2 * (d : ℤ) - 1) =
      -(n : ℤ) + (n : ℤ) * ((d : ℤ) * ((d : ℤ) - 2)) := by rw [hndZ]; ring
  have hfinal := principalA_dedekindSum d n hn2 hnd1
  rw [hαeq, dedekindSum_add_mul_right, dedekindSum_neg_left, hfinal]
  rw [show (n : ℚ) = (d : ℚ) - 1 by exact_mod_cast hndZ]
  have hd2Q : (d : ℚ) - 2 ≠ 0 := by
    exact_mod_cast (show (d : ℤ) - 2 ≠ 0 by omega)
  field_simp
  ring
end SIC
end
end

section
open scoped MatrixGroups
namespace SIC
def principalUPowerWord (d : ℕ) : ℕ → List ℤ
  | 0 => [0]
  | n + 1 => ((d : ℤ) - 1) :: principalUPowerWord d n
private lemma principalUPowerWord_ne_nil (d n : ℕ) : principalUPowerWord d n ≠ [] := by
  cases n <;> simp [principalUPowerWord]
private lemma principalUPowerWord_eq_replicate (d n : ℕ) :
    principalUPowerWord d n = List.replicate n ((d : ℤ) - 1) ++ [0] := by
  induction n with
  | zero => simp [principalUPowerWord]
  | succ n ih => simp [principalUPowerWord, ih, List.replicate_succ]
private lemma principalUPowerWord_isHJTail (d : ℕ) (hd : 3 < d) (n : ℕ) :
    IsHJTail (principalUPowerWord d n) := by
  refine ⟨principalUPowerWord_ne_nil d n, ?_⟩
  rw [principalUPowerWord_eq_replicate]
  simp only [List.dropLast_concat]
  intro x hx
  rw [List.mem_replicate] at hx
  rcases hx with ⟨-, rfl⟩
  omega
theorem wordToMatrix_principalUPowerWord (d n : ℕ) :
    wordToMatrix (principalUPowerWord d n) = principalU d ^ n := by
  induction n with
  | zero => simp [principalUPowerWord, wordToMatrix]
  | succ n ih =>
      rw [principalUPowerWord, wordToMatrix_cons_of_ne_nil _ _
        (principalUPowerWord_ne_nil d n), ih, ← principalU_eq_T_zpow_mul_S, pow_succ']
theorem hjStep_principalU_pow_succ (d : ℕ) (hd : 3 < d) (n : ℕ) :
    hjStep (principalU d ^ (n + 1)) = ((d : ℤ) - 1, principalU d ^ n) := by
  rw [← wordToMatrix_principalUPowerWord d (n + 1), principalUPowerWord,
    hjStep_wordToMatrix_cons (principalUPowerWord_isHJTail d hd n),
    wordToMatrix_principalUPowerWord]
theorem hjStep_principalA (d : ℕ) (hd : 3 < d) :
    hjStep (principalA d) = ((d : ℤ) - 1, principalU d ^ 2) := by
  simpa only [principalA] using hjStep_principalU_pow_succ d hd 2
theorem hjStep_principalU_sq (d : ℕ) (hd : 3 < d) :
    hjStep (principalU d ^ 2) = ((d : ℤ) - 1, principalU d) := by
  simpa only [pow_one] using hjStep_principalU_pow_succ d hd 1
theorem hjStep_principalU (d : ℕ) (hd : 3 < d) :
    hjStep (principalU d) = ((d : ℤ) - 1, 1) := by
  simpa only [Nat.zero_add, pow_one, pow_zero] using hjStep_principalU_pow_succ d hd 0
theorem hjStep_snd_principalA (d : ℕ) (hd : 3 < d) :
    (hjStep (principalA d)).2 = principalU d ^ 2 := by rw [hjStep_principalA d hd]
theorem hjStep_snd_principalU_sq (d : ℕ) (hd : 3 < d) :
    (hjStep (principalU d ^ 2)).2 = principalU d := by rw [hjStep_principalU_sq d hd]
theorem hjStep_snd_principalU (d : ℕ) (hd : 3 < d) :
    (hjStep (principalU d)).2 = 1 := by rw [hjStep_principalU d hd]
theorem principalU_sq_lowerLeft (d : ℕ) : (principalU d ^ 2 : SL(2, ℤ)) 1 0 = (d : ℤ) - 1 := by
  rw [coe_principalU_sq]
  norm_num
theorem principalU_lowerLeft (d : ℕ) : (principalU d : SL(2, ℤ)) 1 0 = 1 := by
  simp [coe_principalU]
end SIC
end
