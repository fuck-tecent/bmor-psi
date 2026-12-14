import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.RadiusBoost.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
# Increasing the radius of a Frobenius-stable pivot matrix

Adapted from the private radius lemmas in the community module
`Deligne1977HyperKloostermanKl3PrimeBound.FrobeniusDescent`.
The initial intertwining hypothesis is independent of the local Jordan type.
-/
/- Adapted from Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/FrobeniusDescent.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section

namespace Dwork.Birch

open scoped BigOperators Matrix Polynomial

private lemma radius_boost_step {p n d : ℕ} [Fact p.Prime] {r_c ρ : PosReal}
    (hle : ρ.1 ≤ r_c.1) (A_p : Matrix (Fin n) (Fin n) (TateDisk p r_c))
    (I : Fin d → Fin n) (Mf : Matrix (Fin n) (Fin d) (FormalField p))
    (hC_unit : IsUnit (((A_p.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p)
      (TateDisk.toPowerSeries g)) * Mf).submatrix I id).det))
    (hMfrob_formula : Mf.map (frobFormal p) =
      (A_p.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p)
        (TateDisk.toPowerSeries g)) * Mf) *
        ((A_p.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p)
          (TateDisk.toPowerSeries g)) * Mf).submatrix I id)⁻¹)
    (hMρ : ∀ i c, Mf i c ∈ Set.range (tateFracToFormal p ρ)) :
    ∀ i c, Mf i c ∈ Set.range (tateFracToFormal p (PosReal.pow ρ p)) := by
  let ιF := algebraMap (PowerSeries ℂ_[p]) (FormalField p)
  let Af : Matrix (Fin n) (Fin n) (FormalField p) :=
    A_p.map (fun g => ιF (TateDisk.toPowerSeries g))
  let C : Matrix (Fin d) (Fin d) (FormalField p) := (Af * Mf).submatrix I id
  let Mρ : Matrix (Fin n) (Fin d) (FractionRing (TateDisk p ρ)) :=
    fun i c => (hMρ i c).choose
  have hMρ_eq : Mf = Mρ.map (tateFracToFormal p ρ) := by
    ext i c; exact (hMρ i c).choose_spec.symm
  let Aρ : Matrix (Fin n) (Fin n) (FractionRing (TateDisk p ρ)) :=
    A_p.map (fun g => algebraMap (TateDisk p ρ) _ (TateDisk.restrict hle g))
  have hAρ_eq : Af = Aρ.map (tateFracToFormal p ρ) := by
    ext i j; simp only [Af, Aρ, Matrix.map_apply, tateFracToFormal_algebraMap, ιF]
    congr 1
  let Cρ : Matrix (Fin d) (Fin d) (FractionRing (TateDisk p ρ)) := (Aρ * Mρ).submatrix I id
  have hCρ_eq : C = Cρ.map (tateFracToFormal p ρ) := by
    ext a b
    simp only [C, Cρ, Matrix.submatrix_apply, id_eq, Matrix.map_apply, hAρ_eq, hMρ_eq,
      Matrix.mul_apply, map_sum, map_mul]
  have hCρ_unit : IsUnit Cρ.det := by
    rw [isUnit_iff_ne_zero]; intro h0
    have hdet : C.det = tateFracToFormal p ρ Cρ.det := by
      rw [hCρ_eq]; exact (RingHom.map_det (tateFracToFormal p ρ).toRingHom Cρ).symm
    rw [h0, map_zero] at hdet
    exact hC_unit.ne_zero hdet
  have hMfrob_in : ∀ i c, (Mf.map (frobFormal p)) i c ∈ Set.range (tateFracToFormal p ρ) := by
    intro i c
    refine ⟨((Aρ * Mρ) * Cρ⁻¹) i c, ?_⟩
    have hmap : (((Aρ * Mρ) * Cρ⁻¹).map (tateFracToFormal p ρ)) = (Af * Mf) * C⁻¹ := by
      have h1 : (Aρ * Mρ).map (tateFracToFormal p ρ) = Af * Mf := by
        rw [hAρ_eq, hMρ_eq]; exact Matrix.map_mul
      have h2 : Cρ⁻¹.map (tateFracToFormal p ρ) = C⁻¹ := by
        have hmul : C * Cρ⁻¹.map (tateFracToFormal p ρ) = 1 := by
          rw [hCρ_eq, ← Matrix.map_mul, Matrix.mul_nonsing_inv Cρ hCρ_unit]
          ext a b; simp [Matrix.one_apply]
        calc Cρ⁻¹.map (tateFracToFormal p ρ)
            = C⁻¹ * (C * Cρ⁻¹.map (tateFracToFormal p ρ)) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul C hC_unit, Matrix.one_mul]
          _ = C⁻¹ := by rw [hmul, Matrix.mul_one]
      rw [Matrix.map_mul, h1, h2]
    rw [hMfrob_formula, ← hmap]; rfl
  intro i c
  exact descend_frob_of_tateDisk_frac (hMfrob_in i c)

private lemma exists_common_tateFrac_radius {p n d : ℕ} [Fact p.Prime] {r_c : PosReal}
    (hr_c : 1 < r_c.1) (M : Matrix (Fin n) (Fin d) (OverconvergentField p)) :
    ∃ ρ₀ : PosReal, 1 < ρ₀.1 ∧ ρ₀.1 ≤ r_c.1 ∧
      ∀ i c, toFormalField p (M i c) ∈ Set.range (tateFracToFormal p ρ₀) := by
  classical
  have hentry : ∀ ic : Fin n × Fin d, ∃ ρ : PosReal, 1 < ρ.1 ∧
      toFormalField p (M ic.1 ic.2) ∈ Set.range (tateFracToFormal p ρ) := by
    intro ⟨i, c⟩
    obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := OverconvergentRing p) (M i c)
    obtain ⟨ra, hra, ga, hga⟩ := a.2
    obtain ⟨rb, hrb, gb, hgb⟩ := b.2
    let ρ := PosReal.inf ra rb
    have hρ : 1 < ρ.1 := lt_min hra hrb
    let ga' : TateDisk p ρ := TateDisk.restrict (min_le_left _ _) ga
    let gb' : TateDisk p ρ := TateDisk.restrict (min_le_right _ _) gb
    refine ⟨ρ, hρ, algebraMap (TateDisk p ρ) _ ga' / algebraMap (TateDisk p ρ) _ gb', ?_⟩
    simp only [← hab, map_div₀, tateFracToFormal_algebraMap, toFormalField_algebraMap]
    have hga' : TateDisk.toPowerSeries ga' = a.1 := by rw [← hga]; ext k; rfl
    have hgb' : TateDisk.toPowerSeries gb' = b.1 := by rw [← hgb]; ext k; rfl
    rw [hga', hgb']
  let ρfun : Fin n × Fin d → PosReal := fun ic => (hentry ic).choose
  have hρ_gt : ∀ ic, 1 < (ρfun ic).1 := fun ic => (hentry ic).choose_spec.1
  have hρ_mem : ∀ ic, toFormalField p (M ic.1 ic.2) ∈ Set.range (tateFracToFormal p (ρfun ic)) :=
    fun ic => (hentry ic).choose_spec.2
  let S : Finset (Option (Fin n × Fin d)) := Finset.univ
  let rad : Option (Fin n × Fin d) → PosReal := fun o => o.elim r_c ρfun
  obtain ⟨o₀, _, ho₀⟩ := Finset.exists_min_image S (fun o => (rad o).1) ⟨none, Finset.mem_univ _⟩
  let ρ₀ := rad o₀
  have hρ₀_gt : 1 < ρ₀.1 := by cases o₀ with | none => exact hr_c | some ic => exact hρ_gt ic
  have hρ₀_le_rc : ρ₀.1 ≤ r_c.1 := ho₀ none (Finset.mem_univ _)
  refine ⟨ρ₀, hρ₀_gt, hρ₀_le_rc, fun i c => ?_⟩
  have hle_ic : ρ₀.1 ≤ (ρfun (i, c)).1 := ho₀ (some (i, c)) (Finset.mem_univ _)
  obtain ⟨y, hy⟩ := hρ_mem (i, c)
  let res := liftFractionAlgHom (TateDisk.restrict (p := p) hle_ic)
    (TateDisk.restrict_injective hle_ic)
  refine ⟨res y, ?_⟩
  rw [← hy]
  obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective (A := TateDisk p (ρfun (i, c))) y
  simp only [map_div₀, res, liftFractionAlgHom_algebraMap, tateFracToFormal_algebraMap]
  have hres_ps : ∀ f : TateDisk p (ρfun (i, c)),
      TateDisk.toPowerSeries (TateDisk.restrict hle_ic f) = TateDisk.toPowerSeries f :=
    fun f => by ext k; simp
  rw [hres_ps u, hres_ps v]


theorem boost_intertwined {p n d : ℕ} [Fact p.Prime] {r_c : PosReal}
    (hr_c : 1 < r_c.1) (A_p : Matrix (Fin n) (Fin n) (TateDisk p r_c))
    (I : Fin d → Fin n)
    (M : Matrix (Fin n) (Fin d) (OverconvergentField p))
    (hC_unit : IsUnit (((A_p.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p)
      (TateDisk.toPowerSeries g)) * M.map (toFormalField p)).submatrix I id).det))
    (hMfrob_formula : (M.map (toFormalField p)).map (frobFormal p) =
      (A_p.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p)
        (TateDisk.toPowerSeries g)) * M.map (toFormalField p)) *
        ((A_p.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p)
          (TateDisk.toPowerSeries g)) * M.map (toFormalField p)).submatrix I id)⁻¹) :
    ∀ i c, toFormalField p (M i c) ∈ Set.range (tateFracToFormal p (PosReal.pow r_c p)) := by
  classical
  have hp : p.Prime := Fact.out
  let r₁ := PosReal.pow r_c p
  let Mf := M.map (toFormalField p)
  obtain ⟨ρ₀, hρ₀_gt, hρ₀_le, hMρ₀⟩ := exists_common_tateFrac_radius hr_c M
  have hiter : ∀ k : ℕ, ∀ i c,
      Mf i c ∈ Set.range (tateFracToFormal p (PosReal.inf r_c (PosReal.pow ρ₀ (p ^ k)))) := by
    intro k
    induction k with
    | zero =>
      intro i c
      have heq : PosReal.inf r_c (PosReal.pow ρ₀ (p ^ 0)) = ρ₀ := by
        apply Subtype.ext; simp [min_eq_right hρ₀_le]
      rw [heq]; exact hMρ₀ i c
    | succ k ih =>
      let ρk := PosReal.inf r_c (PosReal.pow ρ₀ (p ^ k))
      have hboosted := radius_boost_step (min_le_left _ _ : ρk.1 ≤ r_c.1) A_p I Mf
        hC_unit hMfrob_formula ih
      have hle_next :
          (PosReal.inf r_c (PosReal.pow ρ₀ (p ^ (k + 1)))).1 ≤ (PosReal.pow ρk p).1 := by
        simp only [PosReal.inf_val, PosReal.pow_val, ρk]
        by_cases hcmp : r_c.1 ≤ ρ₀.1 ^ (p ^ k)
        · rw [min_eq_left hcmp]
          exact (min_le_left _ _).trans (PosReal.le_pow hr_c.le hp.one_le)
        · push Not at hcmp
          rw [min_eq_right hcmp.le, ← pow_mul, ← pow_succ]
          exact min_le_right _ _
      intro i c
      obtain ⟨y, hy⟩ := hboosted i c
      let res := liftFractionAlgHom (TateDisk.restrict (p := p) hle_next)
        (TateDisk.restrict_injective hle_next)
      refine ⟨res y, ?_⟩
      rw [← hy]
      obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective (A := TateDisk p (PosReal.pow ρk p)) y
      change tateFracToFormal p _ (res (algebraMap (TateDisk p (PosReal.pow ρk p)) _ u /
          algebraMap (TateDisk p (PosReal.pow ρk p)) _ v)) =
        tateFracToFormal p (PosReal.pow ρk p) (algebraMap (TateDisk p (PosReal.pow ρk p)) _ u /
          algebraMap (TateDisk p (PosReal.pow ρk p)) _ v)
      simp only [map_div₀, res, liftFractionAlgHom_algebraMap, tateFracToFormal_algebraMap]
      have hres_ps : ∀ f : TateDisk p (PosReal.pow ρk p),
          TateDisk.toPowerSeries (TateDisk.restrict hle_next f) = TateDisk.toPowerSeries f :=
        fun f => by ext m; rfl
      rw [hres_ps u, hres_ps v]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, r_c.1 ≤ ρ₀.1 ^ (p ^ N) := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((r_c.1 - 1) / (ρ₀.1 - 1))
    refine ⟨N, ?_⟩
    have hδ : 0 < ρ₀.1 - 1 := by linarith
    have h1 : r_c.1 - 1 < (N : ℝ) * (ρ₀.1 - 1) := (div_lt_iff₀ hδ).mp hN
    have h2 : (N : ℝ) ≤ (p ^ N : ℕ) := by
      exact_mod_cast (Nat.lt_pow_self hp.one_lt (n := N)).le
    have hbern : 1 + (p ^ N : ℕ) * (ρ₀.1 - 1) ≤ (1 + (ρ₀.1 - 1)) ^ (p ^ N) :=
      one_add_mul_le_pow (by linarith) (p ^ N)
    have h3 : (N : ℝ) * (ρ₀.1 - 1) ≤ (p ^ N : ℕ) * (ρ₀.1 - 1) :=
      mul_le_mul_of_nonneg_right h2 hδ.le
    linarith [show (1 + (ρ₀.1 - 1)) ^ (p ^ N) = ρ₀.1 ^ (p ^ N) by ring]
  have hMrc : ∀ i c, Mf i c ∈ Set.range (tateFracToFormal p r_c) := by
    have heq : PosReal.inf r_c (PosReal.pow ρ₀ (p ^ N)) = r_c := by
      apply Subtype.ext; simp [min_eq_left hN]
    intro i c
    have h := hiter N i c
    rwa [heq] at h
  have hMr₁ : ∀ i c, Mf i c ∈ Set.range (tateFracToFormal p r₁) :=
    radius_boost_step le_rfl A_p I Mf hC_unit hMfrob_formula hMrc
  exact hMr₁

end Dwork.Birch
