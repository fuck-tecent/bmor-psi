import Mathlib
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation
import Conjectures.Erdos.SkolemContactRestriction
import Conjectures.Erdos.SkolemDifferentDivisibility
import Conjectures.Erdos.SkolemRadicalLift

open NumberField
open scoped NumberField

private theorem skpDescent : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
    ∀ (m : ℕ) (y : Fin m → K), (∀ i, y i ≠ 0) →
    ∀ (S : Finset (NumberField.FinitePlace K)) (T : Finset (NumberField.FinitePlace L)),
    (∀ v, v ∈ S ↔ ∃ i j, v (y i) ≠ v (y j)) →
    (∀ w, w ∈ T ↔ ∃ i j, w (algebraMap K L (y i)) ≠ w (algebraMap K L (y j))) →
    let d := (Module.finrank ℚ K : ℝ)
    let e := (Module.finrank ℚ L : ℝ)
    let R := (Real.log |(NumberField.discr K : ℝ)| +
      ∑ v ∈ S, Real.log (v.maximalIdeal.asIdeal.absNorm : ℝ)) / d
    let U := (Real.log |(NumberField.discr L : ℝ)| +
      ∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) / e
    R ≤ U) := by
  classical
  intro K _ _ L _ _ _ m y hy S T hS hT
  have hres := Conjectures.Erdos.SkolemContactRestriction K L m y hy S T hS hT
  have hdiv :
      ((discr K).natAbs * ∏ v ∈ S, v.maximalIdeal.asIdeal.absNorm) ^ Module.finrank K L ∣
        (discr L).natAbs * ∏ w ∈ T, w.maximalIdeal.asIdeal.absNorm := by
    have hdif := Conjectures.Erdos.SkolemDifferentDivisibility K L S
    have hrad := Conjectures.Erdos.SkolemRadicalLift K L S T hres
    dsimp only at hdif hrad
    rw [hrad] at hdif
    have hnorm := map_dvd Ideal.absNorm hdif
    rw [Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
      map_prod, map_mul, map_prod] at hnorm
    rw [mul_pow, natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L),
      mul_comm (Ideal.absNorm _), mul_assoc]
    exact mul_dvd_mul_left _ hnorm
  let mass (F : Type) [Field F] [NumberField F] (U : Finset (NumberField.FinitePlace F)) :=
    (NumberField.discr F).natAbs * ∏ v ∈ U, v.maximalIdeal.asIdeal.absNorm
  have hp (F : Type) [Field F] [NumberField F] (v : NumberField.FinitePlace F) :
      0 < v.maximalIdeal.asIdeal.absNorm :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.maximalIdeal.ne_bot)
  have hd (F : Type) [Field F] [NumberField F] : 0 < (NumberField.discr F).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  have hm (F : Type) [Field F] [NumberField F] (U : Finset (NumberField.FinitePlace F)) :
      0 < mass F U := Nat.mul_pos (hd F) (Finset.prod_pos fun v _ => hp F v)
  have hlog (F : Type) [Field F] [NumberField F] (U : Finset (NumberField.FinitePlace F)) :
      Real.log (mass F U : ℝ) = Real.log |(NumberField.discr F : ℝ)| +
        ∑ v ∈ U, Real.log (v.maximalIdeal.asIdeal.absNorm : ℝ) := by
    have h₁ : ((NumberField.discr F).natAbs : ℝ) ≠ 0 := by exact_mod_cast (hd F).ne'
    have h₂ (v : NumberField.FinitePlace F) : (v.maximalIdeal.asIdeal.absNorm : ℝ) ≠ 0 := by
      exact_mod_cast (hp F v).ne'
    unfold mass
    rw [Nat.cast_mul, Nat.cast_prod, Real.log_mul h₁ (Finset.prod_ne_zero_iff.mpr
      (fun v _ => h₂ v)), Real.log_prod (fun v _ => h₂ v), Nat.cast_natAbs, Int.cast_abs]
  have ht : mass K S ^ Module.finrank K L ≤ mass L T := Nat.le_of_dvd (hm L T) hdiv
  have h := Real.log_le_log (by exact_mod_cast pow_pos (hm K S) (Module.finrank K L) :
    (0 : ℝ) < (mass K S : ℝ) ^ Module.finrank K L) (by exact_mod_cast ht :
      (mass K S : ℝ) ^ Module.finrank K L ≤ (mass L T : ℝ))
  rw [Real.log_pow, hlog K S, hlog L T] at h
  have hdK : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hdL : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  dsimp only
  rw [div_le_div_iff₀ hdK hdL, ← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul]
  convert mul_le_mul_of_nonneg_right h hdK.le using 1
  ring

theorem Conjectures.Erdos.SkolemPointFieldTransfer : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
    ∀ (m : ℕ) (y : Fin m → K), (∀ i, y i ≠ 0) →
    ∀ A B : ℝ, 0 ≤ A →
    (∀ S : Finset (NumberField.FinitePlace K),
    (∀ v, v ∈ S ↔ ∃ i j, v (y i) ≠ v (y j)) →
      Height.logHeight y / (Module.finrank ℚ K : ℝ) ≤ A *
        ((Real.log |(NumberField.discr K : ℝ)| + ∑ v ∈ S, Real.log (v.maximalIdeal.asIdeal.absNorm : ℝ))
          / (Module.finrank ℚ K : ℝ)) + B) →
    ∃ T : Finset (NumberField.FinitePlace L),
    (∀ w, w ∈ T ↔ ∃ i j, w (algebraMap K L (y i)) ≠ w (algebraMap K L (y j))) ∧
      Height.logHeight (fun i => algebraMap K L (y i)) / (Module.finrank ℚ L : ℝ) ≤ A *
        ((Real.log |(NumberField.discr L : ℝ)| + ∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ))
          / (Module.finrank ℚ L : ℝ)) + B) := by
  classical
  intro K _ _ L _ _ _ m y hy A B hA h
  have support (F : Type) [Field F] [NumberField F] (z : Fin m → F) (hz : ∀ i, z i ≠ 0) :
      ∃ U : Finset (FinitePlace F), ∀ v, v ∈ U ↔ ∃ i j, v (z i) ≠ v (z j) := by
    have hf : Set.Finite {v : FinitePlace F | ∃ i j, v (z i) ≠ v (z j)} := by
      refine (Set.finite_iUnion (fun i => show {v : FinitePlace F | v (z i) ≠ 1}.Finite from
        FinitePlace.hasFiniteMulSupport (hz i))).subset ?_
      rintro v ⟨i, j, hij⟩
      by_cases hi : v (z i) = 1
      · exact Set.mem_iUnion.mpr ⟨j, fun hj => hij (hi.trans (Eq.symm hj))⟩
      · exact Set.mem_iUnion.mpr ⟨i, hi⟩
    exact ⟨hf.toFinset, fun v => hf.mem_toFinset⟩
  obtain ⟨S, hS⟩ := support K y hy
  obtain ⟨T, hT⟩ := support L (algebraMap K L ∘ y) fun i => (map_ne_zero (algebraMap K L)).mpr (hy i)
  refine ⟨T, hT, ?_⟩
  have hrad := skpDescent K L m y hy S T hS hT
  have heq : Height.logHeight (fun i => algebraMap K L (y i)) / (Module.finrank ℚ L : ℝ) =
      Height.logHeight y / (Module.finrank ℚ K : ℝ) := by
    change Height.logHeight (algebraMap K L ∘ y) / _ = _
    rw [← NumberField.finrank_nsmul_logHeight, nsmul_eq_mul,
      ← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul, mul_comm (Module.finrank ℚ K : ℝ)]
    exact mul_div_mul_left _ _ (by exact_mod_cast (Module.finrank_pos (R := K) (M := L)).ne')
  rw [heq]
  exact (h S hS).trans (add_le_add_left (mul_le_mul_of_nonneg_left hrad hA) B)
