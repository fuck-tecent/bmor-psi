import Mathlib
import Conjectures.Erdos.Ms19ContactVector
import Conjectures.Erdos.SkolemRadicalDescent
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation

theorem Conjectures.Erdos.Ms19CountExtension : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
    ∀ (m : ℕ) (t : Fin m → K), (∀ i, t i ≠ 0 ∧ t i ≠ 1) →
    ∀ C : ℝ,
    (∃ S : Finset (NumberField.FinitePlace K),
    (∀ w, w ∈ S ↔ ∃ i, w (t i) ≠ 1 ∨ w (t i - 1) < 1) ∧
    (∑ i, Height.logHeight ![t i, (1 : K)] / (Module.finrank ℚ K : ℝ)) / 2 ≤
      (Real.log |(NumberField.discr K : ℝ)| + ∑ w ∈ S, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ))
      / (Module.finrank ℚ K : ℝ) + C) →
    let u := fun i => algebraMap K L (t i)
    ∃ S : Finset (NumberField.FinitePlace L),
    (∀ w, w ∈ S ↔ ∃ i, w (u i) ≠ 1 ∨ w (u i - 1) < 1) ∧
    (∑ i, Height.logHeight ![u i, (1 : L)] / (Module.finrank ℚ L : ℝ)) / 2 ≤
      (Real.log |(NumberField.discr L : ℝ)| + ∑ w ∈ S, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ))
      / (Module.finrank ℚ L : ℝ) + C) := by
  classical
  intro K _ _ L _ _ _ m t ht C h u
  obtain ⟨S, hS, hb⟩ := h
  let e : Fin m × Fin 3 ≃ Fin (m * 3) := finProdFinEquiv
  let y : Fin (m * 3) → K := fun j => ![t (e.symm j).1, t (e.symm j).1 - 1, (1 : K)] (e.symm j).2
  let z : Fin (m * 3) → L := fun j => ![u (e.symm j).1, u (e.symm j).1 - 1, (1 : L)] (e.symm j).2
  have hu (i : Fin m) : u i ≠ 0 ∧ u i ≠ 1 :=
    ⟨(map_ne_zero (algebraMap K L)).mpr (ht i).1,
      fun he => (ht i).2 ((algebraMap K L).injective (he.trans (map_one _).symm))⟩
  have hk := Conjectures.Erdos.Ms19ContactVector K m t ht
  have hl := Conjectures.Erdos.Ms19ContactVector L m u hu
  have heq (j) : algebraMap K L (y j) = z j := by
    dsimp only [y, z]
    generalize (e.symm j).2 = r
    fin_cases r <;> simp [u]
  have hf : Set.Finite {v : NumberField.FinitePlace L | ∃ i j, v (z i) ≠ v (z j)} := by
    refine (Set.finite_iUnion (fun i => show {v : NumberField.FinitePlace L | v (z i) ≠ 1}.Finite from
      NumberField.FinitePlace.hasFiniteMulSupport (hl.1 i))).subset ?_
    rintro v ⟨i, j, hij⟩
    by_cases hi : v (z i) = 1
    · exact Set.mem_iUnion.mpr ⟨j, fun hj => hij (hi.trans (Eq.symm hj))⟩
    · exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let T := hf.toFinset
  have hT (w) : w ∈ T ↔ ∃ i j, w (z i) ≠ w (z j) := hf.mem_toFinset
  refine ⟨T, fun w => (hT w).trans (hl.2 w).symm, ?_⟩
  have hrad := Conjectures.Erdos.SkolemRadicalDescent K L (m * 3) y hk.1 S T
    (fun v => (hS v).trans (hk.2 v)) (fun w => by simp only [heq]; exact hT w)
  have hh (i : Fin m) : Height.logHeight ![u i, (1 : L)] / (Module.finrank ℚ L : ℝ) =
      Height.logHeight ![t i, (1 : K)] / (Module.finrank ℚ K : ℝ) := by
    have hv : ![u i, (1 : L)] = algebraMap K L ∘ ![t i, (1 : K)] := by
      funext j
      fin_cases j <;> simp [u]
    rw [hv, ← NumberField.finrank_nsmul_logHeight, nsmul_eq_mul,
      ← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul, mul_comm (Module.finrank ℚ K : ℝ)]
    exact mul_div_mul_left _ _ (by exact_mod_cast (Module.finrank_pos (R := K) (M := L)).ne')
  simp_rw [hh]
  exact hb.trans (add_le_add_left hrad C)
