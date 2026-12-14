import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.EightLead
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Simultaneous reduction of a flag

Take a minor of maximal valuation and normalize directly over the fraction
field. Replacing a single pivot row bounds every entry of the normalized
matrix. The residue space is the span of all integral reductions, so it
preserves inclusion and is independent of the chosen minor.

This adapts the pivot argument of our earlier
FriedlanderIwaniec1985Tau3Ap58over115.DiskPivot and its community source
Deligne1977HyperKloostermanKl3PrimeBound.DifferentialIrred.
-/

/- Adapted from Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/DifferentialIrred.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section

namespace Dwork.FKM.Reduction

open scoped Matrix

variable {K O F : Type*} [Field K] [CommRing O] [Field F] {n d : ℕ}

private lemma integral_pivots (A : ValuationSubring K)
    (W : Submodule K (Fin n → K)) (hdim : Module.finrank K W = d) :
    ∃ (I : Fin d → Fin n) (M : Matrix (Fin n) (Fin d) K),
      (∀ c : Fin d, (fun i => M i c) ∈ W) ∧ M.submatrix I id = 1 ∧
      (∀ v ∈ W, v = M *ᵥ (v ∘ I)) ∧ (∀ i c, M i c ∈ A) := by
  classical
  obtain ⟨J, V, hcols, hsub, hrep⟩ := exists_pivot_basis_matrix W hdim
  obtain ⟨I, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d → Fin n))
    (fun U => A.valuation (V.submatrix U id).det) ⟨J, Finset.mem_univ _⟩
  let B := V.submatrix I id
  have hdet : B.det ≠ 0 := by
    apply A.valuation.pos_iff.mp
    refine lt_of_lt_of_le ?_ (hmax J (Finset.mem_univ _))
    rw [hsub, Matrix.det_one, map_one]
    exact zero_lt_one
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet
  let M := V * B⁻¹
  have hm : M * B = V := by
    rw [show M = V * B⁻¹ from rfl, Matrix.mul_assoc, Matrix.nonsing_inv_mul B hB, Matrix.mul_one]
  refine ⟨I, M, ?_, ?_, ?_, ?_⟩
  · intro c
    have heq : (fun i => M i c) = ∑ j : Fin d, B⁻¹ j c • (fun i => V i j) := by
      ext i
      simp only [M, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [heq]
    exact W.sum_mem fun j _ => W.smul_mem _ (hcols j)
  · have heq : M.submatrix I id = B * B⁻¹ := by
      ext a c
      simp [M, B, Matrix.mul_apply]
    exact heq.trans (Matrix.mul_nonsing_inv B hB)
  · intro v hv
    have heq : v ∘ I = B *ᵥ (v ∘ J) := funext fun a => congrFun (hrep v hv) (I a)
    rw [heq, Matrix.mulVec_mulVec, hm]
    exact hrep v hv
  · intro i c
    have hrow : (∑ j : Fin d, M i j • B j) = V i := by
      ext k
      rw [← hm]
      simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hup : B.updateRow c (V i) = V.submatrix (Function.update I c i) id := by
      ext j k
      by_cases hj : j = c
      · subst j; simp
      · simp [B, hj]
    have heq := Matrix.det_updateRow_sum B c (M i)
    rw [hrow, hup, smul_eq_mul] at heq
    have hh := hmax (Function.update I c i) (Finset.mem_univ _)
    rw [heq] at hh
    obtain ⟨u, hu⟩ := (A.valuation_le_iff _ _).mp hh
    have hmu : M i c = (u : K) := mul_right_cancel₀ hdet hu.symm
    rw [hmu]
    exact u.2

def shadow (ι : O →+* K) (ρ : O →+* F) (W : Submodule K (Fin n → K)) :
    Submodule F (Fin n → F) :=
  Submodule.span F {z | ∃ y : Fin n → O, ι ∘ y ∈ W ∧ ρ ∘ y = z}

lemma shadow_mono (ι : O →+* K) (ρ : O →+* F) {U W : Submodule K (Fin n → K)}
    (h : U ≤ W) : shadow ι ρ U ≤ shadow ι ρ W := by
  apply Submodule.span_mono
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨y, h hy, rfl⟩

lemma shadow_mem (ι : O →+* K) (ρ : O →+* F) {W : Submodule K (Fin n → K)}
    {x : Fin n → O} (hx : ι ∘ x ∈ W) : ρ ∘ x ∈ shadow ι ρ W :=
  Submodule.subset_span ⟨x, hx, rfl⟩

private lemma shadow_rank (A : ValuationSubring K) (ρ : A.toSubring →+* F)
    (W : Submodule K (Fin n → K)) :
    Module.finrank F (shadow A.toSubring.subtype ρ W) = Module.finrank K W := by
  classical
  let m := Module.finrank K W
  obtain ⟨I, M, hcols, hpiv, hrep, hint⟩ := integral_pivots A W (d := m) rfl
  let P : Matrix (Fin n) (Fin m) A.toSubring := fun i j => ⟨M i j, hint i j⟩
  let Q := P.map ρ
  let cols := fun j : Fin m => fun i => Q i j
  have hid (a j : Fin m) : Q (I a) j = if a = j then 1 else 0 := by
    have hj : P (I a) j = if a = j then 1 else 0 := by
      apply Subtype.ext
      have hp := congrFun (congrFun hpiv a) j
      simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hp
      split_ifs at hp ⊢ with h
      · exact hp
      · exact hp
    simp [Q, hj, apply_ite ρ]
  have hli : LinearIndependent F cols := by
    rw [Fintype.linearIndependent_iff]
    intro f hf a
    have hh := congrFun hf (I a)
    simp [cols, Finset.sum_apply, hid] at hh
    exact hh
  have heq : shadow A.toSubring.subtype ρ W = Submodule.span F (Set.range cols) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨y,hy,rfl⟩
      have hy' : y = P *ᵥ (y ∘ I) := by
        ext i
        change A.toSubring.subtype (y i) = A.toSubring.subtype ((P *ᵥ (y ∘ I)) i)
        rw [RingHom.map_mulVec]
        exact congrFun (hrep _ hy) i
      change ρ ∘ y ∈ Submodule.span F (Set.range cols)
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun j => ρ (y (I j)), ?_⟩
      ext i
      rw [Function.comp_apply, congrFun hy' i, RingHom.map_mulVec]
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Q, cols]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact shadow_mem A.toSubring.subtype ρ (x := fun i => P i j) (hcols j)
  rw [heq, finrank_span_eq_card hli, Fintype.card_fin]

variable {p : ℕ} [Fact p.Prime] {r : PosReal}

private def tateValuation (p : ℕ) [Fact p.Prime] (r : PosReal) :
    ValuationSubring (FractionRing (TateDisk p r)) where
  toSubring := tateFracValSubring p r
  mem_or_inv_mem' x := by
    obtain ⟨a, b, hb, hx⟩ := IsFractionRing.div_surjective (A := TateDisk p r) x
    rcases le_total ‖a‖ ‖b‖ with h|h
    · exact .inl ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, hx.symm, h⟩
    · have ha : a ≠ 0 := norm_pos_iff.mp
        (lt_of_lt_of_le (norm_pos_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)) h)
      exact .inr ⟨b, a, ha, by rw [← hx, inv_div], h⟩

theorem finrank_shadow (γ : ℂ_[p]) (hγ : ‖γ‖ * r.1 = 1)
    (W : Submodule (FractionRing (TateDisk p r)) (Fin n → FractionRing (TateDisk p r))) :
    Module.finrank (FractionRing (Polynomial (PadicResField p)))
      (shadow (tateFracValSubring p r).subtype (redFrac γ hγ) W) =
      Module.finrank (FractionRing (TateDisk p r)) W :=
  shadow_rank (tateValuation p r) (redFrac γ hγ) W

end Dwork.FKM.Reduction
