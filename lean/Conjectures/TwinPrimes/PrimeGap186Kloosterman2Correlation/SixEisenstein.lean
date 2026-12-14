import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.SixMatrices
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.RadiusDefs
import Mathlib.FieldTheory.Minpoly.Field

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.SixEisenstein.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
The two reductions give a sixth root of the coordinate, hence an Eisenstein
obstruction to a proper invariant subspace. We use the polynomial theorem
in Deligne1977HyperKloostermanKl3PrimeBound.DifferentialIrred (Google DeepMind,
formal-papers, Apache-2.0).
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/DifferentialIrred.lean
-/

noncomputable section
namespace Dwork.Birch.Six
open scoped Matrix

/-- Assemble the two commuting endomorphisms into a sixth root. -/
theorem power_six {K : Type*} [Field K] {t : K} (ht : t ≠ 0) (hc : (675 : K) ≠ 0) :
    ((675*t^6)⁻¹ • (first t 0 * second t 0 ^ 2)) ^ 6 =
      t • (1 : Matrix (Fin 6) (Fin 6) K) := by
  have hm : (first t 0) ^ 6 = (9*t^3)^3 • (1 : Matrix (Fin 6) (Fin 6) K) := by
    calc
      _ = ((first t 0)^2)^3 := pow_mul _ 2 3
      _ = _ := by rw [first_sq, smul_pow, one_pow]
  have hn : (second t 0 ^ 2)^6 = (-3375*t^7)^4 • (1 : Matrix (Fin 6) (Fin 6) K) := by
    calc
      _ = ((second t 0)^3)^4 := (pow_mul _ 2 6).symm.trans (pow_mul _ 3 4)
      _ = _ := by rw [second_cube, smul_pow, one_pow]
  rw [smul_pow, ((reductions_commute t).pow_right 2).mul_pow, hm, hn,
    smul_mul_smul_comm, one_mul, smul_smul]
  have heq : (9*t^3)^3 * (-3375*t^7)^4 = (675*t^6)^6*t := by ring
  rw [heq, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ ht)))]

abbrev Coeff (k : Type*) [Field k] := FractionRing (Polynomial k)
def coord (k : Type*) [Field k] : Coeff k :=
  algebraMap (Polynomial k) (Coeff k) Polynomial.X

variable {k : Type*} [Field k]

/-- An invariant subspace inherits the polynomial relation. If it is nonzero
its minimal polynomial is that Eisenstein polynomial, forcing full dimension. -/
theorem sixth_obstruction (C : Matrix (Fin 6) (Fin 6) (Coeff k))
    (hc : C ^ 6 = coord k • (1 : Matrix (Fin 6) (Fin 6) (Coeff k)))
    (W : Submodule (Coeff k) (Fin 6 → Coeff k)) (hbot : W ≠ ⊥) (htop : W ≠ ⊤)
    (hinv : ∀ w ∈ W, C *ᵥ w ∈ W) : False := by
  let K := Coeff k
  have hlin : ∀ w ∈ W, C.toLin' w ∈ W := hinv
  let L : Module.End K W := C.toLin'.restrict hlin
  have hL : L^6 = coord k • (1 : Module.End K W) := by
    unfold L
    rw [Module.End.pow_restrict]
    refine LinearMap.ext fun w => Subtype.ext ?_
    change (C.toLin' ^ 6) w.1 = coord k • w.1
    rw [← Matrix.toLin'_pow, hc, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec]
  have : Nontrivial W := by
    obtain ⟨x,hx,hxn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    exact ⟨⟨⟨x,hx⟩, 0, fun h => hxn (congrArg Subtype.val h)⟩⟩
  let f : Polynomial K := Polynomial.X^6 - Polynomial.C (coord k)
  have hi : Irreducible f := Dwork.irreducible_X_pow_sub_C_X (k := k) (by decide : 2 ≤ 6)
  have hm : f.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have heval : Polynomial.aeval L f = 0 := by
    simp only [f, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hL]
    rw [Algebra.algebraMap_eq_smul_one, sub_self]
  have hmin : f = minpoly K L := minpoly.eq_of_irreducible_of_monic hi heval hm
  have hd : f ∣ L.charpoly := by rw [hmin]; exact LinearMap.minpoly_dvd_charpoly L
  have hle := Polynomial.natDegree_le_of_dvd hd L.charpoly_monic.ne_zero
  rw [LinearMap.charpoly_natDegree, show f.natDegree = 6 by simp [f]] at hle
  have hlim := Submodule.finrank_le W
  rw [Module.finrank_fin_fun] at hlim
  exact htop (Submodule.eq_top_of_finrank_eq (by
    rw [Module.finrank_fin_fun]
    exact le_antisymm hlim hle))

private lemma stable_combination {K : Type*} [Field K]
    (M N : Matrix (Fin 6) (Fin 6) K) (s : K) (W : Submodule K (Fin 6 → K))
    (hm : ∀ w ∈ W, M *ᵥ w ∈ W) (hn : ∀ w ∈ W, N *ᵥ w ∈ W) :
    ∀ w ∈ W, (s • (M * N ^ 2)) *ᵥ w ∈ W := by
  intro w hw
  rw [Matrix.smul_mulVec, sq N, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact W.smul_mem _ (hm _ (hn _ (hn _ hw)))

lemma coord_ne_zero : coord k ≠ 0 := by
  unfold coord
  exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (Coeff k))).mpr
    Polynomial.X_ne_zero

private theorem no_common_aux {K : Type*} [Field K] (t : K) (ht : t ≠ 0) (hc : (675 : K) ≠ 0)
    (hob : ∀ C : Matrix (Fin 6) (Fin 6) K, C^6 = t • (1 : Matrix (Fin 6) (Fin 6) K) →
      ∀ W : Submodule K (Fin 6 → K), W ≠ ⊥ → W ≠ ⊤ → (∀ w ∈ W, C *ᵥ w ∈ W) → False) :
    NoCommonStable (first t 0) (second t 0) := by
  intro W hb htop hm hn
  exact hob _ (power_six ht hc) W hb htop
    (stable_combination (first t 0) (second t 0) (675*t^6)⁻¹ W hm hn)

theorem no_common (hc : (675 : Coeff k) ≠ 0) :
    NoCommonStable (first (coord k) 0) (second (coord k) 0) :=
  no_common_aux (coord k) coord_ne_zero hc (sixth_obstruction (k := k))

end Dwork.Birch.Six
