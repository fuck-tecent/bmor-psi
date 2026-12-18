import Mathlib
import Conjectures.Erdos.Beal55KummerRealization
import Conjectures.MathEncyclopedia.ArtinConstantNonpower.HooleyCommon
import Conjectures.MathEncyclopedia.ArtinConstantNonpower.Hooley1A
import Conjectures.MathEncyclopedia.ArtinConstantNonpower.Hooley1B
import Conjectures.MathEncyclopedia.ArtinConstantNonpower.Hooley1C

/-!
# Worker 1 Assembly: Squarefree Kummer Field Construction, Discriminant Bound,
Splitting Criterion, and Exact Kummer Degree (Hooley 1967)

Combines:
- `Hooley1A_SplitDiscr`: `kummerField_isSplittingField`, `kummer_discr_bound`, `kummer_split_iff`
- `Hooley1B_SqrtCyclo`: `sqrt_mem_cyclotomic_iff`
- `Hooley1C_OddAndFinrank`: `odd_kummer_finrank`, `kummer_finrank_of_sqrt_iff`
-/

namespace ArtinHooleyArtinConstantNonpower

open Module NumberField Polynomial
open scoped NumberField BigOperators

section KummerAssembly

/-- Exact degree `[K_k : ℚ] = kummerDeg m u k` for all squarefree `k ≥ 1`. -/
lemma kummer_finrank {a b u : ℤ} {m k : ℕ}
    (ha : 1 < |a|) (hnsq : ¬ IsSquare a)
    (hm1 : 1 ≤ m) (hmodd : Odd m) (hab : a = b ^ m)
    (hb : ∀ q : ℕ, q.Prime → Odd q → ∀ v : ℤ, b ≠ v ^ q)
    (hu_sqf : Squarefree u) (hau : ∃ c : ℤ, a = u * c ^ 2)
    (hk_pos : 1 ≤ k) (hk_sqf : Squarefree k)
    [NumberField (kummerField a (Nat.pos_iff_ne_zero.mp hk_pos))] :
    Module.finrank ℚ (kummerField a (Nat.pos_iff_ne_zero.mp hk_pos)) = kummerDeg m u k :=
  kummer_finrank_of_sqrt_iff ha hnsq hm1 hmodd hab hb hu_sqf hau hk_pos hk_sqf
    (@sqrt_mem_cyclotomic_iff)

/-! ## Master Exported Theorem of Worker 1 -/

lemma kummerDeg_le_sq {m : ℕ} {u : ℤ} {k : ℕ} : kummerDeg m u k ≤ k * k := by
  unfold kummerDeg
  have h1 : Nat.totient k ≤ k := Nat.totient_le k
  have h2 : k / Nat.gcd k m ≤ k := Nat.div_le_self k _
  have hmul : Nat.totient k * (k / Nat.gcd k m) ≤ k * k := Nat.mul_le_mul h1 h2
  split_ifs
  · exact (Nat.div_le_self _ 2).trans hmul
  · exact hmul

lemma kummerDeg_pos {m : ℕ} {u : ℤ} {k : ℕ} (hmodd : Odd m) (hk : 1 ≤ k) :
    0 < kummerDeg m u k := by
  unfold kummerDeg
  have htot : 0 < Nat.totient k := Nat.totient_pos.mpr (by omega)
  have hg : Nat.gcd k m ≤ k := Nat.gcd_le_left m (by omega)
  have hg_pos : 0 < Nat.gcd k m := Nat.gcd_pos_of_pos_left m (by omega)
  have hk1 : 1 ≤ k / Nat.gcd k m := Nat.div_pos hg hg_pos
  split_ifs with hcond
  · have h2ndvd_g : ¬ 2 ∣ Nat.gcd k m := fun h =>
      (Nat.not_even_iff_odd.mpr hmodd) (even_iff_two_dvd.mpr (h.trans (Nat.gcd_dvd_right k m)))
    have h2_k1 : 2 ∣ k / Nat.gcd k m := by
      have hmul := Nat.mul_div_cancel' (Nat.gcd_dvd_left k m)
      have h2_prod : 2 ∣ Nat.gcd k m * (k / Nat.gcd k m) := hmul.symm ▸ hcond.2.1
      exact (Nat.Prime.dvd_mul Nat.prime_two).mp h2_prod |>.resolve_left h2ndvd_g
    have hk1_ge2 : 2 ≤ k / Nat.gcd k m := Nat.le_of_dvd (by omega) h2_k1
    have hprod : 2 ≤ Nat.totient k * (k / Nat.gcd k m) := by nlinarith
    exact Nat.div_pos hprod (by norm_num)
  · exact Nat.mul_pos htot (by omega)

theorem kummer_field_exists {a b u : ℤ} {m k : ℕ}
    (ha : 1 < |a|) (hnsq : ¬ IsSquare a)
    (hm1 : 1 ≤ m) (hmodd : Odd m) (hab : a = b ^ m)
    (hb : ∀ q : ℕ, q.Prime → Odd q → ∀ v : ℤ, b ≠ v ^ q)
    (hu_sqf : Squarefree u) (hau : ∃ c : ℤ, a = u * c ^ 2)
    (hk_pos : 1 ≤ k) (hk_sqf : Squarefree k) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
      Module.finrank ℚ K = kummerDeg m u k ∧
      Real.log |(NumberField.discr K : ℝ)| ≤
        (4 * Real.log k + 2 * Real.log (a.natAbs : ℝ)) * (Module.finrank ℚ K : ℝ) ∧
      ∀ p : ℕ, p.Prime → max 7 (max k a.natAbs) < p →
        (BK.SplitP K p ↔ allOffenders a k p) := by
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk_pos
  have ha0 : a ≠ 0 := by intro h; rw [h] at ha; norm_num at ha
  obtain ⟨hNF, hGal, hgen⟩ := kummerField_isSplittingField ha0 hk0
  let K := kummerField a hk0
  let z : K := ⟨zetaC k, zetaC_mem_kummerField a hk0⟩
  let x : K := ⟨radC a hk0, radC_mem_kummerField a hk0⟩
  have hz : IsPrimitiveRoot z k :=
    (zetaC_isPrimitiveRoot hk0).of_map_of_injective (f := K.val) Subtype.val_injective
  have hx : x ^ k = (a : K) := by
    apply Subtype.ext
    simpa [x] using radC_pow a hk0
  have hdeg : Module.finrank ℚ K = kummerDeg m u k :=
    kummer_finrank ha hnsq hm1 hmodd hab hb hu_sqf hau hk_pos hk_sqf
  have hdiscr : Real.log |(NumberField.discr K : ℝ)| ≤
      (4 * Real.log k + 2 * Real.log (a.natAbs : ℝ)) * (Module.finrank ℚ K : ℝ) :=
    kummer_discr_bound ha hk_pos K z x hz hx hgen (hdeg.le.trans kummerDeg_le_sq)
  have hsplit := kummer_split_iff ha hk_pos hk_sqf K z x hz hx hgen
  exact ⟨K, inferInstance, hNF, hGal, hdeg, hdiscr, hsplit⟩

end KummerAssembly

end ArtinHooleyArtinConstantNonpower
