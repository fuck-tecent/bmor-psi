import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPairMainTerm
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPairMainTerm2
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIJacobiReciprocity
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPsiMod
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIBoxModel
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIExactIntegralAux
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIExactIntegralTiling
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIExactIntegralL2
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIExactIntegralCross
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIExactIntegralFiber

/-!
# Exact Discrete Dispersion Model: Umbrella Entrypoint & Norm Fiber Approximation

Re-exports all definitions and theorems from:
- `RoughFIExactIntegralAux` (`boxDensityF`, `pairInteriorSum`, `boxDensityF_integral_sub_pairInteriorSum_le`),
- `RoughFIExactIntegralTiling` (2D block tiling, `oddSqfUpTo`, mod-8 and fiber counts),
- `RoughFIExactIntegralL2` (`dispModelE`, `dispC8`, `dispMainTerm`, `dispModelE_sq_sum_sub_main_le`),
- `RoughFIExactIntegralCross` (`dispModelE_cross_sum_sub_main_le`),
- `RoughFIExactIntegralFiber` (Möbius/tiling fiber helpers),

and proves `integral_boxDensityUnit_eq`, `dispModelE_pointwise_approx`, and
`dispModelE_norm_fiber_sum_approx`.
-/

open scoped BigOperators Classical
open MeasureTheory

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

section DispFiber

/-- Total continuous box integral equals `(2 * boxK X - 2) * (boxRoughs X z₀).card`. -/
theorem integral_boxDensityUnit_eq {X z₀ H : ℕ} (hX : 100000 ≤ X) (hH : 1 ≤ H)
    (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1)) :
    (∫ u : ℝ × ℝ, boxDensityUnit X z₀ H u) = (2 * (boxK X : ℝ) - 2) * ((boxRoughs X z₀).card : ℝ) := by
  have hK1 : 1 ≤ boxK X := by unfold boxK; have : 100 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega); omega
  let S : ℕ → Set (ℝ × ℝ) := fun j =>
    Set.Icc (2 : ℝ) (2 * (boxK X : ℝ)) ×ˢ Set.Ioc ((subLeft X H j : ℝ) ^ 2) ((subRight X H j : ℝ) ^ 2)
  have heq : boxDensityUnit X z₀ H = fun u => ∑ j ∈ Finset.range H,
      (S j).indicator (fun _ => ((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j) u := by
    ext u; unfold boxDensityUnit
    by_cases h1 : (2 : ℝ) ≤ u.1 ∧ u.1 ≤ 2 * (boxK X : ℝ)
    · rw [ite_eq_left h1]; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h2 : (subLeft X H j : ℝ) ^ 2 < u.2 ∧ u.2 ≤ (subRight X H j : ℝ) ^ 2
      · rw [ite_eq_left h2, Set.indicator_of_mem (show u ∈ S j from ⟨h1, h2⟩)]
      · rw [ite_eq_right h2, Set.indicator_of_notMem (show u ∉ S j from fun ⟨_, b⟩ => h2 b)]
    · rw [ite_eq_right h1]; symm
      exact Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (show u ∉ S j from fun ⟨a, _⟩ => h1 a) _
  have hint : ∀ j ∈ Finset.range H,
      Integrable ((S j).indicator (fun _ => ((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j)) volume := fun j _ =>
    (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Ioc)).mpr
      (integrableOn_const (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioc]
                              exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  rw [heq, integral_finsetSum _ hint]
  have hterm : ∀ j ∈ Finset.range H,
      (∫ u : ℝ × ℝ, (S j).indicator (fun _ => ((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j) u) =
      (2 * (boxK X : ℝ) - 2) * ((subRoughs X z₀ H j).card : ℝ) := by
    intro j _
    rw [integral_indicator_const _ (measurableSet_Icc.prod measurableSet_Ioc), smul_eq_mul]
    have hLpos := subSqLen_pos (X := X) (j := j) hH hH4
    have hK_nn : 0 ≤ 2 * (boxK X : ℝ) - 2 := by
      have hK_R : (1 : ℝ) ≤ (boxK X : ℝ) := by exact_mod_cast hK1
      linarith
    have hL_nn : 0 ≤ (subRight X H j : ℝ) ^ 2 - (subLeft X H j : ℝ) ^ 2 := subSqLen_nonneg X H j
    have hvol : (volume (S j)).toReal = (2 * (boxK X : ℝ) - 2) * subSqLen X H j := by
      dsimp only [S]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioc,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hK_nn, ENNReal.toReal_ofReal hL_nn]
      rfl
    change (volume (S j)).toReal * _ = _; rw [hvol]; field_simp [hLpos.ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.cast_sum, sum_card_subRoughs_eq hX hH]

/-- Pointwise error term for `dispModelE` at a single primitive `z` of norm `d`. -/
noncomputable def dispFiberPointwiseErr (X z₀ H M G₀ d : ℕ) : ℝ :=
  320 * (M : ℝ) / ((boxP1 X : ℝ) * (G₀ : ℝ)) +
  (2 / Real.sqrt (G₀ : ℝ)) * (annulusBoxIntegral X z₀ H M d / (d : ℝ)) +
  400000 * (H : ℝ) * ((G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) * Real.sqrt (2 * (M : ℝ)) + (G₀ : ℝ) ^ 5) / (boxP1 X : ℝ)

/-- Per-`k` lattice-to-integral approximation on `k ∈ oddSqfUpTo (G₀²)`. -/
private lemma dispFiber_per_k_bound {X z₀ H M G₀ k : ℕ} {z : GaussianInt}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1))
    (hM : 1 ≤ M) (hzre : (2 : ℤ) ∣ z.re) (hzim : ¬ (2 : ℤ) ∣ z.im) (hprim : IsPrimitive z) (hz_ne : z ≠ 0)
    (hk : k ∈ oddSqfUpTo (G₀ ^ 2)) :
    let d := z.norm.natAbs
    let Rw : ℤ := (Nat.sqrt (2 * M) : ℤ)
    let Wpri : Finset GaussianInt :=
      ((Finset.Icc (-Rw) Rw ×ˢ Finset.Icc (-Rw) Rw).image (fun xy => (⟨xy.1, xy.2⟩ : GaussianInt))).filter
        (fun w => (M : ℤ) ≤ w.norm ∧ w.norm ≤ 2 * (M : ℤ) ∧ IsPrimary w)
    let fW : GaussianInt → ℝ := fun w =>
      if ((w * z).im : ZMod 8) = 1 then
        8 * boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) *
          ∑ g ∈ oddSqfUpTo G₀, psiMod g w z / (Nat.totient g : ℝ)
      else 0
    |(∑ w ∈ Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im), fW w) -
      (∑ g ∈ oddSqfUpTo G₀, if g ∣ k then (ArithmeticFunction.moebius g : ℝ) / 4 else 0) *
        (annulusBoxIntegral X z₀ H M d / ((k : ℝ) ^ 2 * (d : ℝ)))| ≤
    (H : ℝ) * ∑ g ∈ oddSqfUpTo G₀, (7168 * (g : ℝ) * Real.sqrt (2 * (M : ℝ)) / (k : ℝ) + 86016 * (g : ℝ) ^ 2) / (boxP1 X : ℝ) := by
  dsimp only
  set d := z.norm.natAbs
  set Gset := oddSqfUpTo G₀
  set Rw : ℤ := (Nat.sqrt (2 * M) : ℤ)
  set Wpri : Finset GaussianInt :=
    ((Finset.Icc (-Rw) Rw ×ˢ Finset.Icc (-Rw) Rw).image (fun xy => (⟨xy.1, xy.2⟩ : GaussianInt))).filter
      (fun w => (M : ℤ) ≤ w.norm ∧ w.norm ≤ 2 * (M : ℤ) ∧ IsPrimary w)
  let fW : GaussianInt → ℝ := fun w =>
    if ((w * z).im : ZMod 8) = 1 then
      8 * boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) *
        ∑ g ∈ Gset, psiMod g w z / (Nat.totient g : ℝ)
    else 0
  have hmem_Wpri : ∀ w : GaussianInt, w ∈ Wpri ↔ (M : ℤ) ≤ w.norm ∧ w.norm ≤ 2 * (M : ℤ) ∧ IsPrimary w := by
    intro w; simp only [Wpri, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have hre2 : w.re.natAbs ^ 2 ≤ 2 * M := by
      have hle2 : (w.re ^ 2 : ℤ) ≤ 2 * (M : ℤ) := by rw [gnorm_eq] at h; linarith [sq_nonneg w.im]
      have h1 : ((w.re.natAbs ^ 2 : ℕ) : ℤ) = w.re ^ 2 := by push_cast; rw [sq_abs]
      have h2 : ((w.re.natAbs ^ 2 : ℕ) : ℤ) ≤ ((2 * M : ℕ) : ℤ) := by rw [h1]; push_cast; exact hle2
      exact_mod_cast h2
    have him2 : w.im.natAbs ^ 2 ≤ 2 * M := by
      have hle2 : (w.im ^ 2 : ℤ) ≤ 2 * (M : ℤ) := by rw [gnorm_eq] at h; linarith [sq_nonneg w.re]
      have h1 : ((w.im.natAbs ^ 2 : ℕ) : ℤ) = w.im ^ 2 := by push_cast; rw [sq_abs]
      have h2 : ((w.im.natAbs ^ 2 : ℕ) : ℤ) ≤ ((2 * M : ℕ) : ℤ) := by rw [h1]; push_cast; exact hle2
      exact_mod_cast h2
    have hre_le : w.re.natAbs ≤ Nat.sqrt (2 * M) := Nat.le_sqrt.mpr (by simpa [sq] using hre2)
    have him_le : w.im.natAbs ≤ Nat.sqrt (2 * M) := Nat.le_sqrt.mpr (by simpa [sq] using him2)
    refine ⟨(w.re, w.im), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩ <;> dsimp only [Rw] <;> omega
  have hk' := mem_oddSqfUpTo_iff.mp hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hLHS_k : (∑ w ∈ Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im), fW w) =
      ∑ g ∈ Gset, ∑ j ∈ Finset.range H,
        (((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j) *
        (∑ x ∈ Finset.Ico (-((Nat.sqrt (2 * M) / (k * (8 * g)) + 1 : ℕ) : ℤ) * ((8 * g : ℕ) : ℤ))
                          ((((Nat.sqrt (2 * M) / (k * (8 * g)) + 1 : ℕ) : ℤ) + 1) * ((8 * g : ℕ) : ℤ)),
         ∑ y ∈ Finset.Ico (-((Nat.sqrt (2 * M) / (k * (8 * g)) + 1 : ℕ) : ℤ) * ((8 * g : ℕ) : ℤ))
                          ((((Nat.sqrt (2 * M) / (k * (8 * g)) + 1 : ℕ) : ℤ) + 1) * ((8 * g : ℕ) : ℤ)),
          if ((x : ℝ), (y : ℝ)) ∈ fiberScaledRegion X H M k j z then
            (if IsPrimary (⟨(k : ℤ) * x, (k : ℤ) * y⟩ : GaussianInt) ∧
                (((⟨(k : ℤ) * x, (k : ℤ) * y⟩ * z).im : ZMod 8) = 1) then
              8 * (psiMod g ⟨(k : ℤ) * x, (k : ℤ) * y⟩ z / (Nat.totient g : ℝ)) else 0) else 0) := by
    have hstep1 : ∀ w ∈ Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im), fW w =
        ∑ g ∈ Gset, ∑ j ∈ Finset.range H,
          (((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j) *
          (if (2 : ℝ) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) ∧ reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ) ∧
              (subLeft X H j : ℝ) ^ 2 < imProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
              imProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j : ℝ) ^ 2 then
            (if ((w * z).im : ZMod 8) = 1 then 8 * (psiMod g w z / (Nat.totient g : ℝ)) else 0) else 0) := by
      intro w _
      dsimp only [fW]; unfold boxDensityF
      by_cases him8 : ((w * z).im : ZMod 8) = 1
      · rw [ite_eq_left him8]
        by_cases hre : (2 : ℝ) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) ∧ reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ)
        · rw [ite_eq_left hre]
          have hreord : 8 * (∑ j ∈ Finset.range H,
                if (subLeft X H j : ℝ) ^ 2 < imProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
                   imProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j : ℝ) ^ 2 then
                  ((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j else 0) *
              (∑ g ∈ Gset, psiMod g w z / (Nat.totient g : ℝ)) =
              (∑ g ∈ Gset, 8 * (psiMod g w z / (Nat.totient g : ℝ))) *
              (∑ j ∈ Finset.range H,
                if (subLeft X H j : ℝ) ^ 2 < imProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
                   imProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j : ℝ) ^ 2 then
                  ((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j else 0) := by
            rw [← Finset.mul_sum]; ring
          rw [hreord, Finset.sum_mul]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          by_cases him : (subLeft X H j : ℝ) ^ 2 < imProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
              imProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j : ℝ) ^ 2
          · rw [ite_eq_left him, ite_eq_left ⟨hre.1, hre.2, him.1, him.2⟩, ite_eq_left him8]; ring
          · rw [ite_eq_right him, ite_eq_right (fun h => him ⟨h.2.2.1, h.2.2.2⟩)]; ring
        · rw [ite_eq_right hre]; simp only [mul_zero, zero_mul]; symm
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            rw [ite_eq_right (fun h => hre ⟨h.1, h.2.1⟩), mul_zero]
      · rw [ite_eq_right him8]; symm
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          rw [ite_eq_right him8, ite_self, mul_zero]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]; congr 1
    have hg' := mem_oddSqfUpTo_iff.mp hg
    set P := 8 * g; set N := Nat.sqrt (2 * M) / (k * P) + 1
    set boxInt := Finset.Ico (-(N : ℤ) * (P : ℤ)) (((N : ℤ) + 1) * (P : ℤ))
    rw [← Finset.sum_product']
    have hbij_set : (Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im)).filter (fun w =>
        (2 : ℝ) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) ∧ reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ) ∧
        (subLeft X H j : ℝ) ^ 2 < imProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
        imProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j : ℝ) ^ 2) =
        ((boxInt ×ˢ boxInt).filter (fun xy =>
          ((xy.1 : ℝ), (xy.2 : ℝ)) ∈ fiberScaledRegion X H M k j z ∧
          IsPrimary (⟨(k : ℤ) * xy.1, (k : ℤ) * xy.2⟩ : GaussianInt))).image
          (fun xy => (⟨(k : ℤ) * xy.1, (k : ℤ) * xy.2⟩ : GaussianInt)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, hmem_Wpri, boxInt, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨⟨hM1, hM2, hpri⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩, hre1, hre2, him1, him2⟩
        have hweq : w = (⟨(k : ℤ) * a, (k : ℤ) * b⟩ : GaussianInt) := Zsqrtd.ext ha hb
        have hnorm_eq : (w.norm : ℝ) = (k : ℝ) ^ 2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) := by
          rw [gnorm_eq, ha, hb]; push_cast; ring
        have hre_eq : reProdR w ((z.re : ℝ), (z.im : ℝ)) = (k : ℝ) * reProdR z ((a : ℝ), (b : ℝ)) := by
          unfold reProdR; rw [ha, hb]; push_cast; ring
        have him_eq : imProdR w ((z.re : ℝ), (z.im : ℝ)) = (k : ℝ) * imProdR z ((a : ℝ), (b : ℝ)) := by
          unfold imProdR; rw [ha, hb]; push_cast; ring
        have hreg : ((a : ℝ), (b : ℝ)) ∈ fiberScaledRegion X H M k j z := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [div_le_iff₀ (sq_pos_of_pos hk_pos)]
            have : (M : ℝ) ≤ (w.norm : ℝ) := by exact_mod_cast hM1
            linarith
          · rw [le_div_iff₀ (sq_pos_of_pos hk_pos)]
            have : (w.norm : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hM2
            linarith
          · rwa [← hre_eq]
          · rwa [← hre_eq]
          · rwa [← him_eq]
          · rwa [← him_eq]
        have ha_le : a.natAbs ≤ Nat.sqrt (2 * M) / k := by
          have ha2 : (k * a.natAbs) ^ 2 ≤ 2 * M := by
            have hle2 : (w.re ^ 2 : ℤ) ≤ 2 * (M : ℤ) := by rw [gnorm_eq] at hM2; linarith [sq_nonneg w.im]
            have h1 : (((k * a.natAbs) ^ 2 : ℕ) : ℤ) = w.re ^ 2 := by rw [ha]; push_cast; rw [mul_pow, mul_pow, sq_abs]
            have h2 : (((k * a.natAbs) ^ 2 : ℕ) : ℤ) ≤ ((2 * M : ℕ) : ℤ) := by rw [h1]; push_cast; exact hle2
            exact_mod_cast h2
          exact (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by rw [mul_comm]; exact Nat.le_sqrt.mpr (by simpa [sq] using ha2))
        have hb_le : b.natAbs ≤ Nat.sqrt (2 * M) / k := by
          have hb2 : (k * b.natAbs) ^ 2 ≤ 2 * M := by
            have hle2 : (w.im ^ 2 : ℤ) ≤ 2 * (M : ℤ) := by rw [gnorm_eq] at hM2; linarith [sq_nonneg w.re]
            have h1 : (((k * b.natAbs) ^ 2 : ℕ) : ℤ) = w.im ^ 2 := by rw [hb]; push_cast; rw [mul_pow, mul_pow, sq_abs]
            have h2 : (((k * b.natAbs) ^ 2 : ℕ) : ℤ) ≤ ((2 * M : ℕ) : ℤ) := by rw [h1]; push_cast; exact hle2
            exact_mod_cast h2
          exact (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by rw [mul_comm]; exact Nat.le_sqrt.mpr (by simpa [sq] using hb2))
        have hNP_gt : Nat.sqrt (2 * M) / k < N * P := by
          have h1 := Nat.lt_mul_div_succ (Nat.sqrt (2 * M)) (Nat.mul_pos (by omega : 0 < k) (by omega : 0 < P))
          have h2 : Nat.sqrt (2 * M) / k * k ≤ Nat.sqrt (2 * M) := Nat.div_mul_le_self _ _
          have h3 : (k * P) * N = k * (N * P) := by ring
          have h4 : k * (Nat.sqrt (2 * M) / k) < k * (N * P) := by dsimp only [N] at h3 ⊢; linarith
          exact Nat.lt_of_mul_lt_mul_left h4
        have hNP_int : ((Nat.sqrt (2 * M) / k : ℕ) : ℤ) < (N : ℤ) * (P : ℤ) := by exact_mod_cast hNP_gt
        have hNP_neg : -(N : ℤ) * (P : ℤ) = -((N : ℤ) * (P : ℤ)) := by ring
        have hNP_hi : ((N : ℤ) + 1) * (P : ℤ) = (N : ℤ) * (P : ℤ) + (P : ℤ) := by ring
        have hP_nn : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg P
        refine ⟨(a, b), ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hreg, hweq ▸ hpri⟩, hweq.symm⟩
        · rw [hNP_neg]; omega
        · rw [hNP_hi]; omega
        · rw [hNP_neg]; omega
        · rw [hNP_hi]; omega
      · rintro ⟨⟨a, b⟩, ⟨_, hreg, hpri⟩, rfl⟩
        have hnorm_eq : ((⟨(k : ℤ) * a, (k : ℤ) * b⟩ : GaussianInt).norm : ℝ) =
            (k : ℝ) ^ 2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) := by rw [gnorm_eq]; push_cast; ring
        have hre_eq : reProdR (⟨(k : ℤ) * a, (k : ℤ) * b⟩ : GaussianInt) ((z.re : ℝ), (z.im : ℝ)) =
            (k : ℝ) * reProdR z ((a : ℝ), (b : ℝ)) := by unfold reProdR; push_cast; ring
        have him_eq : imProdR (⟨(k : ℤ) * a, (k : ℤ) * b⟩ : GaussianInt) ((z.re : ℝ), (z.im : ℝ)) =
            (k : ℝ) * imProdR z ((a : ℝ), (b : ℝ)) := by unfold imProdR; push_cast; ring
        have hM1 : (M : ℤ) ≤ (⟨(k : ℤ) * a, (k : ℤ) * b⟩ : GaussianInt).norm := by
          have h1 := (div_le_iff₀ (sq_pos_of_pos hk_pos)).mp hreg.1
          exact_mod_cast (by linarith : (M : ℝ) ≤ ((⟨(k : ℤ) * a, (k : ℤ) * b⟩ : GaussianInt).norm : ℝ))
        have hM2 : (⟨(k : ℤ) * a, (k : ℤ) * b⟩ : GaussianInt).norm ≤ 2 * (M : ℤ) := by
          have h1 := (le_div_iff₀ (sq_pos_of_pos hk_pos)).mp hreg.2.1
          exact_mod_cast (by linarith : ((⟨(k : ℤ) * a, (k : ℤ) * b⟩ : GaussianInt).norm : ℝ) ≤ 2 * (M : ℝ))
        exact ⟨⟨⟨hM1, hM2, hpri⟩, ⟨a, rfl⟩, ⟨b, rfl⟩⟩, by rw [hre_eq]; exact hreg.2.2.1,
          by rw [hre_eq]; exact hreg.2.2.2.1, by rw [him_eq]; exact hreg.2.2.2.2.1, by rw [him_eq]; exact hreg.2.2.2.2.2⟩
    have hLHS_filt : (∑ w ∈ Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im),
        if (2 : ℝ) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) ∧ reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ) ∧
           (subLeft X H j : ℝ) ^ 2 < imProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
           imProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j : ℝ) ^ 2 then
          (if ((w * z).im : ZMod 8) = 1 then 8 * (psiMod g w z / (Nat.totient g : ℝ)) else 0) else 0) =
        ∑ w ∈ (Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im)).filter (fun w =>
          (2 : ℝ) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) ∧ reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ) ∧
          (subLeft X H j : ℝ) ^ 2 < imProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
          imProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X H j : ℝ) ^ 2),
          if ((w * z).im : ZMod 8) = 1 then 8 * (psiMod g w z / (Nat.totient g : ℝ)) else 0 :=
      (Finset.sum_filter _ _).symm
    have hRHS_filt : (∑ xy ∈ boxInt ×ˢ boxInt,
        if ((xy.1 : ℝ), (xy.2 : ℝ)) ∈ fiberScaledRegion X H M k j z then
          (if IsPrimary (⟨(k : ℤ) * xy.1, (k : ℤ) * xy.2⟩ : GaussianInt) ∧
              (((⟨(k : ℤ) * xy.1, (k : ℤ) * xy.2⟩ * z).im : ZMod 8) = 1) then
            8 * (psiMod g ⟨(k : ℤ) * xy.1, (k : ℤ) * xy.2⟩ z / (Nat.totient g : ℝ)) else 0) else 0) =
        ∑ xy ∈ (boxInt ×ˢ boxInt).filter (fun xy =>
          ((xy.1 : ℝ), (xy.2 : ℝ)) ∈ fiberScaledRegion X H M k j z ∧
          IsPrimary (⟨(k : ℤ) * xy.1, (k : ℤ) * xy.2⟩ : GaussianInt)),
          if (((⟨(k : ℤ) * xy.1, (k : ℤ) * xy.2⟩ * z).im : ZMod 8) = 1) then
            8 * (psiMod g ⟨(k : ℤ) * xy.1, (k : ℤ) * xy.2⟩ z / (Nat.totient g : ℝ)) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun xy _ => ?_
      by_cases h1 : ((xy.1 : ℝ), (xy.2 : ℝ)) ∈ fiberScaledRegion X H M k j z <;>
      by_cases h2 : IsPrimary (⟨(k : ℤ) * xy.1, (k : ℤ) * xy.2⟩ : GaussianInt) <;>
      simp [h1, h2]
    have hinj : ∀ a ∈ (boxInt ×ˢ boxInt).filter (fun xy =>
          ((xy.1 : ℝ), (xy.2 : ℝ)) ∈ fiberScaledRegion X H M k j z ∧
          IsPrimary (⟨(k : ℤ) * xy.1, (k : ℤ) * xy.2⟩ : GaussianInt)),
        ∀ b ∈ (boxInt ×ˢ boxInt).filter (fun xy =>
          ((xy.1 : ℝ), (xy.2 : ℝ)) ∈ fiberScaledRegion X H M k j z ∧
          IsPrimary (⟨(k : ℤ) * xy.1, (k : ℤ) * xy.2⟩ : GaussianInt)),
        (⟨(k : ℤ) * a.1, (k : ℤ) * a.2⟩ : GaussianInt) = (⟨(k : ℤ) * b.1, (k : ℤ) * b.2⟩ : GaussianInt) → a = b := by
      intro a _ b _ heq
      have hk_neZ : (k : ℤ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      exact Prod.ext (mul_left_cancel₀ hk_neZ (congrArg Zsqrtd.re heq))
                     (mul_left_cancel₀ hk_neZ (congrArg Zsqrtd.im heq))
    rw [hLHS_filt, hRHS_filt, hbij_set, Finset.sum_image hinj]
  have hRHS_k : (∑ g ∈ Gset, if g ∣ k then (ArithmeticFunction.moebius g : ℝ) / 4 else 0) *
      (annulusBoxIntegral X z₀ H M d / ((k : ℝ) ^ 2 * (d : ℝ))) =
      ∑ g ∈ Gset, ∑ j ∈ Finset.range H,
        (((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j) *
        ((if g ∣ k then (ArithmeticFunction.moebius g : ℝ) / 4 else 0) * (volume (fiberScaledRegion X H M k j z)).toReal) := by
    rw [← sum_volume_fiberScaledRegion_eq (X := X) (z₀ := z₀) (H := H) (M := M) hk'.1 hz_ne, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hLHS_k, hRHS_k]; simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  calc _ ≤ ∑ g ∈ Gset, ∑ _j ∈ Finset.range H,
          (7168 * (g : ℝ) * Real.sqrt (2 * (M : ℝ)) / (k : ℝ) + 86016 * (g : ℝ) ^ 2) / (boxP1 X : ℝ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
            dispFiber_per_kgj_bound hX hH hH4 hM hzre hzim hprim hz_ne hk hg))
    _ = (H : ℝ) * ∑ g ∈ Gset, (7168 * (g : ℝ) * Real.sqrt (2 * (M : ℝ)) / (k : ℝ) + 86016 * (g : ℝ) ^ 2) / (boxP1 X : ℝ) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]

/-- **Theorem 2c (pointwise)**: Exact Möbius-inversion approximation of `dispModelE X z₀ H M G₀ z`
for any primitive `z` with `2 ∣ z.re` and `¬ 2 ∣ z.im`. -/
theorem dispModelE_pointwise_approx {X z₀ H M G₀ : ℕ} {z : GaussianInt}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1))
    (hM : 1 ≤ M) (hG₀ : 1 ≤ G₀)
    (hzre : (2 : ℤ) ∣ z.re) (hzim : ¬ (2 : ℤ) ∣ z.im) (hprim : IsPrimitive z) (hz_ne : z ≠ 0) :
    let d := z.norm.natAbs
    |dispModelE X z₀ H M G₀ z - (1 / (4 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d| ≤
      dispFiberPointwiseErr X z₀ H M G₀ d := by
  dsimp only
  set d := z.norm.natAbs
  set Gset := oddSqfUpTo G₀
  set Kset := oddSqfUpTo (G₀ ^ 2)
  set Kmax := max (G₀ ^ 2) (Nat.sqrt (2 * M))
  set Kall := oddSqfUpTo Kmax
  have hP1 : 4 ≤ boxP1 X := (box_params_ge hX).1
  have hP1_pos : (0 : ℝ) < (boxP1 X : ℝ) := by exact_mod_cast (by omega : 0 < boxP1 X)
  have hd_pos_nat : 1 ≤ d := by
    have hzn : 0 < z.norm := by
      rw [gnorm_eq]; by_contra hle; push Not at hle
      have hre0 : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
      have him0 : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
      exact hz_ne (Zsqrtd.ext hre0 him0)
    have : (d : ℤ) = z.norm := Int.natAbs_of_nonneg hzn.le
    omega
  set Rw : ℤ := (Nat.sqrt (2 * M) : ℤ)
  set Wpri : Finset GaussianInt :=
    ((Finset.Icc (-Rw) Rw ×ˢ Finset.Icc (-Rw) Rw).image (fun xy => (⟨xy.1, xy.2⟩ : GaussianInt))).filter
      (fun w => (M : ℤ) ≤ w.norm ∧ w.norm ≤ 2 * (M : ℤ) ∧ IsPrimary w)
  have hmem_Wpri : ∀ w : GaussianInt, w ∈ Wpri ↔ (M : ℤ) ≤ w.norm ∧ w.norm ≤ 2 * (M : ℤ) ∧ IsPrimary w := by
    intro w; simp only [Wpri, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have hre2 : w.re.natAbs ^ 2 ≤ 2 * M := by
      have hle2 : (w.re ^ 2 : ℤ) ≤ 2 * (M : ℤ) := by rw [gnorm_eq] at h; linarith [sq_nonneg w.im]
      have h1 : ((w.re.natAbs ^ 2 : ℕ) : ℤ) = w.re ^ 2 := by push_cast; rw [sq_abs]
      have h2 : ((w.re.natAbs ^ 2 : ℕ) : ℤ) ≤ ((2 * M : ℕ) : ℤ) := by rw [h1]; push_cast; exact hle2
      exact_mod_cast h2
    have him2 : w.im.natAbs ^ 2 ≤ 2 * M := by
      have hle2 : (w.im ^ 2 : ℤ) ≤ 2 * (M : ℤ) := by rw [gnorm_eq] at h; linarith [sq_nonneg w.re]
      have h1 : ((w.im.natAbs ^ 2 : ℕ) : ℤ) = w.im ^ 2 := by push_cast; rw [sq_abs]
      have h2 : ((w.im.natAbs ^ 2 : ℕ) : ℤ) ≤ ((2 * M : ℕ) : ℤ) := by rw [h1]; push_cast; exact hle2
      exact_mod_cast h2
    have hre_le : w.re.natAbs ≤ Nat.sqrt (2 * M) := Nat.le_sqrt.mpr (by simpa [sq] using hre2)
    have him_le : w.im.natAbs ≤ Nat.sqrt (2 * M) := Nat.le_sqrt.mpr (by simpa [sq] using him2)
    refine ⟨(w.re, w.im), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩ <;> dsimp only [Rw] <;> omega
  let fW : GaussianInt → ℝ := fun w =>
    if ((w * z).im : ZMod 8) = 1 then
      8 * boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) *
        ∑ g ∈ Gset, psiMod g w z / (Nat.totient g : ℝ)
    else 0
  have hdisp_eq : dispModelE X z₀ H M G₀ z = ∑ w ∈ Wpri, if IsPrimitive w then fW w else 0 := by
    unfold dispModelE; rw [ite_eq_left ⟨hzre, hzim⟩, Finset.mul_sum]
    have hfilt_eq : Wpri.filter IsPrimitive = primaryPrimitiveSet M := by
      ext w; rw [Finset.mem_filter, hmem_Wpri, mem_primaryPrimitiveSet_iff]; tauto
    rw [← Finset.sum_filter, hfilt_eq]
    refine Finset.sum_congr rfl fun w _ => ?_; dsimp only [fW]
    by_cases h : ((w * z).im : ZMod 8) = 1
    · rw [ite_eq_left h, ite_eq_left h]; ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  -- Möbius inversion of `IsPrimitive w` on `Wpri`
  have hmoeb_inv : dispModelE X z₀ H M G₀ z =
      ∑ k ∈ Kall, (ArithmeticFunction.moebius k : ℝ) *
        ∑ w ∈ Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im), fW w := by
    rw [hdisp_eq]
    have hpt : ∀ w ∈ Wpri, (if IsPrimitive w then fW w else 0) =
        ∑ k ∈ Kall, if (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im then (ArithmeticFunction.moebius k : ℝ) * fW w else 0 := by
      intro w hw
      have hw' := (hmem_Wpri w).mp hw
      set g_w := Int.gcd w.re w.im
      have hgw_pos : 1 ≤ g_w := by
        by_contra h0; have : g_w = 0 := by omega
        have hre0 : w.re = 0 := (Int.gcd_eq_zero_iff.mp this).1
        rcases hw'.2.2 with ⟨hr, _, _⟩; omega
      have hgw_odd : Odd g_w := by
        have hnd2 : ¬ 2 ∣ g_w := by
          intro h2; have h2re : (2 : ℤ) ∣ w.re := dvd_trans (Int.natCast_dvd_natCast.mpr h2) (Int.gcd_dvd_left w.re w.im)
          rcases h2re with ⟨t, ht⟩; rcases hw'.2.2 with ⟨hr, _, _⟩; omega
        rw [Nat.odd_iff]; omega
      have hgw_le : g_w ≤ Kmax := by
        have hsq : g_w ^ 2 ≤ 2 * M := by
          have hd1 : (g_w : ℤ) ∣ w.re := Int.gcd_dvd_left w.re w.im
          have hd2 : (g_w : ℤ) ∣ w.im := Int.gcd_dvd_right w.re w.im
          rcases hd1 with ⟨a, ha⟩; rcases hd2 with ⟨b, hb⟩
          have hnorm : w.norm = (g_w : ℤ) ^ 2 * (a ^ 2 + b ^ 2) := by rw [gnorm_eq, ha, hb]; ring
          have hab1 : (1 : ℤ) ≤ a ^ 2 + b ^ 2 := by
            by_contra h0; have : a ^ 2 + b ^ 2 = 0 := by linarith [sq_nonneg a, sq_nonneg b]
            rw [this, mul_zero] at hnorm; omega
          have : ((g_w ^ 2 : ℕ) : ℤ) ≤ ((2 * M : ℕ) : ℤ) := by push_cast; nlinarith [sq_nonneg (g_w : ℤ)]
          exact_mod_cast this
        exact (Nat.le_sqrt.mpr (by simpa [sq] using hsq)).trans (le_max_right _ _)
      have hdiv_sum : (∑ k ∈ Kall, if (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im then (ArithmeticFunction.moebius k : ℝ) else 0) =
          if IsPrimitive w then (1 : ℝ) else 0 := by
        have hsub : g_w.divisors.filter Squarefree = Kall.filter (fun k : ℕ => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im) := by
          ext k; simp only [Finset.mem_filter, Nat.mem_divisors, Kall, mem_oddSqfUpTo_iff]
          constructor
          · rintro ⟨⟨hkg, _⟩, hsq⟩
            have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hkg (by omega)
            have hkle : k ≤ Kmax := (Nat.le_of_dvd (by omega) hkg).trans hgw_le
            have hkodd : Odd k := by
              have hnd : ¬ 2 ∣ k := fun h2 => by
                have := Nat.odd_iff.mp hgw_odd; have := Nat.dvd_iff_mod_eq_zero.mp (dvd_trans h2 hkg); omega
              rw [Nat.odd_iff]; omega
            exact ⟨⟨hk1, hkle, hkodd, hsq⟩,
              dvd_trans (Int.natCast_dvd_natCast.mpr hkg) (Int.gcd_dvd_left w.re w.im),
              dvd_trans (Int.natCast_dvd_natCast.mpr hkg) (Int.gcd_dvd_right w.re w.im)⟩
          · rintro ⟨⟨_, _, _, hsq⟩, h1, h2⟩
            have hkg : k ∣ g_w := Int.dvd_gcd h1 h2
            exact ⟨⟨hkg, by omega⟩, hsq⟩
        rw [← Finset.sum_filter, ← hsub]
        have hdrop : (∑ k ∈ g_w.divisors.filter Squarefree, (ArithmeticFunction.moebius k : ℝ)) =
            ∑ k ∈ g_w.divisors, (ArithmeticFunction.moebius k : ℝ) :=
          Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnot => by
            have hns : ¬ Squarefree k := fun hs => hnot (Finset.mem_filter.mpr ⟨‹_›, hs⟩)
            rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns, Int.cast_zero]
        rw [hdrop, sum_moebius_divisors_eq hgw_pos]; rfl
      calc (if IsPrimitive w then fW w else 0) = (if IsPrimitive w then (1 : ℝ) else 0) * fW w := by split_ifs <;> ring
        _ = (∑ k ∈ Kall, if (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im then (ArithmeticFunction.moebius k : ℝ) else 0) * fW w := by rw [hdiv_sum]
        _ = _ := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
  set Ktail := Kall.filter (fun k => G₀ ^ 2 < k)
  have hKall_split : dispModelE X z₀ H M G₀ z =
      (∑ k ∈ Kset, (ArithmeticFunction.moebius k : ℝ) *
        ∑ w ∈ Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im), fW w) +
      (∑ k ∈ Ktail, (ArithmeticFunction.moebius k : ℝ) *
        ∑ w ∈ Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im), fW w) := by
    rw [hmoeb_inv]
    have hpart := (Finset.sum_filter_add_sum_filter_not Kall (fun k => k ≤ G₀ ^ 2)
      (fun k => (ArithmeticFunction.moebius k : ℝ) * ∑ w ∈ Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im), fW w)).symm
    rw [hpart]; congr 1
    · congr 1; ext k; simp only [Finset.mem_filter, Kset, Kall, mem_oddSqfUpTo_iff]
      exact ⟨fun h => ⟨h.1.1, h.2, h.1.2.2⟩, fun h => ⟨⟨h.1, h.2.1.trans (le_max_left _ _), h.2.2⟩, h.2.1⟩⟩
    · congr 1; ext k; simp only [Finset.mem_filter, Ktail, not_le]
  -- Bound 1: Tail `k > G₀²`
  have htail_bd := dispFiber_tail_bound (X := X) (z₀ := z₀) (H := H) (M := M) (G₀ := G₀) (z := z) hX hM hG₀
  dsimp only at htail_bd
  -- Bound 2: Main range `k ∈ Kset` vs `MainK`
  set MainK : ℝ := ∑ k ∈ Kset, (ArithmeticFunction.moebius k : ℝ) *
      (∑ g ∈ Gset, if g ∣ k then (ArithmeticFunction.moebius g : ℝ) / 4 else 0) *
      (annulusBoxIntegral X z₀ H M d / ((k : ℝ) ^ 2 * (d : ℝ)))
  have hmain_tiling : |(∑ k ∈ Kset, (ArithmeticFunction.moebius k : ℝ) *
      ∑ w ∈ Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im), fW w) - MainK| ≤
      400000 * (H : ℝ) * ((G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) * Real.sqrt (2 * (M : ℝ)) + (G₀ : ℝ) ^ 5) / (boxP1 X : ℝ) := by
    dsimp only [MainK]; simp_rw [← Finset.sum_sub_distrib, mul_assoc, ← mul_sub]
    have hGset_card : (Gset.card : ℝ) ≤ (G₀ : ℝ) := by
      have : Gset.card ≤ (Finset.Icc 1 G₀).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc] at this; exact_mod_cast (by omega : Gset.card ≤ G₀)
    have hKset_card : (Kset.card : ℝ) ≤ (G₀ : ℝ) ^ 2 := by
      have : Kset.card ≤ (Finset.Icc 1 (G₀ ^ 2)).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc] at this; exact_mod_cast (by omega : Kset.card ≤ G₀ ^ 2)
    have hsum_g : (∑ g ∈ Gset, (g : ℝ)) ≤ (G₀ : ℝ) ^ 2 := by
      calc _ ≤ ∑ _g ∈ Gset, (G₀ : ℝ) := Finset.sum_le_sum fun g hg => by exact_mod_cast (mem_oddSqfUpTo_iff.mp hg).2.1
        _ = (Gset.card : ℝ) * (G₀ : ℝ) := by simp
        _ ≤ (G₀ : ℝ) * (G₀ : ℝ) := mul_le_mul_of_nonneg_right hGset_card (Nat.cast_nonneg _)
        _ = (G₀ : ℝ) ^ 2 := by ring
    have hsum_g2 : (∑ g ∈ Gset, (g : ℝ) ^ 2) ≤ (G₀ : ℝ) ^ 3 := by
      calc _ ≤ ∑ _g ∈ Gset, (G₀ : ℝ) ^ 2 := Finset.sum_le_sum fun g hg =>
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (mem_oddSqfUpTo_iff.mp hg).2.1) 2
        _ = (Gset.card : ℝ) * (G₀ : ℝ) ^ 2 := by simp
        _ ≤ (G₀ : ℝ) * (G₀ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hGset_card (sq_nonneg _)
        _ = (G₀ : ℝ) ^ 3 := by ring
    have hsum_inv_k : (∑ k ∈ Kset, (1 : ℝ) / (k : ℝ)) ≤ Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1 := by
      have hsub : Kset ⊆ Finset.Icc 1 (G₀ ^ 2) := Finset.filter_subset _ _
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (harmonic_sum_le_log_add_one (by nlinarith : 1 ≤ G₀ ^ 2))
    calc _ ≤ ∑ k ∈ Kset, ((H : ℝ) * ∑ g ∈ Gset, (7168 * (g : ℝ) * Real.sqrt (2 * (M : ℝ)) / (k : ℝ) + 86016 * (g : ℝ) ^ 2) / (boxP1 X : ℝ)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          rw [abs_mul]
          have hpk := dispFiber_per_k_bound (X := X) (z₀ := z₀) (H := H) (M := M) (G₀ := G₀) hX hH hH4 hM hzre hzim hprim hz_ne hk
          dsimp only at hpk
          calc _ ≤ 1 * ((H : ℝ) * ∑ g ∈ Gset, (7168 * (g : ℝ) * Real.sqrt (2 * (M : ℝ)) / (k : ℝ) + 86016 * (g : ℝ) ^ 2) / (boxP1 X : ℝ)) :=
                mul_le_mul (abs_moebius_le_one k) hpk (abs_nonneg _) (by norm_num)
            _ = _ := one_mul _
      _ = ((H : ℝ) / (boxP1 X : ℝ)) *
            (7168 * Real.sqrt (2 * (M : ℝ)) * (∑ g ∈ Gset, (g : ℝ)) * (∑ k ∈ Kset, (1 : ℝ) / (k : ℝ)) +
             86016 * (Kset.card : ℝ) * (∑ g ∈ Gset, (g : ℝ) ^ 2)) := by
          rw [← Finset.mul_sum]
          have h1 : (∑ k ∈ Kset, ∑ g ∈ Gset, (7168 * (g : ℝ) * Real.sqrt (2 * (M : ℝ)) / (k : ℝ) + 86016 * (g : ℝ) ^ 2) / (boxP1 X : ℝ)) =
              (1 / (boxP1 X : ℝ)) *
                (7168 * Real.sqrt (2 * (M : ℝ)) * (∑ g ∈ Gset, (g : ℝ)) * (∑ k ∈ Kset, (1 : ℝ) / (k : ℝ)) +
                 86016 * (Kset.card : ℝ) * (∑ g ∈ Gset, (g : ℝ) ^ 2)) := by
            simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
            rw [one_div, inv_mul_eq_div]; congr 1
            congr 1
            · rw [Finset.sum_comm]
              calc ∑ g ∈ Gset, ∑ k ∈ Kset, 7168 * (g : ℝ) * Real.sqrt (2 * (M : ℝ)) / (k : ℝ)
                  = ∑ g ∈ Gset, (7168 * Real.sqrt (2 * (M : ℝ)) * (g : ℝ)) * ∑ k ∈ Kset, (1 : ℝ) / (k : ℝ) :=
                    Finset.sum_congr rfl fun g _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
                _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
            · rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
          rw [h1]; ring
      _ ≤ ((H : ℝ) / (boxP1 X : ℝ)) *
            (7168 * Real.sqrt (2 * (M : ℝ)) * (G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) +
             86016 * (G₀ : ℝ) ^ 2 * (G₀ : ℝ) ^ 3) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hsum_g (by positivity)) hsum_inv_k
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hKset_card (by norm_num)) hsum_g2
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ ≤ 400000 * (H : ℝ) * ((G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) * Real.sqrt (2 * (M : ℝ)) + (G₀ : ℝ) ^ 5) / (boxP1 X : ℝ) := by
          have hlog_nn : 0 ≤ Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1 := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ ((G₀ ^ 2 : ℕ) : ℝ) by exact_mod_cast (by nlinarith : 1 ≤ G₀ ^ 2))
            linarith
          have hnn1 : 0 ≤ (G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) * Real.sqrt (2 * (M : ℝ)) := by positivity
          have hnn2 : 0 ≤ (G₀ : ℝ) ^ 5 := by positivity
          rw [div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ hP1_pos.le
          have hmul_le : (H : ℝ) * (7168 * Real.sqrt (2 * (M : ℝ)) * (G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) +
              86016 * (G₀ : ℝ) ^ 2 * (G₀ : ℝ) ^ 3) ≤
              (H : ℝ) * (400000 * ((G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) * Real.sqrt (2 * (M : ℝ)) + (G₀ : ℝ) ^ 5)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            linarith [show 7168 * Real.sqrt (2 * (M : ℝ)) * (G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) =
              7168 * ((G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) * Real.sqrt (2 * (M : ℝ))) by ring,
              show 86016 * (G₀ : ℝ) ^ 2 * (G₀ : ℝ) ^ 3 = 86016 * (G₀ : ℝ) ^ 5 by ring]
          linarith [show (H : ℝ) * (400000 * ((G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) * Real.sqrt (2 * (M : ℝ)) + (G₀ : ℝ) ^ 5)) =
            400000 * (H : ℝ) * ((G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) * Real.sqrt (2 * (M : ℝ)) + (G₀ : ℝ) ^ 5) by ring]
      _ = _ := by ring
  -- Bound 3: Möbius cancellation on `MainK`
  have hMainK_bd := dispFiber_mainK_bound (X := X) (z₀ := z₀) (H := H) (M := M) hG₀ hd_pos_nat
  -- Combine all 3 bounds
  rw [hKall_split]; unfold dispFiberPointwiseErr
  set S_K := ∑ k ∈ Kset, (ArithmeticFunction.moebius k : ℝ) *
      ∑ w ∈ Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im), fW w
  set S_T := ∑ k ∈ Ktail, (ArithmeticFunction.moebius k : ℝ) *
      ∑ w ∈ Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im), fW w
  have hid : S_K + S_T - (1 / (4 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d =
      S_T + ((S_K - MainK) + (MainK - (1 / (4 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d)) := by ring
  rw [hid]
  have t1 := abs_add_le S_T ((S_K - MainK) + (MainK - (1 / (4 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d))
  have t2 := abs_add_le (S_K - MainK) (MainK - (1 / (4 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d)
  linarith

/-- **Theorem 2c (norm fiber sum)**: For every odd squarefree `d ∈ [1, X / M]`, the sum of
`dispModelE X z₀ H M G₀ z` over the norm-`d` fiber `{z ∈ zBox X M | z.norm.natAbs = d}` equals
`(rho d / (2 * d)) * annulusBoxIntegral X z₀ H M d` up to `2 * rho d * dispFiberPointwiseErr`. -/
theorem dispModelE_norm_fiber_sum_approx {X z₀ H M G₀ d : ℕ}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1))
    (hM : 1 ≤ M) (hG₀ : 1 ≤ G₀)
    (hd1 : 1 ≤ d) (hd_le : d ≤ X / M) (hodd : Odd d) (hsqf : Squarefree d) :
    |(∑ z ∈ (zBox X M).filter (fun z => z.norm.natAbs = d), dispModelE X z₀ H M G₀ z) -
      ((rho d : ℝ) / (2 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d| ≤
    2 * (rho d : ℝ) * dispFiberPointwiseErr X z₀ H M G₀ d := by
  set F := (zBox X M).filter (fun z => z.norm.natAbs = d ∧ (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im)
  have hfilt : (∑ z ∈ (zBox X M).filter (fun z => z.norm.natAbs = d), dispModelE X z₀ H M G₀ z) =
      ∑ z ∈ F, dispModelE X z₀ H M G₀ z := by
    symm; refine Finset.sum_subset (fun z hz => by
        rcases Finset.mem_filter.mp hz with ⟨hzB, hd, _⟩; exact Finset.mem_filter.mpr ⟨hzB, hd⟩)
      (fun z hz hnot => by
        rcases Finset.mem_filter.mp hz with ⟨hzB, hd⟩
        have hnp : ¬ ((2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im) := fun h => hnot (Finset.mem_filter.mpr ⟨hzB, hd, h.1, h.2⟩)
        unfold dispModelE; exact ite_eq_right hnp)
  have hcardF : (F.card : ℝ) = 2 * (rho d : ℝ) := by
    exact_mod_cast card_zBox_norm_evenOdd_eq_two_mul_rho hd1 hd_le hodd hsqf
  have hmain_eq : ((rho d : ℝ) / (2 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d =
      ∑ _z ∈ F, (1 / (4 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d := by
    rw [Finset.sum_const, nsmul_eq_mul, hcardF]; ring
  rw [hfilt, hmain_eq, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ z ∈ F, |dispModelE X z₀ H M G₀ z - (1 / (4 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ F, dispFiberPointwiseErr X z₀ H M G₀ d := Finset.sum_le_sum fun z hz => by
          rcases Finset.mem_filter.mp hz with ⟨hzB, hzd, hzre, hzim⟩
          have hz_ne : z ≠ 0 := by intro h0; subst h0; simp at hzd; omega
          have hprim : IsPrimitive z := isPrimitive_of_squarefree_norm (hzd.symm ▸ hsqf)
          have hpt := dispModelE_pointwise_approx (X := X) (z₀ := z₀) (H := H) (M := M) (G₀ := G₀)
            hX hH hH4 hM hG₀ hzre hzim hprim hz_ne
          dsimp only at hpt; rwa [hzd] at hpt
    _ = 2 * (rho d : ℝ) * dispFiberPointwiseErr X z₀ H M G₀ d := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardF]

end DispFiber

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
