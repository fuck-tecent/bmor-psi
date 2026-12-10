import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.MajW.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.Step3Cells

/-! Proposition 10.17, Step 3: `Q^maj_{Y,T}` (weight `cellTW U T`) as a sum over six-tuples
with two open-interval conditions, and its doubly twisted sums as `QmajY2`.
Block (e), owner KTe. -/

namespace KcSec10.Cells

open Complex Finset
open Classical

/-- The index set of six-tuples `(a, b, m, r, n, s)`. -/
noncomputable def sIdx (N k : ℕ) (lam : ℕ → ℝ) (I₁ I₂ : Finset ℕ) (Y : ℕ) :
    Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  KcThm26.AY N k lam Y ×ˢ (KcThm26.AY N k lam Y ×ˢ (I₁ ×ˢ (I₁ ×ˢ (I₂ ×ˢ I₂))))

/-- The term of `Q^maj` without the cells. -/
noncomputable def Gt (N : ℕ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (α β : ℕ → ℂ) (Y : ℕ) (U : Finset ℕ)
    (i : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℂ :=
  ((KcSec10.W.setInd U i.1 * KcSec10.W.setInd U i.2.1 * η ((i.1 : ℝ) / (Y : ℝ)) *
      η ((i.2.1 : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
    α i.2.2.1 * star (α i.2.2.2.1) * β i.2.2.2.2.1 * star (β i.2.2.2.2.2) *
    KcThm26.Hmaj N ψ A₀ Y ((i.2.1 : ℤ) * i.2.2.1 * i.2.2.2.2.1 - (i.1 : ℤ) * i.2.2.2.1 *
      i.2.2.2.2.2) i.1 i.2.1

theorem QmajYw_cell_eq (N k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (I₁ I₂ : Finset ℕ)
    (hI₁ : ∀ m ∈ I₁, 1 ≤ m) (hI₂ : ∀ n ∈ I₂, 1 ≤ n) (α β : ℕ → ℂ) (Y : ℕ) (U : Finset ℕ)
    (T : ℕ → ℝ × ℝ) :
    KcSec10.W.QmajYw N k lam η ψ A₀ I₁ I₂ α β Y (KcSec10.W.cellTW U T) =
      ∑ i ∈ sIdx N k lam I₁ I₂ Y,
        (if cLo T i.1 < ((i.2.2.1 * i.2.2.2.2.1 : ℕ) : ℝ) ∧
            ((i.2.2.1 * i.2.2.2.2.1 : ℕ) : ℝ) < cHi T i.1 then
          (if cLo T i.2.1 < ((i.2.2.2.1 * i.2.2.2.2.2 : ℕ) : ℝ) ∧
              ((i.2.2.2.1 * i.2.2.2.2.2 : ℕ) : ℝ) < cHi T i.2.1 then
            Gt N η ψ A₀ α β Y U i else 0) else 0) := by
  unfold KcSec10.W.QmajYw sIdx
  simp only [Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun r hr =>
    Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun s hs => ?_
  have hmn : 1 ≤ m * n := Nat.mul_le_mul (hI₁ m hm) (hI₂ n hn)
  have hrs : 1 ≤ r * s := Nat.mul_le_mul (hI₁ r hr) (hI₂ s hs)
  have c1 := cell_iff T a (m * n) hmn
  have c2 := cell_iff T b (r * s) hrs
  simp only [KcSec10.W.cellTW, KcSec10.W.cellInd, Gt]
  by_cases h1 : (T a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (T a).2 <;>
    by_cases h2 : (T b).1 ≤ ((r * s : ℕ) : ℝ) ∧ ((r * s : ℕ) : ℝ) ≤ (T b).2
  · rw [if_pos h1, if_pos h2, if_pos (c1.mp h1), if_pos (c2.mp h2)]
    push_cast; ring
  · rw [if_pos h1, if_neg h2, if_pos (c1.mp h1), if_neg (fun h => h2 (c2.mpr h))]
    push_cast; ring
  · rw [if_neg h1, if_neg (fun h => h1 (c1.mpr h))]
    push_cast; ring
  · rw [if_neg h1, if_neg (fun h => h1 (c1.mpr h))]
    push_cast; ring

lemma star_tw_neg (α : ℕ → ℂ) (t : ℝ) (r : ℕ) :
    star (tw α (-t) r) = star (α r) * (r : ℂ) ^ (I * (t : ℂ)) := by
  unfold tw
  rw [star_mul', Complex.star_def, conj_natCpow]
  congr 2
  simp [map_mul, Complex.conj_I, Complex.conj_ofReal]

theorem twisted_eq (N k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (I₁ I₂ : Finset ℕ)
    (α β : ℕ → ℂ) (Y : ℕ) (U : Finset ℕ) (t t' : ℝ) (h h' : ℕ → ℂ) :
    ∑ i ∈ sIdx N k lam I₁ I₂ Y, h' i.2.1 * (h i.1 * Gt N η ψ A₀ α β Y U i *
        (((i.2.2.1 * i.2.2.2.2.1 : ℕ) : ℕ) : ℂ) ^ (I * (t : ℂ))) *
        (((i.2.2.2.1 * i.2.2.2.2.2 : ℕ) : ℕ) : ℂ) ^ (I * (t' : ℂ)) =
      KcSec10.MajW.QmajY2 N k lam η ψ A₀ I₁ I₂ (fun x => h x * (KcSec10.W.setInd U x : ℂ))
        (fun x => h' x * (KcSec10.W.setInd U x : ℂ)) (tw α t) (tw β t) (tw α (-t'))
        (tw β (-t')) Y := by
  unfold KcSec10.MajW.QmajY2 sIdx
  simp only [Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
  rw [star_tw_neg, star_tw_neg]
  simp only [Gt, tw]
  push_cast
  rw [Complex.natCast_mul_natCast_cpow, Complex.natCast_mul_natCast_cpow]
  ring

lemma norm_Hmaj_le (N : ℕ) (ψ : ℝ → ℝ) (hψ : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) (A₀ : ℝ) (Y : ℕ) (t : ℤ)
    (a b : ℕ) : ‖KcThm26.Hmaj N ψ A₀ Y t a b‖ ≤ 1 := by
  unfold KcThm26.Hmaj
  split_ifs
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    set f := fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
      (((t / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ))
    set S := KcThm26.majorArcs (Real.log N) A₀ Y
    have hS : S ⊆ Set.Icc (0 : ℝ) 1 := fun θ hθ => ⟨hθ.1, hθ.2.1⟩
    have hvol : MeasureTheory.volume S ≤ 1 := by
      calc MeasureTheory.volume S ≤ MeasureTheory.volume (Set.Icc (0 : ℝ) 1) :=
            MeasureTheory.measure_mono hS
        _ = 1 := by simp
    have hfin : MeasureTheory.volume S < ⊤ := lt_of_le_of_lt hvol ENNReal.one_lt_top
    have hf : ∀ θ ∈ S, ‖f θ‖ ≤ 1 := by
      intro θ _
      simp only [f]
      rw [Complex.norm_exp]
      simp
    have hint := MeasureTheory.norm_setIntegral_le_of_norm_le_const hfin hf
    have hv : (MeasureTheory.volume S).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hvol
      simpa using this
    have hψ1 := hψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ)))
    rw [abs_of_nonneg hψ1.1]
    have h1 : ‖∫ θ in S, f θ‖ ≤ 1 := by
      refine hint.trans ?_
      simpa [MeasureTheory.measureReal_def] using hv
    calc ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) * ‖∫ θ in S, f θ‖ ≤ 1 * 1 :=
          mul_le_mul hψ1.2 h1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · simp

end KcSec10.Cells
