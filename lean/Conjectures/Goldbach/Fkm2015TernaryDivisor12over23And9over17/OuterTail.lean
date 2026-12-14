import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.OuterFourier
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.PrimeCubic
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TaperedDefs
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.WindowSize
import Conjectures.Goldbach.HeathBrown1986Tau3Ap21over41.HBMass

/-!
High-frequency tails. One short convolution gives the ratio
2 X^(-3/10000) on a discarded frequency. The first interval coefficient
is retained for summation by the interval estimate in Goldbach #2699.
-/

noncomputable section
open Finset Dwork.Tau

namespace Dwork.FKM

variable {p : ℕ} [NeZero p]

def freqCut (P : ℝ) (F : ZMod p → ℂ) (r : ZMod p) : ℂ :=
  (chi P r.valMinAbs : ℂ) * F r

def fMass (F : ZMod p → ℂ) : ℝ :=
  ∑ r ∈ univ.erase (0 : ZMod p), ‖F r‖

def decay (X : ℕ) : ℝ := (2:ℝ)^1000 * (X:ℝ)^(-(3/10:ℝ))

structure CutMass (P A E : ℝ) (F : ZMod p → ℂ) : Prop where
  full : fMass F ≤ A
  low : fMass (freqCut P F) ≤ A
  high : fMass (F - freqCut P F) ≤ E * A

lemma fMass_nonneg (F : ZMod p → ℂ) : 0 ≤ fMass F :=
  sum_nonneg fun _ _ => norm_nonneg _

lemma norm_coef_range (L : ℕ) (r : ZMod p) :
    ‖coef (range L) r‖ = ‖coef (Ioc 0 L) r‖ := by
  have he : coef (Ioc 0 L) r = phase (-r) * coef (range L) r := by
    unfold coef
    rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range, Nat.add_sub_add_right,
      Nat.sub_zero, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← phase_add]
    congr 1
    push_cast
    ring
  rw [he, norm_mul, norm_phase, one_mul]

private lemma norm_ratio (B : ℕ) (hB : 1 ≤ B) (r : ZMod p) :
    ‖coef (range B) r / (B:ℂ)‖ ≤ 1 := by
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hB', one_mul, norm_coef_range]
  simpa only [Nat.card_Ioc, Nat.sub_zero] using norm_coef_le_card (Ioc 0 B) r

private lemma width_saving {X U : ℕ} (hX : 0 < X) (hU : 0 < U)
    (hw : WindowSize X p U) {r : ZMod p} (hr : r ≠ 0)
    (ht : freqScale X p U < |(r.valMinAbs : ℝ)|) :
    ‖coef (range (width X U)) r / (width X U:ℂ)‖ ≤ 2 * (X:ℝ)^(-(3/10000:ℝ)) := by
  let d : ℝ := ((min r.val (-r).val : ℕ) : ℝ)
  have hd : 0 < d := by
    unfold d
    exact_mod_cast lt_min (ZMod.val_pos.mpr hr) (ZMod.val_pos.mpr (neg_ne_zero.mpr hr))
  have hX0 : 0 < (X:ℝ) := by exact_mod_cast hX
  have hU0 : 0 < (U:ℝ) := by exact_mod_cast hU
  have hw' : 0 < (width X U:ℝ) := by exact_mod_cast hw.pos
  have : NeZero r := ⟨hr⟩
  have hd' : freqScale X p U ≤ d := by
    have he : d = |(r.valMinAbs : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
        ZMod.valMinAbs_natAbs_eq_min, ← ZMod.val_neg_of_ne_zero]
    exact ht.le.trans_eq he.symm
  rw [norm_div, Complex.norm_natCast, norm_coef_range, div_le_iff₀ hw']
  refine (le_min_iff.mp (Dwork.Tau.norm_coef_le 0 (width X U) hr)).2.trans
    ((div_le_iff₀ hd).mpr ?_)
  calc
    (p : ℝ) = p * ((X:ℝ)^(-(3/10000:ℝ)) * (X:ℝ)^(-(1/10000:ℝ)) *
        (X:ℝ)^(4/10000:ℝ)) := by
      rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]
      norm_num
    _ = 2 * (X:ℝ)^(-(3/10000:ℝ)) * ((U:ℝ) * (X:ℝ)^(-(1/10000:ℝ)) / 2) *
        freqScale X p U := by
      unfold freqScale
      field_simp
    _ ≤ _ := by
      have hW := hw.lo
      have hF : 0 ≤ freqScale X p U := by unfold freqScale; positivity
      gcongr

omit [NeZero p] in
private lemma norm_cut (P : ℝ) (hP : 0 < P) (F : ZMod p → ℂ) (r : ZMod p) :
    ‖freqCut P F r‖ ≤ ‖F r‖ := by
  rw [freqCut, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (chi_abs_le_one hP _)

omit [NeZero p] in
private lemma norm_high (P : ℝ) (hP : 0 < P) (F : ZMod p → ℂ) (r : ZMod p) :
    ‖(F - freqCut P F) r‖ ≤ ‖F r‖ := by
  rw [Pi.sub_apply, freqCut, ← one_sub_mul,
    norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (chi_le_one hP _))]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (chi_nonneg hP _))

lemma freqScale_pos {X U : ℕ} (hX : 0 < X) (hU : 0 < U) :
    0 < freqScale X p U := by
  have hp := NeZero.pos p
  unfold freqScale
  positivity

lemma decay_nonneg (X : ℕ) : 0 ≤ decay X := by
  unfold decay
  positivity

private lemma high_power {X U : ℕ} (hX : 0 < X) (hU : 0 < U)
    (hw : WindowSize X p U) {r : ZMod p} (hr : r ≠ 0)
    (ht : freqScale X p U < |(r.valMinAbs : ℝ)|) :
    ‖coef (range (width X U)) r / (width X U:ℂ)‖ ^ 1000 ≤ decay X := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (width_saving hX hU hw hr ht) 1000).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (X:ℝ)), decay]
  congr 2
  norm_num

theorem cutMass_window {X U : ℕ} {f : ZMod p → ℝ} (hX : 0 < X)
    (hU : 0 < U) (hw : WindowSize X p U) (hf : IsWindow X U f)
    {A : ℝ} (hA : ∀ L : ℕ, fMass (p := p) (coef (Ioc 0 L)) ≤ A) :
    CutMass (freqScale X p U) A (decay X) (smoothCoef f) := by
  obtain ⟨i,L,_,hL,hf⟩ := hf
  let F := smoothCoef f
  let P := freqScale X p U
  have hP : 0 < P := freqScale_pos hX hU
  have he (r : ZMod p) : ‖F r‖ = ‖coef (Ioc 0 L) r‖ *
      ‖coef (range (width X U)) r / (width X U:ℂ)‖ ^ 1000 := by
    unfold F
    rw [hf, smoothCoef_arc _ _ _ _ (hL.trans hw.short), norm_mul, norm_mul,
      norm_phase, one_mul, norm_pow, norm_coef_range L]
  have hfull : fMass F ≤ A := by
    refine le_trans ?_ (hA L)
    refine sum_le_sum fun r _ => ?_
    rw [he]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (norm_ratio _ hw.pos r))
  refine ⟨hfull, le_trans (sum_le_sum fun r _ => norm_cut P hP F r) hfull, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hA L) (decay_nonneg X))
  unfold fMass
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  change ‖(F - freqCut P F) r‖ ≤ decay X * ‖coef (Ioc 0 L) r‖
  rcases le_or_gt |(r.valMinAbs : ℝ)| P with hlo | hhi
  · rw [Pi.sub_apply, freqCut, chi_one hP hlo, Complex.ofReal_one, one_mul, sub_self, norm_zero]
    exact mul_nonneg (decay_nonneg X) (norm_nonneg _)
  refine (norm_high P hP F r).trans ?_
  rw [he, mul_comm (decay X)]
  exact mul_le_mul_of_nonneg_left (high_power hX hU hw (mem_erase.mp hr).1 hhi)
    (norm_nonneg _)

lemma norm_dual3 {a : ZMod p} (hp : p.Prime) (ha : IsUnit a)
    (F G H : ZMod p → ℂ) :
    ‖dual3 a F G H‖ ≤ 3 * (p:ℝ) * fMass F * fMass G * fMass H := by
  let : Fact p.Prime := ⟨hp⟩
  calc
    _ ≤ ∑ r ∈ univ.erase (0 : ZMod p), ∑ s ∈ univ.erase (0 : ZMod p),
        ∑ t ∈ univ.erase (0 : ZMod p), ‖F r‖ * ‖G s‖ * ‖H t‖ * (3 * (p:ℝ)) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun r hr =>
        (norm_sum_le _ _).trans (sum_le_sum fun s hs =>
          (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)))
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (point_prime _
        (((ha.mul (isUnit_iff_ne_zero.mpr (mem_erase.mp hr).1)).mul
          (isUnit_iff_ne_zero.mpr (mem_erase.mp hs).1)).mul
          (isUnit_iff_ne_zero.mpr (mem_erase.mp ht).1))) (by positivity)
    _ = _ := by simp only [← sum_mul, ← mul_sum, fMass]; ring

lemma dual3_tail {a : ZMod p} (hp : p.Prime) (ha : IsUnit a)
    {F G H : ZMod p → ℂ} {P R T A E : ℝ}
    (hf : CutMass P A E F) (hg : CutMass R A E G) (hh : CutMass T A E H) :
    ‖dual3 a F G H - dual3 a (freqCut P F) (freqCut R G) (freqCut T H)‖ ≤
      9 * (p:ℝ) * E * A^3 := by
  have hA := (fMass_nonneg F).trans hf.full
  have hEF := (fMass_nonneg _).trans hf.high
  let F' := freqCut P F
  let G' := freqCut R G
  let H' := freqCut T H
  have he : dual3 a F G H - dual3 a F' G' H' =
      dual3 a (F-F') G H + dual3 a F' (G-G') H + dual3 a F' G' (H-H') := by
    simp only [dual3, Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have h₁ := (norm_dual3 hp ha (F-F') G H).trans
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hf.high (by positivity))
      hg.full (fMass_nonneg _) (by positivity)) hh.full (fMass_nonneg _) (by positivity))
  have h₂ := (norm_dual3 hp ha F' (G-G') H).trans
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hf.low (by positivity))
      hg.high (fMass_nonneg _) (by positivity)) hh.full (fMass_nonneg _) (by positivity))
  have h₃ := (norm_dual3 hp ha F' G' (H-H')).trans
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hf.low (by positivity))
      hg.low (fMass_nonneg _) (by positivity)) hh.high (fMass_nonneg _) (by positivity))
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

end Dwork.FKM
