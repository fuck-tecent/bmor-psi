import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.OuterTail

/-! Identification of the low part with integer frequencies. All three
bands fit in the open symmetric residue interval. The resulting expansion
retains the original smooth weights on the physical variables. -/

noncomputable section
open Finset Filter Dwork.Tau

namespace Dwork.FKM
variable {p : ℕ} [NeZero p]

lemma bandNZ_valMinAbs {P : ℝ} (hP : 0 < P) (hs : 4 * P < p) {i : ℤ}
    (hi : i ∈ bandNZ P) : (i : ZMod p).valMinAbs = i := by
  have h := abs_le.mp ((mem_band hP).mp (mem_erase.mp hi).2)
  refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_, ?_⟩
  · exact_mod_cast (show -(p:ℝ) < (i:ℝ) * 2 by linarith)
  · exact_mod_cast (show (i:ℝ) * 2 ≤ p by linarith)

lemma bandNZ_nonzero {P : ℝ} (hP : 0 < P) (hs : 4 * P < p) {i : ℤ}
    (hi : i ∈ bandNZ P) : (i : ZMod p) ≠ 0 := by
  intro hi'
  have h := bandNZ_valMinAbs hP hs hi
  rw [hi', ZMod.valMinAbs_zero] at h
  exact (mem_erase.mp hi).1 h.symm

private lemma sum_cut {P : ℝ} (hP : 0 < P) (hs : 4 * P < p)
    (F : ZMod p → ℂ) (A : ZMod p → ℂ → ℂ) (hA : ∀ r, A r 0 = 0) :
    (∑ r ∈ univ.erase (0 : ZMod p), A r (freqCut P F r)) =
      ∑ i ∈ bandNZ P, A (i:ZMod p) ((chi P i:ℂ) * F (i:ZMod p)) := by
  let φ := fun i : ℤ => (i : ZMod p)
  have hinj : Set.InjOn φ ↑(bandNZ P) := by
    intro i hi j hj he
    exact (bandNZ_valMinAbs hP hs hi).symm.trans
      ((congrArg ZMod.valMinAbs he).trans (bandNZ_valMinAbs hP hs hj))
  have hsub : (bandNZ P).image φ ⊆ univ.erase (0 : ZMod p) := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact mem_erase.mpr ⟨bandNZ_nonzero hP hs hi, mem_univ _⟩
  calc
    _ = ∑ r ∈ (bandNZ P).image φ, A r (freqCut P F r) := by
      symm
      refine sum_subset hsub ?_
      intro r hr hn
      have hout : 2 * P ≤ |(r.valMinAbs:ℝ)| := by
        by_contra! h
        have hr' : r.valMinAbs ≠ 0 := by
          intro he
          have hcast := ZMod.coe_valMinAbs r
          rw [he,Int.cast_zero] at hcast
          exact (mem_erase.mp hr).1 hcast.symm
        exact hn (mem_image.mpr ⟨r.valMinAbs,mem_erase.mpr
          ⟨hr',(mem_band hP).mpr h.le⟩,ZMod.coe_valMinAbs r⟩)
      rw [freqCut, chi_vanish hout, Complex.ofReal_zero, zero_mul, hA]
    _ = _ := by
      rw [sum_image hinj]
      refine sum_congr rfl fun i hi => ?_
      simp only [φ, freqCut, bandNZ_valMinAbs hP hs hi]

private lemma dual3_cut (a : ZMod p) {P R T : ℝ}
    (hP : 0 < P) (hR : 0 < R) (hT : 0 < T)
    (hsP : 4 * P < p) (hsR : 4 * R < p) (hsT : 4 * T < p) (F G H : ZMod p → ℂ) :
    dual3 a (freqCut P F) (freqCut R G) (freqCut T H) =
      ∑ i ∈ bandNZ P, ∑ j ∈ bandNZ R, ∑ k ∈ bandNZ T,
        ((chi P i : ℂ) * F (i : ZMod p)) *
        ((chi R j : ℂ) * G (j : ZMod p)) *
        ((chi T k : ℂ) * H (k : ZMod p)) *
        K3 (a * (i : ZMod p) * (j : ZMod p) * (k : ZMod p)) := by
  refine (sum_cut hP hsP F (fun r f => ∑ s ∈ univ.erase (0:ZMod p),
    ∑ t ∈ univ.erase (0:ZMod p), f * freqCut R G s * freqCut T H t * K3 (a*r*s*t))
    (by simp)).trans ?_
  refine sum_congr rfl fun i _ => ?_
  refine (sum_cut hR hsR G (fun s g => ∑ t ∈ univ.erase (0:ZMod p),
    ((chi P i:ℂ) * F (i:ZMod p)) * g * freqCut T H t * K3 (a * (i:ZMod p) * s * t))
    (by simp)).trans ?_
  refine sum_congr rfl fun j _ => ?_
  exact sum_cut hT hsT H (fun t h =>
    ((chi P i:ℂ) * F (i:ZMod p)) * ((chi R j:ℂ) * G (j:ZMod p)) * h *
      K3 (a * (i:ZMod p) * (j:ZMod p) * t)) (by simp)

private def physical3 (a : ZMod p) (P R T : ℝ) (x y z : ZMod p) : ℂ :=
  ∑ i ∈ bandNZ P, ∑ j ∈ bandNZ R, ∑ k ∈ bandNZ T,
    ((chi P i:ℂ) * phase (-x * (i:ZMod p))) *
    ((chi R j:ℂ) * phase (-y * (j:ZMod p))) *
    ((chi T k:ℂ) * phase (-z * (k:ZMod p))) *
      K3 (a * (i:ZMod p) * (j:ZMod p) * (k:ZMod p))

private lemma physical_cast (a : ZMod p) (P R T : ℝ) (x y z : ℤ) :
    physical3 a P R T (x:ZMod p) (y:ZMod p) (z:ZMod p) = tapered3 a P R T x y z := by
  have hh (i x : ℤ) : phase (-(x:ZMod p) * (i:ZMod p)) = expo (-(i:ℝ) * x / p) := by
    simpa only [Int.cast_mul, Int.cast_neg, neg_mul, mul_comm (i:ZMod p)] using
      (expo_phase (q := p) (-i*x)).symm
  simp only [physical3,tapered3,hh]

private lemma exchange_three {α β : Type} (S : Finset α) (I J K : Finset β)
    (F : α → α → α → β → β → β → ℂ) :
    (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, F x y z i j k) =
      ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, F x y z i j k := by
  simpa only [sum_product] using
    sum_comm (s := S ×ˢ S ×ˢ S) (t := I ×ˢ J ×ˢ K)
      (f := fun u v => F u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2)

private lemma expand_product (u v w c : ℂ) (F G H : ZMod p → ℂ) :
    (u * ∑ x, F x) * (v * ∑ y, G y) * (w * ∑ z, H z) * c =
      ∑ x, ∑ y, ∑ z, (u * F x) * (v * G y) * (w * H z) * c := by
  rw [mul_sum (a := u), mul_sum (a := v), mul_sum (a := w), sum_mul_sum]
  simp only [sum_mul]
  simp only [mul_sum]
  simp only [sum_mul]

private lemma dual3_physical (a : ZMod p) {P R T : ℝ}
    (hP : 0 < P) (hR : 0 < R) (hT : 0 < T)
    (hsP : 4 * P < p) (hsR : 4 * R < p) (hsT : 4 * T < p) (f g h : ZMod p → ℝ) :
    dual3 a (freqCut P (smoothCoef f)) (freqCut R (smoothCoef g)) (freqCut T (smoothCoef h)) =
      ∑ x, ∑ y, ∑ z, (f x:ℂ) * g y * h z * physical3 a P R T x y z := by
  rw [dual3_cut a hP hR hT hsP hsR hsT]
  simp only [physical3, mul_sum]
  rw [exchange_three]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  unfold smoothCoef
  rw [expand_product]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  ring

private lemma window_sum {X U : ℕ} {f : ZMod p → ℝ}
    (hf : IsWindow X U f) (hw : WindowSize X p U) : (∑ x, f x) ≤ 2 * (U:ℝ) := by
  obtain ⟨i,L,_,hL,he⟩ := hf
  rw [he, sum_smoothArc _ _ _ _ (hL.trans hw.short) hw.pos]
  exact_mod_cast hL

private lemma weighted_entry {a : ZMod p} {P R T B : ℝ} {X U V W : ℕ}
    {f g h : ZMod p → ℝ}
    (hf : IsWindow X U f) (hg : IsWindow X V g) (hh : IsWindow X W h)
    (hu : WindowSize X p U) (hv : WindowSize X p V) (hw : WindowSize X p W)
    (H : ∀ i j k : ℤ, |i| ≤ 5 * (U:ℤ) → |j| ≤ 5 * (V:ℤ) → |k| ≤ 5 * (W:ℤ) →
        ‖tapered3 a P R T i j k‖ ≤ B) (x y z : ZMod p) :
    ‖(f x:ℂ) * g y * h z * physical3 a P R T x y z‖ ≤ f x * g y * h z * B := by
  by_cases hx : f x = 0
  · simp [hx]
  by_cases hy : g y = 0
  · simp [hy]
  by_cases hz : h z = 0
  · simp [hz]
  obtain ⟨i,hi,hix⟩ := hf.support hu.total hx
  obtain ⟨j,hj,hjy⟩ := hg.support hv.total hy
  obtain ⟨k,hk,hkz⟩ := hh.support hw.total hz
  have h₁ := hf.nonneg x
  have h₂ := hg.nonneg y
  have h₃ := hh.nonneg z
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg h₂,
    abs_of_nonneg h₃]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [hix,hjy,hkz,physical_cast]
  exact H i j k hi hj hk

theorem norm_dual3_cut {a : ZMod p} {P R T B : ℝ} {X U V W : ℕ}
    {f g h : ZMod p → ℝ} (hB : 0 ≤ B)
    (hf : IsWindow X U f) (hg : IsWindow X V g) (hh : IsWindow X W h)
    (hu : WindowSize X p U) (hv : WindowSize X p V) (hw : WindowSize X p W)
    (hP : 0 < P) (hR : 0 < R) (hT : 0 < T)
    (hsP : 4 * P < p) (hsR : 4 * R < p) (hsT : 4 * T < p)
    (H : ∀ i j k : ℤ, |i| ≤ 5 * (U:ℤ) → |j| ≤ 5 * (V:ℤ) → |k| ≤ 5 * (W:ℤ) →
        ‖tapered3 a P R T i j k‖ ≤ B) :
    ‖dual3 a (freqCut P (smoothCoef f)) (freqCut R (smoothCoef g))
      (freqCut T (smoothCoef h))‖ ≤ 8 * ((U:ℝ)*V*W) * B := by
  rw [dual3_physical a hP hR hT hsP hsR hsT]
  have hf0 : 0 ≤ ∑ x, f x := sum_nonneg fun _ _ => hf.nonneg _
  have hg0 : 0 ≤ ∑ y, g y := sum_nonneg fun _ _ => hg.nonneg _
  have hh0 : 0 ≤ ∑ z, h z := sum_nonneg fun _ _ => hh.nonneg _
  calc
    _ ≤ ∑ x, ∑ y, ∑ z, f x * g y * h z * B := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun x _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun y _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)))
      exact weighted_entry hf hg hh hu hv hw H x y z
    _ = (∑ x, f x) * (∑ y, g y) * (∑ z, h z) * B := by
      simp only [← sum_mul, ← mul_sum]
    _ ≤ (2 * (U : ℝ)) * (2 * (V : ℝ)) * (2 * (W : ℝ)) * B := by
      have h₁ := window_sum hf hu
      have h₂ := window_sum hg hv
      have h₃ := window_sum hh hw
      gcongr
    _ = _ := by ring

end Dwork.FKM
