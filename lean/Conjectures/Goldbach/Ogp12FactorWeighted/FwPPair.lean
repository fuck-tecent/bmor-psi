import Conjectures.Goldbach.Ogp12FactorWeighted.FwPDirect

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

lemma pair_aux {r d e f a : ℕ} [NeZero r] [NeZero d] [NeZero e] [NeZero f]
    (hb : CircleBound) (hi : Inter) (har : a.Coprime r) (had : a.Coprime d)
    (hae : a.Coprime e) (haf : a.Coprime f) (hrd : r.Coprime d) (hre : r.Coprime e)
    (hrf : r.Coprime f) (hde : d.Coprime e) (hdf : d.Coprime f) (hef : e.Coprime f)
    (hd : Squarefree d) (hr : Rough 0 d) (h : ℤ) :
    Cost (r*d*(e*f)) (fun z w => M r a z w * M (d*e) a z w * shift h (M (d*f) a) z w)
      (T r ^ 3 * T (d*e) ^ 3 * T (d*f) ^ 3 * h.natAbs.gcd d /
        ((r:ℝ)*((d*e:ℕ):ℝ)*((d*f:ℕ):ℝ))) := by
  have hC := Cost.mul (Nat.coprime_mul_iff_right.mpr
    ⟨Nat.coprime_mul_iff_left.mpr ⟨hre,hde⟩, Nat.coprime_mul_iff_left.mpr ⟨hrf,hdf⟩⟩)
    (Cost.mul hrd (cost_M hb har) (cost_both hi hd hr had h))
    (Cost.mul hef (cost_M hb hae) ((cost_M hb haf).shift h))
  have he : (fun z w => M r a z w * M (d*e) a z w * shift h (M (d*f) a) z w) =
      (fun z w => M r a z w * both d a h z w * (M e a z w * shift h (M f a) z w)) := by
    funext z w
    simp only [shift, both, M_crt hde, M_crt hdf]
    ring
  rw [he]
  have h₁ := T_nonneg r
  have h₂ := T_nonneg d
  have h₃ := T_nonneg e
  have h₄ := T_nonneg f
  rw [T_mul hde,T_mul hdf]
  refine ⟨hC.per,by positivity,hC.bound.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  have h₅ : (0:ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h₆ : (0:ℝ) < e := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne e))
  have h₇ : (0:ℝ) < f := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne f))
  have h₈ : (0:ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne r))
  rw [Nat.cast_mul, Nat.cast_mul]
  have ht : T d ≤ T d ^ 6 := le_self_pow₀ (T_one d) (by decide)
  calc
    _ = T r ^ 3 * T d * T e ^ 3 * T f ^ 3 * h.natAbs.gcd d /
        ((r:ℝ)*((d:ℝ)*e)*((d:ℝ)*f)) := by ring
    _ ≤ T r ^ 3 * T d ^ 6 * T e ^ 3 * T f ^ 3 * h.natAbs.gcd d /
        ((r:ℝ)*((d:ℝ)*e)*((d:ℝ)*f)) := by gcongr
    _ = _ := by ring

lemma pair {r s t a : ℕ} [NeZero r] (hb : CircleBound) (hi : Inter)
    (har : a.Coprime r) (has : a.Coprime s) (hat : a.Coprime t)
    (hrs : r.Coprime s) (hrt : r.Coprime t)
    (hsf : Squarefree s) (htf : Squarefree t) (hr : Rough 0 s) (h : ℤ)
    {I J : Finset Point} {A B : ℝ} (gi : Grid I A (r*s*t)) (gj : Grid J B (r*s*t))
    (F : Kernel) (hf : ∀ z ∈ I, ∀ w ∈ J, ‖F z w‖ ≤ 1) :
    ‖∑ z ∈ I, ∑ w ∈ J, M r a z w * M s a z w * shift h (M t a) z w * F z w‖ ≤
      T r ^ 3 * T s ^ 3 * T t ^ 3 * h.natAbs.gcd (s.gcd t) /
        ((r:ℝ)*s*t) * A^2 * B^2 := by
  let d := s.gcd t
  let e := s / d
  let f := t / d
  have hds := Nat.gcd_dvd_left s t
  have hdt := Nat.gcd_dvd_right s t
  have hd : 0 < d := Nat.gcd_pos_of_pos_left t (Nat.pos_of_ne_zero hsf.ne_zero)
  have hef : e.Coprime f := Nat.coprime_div_gcd_div_gcd hd
  have he : d*e = s := Nat.mul_div_cancel' hds
  have hf' : d*f = t := Nat.mul_div_cancel' hdt
  obtain ⟨hde,hdsf,he'⟩ := Nat.squarefree_mul_iff.mp (he.symm ▸ hsf : Squarefree (d*e))
  obtain ⟨hdf,_,hf''⟩ := Nat.squarefree_mul_iff.mp (hf'.symm ▸ htf : Squarefree (d*f))
  let _ : NeZero d := ⟨hd.ne'⟩
  let _ : NeZero e := ⟨he'.ne_zero⟩
  let _ : NeZero f := ⟨hf''.ne_zero⟩
  obtain ⟨had,hae⟩ := Nat.coprime_mul_iff_right.mp (he.symm ▸ has : a.Coprime (d*e))
  obtain ⟨_,haf⟩ := Nat.coprime_mul_iff_right.mp (hf'.symm ▸ hat : a.Coprime (d*f))
  obtain ⟨hrd,hre⟩ := Nat.coprime_mul_iff_right.mp (he.symm ▸ hrs : r.Coprime (d*e))
  obtain ⟨_,hrf⟩ := Nat.coprime_mul_iff_right.mp (hf'.symm ▸ hrt : r.Coprime (d*f))
  have hc := pair_aux hb hi har had hae haf hrd hre hrf hde hdf hef hdsf (hr.of_dvd hds) h
  have hv : r*d*(e*f) ∣ r*s*t := ⟨d, by rw [← he,← hf'];ring⟩
  have hgrid := hc.grid (gi.of_dvd hv) (gj.of_dvd hv) F hf
  rw [he,hf'] at hgrid
  exact hgrid

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
