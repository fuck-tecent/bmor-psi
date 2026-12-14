import Conjectures.Goldbach.Ogp12FactorWeighted.FwABox
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPBad
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPPenalty

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset
open PDisp (Point M D Grid red atPt T Rough)
noncomputable section

def fwCorr (A B : ℝ) (r a s t : ℕ) (h : ℤ) (f : Point → ℂ) : ℂ :=
  ∑ z ∈ fwBox A, ∑ v ∈ fwBox (4*B), (fwTriangle B v : ℂ) *
    (M r a z v * D s a z v * D t a (z+h•v) v * (star (f z) * f (z+h•v)))

lemma fwCorr_good {r a s t : ℕ} [NeZero r] {A B C P : ℝ}
    (hb : PDisp.CircleBound) (hc : 0 ≤ C) (hs : PDisp.Spec C) (hP : 0 < P)
    (har : a.Coprime r) (has : a.Coprime s) (hat : a.Coprime t)
    (hrs : r.Coprime s) (hrt : r.Coprime t)
    (hsf : Squarefree s) (htf : Squarefree t) (hr : Rough P s)
    (ha : 1 ≤ A) (hm : ((r*s*t:ℕ):ℝ) ≤ B)
    {h : ℤ} (hrh : (h:ZMod r) = 0) (hh : |(h:ℝ)| * (2*B) ≤ 4*A)
    (hhs : h.natAbs.Coprime s) (hht : h.natAbs.Coprime t) (hst : s.Coprime t)
    (f : Point → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) (hf' : ∀ z ∉ fwBox A, f z = 0) :
    ‖fwCorr A B r a s t h f‖ ≤
      (15*A)^2 * (2 * T r ^ 3 * T s ^ 3 * T t ^ 3 * (12*B)^4 * (C * P^(-(1:ℝ)/8)) /
        ((r:ℝ)*s*t)) := by
  let _ : NeZero t := ⟨htf.ne_zero⟩
  have hr0 : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hs0 : 0 < s := Nat.pos_of_ne_zero hsf.ne_zero
  have ht0 : 0 < t := Nat.pos_of_ne_zero htf.ne_zero
  have hm0 : 0 < r*s*t := by positivity
  have hm' : ((r*s*t:ℕ):ℝ) ≤ 2*B := by linarith [Nat.cast_nonneg (α := ℝ) (r*s*t)]
  have hg : Grid (fwBox (2*B)) (12*B) (r*s*t) := by
    rw [show 12*B = 6*(2*B) by ring]
    exact fwBox_grid hm0 hm'
  let F : Point → Point → ℂ := fun z v =>
    M r a z v * D s a z v * D t a (z+h•v) v * (star (f z) * f (z+h•v))
  have hF (z : Point) (hz : z ∉ fwBox A) (v : Point) : F z v = 0 := by simp [F, hf' z hz]
  unfold fwCorr
  rw [fwTriangle_change hh F hF]
  have hr' := PDisp.T_nonneg r
  have hs' := PDisp.T_nonneg s
  have ht' := PDisp.T_nonneg t
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fwBox_card (by linarith : 1 ≤ 5*A)).2
    (by positivity : 0 ≤ 2*T r^3*T s^3*T t^3*(12*B)^4*(C*P^(-(1:ℝ)/8))/((r:ℝ)*s*t)) |>.trans_eq
      (by rw [show 3*(5*A) = 15*A by ring]))
  rw [← nsmul_eq_mul, ← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  have he (i j : Point) : atPt x h i + h • (j-i) = atPt x h j := by
    rw [atPt, atPt, smul_sub]
    abel
  have hm₁ (i v : Point) : M r a (atPt x h i) v = M r a x v := by
    apply PDisp.M_per r a _ rfl
    rw [PDisp.red_pt, hrh, zero_smul, add_zero]
  have hu := PDisp.good hb hc hs hP har has hat hhs hht hrs hrt hst hsf hr x hg hg
    (fun i => star (f (atPt x h i))) (fun j => f (atPt x h j))
    (fun i _ => by simpa using hf (atPt x h i)) (fun j _ => hf (atPt x h j))
  refine le_trans (le_of_eq ?_) hu
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold F
  rw [he, hm₁]
  ring

lemma fwCorr_bad {r a s t : ℕ} [NeZero r] {A B : ℝ}
    (hb : PDisp.CircleBound) (hi : PDisp.Inter)
    (har : a.Coprime r) (has : a.Coprime s) (hat : a.Coprime t)
    (hrs : r.Coprime s) (hrt : r.Coprime t)
    (hsf : Squarefree s) (htf : Squarefree t) (hr : Rough 0 s)
    (hb' : 1 ≤ B) (ha : B ≤ A) (hm : ((r*s*t:ℕ):ℝ) ≤ B)
    (h : ℤ) (f : Point → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) :
    ‖fwCorr A B r a s t h f‖ ≤ (6*B)^2 *
      (4 * T r ^ 3 * T s ^ 3 * T t ^ 3 * h.natAbs.gcd (s.gcd t) * (6*A)^2 * (24*B)^2 /
        ((r:ℝ)*s*t)) := by
  have hr0 : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hs0 : 0 < s := Nat.pos_of_ne_zero hsf.ne_zero
  have ht0 : 0 < t := Nat.pos_of_ne_zero htf.ne_zero
  have hm0 : 0 < r*s*t := by positivity
  have hB : 0 < B := by linarith
  have hg : Grid (fwBox (4*B)) (24*B) (r*s*t) := by
    rw [show 24*B = 6*(4*B) by ring]
    exact fwBox_grid hm0 (by linarith)
  let F : Point → Point → ℂ := fun z v =>
    (fwTriangle B v : ℂ) / (((6*B)^2 : ℝ) : ℂ) * (star (f z) * f (z+h•v))
  have hF (z : Point) (_ : z ∈ fwBox A) (v : Point) (_ : v ∈ fwBox (4*B)) : ‖F z v‖ ≤ 1 := by
    unfold F
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _), norm_mul, norm_star]
    exact (mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_right (norm_nonneg _) (hf _)).trans (hf z))).trans
        ((div_le_one (by positivity)).mpr (fwTriangle_high hb' v))
  let Y := ((6*B)^2 : ℝ)
  have hY : 0 < Y := by unfold Y; positivity
  have hu := PDisp.bad hb hi har has hat hrs hrt hsf htf hr h (fwBox_grid hm0 (hm.trans ha)) hg F hF
  have he : fwCorr A B r a s t h f = (Y:ℂ) *
      ∑ z ∈ fwBox A, ∑ v ∈ fwBox (4*B),
      M r a z v * D s a z v * D t a (z+h•v) v * F z v := by
    rw [fwCorr, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    change _ = (Y:ℂ) * (_ * ((fwTriangle B v : ℂ) / (Y:ℂ) * _))
    have hy : (Y:ℂ) ≠ 0 := by exact_mod_cast hY.ne'
    field_simp
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
  exact mul_le_mul_of_nonneg_left hu hY.le

def fwScale (r : ℕ) (G A B : ℝ) := 10000000 * T r ^ 3 * G ^ 6 * A ^ 2 * B ^ 4 / (r:ℝ)

lemma fwScale_nonneg (r : ℕ) (G A B : ℝ) : 0 ≤ fwScale r G A B := by
  have hr := PDisp.T_nonneg r
  unfold fwScale
  positivity

lemma fwCorr_bound {r a s t : ℕ} [NeZero r] {A B C P G : ℝ}
    (hb : PDisp.CircleBound) (hi : PDisp.Inter) (hc : 0 ≤ C) (hs : PDisp.Spec C) (hP : 0 < P)
    (har : a.Coprime r) (has : a.Coprime s) (hat : a.Coprime t)
    (hrs : r.Coprime s) (hrt : r.Coprime t)
    (hsf : Squarefree s) (htf : Squarefree t) (hr : Rough P s)
    (hgs : T s ≤ G) (hgt : T t ≤ G) (hb' : 1 ≤ B) (ha : B ≤ A) (hm : ((r*s*t:ℕ):ℝ) ≤ B)
    {c : ℤ} (hh : |((c * (r:ℤ) : ℤ):ℝ)| * (2*B) ≤ 4*A)
    (f : Point → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) (hf' : ∀ z ∉ fwBox A, f z = 0) :
    ‖fwCorr A B r a s t (c*r) f‖ ≤
      fwScale r G A B * ((C * P^(-(1:ℝ)/8) + PDisp.penalty s t c) / ((s:ℝ)*t)) := by
  have ht₁ := PDisp.T_nonneg r
  have ht₂ := PDisp.T_nonneg s
  have ht₃ := PDisp.T_nonneg t
  have hG := ht₂.trans hgs
  have hT : T s ^ 3 * T t ^ 3 ≤ G ^ 6 := by
    rw [show G ^ 6 = G ^ 3 * G ^ 3 by ring]
    gcongr
  have hrh : ((c * (r:ℤ) : ℤ):ZMod r) = 0 := by simp
  unfold fwScale PDisp.penalty
  split
  next hu =>
    obtain ⟨hst,hcs,hct⟩ := hu
    have hhs : (c * (r:ℤ)).natAbs.Coprime s := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.coprime_mul_iff_left.mpr ⟨hcs,hrs⟩
    have hht : (c * (r:ℤ)).natAbs.Coprime t := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.coprime_mul_iff_left.mpr ⟨hct,hrt⟩
    refine (fwCorr_good hb hc hs hP har has hat hrs hrt hsf htf hr (hb'.trans ha)
      hm hrh hh hhs hht hst f hf hf').trans ?_
    rw [add_zero]
    calc
      _ = 9331200 * T r ^ 3 * (T s ^ 3 * T t ^ 3) * A ^ 2 * B ^ 4 / (r:ℝ) *
          ((C * P^(-(1:ℝ)/8)) / ((s:ℝ)*t)) := by ring
      _ ≤ _ := by gcongr; norm_num
  next =>
    have hgcd : (c * (r:ℤ)).natAbs.gcd (s.gcd t) = c.natAbs.gcd (s.gcd t) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
        exact (hrs.of_dvd_right ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left s t))).symm.dvd_of_dvd_mul_right
          (Nat.gcd_dvd_left _ _)
      · exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _)) (Nat.gcd_dvd_right _ _)
    have hrough : Rough 0 s := fun p hp hd => ⟨(hr p hp hd).1, Nat.cast_nonneg _⟩
    refine (fwCorr_bad hb hi har has hat hrs hrt hsf htf hrough hb' ha hm _ f hf).trans ?_
    rw [hgcd]
    have hE : (c.natAbs.gcd (s.gcd t) : ℝ) ≤
        C * P^(-(1:ℝ)/8) + (c.natAbs.gcd (s.gcd t) : ℝ) := le_add_of_nonneg_left (by positivity)
    calc
      _ = 2985984 * T r ^ 3 * (T s ^ 3 * T t ^ 3) * A ^ 2 * B ^ 4 / (r:ℝ) *
          ((c.natAbs.gcd (s.gcd t) : ℝ) / ((s:ℝ)*t)) := by ring
      _ ≤ _ := by gcongr; norm_num

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
