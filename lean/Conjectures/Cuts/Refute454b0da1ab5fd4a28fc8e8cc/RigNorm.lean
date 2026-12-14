import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigNormBasic
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigChar

/-! Finite Euclidean estimates for translates of the local error profile. -/

noncomputable section
namespace TFI.Rig
open Finset Real

variable {q : ℕ} [Fact q.Prime]

private theorem dot_permutation (f g : ZMod q → ℝ) (e : Equiv.Perm (ZMod q)) :
    (∑ h, |f h| * |g (e h)|) ≤
      Real.sqrt (∑ h, f h ^ 2) * Real.sqrt (∑ h, g h ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun h => |f h|) (fun h => |g (e h)|)
  simp only [sq_abs] at h
  rwa [Equiv.sum_comp e (fun h => g h ^ 2)] at h

private theorem dot_constant (f : ZMod q → ℝ) :
    (∑ h, |f h|) ≤ Real.sqrt (∑ h, f h ^ 2) * Real.sqrt q := by
  simpa only [mul_one, sq_abs, one_pow, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul] using Real.sum_mul_le_sqrt_mul_sqrt univ (fun h => |f h|) (fun _ => 1)

private theorem translate_bound (f g : ZMod q → ℝ) (a : ZMod q) (t V : ℝ) (hV : 0 ≤ V)
    (hf : ∀ h, |f h| ≤
      2 * (|g (a+h)| + |g (a-h)|) + |t| * (|g h| + |g (-h)|) + V) :
    Real.sqrt (∑ h, f h ^ 2) ≤
      (4 + 2*|t|) * Real.sqrt (∑ h, g h ^ 2) + Real.sqrt q * V := by
  let u := Real.sqrt (∑ h, f h ^ 2)
  let s := Real.sqrt (∑ h, g h ^ 2)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  change u ≤ (4 + 2*|t|) * s + Real.sqrt q * V
  rcases hu.eq_or_lt with hz|hp
  · rw [← hz]; positivity
  apply le_of_mul_le_mul_left _ hp
  calc
    u * u = ∑ h, f h ^ 2 := Real.mul_self_sqrt (by positivity)
    _ ≤ ∑ h, (2 * (|f h| * |g (a+h)| + |f h| * |g (a-h)|) +
        |t| * (|f h| * |g h| + |f h| * |g (-h)|) + |f h| * V) := by
      refine sum_le_sum fun h _ => ?_
      calc
        _ = |f h| * |f h| := by rw [← sq, sq_abs]
        _ ≤ _ := by
          refine (mul_le_mul_of_nonneg_left (hf h) (abs_nonneg _)).trans_eq ?_
          ring
    _ ≤ 2 * (u*s + u*s) + |t| * (u*s + u*s) + u * Real.sqrt q * V := by
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
      refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
        (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (abs_nonneg _)))
        (mul_le_mul_of_nonneg_right (dot_constant f) hV)
      · exact dot_permutation f g (Equiv.addLeft a)
      · exact dot_permutation f g (Equiv.subLeft a)
      · exact dot_permutation f g (Equiv.refl _)
      · exact dot_permutation f g (Equiv.neg _)
    _ = _ := by ring

private theorem corr_le (g : ZMod q → ℝ) (h : ZMod q) :
    |A g h| ≤ nrm g ^ 2 := by
  have he : nrm (fun z => g (z - h)) = nrm g := by
    unfold nrm
    rw [show (∑ z, g (z-h)^2) = ∑ z, g z ^ 2 from
      Equiv.sum_comp (Equiv.subRight h) (fun z => g z ^ 2)]
  have hcs := dot_le g (fun z => g (z-h))
  rw [he, ← sq] at hcs
  exact hcs

variable {a : ZMod q} {t r : ℝ} {g f : ZMod q → ℝ}

private theorem Normal.point_R (h : Normal a t r g) (x : ZMod q) :
    |R a t g x| ≤ 2 * (|g (a+x)| + |g (a-x)|) + |t| * (|g x| + |g (-x)|) +
      (r + nrm g^2) := by
  have hr := h.pos
  by_cases hx : x = 0
  · rw [hx,R,h.zero,spike,ite_eq_left rfl,sub_self,abs_zero]
    positivity
  have hd : |dwt a| ≤ 2 := by unfold dwt; split <;> norm_num
  have hx' := h.shift x hx
  let e := R a t g x - dwt a * (g (a+x) + g (a-x)) + t * (g x + g (-x)) + A g x
  have he : |e| ≤ r := hx'
  have hid : R a t g x =
      dwt a * (g (a+x) + g (a-x)) - t * (g x + g (-x)) + (e - A g x) := by
    unfold e
    ring
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_)
    ((abs_sub _ _).trans (add_le_add he (corr_le g x))))
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hd (abs_add_le _ _) (abs_nonneg _) (by norm_num))
    (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _))

theorem Normal.norm_R (h : Normal a t r g) :
    nrm (R a t g) ≤ Real.sqrt q*r + (4+2*|t|)*nrm g + Real.sqrt q*nrm g^2 := by
  refine (translate_bound (R a t g) g a t (r + nrm g^2)
    (add_nonneg h.pos (sq_nonneg _)) h.point_R).trans_eq ?_
  unfold nrm
  ring

theorem L_dot (h8 : q % 8 = 3) (hg : supp g) (hf : supp f) :
    (∑ h, L g h * L f h) = 2 * (q:ℝ) * ∑ z, g z * f z := by
  simp only [L, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ w, if z = w then 2*(q:ℝ) * (g z * f w) else 0 := by
      refine sum_congr rfl fun w _ => ?_
      by_cases hz : χ z = 1
      · by_cases hw : χ w = 1
        · simp only [mul_mul_mul_comm (g z) _ (f w), ← mul_sum, Y_orth h8 hz hw]
          split <;> ring
        · simp [hf w hw]
      · simp [hg z hz]
    _ = _ := Fintype.sum_ite_eq z (fun w => 2*(q:ℝ) * (g z * f w))

end TFI.Rig
