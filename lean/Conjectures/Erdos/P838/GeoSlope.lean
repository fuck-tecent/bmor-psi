import Conjectures.Erdos.P838.Basic

noncomputable section
open Finset
open scoped Classical
namespace Erdos838

def point (u v : ℝ) : Pt := WithLp.toLp 2 ![u, v]

@[simp] theorem x_point (u v : ℝ) : x (point u v) = u := rfl
@[simp] theorem y_point (u v : ℝ) : y (point u v) = v := rfl

theorem point_ext {a b : Pt} (hx : x a = x b) (hy : y a = y b) : a = b := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact hx
  · exact hy

def height (cap : Bool) (a : Pt) : ℝ := if cap then -y a else y a

theorem time_eq_div (cap : Bool) (a b : Pt) :
    time cap a b = (height cap b - height cap a) / (x b - x a) := by
  cases cap <;> simp [time, height, slope, ← neg_div]; ring

theorem time_mul {cap : Bool} {a b : Pt} (hab : x a ≠ x b) :
    time cap a b * (x b - x a) = height cap b - height cap a :=
  (eq_div_iff (sub_ne_zero.mpr hab.symm)).mp (time_eq_div cap a b)

theorem time_weighted {cap : Bool} {a b c : Pt} (hab : x a < x b) (hbc : x b < x c) :
    time cap a c * (x c - x a) =
      time cap a b * (x b - x a) + time cap b c * (x c - x b) := by
  rw [time_mul (hab.trans hbc).ne, time_mul hab.ne, time_mul hbc.ne]
  ring

theorem time_between {cap : Bool} {a b c : Pt} (hab : x a < x b) (hbc : x b < x c)
    (h : time cap a b < time cap b c) :
    time cap a b < time cap a c ∧ time cap a c < time cap b c := by
  have hd : 0 < x c - x a := sub_pos.mpr (hab.trans hbc)
  constructor
  · apply (mul_lt_mul_iff_of_pos_right hd).mp
    have hw := mul_pos (sub_pos.mpr h) (sub_pos.mpr hbc)
    nlinarith only [hw, time_weighted (cap := cap) hab hbc]
  · apply (mul_lt_mul_iff_of_pos_right hd).mp
    have hw := mul_pos (sub_pos.mpr h) (sub_pos.mpr hab)
    nlinarith only [hw, time_weighted (cap := cap) hab hbc]

theorem time_not (cap : Bool) (a b : Pt) : time (!cap) a b = -time cap a b := by
  cases cap <;> simp [time]

theorem collinear_of_slope_eq {a b c : Pt} (hab : x a < x b) (hbc : x b < x c)
    (h : slope a b = slope b c) : Collinear ℝ ({a, b, c} : Set Pt) := by
  refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨a, point 1 (slope a b), ?_⟩
  have hs₁ : slope a b * (x b - x a) = y b - y a := time_mul (cap := false) hab.ne
  have hs₂ : slope b c * (x c - x b) = y c - y b := time_mul (cap := false) hbc.ne
  intro d hd
  refine ⟨x d - x a, point_ext ?_ ?_⟩
  · change x d = x ((x d - x a) • point 1 (slope a b) + a)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x_point, mul_one]
    ring
  · change y d = y ((x d - x a) • point 1 (slope a b) + a)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, y_point]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl
    · ring
    · linarith only [hs₁]
    · rw [← h] at hs₂
      linear_combination -(hs₁ + hs₂)

theorem slope_eq_of_collinear {s : Set Pt} (hs : Collinear ℝ s) {a b c : Pt}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : x a < x b) (hbc : x b < x c) :
    slope a b = slope b c := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem ha).1 hs
  obtain ⟨u, hu⟩ := hv b hb
  obtain ⟨w, hw⟩ := hv c hc
  change b = u • v + a at hu
  change c = w • v + a at hw
  have hx₁ : x b = u * x v + x a := congrArg x hu
  have hy₁ : y b = u * y v + y a := congrArg y hu
  have hx₂ : x c = w * x v + x a := congrArg x hw
  have hy₂ : y c = w * y v + y a := congrArg y hw
  unfold slope
  apply (div_eq_div_iff (sub_ne_zero.mpr hab.ne.symm) (sub_ne_zero.mpr hbc.ne.symm)).2
  rw [hx₁, hy₁, hx₂, hy₂]
  ring

theorem NonTrilinear.slope_ne {P : Finset Pt} (hP : NonTrilinear P)
    {a b c : Pt} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hab : x a < x b) (hbc : x b < x c) :
    slope a b ≠ slope b c := by
  intro h
  have hne₁ : a ≠ b := fun he => hab.ne (congrArg x he)
  have hne₂ : a ≠ c := fun he => (hab.trans hbc).ne (congrArg x he)
  have hne₃ : b ≠ c := fun he => hbc.ne (congrArg x he)
  refine hP {a, b, c} (by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc)
    (card_eq_three.mpr ⟨a, b, c, hne₁, hne₂, hne₃, rfl⟩) ?_
  simpa using collinear_of_slope_eq hab hbc h

theorem Regular.nonTrilinear {P : Finset Pt} (hP : Regular P) : NonTrilinear P := by
  intro T hsub hcard hcol
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hcard
  have ha : a ∈ P := hsub (by simp)
  have hb : b ∈ P := hsub (by simp)
  have hc : c ∈ P := hsub (by simp)
  have hxa := hP.inj.ne ha hb hab
  have hxb := hP.inj.ne ha hc hac
  have hxc := hP.inj.ne hb hc hbc
  have impossible : ∀ {u v w : Pt}, u ∈ ({a, b, c} : Finset Pt) →
      v ∈ ({a, b, c} : Finset Pt) → w ∈ ({a, b, c} : Finset Pt) →
      x u < x v → x v < x w → False := by
    intro u v w hu hv hw h₁ h₂
    exact hP.neq u (hsub hu) v (hsub hv) w (hsub hw) h₁ h₂
      (slope_eq_of_collinear hcol hu hv hw h₁ h₂)
  rcases lt_or_gt_of_ne hxa with hab' | hba'
  · rcases lt_or_gt_of_ne hxc with hbc' | hcb'
    · exact impossible (u := a) (v := b) (w := c) (by simp) (by simp) (by simp) hab' hbc'
    · rcases lt_or_gt_of_ne hxb with hac' | hca'
      · exact impossible (u := a) (v := c) (w := b) (by simp) (by simp) (by simp) hac' hcb'
      · exact impossible (u := c) (v := a) (w := b) (by simp) (by simp) (by simp) hca' hab'
  · rcases lt_or_gt_of_ne hxb with hac' | hca'
    · exact impossible (u := b) (v := a) (w := c) (by simp) (by simp) (by simp) hba' hac'
    · rcases lt_or_gt_of_ne hxc with hbc' | hcb'
      · exact impossible (u := b) (v := c) (w := a) (by simp) (by simp) (by simp) hbc' hca'
      · exact impossible (u := c) (v := b) (w := a) (by simp) (by simp) (by simp) hcb' hba'

end Erdos838
