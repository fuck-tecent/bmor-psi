import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Masked
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Mass
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Factor
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMMajor

/-!
# The projected prime approximation

Each of the two masked sums is a sum of m² translates. We retain
the phase of each coefficient before taking the quadratic product.
-/
open NumberField CMGold CMGold.MajorMethod Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis
variable {f : Profile} {D X Y Q W m n P : ℕ} {r b h t : Fr K}

variable {c : ℤ} {κ : ℝ} {A : O}

def vModel (m : ℕ) (A : O) (κ : ℝ) (c : ℤ) (X : ℕ) (r h : Fr K) : ℂ :=
  (κ:ℂ) * uSum c X h * coeff m A r

def vError (m X : ℕ) := 2*(m:ℝ)^2 * ((X:ℝ)^2 / Real.log X ^ 501)
def amp (m : ℕ) (κ : ℝ) := (m:ℝ)^2 * (9*κ+2)

def Approx (m : ℕ) (κ : ℝ) (c : ℤ) (X Q : ℕ) :=
  PrimeApprox K c κ X (m * Q) (2 * skipBound K 501 X)

lemma move_center (hm : 0 < m) (hr : r ∈ centers K Q) (hs : t ∈ tors K m) :
    r+t ∈ centers K (m * Q) := by
  have hd := mem_centers.mp hr
  have he := (mem_tors_iff_dvd (t:=r) hd.1).mpr (dvd_refl _)
  apply main_center (mul_pos hm hd.1) (Nat.mul_le_mul_left m hd.2)
  exact add_mem_tors (tors_mono (mul_pos hm hd.1) (dvd_mul_left _ _) he)
    (tors_mono (mul_pos hm hd.1) (dvd_mul_right _ _) hs)

lemma coeff_bound (hm : 0 < m) (hr : r ∈ centers K Q) : ‖coeff m A r‖ ≤ (m:ℝ)^2 := by
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ _ ∈ tors K m, (1:ℝ)) ?_ ?_)
  · apply sum_le_sum
    intro s hs
    rw [norm_mul,norm_wave,mul_one]
    exact norm_ram_le_one _ (mem_centers.mp (move_center hm hr hs)).1
  · rw [sum_const,nsmul_eq_mul,card_tors K hm,deg_eq,rankTwo]
    simp

lemma model_bound (hm : 0 < m) (hr : r ∈ centers K Q) (hk : 0 < κ)
    (hx : 0 < X) (c : ℤ) (A : O) (h : Fr K) :
    ‖vModel m A κ c X r h‖ ≤ κ * (9*(X:ℝ)^2) * (m:ℝ)^2 := by
  rw [vModel,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hk.le]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (u_le _ hx _) hk.le)
    (coeff_bound hm hr) (norm_nonneg _) (by positivity)

lemma mask_error (hm : 0 < m) (hr : r ∈ centers K Q) (hh : near Q X h)
    (ha : Approx m κ c X Q) (A : O) :
    ‖mask m A c X (r+h) - vModel m A κ c X r h‖ ≤ vError m X := by
  have hn : near (m*Q) X h :=
    hh.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_mul_of_pos_left Q hm)
      (by positivity))
  rw [vModel,coeff,mul_sum,mask,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ _ ∈ tors K m, 2 * skipBound K 501 X) ?_ ?_)
  · apply sum_le_sum
    intro s hs
    have he := ha (r+s) (move_center hm hr hs) h hn
    rw [add_right_comm r h s,
      show (κ:ℂ) * uSum c X h * (ram (r+s)*wave s (-A)) =
        model κ c X (r+s) h * wave s (-A) by unfold model;ring,
      ← sub_mul,norm_mul,norm_wave,mul_one]
    exact he
  · rw [sum_const,nsmul_eq_mul,card_tors K hm,skipBound,deg_eq,rankTwo,vError]
    push_cast
    exact le_of_eq (by ring)

lemma mask_bounds (hm : 0 < m) (hr : r ∈ centers K Q) (hh : near Q X h)
    (hk : 0 < κ) (hx : 0 < X) (hl : 1 ≤ Real.log X) (ha : Approx m κ c X Q) (A : O) :
    ‖mask m A c X (r+h)‖ ≤ amp m κ * (X:ℝ)^2 ∧
    ‖vModel m A κ c X r h‖ ≤ amp m κ * (X:ℝ)^2 := by
  have h₁ := mask_error hm hr hh ha A
  have h₂ := model_bound hm hr hk hx c A h
  have h₃ : vError m X ≤ 2*(m:ℝ)^2 * (X:ℝ)^2 :=
    mul_le_mul_of_nonneg_left (div_le_self (by positivity) (one_le_pow₀ hl)) (by positivity)
  have h₄ := norm_le_norm_sub_add (mask m A c X (r+h)) (vModel m A κ c X r h)
  unfold amp
  constructor
  · linarith only [h₁,h₂,h₃,h₄]
  · linarith only [h₂,show (0:ℝ) ≤ (m:ℝ)^2 * (X:ℝ)^2 by positivity]

end SLEis
end
