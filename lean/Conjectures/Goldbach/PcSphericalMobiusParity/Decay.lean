import Conjectures.Goldbach.PcSphericalMobiusParity.ApplyProjection
import Conjectures.Goldbach.PcSphericalMobiusParity.Reveal

open Finset Real CarryGap
noncomputable section
namespace SpherePC

def speed (b k : ℕ) (κ : ℝ) := min (rate b / (k:ℝ)^2) (κ/2)

theorem speed_pos (b : ℕ) {k : ℕ} {κ : ℝ} (hk : 0 < k) (hc : 0 < κ) :
    0 < speed b k κ := lt_min (div_pos (rate_pos _) (by positivity)) (by positivity)

theorem high_decay {h b k : ℕ} {p κ : ℝ} (hk : 0 < k) (hh : 2*k^2 ≤ h) (hp : 0 < p) :
    exp (-2 * rate b * p) ^ (h/k^2) ≤ exp (-speed b k κ * (p*h)) := by
  let d := h/k^2
  have hk2 : 0 < k^2 := by positivity
  have h1 : 1 ≤ d := (Nat.le_div_iff_mul_le hk2).mpr (by omega)
  have h2 := Nat.mod_add_div h (k^2)
  have h3 := Nat.mod_lt h hk2
  have hn := Nat.mul_le_mul_left (k^2) h1
  change k^2 * 1 ≤ k^2 * (h/k^2) at hn
  have hu : (h:ℝ) ≤ 2 * (k:ℝ)^2 * d := by
    exact_mod_cast (show h ≤ 2 * k^2 * d by rw [mul_assoc]; unfold d; omega)
  rw [← exp_nat_mul,exp_le_exp]
  have he : speed b k κ * h ≤ rate b * (2*(d:ℝ)) :=
    calc
      _ ≤ (rate b / (k:ℝ)^2) * (2*(k:ℝ)^2*d) := by
        exact mul_le_mul (min_le_left _ _) hu (by positivity)
          (div_nonneg (rate_pos _).le (by positivity))
      _ = _ := by field_simp
  unfold d at he
  linarith only [mul_le_mul_of_nonneg_left he hp.le]

theorem low_decay {h b k n : ℕ} {p κ : ℝ} (hk : 0 < k) (hκ : 0 < κ)
    (he : 4 ≤ κ*k) (hn : n ≤ h) (hp : p ≤ 1) :
    (1+(k:ℝ)⁻¹)^n * ((k:ℝ)⁻¹)⁻¹^(h/k^2) * exp (-κ*h) ≤
      exp (-speed b k κ * (p*h)) := by
  have hk' : 0 < (k:ℝ) := by positivity
  rw [inv_inv]
  have h1 : (1+(k:ℝ)⁻¹)^n ≤ exp (h * (k:ℝ)⁻¹) := by
    rw [exp_nat_mul]
    apply le_trans (pow_le_pow_right₀ (show (1:ℝ) ≤ 1+(k:ℝ)⁻¹ by
      exact le_add_of_nonneg_right (by positivity)) hn)
    apply pow_le_pow_left₀ (by positivity)
    rw [add_comm]
    exact add_one_le_exp _
  have h2 : (k:ℝ)^(h/k^2) ≤ exp (h * (k:ℝ)⁻¹) := by
    refine (pow_le_pow_left₀ hk'.le (show (k:ℝ) ≤ exp k by linarith [add_one_le_exp (k:ℝ)])
      (h/k^2)).trans ?_
    rw [← exp_nat_mul,exp_le_exp,← div_eq_mul_inv,le_div_iff₀ hk',mul_assoc,← sq]
    exact_mod_cast Nat.div_mul_le_self h (k^2)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity))
    (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  have h4 : 4 * (k:ℝ)⁻¹ ≤ κ := (mul_inv_le_iff₀ hk').mpr he
  have h5 : speed b k κ * p ≤ κ/2 :=
    (mul_le_of_le_one_right (speed_pos b hk hκ).le hp).trans (min_le_right _ _)
  linarith only [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α:=ℝ) h),
    mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α:=ℝ) h)]

namespace Cfg
variable {h : ℕ} (a : Cfg h)

def smooth (S : Finset (Fin h)) (σ F) :=
  a.mdl.walk S.toList.reverse (a.both σ F)

theorem smooth_bound {F} (hf : Flat (a.b^h) F) (σ) {S} (hs : S ⊆ a.J) :
    ∀ z ∈ grid a.mdl.states, |a.smooth S σ F z| ≤ 1 :=
  a.mdl.walk_bound (fun _ hi => hs (mem_toList.mp (List.mem_reverse.mp hi))) (a.both_le σ hf.1)

theorem smooth_energy {κ C : ℝ} {k : ℕ} (hk : 100000 ≤ k) (hc : 0 < κ)
    (he : 4 ≤ κ*k) (hC : 0 < C) (hh : 2*k^2 ≤ h)
    (hd : DD a.b a.d h (C * exp (-κ*h))) {F} (hf : Flat (a.b^h) F) (σ)
    {S : Finset (Fin h)} (hs : S ⊆ a.J) (hsize : h ≤ S.card + 3*(h/100000)) :
    a.mdl.energy (a.smooth S σ F) ≤ (1+C) * exp (-speed a.b k κ * (a.p*h)) := by
  have hk0 : 0 < k := by omega
  have hk2 : 100000 ≤ k^2 := hk.trans (Nat.le_self_pow (by decide) _)
  have hv : h + h/k^2 ≤ S.card + h/20000 := by
    have hu : h/k^2 ≤ h/100000 := Nat.div_le_div_left hk2 (by decide)
    omega
  have ht := a.low_all hd hf σ hv
  let q := exp (-2 * rate a.b * a.p)
  have hq : q ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (rate_pos _).le) a.hp.le)
  have het : (k:ℝ)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity : 0 < (k:ℝ))).mpr
    (by exact_mod_cast hk0)
  have hE : a.mdl.energy (a.both σ F) ≤ 1 := by
    refine (av_le a.mdl.mass_nn (g := fun _ => 1) ?_).trans_eq (av_const a.mdl.mass_sum 1)
    intro z hz
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (a.both_le σ hf.1 z hz)
  have ht' := a.mdl.tensor (l := S.toList.reverse)
    (fun _ hi => hs (mem_toList.mp (List.mem_reverse.mp hi))) (List.nodup_reverse.mpr (nodup_toList S))
    (by positivity : 0 < (k:ℝ)⁻¹) het (exp_pos _).le hq (by positivity : 0 ≤ C*exp (-κ*h))
    (fun _ _ => rfl) (f := a.both σ F) (d := h/k^2) (by simpa using ht)
  refine ht'.trans ?_
  rw [List.length_reverse,length_toList,add_mul,one_mul]
  refine add_le_add ((mul_le_of_le_one_right (by positivity) hE).trans (high_decay hk0 hh a.hp)) ?_
  have hc' : S.card ≤ h := by simpa using card_le_univ S
  rw [mul_left_comm _ C]
  exact mul_le_mul_of_nonneg_left (low_decay hk0 hc he hc' (by linarith [a.hq])) hC.le

end Cfg
end SpherePC
