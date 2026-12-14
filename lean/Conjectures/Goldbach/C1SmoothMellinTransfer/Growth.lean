import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Shape

open Finset Filter Topology MeasureTheory Real
open scoped Classical
noncomputable section
namespace SmoothCOne


variable {w : ℝ → ℝ}

lemma big_eventual : ∀ᶠ H in atTop, Big H := by
  filter_upwards [eventually_ge_atTop ((10:ℝ)^6),eventually_ge_atTop (∫ x, small x)] with H a b
  exact ⟨a,b⟩

lemma room_powers {m : ℕ} {H : ℝ} (h : exp (100*m) ≤ H) :
    (m:ℝ)*(m:ℝ) ≤ H ∧ (m:ℝ)*(m:ℝ)^2 ≤ H ∧ (m:ℝ)*10^m ≤ H := by
  have h0 := Nat.cast_nonneg (α:=ℝ) m
  have h1 : (m:ℝ) ≤ exp m := by linarith [Real.add_one_le_exp (m:ℝ)]
  have h2 : (10:ℝ) ^ m ≤ exp ((m:ℝ)*10) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 10]) m
  refine ⟨?_,?_,?_⟩
  · refine (mul_le_mul h1 h1 h0 (exp_pos _).le).trans (LE.le.trans ?_ h)
    rw [← Real.exp_add,Real.exp_le_exp];linarith
  · refine (mul_le_mul h1 (pow_le_pow_left₀ h0 h1 2) (by positivity) (exp_pos _).le).trans
      (LE.le.trans ?_ h)
    rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp];linarith
  · refine (mul_le_mul h1 h2 (by positivity) (exp_pos _).le).trans (LE.le.trans ?_ h)
    rw [← Real.exp_add,Real.exp_le_exp];linarith

lemma Valid.large (hw : Valid w) :
    ∀ᶠ m : ℕ in atTop, ∀ H, Big H → exp (100*m) ≤ H → Shape w m H := by
  obtain ⟨A,_,hA⟩ := hw.decay
  obtain ⟨B,hB,hb⟩ := hw.v_mass_lower
  obtain ⟨D,_,hD⟩ := hw.freq
  have hi : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4,hi.eventually (eventually_ge_atTop A),
    hi.eventually (eventually_ge_atTop (1/B)),hi.eventually (eventually_ge_atTop D)]
    with m hm h1 h2 h3
  intro H b h
  obtain ⟨hu,hv,hx⟩ := room_powers h
  refine ⟨b,hw,hm,h,fun x => ?_,?_,fun t ht => ?_⟩
  · exact (hA m x).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans hu) (env_pos _ _).le)
  · refine LE.le.trans ?_ (hb m hm)
    have hh := (mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ 10^m)).trans hx
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hB] at hh
    rw [div_le_div_iff₀ b.pos (by positivity),one_mul,mul_comm B];exact hh
  · exact (hD m hm t ht).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right h3 (by positivity)).trans hv) (exp_pos _).le)

end SmoothCOne
