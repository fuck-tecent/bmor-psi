import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.LocalBasic
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Gram

/-! Comparison of the local factors with the centered residue kernel. -/

noncomputable section
namespace PrimeMid.Local

open Finset

variable {X p : ℕ} {A : Finset ℕ} {H D : Ker}

private theorem three_terms {L M N : Ker} {r s t c : ℝ}
    (hL : Dom A L D) (hM : Dom A M D) (hN : Dom A N D)
    (hc : |r| + |s| + |t| ≤ c) : Dom A (r • L + s • M + t • N) (c • D) := by
  have h := ((hL.smul r).add (hM.smul s)).add (hN.smul t)
  rw [← add_smul, ← add_smul] at h
  exact h.mono_smul hL.pos hc

private theorem coprime_two (hp : p.Prime) (hs : 3 < p) : Nat.Coprime 2 p :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p))).symm

private theorem mul_plain (h : Dom A H D) (hp : p.Prime) :
    Dom A (fun a b => H a b * C p a b) (D * C p) := by
  simpa only [one_mul] using h.mul_C hp.pos (Nat.coprime_one_left p) (Nat.coprime_one_left p)

private theorem mul_left (h : Dom A H D) (hp : p.Prime) (hs : 3 < p) :
    Dom A (fun a b => H a b * C p (2*a) b) (D * C p) := by
  simpa only [one_mul] using h.mul_C hp.pos (coprime_two hp hs) (Nat.coprime_one_left p)

private theorem mul_right (h : Dom A H D) (hp : p.Prime) (hs : 3 < p) :
    Dom A (fun a b => H a b * C p a (2*b)) (D * C p) := by
  simpa only [one_mul] using h.mul_C hp.pos (Nat.coprime_one_left p) (coprime_two hp hs)

theorem mul_U (h : Dom A H D) (hp : p.Prime) : Dom A (H * U p) ((4:ℝ) • (D * C p)) := by
  have h₀ := mul_plain h hp
  by_cases hs : p ≤ 3
  · refine ((h₀.smul 0).mono_smul h₀.pos (by norm_num : |(0:ℝ)| ≤ 4)).congr ?_
    intro a _ b _
    simp [U, hs]
  have hs' := not_le.mp hs
  have h₁ : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hr : 0 ≤ 1 / (p:ℝ) := by positivity
  have hr' : 1 / (p:ℝ) ≤ 1 := by rw [div_le_iff₀ (by linarith : (0:ℝ) < p)]; linarith
  have hsum : |2 * (1 - 1 / (p:ℝ))| + |-(1 - 1 / (p:ℝ))| + |1 / (p:ℝ)| ≤ 4 := by
    rw [abs_neg, abs_of_nonneg hr, abs_of_nonneg (sub_nonneg.mpr hr'),
      abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hr'))]
    linarith
  refine (three_terms h₀ (mul_right h hp hs') (mul_left h hp hs') hsum).congr ?_
  intro a _ b _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, centered_U hs']
  ring

theorem mul_V (h : Dom A H D) (hA : Good X A) (hp : p.Prime) (hpX : p ≤ X) :
    Dom A (H * V p) ((2:ℝ) • (D * C p)) := by
  by_cases hs : p ≤ 3
  · have h₀ := mul_plain h hp
    have h23 : p = 2 ∨ p = 3 := by have := hp.two_le; omega
    have hc : |(p:ℝ) / ((p:ℝ)-1)^2| ≤ 2 := by rcases h23 with rfl | rfl <;> norm_num
    refine ((h₀.smul _).mono_smul h₀.pos hc).congr ?_
    intro a ha b hb
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, small_V hA hp hpX hs ha hb,
      C, ite_eq_left (small_same hA hp hs ha hb)]
    rcases h23 with rfl | rfl <;> norm_num <;> ring
  have h₁ := mul_left h hp (not_le.mp hs)
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hc : |-(p:ℝ) / ((p:ℝ)-1)| ≤ 2 := by
    rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg (by positivity) (by linarith)),
      div_le_iff₀ (by linarith : (0:ℝ) < p - 1)]
    linarith
  refine ((h₁.smul _).mono_smul h₁.pos hc).congr ?_
  intro a _ b _
  simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, centered_V hp]
  ring

theorem mul_K (h : Dom A H D) (hA : Good X A) (hp : p.Prime) (hpX : p ≤ X) :
    Dom A (H * K p) ((4:ℝ) • (D * C p)) := by
  by_cases hs : p ≤ 3
  · refine ((mul_V h hA hp hpX).mono_smul (h.pos.mul_C hp.pos) (by norm_num : (2:ℝ) ≤ 4)).congr ?_
    intro a ha b hb
    simp [K, hs, small_V hA hp hpX hs ha hb]
  have hs' := not_le.mp hs
  have hc : |(2:ℝ)| + |(-1:ℝ)| + |(-1:ℝ)| ≤ 4 := by norm_num
  refine (three_terms (mul_plain h hp) (mul_left h hp hs') (mul_right h hp hs') hc).congr ?_
  intro a _ b _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, centered_K hs']
  ring

theorem mul_VU (h : Dom A H D) (hA : Good X A) (hp : p.Prime) (hpX : p ≤ X) :
    Dom A (H * (V p * U p)) ((10:ℝ) • (D * C p)) := by
  have hh := ((mul_K h hA hp hpX).sub (mul_V h hA hp hpX)).sub (mul_U h hp)
  rw [← add_smul, ← add_smul, show (4:ℝ) + 2 + 4 = 10 by norm_num] at hh
  refine hh.congr ?_
  intro a ha b hb
  simp only [Pi.sub_apply, Pi.mul_apply, ← local_eq hA hp hpX ha hb]
  ring

end PrimeMid.Local
end
