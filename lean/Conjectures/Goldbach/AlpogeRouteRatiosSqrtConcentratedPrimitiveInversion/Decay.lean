import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrimitiveInversion.Upper
namespace ConcentratedKernel
open Complex Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
theorem decay_proof : Decay := by
  constructor
  intro s t hs0 hs1 ht0 ht1
  let z := s+t+1
  let r := |s.im|+|t.im|
  let G (y : ℝ) := Real.sqrt (1+|y|^2)*Real.sqrt (1+2*Real.pi*|y|)
  let P := ∏ j ∈ range 64,(z.re+(j:ℝ)+|z.im|)
  have hK : ‖Wfn s t‖ ≤ Real.exp 84*(84:ℝ)^(-z.re-64)*G s.im*G t.im*P*
      Real.exp (-(Real.pi/2)*r+Real.arctan (Real.pi/42)*|z.im|) :=
    upper s t hs0 hs1 ht0 ht1
  have hr : 0≤r := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hre : z.re = s.re+t.re+1 := by simp [z]
  have him : |z.im|≤r := by simpa [z,r] using abs_add_le s.im t.im
  have h0 : 0≤z.re := by rw [hre]; linarith
  have h4 : z.re≤4 := by rw [hre]; linarith
  have h84 : (84:ℝ)^(-z.re-64) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hb (j : ℕ) (hj : j ∈ range 64) : z.re+(j:ℝ)+|z.im| ≤ 256*Real.exp (r/256) := by
    have h : (j:ℝ)<64 := by exact_mod_cast Finset.mem_range.mp hj
    linarith [Real.add_one_le_exp (r/256)]
  have hP : P ≤ (256:ℝ)^64 * Real.exp (r/4) := by
    calc
      _ ≤ ∏ _j ∈ range 64, (256*Real.exp (r/256)) := Finset.prod_le_prod₀ (fun j _ => by positivity) hb
      _ = (256:ℝ)^64*Real.exp (r/4) := by
        rw [prod_const,card_range,mul_pow,← Real.exp_nat_mul]
        congr 2; push_cast; ring
  have hG (y : ℝ) : G y ≤ 96*Real.exp (|y|/4) := by
    have h := poly_factor_exp_le y
    change G y*Real.exp (-(1/4)*|y|) ≤ 96 at h
    rw [show -(1/4)*|y| = -(|y|/4) by ring,Real.exp_neg,← div_eq_mul_inv] at h
    exact (div_le_iff₀ (Real.exp_pos _)).mp h
  have ha : Real.arctan (Real.pi/42) ≤ 1/4 := (Real.arctan_le_self (by positivity)).trans (by linarith [Real.pi_lt_four])
  have hE : Real.exp (-(Real.pi/2)*r+Real.arctan (Real.pi/42)*|z.im|) ≤ Real.exp (-r) := by
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul ha him (abs_nonneg _) (by norm_num)
    nlinarith only [h1,mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) hr,hr]
  have hgpos (y : ℝ) : 0≤G y := by unfold G; positivity
  have hPP : 0≤P := prod_nonneg fun j _ => by positivity
  calc
    _ ≤ _ := hK
    _ ≤ Real.exp 84*1*(96*Real.exp (|s.im|/4))*(96*Real.exp (|t.im|/4))*
        ((256:ℝ)^64*Real.exp (r/4))*Real.exp (-r) := by gcongr <;> first | assumption | apply hG
    _ = (Real.exp 84*96^2*(256:ℝ)^64)*
        Real.exp (|s.im|/4+|t.im|/4+r/4-r) := by rw [Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_neg]; ring
    _ = _ := by
      rw [show |s.im|/4+|t.im|/4+r/4-r = -(1/2)*|s.im|+ -(1/2)*|t.im| by dsimp [r]; ring,Real.exp_add]
      unfold WConst; ring
end
end ConcentratedKernel
