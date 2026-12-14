import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle006
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle007
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle017
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle022
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle023
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle034

section
open Set Finset MeasureTheory Filter Real
open scoped ENNReal BigOperators Topology
noncomputable section
namespace SmoothPred.V2.PhaseBV

open SmoothPred.D5 SmoothPred.D6 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox




def v1BudgetConst (C : ℝ) (K : ℕ) : ℝ := 11*(2*C+2*(K:ℝ)+20)+1

theorem eventually_v1Variation_code_scales {C : ℝ} (hC : 0 ≤ C) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P : ℕ) (β : ℝ)
      (Z : Fin K → ℕ) (Δ : Fin K → ℝ),
      0 < d → (P:ℝ) ≤ Real.exp (L^((1:ℝ)/5)) →
      (m.H d:ℝ) ≤ Real.exp (C*L^((21:ℝ)/100)) →
      |β| *(m.M:ℝ)*(m.N:ℝ) ≤ Real.exp (C*L^((1:ℝ)/20)) →
      (∀ i, (Z i:ℝ) ≤ Real.exp (L^((1:ℝ)/5))) →
      (∀ i, 0 ≤ Δ i ∧ Δ i ≤ 1) →
      (∀ i p, p ∈ m.s i → p ≤ P) →
      ∀ c : Actual K P 1 L (m.H d:ℝ),
        (∀ j ≤ d6PathLength 1 L, IsCoprime (vertex c j).1 (vertex c j).2) →
        codeVariation m Z Δ c (m.U d:ℝ) m.height β
          (coordRadius (d6PathLength 1 L) (m.H d:ℝ):ℝ)
          (v1CodeCost m Z Δ c (1/16)) ≤ Real.exp (v1BudgetConst C K * L^((22:ℝ)/100)) := by
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<22/100)).eventually_ge_atTop (Real.log 20000)
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<22/100)).bound zero_lt_one
  filter_upwards [eventually_ge_atTop (1:ℝ),hpow,hlog] with L hL h20 hlogL
  intro m d P β Z Δ hd hP hH hβ hZ hΔ hband c hprim
  let J := marks 1 L
  let n := d6PathLength 1 L
  let W := coordRadius n (m.H d:ℝ)
  let S := L^((22:ℝ)/100)
  let γ := 2*C+2*(K:ℝ)+20
  let T := Real.exp (γ*S)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hS : 1 ≤ S := Real.one_le_rpow hL (by norm_num)
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have hγ : 0 ≤ γ := by unfold γ; positivity
  have h2T : 2 ≤ T := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<2)).1
    have hh : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hγ' : 20 ≤ γ := by unfold γ; linarith [Nat.cast_nonneg (α:=ℝ) K]
    nlinarith [mul_le_mul_of_nonneg_right hγ' hS0]
  change ‖Real.log L‖ ≤ 1*‖S‖ at hlogL
  rw [one_mul,Real.norm_of_nonneg (Real.log_nonneg hL),Real.norm_of_nonneg hS0] at hlogL
  have hn' : (n:ℝ) ≤ 3*L^((1:ℝ)/2) := by
    simpa only [n,one_div] using (d6_path_scale hL (by norm_num : (0:ℝ)≤1)).2
  have hLh : 1 ≤ L^((1:ℝ)/2) := Real.one_le_rpow hL (by norm_num)
  have hJ' : (J:ℝ) ≤ L^((1:ℝ)/100) := by
    unfold J marks
    exact Nat.floor_le (by positivity)
  have hLJ : 1 ≤ L^((1:ℝ)/100) := Real.one_le_rpow hL (by norm_num)
  have hL2 : 1 ≤ L^((1:ℝ)/5) := Real.one_le_rpow hL (by norm_num)
  have hE (a : ℝ) (ha : a ≤ 22/100) : L^a ≤ S :=
    Real.rpow_le_rpow_of_exponent_le hL ha
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlog_c (a : ℝ) (ha : 1 ≤ a) (hb : a ≤ 20000) : Real.log a ≤ S :=
    (Real.log_le_log (zero_lt_one.trans_le ha) hb).trans h20
  have hnT : (n+1:ℝ) ≤ T := by
    refine (show (n+1:ℝ) ≤ 4*L^((1:ℝ)/2) by linarith only [hn',hLh]).trans ?_
    apply (Real.log_le_iff_le_exp (by positivity)).1
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow hL0]
    dsimp [T,γ]
    nlinarith only [hlog_c 4 (by norm_num) (by norm_num),hlogL,hS,
      mul_nonneg hC hS0,mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) hS0]
  have hJT : (J+1:ℝ)^K ≤ T := by
    have h : (J+1:ℝ) ≤ Real.exp (2*S) := by
      refine (show (J+1:ℝ) ≤ 2*L^((1:ℝ)/100) by linarith only [hJ',hLJ]).trans ?_
      apply (Real.log_le_iff_le_exp (by positivity)).1
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow hL0]
      linarith only [hlog2,hlogL,hS]
    refine (pow_le_pow_left₀ (by positivity) h K).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    unfold γ
    nlinarith only [mul_nonneg hC hS0,hS]
  have hPT : (((P+1:ℕ):ℝ)) ≤ Real.exp (2*L^((1:ℝ)/5)) := by
    have h1 : 1 ≤ Real.exp (L^((1:ℝ)/5)) := Real.one_le_exp (by positivity)
    rw [Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ 2*Real.exp (L^((1:ℝ)/5)) := by linarith
      _ = Real.exp (Real.log 2+L^((1:ℝ)/5)) := by rw [Real.exp_add,Real.exp_log (by norm_num)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hlog2,hL2])
  have hPK : ((P+1:ℕ):ℝ)^K ≤ T := by
    refine (pow_le_pow_left₀ (by positivity) hPT K).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    unfold γ
    nlinarith only [mul_le_mul_of_nonneg_left (hE (1/5) (by norm_num))
      (Nat.cast_nonneg (α:=ℝ) K),mul_nonneg hC hS0,hS]
  have hPKJ : ((P+1:ℕ):ℝ)^(K*J) ≤ T := by
    refine (pow_le_pow_left₀ (by positivity) hPT (K*J)).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hprod := mul_le_mul_of_nonneg_left hJ' (by positivity : 0≤L^((1:ℝ)/5))
    rw [← Real.rpow_add hL0,show (1:ℝ)/5+1/100=21/100 by norm_num] at hprod
    have hprod' := (mul_le_mul_of_nonneg_left (hprod.trans (hE (21/100) (by norm_num)))
      (show (0:ℝ) ≤ 2*(K:ℝ) by positivity))
    push_cast
    unfold γ
    nlinarith only [hprod',mul_nonneg hC hS0,hS]
  have hKT : (2:ℝ)^K ≤ T := by
    have hh : (2:ℝ) ≤ Real.exp S := (Real.log_le_iff_le_exp (by norm_num)).1 (hlog2.trans hS)
    refine (pow_le_pow_left₀ (by norm_num) hh K).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    unfold γ
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) hS0,mul_nonneg hC hS0,hS]
  let Zmax := ⌊Real.exp (L^((1:ℝ)/5))⌋₊
  have hZm (i : Fin K) : Z i ≤ Zmax := Nat.le_floor (hZ i)
  have hZmaxT : (Zmax:ℝ) ≤ T := (Nat.floor_le (by positivity)).trans
    (exp_le_exp.mpr ((hE (1/5) (by norm_num)).trans (by
      unfold γ
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) hS0,mul_nonneg hC hS0,hS])))
  have hHW : Real.exp (C*L^((21:ℝ)/100)) ≤ Real.exp (C*S) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hE (21/100) (by norm_num)) hC)
  have hWT : (W:ℝ)+1 ≤ T := by
    have hceil := Nat.ceil_lt_add_one (show 0≤16+16^2*(n:ℝ)*(m.H d:ℝ) by positivity)
    have hbase := mul_le_mul hn' (hH.trans hHW) (Nat.cast_nonneg _) (by positivity)
    have hbase1 := one_le_mul_of_one_le_of_one_le hLh (Real.one_le_exp (mul_nonneg hC hS0))
    have hh : (W:ℝ)+1 ≤ 800*L^((1:ℝ)/2)*Real.exp (C*S) := by
      unfold W coordRadius
      norm_num at hceil
      nlinarith only [hbase,hbase1,hceil]
    refine hh.trans ?_
    apply (Real.log_le_iff_le_exp (by positivity)).1
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
      Real.log_rpow hL0,Real.log_exp]
    unfold γ
    nlinarith only [hlog_c 800 (by norm_num) (by norm_num),hlogL,hS,
      mul_nonneg hC hS0,mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) hS0]
  have hBH : m.B ≤ m.H d := by
    unfold MarkBox.H
    have h : 1 ≤ 2*d := by omega
    simpa only [one_mul] using Nat.mul_le_mul_right m.B h
  have hB1 : (1:ℝ) ≤ m.B := by exact_mod_cast m.hB.le
  have hWTB : (m.v1Level:ℝ) ≤ T := by
    have hb0 : (m.v1Level:ℝ) ≤ (m.B:ℝ)^((1:ℝ)/5) := by
      unfold v1Level; exact Nat.floor_le (by positivity)
    refine hb0.trans ((Real.rpow_le_self_of_one_le hB1 (by norm_num)).trans ?_)
    refine (show (m.B:ℝ) ≤ m.H d by exact_mod_cast hBH).trans ((hH.trans hHW).trans ?_)
    exact exp_le_exp.mpr (by
      unfold γ
      nlinarith only [mul_nonneg hC hS0,mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) hS0,hS])
  have hVβ : |2*Real.pi*β*(m.U d:ℝ)*m.height| ≤ T := by
    have hUM : (m.U d:ℝ) ≤ (m.H d:ℝ)*(m.M:ℝ) := by
      have h1 : m.U d ≤ d*m.B*m.M := by unfold MarkBox.U; exact Nat.div_le_self _ _
      have h2 : d*m.B*m.M ≤ m.H d*m.M := by unfold MarkBox.H; nlinarith
      exact_mod_cast h1.trans h2
    have hVN : m.height ≤ (m.N:ℝ) := by unfold height; nlinarith [Nat.cast_nonneg (α:=ℝ) m.N]
    have hV0 : 0 ≤ m.height := by unfold height; positivity
    have h8 : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    have hh : |2*Real.pi*β*(m.U d:ℝ)*m.height| ≤
        8*(m.H d:ℝ)*(|β| *(m.M:ℝ)*(m.N:ℝ)) := by
      simp only [abs_mul, abs_of_nonneg hV0, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (m.U d)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_of_nonneg Real.pi_pos.le]
      calc
        _ ≤ 8*|β| *((m.H d:ℝ)*(m.M:ℝ))*(m.N:ℝ) := by gcongr
        _ = _ := by ring
    have hExpβ : Real.exp (C*L^((1:ℝ)/20)) ≤ Real.exp (C*S) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hE (1/20) (by norm_num)) hC)
    refine hh.trans ?_
    calc
      _ ≤ 8*Real.exp (C*S)*Real.exp (C*S) := by gcongr; exact hH.trans hHW; exact hβ.trans hExpβ
      _ = Real.exp (Real.log 8+C*S+C*S) := by rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num)]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        unfold γ
        nlinarith only [hlog_c 8 (by norm_num) (by norm_num),
          mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) hS0,hS])
  have hW : 1 ≤ W := by
    have h := Nat.le_ceil (16+16^2*(n:ℝ)*(m.H d:ℝ))
    change 16+16^2*(n:ℝ)*(m.H d:ℝ) ≤ (W:ℝ) at h
    have h' : (1:ℝ) ≤ W := by linarith only [h, show (0:ℝ) ≤ 16^2*(n:ℝ)*(m.H d:ℝ) by positivity]
    exact_mod_cast h'
  change codeVariation m Z Δ c (m.U d:ℝ) m.height β W (v1CodeCost m Z Δ c (1/16)) ≤ _
  refine (v1Variation_envelope m Z Δ c (m.U d:ℝ) m.height β Zmax h2T hW hnT hJT hPK hPKJ
    hKT hZm hZmaxT hWT hWTB hVβ hband hΔ hprim).trans ?_
  unfold T v1BudgetConst
  rw [← Real.exp_nat_mul, ← Real.exp_log (by norm_num : (0:ℝ) < 20000),← Real.exp_add]
  exact Real.exp_le_exp.mpr (by dsimp [S,γ]; nlinarith only [h20])


end SmoothPred.V2.PhaseBV
end

end


section
open Set Finset MeasureTheory Filter Real
open scoped ENNReal BigOperators Topology
noncomputable section
namespace SmoothPred.V2.PhaseBV

open SmoothPred.D5 SmoothPred.D6 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox




theorem eventually_v1Enlarged_grid_sections {C : ℝ} (hC : 0 ≤ C) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P : ℕ) (β : ℝ)
      (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
      0 < d → (P:ℝ) ≤ Real.exp (L^((1:ℝ)/5)) →
      (m.H d:ℝ) ≤ Real.exp (C*L^((21:ℝ)/100)) →
      |β| *(m.M:ℝ)*(m.N:ℝ) ≤ Real.exp (C*L^((1:ℝ)/20)) →
      (∀ i, (Z i:ℝ) ≤ Real.exp (L^((1:ℝ)/5))) →
      (∀ i, 0 ≤ Δ i ∧ Δ i ≤ 1) →
      (∀ i p, p ∈ m.s i → p ≤ P) →
      ∀ c : Actual K P 1 L (m.H d:ℝ),
        m.disjoint → (∀ j : Fin (d6PathLength 1 L), (codeOp c j).Valid m.bands) →
        (∀ j ≤ d6PathLength 1 L, IsCoprime (vertex c j).1 (vertex c j).2) →
        (∀ p ∈ alphabet c, p.Prime) →
        let F := codeF m μ Z Δ ε c (m.U d:ℝ) m.height β (v1CodeMask m μ Z Δ ε c (1/16))
        GridEvaluation (m.enlargedTrimmed (marks 1 L) d (m.v1LocalGate μ Z Δ ε))
          (m.U d:ℝ) m.height β c F ∧
        SectionBounds 1 16 1 2 1 (Real.exp (v1BudgetConst C K * L^((22:ℝ)/100))) F := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_v1Variation_code_scales hC K]
    with L hL hbudget
  intro m d P β μ Z Δ ε hd hP hH hβ hZ hΔ hband c hdis hvalid hprim hprime
  let n := d6PathLength 1 L
  let W := coordRadius n (m.H d:ℝ)
  have hn : 0 < n := by
    have h := (Real.one_le_rpow hL (by norm_num : (0:ℝ) ≤ 1/2)).trans
      (by simpa only [n,one_div] using (d6_path_scale hL (by norm_num : (0:ℝ) ≤ 1)).1)
    exact_mod_cast h
  have hV : (1:ℝ) ≤ m.height := by
    have h := m.hN
    unfold height
    have hh : (2:ℝ) ≤ m.N := by exact_mod_cast h
    linarith
  have hU : (1:ℝ) ≤ (m.U d:ℝ) := by exact_mod_cast m.hU hd
  have hUV : 1 ≤ (m.U d:ℝ)*m.height := one_le_mul_of_one_le_of_one_le hU hV
  have hW : 1 ≤ W := by
    have h := Nat.le_ceil (16+16^2*(n:ℝ)*(m.H d:ℝ))
    change 16+16^2*(n:ℝ)*(m.H d:ℝ) ≤ (W:ℝ) at h
    have h' : (1:ℝ) ≤ W := by linarith only [h, show (0:ℝ) ≤ 16^2*(n:ℝ)*(m.H d:ℝ) by positivity]
    exact_mod_cast h'
  refine ⟨v1Enlarged_gridEvaluation m μ Z Δ ε d c β hn hdis hvalid hprim hprime hd,?_⟩
  apply SectionBounds.raiseBudget
    (v1Enlarged_sectionBounds m μ Z Δ ε d c (β:=β) (H:=(W:ℝ)) hUV
      (fun i => (hΔ i).1) (fun j hj => code_coord_bounded c hW j hj))
  exact hbudget m d P β Z Δ hd hP hH hβ hZ hΔ hband c hprim


end SmoothPred.V2.PhaseBV
end

end


section
open Finset Set Filter
open scoped BigOperators
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.V2.BV SmoothPred.V2.Count

variable {n R K J P q : ℕ} [NeZero q]

theorem rootSampleCount {U b : ℝ} (hU : 1 ≤ U) (hb : 1 ≤ b) :
    ⌊U*b⌋₊ ≤ ⌈U*b⌉₊ ∧ U ≤ (⌈U*b⌉₊:ℝ) ∧ (⌈U*b⌉₊:ℝ) ≤ (b+1)*U := by
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  refine ⟨Nat.floor_le_ceil _,?_,?_⟩
  · exact (le_mul_of_one_le_right hU0 hb).trans (Nat.le_ceil _)
  · have hc := (Nat.ceil_lt_add_one (mul_nonneg hU0 hb0)).le
    nlinarith only [hc,hU,mul_comm U b]

set_option maxHeartbeats 2500000 in


theorem compatibleResidueError_le
    {U V b M B : ℝ} {N W : ℕ} [NeZero W]
    (hU : 1 ≤ U) (hV : 0 < V) (hb : 1 ≤ b) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hN : U ≤ (N:ℝ)) (hN' : (N:ℝ) ≤ (b+1)*U) :
    compatibleResidueError U V 1 b 1 2 M B N W q ≤
      (5*(b^2+b+1))*(B+2*M)*((1+Real.log N)/U+U/V) := by
  let A := B+2*M
  let x := (1+Real.log N)/U
  let y := U/V
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hMA : M ≤ A := by dsimp [A]; linarith
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hN1 : (1:ℝ) ≤ N := hU.trans hN
  have hN0 : 0 < (N:ℝ) := zero_lt_one.trans_le hN1
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hW1 : (1:ℝ) ≤ W := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne W)
  have hq0 : 0 < (q:ℝ) := zero_lt_one.trans_le hq1
  have hW0 : 0 < (W:ℝ) := zero_lt_one.trans_le hW1
  have hLog : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hua : U⁻¹ ≤ x := by
    dsimp [x]
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith) hU0.le
  have hv : 1/V ≤ y := div_le_div_of_nonneg_right hU hV.le
  have hWq : ((q:ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hqU : 1/((q:ℝ)*U) ≤ x := by
    refine le_trans ?_ hua
    rw [← one_div]
    exact one_div_le_one_div_of_le hU0 (le_mul_of_one_le_left hU0.le hq1)
  have hplate : U⁻¹*(A*b*((1+Real.log N)/(W:ℝ))) ≤ A*b*x := calc
    _ ≤ U⁻¹*(A*b*(1+Real.log N)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) hW1) (by positivity)
    _ = _ := by dsimp [x]; ring
  have hnerr : U⁻¹*(2*A*(N:ℝ)*U⁻¹) ≤ 2*(b+1)*A*x := calc
    _ ≤ U⁻¹*(2*A*((b+1)*U)*U⁻¹) := by gcongr
    _ = 2*(b+1)*A*U⁻¹ := by field_simp [hU0.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hua (by positivity)
  have hem : 1/((N:ℝ)*(W:ℝ)^2) ≤ x := by
    refine le_trans ?_ hua
    rw [← one_div]
    refine one_div_le_one_div_of_le hU0 (hN.trans ?_)
    exact le_mul_of_one_le_right hN0.le (one_le_pow₀ hW1)
  have htail : (1/((N:ℝ)*(W:ℝ)^2))*((b-1)*(M*1)) ≤ (b-1)*A*x := calc
    _ ≤ x*((b-1)*(A*1)) := mul_le_mul hem
      (by gcongr) (by positivity) (by positivity)
    _ = _ := by ring
  have hnneg : 0 ≤ U⁻¹*(A*b*((1+Real.log N)/(W:ℝ)) + 2*A*(N:ℝ)*U⁻¹) +
      (1/((N:ℝ)*(W:ℝ)^2))*((b-1)*(M*1)) := by
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hb) (by positivity)))
  have hplanar :
      (q:ℝ)⁻¹ * (U⁻¹*(A*b*((1+Real.log N)/(W:ℝ))+2*A*(N:ℝ)*U⁻¹) +
        (1/((N:ℝ)*(W:ℝ)^2))*((b-1)*(M*1))) ≤ (4*b+1)*A*x := calc
    _ ≤ U⁻¹*(A*b*((1+Real.log N)/(W:ℝ))+2*A*(N:ℝ)*U⁻¹) +
        (1/((N:ℝ)*(W:ℝ)^2))*((b-1)*(M*1)) := mul_le_of_le_one_left hnneg hWq
    _ ≤ (A*b*x+2*(b+1)*A*x)+(b-1)*A*x := by
      rw [mul_add U⁻¹]
      exact add_le_add (add_le_add hplate hnerr) htail
    _ = _ := by ring
  have h1 : M*(b^2*U/V) ≤ A*(b^2*y) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hMA (by positivity)
  have h2 : M*(1/((q:ℝ)*U)+1/V) ≤ A*(x+y) :=
    mul_le_mul hMA (add_le_add hqU hv) (by positivity) hA
  unfold compatibleResidueError
  have hshape : M*(b^2*U/V)+M*((2-1)/((q:ℝ)*U)+1/V) +
      ((B+2*M)*b^2*U/V +
       (q:ℝ)⁻¹*(U⁻¹*((B+2*M)*(2-1)*(b-1+1)*((1+Real.log N)/(W:ℝ)) +
           2*((B+2*M)*(2-1))*(N:ℝ)*U⁻¹) +
         (1/((N:ℝ)*(W:ℝ)^2))*((b-1)*(M*(2-1))))) ≤
      A*(b^2*y)+A*(x+y)+(A*(b^2*y)+(4*b+1)*A*x) := by
    norm_num only [sub_self, one_mul, mul_one, show (2:ℝ)-1=1 by norm_num,sub_add_cancel]
    rw [show (B+2*M)*b^2*U/V = A*(b^2*y) by dsimp [A,y]; ring]
    apply add_le_add (add_le_add h1 h2)
    apply add_le_add le_rfl
    simpa only [A,mul_one] using hplanar
  refine hshape.trans ?_
  change _ ≤ (5*(b^2+b+1))*A*(x+y)
  have hbx : 4*b+2 ≤ 5*(b^2+b+1) := by nlinarith [sq_nonneg b]
  have hby : 2*b^2+1 ≤ 5*(b^2+b+1) := by nlinarith [sq_nonneg b]
  calc
    _ = ((4*b+2)*(A*x)+(2*b^2+1)*(A*y)) := by ring
    _ ≤ 5*(b^2+b+1)*(A*x)+5*(b^2+b+1)*(A*y) :=
      (add_le_add) (mul_le_mul_of_nonneg_right hbx (mul_nonneg hA hx))
        (mul_le_mul_of_nonneg_right hby (mul_nonneg hA hy))
    _ = _ := by ring

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set Filter
open scoped BigOperators
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.V2.BV SmoothPred.V2.Count

variable {n R K J P q : ℕ} [NeZero q]

theorem modulus_card_le_cube :
    (Fintype.card (DetOneRows (ZMod q)) : ℝ) ≤ (q:ℝ)^3 := by
  rw [detOneRows_card_euler]
  refine mul_le_of_le_one_right (by positivity) ?_
  unfold V2.Primitive.localFactor
  apply Finset.prod_le_one₀
  · intro p hp
    have h1 : (1:ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    have h2 : (1:ℝ) ≤ (p:ℝ)^2 := one_le_pow₀ h1
    linarith [div_le_one (by positivity : (0:ℝ)<(p:ℝ)^2) |>.mpr h2]
  · intro p hp
    linarith [show 0 ≤ 1/(p:ℝ)^2 by positivity]



theorem labelChoiceCount_le {C A B ρ : ℝ}
    (hcost : PathCost n R K (J+1) P ρ C A B)
    (c : (D5.Code n R K (J+1) P)) :
    ((∏ p ∈ alphabet c, (p-1) : ℕ):ℝ) ≤ Real.exp (5*(K:ℝ)*C*(A*B)) := by
  have hs : ((alphabet c).card:ℝ) ≤ (K:ℝ)*((J+1:ℕ)+n) := by
    exact_mod_cast alphabet_card c
  have hs' : ((alphabet c).card:ℝ) ≤ 5*(K:ℝ)*A := calc
    _ ≤ (K:ℝ)*((J+1:ℕ)+n) := hs
    _ ≤ (K:ℝ)*(5*A) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Nat.cast_add] using hcost.len
    _ = _ := by ring
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ _p ∈ alphabet c, Real.exp (C*B) := by
      apply Finset.prod_le_prod₀ (fun _p _ => Nat.cast_nonneg _)
      intro p hp
      exact (Nat.cast_le.mpr ((Nat.sub_le _ _).trans (alphabet_range c hp).2)).trans hcost.alphabet
    _ = Real.exp (((alphabet c).card:ℝ)*(C*B)) := by rw [Finset.prod_const,← Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_right hs' hcost.cb
      linarith only [h] )

set_option maxHeartbeats 3500000 in
theorem total_finite_code_error
    {U V b M B : ℝ} {N : ℕ}
    (hU : 1 ≤ U) (hV : 0 < V) (hb : 1 ≤ b) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hN : U ≤ (N:ℝ)) (hN' : (N:ℝ) ≤ (b+1)*U)
    {C A Bcost ρ Ldisc : ℝ}
    (hcost : PathCost n R K (J+1) P ρ C A Bcost) (hdisc0 : 0 ≤ Ldisc)
    (Bands : Fin K → Set ℕ) (Extra : (D5.Code n R K (J+1) P) → Fin n → Prop)
    (ν : Fin K → ℝ) (d : ℝ) (ξ : ℕ → ℂ)
    (phaseMod discrete : (D5.Code n R K (J+1) P) → (DetOneRows (ZMod q)) → ℂ)
    (hν : ∀ i, 0 < ν i) (hρ : (∏ i, (ν i)⁻¹) ≤ ρ)
    (hd : 0 < d) (hξ : ∀ a, ‖ξ a‖ ≤ 1)
    (hshare : ∀ c ∈ compatibleCodes Bands Extra, ∀ j, d ≤ sharedValues c j)
    (hmod : ∀ c ∈ compatibleCodes Bands Extra, ∀ γ, ‖phaseMod c γ‖ ≤ 1)
    (hdisc : ∀ c ∈ compatibleCodes Bands Extra, ∀ γ, ‖discrete c γ‖ ≤ Ldisc) :
    (∑ c ∈ compatibleCodes Bands Extra, ∑ γ : (DetOneRows (ZMod q)),
      ‖coefficient ν d ξ phaseMod discrete c γ‖ * codeError U V 1 b 1 2 M B N q c) ≤
      (jointCost K C A Bcost * Real.exp (5*(K:ℝ)*C*(A*Bcost))) *
        ((q:ℝ)^3*Ldisc*(5*(b^2+b+1))*(B+2*M)*((1+Real.log N)/U+U/V)) := by
  classical
  let S := compatibleCodes Bands Extra
  let wt (c : (D5.Code n R K (J+1) P)) := ‖pathWeight K (J+1) n ν d (sharedValues c) (labelPhase ξ c)‖
  let Q := (q:ℝ)^3
  let D := Ldisc
  let Ccount := Real.exp (5*(K:ℝ)*C*(A*Bcost))
  let Cquadr := (5*(b^2+b+1))*(B+2*M)*((1+Real.log N)/U+U/V)
  have hLog : 0 ≤ Real.log N := Real.log_nonneg (hU.trans hN)
  have hQuadr : 0 ≤ Cquadr := by dsimp [Cquadr]; positivity
  have hR : 0 ≤ ρ := (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (hν i).le).trans hρ
  have htotalWt : ∑ c ∈ S, wt c ≤ jointCost K C A Bcost := by
    apply (total_weight_bound S id (Set.injOn_id _) sharedValues (labelPhase ξ)
      (fun c _ => labelPhase_norm ξ hξ c) hν hρ hd hshare (Nat.succ_pos J)).trans
    exact hcost.mass_bound hR
  have hWt (c : (D5.Code n R K (J+1) P)) (hc : c ∈ S) (γ : (DetOneRows (ZMod q))) :
      ‖coefficient ν d ξ phaseMod discrete c γ‖ ≤ wt c*D := by
    unfold coefficient
    simp only [norm_mul]
    have h := mul_le_of_le_one_right (norm_nonneg (pathWeight K (J+1) n ν d (sharedValues c)
      (labelPhase ξ c))) (hmod c hc γ)
    exact mul_le_mul h (hdisc c hc γ) (norm_nonneg _) (norm_nonneg _)
  have hErr (c : (D5.Code n R K (J+1) P)) : codeError U V 1 b 1 2 M B N q c ≤ Ccount*Cquadr := by
    unfold codeError
    have h := compatibleResidueError_le (q:=q) (W:=rootModulus q c) hU hV hb hM hB hN hN'
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (labelChoiceCount_le hcost c) hQuadr
  calc
    _ ≤ ∑ c ∈ S, ∑ _γ : (DetOneRows (ZMod q)), (wt c*D)*(Ccount*Cquadr) := by
      apply Finset.sum_le_sum
      intro c hc
      apply Finset.sum_le_sum
      intro γ hγ
      have hQ₀ : 0 ≤ compatibleResidueError U V 1 b 1 2 M B N (rootModulus q c) q := by
        have hb₀ : 0 ≤ b-1 := sub_nonneg.mpr hb
        unfold compatibleResidueError
        positivity
      apply (mul_le_mul_of_nonneg_right (hWt c hc γ) (mul_nonneg (by positivity) hQ₀)).trans
      exact mul_le_mul_of_nonneg_left (hErr c) (mul_nonneg (norm_nonneg _) hdisc0)
    _ ≤ ∑ c ∈ S, wt c * (Q*D*Ccount*Cquadr) := by
      apply Finset.sum_le_sum
      intro c hc
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      have hwc : 0 ≤ wt c := norm_nonneg _
      have hn : 0 ≤ (wt c*D)*(Ccount*Cquadr) :=
        mul_nonneg (mul_nonneg hwc hdisc0) (mul_nonneg (Real.exp_nonneg _) hQuadr)
      calc
        _ ≤ Q*((wt c*D)*(Ccount*Cquadr)) :=
          mul_le_mul_of_nonneg_right (modulus_card_le_cube (q:=q)) hn
        _ = _ := by ring
    _ ≤ jointCost K C A Bcost * (Q*D*Ccount*Cquadr) := by
      rw [← Finset.sum_mul]
      have hn : 0 ≤ Q*D*Ccount*Cquadr :=
        mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [Q]; positivity) hdisc0)
          (Real.exp_nonneg _)) hQuadr
      exact mul_le_mul_of_nonneg_right htotalWt hn
    _ = _ := by dsimp [Q,D,Ccount,Cquadr]; ring

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set Filter Real
open scoped BigOperators Topology
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D6 SmoothPred.V2.BV SmoothPred.V2.Count


theorem eventually_quadrature_scale {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ U V b : ℝ,
      exp (δ*L) ≤ U → exp (L^(76/100:ℝ)/2)*U ≤ V → V ≤ exp (2*L) →
      1 ≤ b → b ≤ 32 →
      (1+log (⌈U*b⌉₊:ℝ))/U+U/V ≤ exp (-(L^(76/100:ℝ)/4)) := by
  let D : ℝ := 3+log 33
  have hlog33 : 0 ≤ log 33 := log_nonneg (by norm_num)
  have hD : 0 < D := by dsimp [D]; linarith
  have hD1 : 1 ≤ D := by dsimp [D]; linarith
  have hpow0 : Tendsto (fun L : ℝ => L^(76/100-1:ℝ)) atTop (𝓝 (0:ℝ)) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (show (0:ℝ)<1-76/100 by norm_num)
  have hpow := hpow0.eventually (Iio_mem_nhds (show 0 < δ/2 by positivity))
  have hlog := (isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).def
    (show 0 < δ/4 by positivity)
  have hDsmall : ∀ᶠ L : ℝ in atTop, log D/(δ/4) ≤ L := eventually_ge_atTop _
  have hcost := (tendsto_rpow_atTop (show (0:ℝ)<76/100 by norm_num)).eventually_ge_atTop (4*log 2)
  filter_upwards [eventually_ge_atTop (1:ℝ),hpow,hlog,hDsmall,hcost] with L hL hp hlogL hDs hCs
  intro U V b hu hv hv' hb hb'
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hU : 1 ≤ U := (one_le_exp (by positivity : 0 ≤ δ*L)).trans hu
  have hUp : 0 < U := zero_lt_one.trans_le hU
  have hLp : 0 ≤ L^(76/100:ℝ) := rpow_nonneg hL0.le _
  have hV : 0 < V := (mul_pos (exp_pos _) hUp).trans_le hv
  have hUV : U ≤ V :=
    (le_mul_of_one_le_left hUp.le (one_le_exp (by positivity : 0 ≤ L^(76/100:ℝ)/2))).trans hv
  have hR : U/V ≤ exp (-(L^(76/100:ℝ)/2)) := by
    rw [exp_neg,div_le_iff₀ hV,inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
    exact (mul_comm _ _).le.trans hv
  have hNum : 1+log (⌈U*b⌉₊:ℝ) ≤ D*L := by
    have hc := (rootSampleCount hU hb)
    have hN0 : 0 < (⌈U*b⌉₊:ℝ) := hUp.trans_le hc.2.1
    have hN : (⌈U*b⌉₊:ℝ) ≤ 33*exp (2*L) :=
      hc.2.2.trans (mul_le_mul (by linarith) (hUV.trans hv') hUp.le (by norm_num))
    have hl := log_le_log hN0 hN
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hl
    dsimp [D]
    nlinarith only [hl,hL,mul_nonneg hlog33 (sub_nonneg.mpr hL)]
  have hPow : L^(76/100:ℝ) ≤ (δ/2)*L := by
    change L^(76/100-1:ℝ) < δ/2 at hp
    calc
      _ = L^(76/100-1:ℝ)*L := by rw [← Real.rpow_add_one hL0.ne',sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right hp.le hL0.le
  have hLlog : log L ≤ (δ/4)*L := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hL),rpow_one,
      abs_of_nonneg hL0.le] using hlogL
  have hDlog : log D ≤ (δ/4)*L := by
    have hh := (div_le_iff₀ (by positivity : 0 < δ/4)).mp hDs
    linarith only [hh,mul_comm L (δ/4)]
  have hDecay : D*L/U ≤ exp (-(L^(76/100:ℝ)/2)) := calc
    _ ≤ D*L/exp (δ*L) := div_le_div_of_nonneg_left (by positivity) (exp_pos _) hu
    _ ≤ _ := by
      rw [div_le_iff₀ (exp_pos _),← exp_add,← log_le_iff_le_exp (mul_pos hD hL0),
        log_mul hD.ne' hL0.ne']
      have hp' : L^(76/100:ℝ)/2 ≤ (δ*L)/4 := by
        calc
          _ ≤ ((δ/2)*L)/2 := div_le_div_of_nonneg_right hPow (by norm_num)
          _ = _ := by ring
      have hl' : log D+log L ≤ (δ*L)/2 := by
        calc
          _ ≤ (δ/4)*L+(δ/4)*L := add_le_add hDlog hLlog
          _ = _ := by ring
      linarith only [hp',hl',show 0 ≤ δ*L by positivity]
  calc
    _ ≤ exp (-(L^(76/100:ℝ)/2))+exp (-(L^(76/100:ℝ)/2)) :=
      (add_le_add) ((div_le_div_of_nonneg_right hNum hUp.le).trans hDecay) hR
    _ ≤ exp (-(L^(76/100:ℝ)/4)) := by
      calc
        _ = exp (log 2 - L^(76/100:ℝ)/2) := by rw [sub_eq_add_neg,exp_add,exp_log (by norm_num)]; ring
        _ ≤ _ := exp_le_exp.mpr (by linarith only [hCs])

end SmoothPred.V2.Intrinsic
end

end


section
open Real Finset Filter SmoothPred.D6
open scoped BigOperators
noncomputable section
namespace SmoothPred.D5

theorem eventually_actual_cost_pos {θ C : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1) (hc : 0 ≤ C) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (H R : ℝ) (P : ℕ), 0 ≤ H →
      H ≤ exp (C*L^(21*θ/100)) → R ≤ exp C → (P:ℝ) ≤ exp (L^(θ/5)) →
      PathCost (d6PathLength θ L) (coordRadius (d6PathLength θ L) H)
        K (d6SlotCount θ L) P R (C+1) (L^(θ/2)) (L^(22*θ/100)) := by
  let d := 22*θ/100
  have hd : 0 < d := by unfold d; positivity
  have hlog : ∀ᶠ L : ℝ in atTop, ‖Real.log L‖ ≤ (1/2:ℝ)*‖L^d‖ :=
    (isLittleO_log_rpow_atTop hd).def (by norm_num)
  have hg := (tendsto_rpow_atTop hd).eventually_ge_atTop (2*log 1600)
  filter_upwards [eventually_ge_atTop (1:ℝ),hlog,hg] with L hl h1 h2
  intro H R P hH hH' hR hP
  have hlp := zero_lt_one.trans_le hl
  have ha := Real.one_le_rpow hl (show 0 ≤ θ/2 by positivity)
  have hb := Real.one_le_rpow hl hd.le
  have hbl := Real.log_nonneg hl
  simp only [Real.norm_eq_abs,abs_of_nonneg hbl,abs_of_nonneg (zero_le_one.trans hb)] at h1
  have hm : 1600*L^(θ/2) ≤ exp (L^d) := by
    rw [← log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hlp]
    nlinarith
  have hbase : L^d ≤ (C+1)*L^d := by nlinarith
  have hn := (d6_path_scale hl hθ.le).2
  have hsum := d6_candidate_scale hl hθ.le
  unfold d6CandidateCount at hsum
  refine ⟨ha,by positivity,by linarith,?_,?_,?_,?_⟩
  · exact le_trans (by linarith : 8*(d6PathLength θ L:ℝ) ≤ exp (L^d)) (exp_le_exp.mpr hbase)
  · have hce := Nat.ceil_lt_add_one (show 0 ≤ 16 + 16^2*(d6PathLength θ L:ℝ)*H by positivity)
    have hex := one_le_exp (show 0 ≤ C*L^(21*θ/100) by positivity)
    have he := Real.rpow_le_rpow_of_exponent_le hl (show 21*θ/100 ≤ d by unfold d; linarith)
    have h4 := mul_le_mul hn hH' hH (by positivity)
    have h5 := one_le_mul_of_one_le_of_one_le ha hex
    unfold coordRadius
    calc
      _ ≤ 1600*L^(θ/2)*exp (C*L^(21*θ/100)) := by
        have aux : ∀ x y z u v : ℝ, x < 16 + 16^2*y*z+1 → y*z ≤ 3*u*v → 1 ≤ u*v → 2*x+1 ≤ 1600*u*v := by intros; linarith
        exact aux _ _ _ _ _ hce h4 h5
      _ ≤ exp (L^d)*exp (C*L^(21*θ/100)) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ ≤ _ := by
        rw [← exp_add]
        apply exp_le_exp.mpr
        change L^d+C*L^(21*θ/100) ≤ (C+1)*L^d
        linarith [mul_le_mul_of_nonneg_left he hc]
  · exact hP.trans (exp_le_exp.mpr ((Real.rpow_le_rpow_of_exponent_le hl
      (show θ/5 ≤ d by unfold d; linarith)).trans hbase))
  · exact hR.trans (exp_le_exp.mpr (by change C ≤ (C+1)*L^d; nlinarith))

end SmoothPred.D5
end

end


section
open Finset Set Filter Real
open scoped BigOperators Topology
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D6 SmoothPred.V2.BV SmoothPred.V2.Count

theorem eventually_transition_scalar_cost {C δ E : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hE : 0 ≤ E) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (U V b B M D : ℝ) (q : ℕ),
      exp (δ*L) ≤ U → exp (L^(76/100:ℝ)/2)*U ≤ V → V ≤ exp (2*L) →
      1 ≤ b → b ≤ 32 → 0 ≤ B → 0 ≤ M → 0 ≤ D →
      (q:ℝ) ≤ 2*exp (L^(5/100:ℝ)) →
      D*(B+2*M) ≤ exp (C*L^(72/100:ℝ)) →
      (jointCost K (C+1) (L^(1/2:ℝ)) (L^(22/100:ℝ)) *
          exp (5*(K:ℝ)*(C+1)*(L^(1/2:ℝ)*L^(22/100:ℝ)))) *
        ((q:ℝ)^3*D*(5*(b^2+b+1))*(B+2*M)*
          ((1+log (⌈U*b⌉₊:ℝ))/U+U/V)) ≤
        exp (-(E*(d6PathLength 1 L:ℝ)*log L)) := by
  let T := (20+15*(K:ℝ))*(C+1)+3+C+log 42280
  have hlog42280 : 0 ≤ log 42280 := log_nonneg (by norm_num)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hN : ∀ᶠ L : ℝ in atTop, (d6PathLength 1 L:ℝ) ≤ 3*L^(1/2:ℝ) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    simpa only [one_div] using (d6_path_scale hL (show (0:ℝ) ≤ 1 by norm_num)).2
  have hfast := SmoothPred.stretched_exp_absorbs_moment
    (show (1/2:ℝ) < 76/100 by norm_num) (show (72/100:ℝ) < 76/100 by norm_num)
    hE (show (0:ℝ) ≤ 3 by norm_num) hT (show (0:ℝ)<1/4 by norm_num)
    (fun L => (d6PathLength 1 L:ℝ)) hN
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_quadrature_scale hδ,hfast] with L hL hquad hAbs
  intro U V b B M D q hu hv hv' hb hb' hB hM hD hq hCost
  have hL0 := zero_lt_one.trans_le hL
  let X := (1+log (⌈U*b⌉₊:ℝ))/U+U/V
  have hXp : 0 ≤ X := by
    have hu1 : 1 ≤ U := (one_le_exp (by positivity : 0 ≤ δ*L)).trans hu
    have hv0 : 0 < V := (mul_pos (exp_pos _) (zero_lt_one.trans_le hu1)).trans_le hv
    have hN1 : (1:ℝ) ≤ ⌈U*b⌉₊ := hu1.trans (rootSampleCount hu1 hb).2.1
    have hlg := log_nonneg hN1
    dsimp [X]
    positivity
  have hX : X ≤ exp (-(L^(76/100:ℝ)/4)) := hquad U V b hu hv hv' hb hb'
  have hAB : L^(1/2:ℝ)*L^(22/100:ℝ)=L^(72/100:ℝ) := by
    rw [← rpow_add hL0,show (1/2:ℝ)+22/100=72/100 by norm_num]
  have hJoint :
      jointCost K (C+1) (L^(1/2:ℝ)) (L^(22/100:ℝ)) *
        exp (5*(K:ℝ)*(C+1)*(L^(1/2:ℝ)*L^(22/100:ℝ))) =
        exp ((20+15*(K:ℝ))*(C+1)*L^(72/100:ℝ)) := by
    unfold jointCost
    rw [hAB,← exp_add]
    congr 1
    ring
  have hbCost : 5*(b^2+b+1) ≤ (5285:ℝ) := by
    have hb2 : b^2 ≤ (32:ℝ)^2 := pow_le_pow_left₀ (by linarith) hb' 2
    nlinarith only [hb',hb2]
  have hqCost : (q:ℝ)^3 ≤ 8*exp (3*L^(5/100:ℝ)) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hq 3).trans_eq ?_
    rw [mul_pow,← exp_nat_mul]
    norm_num
  have hPow : L^(5/100:ℝ) ≤ L^(72/100:ℝ) :=
    rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hConst : log 42280 ≤ log 42280 * L^(72/100:ℝ) :=
    le_mul_of_one_le_right hlog42280 (one_le_rpow hL (by norm_num))
  calc
    _ = exp ((20+15*(K:ℝ))*(C+1)*L^(72/100:ℝ)) *
          ((q:ℝ)^3*(5*(b^2+b+1))*(D*(B+2*M))*X) := by rw [hJoint]; dsimp [X]; ring
    _ ≤ exp ((20+15*(K:ℝ))*(C+1)*L^(72/100:ℝ)) *
          ((8*exp (3*L^(5/100:ℝ)))*5285*(exp (C*L^(72/100:ℝ)))*
            exp (-(L^(76/100:ℝ)/4))) := by gcongr
    _ = exp ((20+15*(K:ℝ))*(C+1)*L^(72/100:ℝ)+3*L^(5/100:ℝ)+
          C*L^(72/100:ℝ)+log 42280)*exp (-(L^(76/100:ℝ)/4)) := by
      rw [exp_add,exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<42280)]
      ring
    _ ≤ exp (T*L^(72/100:ℝ))*exp (-(L^(76/100:ℝ)/4)) := by
      apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
      apply exp_le_exp.mpr
      dsimp [T]
      nlinarith only [hConst,hPow]
    _ ≤ _ := by rw [show L^(76/100:ℝ)/4 = (1/4:ℝ)*L^(76/100:ℝ) by ring]; exact hAbs

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set Filter Real
open scoped BigOperators Topology
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D6 SmoothPred.V2.BV SmoothPred.V2.Count

set_option maxHeartbeats 500000 in
theorem eventually_signed_intrinsic_transfer {C δ E : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hE : 0 ≤ E) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      ∀ (U V b H B M D : ℝ) (P q : ℕ) [NeZero q],
      exp (δ*L) ≤ U → exp (L^(76/100:ℝ)/2)*U ≤ V → V ≤ exp (2*L) →
      1 ≤ b → b ≤ 32 → 0 ≤ B → 0 ≤ M → 0 ≤ D → 0 ≤ H →
      H ≤ exp (C*L^(21/100:ℝ)) → (P:ℝ) ≤ exp (L^(1/5:ℝ)) →
      (q:ℝ) ≤ 2*exp (L^(5/100:ℝ)) → D*(B+2*M) ≤ exp (C*L^(72/100:ℝ)) →
      let n := d6PathLength 1 L
      let J := marks 1 L
      let R := coordRadius n H
      let Code := D5.Code n R K (J+1) P
      let ModRoot := DetOneRows (ZMod q)
      ∀ (Bands : Fin K → Set ℕ) (Extra : Code → Fin n → Prop)
        (ν : Fin K → ℝ) (d : ℝ) (ξ : ℕ → ℂ)
        (phaseMod discrete : Code → ModRoot → ℂ)
        (F : Code → ModRoot → ℝ → ℝ → ℝ → ℂ),
        (∀ i p, p ∈ Bands i → p.Prime ∧ p.Coprime q) →
        (∀ i, 0 < ν i) → (∏ i, (ν i)⁻¹) ≤ exp C → 0 < d →
        (∀ a, ‖ξ a‖ ≤ 1) →
        (∀ c ∈ compatibleCodes Bands Extra, ∀ j, d ≤ sharedValues c j) →
        (∀ c ∈ compatibleCodes Bands Extra, ∀ γ, ‖phaseMod c γ‖ ≤ 1) →
        (∀ c ∈ compatibleCodes Bands Extra, ∀ γ, ‖discrete c γ‖ ≤ D) →
        (∀ c ∈ compatibleCodes Bands Extra, ∀ γ, SectionBounds 1 b 1 2 M B (F c γ)) →
        ‖(∑ c ∈ compatibleCodes Bands Extra, ∑ γ : ModRoot,
              coefficient ν d ξ phaseMod discrete c γ * arithmeticAtom U V 1 b 1 2 c γ (F c γ)) -
           (∑ c ∈ compatibleCodes Bands Extra, ∑ γ : ModRoot,
              coefficient ν d ξ phaseMod discrete c γ * modelAtom 1 b 1 2 q c (F c γ))‖ ≤
          exp (-(E*(n:ℝ)*log L)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_transition_scalar_cost hC hδ hE K,
    eventually_actual_cost_pos (θ:=1) (by norm_num) le_rfl hC K] with L hL hSc hCo
  intro U V b H B M D P q iq hU hV hV' hb hb' hB hM hD hH hH' hP hq hBD
  dsimp only
  let n := d6PathLength 1 L
  let J := marks 1 L
  let R := coordRadius n H
  intro Bands Extra ν d ξ phaseMod discrete F hBand hν hρ hd hξ hShare hMod hDisc hF
  have hU' : 1 ≤ U := (one_le_exp (by positivity : 0 ≤ δ*L)).trans hU
  have hV0 : 0 < V :=
    (mul_pos (exp_pos _) (zero_lt_one.trans_le hU')).trans_le hV
  have hn1 : (1:ℝ) ≤ (n:ℝ) := (one_le_rpow hL (by norm_num : (0:ℝ) ≤ 1/2)).trans
    (d6_path_scale hL (show (0:ℝ) ≤ 1 by norm_num)).1
  have hn : 0 < n := by exact_mod_cast (zero_lt_one.trans_le hn1)
  have hCount := rootSampleCount hU' hb
  have hHco : H ≤ exp (C*L^(21*1/100:ℝ)) := by rw [mul_one]; exact hH'
  have hPathCo := hCo H (exp C) P hH hHco le_rfl hP
  have hCost : PathCost n R K (J+1) P (exp C) (C+1) (L^(1/2:ℝ)) (L^(22/100:ℝ)) := by
    simpa only [n,J,R,marks,d6SlotCount,mul_one] using hPathCo
  have hFinite := finite_code_transfer (N:=⌈U*b⌉₊) hU' hV0 le_rfl hb (by norm_num : (1:ℝ) ≤ 2)
    hCount.1 hM hB hn Bands Extra hBand ν d ξ phaseMod discrete F hF
  apply hFinite.trans
  apply (total_finite_code_error hU' hV0 hb hM hB hCount.2.1 hCount.2.2
    hCost hD Bands Extra ν d ξ phaseMod discrete hν hρ hd hξ hShare hMod hDisc).trans
  exact hSc U V b B M D q hU hV hV' hb hb' hB hM hD hq hBD

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set Filter Real
open scoped BigOperators Topology
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D6 SmoothPred.D5.PhysicalWalk SmoothPred.V2.BV SmoothPred.V2.Count

set_option maxHeartbeats 700000 in
theorem eventually_physical_trace_transfer {C δ E : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hE : 0 ≤ E) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      ∀ (U V H BV : ℝ) (P q : ℕ) [NeZero q],
        exp (δ*L) ≤ U → exp (L^(76/100:ℝ)/2)*U ≤ V → V ≤ exp (2*L) →
        0 ≤ BV → BV+2 ≤ exp (C*L^(72/100:ℝ)) → 0 ≤ H →
        H ≤ exp (C*L^(21/100:ℝ)) → (P:ℝ) ≤ exp (L^(1/5:ℝ)) →
        (q:ℝ) ≤ 2*exp (L^(5/100:ℝ)) →
        let n := d6PathLength 1 L
        let J := marks 1 L
        let R := coordRadius n H
        let Code := D5.Code n R K (J+1) P
        let ModRoot := DetOneRows (ZMod q)
        ∀ (states : Finset (D5.PhysicalState K J))
          (Bands : Fin K → Set ℕ) (box shared : ℕ → Prop)
          (ν : Fin K → ℝ) (d β : ℝ) (c₀ : ℤ) (ξ : ℕ → ℂ)
          (F : Code → ℝ → ℝ → ℝ → ℂ),
          (∀ s ∈ states, StateBounds U P s) →
          (∀ s ∈ states, V ≤ (s.1.2:ℝ) ∧ (s.1.2:ℝ) ≤ 2*V) →
          (∀ s ∈ states, ∀ i m, (s.2 i m:ℤ) ∣ s.1.1) →
          (∀ (s t : D5.PhysicalState K J) k,
            k ∈ admissibleChoices P Bands box shared s t → StepBounds H P s t k) →
          (∀ i p, p ∈ Bands i → p.Prime ∧ p.Coprime q) →
          (∀ i k p, p ∈ Bands i → p ∈ Bands k → i=k) →
          (∀ s, shared s → d ≤ (s:ℝ)) →
          (∀ i, 0 < ν i) → (∏ i, (ν i)⁻¹) ≤ exp C → 0 < d → (∀ a, ‖ξ a‖ ≤ 1) →
          (∀ c ∈ compatibleCodes Bands (slotEdge box shared), GridEvaluation states U V β c (F c)) →
          (∀ c ∈ compatibleCodes Bands (slotEdge box shared), SectionBounds 1 16 1 2 1 BV (F c)) →
          ‖(U*V)⁻¹ • trace states Bands box shared P n ν d ((c₀:ℝ)/(q:ℝ)+β) ξ -
             (∑ c ∈ compatibleCodes Bands (slotEdge box shared), ∑ γ : ModRoot,
                coefficient ν d ξ (modularPhase c₀) (fun _ _ => 1) c γ *
                  modelAtom 1 16 1 2 q c (F c))‖ ≤ exp (-(E*(n:ℝ)*log L)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_signed_intrinsic_transfer hC hδ hE K]
    with L hL hT
  intro U V H BV P q iq hu hv hv' hBV hBV' hH hH' hP hq
  dsimp only
  let n := d6PathLength 1 L
  let J := marks 1 L
  let R := coordRadius n H
  intro states Bands box shared ν d β c₀ ξ F hS hVert hDiv hCstep hBand hDisj hShared
    hν hν' hd hξ hEval hSec
  have hU0 : 0 < U := (exp_pos _).trans_le hu
  have hV0 : 0 < V := (mul_pos (exp_pos _) hU0).trans_le hv
  have hn1 : (1:ℝ) ≤ (n:ℝ) := (one_le_rpow hL (by norm_num : (0:ℝ) ≤ 1/2)).trans
    (d6_path_scale hL (show (0:ℝ) ≤ 1 by norm_num)).1
  have hn : 0 < n := by exact_mod_cast (zero_lt_one.trans_le hn1)
  rw [trace_eq_intrinsic_atoms states Bands box shared hU0 hV0 hH hn hS hVert hDiv
    hCstep hBand hDisj ν d β c₀ ξ F hEval]
  have hscale := hT U V 16 H BV 1 1 P q hu hv hv' (by norm_num) (by norm_num)
    hBV (by norm_num) (by norm_num) hH hH' hP hq (by simpa only [mul_one,one_mul] using hBV')
  dsimp only at hscale
  exact hscale Bands (slotEdge box shared) ν d ξ (modularPhase c₀)
    (fun _ _ => 1) (fun c _ => F c) hBand hν hν' hd hξ
    (fun c hc j => hShared _ ((mem_compatibleCodes.mp hc).1.edge j).2.2.1)
    (fun c _ γ => (modularPhase_norm c₀ c γ).le)
    (fun _ _ _ => by norm_num) (fun c hc _ => hSec c hc)

end SmoothPred.V2.Intrinsic
end

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ} (m : MarkBox K)

def enlargedEnergy (J d P R : ℕ) (V : Fin K → ℝ) (t : ℝ) (ξ : ℕ → ℂ)
    (good : PhysicalState K J → Prop) : ℝ :=
  let S := m.enlargedTrimmed J d good
  ∑ p ∈ S.image Prod.fst, D7.energy S (fun _ => statePrefactor V J)
    ((D7.applyKernel S (m.fullMat J d P V t ξ))^[R] (D7.positionIndicator Prod.fst p))

theorem enlarged_seg_card {d : ℕ} (hd : 0 < d)
    (S : Finset (PhysicalState K J)) (hS : S ⊆ m.enlarged J d) (j : ℤ) :
    ((S.image Prod.fst).filter (fun p => m.seg d p = j)).card ≤ m.segBudget d := by
  let T := (S.image Prod.fst).filter (fun p => m.seg d p = j)
  have nn : ∀ p ∈ T, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
    intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_filter.mp hp).1
    exact (m.enlarged_geometry (hS hu)).1
  have hin : Set.InjOn posNat (↑T) := fun _ hp _ hq he => posNat_inj (nn _ hp) (nn _ hq) he
  change T.card ≤ _
  rw [← card_image_of_injOn hin]
  apply D7.slope_segment_uniform_card (C := 16) (H := m.H d) (m.hU hd)
    (T.image posNat) ((j:ℝ)*m.width d)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨u,hu,he⟩ := mem_image.mp (mem_filter.mp hq).1
    apply Nat.isCoprime_iff_coprime.mp
    change IsCoprime (restore (posNat q)).1 (restore (posNat q)).2
    rw [restore_posNat (nn _ hq),← he]
    exact ((m.mem_enlarged u).mp (hS hu)).2.2.1
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hq₀,heq⟩ := mem_filter.mp hq
    obtain ⟨u,hu,he⟩ := mem_image.mp hq₀
    have h := (m.enlarged_geometry (hS hu)).2.1
    rw [he] at h
    have hδ : 0 < m.width d := div_pos (Nat.cast_pos.mpr (m.hH hd))
      (pow_pos (Nat.cast_pos.mpr (m.hU hd)) _)
    refine ⟨h.1,h.2,?_,?_⟩
    · change (j:ℝ) * m.width d ≤ slope q
      rw [← heq]
      exact (le_div_iff₀ hδ).mp (Int.floor_le _)
    · change slope q ≤ (j:ℝ)*m.width d + m.width d
      rw [← heq,← add_one_mul]
      exact ((div_lt_iff₀ hδ).mp (Int.lt_floor_add_one _)).le

theorem enlarged_band {d P : ℕ} (hd : 0 < d) {u v : PhysicalState K J}
    (hu : u ∈ m.enlarged J d) (hv : v ∈ m.enlarged J d)
    {k : PhysicalChoice K J} (hk : k ∈ m.fullChoices J d P u v) :
    |m.seg d v.1 - m.seg d u.1| ≤ 2 := by
  have h₁ := m.enlarged_geometry hu
  have h₂ := m.enlarged_geometry hv
  have hdet := (m.fullStep hk).det
  have hi : |crossV u.1 v.1| ≤ (m.H d:ℤ) := by exact_mod_cast hdet
  refine D7.determinant_band_implies_segment_band (C := 1) (m.hU hd) (m.hH hd)
    (posNat u.1) (posNat v.1) h₁.2.1.1 h₂.2.1.1 ?_
  change |crossV (restore (posNat u.1)) (restore (posNat v.1))| ≤ ((1:ℕ):ℤ) * m.H d
  rw [restore_posNat h₁.1,restore_posNat h₂.1,Nat.cast_one,one_mul]
  exact hi

theorem enlarged_energy {d : ℕ} (hd : 0 < d)
    (V : Fin K → ℝ) (hV : ∀ i, 0 ≤ V i)
    (hn : ∀ i, ∑ p ∈ m.s i, (V i)⁻¹ / (p:ℝ) = 1)
    (a b : ℕ → ℂ) (ha : ∀ n, ‖a n‖ = 1) (hb : ∀ n, ‖b n‖ = 1)
    (S : Finset (PhysicalState K J)) (hS : S ⊆ m.enlarged J d) :
    D7.energy S (fun _ => statePrefactor V J) (m.onStates J d a b) ≤ m.energyBudget d := by
  let B := fun z : Pad K (J+1) =>
    (S.filter (fun u => u.2 = z)).image (fun u => posNat u.1)
  have hmap : ∀ u ∈ S, u.2 ∈ allPads m.s (J+1) := by
    intro u hu
    exact Fintype.mem_piFinset.mpr fun i =>
      Fintype.mem_piFinset.mpr ((m.enlarged_geometry (hS hu)).2.2.2.1 i)
  have hL : ∀ z ∈ allPads m.s (J+1), ∀ p ∈ B z, 0 < p.1 ∧
      p.1 ≤ 16*m.U d ∧ padD z ∣ p.1 ∧ (m.N+1)/2 ≤ p.2 ∧ p.2 ≤ 2*((m.N+1)/2) := by
    intro z _ p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨hu₀,rfl⟩ := mem_filter.mp hu
    obtain ⟨_,h₁,h₂,_,h₃⟩ := m.enlarged_geometry (hS hu₀)
    exact ⟨(m.hU hd).trans_le h₁.1,h₁.2,h₃,h₂⟩
  have hbound := D7.state_mass_endpoint_le 16 (m.U d) ((m.N+1)/2) (by have := m.hN; omega)
    (allPads m.s (J+1)) padD (fun _ => statePrefactor V J) B
    (fun _ h => pad_pos m.positive h) (fun _ _ => weight_nonneg J hV) hL
    (m.listSum_le J V hV hn) (fun _ p => ‖m.endpoint J d a b (restore p)‖)
    (Real.log_nonneg (show 1 ≤ (m.N:ℝ)+1 by simp))
    (fun _ _ p _ => ⟨norm_nonneg _,m.endpoint_bound a b ha hb _⟩)
  refine le_trans (le_of_eq ?_) hbound
  unfold D7.energy
  rw [← sum_fiberwise_of_maps_to (g := Prod.snd) hmap]
  apply sum_congr rfl
  intro z _
  have hin : Set.InjOn (fun u : PhysicalState K J => posNat u.1)
      ↑(S.filter (fun u => u.2 = z)) := by
    intro u hu v hv he
    obtain ⟨hu,hu'⟩ := mem_filter.mp hu
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    exact Prod.ext (posNat_inj (m.enlarged_geometry (hS hu)).1 (m.enlarged_geometry (hS hv)).1 he)
      (hu'.trans hv'.symm)
  unfold B
  rw [sum_image hin,mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [restore_posNat (m.enlarged_geometry (hS (mem_filter.mp hu).1)).1]
  rfl

theorem enlarged_pair_trace {d P R : ℕ} (hd : 0 < d) (hR : 2 ≤ R)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (V : Fin K → ℝ) (hV : ∀ i, 0 ≤ V i)
    (hn : ∀ i, ∑ p ∈ m.s i, (V i)⁻¹ / (p:ℝ) = 1)
    (t : ℝ) (a b ξ : ℕ → ℂ) (ha : ∀ n, ‖a n‖ = 1) (hb : ∀ n, ‖b n‖ = 1)
    (good : PhysicalState K J → Prop) :
    ‖m.fullPair J d P V t a b ξ (m.enlargedTrimmed J d good)‖ ^ 2 ≤
      5 * m.energyBudget d * ((m.energyBudget d) ^ (1 - (1:ℝ)/R) *
        (((m.segBudget d:ℝ)*Real.log (m.N+1 : ℝ)^2 *
          m.enlargedEnergy J d P R V t ξ good) ^ ((1:ℝ)/R))) := by
  let S := m.enlargedTrimmed J d good
  let T := S.image Prod.fst
  let G := T.image (m.seg d)
  have hS : S ⊆ m.enlarged J d := filter_subset _ _
  have hband : ∀ u ∈ S, ∀ v ∈ S,
      ¬ |m.seg d v.1 - m.seg d u.1| ≤ 2 → m.fullMat J d P V t ξ u v = 0 := by
    intro u hu v hv h
    exact sum_eq_zero fun k hk => (h (m.enlarged_band hd (hS hu) (hS hv) hk)).elim
  have hover (u : PhysicalState K J) (_ : u ∈ S) :
      (G.filter fun j => |j - m.seg d u.1| ≤ 2).card ≤ 5 := by
    have hs : (G.filter fun j => |j - m.seg d u.1| ≤ 2) ⊆
        Icc (m.seg d u.1-2) (m.seg d u.1+2) := by
      intro j hj
      have h := abs_le.mp (mem_filter.mp hj).2
      exact mem_Icc.mpr (by omega)
    refine (card_le_card hs).trans ?_
    rw [Int.card_Icc]
    omega
  have ht := D7.weighted_position_trace_pairing_sq S T G (m.fullMat J d P V t ξ)
    (fun _ => statePrefactor V J) Prod.fst (m.seg d) (fun j k => |j-k| ≤ 2)
    (fun _ _ => weight_nonneg J hV) (fun _ h => mem_image_of_mem _ h)
    (fun _ h => mem_image_of_mem _ h) hband
    (D7.constant_weight_balanced S _ _ (fun u _ v _ => m.fullMat_star hP V t ξ u v))
    (m.endpoint J d a b) 5 R hR hover
    (Real.log (m.N+1:ℝ)) (m.segBudget d) (Real.log_nonneg (by simp)) (Nat.cast_nonneg _)
    (fun p _ => m.endpoint_bound a b ha hb p)
    (fun j _ => Nat.cast_le.mpr (m.enlarged_seg_card hd S hS j))
  dsimp only at ht
  rw [Nat.cast_ofNat] at ht
  have he := m.enlarged_energy hd V hV hn a b ha hb S hS
  have he₀ := D7.energy_nonneg S (fun _ => statePrefactor V J) (m.onStates J d a b)
    (fun _ _ => weight_nonneg J hV)
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hexp : 0 ≤ 1-(1:ℝ)/R := sub_nonneg.mpr (div_le_self zero_le_one hR')
  have ht₀ : 0 ≤ m.enlargedEnergy J d P R V t ξ good :=
    sum_nonneg fun _ _ => D7.energy_nonneg _ _ _ (fun _ _ => weight_nonneg J hV)
  refine ht.trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num))
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow he₀ he hexp) (by
      exact Real.rpow_nonneg (mul_nonneg (by positivity) ht₀) _))
    (mul_nonneg (Real.rpow_nonneg he₀ _) (Real.rpow_nonneg (mul_nonneg (by positivity) ht₀) _))
    (mul_nonneg (by norm_num) (he₀.trans he))




theorem enlargedEnergy_eq_trace {d P : ℕ} (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (J R : ℕ) (V : Fin K → ℝ) (t : ℝ) (ξ : ℕ → ℂ)
    (good : PhysicalState K J → Prop) :
    (m.enlargedEnergy J d P R V t ξ good:ℂ) =
      V2.Intrinsic.trace (m.enlargedTrimmed J d good) m.bands m.markGate (padGate d)
        P (2*R) V d t ξ := by
  let S := m.enlargedTrimmed J d good
  have hsym := D7.constant_weight_balanced S (m.fullMat J d P V t ξ) (statePrefactor V J)
      (fun u _ v _ => m.fullMat_star hP V t ξ u v)
  unfold enlargedEnergy V2.Intrinsic.trace
  dsimp only
  rw [Complex.ofReal_sum]
  exact sum_congr rfl fun p _ =>
    (D7.even_position_pair_energy S _ _ Prod.fst R hsym p).symm

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Set Filter Real SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open SmoothPred.V2.Intrinsic SmoothPred.V2.BV SmoothPred.V2.Count
open scoped BigOperators Topology Classical
noncomputable section

set_option maxHeartbeats 750000 in
theorem eventually_enlarged_energy_transfer {C δ E : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hE : 0 ≤ E) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      ∀ (m : MarkBox K) (d P q : ℕ) [NeZero q],
        0 < d → m.disjoint →
        (∀ i p, p ∈ m.s i → p ≤ P ∧ p.Coprime q) →
        exp (δ*L) ≤ (m.U d:ℝ) →
        exp (L^(76/100:ℝ)/2)*(m.U d:ℝ) ≤ m.height → m.height ≤ exp (2*L) →
        (m.H d:ℝ) ≤ exp (C*L^(21/100:ℝ)) → (P:ℝ) ≤ exp (L^(1/5:ℝ)) →
        (q:ℝ) ≤ 2*exp (L^(5/100:ℝ)) →
        let J := marks 1 L
        let R := ⌈L^(1/2:ℝ)/2⌉₊
        let n := d6PathLength 1 L
        let W := coordRadius n (m.H d)
        let Code := D5.Code n W K (J+1) P
        let ModRoot := DetOneRows (ZMod q)
        ∀ (ν : Fin K → ℝ) (β BV : ℝ) (c₀ : ℤ) (ξ : ℕ → ℂ)
          (good : PhysicalState K J → Prop) (F : Code → ℝ → ℝ → ℝ → ℂ),
          (∀ i, 0 < ν i) → (∏ i, (ν i)⁻¹) ≤ exp C → (∀ a, ‖ξ a‖ ≤ 1) →
          0 ≤ BV → BV+2 ≤ exp (C*L^(72/100:ℝ)) →
          (∀ c ∈ compatibleCodes m.bands (slotEdge m.markGate (padGate d)),
            GridEvaluation (m.enlargedTrimmed J d good) (m.U d) m.height β c (F c)) →
          (∀ c ∈ compatibleCodes m.bands (slotEdge m.markGate (padGate d)),
            SectionBounds 1 16 1 2 1 BV (F c)) →
          ‖(((m.U d:ℝ)*m.height)⁻¹ •
              (m.enlargedEnergy J d P R ν ((c₀:ℝ)/(q:ℝ)+β) ξ good:ℂ)) -
             (∑ c ∈ compatibleCodes m.bands (slotEdge m.markGate (padGate d)), ∑ γ : ModRoot,
                coefficient ν d ξ (modularPhase c₀) (fun _ _ => 1) c γ *
                  modelAtom 1 16 1 2 q c (F c))‖ ≤
            exp (-(E*(n:ℝ)*log L)) := by
  filter_upwards [eventually_physical_trace_transfer hC hδ hE K] with L hTransfer
  intro m d P q iq hd hDisj hP hU hV hV' hH hP' hq
  dsimp only
  let J := marks 1 L
  let R := ⌈L^(1/2:ℝ)/2⌉₊
  let n := d6PathLength 1 L
  intro ν β BV c₀ ξ good F hν hν' hξ hBV hBV' hEval hS
  have hP₀ : ∀ i p, p ∈ m.s i → p ≤ P := fun i p hp => (hP i p hp).1
  rw [m.enlargedEnergy_eq_trace hP₀]
  have hn : n = 2*R := by unfold n R d6PathLength; rfl
  rw [← hn]
  have H := hTransfer (m.U d) m.height (m.H d) BV P q hU hV hV' hBV hBV'
    (Nat.cast_nonneg _) hH hP' hq
  dsimp only at H
  let S := m.enlargedTrimmed J d good
  exact H S m.bands m.markGate (padGate d) ν d β c₀ ξ F
    (fun u hu => m.enlarged_stateBounds hP₀ (Finset.mem_filter.mp hu).1)
    (fun u hu => ((m.mem_enlarged u).mp (Finset.mem_filter.mp hu).1).2.1)
    (fun u hu => m.enlarged_labelDiv (Finset.mem_filter.mp hu).1)
    (fun u v k hk => m.fullStep hk)
    (fun i p hp => ⟨m.hp i p hp,(hP i p hp).2⟩) hDisj
    (fun _ h => Nat.cast_le.mpr h.1) hν hν' (Nat.cast_pos.mpr hd) hξ hEval hS

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Set Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open SmoothPred.V2.Intrinsic SmoothPred.V2.PhaseBV SmoothPred.V2.BV SmoothPred.V2.Count
open scoped BigOperators Classical Topology
noncomputable section
variable {K : ℕ} {C E δ : ℝ}

def v1TransferConst (C : ℝ) (K : ℕ) : ℝ := C + v1BudgetConst C K + 2

private theorem v1Budget_pos (hC : 0 ≤ C) (K : ℕ) : 0 ≤ v1BudgetConst C K := by
  unfold v1BudgetConst
  positivity

private theorem v1Budget_plus_two (hC : 0 ≤ C) (K : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    exp (v1BudgetConst C K*L^((22:ℝ)/100)) + 2 ≤
      exp (v1TransferConst C K*L^((72:ℝ)/100)) := by
  let X := L^((22:ℝ)/100)
  let Y := L^((72:ℝ)/100)
  let A := v1BudgetConst C K
  have ha : 0 ≤ A := v1Budget_pos hC K
  have hy : 1 ≤ Y := one_le_rpow hL (by norm_num)
  have hx : 1 ≤ X := one_le_rpow hL (by norm_num)
  have hxy : X ≤ Y := rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hE : 1 ≤ exp (A*X) := one_le_exp (mul_nonneg ha (by linarith))
  have hlog : log 3 ≤ 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  change exp (A*X)+2 ≤ _
  calc
    _ ≤ 3*exp (A*X) := by linarith
    _ = exp (log 3+A*X) := by rw [exp_add,exp_log (by norm_num)]
    _ ≤ _ := exp_le_exp.mpr (by
      change log 3 + A*X ≤ (C+A+2)*Y
      nlinarith only [hlog,hy,mul_le_mul_of_nonneg_left hxy ha,mul_nonneg hC
        (show (0:ℝ)≤Y by linarith)])





theorem eventually_v1_physical_energy_model (hC : 0 ≤ C) (hδ : 0 < δ) (hE : 0 ≤ E) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      ∀ (m : MarkBox K) (d P q : ℕ) [NeZero q],
        0 < d → m.disjoint →
        (∀ i p, p ∈ m.s i → p ≤ P ∧ p.Coprime q) →
        exp (δ*L) ≤ (m.U d:ℝ) →
        exp (L^(76/100:ℝ)/2)*(m.U d:ℝ) ≤ m.height → m.height ≤ exp (2*L) →
        (m.H d:ℝ) ≤ exp (C*L^(21/100:ℝ)) → (P:ℝ) ≤ exp (L^(1/5:ℝ)) →
        (q:ℝ) ≤ 2*exp (L^(5/100:ℝ)) →
        ∀ (μ : Fin K → ℕ → ℝ) (ν : Fin K → ℝ) (Z : Fin K → ℕ)
          (Δ ε : Fin K → ℝ) (β : ℝ) (c₀ : ℤ) (ξ : ℕ → ℂ),
          (∀ i, 0 < ν i) → (∏ i, (ν i)⁻¹) ≤ exp C → (∀ a, ‖ξ a‖ ≤ 1) →
          |β| *(m.M:ℝ)*(m.N:ℝ) ≤ exp (C*L^((1:ℝ)/20)) →
          (∀ i, (Z i:ℝ) ≤ exp (L^((1:ℝ)/5))) →
          (∀ i, 0 ≤ Δ i ∧ Δ i ≤ 1) →
          let J := marks 1 L
          let R := ⌈L^(1/2:ℝ)/2⌉₊
          let n := d6PathLength 1 L
          let W := coordRadius n (m.H d)
          let F := fun c : D5.Code n W K (J+1) P =>
            codeF m μ Z Δ ε c (m.U d:ℝ) m.height β (v1CodeMask m μ Z Δ ε c (1/16))
          ‖(((m.U d:ℝ)*m.height)⁻¹ •
              (m.enlargedEnergy J d P R ν ((c₀:ℝ)/(q:ℝ)+β) ξ (m.v1LocalGate μ Z Δ ε):ℂ)) -
             (∑ c ∈ compatibleCodes m.bands (slotEdge m.markGate (padGate d)),
              ∑ γ : DetOneRows (ZMod q),
                coefficient ν d ξ (modularPhase c₀) (fun _ _ => 1) c γ *
                  modelAtom 1 16 1 2 q c (F c))‖ ≤ exp (-(E*(n:ℝ)*log L)) := by
  let C' := v1TransferConst C K
  have hCC' : C ≤ C' := by
    unfold C' v1TransferConst
    linarith only [v1Budget_pos hC K]
  filter_upwards [eventually_v1Enlarged_grid_sections hC K,
    eventually_enlarged_energy_transfer (C:=C') (hC.trans hCC') hδ hE K,
    eventually_ge_atTop (1:ℝ)] with L hs hmodel hL
  intro m d P q iq hd hdis hband hU hgap hHt hH hP hq μ ν Z Δ ε β c₀ ξ
    hν hν' hξ hβ hZ hΔ
  dsimp only
  let BV := exp (v1BudgetConst C K*L^((22:ℝ)/100))
  have hH' : (m.H d:ℝ) ≤ exp (C'*L^((21:ℝ)/100)) := hH.trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCC' (by positivity)))
  have hν'' : (∏ i,(ν i)⁻¹) ≤ exp C' := hν'.trans (exp_le_exp.mpr hCC')
  have hband' : ∀ i p, p ∈ m.s i → p ≤ P := fun i p hp => (hband i p hp).1
  have hn : 0 < d6PathLength 1 L := by
    have h := (Real.one_le_rpow hL (by norm_num : (0:ℝ)≤1/2)).trans
      (d6_path_scale hL (by norm_num : (0:ℝ)≤1)).1
    exact_mod_cast h
  have H := hmodel m d P q hd hdis hband hU hgap hHt hH' hP hq
  dsimp only at H
  apply H ν β BV c₀ ξ (m.v1LocalGate μ Z Δ ε) _ hν hν'' hξ (by positivity)
    (v1Budget_plus_two hC K hL)
  · intro c hc
    have hcode := (mem_compatibleCodes.mp hc).1
    have hprime := alphabet_prime hn (fun i p hp => m.hp i p hp) hcode.slots
    exact (hs m d P β μ Z Δ ε hd hP hH hβ hZ hΔ hband' c hdis hcode.slots
      hcode.primitive hprime).1
  · intro c hc
    have hcode := (mem_compatibleCodes.mp hc).1
    have hprime := alphabet_prime hn (fun i p hp => m.hp i p hp) hcode.slots
    exact (hs m d P β μ Z Δ ε hd hP hH hβ hZ hΔ hband' c hdis hcode.slots
      hcode.primitive hprime).2


end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K : ℕ} {m : MarkBox K} {θ E v C δ : ℝ}

theorem Law.sum_div {μ : Fin K → ℕ → ℝ} {V : Fin K → ℝ}
    (h : m.Law μ V) (i : Fin K) : ∑ p ∈ m.s i, (V i)⁻¹ / (p:ℝ) = 1 := by
  apply Eq.trans _ (h.prob i)
  apply sum_congr rfl
  intro p hp
  exact (div_eq_iff (Nat.cast_ne_zero.mpr (m.hp i p hp).ne_zero)).mpr
    ((h.density i p hp).symm.trans (mul_comm _ _))

theorem power_interp {A G F X R L E : ℝ} (ha : 0 < A) (hg : 0 ≤ G) (hf : 0 ≤ F)
    (hr : 0 < R) (hs : X^2 ≤ 5*A*(A^(1-1/R)*((G*F)^(1/R))))
    (hbound : G*F ≤ A*exp (-(2*(E-1)*R*log L))) :
    X ≤ 3*A*exp (-((E-1)*log L)) := by
  have hh : (G*F)^(1/R) ≤ (A*exp (-(2*(E-1)*R*log L)))^(1/R) :=
    rpow_le_rpow (mul_nonneg hg hf) hbound (by positivity)
  have hb : A^(1-1/R)*(G*F)^(1/R) ≤ A*(exp (-((E-1)*log L)))^2 := by
    apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans
    rw [Real.mul_rpow ha.le (exp_pos _).le,← mul_assoc,← rpow_add ha,
      sub_add_cancel,rpow_one,← exp_mul,← exp_nat_mul]
    apply le_of_eq
    congr 2
    push_cast
    field_simp
  have hz := hs.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  nlinarith [sq_nonneg (A * exp (-((E-1)*log L))),show 0 ≤ 3*A*exp (-((E-1)*log L)) by positivity]

theorem eventually_segment_scale (hθ : 0 < θ) (hc : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d : ℕ),
      (m.H d:ℝ) ≤ exp (C*L^(21*θ/100)) →
      (m.segBudget d:ℝ) ≤ exp (⌈L^(θ/2)/2⌉₊:ℝ) ∧ 2 ≤ ⌈L^(θ/2)/2⌉₊ := by
  filter_upwards [shrink_power (C := C) (show 21*θ/100 < θ/2 by linarith)
      (by norm_num : (0:ℝ)<1/4),
    (tendsto_rpow_atTop (show 0 < θ/2 by positivity)).eventually_ge_atTop (4*log 10000+4),
    eventually_gt_atTop (0:ℝ)] with L h1 h2 hl
  intro m d hh
  have hr := Nat.le_ceil (L^(θ/2)/2)
  have hlog : 0 ≤ log 10000 := log_nonneg (by norm_num)
  have h3 : 1 ≤ exp (C*L^(21*θ/100)) := one_le_exp (by positivity)
  constructor
  · unfold segBudget
    push_cast
    apply le_trans (b := 10000*exp (C*L^(21*θ/100))) (by linarith)
    conv_lhs => lhs; rw [← exp_log (by norm_num : (0:ℝ)<10000)]
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  · exact_mod_cast (show (2:ℝ) ≤ ⌈L^(θ/2)/2⌉₊ by linarith)

theorem segment_factor {L E : ℝ} {R : ℕ} {S H F V : ℝ} (hL : 1 ≤ log L)
    (hs : S ≤ exp (R:ℝ)) (hs₀ : 0 ≤ S) (hv : 0 ≤ V)
    (hf : F ≤ 2*V*exp (-(E*((2*R:ℕ):ℝ)*log L))) :
    S*H^2*F ≤ 32*V*H^2*exp (-(2*(E-1)*(R:ℝ)*log L)) := by
  apply (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ S*H^2)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (sq_nonneg H))
    (by positivity)).trans
  have hx : (R:ℝ) + -(E*((2*R:ℕ):ℝ)*log L) ≤ -(2*(E-1)*(R:ℝ)*log L) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  calc
    _ = 2*V*H^2*exp ((R:ℝ) + -(E*((2*R:ℕ):ℝ)*log L)) := by rw [exp_add]; ring
    _ ≤ _ := mul_le_mul (by nlinarith [mul_nonneg hv (sq_nonneg H)]) (exp_le_exp.mpr hx)
      (by positivity) (by positivity)

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K : ℕ} {m : MarkBox K} {θ E v C δ : ℝ}

theorem log_height_bound {L : ℝ} (hl : 1 ≤ L) (hh : m.height ≤ exp (2*L)) :
    log ((m.N:ℝ)+1) ≤ 4*L := by
  have hn : 1 ≤ exp (2*L) := one_le_exp (by linarith)
  apply (log_le_iff_le_exp (by positivity)).mpr
  have hx : (3:ℝ) ≤ exp (2*L) := by linarith [add_one_le_exp (2*L)]
  unfold height at hh
  rw [show 4*L=2*L+2*L by ring,exp_add]
  nlinarith

theorem pair_budget {L E : ℝ} {d : ℕ} (hl : 1536 ≤ L) (hh : m.height ≤ exp (2*L)) :
    3*m.energyBudget d*exp (-((E-1)*log L)) ≤ m.volume d * L^(-(E-4)) := by
  have hp : 0 < L := by linarith
  have hg := log_height_bound (by linarith : 1 ≤ L) hh
  have hs := pow_le_pow_left₀ (log_nonneg (by simp : (1:ℝ) ≤ (m.N:ℝ)+1)) hg 2
  have hb : 3*m.energyBudget d ≤ m.volume d * L^(3:ℕ) := by
    have he : 3*m.energyBudget d = m.volume d * (96*log ((m.N:ℝ)+1)^2) := by
      unfold energyBudget volume; ring
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (by unfold volume; positivity)
    nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg L)]
  apply (mul_le_mul_of_nonneg_right hb (by positivity)).trans
  rw [mul_assoc,← rpow_natCast,show exp (-((E-1)*log L)) = L^(-(E-1)) by
    rw [rpow_def_of_pos hp]; congr 1; ring,← rpow_add hp]
  exact le_of_eq (by push_cast; ring_nf)

theorem eventually_trimmed_pair (hθ : 0 < θ) (ht : θ < 1) (hc : 0 ≤ C) (hd : 0 < δ)
    (he : 0 ≤ E) (hv : 0 < v) (hK : E+7 < d6ReuseExponent θ K / 4) (A : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P : ℕ) (α : ℝ) (a b ξ : ℕ → ℂ)
      (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
      m.BandData θ L C v P μ V Z Δ ε → m.GraphData θ L C δ A d → deepFreq θ L α →
      (∀ i, ‖a i‖ = 1) → (∀ i, ‖b i‖ = 1) → (∀ i, ‖ξ i‖ ≤ 1) →
      ‖m.fullPair (marks θ L) d P V α a b ξ
        (m.trimmed (marks θ L) d (m.spacingGate μ Z Δ ε))‖ ≤ m.volume d * L^(-E) := by
  filter_upwards [eventually_true_energy hθ ht hc hd (by linarith : 0 ≤ E+4) hv
    (show E+4+3 < d6ReuseExponent θ K / 4 by linarith) A,
    eventually_segment_scale (K := K) hθ hc,eventually_ge_atTop (1536:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with L he' hs hL hlog
  intro m d P α a b ξ μ V Z Δ ε hB hG hF ha hb hξ
  let R := ⌈L^(θ/2)/2⌉₊
  let g : PhysicalState K (marks θ L) → Prop := m.spacingGate μ Z Δ ε
  have hen := he' m d P α ξ μ V Z Δ ε hB hG hF hξ
  obtain ⟨hs',hr⟩ := hs m d hG.step
  have hV := fun i => (hB.law.positive i).le
  have hp := m.complete_pair_trace hG.pos hr hB.bound V hV hB.law.sum_div α a b ξ ha hb g
  have hn := m.hN
  have hu := m.hU hG.pos
  have hv' : 0 < (m.N+1)/2 := by omega
  have hlo := log_pos (show (1:ℝ)<(m.N:ℝ)+1 by
    have h : (0:ℝ) < m.N := by exact_mod_cast (show 0 < m.N by omega)
    linarith)
  have hA : 0 < m.energyBudget d := by unfold energyBudget; positivity
  have hF' : 0 ≤ m.fullEnergy (marks θ L) d P R V α ξ g :=
    sum_nonneg fun _ _ => D7.energy_nonneg _ _ _ (fun _ _ => weight_nonneg _ hV)
  have hr' : (0:ℝ)<R := by exact_mod_cast (show 0<R by unfold R; omega)
  have hsf := segment_factor (H := log ((m.N:ℝ)+1)) hlog hs' (by positivity)
    (by unfold volume; positivity : 0 ≤ m.volume d) hen
  have heq : 32*m.volume d*log ((m.N:ℝ)+1)^2 = m.energyBudget d := by
    unfold volume energyBudget; ring
  rw [heq] at hsf
  apply (power_interp hA (by positivity) hF' hr' hp hsf).trans
  simpa only [add_sub_cancel_right] using pair_budget (E := E+4) (d := d) hL hG.small

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ} (m : MarkBox K)



theorem finite_spacing_pair_bound {d P Q : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (hQH : 32*m.H d ≤ Q) (hUV : m.U d ≤ (m.N+1)/2) (hdis : m.disjoint)
    (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (hl : Law m μ V)
    (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (hΔ : ∀ i, 0 < Δ i) (hΔsmall : ∀ i, Δ i ≤ 1/4) (hε : ∀ i, 0 < ε i)
    (hm : ∀ (l : SourceList K J), (∀ i j, l i j ≤ P) → ∀ (I : Finset (Fin K)), ∀ hi : I.Nonempty,
      ∀ a ∈ keySet l (Z (I.max' hi)), ∀ t ∈ m.arrSpace Iᶜ,
        (a:ℝ)*(↑(∏ i, t i : ℕ):ℝ) ≤ Δ (I.max' hi)*Q)
    {B : ℝ} (hB : 0 ≤ B)
    (hcost : ∀ i, (↑((J+1)^K*Z i:ℕ):ℝ)^2*(10*Δ i*Q)/ε i ≤ B)
    (t : ℝ) (a b ξ : ℕ → ℂ) {A F : ℝ} (hA0 : 0 ≤ A) (hF0 : 0 ≤ F)
    (hξ : ∀ n ∈ m.A, ‖ξ n‖ ≤ A)
    (hF : ∀ u ∈ m.complete J d, ‖m.onStates J d a b u‖ ≤ F) :
    ‖m.fullPair J d P V t a b ξ (m.complete J d) -
      m.fullPair J d P V t a b ξ (m.trimmed J d (m.spacingGate μ Z Δ ε))‖ ≤
      ((m.U d:ℝ)*(((m.N+1)/2:ℕ):ℝ)) * (32*F^2*A^2) *
        (4608*((2:ℝ)^K*B/Q) + badEdgeGridError J V (edgeCodeCap K J P (m.H d))
          Q (m.U d) ((P+1)^(K*(J+2)))) := by
  let good : PhysicalState K J → Prop := m.spacingGate μ Z Δ ε
  let cells (l : SourceList K J) := if ∀ i j, l i j ≤ P then m.badGrid μ Z Δ ε l Q else ∅
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hsmall (l : SourceList K J) : ((cells l).card:ℝ)/(Q:ℝ) ≤ (2:ℝ)^K*B/Q := by
    unfold cells
    split
    · rename_i h
      exact div_le_div_of_nonneg_right (hl.badGrid_card l hQ hΔ hΔsmall hε (hm l h) hB hcost) hQ0.le
    · simp only [card_empty,Nat.cast_zero,zero_div]
      positivity
  have hs (l : SourceList K J) : cells l ⊆ range Q := by
    unfold cells
    split
    · exact m.badGrid_subset μ Z Δ ε l Q
    · exact empty_subset _
  have hp (e) (he : e ∈ m.badEdges J d P good) : cells e.1.2 = m.badGrid μ Z Δ ε e.1.2 Q :=
    ite_eq_left (fun i j => hP _ _ ((m.geometry (m.mem_badEdges.mp he).1).2.2.2.1 i j))
  have hV := fun i => (hl.positive i).le
  have hn := Law.actual_density_sum m hl
  refine (m.fullPair_trimmed_grid_budget hd hQ hP hQH hUV (good:=good) hdis cells
    (by positivity) hs hsmall
    (fun e he => by rw [hp e he]; exact m.actual_spacing_grid_cover hd hQ μ Z Δ ε e he) (fun _ hc => m.edgeTagProd_le_pow hP hdis hc)
    V hV hn t a b ξ hA0 hF0 hξ hF).trans ?_
  apply mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  have h := m.edgeCode_count_cap (good:=good) hd hP
  unfold badEdgeGridError edgeCodeCap
  have h1 : 0 ≤ edgeRawMass J V := by unfold edgeRawMass; positivity
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h) h1) (by positivity))
    (by positivity)


end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K : ℕ} {m : MarkBox K} {θ E v C δ : ℝ}

structure SpacingData (θ L : ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ) : Prop where
  scales : ∃ s : Fin K → ℝ, ∀ i,
    L^(θ/10) ≤ s i ∧ s i ≤ L^(θ/5) ∧ (Z i:ℝ) ≤ exp (2*s i/15) ∧
    Δ i = 10000 * exp (-(s i)) ∧ ε i = exp (-(s i/4))

def gridSize (θ L : ℝ) := ⌈exp (L^(θ/2))⌉₊

theorem grid_size (θ L : ℝ) (hl : 0 < L) :
    0 < gridSize θ L ∧ exp (L^(θ/2)) ≤ gridSize θ L ∧
    (gridSize θ L:ℝ) ≤ 2 * exp (L^(θ/2)) := by
  refine ⟨Nat.ceil_pos.mpr (exp_pos _),Nat.le_ceil _,?_⟩
  unfold gridSize
  linarith [Nat.ceil_lt_add_one (exp_pos (L^(θ/2))).le,one_le_exp
    (show 0 ≤ L^(θ/2) by positivity)]

theorem eventually_edge_sizes (hθ : 0 < θ) (hc : 0 ≤ C) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (P H : ℕ) (V : Fin K → ℝ),
      (P:ℝ) ≤ exp (L^(θ/5)) → (H:ℝ) ≤ exp (C*L^(21*θ/100)) →
      (∀ i, 0 < V i) → (∏ i,(V i)⁻¹) ≤ exp C →
      let J := marks θ L
      let T := L^(θ/2)
      32*H ≤ gridSize θ L ∧ (2*(H:ℝ)+33) ≤ exp T ∧
      ((J+1:ℕ):ℝ)^K ≤ exp T ∧ edgeRawMass J V ≤ exp T ∧
      ((P:ℝ)+1)^(K*(J+2)) ≤ exp (T/4) ∧ 4*L^(θ/5) ≤ T := by
  filter_upwards [
    shrink_power (C := 6*K) (show θ/100+θ/5 < θ/2 by linarith) (by norm_num : (0:ℝ)<1/4),
    shrink_power (C := 3*C) (show θ/100 < θ/2 by linarith) (by norm_num : (0:ℝ)<1),
    shrink_power (C := 2*K) (show θ/100 < θ/2 by linarith) (by norm_num : (0:ℝ)<1),
    shrink_power (C := C) (show 21*θ/100 < θ/2 by linarith) (by norm_num : (0:ℝ)<1/2),
    shrink_power (C := 4) (show θ/5 < θ/2 by linarith) (by norm_num : (0:ℝ)<1),
    (tendsto_rpow_atTop (show 0 < θ/2 by positivity)).eventually_ge_atTop (2*log 35),
    eventually_ge_atTop (1:ℝ)] with L hp hv hk hh h4 hg hl
  intro P H V hP hH hV hm
  let T := L^(θ/2)
  let J := marks θ L
  have hL : 0 < L := by linarith
  have hs : ((J+1:ℕ):ℝ) ≤ 2*L^(θ/100) := (d6_slot_scale hl hθ.le).2
  have hs' : ((J+2:ℕ):ℝ) ≤ 3*L^(θ/100) := by
    push_cast at hs ⊢
    linarith [one_le_rpow hl (show 0 ≤ θ/100 by positivity)]
  have hc' : 1 ≤ exp (C*L^(21*θ/100)) := one_le_exp (by positivity)
  have hdouble : 35 * exp (C*L^(21*θ/100)) ≤ exp T := by
    conv_lhs => lhs; rw [← exp_log (by norm_num : (0:ℝ)<35)]
    rw [← exp_add]
    apply exp_le_exp.mpr
    unfold T
    linarith
  have he : (32:ℝ)*H ≤ gridSize θ L := (show (32:ℝ)*H ≤ exp T by
    linarith).trans (grid_size θ L hL).2.1
  refine ⟨by exact_mod_cast he,by linarith,?_,?_,?_,by linarith⟩
  · calc
      ((J+1:ℕ):ℝ)^K ≤ (exp ((J+1:ℕ):ℝ))^K :=
        pow_le_pow_left₀ (by positivity) (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)) _
      _ ≤ exp T := by
        rw [← exp_nat_mul]
        apply exp_le_exp.mpr
        unfold T
        linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) K)]
  · have hz : 0 < ∏ i, (V i)⁻¹ := prod_pos fun i _ => inv_pos.mpr (hV i)
    have hle : (((J+1:ℕ):ℝ)^K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ J+1 by omega)))
    change edgeRawMass J V ≤ exp T
    rw [edgeRawMass,statePrefactor,slotPrefactor,prod_pow,Fintype.card_fin,mul_one,
      abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    calc
      _ ≤ (∏ i, (V i)⁻¹)^(J+1) * (∏ i, (V i)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hz.le hle) (by positivity)
      _ ≤ (exp C)^(J+2) := by rw [← pow_succ]; exact pow_le_pow_left₀ hz.le hm _
      _ ≤ exp T := by
        rw [← exp_nat_mul]
        apply exp_le_exp.mpr
        unfold T
        linarith [mul_le_mul_of_nonneg_right hs' hc]
  · have h1 : 1 ≤ L^(θ/5) := one_le_rpow hl (by positivity)
    have h2 : 2 ≤ exp (L^(θ/5)) := by linarith [add_one_le_exp (L^(θ/5))]
    have h3 : (P:ℝ)+1 ≤ exp (2*L^(θ/5)) := by
      rw [two_mul,exp_add]
      nlinarith
    calc
      _ ≤ (exp (2*L^(θ/5)))^(K*(J+2)) := pow_le_pow_left₀ (by positivity) h3 _
      _ ≤ exp (T/4) := by
        rw [← exp_nat_mul]
        apply exp_le_exp.mpr
        rw [Nat.cast_mul]
        rw [rpow_add hL] at hp
        unfold T
        linarith [mul_le_mul_of_nonneg_right hs' (show 0 ≤ (K:ℝ)*L^(θ/5) by positivity)]

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K J P Q : ℕ} {m : MarkBox K} {θ E L T : ℝ}
    {Z : Fin K → ℕ} {Δ ε : Fin K → ℝ}

theorem sharedKey_cap {l : SourceList K J} (hl : ∀ i j, l i j ≤ P)
    (u : Fin K → Fin (J+1)) : sharedKey l u ≤ (P+1)^(K*J) := by
  unfold sharedKey SlotOp.sharedProd
  calc
    _ ≤ ∏ _i : Fin K, ∏ _j : Fin J, (P+1) := prod_le_prod fun i _ =>
      prod_le_prod fun j _ => (hl i ((u i).succAbove j)).trans (Nat.le_succ _)
    _ = _ := by simp [← pow_mul,Nat.mul_comm]

theorem SpacingData.key_cap (hs : SpacingData θ L Z Δ ε)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P) (hL : 0 < L)
    (hT : 4*L^(θ/5) ≤ T) (hQ : exp T ≤ Q)
    (hp : ((P:ℝ)+1)^(K*(J+2)) ≤ exp (T/4))
    (l : SourceList K J) (hl : ∀ i j, l i j ≤ P)
    (I : Finset (Fin K)) (hi : I.Nonempty) (a : ℕ) (ha : a ∈ keySet l (Z (I.max' hi)))
    (t : ↥(Iᶜ) → ℕ) (ht : t ∈ m.arrSpace Iᶜ) :
    (a:ℝ)*(↑(∏ i, t i : ℕ):ℝ) ≤ Δ (I.max' hi)*Q := by
  obtain ⟨s,h⟩ := hs.scales
  let i := I.max' hi
  obtain ⟨h1,h2,h3,h4,_⟩ := h i
  have h0 : 0 ≤ s i := (show 0 ≤ L^(θ/10) by positivity).trans h1
  obtain ⟨⟨u,z⟩,hu,rfl⟩ := mem_image.mp ha
  have hz : (z:ℝ) ≤ exp (T/4) :=
    (Nat.cast_le.mpr (mem_Icc.mp (mem_product.mp hu).2).2).trans
      (h3.trans (exp_le_exp.mpr (by linarith)))
  have hv : (∏ i, t i) ≤ (P+1)^K := by
    calc
      _ ≤ ∏ _i : ↥(Iᶜ), (P+1) := prod_le_prod fun i _ =>
        (hP i.val _ (Fintype.mem_piFinset.mp ht i)).trans (Nat.le_succ _)
      _ ≤ _ := by
        rw [prod_const,card_univ,Fintype.card_coe]
        exact Nat.pow_le_pow_right (by omega) (by simpa using card_le_univ Iᶜ)
  have hraw : sharedKey l u * (∏ i, t i) ≤ (P+1)^(K*(J+2)) := by
    apply (Nat.mul_le_mul (sharedKey_cap hl u) hv).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hprod : (sharedKey l u:ℝ)*(↑(∏ i, t i : ℕ):ℝ) ≤ exp (T/4) :=
    le_trans (by exact_mod_cast hraw) hp
  change ((sharedKey l u * z:ℕ):ℝ)*(↑(∏ i,t i:ℕ):ℝ) ≤ Δ i*Q
  rw [Nat.cast_mul,mul_right_comm,h4]
  apply (mul_le_mul hprod hz (by positivity) (exp_pos _).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hQ (by positivity))
  rw [mul_assoc,← exp_add,← exp_add]
  exact (exp_le_exp.mpr (by linarith : T/4+T/4 ≤ -s i+T)).trans
    (le_mul_of_one_le_left (exp_pos _).le (by norm_num))

def badRatio (K J : ℕ) (θ L : ℝ) := ((J+1:ℕ):ℝ)^(2*K)*100000*exp (-(L^(θ/10)/4))

theorem SpacingData.cost (hs : SpacingData θ L Z Δ ε) (hL : 0 < L) (J Q : ℕ) (i : Fin K) :
    (↑((J+1)^K*Z i:ℕ):ℝ)^2*(10*Δ i*Q)/ε i ≤ badRatio K J θ L * Q := by
  obtain ⟨s,h⟩ := hs.scales
  obtain ⟨h1,_,h3,h4,h5⟩ := h i
  have h0 : 0 ≤ s i := (show 0 ≤ L^(θ/10) by positivity).trans h1
  have he : (Z i:ℝ)^2 * Δ i / ε i ≤ 10000*exp (-(L^(θ/10)/4)) := by
    rw [h4,h5]
    apply (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 2) (by positivity))
      (by positivity)).trans
    rw [← exp_nat_mul, mul_left_comm,← exp_add,mul_div_assoc,← exp_sub]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    push_cast
    linarith
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ ((J+1:ℕ):ℝ)^(2*K)*10*Q by positivity)
  unfold badRatio
  push_cast at hh ⊢
  rw [Nat.mul_comm 2 K,pow_mul] at hh ⊢
  exact le_trans (le_of_eq (by ring)) (hh.trans_eq (by ring))

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K J P Q H U : ℕ} {m : MarkBox K} {θ E L T δ : ℝ}
    {Z : Fin K → ℕ} {Δ ε : Fin K → ℝ}

theorem exp_absorb {b c a : ℝ} (hb : 0 < b) (hc : 0 < c) (ha : 0 ≤ a) (he : 0 ≤ E)
    (D : ℝ) : ∀ᶠ L : ℝ in atTop, D * L^a * exp (-(c*L^b)) ≤ L^(-E) := by
  filter_upwards [eventually_exp_rpow_le_rpow_neg hb hc
    (by positivity : 0 ≤ a+E+1),eventually_ge_atTop D,eventually_gt_atTop (0:ℝ)]
      with L hh hD hL
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hD (by positivity)) hh
    (by positivity) (by positivity)).trans
  conv_lhs => lhs; lhs; rw [← rpow_one L]
  rw [← rpow_add hL,← rpow_add hL,show 1+a + -(a+E+1) = -E by ring]

theorem edge_error_bound {V : Fin K → ℝ} (ht : 0 < T) (hu : exp (δ*L) ≤ U)
    (hh : 2*(H:ℝ)+33 ≤ exp T) (hj : ((J+1:ℕ):ℝ)^K ≤ exp T)
    (hr : edgeRawMass J V ≤ exp T) (hp : ((P:ℝ)+1)^(K*(J+2)) ≤ exp (T/4))
    (hq : (Q:ℝ) ≤ 2*exp T) (hs : 5*T ≤ δ/2*L) :
    badEdgeGridError J V (edgeCodeCap K J P H) Q U ((P+1)^(K*(J+2))) ≤
      100*exp (-(δ/2*L)) := by
  have hu' : 0 < (U:ℝ) := (exp_pos _).trans_le hu
  have hp' : (↑((P+1)^(K*(J+2)):ℕ):ℝ) ≤ exp T := by
    rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    exact hp.trans (exp_le_exp.mpr (by linarith))
  have hpu := hp'.trans ((exp_le_exp.mpr (by linarith : T ≤ δ*L)).trans hu)
  have hc : (edgeCodeCap K J P H:ℝ) ≤ exp T * exp T * exp T := by
    unfold edgeCodeCap
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
    apply mul_le_mul (mul_le_mul hj hp' (by positivity) (by positivity)) _ (by positivity)
      (by positivity)
    push_cast
    exact hh
  have he : 48/(U:ℝ)+2*(↑((P+1)^(K*(J+2)):ℕ):ℝ)/(U:ℝ)^2 ≤ 50/(U:ℝ) := by
    field_simp
    linarith
  unfold badEdgeGridError
  apply (mul_le_mul (mul_le_mul (mul_le_mul hr hc (by positivity) (by positivity))
    hq (by positivity) (by positivity)) he (by positivity) (by positivity)).trans
  calc
    _ = 100*exp (5*T)/(U:ℝ) := by
      rw [show 5*T=T+T+T+T+T by ring,exp_add,exp_add,exp_add,exp_add]
      ring
    _ ≤ 100*exp (5*T)/exp (δ*L) := div_le_div_of_nonneg_left (by positivity) (exp_pos _) hu
    _ ≤ _ := by
      rw [mul_div_assoc,← exp_sub]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

theorem eventually_bad_ratio (hθ : 0 < θ) (he : 0 ≤ E) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, 4608 * ((2:ℝ)^K * badRatio K (marks θ L) θ L) ≤ L^(-E) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),exp_absorb (by positivity : 0 < θ/10)
    (by norm_num : (0:ℝ)<1/4) (by positivity : 0 ≤ θ/100 * (↑(2*K:ℕ):ℝ)) he
    (4608*2^K*2^(2*K)*100000)] with L hl hh
  have hp : 0 < L := by linarith
  have hs := (d6_slot_scale hl hθ.le).2
  unfold badRatio
  apply le_trans _ hh
  rw [rpow_mul hp.le,rpow_natCast,one_div,inv_mul_eq_div]
  have hm := pow_le_pow_left₀ (by positivity) hs (2*K)
  rw [mul_pow] at hm
  change _ ≤ _
  have hh' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 4608*(2:ℝ)^K*100000*exp (-(L^(θ/10)/4)) by positivity)
  unfold marks
  unfold d6SlotCount at hh'
  exact le_trans (le_of_eq (by ring)) (hh'.trans_eq (by ring))

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section

variable {K : ℕ} {C c E : ℝ}



set_option maxHeartbeats 1000000 in
theorem eventually_v1_grid_cap (hC : 0 ≤ C) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P : ℕ),
      0 < d → (m.H d:ℝ) ≤ exp (C*L^((21:ℝ)/100)) →
      ((P:ℝ)+1)^(K*(marks 1 L+2)) ≤ exp (L^((1:ℝ)/2)/4) →
      (m.v1Cap (marks 1 L) P:ℝ) ≤ 2*m.v1Width*gridSize 1 L := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    shrink_power (C := C) (show (21:ℝ)/100 < 1/2 by norm_num)
      (show (0:ℝ)<1/2 by norm_num)] with L hL hsh
  intro m d P hd hH hP
  let T := L^((1:ℝ)/2)
  have hLp : 0 < L := by linarith
  have hT : 0 ≤ T := by positivity
  have hB0 : (0:ℝ) < (m.B:ℝ) := by exact_mod_cast zero_lt_one.trans m.hB
  have hBH : (m.B:ℝ) ≤ m.H d := by
    have hh : 1 ≤ 2*d := by omega
    unfold H
    have hm : m.B ≤ 2*d*m.B := by
      simpa only [one_mul] using (Nat.mul_le_mul_right m.B hh)
    exact_mod_cast hm
  have hB : (m.B:ℝ) ≤ exp (T/2) := hBH.trans (hH.trans (exp_le_exp.mpr (by
    dsimp [T]
    linarith only [hsh])))
  have hB' : (m.B:ℝ)^((9:ℝ)/10) ≤ exp (T/2) := by
    apply le_trans _ hB
    exact rpow_le_self_of_one_le (by exact_mod_cast m.hB.le) (by norm_num)
  have hP' : ((P:ℝ)+1)^(K*marks 1 L) ≤ exp (T/4) := by
    apply le_trans _ hP
    exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) P]) (Nat.mul_le_mul_left _ (by omega))
  have hQ : exp T ≤ (gridSize 1 L:ℝ) := by
    exact (grid_size 1 L hLp).2.1
  have hh : (m.v1Cap (marks 1 L) P:ℝ) * (m.B:ℝ)^((7:ℝ)/10) ≤ gridSize 1 L := by
    unfold v1Cap
    push_cast
    calc
      _ ≤ (m.B:ℝ)^((1:ℝ)/5)*((P:ℝ)+1)^(K*marks 1 L)*(m.B:ℝ)^((7:ℝ)/10) := by
        gcongr
        unfold v1Level
        exact Nat.floor_le (by positivity)
      _ = (m.B:ℝ)^((9:ℝ)/10)*((P:ℝ)+1)^(K*marks 1 L) := by
        rw [mul_right_comm,← rpow_add hB0,show (1:ℝ)/5+7/10=9/10 by norm_num]
      _ ≤ exp (T/2)*exp (T/4) := mul_le_mul hB' hP' (by positivity) (by positivity)
      _ ≤ _ := by rw [← exp_add]; exact (exp_le_exp.mpr (by linarith)).trans hQ
  unfold v1Width
  rw [show (-(7:ℝ)/10)= -(7/10) by ring,rpow_neg hB0.le]
  have h := (le_div_iff₀ (show 0 < (m.B:ℝ)^((7:ℝ)/10) by positivity)).mpr hh
  rw [div_eq_mul_inv,mul_comm] at h
  nlinarith only [h, show 0 ≤ ((m.B:ℝ)^((7:ℝ)/10))⁻¹ * (gridSize 1 L:ℝ) by positivity]



set_option maxHeartbeats 1000000 in
theorem v1_band_dyadic_lower (m : MarkBox K) (hK : 0<K) {L : ℝ}
    (hscale : ∀ i p, p ∈ m.s i → exp (L^((1:ℝ)/10)) ≤ (p:ℝ))
    (hn : m.A.Nonempty) : exp (L^((1:ℝ)/10))/2 ≤ (m.B:ℝ) := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨hm,hr⟩ := m.hr a ha
  let i : Fin K := ⟨0,hK⟩
  have hi : m.r a i ≤ a := by
    conv_rhs => rw [← hr]
    exact single_le_prod (fun j _ => Nat.succ_le_of_lt (m.positive j _ (hm j))) (mem_univ _)
  have h := (hscale i _ (hm i)).trans (show (m.r a i:ℝ) ≤ (a:ℝ) by exact_mod_cast hi)
  have hb : (a:ℝ) ≤ 2*(m.B:ℝ) := by exact_mod_cast (m.hA a ha).2.le
  linarith

set_option maxHeartbeats 1000000 in
theorem eventually_v1_first_budget (hc : 0 < c) (he : 0 ≤ E) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (B : ℕ), exp (c*L^((1:ℝ)/10)) ≤ (B:ℝ) →
      32 ≤ B ∧
      4608*(20*(marks 1 L+1:ℝ)^K*(B:ℝ)^(-(1:ℝ)/2)) ≤ L^(-E) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    exp_absorb (E:=E) (show (0:ℝ)<1/10 by norm_num) (show 0<c/2 by positivity)
      (show (0:ℝ)≤(1/100)*(K:ℝ) by positivity) he (4608*20*2^K),
    (tendsto_rpow_atTop (show (0:ℝ)<1/10 by norm_num)).eventually_ge_atTop (log 32/c)]
    with L hL hpow h32
  intro B hB
  have hL0 : 0 < L := by linarith
  have hb : (32:ℝ) ≤ (B:ℝ) := ((log_le_iff_le_exp (by norm_num)).mp
    (by linarith only [(div_le_iff₀ hc).mp h32])).trans hB
  refine ⟨by exact_mod_cast hb,?_⟩
  have hm : (marks 1 L+1:ℝ) ≤ 2*L^((1:ℝ)/100) := by
    simpa only [marks,d6SlotCount,Nat.cast_add,Nat.cast_one,one_div] using
      (d6_slot_scale hL (show (0:ℝ)≤1 by norm_num)).2
  have hb' : (B:ℝ)^(-(1:ℝ)/2) ≤ exp (-(c/2*L^((1:ℝ)/10))) := by
    refine (rpow_le_rpow_of_nonpos (exp_pos _) hB (by norm_num)).trans_eq ?_
    rw [Real.rpow_def_of_pos (exp_pos _), Real.log_exp]
    congr 1
    ring
  apply le_trans _ hpow
  calc
    _ ≤ 4608*(20*(2*L^((1:ℝ)/100))^K*exp (-(c/2*L^((1:ℝ)/10)))) := by gcongr
    _ = _ := by
      rw [mul_pow,rpow_mul hL0.le,rpow_natCast]
      ring




end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K : ℕ} {C c E δ : ℝ}




theorem eventually_v1_actual_delete (hC : 0 ≤ C) (hc : 0 < c) (hδ : 0 < δ)
    (hE : 0 ≤ E) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P : ℕ) (α : ℝ) (a b ξ : ℕ → ℂ)
      (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
      0 < d → m.disjoint → (∀ i p, p ∈ m.s i → p ≤ P) →
      (P:ℝ) ≤ exp (L^((1:ℝ)/5)) →
      (m.H d:ℝ) ≤ exp (C*L^((21:ℝ)/100)) →
      exp (c*L^((1:ℝ)/10)) ≤ (m.B:ℝ) →
      exp (δ*L) ≤ (m.U d:ℝ) → m.U d ≤ (m.N+1)/2 →
      Law m μ V → (∏ i,(V i)⁻¹) ≤ exp C → SpacingData 1 L Z Δ ε →
      (∀ i, ‖ξ i‖ ≤ 1) →
      (∀ u ∈ m.complete (marks 1 L) d, ‖m.onStates (marks 1 L) d a b u‖ ≤ 4*L) →
      ‖m.fullPair (marks 1 L) d P V α a b ξ (m.complete (marks 1 L) d) -
        m.fullPair (marks 1 L) d P V α a b ξ
          (m.trimmed (marks 1 L) d (m.v1LocalGate μ Z Δ ε))‖ ≤ m.volume d * L^(-E) := by
  have hE' : 0 ≤ E+3 := by linarith
  filter_upwards [eventually_edge_sizes (θ:=1) (by norm_num) hC K,
    eventually_v1_grid_cap hC K, eventually_bad_ratio (θ:=1) (by norm_num) hE' K,
    eventually_v1_first_budget hc hE' K,
    exp_absorb (by norm_num : (0:ℝ)<1) (by positivity : 0<δ/2)
      (by norm_num : (0:ℝ)≤0) hE' 100,
    shrink_power (C := 5) (show (1:ℝ)/2 < 1 by norm_num) (show 0 < δ/2 by positivity),
    (tendsto_rpow_atTop (show (0:ℝ)<1/10 by norm_num)).eventually_ge_atTop (log 40000),
    eventually_ge_atTop (1536:ℝ)] with L hs hcap hsecond hfirst herr hsmall hs' hL
  intro m d P α a b ξ μ V Z Δ ε hd hdis hBand hP hH hB hU hUV hLaw hTotal hSpace hξ hF
  let J := marks 1 L
  let Q := gridSize 1 L
  have hLp : 0 < L := by linarith
  obtain ⟨hq,hq',hq''⟩ := grid_size 1 L hLp
  obtain ⟨hh,hh',hj,hr,hp',ht'⟩ := hs P (m.H d) V hP (by simpa only [mul_one] using hH)
    hLaw.positive hTotal
  have hCapa := hcap m d P hd hH hp'
  obtain ⟨s,hsc⟩ := hSpace.scales
  have hΔ (i) : 0 < Δ i := by rw [(hsc i).2.2.2.1]; positivity
  have hε (i) : 0 < ε i := by rw [(hsc i).2.2.2.2]; positivity
  have hΔ' (i) : Δ i ≤ 1/4 := by
    rw [(hsc i).2.2.2.1,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    have he : (40000:ℝ) ≤ exp (s i) :=
      (log_le_iff_le_exp (by norm_num)).mp (hs'.trans (hsc i).1)
    linarith
  have hr' : 0 ≤ badRatio K J 1 L := by unfold badRatio; positivity
  obtain ⟨h32,hfirst'⟩ := hfirst m.B hB
  have hPair := m.v1LocalGate_pair_bound (J := J) hd hq hBand hh hUV hdis h32 hCapa
    μ V hLaw Z Δ ε hΔ hΔ' hε (hSpace.key_cap hBand hLp ht' hq' hp')
    (mul_nonneg hr' (Nat.cast_nonneg Q)) (hSpace.cost hLp J Q) α a b ξ
    (by norm_num : (0:ℝ)≤1) (by linarith : 0≤4*L) (fun i _ => hξ i) hF
  rw [rpow_one] at hsmall
  rw [rpow_one,rpow_zero,mul_one] at herr
  have hErr := (edge_error_bound (by positivity) hU hh' hj hr hp' hq'' hsmall).trans herr
  have hz : (0:ℝ) < Q := Nat.cast_pos.mpr hq
  have hSec : 4608*((2:ℝ)^K*(badRatio K J 1 L*Q)/Q) ≤ L^(-(E+3)) := by
    rw [← mul_assoc,mul_div_cancel_right₀ _ hz.ne']
    exact hsecond
  have hCut : 4608*(20*(J+1:ℝ)^K*(m.B:ℝ)^(-(1:ℝ)/2)+
      (2:ℝ)^K*(badRatio K J 1 L*Q)/Q) ≤ 2*L^(-(E+3)) := by
    dsimp only [J] at *
    linarith only [hSec,hfirst']
  apply hPair.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hCut hErr) (by positivity)).trans
  change m.volume d * _ * _ ≤ _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold volume; positivity)
  calc
    _ = 1536*L^2*L^(-(E+3)) := by ring
    _ ≤ L*L^2*L^(-(E+3)) := by gcongr
    _ = _ := by
      rw [← pow_succ',← rpow_natCast,← rpow_add hLp]
      push_cast
      ring_nf


end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre
open Finset Filter
open scoped BigOperators Classical
noncomputable section
def rawCoeff (t : ℝ) (a b : ℕ → ℂ) (p : ℕ × ℕ) (_d : ℕ) : ℂ :=
  a p.1 * b p.2 * addPhase (t * ((p.1*p.2 : ℕ) : ℝ))
def rawPiece (κ : ℝ) (x Y M N : ℕ) (I T A : Finset ℕ) (η t : ℝ)
    (a b : ℕ → ℂ) : ℂ :=
  ∑ p ∈ activeRect κ x M N, ∑ d ∈ A.filter (fun d => d ∣ p.1*p.2 - 1),
    markGamma (localBands κ x) I T Y η ((p.1*p.2-1)/d) * rawCoeff t a b p d

def OrderedDeep (η A : ℝ) (K : ℕ) :=
  ∀ N : ℕ, K ≤ N → ∀ T ∈ (range N).powersetCard K,
    ∀ᶠ x : ℕ in atTop, ∀ Y : ℕ, x ≤ Y → ∀ t : ℝ, DeepZone A Y x t → ∀ M L : ℕ,
    typeIIOffDiagonalBox (vaughanCut x) x (Real.exp ((Real.log (x:ℝ)) ^ (77/100:ℝ))) M L →
    M ≤ L → ∀ a b : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
    ‖rawPiece (1/200) x Y M L (range N) T (markingProducts (localBands (1/200) x) T) η t a b‖ ≤
      (x:ℝ) * (1+|CI Y η|) * (Real.log (x:ℝ)) ^ (-(20:ℝ))
end
end SmoothPred.TransitionMarkFibre

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K : ℕ} {m : MarkBox K} {θ E v C δ : ℝ}

theorem eventually_actual_delete (hθ : 0 < θ) (ht : θ < 1) (hc : 0 ≤ C) (hd : 0 < δ)
    (he : 0 ≤ E) (K : ℕ) (A v : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P : ℕ) (α : ℝ) (a b ξ : ℕ → ℂ)
      (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
      m.BandData θ L C v P μ V Z Δ ε → m.GraphData θ L C δ A d → SpacingData θ L Z Δ ε →
      (∀ i, ‖a i‖ = 1) → (∀ i, ‖b i‖ = 1) → (∀ i, ‖ξ i‖ ≤ 1) →
      ‖m.fullPair (marks θ L) d P V α a b ξ (m.complete (marks θ L) d) -
        m.fullPair (marks θ L) d P V α a b ξ
          (m.trimmed (marks θ L) d (m.spacingGate μ Z Δ ε))‖ ≤ m.volume d * L^(-E) := by
  have he' : 0 ≤ E+3 := by linarith
  filter_upwards [eventually_edge_sizes hθ hc K, eventually_bad_ratio hθ he' K,
    exp_absorb (by norm_num : (0:ℝ)<1) (by positivity : 0<δ/2)
      (by norm_num : (0:ℝ) ≤ 0) he' 100,
    shrink_power (C := 5) (show θ/2 < 1 by linarith) (show 0 < δ/2 by positivity),
    (tendsto_rpow_atTop (show 0 < θ/10 by positivity)).eventually_ge_atTop (log 40000),
    eventually_ge_atTop (1024:ℝ)] with L hs hmain herr hsmall hs' hL
  intro m d P α a b ξ μ V Z Δ ε hB hG hD ha hb hξ
  let J := marks θ L
  let Q := gridSize θ L
  have hp : 0 < L := by linarith
  obtain ⟨hq,hq',hq''⟩ := grid_size θ L hp
  obtain ⟨hh,hh',hj,hr,hp',ht'⟩ := hs P (m.H d) V hB.sharp hG.step hB.law.positive hB.total
  have huv : m.U d ≤ (m.N+1)/2 := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_exp (by positivity))).trans
      (hG.gap.trans m.height_round.2)
  obtain ⟨s,hsc⟩ := hD.scales
  have hΔ (i) : 0 < Δ i := by rw [(hsc i).2.2.2.1]; positivity
  have hε (i) : 0 < ε i := by rw [(hsc i).2.2.2.2]; positivity
  have hΔ' (i) : Δ i ≤ 1/4 := by
    rw [(hsc i).2.2.2.1,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    have he : (40000:ℝ) ≤ exp (s i) :=
      (log_le_iff_le_exp (by norm_num)).mp (hs'.trans (hsc i).1)
    linarith
  have hr' : 0 ≤ badRatio K J θ L := by unfold badRatio; positivity
  have hF := log_height_bound (by linarith : 1 ≤ L) hG.small
  have hh₁ := m.finite_spacing_pair_bound (J := J) hG.pos hq hB.bound hh huv hB.disj
    μ V hB.law Z Δ ε hΔ hΔ' hε (hD.key_cap hB.bound hp ht' hq' hp')
    (mul_nonneg hr' (Nat.cast_nonneg Q)) (hD.cost hp J Q) α a b ξ
    (by norm_num : (0:ℝ) ≤ 1) (by linarith : 0 ≤ 4*L) (fun i _ => hξ i)
    (fun u _ => (m.endpoint_bound a b ha hb u.1).trans hF)
  rw [rpow_one] at hsmall
  rw [rpow_one,rpow_zero,mul_one] at herr
  have hE := (edge_error_bound (by positivity) hG.broad hh' hj hr hp' hq'' hsmall).trans herr
  have hz : (0:ℝ) < Q := Nat.cast_pos.mpr hq
  have hM : 4608*((2:ℝ)^K*(badRatio K J θ L*Q)/Q) ≤ L^(-(E+3)) := by
    rw [← mul_assoc, mul_div_cancel_right₀ _ hz.ne']
    exact hmain
  apply hh₁.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hM hE) (by positivity)).trans
  change m.volume d * _ * _ ≤ _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold volume; positivity)
  calc
    _ = 1024*L^2*L^(-(E+3)) := by ring
    _ ≤ L*L^2*L^(-(E+3)) := by gcongr
    _ = _ := by
      rw [← pow_succ',← rpow_natCast,← rpow_add hp]
      push_cast
      ring_nf

end
end SmoothPred.TransitionMarkFibre.MarkBox

end
