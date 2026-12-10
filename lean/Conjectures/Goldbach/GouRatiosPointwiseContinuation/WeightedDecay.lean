import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.KernelUniform
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ExpEnvelope
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MellinUniform
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Delta
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.LogDerivative
open scoped Topology Classical
open Complex Real Set
open GouMainAnalytic GouMainParity GouDoubleMellin GouReflectedKernel GouLogDerivative
namespace GouWeightedDecay
noncomputable section

def sumX (q:ℕ) (s t:ℂ) : ℂ := X q 0 s*X q 0 t+X q 1 s*X q 1 t
def deltaMain (q:ℕ) [NeZero q] (s t:ℂ) : ℂ :=
  ((Me q 0:ℂ)-(Me q 1:ℂ))/2*sumX q s t*kernel q s t

theorem X_products : ∃C:ℝ,0<C ∧ ∀q:ℕ,0<q → ∀s t:ℂ,
    1/2 ≤ s.re → s.re ≤ 3/4 → 1/2 ≤ t.re → t.re ≤ 3/4 →
    ‖sumX q s t‖ ≤ C*(1+|s.im|)^2*(1+|t.im|)^2 ∧
    ∀[NeZero q],‖signedH q s t‖ ≤ C*(q:ℝ)*(1+|s.im|)^2*(1+|t.im|)^2 := by
  obtain ⟨K0,hK0,h0⟩:=GouKernelUniform.X_bound 0 (by norm_num)
  obtain ⟨K1,hK1,h1⟩:=GouKernelUniform.X_bound 1 (by norm_num)
  refine ⟨K0^2+K1^2,by positivity,?_⟩
  intro q hq s t hs0 hs1 ht0 ht1
  have hb0:‖X q 0 s*X q 0 t‖ ≤ K0^2*(1+|s.im|)^2*(1+|t.im|)^2:=by
    rw [norm_mul]
    calc
      _ ≤ (K0*(1+|s.im|)^2)*(K0*(1+|t.im|)^2) := mul_le_mul (h0 q hq s hs0 hs1) (h0 q hq t ht0 ht1) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hb1:‖X q 1 s*X q 1 t‖ ≤ K1^2*(1+|s.im|)^2*(1+|t.im|)^2:=by
    rw [norm_mul]
    calc
      _ ≤ (K1*(1+|s.im|)^2)*(K1*(1+|t.im|)^2) := mul_le_mul (h1 q hq s hs0 hs1) (h1 q hq t ht0 ht1) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  constructor
  · exact (norm_add_le _ _).trans ((add_le_add hb0 hb1).trans_eq (by ring))
  · intro _
    have hm (e:ℕ):(Me q e:ℝ) ≤ q:=by
      exact_mod_cast (Finset.card_filter_le _ _).trans (GouRatioBounds.prim_card_le q)
    unfold signedH
    rw [mul_assoc,mul_assoc]
    apply (norm_sub_le _ _).trans
    rw [norm_mul (Me q 0:ℂ) (X q 0 s*X q 0 t),norm_mul (Me q 1:ℂ) (X q 1 s*X q 1 t),Complex.norm_natCast,Complex.norm_natCast]
    calc
      _ ≤ (q:ℝ)*(K0^2*(1+|s.im|)^2*(1+|t.im|)^2)+(q:ℝ)*(K1^2*(1+|s.im|)^2*(1+|t.im|)^2) := by gcongr; exact_mod_cast hm 0; exact_mod_cast hm 1
      _ = _ := by ring

theorem height_product (s t:ℂ) : 1+|s.im+t.im| ≤ (1+|s.im|)*(1+|t.im|) := by
  nlinarith [abs_add_le s.im t.im,mul_nonneg (abs_nonneg s.im) (abs_nonneg t.im)]

theorem weighted_delta_bound {η ε:ℝ} (hη:0<η) (hη1:η ≤ 1/16) (hε:0<ε) :
    ∃C:ℝ,0<C ∧ ∀(q:ℕ) [NeZero q],∀s t:ℂ,s.re=1/2+η → t.re=1/2+η →
      ‖doubleMellin s t*deltaMain q s t‖ ≤ C*(q:ℝ)^ε*Real.exp (-(|s.im|+|t.im|)) := by
  obtain ⟨A,hA,hM⟩:=GouMellinUniform.doubleMellin_decay
  obtain ⟨B,hB,hX⟩:=X_products
  obtain ⟨C,hC,hK⟩:=GouKernelUniform.kernel_bound hη hη1 hε
  obtain ⟨J,hJ,hD⟩:=GouExpEnvelope.pair_decay 6 (c:=Real.pi/3) (b:=1) (by linarith [Real.pi_gt_three])
  refine ⟨A*B*C*J,by positivity,?_⟩
  intro q _ s t hs ht
  have hq:=NeZero.pos q
  have hd:‖((Me q 0:ℂ)-(Me q 1:ℂ))/2‖ ≤ 1:=by
    rw [norm_div]
    norm_num only [Complex.norm_ofNat]
    linarith [GouDelta.parity_bound q]
  have hx:‖sumX q s t‖ ≤ B*(1+|s.im|)^2*(1+|t.im|)^2:=
    (hX q hq s t (by linarith) (by linarith) (by linarith) (by linarith)).1
  have hk:‖kernel q s t‖ ≤ C*(q:ℝ)^ε*((1+|s.im|)*(1+|t.im|))^3:=
    (hK q hq s t hs ht).trans (by gcongr; exact height_product s t)
  rw [deltaMain,norm_mul,norm_mul,norm_mul]
  calc
    _ ≤ (A*(1+|s.im|)*(1+|t.im|)*Real.exp (-(Real.pi/3)*(|s.im|+|t.im|)))*
      (1*(B*(1+|s.im|)^2*(1+|t.im|)^2)*(C*(q:ℝ)^ε*((1+|s.im|)*(1+|t.im|))^3)) := by
        gcongr
        exact hM s t (by linarith) (by linarith) (by linarith) (by linarith)
    _ = (A*B*C)*(q:ℝ)^ε*((1+|s.im|)^6*(1+|t.im|)^6*Real.exp (-(Real.pi/3)*(|s.im|+|t.im|))) := by ring
    _ ≤ (A*B*C)*(q:ℝ)^ε*(J*Real.exp (-(|s.im|+|t.im|))) := by
      exact mul_le_mul_of_nonneg_left (by simpa only [neg_one_mul] using hD s.im t.im) (by positivity)
    _ = _ := by ring


theorem weighted_signed_bound {η ε:ℝ} (hη:0<η) (hη1:η ≤ 1/16) (hε:0<ε) :
    ∃C:ℝ,0<C ∧ ∀(q:ℕ) [NeZero q],∀s t:ℂ,s.re=1/2+η → t.re=1/2+η →
      ‖doubleMellin s t*(signedH q s t*kernel q s t)‖ ≤ C*(q:ℝ)^(1+ε)*Real.exp (-(|s.im|+|t.im|)) := by
  obtain ⟨A,hA,hM⟩:=GouMellinUniform.doubleMellin_decay
  obtain ⟨B,hB,hX⟩:=X_products
  obtain ⟨C,hC,hK⟩:=GouKernelUniform.kernel_bound hη hη1 hε
  obtain ⟨J,hJ,hD⟩:=GouExpEnvelope.pair_decay 6 (c:=Real.pi/3) (b:=1) (by linarith [Real.pi_gt_three])
  refine ⟨A*B*C*J,by positivity,?_⟩
  intro q _ s t hs ht
  have hq:=NeZero.pos q
  have hx:‖signedH q s t‖ ≤ B*(q:ℝ)*(1+|s.im|)^2*(1+|t.im|)^2:=
    (hX q hq s t (by linarith) (by linarith) (by linarith) (by linarith)).2
  have hk:‖kernel q s t‖ ≤ C*(q:ℝ)^ε*((1+|s.im|)*(1+|t.im|))^3:=
    (hK q hq s t hs ht).trans (by gcongr; exact height_product s t)
  rw [norm_mul,norm_mul]
  calc
    _ ≤ (A*(1+|s.im|)*(1+|t.im|)*Real.exp (-(Real.pi/3)*(|s.im|+|t.im|)))*
      ((B*(q:ℝ)*(1+|s.im|)^2*(1+|t.im|)^2)*(C*(q:ℝ)^ε*((1+|s.im|)*(1+|t.im|))^3)) := by
        gcongr
        exact hM s t (by linarith) (by linarith) (by linarith) (by linarith)
    _ = (A*B*C)*((q:ℝ)*(q:ℝ)^ε)*((1+|s.im|)^6*(1+|t.im|)^6*Real.exp (-(Real.pi/3)*(|s.im|+|t.im|))) := by ring
    _ ≤ (A*B*C)*((q:ℝ)*(q:ℝ)^ε)*(J*Real.exp (-(|s.im|+|t.im|))) :=
      mul_le_mul_of_nonneg_left (by simpa only [neg_one_mul] using hD s.im t.im) (by positivity)
    _ = _ := by rw [Real.rpow_add (by positivity : 0<(q:ℝ)),Real.rpow_one]; ring

theorem log_sum_bound (hGRH:GouRatioBounds.GRH) {η:ℝ} (hη:0<η) (hη1:η ≤ 1/16) :
    ∃C:ℝ,0<C ∧ ∀(q:ℕ) [NeZero q],∀s t:ℂ,s.re=1/2+η → t.re=1/2+η →
      ‖logRatioSum q s t‖ ≤ C*(q:ℝ)^3*(1+|s.im|)*(1+|t.im|) := by
  let C:=GouLogDerivBound.ldC η
  have hC:0<C:=GouLogDerivBound.ldC_pos hη
  refine ⟨4*C^2,by positivity,?_⟩
  intro q _ s t hs ht
  have hld (χ:DirichletCharacter ℂ q) (hp:χ.IsPrimitive) (w:ℂ) (hw:w.re=1/2+η):
      ‖deriv χ.LFunction w/χ.LFunction w‖ ≤ 2*C*(q:ℝ)*(1+|w.im|):=by
    have hn:1/4 ≤ ‖w-1‖:=by
      have hh:=Complex.abs_re_le_norm (w-1)
      rw [Complex.sub_re,Complex.one_re,hw,abs_of_neg (by linarith)] at hh
      linarith
    have hh:=GouLogDerivBound.logDeriv_strip χ hp (hGRH q χ) hη (by rw [hw]) (by linarith) hn
    have hl:Real.log ((q:ℝ)*(2+|w.im|)) ≤ 2*(q:ℝ)*(1+|w.im|):=by
      have hp:0<(q:ℝ):=by exact_mod_cast NeZero.pos q
      have hg:=Real.log_le_sub_one_of_pos (show 0<(q:ℝ)*(2+|w.im|) by positivity)
      nlinarith [mul_nonneg hp.le (abs_nonneg w.im)]
    exact hh.trans ((mul_le_mul_of_nonneg_left hl hC.le).trans_eq (by ring))
  unfold logRatioSum
  calc
    _ ≤ ∑χ∈GouParityRecovery.prim q,4*C^2*(q:ℝ)^2*(1+|s.im|)*(1+|t.im|) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro χ hχ
      have hp:χ.IsPrimitive:=(Finset.mem_filter.mp hχ).2
      rw [norm_mul,norm_mul]
      calc
        _ ≤ (2*C*(q:ℝ)*(1+|s.im|))*(2*C*(q:ℝ)*(1+|t.im|)) :=
          mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hld χ hp s hs))
            (hld χ⁻¹ hp.inv t ht) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    _ ≤ (q:ℝ)*(4*C^2*(q:ℝ)^2*(1+|s.im|)*(1+|t.im|)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast GouRatioBounds.prim_card_le q
    _ = _ := by ring

theorem weighted_actual_bound (hGRH:GouRatioBounds.GRH) {η:ℝ} (hη:0<η) (hη1:η ≤ 1/16) :
    ∃C:ℝ,0<C ∧ ∀(q:ℕ) [NeZero q],∀s t:ℂ,s.re=1/2+η → t.re=1/2+η →
      ‖doubleMellin s t*logRatioSum q s t‖ ≤ C*(q:ℝ)^3*Real.exp (-(|s.im|+|t.im|)) := by
  obtain ⟨A,hA,hM⟩:=GouMellinUniform.doubleMellin_decay
  obtain ⟨B,hB,hL⟩:=log_sum_bound hGRH hη hη1
  obtain ⟨J,hJ,hD⟩:=GouExpEnvelope.pair_decay 2 (c:=Real.pi/3) (b:=1) (by linarith [Real.pi_gt_three])
  refine ⟨A*B*J,by positivity,?_⟩
  intro q _ s t hs ht
  rw [norm_mul]
  calc
    _ ≤ (A*(1+|s.im|)*(1+|t.im|)*Real.exp (-(Real.pi/3)*(|s.im|+|t.im|)))*
      (B*(q:ℝ)^3*(1+|s.im|)*(1+|t.im|)) := by
        apply mul_le_mul (hM s t (by linarith) (by linarith) (by linarith) (by linarith)) (hL q s t hs ht) (norm_nonneg _) (by positivity)
    _ = (A*B)*(q:ℝ)^3*((1+|s.im|)^2*(1+|t.im|)^2*Real.exp (-(Real.pi/3)*(|s.im|+|t.im|))) := by ring
    _ ≤ (A*B)*(q:ℝ)^3*(J*Real.exp (-(|s.im|+|t.im|))) :=
      mul_le_mul_of_nonneg_left (by simpa only [neg_one_mul] using hD s.im t.im) (by positivity)
    _ = _ := by ring

end
end GouWeightedDecay
