import Mathlib
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle055

section
namespace SmoothPred.M2BetaBridge

open scoped BigOperators Matrix.Norms.L2Operator
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.V2.Intrinsic
  SmoothPred.V2.PhaseBV SmoothPred.M2DetTailNorm

noncomputable section

def F (ρ : ℝ) (x : Point) : ℝ := shearTau (x.1 : ℝ) (x.2 : ℝ) ρ

def edgeError (β D b a ρ : ℝ) (x y : Point) : ℝ :=
  β*(F ρ x*(y.2 : ℝ)/(D*b) - F ρ y*(x.2 : ℝ)/(D*a))

def edgeMain (β D Y U V s t ρ b a : ℝ) (x y : Point) : ℝ :=
  (β*(U*s)*(V*t)/(D*Y)) * F ρ x * F ρ y * ((b/Y)⁻¹-(a/Y)⁻¹)

theorem actual_realplaced_prod {U V s t ρ : ℝ} (hU : U ≠ 0) (hV : V ≠ 0) (hs : s ≠ 0)
    (x y : Point) :
    (realPlaced U V s t ρ x).1*(realPlaced U V s t ρ y).2 =
      (U*s)*(V*t)*F ρ x*F ρ y + F ρ x*(y.2 : ℝ) := by
  unfold realPlaced
  change placed U V s t ρ ((x.1 : ℝ),(x.2 : ℝ)) 0 *
    placed U V s t ρ ((y.1 : ℝ),(y.2 : ℝ)) 1 = _
  rw [placed_root_product hV,rootProduct_cancel hs]
  unfold F
  field_simp [hU,hV]



theorem actual_beta_phase_eq {K J : ℕ} (op : SlotOp (Fin K) J ℕ)
    (β Y U V s t ρ : ℝ) (hU : U ≠ 0) (hV : V ≠ 0) (hs : s ≠ 0) (hY : Y ≠ 0)
    (hD : 0 < op.sharedProd) (hb : 0 < op.oldProd) (ha : 0 < op.newProd) (x y : Point) :
    op.phaseArg (realPlaced U V s t ρ x) (realPlaced U V s t ρ y) β =
    edgeMain β op.sharedProd Y U V s t ρ op.oldProd op.newProd x y +
      edgeError β op.sharedProd op.oldProd op.newProd ρ x y := by
  have hD0 : (op.sharedProd : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hb0 : (op.oldProd : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have ha0 : (op.newProd : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  unfold SlotOp.phaseArg
  rw [actual_realplaced_prod hU hV hs,actual_realplaced_prod hU hV hs,
    op.srcProd_eq,op.dstProd_eq,Nat.cast_mul,Nat.cast_mul]
  unfold edgeMain edgeError
  rw [inv_div,inv_div]
  field_simp [hD0,hb0,ha0,hY]
  ring

private theorem div_edge_coord_bound {a b D Y N C r : ℝ} (hD : 0<D) (hY : 0<Y) (hr : 0 < r)
    (hC : 0≤C) (hN : 0≤N) (ha : |a|≤ C) (hb : |b|≤ N*D*Y)
    {p : ℝ} (hp : r*Y ≤ p) :
    |a*b/(D*p)| ≤ C*N/r := by
  have hp0 : 0<p := (mul_pos hr hY).trans_le hp
  have hDp : 0<D*p := mul_pos hD hp0
  rw [abs_div,abs_mul,abs_of_pos hDp]
  refine (div_le_div_of_nonneg_right (mul_le_mul ha hb (abs_nonneg _) hC) hDp.le).trans ?_
  have hdY : 0<D*(r*Y) := mul_pos hD (mul_pos hr hY)
  calc
    _ ≤ C*(N*D*Y)/(D*(r*Y)) :=
      div_le_div_of_nonneg_left (by positivity) hdY (mul_le_mul_of_nonneg_left hp hD.le)
    _ = _ := by field_simp [hD.ne',hr.ne',hY.ne']



theorem edgeError_bound {β D b a ρ Y N C r : ℝ} (x y : Point)
    (hD : 0<D) (hY : 0<Y) (hr : 0 < r) (hC : 0≤C) (hN : 0≤N)
    (hF₁ : |F ρ x| ≤ C) (hF₂ : |F ρ y| ≤ C)
    (hx : |(x.2 : ℝ)| ≤ N*D*Y) (hy : |(y.2 : ℝ)| ≤ N*D*Y)
    (hb : r*Y ≤ b) (ha : r*Y ≤ a) :
    |edgeError β D b a ρ x y| ≤ 2*(C/r)* |β| *N := by
  have h₁ := div_edge_coord_bound hD hY hr hC hN hF₁ hy hb
  have h₂ := div_edge_coord_bound hD hY hr hC hN hF₂ hx ha
  have hsub := abs_sub_le (F ρ x * (y.2 : ℝ)/(D*b)) (0 : ℝ) (F ρ y * (x.2 : ℝ)/(D*a))
  simp only [sub_zero,zero_sub,abs_neg] at hsub
  unfold edgeError
  rw [abs_mul]
  calc
    _ ≤ |β| * (|F ρ x * (y.2 : ℝ)/(D*b)|+|F ρ y * (x.2 : ℝ)/(D*a)|) :=
      mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
    _ ≤ |β| * (C*N/r+C*N/r) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (abs_nonneg _)
    _ = _ := by ring

theorem e_lipschitz (x y : ℝ) : ‖SmoothPred.D5.e x-SmoothPred.D5.e y‖ ≤
    (2*Real.pi)*|x-y| := by
  have hfactor :
      SmoothPred.D5.e x-SmoothPred.D5.e y =
        (SmoothPred.D5.e (x-y)-1)*SmoothPred.D5.e y := by
    rw [sub_mul,one_mul,← SmoothPred.D5.e_add,sub_add_cancel]
  rw [hfactor,norm_mul,SmoothPred.D5.e_norm,mul_one]
  unfold SmoothPred.D5.e
  have hm : ‖Complex.exp (Complex.I * ((2*Real.pi*(x-y) : ℝ) : ℂ)) - 1‖ ≤
      ‖2*Real.pi*(x-y)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
  exact hm.trans_eq (by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2*Real.pi)])

def phaseKernel {X : Type*} (K : Matrix X X ℂ) (φ : X → X → ℝ) : Matrix X X ℂ :=
  fun i j => K i j * SmoothPred.D5.e (φ i j)



theorem phase_perturbation {X : Type*} [Fintype X] [DecidableEq X]
    (K : Matrix X X ℂ) (φ ψ : X → X → ℝ) (M E : ℝ)
    (hM : 0≤M) (hE : 0≤E)
    (hrow : ∀ i, ∑ j, ‖K i j‖ ≤ M) (hcol : ∀ j, ∑ i, ‖K i j‖ ≤ M)
    (hφ : ∀ i j, K i j ≠ 0 → |φ i j-ψ i j| ≤ E) :
    ‖phaseKernel K φ - phaseKernel K ψ‖ ≤
      (2*Real.pi)*E*M := by
  let D := (2*Real.pi)*E
  have hD : 0≤D := by unfold D; positivity
  have hDM : 0≤D*M := mul_nonneg hD hM
  let A : Matrix X X ℂ := phaseKernel K φ - phaseKernel K ψ
  have hp (i j : X) : ‖A i j‖ ≤ D*‖K i j‖ := by
    change ‖K i j*SmoothPred.D5.e (φ i j)-K i j*SmoothPred.D5.e (ψ i j)‖ ≤ _
    by_cases hk : K i j = 0
    · simp [hk]
    · rw [← mul_sub,norm_mul,mul_comm D]
      exact mul_le_mul_of_nonneg_left
        ((e_lipschitz _ _).trans (mul_le_mul_of_nonneg_left (hφ i j hk) (by positivity)))
        (norm_nonneg _)
  change ‖A‖ ≤ D*M
  rw [← Real.sqrt_sq hDM,pow_two]
  refine schur_asymmetric A (D*M) (D*M) hDM hDM ?_ ?_
  · intro i
    calc
      _ ≤ ∑ j, D*‖K i j‖ := Finset.sum_le_sum (fun j _ => hp i j)
      _ = D*(∑ j, ‖K i j‖) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrow i) hD
  · intro j
    calc
      _ ≤ ∑ i, D*‖K i j‖ := Finset.sum_le_sum (fun i _ => hp i j)
      _ = D*(∑ i, ‖K i j‖) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcol j) hD




theorem actual_beta_operator_error {X : Type*} [Fintype X] [DecidableEq X] {K J : ℕ}
    (A : Matrix X X ℂ) (op : X → X → SlotOp (Fin K) J ℕ)
    (x y : X → Point) (β Y U V s t ρ C N r M : ℝ)
    (hU : U ≠ 0) (hV : V ≠ 0) (hs : s ≠ 0) (hY : 0<Y)
    (hr : 0 < r) (hC : 0≤C) (hN : 0≤N) (hM : 0≤M)
    (hrow : ∀ i, ∑ j, ‖A i j‖ ≤ M) (hcol : ∀ j, ∑ i, ‖A i j‖ ≤ M)
    (hbox : ∀ i j, A i j ≠ 0 →
      0 < (op i j).sharedProd ∧ 0 < (op i j).oldProd ∧ 0 < (op i j).newProd ∧
      |F ρ (x i)| ≤ C ∧ |F ρ (y j)| ≤ C ∧
      |((x i).2 : ℝ)| ≤ N*((op i j).sharedProd : ℝ)*Y ∧
      |((y j).2 : ℝ)| ≤ N*((op i j).sharedProd : ℝ)*Y ∧
      r*Y ≤ (op i j).oldProd ∧ r*Y ≤ (op i j).newProd) :
    ‖phaseKernel A (fun i j => (op i j).phaseArg
      (realPlaced U V s t ρ (x i)) (realPlaced U V s t ρ (y j)) β) -
      phaseKernel A (fun i j => edgeMain β (op i j).sharedProd Y U V s t ρ
        (op i j).oldProd (op i j).newProd (x i) (y j))‖ ≤
      (2*Real.pi)*(2*(C/r)* |β| * N)*M := by
  apply phase_perturbation _ _ _ _ _ hM (by positivity) hrow hcol
  intro i j ha
  obtain ⟨hD,hb,ha',hx,hy,hx₂,hy₂,hb',ha''⟩ := hbox i j ha
  rw [actual_beta_phase_eq (op i j) β Y U V s t ρ hU hV hs hY.ne' hD hb ha',add_sub_cancel_left]
  exact edgeError_bound (x i) (y j) (by exact_mod_cast hD) hY hr hC hN hx hy hx₂ hy₂ hb' ha''





end
end SmoothPred.M2BetaBridge

end


section
open Finset Real
open scoped BigOperators Classical Matrix
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.V2.Intrinsic SmoothPred.V4.Register SmoothPred.V5
open SmoothPred.V2.Count SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K J q : ℕ}

def normalizedTagDiag (B : ℝ) (ν : Fin K → ℝ) (l : Fin K → ℕ) : ℝ :=
  sqrt B * sqrt (∏ i, (ν i)⁻¹) * Repeat.tagRoot l

theorem tagRoot_le_inv_sqrt_product (l : Fin K → ℕ) (hl : ∀ i, 0<l i) :
    Repeat.tagRoot l ≤ (sqrt (tagProductNat l:ℝ))⁻¹ := by
  unfold Repeat.tagRoot invSqrtP tagProductNat
  push_cast
  rw [sqrt_prod _ (fun i _ => Nat.cast_nonneg _),Finset.prod_inv_distrib]
  refine inv_anti₀ (Finset.prod_pos (fun i _ => sqrt_pos.mpr (Nat.cast_pos.mpr (hl i)))) ?_
  exact prod_le_prod₀ (fun _ _ => sqrt_nonneg _) (fun i _ =>
    sqrt_le_sqrt (by linarith))

theorem normalizedTagDiag_bound {B : ℝ} (hB : 0<B)
    (ν : Fin K → ℝ) (hν : ∀ i, 0<ν i)
    (l : Fin K → ℕ) (hl : ∀ i, 0<l i) (hBl : B≤tagProductNat l) :
    0 ≤ normalizedTagDiag B ν l ∧
      normalizedTagDiag B ν l ≤ sqrt (∏ i, (ν i)⁻¹) := by
  have hν₀ : 0 ≤ ∏ i, (ν i)⁻¹ := prod_nonneg fun i _ => inv_nonneg.mpr (hν i).le
  have hS : 0 < sqrt (tagProductNat l:ℝ) := sqrt_pos.mpr (hB.trans_le hBl)
  have hx : sqrt B*(sqrt (tagProductNat l:ℝ))⁻¹ ≤ 1 := by
    rw [←div_eq_mul_inv]
    exact (div_le_one hS).mpr (sqrt_le_sqrt hBl)
  have ht := (mul_le_mul_of_nonneg_left (tagRoot_le_inv_sqrt_product l hl) (sqrt_nonneg B)).trans hx
  refine ⟨by unfold normalizedTagDiag; exact mul_nonneg (by positivity) (Repeat.tagRoot_pos _).le,?_⟩
  unfold normalizedTagDiag
  rw [mul_right_comm]
  exact mul_le_of_le_one_left (sqrt_nonneg _) ht

theorem rawNumerical_diag_eq (B₀ : ℝ) (hB : 0<B₀) (D d : ℕ) (ν : Fin K → ℝ) (hν : ∀ i, 0<ν i)
    (β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q)))
    (u v : Repeat.Node (Fin K)) :
    Repeat.numerical ν (transitionRawPhase D d β U V s t ρ a ξ γ) u v =
      (((d:ℝ)/D:ℝ):ℂ) *
      ((normalizedTagDiag B₀ ν u.2:ℂ)*star (ξ (tagProductNat u.2))) *
      ((normalizedTagDiag B₀ ν v.2:ℂ)*ξ (tagProductNat v.2)) *
      ((B₀:ℂ)⁻¹ * e (transitionAngle D U V s t ρ β u v) *
        modularChar a (edgeModAngle γ (D*tagProductNat u.2) (D*tagProductNat v.2) u.1 v.1)) := by
  have hν₀ : 0 ≤ ∏ i, (ν i)⁻¹ := prod_nonneg fun i _ => inv_nonneg.mpr (hν i).le
  have hBs : ((sqrt B₀:ℝ):ℂ)*((sqrt B₀:ℝ):ℂ) = (B₀:ℂ) := by
    rw [←Complex.ofReal_mul,Real.mul_self_sqrt hB.le]
  have hS : ((sqrt (∏ i, (ν i)⁻¹):ℝ):ℂ)*((sqrt (∏ i, (ν i)⁻¹):ℝ):ℂ) =
      ((∏ i, (ν i)⁻¹:ℝ):ℂ) := by rw [←Complex.ofReal_mul,Real.mul_self_sqrt hν₀]
  have hB' : (B₀:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hB.ne'
  unfold normalizedTagDiag Repeat.numerical transitionRawPhase
  simp only [Complex.real_smul,Complex.ofReal_mul]
  rw [show ((B₀:ℂ)⁻¹ * e (transitionAngle D U V s t ρ β u v) *
        modularChar a (edgeModAngle γ (D*tagProductNat u.2) (D*tagProductNat v.2) u.1 v.1)) =
      ((B₀:ℂ)⁻¹ * (e (transitionAngle D U V s t ρ β u v) *
        modularChar a (edgeModAngle γ (D*tagProductNat u.2) (D*tagProductNat v.2) u.1 v.1))) by ring]
  have hBsq : ((sqrt B₀:ℝ):ℂ)^2 = (B₀:ℂ) := by rw [pow_two,hBs]
  have hSsq : ((sqrt (∏ i, (ν i)⁻¹):ℝ):ℂ)^2 = ((∏ i, (ν i)⁻¹:ℝ):ℂ) := by rw [pow_two,hS]
  field_simp
  rw [hBsq,show ((sqrt (∏ i, 1/ν i):ℝ):ℂ)^2=((∏ i, 1/ν i:ℝ):ℂ) by simpa only [one_div] using hSsq,
    Complex.ofReal_div]
  ring

theorem transitionAngle_split (pick : Fin K → Fin (J+1)) (u v : PhysicalState K J)
    (β Y U V s t ρ : ℝ) (hU : U≠0) (hV : V≠0) (hs : s≠0) (hY : Y≠0)
    (hD : 0<sharedKey u.2 pick) (hB : 0<slotScalar pick u) (hA : 0<slotScalar pick v) :
    transitionAngle (sharedKey u.2 pick) U V s t ρ β (choiceNode pick u) (choiceNode pick v) =
      M2BetaBridge.edgeMain β (sharedKey u.2 pick) Y U V s t ρ
        (slotScalar pick u) (slotScalar pick v) u.1 v.1 +
      M2BetaBridge.edgeError β (sharedKey u.2 pick)
        (slotScalar pick u) (slotScalar pick v) ρ u.1 v.1 := by
  let op := canonicalOp pick u v
  have he := M2BetaBridge.actual_beta_phase_eq op β Y U V s t ρ hU hV hs hY hD hB hA u.1 v.1
  change _ = _ at he
  convert he using 1
  unfold SlotOp.phaseArg transitionAngle
  rw [SlotOp.srcProd_eq,SlotOp.dstProd_eq,mul_comm op.oldProd,mul_comm op.newProd]
  all_goals rfl

end SmoothPred.V4.Actual
end

end


section
namespace SmoothPred.M3
open MeasureTheory Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator Classical
noncomputable section

variable {I X Y : Type*} [Fintype I] [MeasurableSpace X] [MeasurableSpace Y]

def l2Energy (μ : Measure X) (f : X → ℂ) : ℝ := ∫ x, ‖f x‖^2 ∂μ

def realAct (ν : Measure Y) (K : X → Y → ℂ) (f : Y → ℂ) (x : X) : ℂ :=
  ∫ y, K x y * f y ∂ν

def tensorAct (ν : Measure Y) (B : Matrix I I ℂ) (K : X → Y → ℂ)
    (f : I → Y → ℂ) (i : I) (x : X) : ℂ :=
  (B *ᵥ (fun j => realAct ν K (f j) x)) i

private theorem integrable_sum_energy (μ : Measure X) (g : I → X → ℂ)
    (hg : ∀ i, Integrable (fun x => ‖g i x‖^2) μ) :
    Integrable (fun x => ∑ i, ‖g i x‖^2) μ :=
  integrable_finsetSum _ (fun i _ => hg i)

theorem tensor_energy (μ : Measure X) (ν : Measure Y) (B : Matrix I I ℂ)
    (K : X → Y → ℂ) (f : I → Y → ℂ) {b c : ℝ} (hb : ‖B‖ ≤ b)
    (hreal : ∀ i, l2Energy μ (realAct ν K (f i)) ≤ c^2 * l2Energy ν (f i))
    (hRealInt : ∀ i, Integrable (fun x => ‖realAct ν K (f i) x‖^2) μ)
    (hOutInt : ∀ i, Integrable (fun x => ‖tensorAct ν B K f i x‖^2) μ) :
    (∑ i, l2Energy μ (tensorAct ν B K f i)) ≤ (b*c)^2 * ∑ i, l2Energy ν (f i) := by
  let g := fun i => realAct ν K (f i)
  let h := fun i => tensorAct ν B K f i
  have hp (x : X) : (∑ i, ‖h i x‖^2) ≤ b^2 * ∑ i, ‖g i x‖^2 :=
    SmoothPred.V4.univ_energy_apply_matrix B (fun i => g i x) hb
  have htot := integral_mono (integrable_sum_energy μ h hOutInt)
    ((integrable_sum_energy μ g hRealInt).const_mul (b^2)) hp
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hOutInt i),
    integral_finsetSum _ (fun i _ => hRealInt i)] at htot
  change (∑ i, l2Energy μ (h i)) ≤ b^2 * ∑ i, l2Energy μ (g i) at htot
  refine htot.trans ?_
  rw [mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg b)
  rw [mul_sum]
  exact sum_le_sum (fun i _ => hreal i)

omit [MeasurableSpace X] in


theorem tensor_eq (ν : Measure Y) (B : Matrix I I ℂ) (K : X → Y → ℂ)
    (f : I → Y → ℂ) (i : I) (x : X) :
    tensorAct ν B K f i x = ∑ j, ∫ y, B i j * (K x y * f j y) ∂ν := by
  simp only [tensorAct,Matrix.mulVec,dotProduct,realAct,integral_const_mul]



end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set MeasureTheory Real
open scoped ENNReal BigOperators Classical
noncomputable section

abbrev Pos3 := ℤ × ℤ × ℤ
abbrev Real3 := ℝ × ℝ × ℝ

def residue (R : ℕ) (p : Pos3) : ZMod R × ZMod R × ZMod R := (p.1,p.2.1,p.2.2)

def anchor (A C B : ℝ) (p : Pos3) : Real3 :=
  ((p.1:ℝ)/A,(p.2.1:ℝ)/C,(p.2.2:ℝ)/B)

def axisCell (R : ℕ) (S : ℝ) (i : ℤ) : Set ℝ := Ioc ((i:ℝ)/S) (((i:ℝ)+R)/S)

def gridCell (R : ℕ) (A C B : ℝ) (p : Pos3) : Set Real3 :=
  axisCell R A p.1 ×ˢ axisCell R C p.2.1 ×ˢ axisCell R B p.2.2

theorem gridCell_measurable (R : ℕ) (A C B : ℝ) (p : Pos3) :
    MeasurableSet (gridCell R A C B p) :=
  measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)

theorem axisCell_volume (R : ℕ) (S : ℝ) (_hS : 0 < S) (i : ℤ) :
    volume (axisCell R S i) = ENNReal.ofReal ((R:ℝ)/S) := by
  rw [axisCell,Real.volume_Ioc,add_div,add_sub_cancel_left]

theorem gridCell_volume (R : ℕ) (A C B : ℝ) (hA : 0 < A) (hC : 0 < C) (hB : 0 < B)
    (h : A*C=B) (p : Pos3) :
    volume (gridCell R A C B p) = ENNReal.ofReal ((R:ℝ)^3/(B^2)) := by
  rw [gridCell,Measure.volume_eq_prod ℝ (ℝ×ℝ),Measure.prod_prod,
    Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod,
    axisCell_volume _ _ hA,axisCell_volume _ _ hC,axisCell_volume _ _ hB,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hB' : B ≠ 0 := hB.ne'
  field_simp
  rw [← h]
  ring

theorem weighted_gridCell_volume {R : ℕ} (hR : 0 < R) (A C B : ℝ)
    (hA : 0 < A) (hC : 0 < C) (hB : 0 < B) (h : A*C=B) (p : Pos3) :
    ((volume (gridCell R A C B p)).toReal)/((R:ℝ)^3) = (1:ℝ)/(B^2) := by
  rw [gridCell_volume R A C B hA hC hB h p,ENNReal.toReal_ofReal (by positivity)]
  have hh : (R:ℝ)^3 ≠ 0 := by positivity
  field_simp

theorem axisCell_disjoint {R : ℕ} (hR : 0 < R) {S : ℝ} (hS : 0 < S)
    {i j : ℤ} (hres : (i : ZMod R) = (j : ZMod R)) (hij : i ≠ j) :
    Disjoint (axisCell R S i) (axisCell R S j) := by
  have haux (i j : ℤ) (hij : i < j) (hr : (i : ZMod R) = (j : ZMod R)) :
      Disjoint (axisCell R S i) (axisCell R S j) := by
    have hg : ((R:ℕ):ℤ) ≤ j-i :=
      Int.le_of_dvd (sub_pos.mpr hij) ((ZMod.intCast_eq_intCast_iff_dvd_sub i j R).mp hr)
    have hg' : (i:ℝ)+(R:ℝ) ≤ (j:ℝ) := by
      have h := (Int.cast_le (R:=ℝ)).mpr hg
      push_cast at h
      linarith
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    exact (not_lt_of_ge ((show x ≤ ((i:ℝ)+R)/S from hx.2).trans
      (div_le_div_of_nonneg_right hg' hS.le))) hy.1
  rcases lt_or_gt_of_ne hij with h|h
  · exact haux i j h hres
  · exact (haux j i h hres.symm).symm

theorem gridCells_disjoint {R : ℕ} (hR : 0 < R) {A C B : ℝ}
    (hA : 0 < A) (hC : 0 < C) (hB : 0 < B)
    {p q : Pos3} (hres : residue R p = residue R q) (hne : p ≠ q) :
    Disjoint (gridCell R A C B p) (gridCell R A C B q) := by
  obtain ⟨h1,h2,h3⟩ : (p.1:ZMod R)=(q.1:ZMod R) ∧
    (p.2.1:ZMod R)=(q.2.1:ZMod R) ∧ (p.2.2:ZMod R)=(q.2.2:ZMod R) := by
    simpa only [residue,Prod.mk.injEq] using hres
  refine Set.disjoint_left.mpr ?_
  intro x xp xq
  have hp : p.1=q.1 ∧ p.2.1=q.2.1 ∧ p.2.2=q.2.2 := by
    refine ⟨?_,?_,?_⟩
    · by_contra h
      exact (Set.disjoint_left.mp (axisCell_disjoint hR hA h1 h)) xp.1 xq.1
    · by_contra h
      exact (Set.disjoint_left.mp (axisCell_disjoint hR hC h2 h)) xp.2.1 xq.2.1
    · by_contra h
      exact (Set.disjoint_left.mp (axisCell_disjoint hR hB h3 h)) xp.2.2 xq.2.2
  exact hne (Prod.ext hp.1 (Prod.ext hp.2.1 hp.2.2))

theorem axisCell_mesh {R : ℕ} {S : ℝ} (hS : 0 < S) {i : ℤ} {x : ℝ}
    (hx : x ∈ axisCell R S i) : |x-(i:ℝ)/S| ≤ (R:ℝ)/S := by
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
  have hh := hx.2
  change x ≤ ((i:ℝ)+R)/S at hh
  rw [add_div] at hh
  linarith



theorem gridCell_mesh {R : ℕ} {A C B : ℝ} (hB : 1 ≤ B)
    (hA : B^((1:ℝ)/10) ≤ A) (hC : B^((1:ℝ)/10) ≤ C)
    {p : Pos3} {x : Real3} (hx : x ∈ gridCell R A C B p) :
    |x.1-(anchor A C B p).1| ≤ (R:ℝ)*B^(-(1:ℝ)/10) ∧
    |x.2.1-(anchor A C B p).2.1| ≤ (R:ℝ)*B^(-(1:ℝ)/10) ∧
    |x.2.2-(anchor A C B p).2.2| ≤ (R:ℝ)*B^(-(1:ℝ)/10) := by
  have hB0 : 0 < B := by linarith
  have hT : 0 < B^((1:ℝ)/10) := by positivity
  have hBD : B^((1:ℝ)/10) ≤ B := rpow_le_self_of_one_le hB (by norm_num)
  have h (S : ℝ) (hS : B^((1:ℝ)/10) ≤ S) : (R:ℝ)/S ≤ (R:ℝ)*B^(-(1:ℝ)/10) := by
    rw [show -(1:ℝ)/10= -(1/10) by ring,rpow_neg hB0.le,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) hT hS
  exact ⟨(axisCell_mesh (hT.trans_le hA) hx.1).trans (h A hA),
    (axisCell_mesh (hT.trans_le hC) hx.2.1).trans (h C hC),
    (axisCell_mesh hB0 hx.2.2).trans (h B hBD)⟩




end
end SmoothPred.M3

end


section
open Finset Set
open scoped BigOperators Classical Matrix
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V2.Intrinsic
open SmoothPred.V5 SmoothPred.V2.Count SmoothPred.M3
open SmoothPred.M2PhysicalBridge
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K d D W q : ℕ} [NeZero q] {m : MarkBox K} {ρ : ℝ}
variable {S T : Finset (Repeat.Node (Fin K))} (C : ChartEnvelope m d D W q ρ S T)

def ChartEnvelope.coord (u : ↥(S∪T)) : Point := (C.nodes u.val u.property).2.2.2.choose

def ChartEnvelope.sample (u : ↥(S∪T)) : Pos3 :=
  ((C.coord u).1,(C.coord u).2,(tagProductNat u.val.2:ℤ))

theorem ChartEnvelope.coord_placed (u : ↥(S∪T)) :
    u.val.1=place C.C₁ C.C₂ (C.coord u) :=
  (C.nodes u.val u.property).2.2.2.choose_spec.1

theorem ChartEnvelope.sample_domain (u : ↥(S∪T)) :
    IsCoprime (C.sample u).1 (C.sample u).2.1 ∧
    |((C.sample u).1:ℝ)|≤(6*132096)*C.A₁ ∧ |((C.sample u).2.1:ℝ)|≤(2*132096)*C.A₂ ∧
    (m.B:ℤ)≤(C.sample u).2.2 ∧ (C.sample u).2.2<2*(m.B:ℤ) := by
  obtain ⟨hA,hB⟩ := m.hA _ (C.nodes u.val u.property).2.1
  have h := (C.nodes u.val u.property).2.2.2.choose_spec.2
  refine ⟨h.1,h.2.1,h.2.2,?_,?_⟩
  · change (m.B:ℤ) ≤ (tagProductNat u.val.2:ℤ)
    exact_mod_cast hA
  · change (tagProductNat u.val.2:ℤ) < 2*(m.B:ℤ)
    exact_mod_cast hB

theorem ChartEnvelope.sample_injective (hd : m.disjoint) :
    Function.Injective C.sample := by
  intro u v h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (fun u : Pos3 => u.2.1) h
  have h₃ := congrArg (fun u : Pos3 => u.2.2) h
  have hcoords : C.coord u=C.coord v := Prod.ext h₁ h₂
  have hh : (tagProductNat u.val.2:ℤ)=(tagProductNat v.val.2:ℤ) := h₃
  have hl : tagProductNat u.val.2=tagProductNat v.val.2 := by exact_mod_cast hh
  have hu := Fintype.mem_piFinset.mp (C.nodes u.val u.property).1
  have hv := Fintype.mem_piFinset.mp (C.nodes v.val v.property).1
  have labels : u.val.2=v.val.2 := by
    funext i
    exact band_prime_products_injective univ m.s
      (fun i j hij => disjoint_left.mpr fun p hp hp' => hij (hd i j p hp hp'))
      u.val.2 v.val.2 (fun i _ => ⟨hu i, m.hp i _ (hu i)⟩)
      (fun i _ => ⟨hv i,m.hp i _ (hv i)⟩) hl i (mem_univ i)
  apply Subtype.ext
  apply Prod.ext _ labels
  rw [C.coord_placed u,C.coord_placed v,hcoords]

theorem ChartEnvelope.modular_columns_det_one (γ : DetOneRows (ZMod q)) :
    SmoothPred.M2DetBridge.det (scaledRootColumn γ D C.C₁) (scaledRootColumn γ D C.C₂) = 1 := by
  apply scaledRootColumn_det_one γ D C.commonCoprime
  exact C.determinant

theorem ChartEnvelope.det_gate (hd : 0<d) (u v : ↥(S∪T)) :
    eligibleGate D u.val v.val ↔
      SmoothPred.M2DetBridge.det (C.coord u) (C.coord v)=(C.sample u).2.2-(C.sample v).2.2 := by
  have hD : 0<D := hd.trans_le C.dLo
  have hE := integer_det_gate D hD C.C₁ C.C₂ (C.coord u) (C.coord v)
    (tagProductNat v.val.2) (tagProductNat u.val.2) C.determinant
  rw [← C.coord_placed u,← C.coord_placed v] at hE
  have hdet : SmoothPred.M2DetBridge.det u.val.1 v.val.1=crossV u.val.1 v.val.1 := by
    unfold SmoothPred.M2DetBridge.det crossV
    ring
  rw [hdet,Int.natCast_mul,Int.natCast_mul,←mul_sub] at hE
  change (crossV u.val.1 v.val.1=(D:ℤ)*((tagProductNat u.val.2:ℤ)-(tagProductNat v.val.2:ℤ))) ↔ _
  exact hE

theorem ChartEnvelope.modular_phase (γ : DetOneRows (ZMod q)) (a : ℤ) (u v : ↥(S∪T)) :
    modularChar a (edgeModAngle γ (D*tagProductNat u.val.2) (D*tagProductNat v.val.2) u.val.1 v.val.1) =
      SmoothPred.M6Elimination.wave ((a:ZMod q)*
        ((rotatedPoint γ D C.C₁ C.C₂ (C.coord u)).1 *
            (rotatedPoint γ D C.C₁ C.C₂ (C.coord v)).2*(tagProductNat u.val.2:ZMod q)⁻¹ -
          (rotatedPoint γ D C.C₁ C.C₂ (C.coord u)).2 *
            (rotatedPoint γ D C.C₁ C.C₂ (C.coord v)).1*(tagProductNat v.val.2:ZMod q)⁻¹)) := by
  have h := edgeModAngle_eq_M2 γ D (tagProductNat v.val.2) (tagProductNat u.val.2)
    C.commonCoprime (C.markCoprime _ v.property) (C.markCoprime _ u.property)
    C.C₁ C.C₂ (C.coord u) (C.coord v)
  rw [← C.coord_placed u,← C.coord_placed v] at h
  rw [h,modularChar_eq_wave]

end SmoothPred.V4.Actual
end

end


section
open Real Finset Set
open scoped BigOperators Classical Matrix
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V2.Intrinsic
open SmoothPred.V5 SmoothPred.V2.Count SmoothPred.M3
open SmoothPred.M2PhysicalBridge SmoothPred.M2BetaBridge
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K d D q : ℕ} [NeZero q] {m : MarkBox K}

theorem transitionAngle_split_nodes (D : ℕ) (u v : (Repeat.Node (Fin K))) (Y β U V s t ρ : ℝ)
    (hU : U≠0) (hV : V≠0) (hs : s≠0) (hY : Y≠0)
    (hD : 0<D) (hB : 0<tagProductNat u.2) (hA : 0<tagProductNat v.2) :
    transitionAngle D U V s t ρ β u v =
      edgeMain β D Y U V s t ρ (tagProductNat u.2) (tagProductNat v.2) u.1 v.1 +
      edgeError β D (tagProductNat u.2) (tagProductNat v.2) ρ u.1 v.1 := by
  have hD' : (D:ℝ)≠0 := by exact_mod_cast hD.ne'
  have hB' : (tagProductNat u.2:ℝ)≠0 := by exact_mod_cast hB.ne'
  have hA' : (tagProductNat v.2:ℝ)≠0 := by exact_mod_cast hA.ne'
  unfold transitionAngle
  rw [actual_realplaced_prod hU hV hs,actual_realplaced_prod hU hV hs]
  unfold edgeMain edgeError
  rw [inv_div,inv_div,Nat.cast_mul,Nat.cast_mul]
  field_simp [hD',hB',hA',hY]
  ring

def principalRawPhase (D d : ℕ) (Y β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q)))
    (u v : (Repeat.Node (Fin K))) : ℂ :=
  (((d:ℝ)/(D:ℝ)):ℂ) * ξ (tagProductNat v.2) * star (ξ (tagProductNat u.2)) *
    e (edgeMain β D Y U V s t ρ (tagProductNat u.2) (tagProductNat v.2) u.1 v.1) *
    modularChar a (edgeModAngle γ (D*tagProductNat u.2) (D*tagProductNat v.2) u.1 v.1)

set_option maxHeartbeats 1800000 in
theorem raw_phase_diff_bound (D d : ℕ) (hd : 0<d) (hD : d≤D) (Y β U V s t ρ : ℝ)
    (a : ℤ) (ξ : ℕ → ℂ) (hξ : ∀ n, ‖ξ n‖≤1) (γ : (DetOneRows (ZMod q)))
    (u v : (Repeat.Node (Fin K))) (hU : U≠0) (hV : V≠0) (hs : s≠0) (hY : Y≠0)
    (hB : 0<tagProductNat u.2) (hA : 0<tagProductNat v.2) :
    ‖transitionRawPhase D d β U V s t ρ a ξ γ u v -
      principalRawPhase D d Y β U V s t ρ a ξ γ u v‖ ≤
      (2*Real.pi)*|edgeError β D (tagProductNat u.2) (tagProductNat v.2) ρ u.1 v.1| := by
  let r : ℂ := (((d:ℝ)/(D:ℝ)):ℂ)
  let c : ℂ := r * ξ (tagProductNat v.2) * star (ξ (tagProductNat u.2))
  let w : ℂ := modularChar a (edgeModAngle γ (D*tagProductNat u.2) (D*tagProductNat v.2) u.1 v.1)
  let A := transitionAngle D U V s t ρ β u v
  let H := edgeMain β D Y U V s t ρ (tagProductNat u.2) (tagProductNat v.2) u.1 v.1
  let X := edgeError β D (tagProductNat u.2) (tagProductNat v.2) ρ u.1 v.1
  have hr : ‖r‖ ≤ 1 := by
    have hD' : (0:ℝ)<D := Nat.cast_pos.mpr (hd.trans_le hD)
    unfold r
    rw [←Complex.ofReal_div,Complex.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hD'.le)]
    exact (div_le_one hD').mpr (Nat.cast_le.mpr hD)
  have hc : ‖c‖ ≤ 1 := by
    unfold c
    simp only [norm_mul,norm_star]
    exact ((mul_le_of_le_one_right (by positivity) (hξ _)).trans
      (mul_le_of_le_one_right (by positivity) (hξ _))).trans hr
  have hw : ‖w‖ = 1 := modularChar_norm _ _
  have hAH : A = H+X := transitionAngle_split_nodes D u v Y β U V s t ρ hU hV hs hY (hd.trans_le hD) hB hA
  have he : ‖e A-e H‖ ≤ (2*Real.pi)*|X| := by
    rw [hAH]
    simpa only [add_sub_cancel_left] using e_lipschitz (H+X) H
  change ‖c*e A*w-(c*e H*w)‖≤(2*Real.pi)*|X|
  rw [←sub_mul,←mul_sub,norm_mul,norm_mul,hw,mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans he

theorem chart_phase_error {n : ℕ} {ρ : ℝ} {S T : Finset (Repeat.Node (Fin K))}
    (C : ChartEnvelope m d D (coordRadius n (m.H d)) q ρ S T) (hd : 0<d) (hn : 1≤n)
    (β : ℝ) (s t : ℝ) (hs : s∈Icc (1:ℝ) 16)
    (a : ℤ) (ξ : ℕ → ℂ) (hξ : ∀ n, ‖ξ n‖≤1) (γ : (DetOneRows (ZMod q)))
    (u v : (Repeat.Node (Fin K))) (hu : u∈S∪T) (hv : v∈S∪T) :
    ‖transitionRawPhase D d β (m.U d:ℝ) m.height s t ρ a ξ γ u v -
      principalRawPhase D d (m.B:ℝ) β (m.U d:ℝ) m.height s t ρ a ξ γ u v‖ ≤
      (2*Real.pi)*17472*|β| *(n:ℝ) := by
  have hb0 : 0 < m.B := Nat.zero_lt_one.trans m.hB
  have ha := (m.hA _ (C.nodes v hv).2.1).1
  have hb := (m.hA _ (C.nodes u hu).2.1).1
  have hU := (Nat.cast_pos.mpr (m.hU hd) : (0:ℝ) < m.U d)
  have hD := (Nat.cast_pos.mpr (hd.trans_le C.dLo) : (0:ℝ)<D)
  have hY := (Nat.cast_pos.mpr hb0 : (0:ℝ) < m.B)
  have H := raw_phase_diff_bound D d hd C.dLo (m.B:ℝ) β (m.U d:ℝ) m.height s t ρ
    a ξ hξ γ u v hU.ne' m.height_round.1.ne'
    (zero_lt_one.trans_le hs.1).ne' hY.ne' (hb0.trans_le hb) (hb0.trans_le ha)
  apply H.trans
  have hu' := transition_chart_coord_bound m hd C.dLo hn (C.posHeight u hu)
  have hv' := transition_chart_coord_bound m hd C.dLo hn (C.posHeight v hv)
  have hfu : |SmoothPred.M2BetaBridge.F ρ u.1| ≤ 16 := by
    change |tau ρ u.1|≤16
    rw [abs_of_nonneg ((by norm_num : (0:ℝ)≤1/16).trans (C.nodes u hu).2.2.1.1)]
    exact (C.nodes u hu).2.2.1.2
  have hfv : |SmoothPred.M2BetaBridge.F ρ v.1| ≤ 16 := by
    change |tau ρ v.1|≤16
    rw [abs_of_nonneg ((by norm_num : (0:ℝ)≤1/16).trans (C.nodes v hv).2.2.1.1)]
    exact (C.nodes v hv).2.2.1.2
  have he := edgeError_bound (β:=β) (Y:=(m.B:ℝ)) (N:=546*(n:ℝ)) (C:=16) (r:=1)
    u.1 v.1 hD hY (by norm_num) (by norm_num) (by positivity) hfu hfv hu' hv'
    (by simpa using Nat.cast_le.mpr hb) (by simpa using Nat.cast_le.mpr ha)
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

end SmoothPred.V4.Actual
end

end


section
open Real Finset Set
open scoped BigOperators Classical Matrix
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V2.Intrinsic
open SmoothPred.V5 SmoothPred.V2.Count SmoothPred.M3
open SmoothPred.M2PhysicalBridge SmoothPred.M2BetaBridge
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K d D W q : ℕ} [NeZero q] {m : MarkBox K} {ρ : ℝ}
variable {S T : Finset (Repeat.Node (Fin K))} (C : ChartEnvelope m d D W q ρ S T)

def ChartEnvelope.linearAt (x y : ℝ) : ℝ :=
  C.linear.choose*x+C.linear.choose_spec.choose*y

theorem ChartEnvelope.linearAt_placed (u : ↥(S∪T)) :
    tau ρ u.val.1 = C.linearAt ((C.sample u).1/C.A₁) ((C.sample u).2.1/C.A₂) := by
  rw [C.coord_placed u]
  exact C.linear.choose_spec.choose_spec.2.2 (C.coord u)

theorem ChartEnvelope.linear_coeff (x y : ℝ) :
    |C.linearAt x y| ≤ 16*|x|+48*|y| := by
  have h := C.linear.choose_spec.choose_spec
  unfold ChartEnvelope.linearAt
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right h.1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_right h.2.1 (abs_nonneg _))

def ChartEnvelope.principalKernel (β U V s t : ℝ) (a : ℤ) (γ : (DetOneRows (ZMod q)))
    (u v : ↥(S∪T)) : ℂ :=
  let z := C.sample u
  let w := C.sample v
  let hf := C.linearAt (z.1/C.A₁) (z.2.1/C.A₂)
  let hg := C.linearAt (w.1/C.A₁) (w.2.1/C.A₂)
  let y := ((z.2.2:ℝ)/(m.B:ℝ))
  let y' := ((w.2.2:ℝ)/(m.B:ℝ))
  let τ := β*(U*s)*(V*t)/((D:ℝ)*m.B)
  let mu := rotatedPoint γ D C.C₁ C.C₂ (C.coord u)
  let mv := rotatedPoint γ D C.C₁ C.C₂ (C.coord v)
  if SmoothPred.M2DetBridge.det (C.coord u) (C.coord v)=z.2.2-w.2.2 then
    ((m.B:ℂ)⁻¹) * e (τ*hf*hg*(y⁻¹-y'⁻¹)) *
      SmoothPred.M6Elimination.wave ((a:ZMod q)*
        (mu.1*mv.2*(z.2.2:ZMod q)⁻¹-mu.2*mv.1*(w.2.2:ZMod q)⁻¹))
  else 0

theorem ChartEnvelope.principalKernel_id (hd : 0<d)
    (β U V s t : ℝ) (a : ℤ) (γ : (DetOneRows (ZMod q))) (u v : ↥(S∪T)) :
    C.principalKernel β U V s t a γ u v =
      if eligibleGate D u.val v.val then
        (m.B:ℂ)⁻¹ *
        e (edgeMain β D m.B U V s t ρ (tagProductNat u.val.2) (tagProductNat v.val.2) u.val.1 v.val.1) *
        modularChar a (edgeModAngle γ (D*tagProductNat u.val.2) (D*tagProductNat v.val.2)
          u.val.1 v.val.1)
      else 0 := by
  unfold ChartEnvelope.principalKernel
  dsimp only
  by_cases he : eligibleGate D u.val v.val
  · have hdet := (C.det_gate hd u v).mp he
    simp only [hdet,he,ite_true]
    rw [C.modular_phase,← C.linearAt_placed u,← C.linearAt_placed v]
    simp only [ChartEnvelope.sample,Int.cast_natCast]
    rfl
  · have hdet : ¬ SmoothPred.M2DetBridge.det (C.coord u) (C.coord v) = (C.sample u).2.2-(C.sample v).2.2 := fun hh => he ((C.det_gate hd u v).mpr hh)
    simp only [hdet,he,ite_false]

theorem ChartEnvelope.principalNumerical_factor (hd : 0<d)
    (ν : Fin K → ℝ) (hν : ∀ i, 0<ν i) (β U V s t : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q)))
    (u v : ↥(S∪T)) :
    enlargedNumerical D ν (principalRawPhase D d m.B β U V s t ρ a ξ γ) u.val v.val =
      (((d:ℝ)/D:ℝ):ℂ) *
      ((normalizedTagDiag m.B ν u.val.2:ℂ)*star (ξ (tagProductNat u.val.2))) *
      ((normalizedTagDiag m.B ν v.val.2:ℂ)*ξ (tagProductNat v.val.2)) *
      C.principalKernel β U V s t a γ u v := by
  rw [C.principalKernel_id hd]
  unfold enlargedNumerical
  split <;> rename_i he
  · unfold Repeat.numerical normalizedTagDiag principalRawPhase
    simp only [Complex.real_smul,Complex.ofReal_mul]
    have hν₀ : 0 ≤ ∏ i, (ν i)⁻¹ := prod_nonneg fun i _ => inv_nonneg.mpr (hν i).le
    have hB : (0:ℝ) < m.B := Nat.cast_pos.mpr (Nat.zero_lt_one.trans m.hB)
    have hBsq : ((sqrt (m.B:ℝ):ℝ):ℂ)^2 =(m.B:ℂ) := by
      rw [pow_two,← Complex.ofReal_mul,Real.mul_self_sqrt hB.le,Complex.ofReal_natCast]
    have hSsq : ((sqrt (∏ i, (ν i)⁻¹):ℝ):ℂ)^2 = ((∏ i, (ν i)⁻¹:ℝ):ℂ) := by
      rw [pow_two,← Complex.ofReal_mul,Real.mul_self_sqrt hν₀]
    have hB' : (m.B:ℂ)≠0 := by exact_mod_cast (Nat.zero_lt_one.trans m.hB).ne'
    field_simp
    rw [hBsq,show ((sqrt (∏ i, 1/ν i):ℝ):ℂ)^2= ((∏ i, 1/ν i:ℝ):ℂ) by simpa only [one_div] using hSsq,
      Complex.ofReal_div]
    ring
  · simp

end SmoothPred.V4.Actual
end

end


