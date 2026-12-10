import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLogDerivativeAnchorExterior.Kernel
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLogDerivativeAnchorExterior.Euler
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.GrhLogDeriv
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSmallConductorMainBudget.Scalar

/- The explicit disk bound nonprincipal_grh_logDeriv_le is the public
SqrtPrimitiveMellinInversion.GrhLogDeriv estimate at bf0c4eff. The affine
majorant is the one from SqrtMellinActualTail, blob 0d063621. -/
namespace AnchorExterior
open Complex
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.GrhLogDeriv
open scoped Classical
noncomputable section

def L (q : ℕ) := Real.log (2*(q:ℝ))
def slope (η : ℝ) := 3/(2*η)-1
def a (η : ℝ) (q : ℕ) := 2+5*(3/2-η)+slope η*(4+L q/2)
def b (η : ℝ) := slope η/4
def affine (η : ℝ) (q : ℕ) (y : ℝ) := a η q+b η*|y|
def loss : ℝ := 2^24
def off (η : ℝ) (v : Bool) : ℝ := if v then 5/2-η else 0
def cost (v : Bool) : ℝ := if v then 1 else loss

lemma coeff {η : ℝ} (he : 0<η) (he' : η≤1/16) {q : ℕ} (hq : 3≤q) :
    2 ≤ a η q ∧ 0 ≤ b η := by
  have hqR : (3:ℝ)≤q := by exact_mod_cast hq
  have hL : 0≤L q := Real.log_nonneg (by linarith)
  have hm : 0 ≤ slope η := by unfold slope; rw [sub_nonneg,le_div_iff₀ (by positivity)]; linarith
  constructor
  · unfold a
    linarith only [mul_nonneg hm (show 0 ≤ 4+L q/2 by linarith),he']
  · unfold b; positivity

lemma const_bound {η : ℝ} (he : 0<η) (he' : η≤1/16) :
    grhLogDerivConst η ≤ loss/(2*η) := by
  have h48 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<48)
  have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<47/46)
  norm_num at hlog
  have hpos : 0 < Real.log (47/46) := Real.log_pos (by norm_num)
  have hnum : 0 ≤ 1440 * Real.log 48 + 1/η :=
    by positivity [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 48)]
  have hd : (1440*Real.log 48+1/η)/Real.log (47/46) ≤ (1440*47+1/η)*47 := by
    calc
      _ ≤ (1440*Real.log 48+1/η)/(1/47:ℝ) :=
        div_le_div_of_nonneg_left hnum (by norm_num) (by linarith)
      _ ≤ _ := by linarith
  unfold grhLogDerivConst loss
  calc
    _ ≤ (1440+(1440*47+1/η)*47)*11+8 := by linarith only [hd]
    _ ≤ _ := by field_simp; linarith

lemma LD_bound (hg : GRH) {η : ℝ} (he : 0<η) (he' : η≤1/16)
    {q : ℕ} [NeZero q] (hq : 3≤q) (χ : DirichletCharacter ℂ q)
    (hc : χ ≠ 1) (v : Bool) (y : ℝ) :
    ‖deriv χ.LFunction (point η y + (off η v:ℂ))/χ.LFunction (point η y + (off η v:ℂ))‖
      ≤ cost v * affine η q y := by
  have hqR : (3:ℝ)≤q := by exact_mod_cast hq
  have hL : 0 ≤ L q := Real.log_nonneg (by linarith)
  obtain ⟨ha,hb⟩ := coeff he he' hq
  have har : 2 ≤ affine η q y := by unfold affine; linarith only [ha,mul_nonneg hb (abs_nonneg y)]
  cases v with
  | true =>
    have hz : point η y + (off η true:ℂ) = (3:ℂ)+(y:ℂ)*I := by
      simp only [point,off,ite_true]; push_cast; ring
    rw [hz]
    simpa [cost,logDeriv_apply] using (anchorEuler χ y).trans har
  | false =>
    simp only [off,Bool.false_eq_true,ite_false,Complex.ofReal_zero,add_zero,cost]
    have hz := nonprincipal_grh_logDeriv_le hg hq χ hc he
      (z:=point η y) (by rw [point_re]) (by rw [point_re]; linarith)
    rw [point_im] at hz
    have hlog : Real.log ((q:ℝ)*(2+|y|)) ≤ L q+|y|/2 := by
      rw [show (q:ℝ)*(2+|y|)=(2*(q:ℝ))*(1+|y|/2) by ring,
        Real.log_mul (by positivity) (by positivity)]
      unfold L
      linarith [Real.log_le_sub_one_of_pos (show 0<1+|y|/2 by positivity)]
    have h0 : 0 ≤ Real.log ((q:ℝ)*(2+|y|)) :=
      Real.log_nonneg (by nlinarith only [hqR, mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (abs_nonneg y)])
    have hm : 1/η ≤ slope η := by unfold slope; field_simp; linarith
    have hm0 : 0 ≤ slope η := (by positivity : (0:ℝ) ≤ 1/η).trans hm
    have hfactor : (1/η)*(L q/2+|y|/4) ≤ affine η q y := by
      have h := mul_le_mul_of_nonneg_right hm (show 0 ≤ L q/2+|y|/4 by positivity)
      unfold affine a b
      linarith only [h,hm0,he']
    calc
      _ ≤ grhLogDerivConst η * Real.log ((q:ℝ)*(2+|y|)) := hz
      _ ≤ loss/(2*η)*(L q+|y|/2) := mul_le_mul (const_bound he he') hlog h0 (by unfold loss; positivity)
      _ = loss*((1/η)*(L q/2+|y|/4)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfactor (by norm_num [loss])

def pairs (q : ℕ) [NeZero q] (η : ℝ) (v w : Bool) (x y : ℝ) : ℂ :=
  ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
    χ (-1 : ZMod q) *
      (deriv χ.LFunction (point η x+(off η v:ℂ)) / χ.LFunction (point η x+(off η v:ℂ))) *
      (deriv (star χ).LFunction (point η y+(off η w:ℂ)) /
        (star χ).LFunction (point η y+(off η w:ℂ)))

lemma pairs_le (hg : GRH) {η : ℝ} (he : 0<η) (he' : η≤1/16)
    {q : ℕ} [NeZero q] (hq : 3≤q) (x y : ℝ) (v w : Bool)
    (hc : cost v * cost w ≤ loss) :
    ‖pairs q η v w x y‖ ≤ loss*(q:ℝ)*affine η q x*affine η q y := by
  obtain ⟨ha,hb⟩ := coeff he he' hq
  have hA (z : ℝ) : 0 ≤ affine η q z := by unfold affine; linarith only [ha,mul_nonneg hb (abs_nonneg z)]
  let F := loss*affine η q x*affine η q y
  let P := Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
  unfold pairs
  calc
    _ ≤ ∑ χ ∈ P, F := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro χ hχ
      have hp := (Finset.mem_filter.mp hχ).2
      have hc0 : 0 ≤ cost v := by cases v <;> norm_num [cost,loss]
      rw [norm_mul,norm_mul]
      calc
        _ ≤ (cost v * affine η q x)*(cost w * affine η q y) :=
          mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
            (LD_bound hg he he' hq χ (primitive_ne_one hq hp) v x))
            (LD_bound hg he he' hq (star χ) (star_primitive_ne_one hq hp) w y) (norm_nonneg _)
            (mul_nonneg hc0 (hA _))
        _ = (cost v*cost w)*(affine η q x*affine η q y) := by ring
        _ ≤ F := by dsimp only [F]; rw [mul_assoc loss]; exact mul_le_mul_of_nonneg_right hc (mul_nonneg (hA x) (hA y))
    _ ≤ (q:ℝ)*F := by
      rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast SmallConductorMain.local_count q)
      exact mul_nonneg (mul_nonneg (by norm_num [loss]) (hA _)) (hA _)
    _ = _ := by dsimp only [F]; ring

end
end AnchorExterior
