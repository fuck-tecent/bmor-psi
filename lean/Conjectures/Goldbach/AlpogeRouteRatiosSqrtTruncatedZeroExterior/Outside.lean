import Conjectures.Goldbach.AlpogeRouteRatiosSqrtTruncatedZeroExterior.Envelope
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtTruncatedZeroExterior.AlpogeRouteRatiosSqrtLogDerivativeAnchorExteriorKernel
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtTruncatedZeroExterior.AlpogeRouteRatiosSqrtLogDerivativeAnchorExteriorMoment
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtTruncatedZeroExterior.AlpogeRouteRatiosSqrtLogDerivativeAnchorExteriorNormalize

namespace TruncatedExterior
open Set Complex MeasureTheory AnchorExteriorMoment AnchorExterior
open scoped Classical
noncomputable section

def G : Prop := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
def height (q : ℕ) := 30*Real.log (2*(q:ℝ))+60
def aff (a : ℝ) (q : ℕ) (x : ℝ) := coef a q + lin a * |x|
def chars (q : ℕ) [NeZero q] := Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
def tot {q : ℕ} [NeZero q] (R η x y : ℝ) :=
  ∑ χ ∈ chars q, χ (-1 : ZMod q)*trunc χ R η x*trunc (star χ) R η y
def integ (q : ℕ) [NeZero q] (R η : ℝ) (p : ℝ × ℝ) :=
  ‖W (point η p.1) (point η p.2) * tot (q:=q) R η p.1 p.2‖

lemma coefs {q : ℕ} (hq : 3 ≤ q) {η : ℝ} (he : 0<η) (he' : η≤1/16) :
    0 ≤ coef η q ∧ 0 ≤ lin η := by
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hL : 0 ≤ Real.log (2*(q:ℝ)) := Real.log_nonneg (by linarith)
  have hs : 0 ≤ 3/(2*η)-1 := by rw [sub_nonneg,le_div_iff₀ (by positivity)]; linarith
  unfold coef lin
  constructor
  · linarith only [mul_nonneg hs (show 0 ≤ 4+Real.log (2*(q:ℝ))/2 by linarith),he']
  · positivity

theorem dom (hg : G) {q : ℕ} [NeZero q] (hq : 3≤q) (R η : ℝ)
    (he : 0<η) (he' : η≤1/16) (p : ℝ × ℝ) :
    integ q R η p ≤ (64*amp η*(q:ℝ))*product k (coef η q,lin η) p := by
  obtain ⟨ha,hb⟩ := coefs hq he he'
  have hA (z : ℝ) : 0 ≤ aff η q z := add_nonneg ha (mul_nonneg hb (abs_nonneg _))
  let F := 64*aff η q p.1*aff η q p.2
  have hcount : (chars q).card ≤ q := by
    have h := Finset.card_le_univ (chars q)
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at h
    exact h.trans q.totient_le
  have ht : ‖tot (q:=q) R η p.1 p.2‖ ≤ (q:ℝ)*F := by
    unfold tot
    calc
      _ ≤ ∑ χ ∈ chars q,F := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro χ hχ
        have hp : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
        have hp' : (star χ).IsPrimitive := by rw [MulChar.star_eq_inv]; exact hp.inv
        rw [norm_mul,norm_mul]
        have := mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (-1 : ZMod q))).trans
          (envelope hg hq χ hp R η p.1 he he')) (envelope hg hq (star χ) hp' R η p.2 he he')
          (norm_nonneg _) (show 0 ≤ 8*aff η q p.1 from mul_nonneg (by norm_num) (hA _))
        exact this.trans_eq (by dsimp [F,aff]; ring)
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcount)
        exact mul_nonneg (mul_nonneg (by norm_num) (hA _)) (hA _)
  unfold integ
  rw [norm_mul]
  apply (mul_le_mul (W_bound η _ _ he he') ht (norm_nonneg _) (by positivity [amp_pos η])).trans_eq
  dsimp [product,profile,poly,F,aff]; ring

theorem tail (hg : G) {q : ℕ} [NeZero q] (hq : 3≤q) (R η : ℝ)
    (he : 0<η) (he' : η≤1/16) :
    (∫ p in outside (height q), integ q R η p) ≤ 64/((2:ℝ)^100*(q:ℝ)^2*η^2) := by
  have hqR : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hAB := coefs hq he he'
  have hT : 0 ≤ height q := by unfold height; linarith [Real.log_nonneg (show (1:ℝ)≤2*q by linarith)]
  let C := 64*amp η*(q:ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity [amp_pos η]
  have hint := (product_integrable k_pos (L:=(coef η q, lin η)) hAB).const_mul C
  calc
    _ ≤ ∫ p in outside (height q), C*product k (coef η q,lin η) p :=
      integral_mono_of_nonneg (.of_forall fun p => norm_nonneg _) hint.integrableOn (.of_forall (dom hg hq R η he he'))
    _ = C*(∫ p in outside (height q), product k (coef η q,lin η) p) := integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left (outside_bound k_pos (L:=(coef η q,lin η)) hAB hT) hC).trans (by
      have h := mul_le_mul_of_nonneg_left (ShortCutActual.bound (q:ℝ) η hqR he he') (by norm_num : (0:ℝ) ≤ 64)
      change C*(8*Real.exp (-k*height q)*tailA k (coef η q,lin η) 0*tailA k (coef η q,lin η) (height q)) ≤ _
      convert h using 1
      · change 64*amp η*(q:ℝ)*(8*_*_*_) = 64*(8*Real.exp 20*(20:ℝ)^(-2-2*η)*(q:ℝ)*Real.exp (-k*height q)*tailA k (coef η q,lin η) 0*tailA k (coef η q,lin η) (height q))
        unfold amp; ring
      · ring)
end
end TruncatedExterior
