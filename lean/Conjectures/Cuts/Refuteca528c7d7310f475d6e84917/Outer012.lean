import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer004
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer005
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer011
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part002Coords
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part013Pull
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part014Determinant
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part027Expand
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part042JetInverse
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src116

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {M : σ → ℕ} {g : σ} {x y : Fin 2 → σ} {S : Set (σ → W p s K)}
variable {m n q t : ℕ} {w : σ → ℝ} {ρ η : ℝ}
variable {ζ : σ → W p s K} {V : MvPolynomial (Fin 2) ℤ}
variable {F H : WP (Fin 2) s K}

namespace WProbeSite
variable (u : WProbeSite p s q t m n x y g M w ρ η)
include u

theorem finish (hg : W.base (ζ g) ≠ 0) (j d : ℕ) (e : ℝ)
    (hd : j+d ≤ (wProbeCost s q t)) (he : (j:ℝ)+e ≤ (↑(t+(200*q)):ℝ)-1/2)
    (hF : WBox p (![m,n]) ((d:ℝ)*(((p:ℝ)^(s-1)))) F) (hE : Deg (scaledWt p ((w ∘ x))) (e*(((p:ℝ)^(s-1)))) F)
    (hζ : waeval (ζ ∘ x) F ≠ 0)
    (hJ : JetFactor (wCenters p s K x g y (![m,n])) M g ((t+(200*q))*(p^(s-1))) ((((p:ℝ)^(s-1)))/2) (((wProbeCost s q t):ℝ)*(((p:ℝ)^(s-1))))
      (X (g,(0:Fin s))^(j*(p^(s-1))) * waeval (p := p) (fun i => wx (x i)) F)) :
    (WProbe (wCenters p s K x g y (![m,n])) M g w ζ (t+(200*q)) (wProbeCost s q t)) := by
  refine ⟨_,?_,?_,?_,hJ⟩
  · rw [map_mul,map_pow,waeval_X,waeval_waeval_wx]
    exact mul_ne_zero (pow_ne_zero _ (show (ζ g).slot 0 ≠ 0 from hg)) hζ
  · refine ((wBox_base_pow M g (j*(p^(s-1))) u.hg).mul
      (hF.waeval_axes (by positivity) u.hx u.hm)).mono ?_
    rw [Nat.cast_mul,Nat.cast_pow,← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
  · refine ((deg_scaledWt_base_pow w g (j*(p^(s-1))) u.hwg).mul
      (deg_scaledWt_waeval_wx w x hE)).mono ?_
    rw [Nat.cast_mul,Nat.cast_pow,← add_mul]
    exact mul_le_mul_of_nonneg_right he (by positivity)

variable [CharP K p]
theorem direct (hg : W.base (ζ g) ≠ 0)
    (hf : WittSource p (![m,n]) q F)
    (a : Fin 2 × Fin s →₀ ℕ)
    (ha : Finsupp.weight (wt p) a ≤ 4*s*(((p:ℝ)^(s-1))))
    (i : Fin 2 → ℕ) (hi : ∀ j, i j ≤ 4*(![m,n]) j)
    (hne : waeval (ζ ∘ x) (shift (fun j => (i j : W p s K)) (invDeriv p a F)) ≠ 0) :
    (WProbe (wCenters p s K x g y (![m,n])) M g w ζ (t+(200*q)) (wProbeCost s q t)) := by
  apply u.finish hg t (slotFactor s q) (4*q*(1+η)) _ _ _ _ hne
  · have hj := (JetFactor.base_pow (wCenters p s K x g y (![m,n])) M g (t*(p^(s-1))) ((((p:ℝ)^(s-1)))/2)).mul
      (hf.quotient u.hg u.hx u.pos u.hnp u.hm u.hy a ha i hi)
    rw [← Nat.add_mul,zero_add] at hj
    refine hj.mono ?_ le_rfl
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show wQuotCost s q ≤ (wProbeCost s q t) by unfold wProbeCost; omega)
  · unfold wProbeCost wKeepCost
    omega
  · rw [Nat.cast_add]
    linarith [u.simple_rate]
  · exact (hf.box.inv a).shift _
  · exact hf.deg_scaledWt_shift_invDeriv _ _ ((w ∘ x)) (fun i => u.hw (x i)) u.hc

omit [CharP K p] in

theorem corrected (hg : W.base (ζ g) ≠ 0)
    (hF : WBox p (![m,n]) (((wKeepCost s q t):ℝ)*(((p:ℝ)^(s-1)))) F) (hE : Deg (scaledWt p ((w ∘ x))) ((((t:ℝ)-1/2))*(((p:ℝ)^(s-1)))) F)
    (hζ : waeval (ζ ∘ x) F ≠ 0)
    (h : WCorrect (wCenters p s K x g y (![m,n])) M g x (![m,n]) ((w ∘ x)) ζ ((200*q)*(p^(s-1))) ((t+(200*q))*(p^(s-1))) ((((p:ℝ)^(s-1)))/2)
      (((wKeepCost s q t):ℝ)*(((p:ℝ)^(s-1)))) ((((t:ℝ)-1/2))*(((p:ℝ)^(s-1)))) (((wProbeCost s q t):ℝ)*(((p:ℝ)^(s-1)))) F) :
    (WProbe (wCenters p s K x g y (![m,n])) M g w ζ (t+(200*q)) (wProbeCost s q t)) := by
  obtain ⟨U,hU,he,hu,hj⟩ := h
  refine u.finish hg (200*q) (wKeepCost s q t) (((t:ℝ)-1/2)) ?_ ?_ ?_ (hE.sub he) ?_ hj
  · unfold wProbeCost
    omega
  · rw [Nat.cast_add]; linarith
  · rw [sub_eq_add_neg]
    exact hF.add hU.neg
  · rwa [map_sub,hu,sub_zero]

omit u [DecidableEq σ] in
theorem wLift_nonzero (z : Fin 2 → W p s K)
    (h : eval (fun i => W.base (z i)) (MvPolynomial.map (Int.castRingHom K) V) ≠ 0) :
    waeval z (wLift K s (p^(s-1)) (MvPolynomial.map (Int.castRingHom K) V)) ≠ 0 := by
  have he : (waeval z).comp (wLift K s (p^(s-1))) =
      aeval (fun i => W.base (z i)^(p^(s-1))) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,wLift,aeval_X,map_pow,waeval_X,aeval_X,W.base_apply]
  rw [← AlgHom.comp_apply,he,aeval_eq_eval]
  exact eval_int_mapped_base_pow_ne_zero V (fun i => W.base (z i)) h

omit [CharP K p] [DecidableEq σ] [Fact p.Prime] in
theorem wLift_bounds
    (hV : V.degreeOf 0 ≤ cost (wElimCost s q)*m ∧ V.degreeOf 1 ≤ cost (wElimCost s q)*n)
    (he : WeightedMargin m n t V) :
    let G := wLift K s (p^(s-1)) (MvPolynomial.map (Int.castRingHom K) V)
    WBox p (![m,n]) (((wKeepCost s q t):ℝ)*(((p:ℝ)^(s-1)))) G ∧ Deg (scaledWt p ((w ∘ x))) ((((t:ℝ)-1/2))*(((p:ℝ)^(s-1)))) G := by
  have hbox : MvPolynomial.map (Int.castRingHom K) V ∈ box K (cost (wElimCost s q)*m) (cost (wElimCost s q)*n) := by
    apply mem_box_iff.mpr
    exact ⟨degreeOf_le_iff.mpr (fun a h => degreeOf_le_iff.mp hV.1 a (support_map_subset _ _ h)),
      degreeOf_le_iff.mpr (fun a h => degreeOf_le_iff.mp hV.2 a (support_map_subset _ _ h))⟩
  dsimp only
  constructor
  · refine (wLift_box hbox).mono ?_
    rw [Nat.cast_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show cost (wElimCost s q) ≤ (wKeepCost s q t) by unfold wKeepCost; omega)
  · refine (wLift_weightedMargin he (u.pos 0) (u.pos 1) ((w ∘ x))
      (fun i => u.hw (x i)) (u.hc 0) (u.hc 1)).mono ?_
    rw [Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right u.ordinary_rate (by positivity)
end WProbeSite
end Singmaster
end

end Src116

section Src117

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {M : σ → ℕ} {g : σ} {x y : Fin 2 → σ} {S : Set (σ → W p s K)}
variable {m n q t : ℕ} {w : σ → ℝ} {ρ η : ℝ}
variable {ζ : σ → W p s K} {V : MvPolynomial (Fin 2) ℤ}
variable {F H : WP (Fin 2) s K}

namespace WProbeSite
variable (u : WProbeSite p s q t m n x y g M w ρ η)
include u
variable [CharP K p]

theorem term
    (hH : WBox p (![m,n]) (((t+wElimCost s q):ℕ)*(((p:ℝ)^(s-1)))) H)
    (hf : WittSource p (![m,n]) q F)
    (a : Fin 2 × Fin s →₀ ℕ) (ha : Finsupp.weight (wt p) a ≤ 4*s*(((p:ℝ)^(s-1))))
    (i : Fin 2 → ℕ) (hi : ∀ j, i j ≤ 4*(![m,n]) j)
    (hvan : waeval (ζ ∘ x) (shift (fun j => (i j : W p s K)) (invDeriv p a F)) = 0) :
    (WCorrect (wCenters p s K x g y (![m,n])) M g x (![m,n]) ((w ∘ x)) ζ ((200*q)*(p^(s-1))) ((t+(200*q))*(p^(s-1))) ((((p:ℝ)^(s-1)))/2) (((wKeepCost s q t):ℝ)*(((p:ℝ)^(s-1)))) ((((t:ℝ)-1/2))*(((p:ℝ)^(s-1)))) (((wProbeCost s q t):ℝ)*(((p:ℝ)^(s-1))))) (H * shift (fun j => (i j : W p s K)) (invDeriv p a F)) := by
  have hs := witt_split x y g M (![m,n]) u.hx u.pos u.hm u.hg u.hy ((w ∘ x))
    (fun i => ⟨u.hw (x i),u.hv i⟩) u.hc (200*q) t (t+wElimCost s q) hH
  have hc := hs.correct_mul ((hf.box.inv a).shift _)
    (hf.deg_scaledWt_shift_invDeriv _ _ ((w ∘ x)) (fun j => u.hw (x j)) u.hc)
    hvan (hf.quotient u.hg u.hx u.pos u.hnp u.hm u.hy a ha i hi)
  rw [← Nat.add_mul] at hc
  refine hc.mono ?_ ?_ ?_ le_rfl
  · rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show 3*(t+wElimCost s q)+2+slotFactor s q ≤ (wKeepCost s q t) by unfold wKeepCost; omega)
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right u.correction_rate (by positivity)
  · rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show 5*(t+wElimCost s q)+(200*q)+2+wQuotCost s q ≤ (wProbeCost s q t) by unfold wProbeCost; omega)

def Vanishing (m n : ℕ) (z : Fin 2 → W p s K)
    (F : WP (Fin 2) s K) : Prop :=
  ∀ a : Fin 2 × Fin s →₀ ℕ, Finsupp.weight (wt p) a ≤ 4*s*(((p:ℝ)^(s-1))) →
    ∀ i : Fin 2 → ℕ, (∀ j, i j ≤ 4*![m,n] j) →
    waeval z (shift (fun j => (i j : W p s K)) (invDeriv p a F)) = 0

theorem double_term
    (hH : WBox p (![m,n]) (((t+wElimCost s q):ℕ)*(((p:ℝ)^(s-1)))) H)
    (hf : WittSource p (![m,n]) q F) (hvan : Vanishing m n (ζ ∘ x) F)
    (a : Fin 2 × Fin s →₀ ℕ) (ha : Finsupp.weight (wt p) a ≤ 4*s*(((p:ℝ)^(s-1))))
    (i : Fin (3*m) × Fin (3*n)) :
    (WCorrect (wCenters p s K x g y (![m,n])) M g x (![m,n]) ((w ∘ x)) ζ ((200*q)*(p^(s-1))) ((t+(200*q))*(p^(s-1))) ((((p:ℝ)^(s-1)))/2) (((wKeepCost s q t):ℝ)*(((p:ℝ)^(s-1)))) ((((t:ℝ)-1/2))*(((p:ℝ)^(s-1)))) (((wProbeCost s q t):ℝ)*(((p:ℝ)^(s-1))))) (H * wDoubleShift (p:=p) i (invDeriv p a F)) := by
  let j : Fin 2 → ℕ := ![i.1.val,i.2.val]
  have hj : ∀ k, j k ≤ 4*(![m,n]) k := by
    rw [Fin.forall_fin_two]
    change i.1.val ≤ 4*m ∧ i.2.val ≤ 4*n
    omega
  have he : ![(i.1.val : W p s K),(i.2.val : W p s K)] =
      (fun k => (j k : W p s K)) := funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
  rw [wDoubleShift,he]
  exact u.term hH hf a ha j hj (hvan a ha j hj)

theorem residual
    (Z : ℕ → MvPolynomial (Fin 2) K)
    (hZ : ∀ j ≤ t, Z j ∈ box K ((cost (wElimCost s q)+(wElimCost s q)+t)*m) ((cost (wElimCost s q)+(wElimCost s q)+t)*n)) :
    (WCorrect (wCenters p s K x g y (![m,n])) M g x (![m,n]) ((w ∘ x)) ζ ((200*q)*(p^(s-1))) ((t+(200*q))*(p^(s-1))) ((((p:ℝ)^(s-1)))/2) (((wKeepCost s q t):ℝ)*(((p:ℝ)^(s-1)))) ((((t:ℝ)-1/2))*(((p:ℝ)^(s-1)))) (((wProbeCost s q t):ℝ)*(((p:ℝ)^(s-1))))) (wLift K s (p^(s-1)) (wGridResidual m n t Z)) := by
  apply WCorrect.high
  refine (wGridResidual_jetFactor_mul_base_pow x y g M m n (wElimCost s q) t (200*q) u.hx
    (u.hm 0) (u.hm 1) (u.hy 0) (u.hy 1) Z hZ).mono ?_ le_rfl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show cost (wElimCost s q)+(wElimCost s q)+2*t ≤ (wProbeCost s q t) by unfold wProbeCost; omega)

variable [PerfectRing K p]

theorem correction
    (hf : WittSource p (![m,n]) q F) (hvan : Vanishing m n (ζ ∘ x) F)
    (G : MvPolynomial (Fin 2) K)
    (hcert : ∀ B : MvPolynomial (Fin 2) K, B ≠ 0 → B ∈ box K ((wElimCost s q)*m) ((wElimCost s q)*n) →
      Certificate m n (wElimCost s q) t G B) :
    (WCorrect (wCenters p s K x g y (![m,n])) M g x (![m,n]) ((w ∘ x)) ζ ((200*q)*(p^(s-1))) ((t+(200*q))*(p^(s-1))) ((((p:ℝ)^(s-1)))/2) (((wKeepCost s q t):ℝ)*(((p:ℝ)^(s-1)))) ((((t:ℝ)-1/2))*(((p:ℝ)^(s-1)))) (((wProbeCost s q t):ℝ)*(((p:ℝ)^(s-1))))) (wLift K s (p^(s-1)) G) := by
  obtain ⟨B,R,hB,hBdeg,hR,heq⟩ :=
    witt_projection (a:=slotFactor s q) u.hp hf.ne hf.box
  have hBbox : B ∈ box K ((wElimCost s q)*m) ((wElimCost s q)*n) := mem_box_iff.mpr ⟨hBdeg 0,hBdeg 1⟩
  obtain ⟨U,Z,hU,hZ,he⟩ :=
    exists_witt_double_certificate (p:=p) (hcert B hB hBbox) F _ R heq
  rw [he]
  apply WCorrect.add (u.residual Z hZ)
  apply WCorrect.sum
  intro i _
  apply WCorrect.sum
  intro a ha
  have hw := (Finset.mem_filter.mp ha).2
  have hb := wDoubleCoeff_box_standard (A:=(wElimCost s q)) i (hU i) (hR a)
  rw [← Nat.cast_add] at hb
  exact u.double_term hb hf hvan a hw i

theorem probe
    (hg : W.base (ζ g) ≠ 0)
    (hV : V.degreeOf 0 ≤ cost (wElimCost s q)*m ∧ V.degreeOf 1 ≤ cost (wElimCost s q)*n)
    (he : WeightedMargin m n t V)
    (hζ : eval (fun i => W.base (ζ (x i))) (MvPolynomial.map (Int.castRingHom K) V) ≠ 0)
    (hcert : ∀ B : MvPolynomial (Fin 2) K, B ≠ 0 → B ∈ box K ((wElimCost s q)*m) ((wElimCost s q)*n) →
      Certificate m n (wElimCost s q) t (MvPolynomial.map (Int.castRingHom K) V) B) :
    (WProbe (wCenters p s K x g y (![m,n])) M g w ζ (t+(200*q)) (wProbeCost s q t)) := by
  obtain ⟨f,hf⟩ := exists_witt_source K p u.scale.hs u.scale.hq u.hn
    u.scale.tax u.scale.energy u.scale.scale
  by_cases h : Vanishing m n (ζ ∘ x) f
  · obtain ⟨hb,hd⟩ := u.wLift_bounds (K:=K) hV he
    exact u.corrected hg hb hd (wLift_nonzero (ζ ∘ x) hζ) (u.correction hf h _ hcert)
  · unfold Vanishing at h
    push Not at h
    obtain ⟨a,ha,i,hi,hne⟩ := h
    exact u.direct hg hf a ha i hi hne

end WProbeSite
end Singmaster
end

end Src117

section Src118

noncomputable section
namespace Singmaster
open MvPolynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

private def retractCoeff : E →ₗ[K] K := (Algebra.linearMap K E).leftInverse

private theorem retractCoeff_map (a : K) :
    retractCoeff (algebraMap K E a) = a := by
  exact LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap K E))) a

private def retractPoly {σ : Type*} : MvPolynomial σ E →+ MvPolynomial σ K :=
  AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom (retractCoeff (K := K) (E := E)).toAddMonoidHom).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

private theorem retractPoly_coeff {σ : Type*} (F : MvPolynomial σ E) (a : σ →₀ ℕ) :
    AddMonoidAlgebra.coeff (retractPoly F : MvPolynomial σ K) a = retractCoeff (AddMonoidAlgebra.coeff F a) := rfl

private theorem retractPoly_map {σ : Type*} (F : MvPolynomial σ K) :
    retractPoly (MvPolynomial.map (algebraMap K E) F) = F := by
  apply MvPolynomial.ext
  intro a
  rw [retractPoly_coeff,coeff_map,retractCoeff_map]

private theorem retractPoly_mul_map {σ : Type*} (F : MvPolynomial σ E) (G : MvPolynomial σ K) :
    retractPoly (F * MvPolynomial.map (algebraMap K E) G) = retractPoly F * G := by
  classical
  apply MvPolynomial.ext
  intro a
  rw [retractPoly_coeff,coeff_mul,coeff_mul,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_map,retractPoly_coeff,mul_comm (AddMonoidAlgebra.coeff F i.1),← Algebra.smul_def,map_smul]
  exact mul_comm _ _

private theorem map_gridFactor (i : Fin 2) (n : ℕ) :
    MvPolynomial.map (algebraMap K E) (gridFactor K i n) = gridFactor E i n := by
  simp only [gridFactor,map_prod,map_sub,MvPolynomial.map_X,map_natCast]

private theorem map_shift₂ (x y : K) (B : MvPolynomial (Fin 2) K) :
    MvPolynomial.map (algebraMap K E) (shift₂ x y B) =
      shift₂ (algebraMap K E x) (algebraMap K E y) (MvPolynomial.map (algebraMap K E) B) := by
  let H : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) E := MvPolynomial.map (algebraMap K E)
  have he : H.comp (shift₂ x y).toRingEquiv.toRingHom =
      (shift₂ (algebraMap K E x) (algebraMap K E y)).toRingEquiv.toRingHom.comp H := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [H]
    · intro i
      fin_cases i <;> simp [H]
  exact DFunLike.congr_fun he B

private theorem map_gridShifts (m n : ℕ) (B : MvPolynomial (Fin 2) K)
    (i : Fin (3*m) × Fin (3*n)) :
    MvPolynomial.map (algebraMap K E) (gridShifts m n B i) =
      gridShifts m n (MvPolynomial.map (algebraMap K E) B) i := by
  simp [gridShifts,map_shift₂]

private theorem map_box {m n : ℕ} {B : MvPolynomial (Fin 2) K} (hB : B ∈ box K m n) :
    MvPolynomial.map (algebraMap K E) B ∈ box E m n := by
  obtain ⟨hx,hy⟩ := mem_box_iff.mp hB
  exact mem_box_iff.mpr
    ⟨degreeOf_le_iff.mpr (fun a ha => degreeOf_le_iff.mp hx a (support_map_subset _ _ ha)),
     degreeOf_le_iff.mpr (fun a ha => degreeOf_le_iff.mp hy a (support_map_subset _ _ ha))⟩

private theorem retract_box {m n : ℕ} {B : MvPolynomial (Fin 2) E} (hB : B ∈ box E m n) :
    retractPoly B ∈ box K m n := by
  obtain ⟨hx,hy⟩ := mem_box_iff.mp hB
  have hs : (retractPoly B : MvPolynomial (Fin 2) K).support ⊆ B.support := by
    intro a ha
    apply mem_support_iff.mpr
    intro hzero
    exact mem_support_iff.mp ha (by rw [retractPoly_coeff,hzero,map_zero])
  exact mem_box_iff.mpr
    ⟨degreeOf_le_iff.mpr (fun a ha => degreeOf_le_iff.mp hx a (hs ha)),
     degreeOf_le_iff.mpr (fun a ha => degreeOf_le_iff.mp hy a (hs ha))⟩

theorem Certificate.descend {m n A M : ℕ} {V B : MvPolynomial (Fin 2) K}
    (h : Certificate m n A M (MvPolynomial.map (algebraMap K E) V)
      (MvPolynomial.map (algebraMap K E) B)) : Certificate m n A M V B := by
  obtain ⟨U,Z,hU,hZ,he⟩ := h
  refine ⟨fun i => retractPoly (U i), fun j => retractPoly (Z j),
    fun i => retract_box (hU i), fun j hj => retract_box (hZ j hj), ?_⟩
  have h' := congrArg (retractPoly (K:=K) (E:=E)) he
  rw [retractPoly_map,map_add,map_sum,map_sum] at h'
  rw [h']
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [← map_gridShifts, retractPoly_mul_map]
  · apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm _ (Z j), ← map_gridFactor (K:=K) (E:=E), ← map_gridFactor (K:=K) (E:=E), ← map_pow, ← map_pow, ← map_mul,
      retractPoly_mul_map, mul_comm]

theorem universal_certificate_finite {m n A : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ha : 0 < A) (hm : 2*A < m) (hmn : m ≤ n) (hp : 10*n^2 < p)
    (B : MvPolynomial (Fin 2) K) (hB : B ≠ 0) (hbox : B ∈ box K (A*m) (A*n))
    (M : ℕ) : Certificate m n A M (multiplier K m n A) B := by
  let E := RatFunc K
  let _ : Infinite E := Infinite.of_injective (algebraMap (Polynomial K) (RatFunc K))
    (RatFunc.algebraMap_injective K)
  let _ : CharP E p := charP_of_injective_algebraMap' K p
  let B' := MvPolynomial.map (algebraMap K E) B
  have hB' : B' ≠ 0 := by
    intro he
    apply hB
    exact MvPolynomial.map_injective _ (RingHom.injective (algebraMap K E)) (he.trans (map_zero _).symm)
  have hh : Certificate m n A M (multiplier E m n A) B' :=
    universal_certificate p ha hm hmn hp B' hB' (map_box hbox) M
  apply Certificate.descend (E := E)
  rw [map_multiplier]
  exact hh

theorem universal_grid_finite
    {w t a b k l A m n D : ℕ}
    (h : Conflict w t (a,k) (b,l)) (ha : 0 < A)
    (hm : 2*A < m) (hmn : m ≤ n) (hn : n ≤ D*l)
    (hw : 3*(2+2*((A+A)*(2*D)+A+A)) < w) :
    ∃ V : MvPolynomial (Fin 2) ℤ,
      (V.degreeOf 0 ≤ cost A*m ∧ V.degreeOf 1 ≤ cost A*n) ∧
      (∀ M : ℕ, 2*cost A < M → WeightedMargin m n M V) ∧
      (∀ u v : ℕ, u ≤ D*l → v ≤ D*l →
        eval (fun i : Fin 2 => if i=0 then (a:ℤ)+u else (b:ℤ)+v) V ≠ 0) ∧
      ∀ (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharP K p],
      10*n^2 < p → A*(a+b+4*(D*l)) < p →
      (∀ u v : ℕ, u ≤ D*l → v ≤ D*l →
        MvPolynomial.map (Int.castRingHom K) V ∉ pointIdeal ((a:K)+u) ((b:K)+v)) ∧
      ∀ B : MvPolynomial (Fin 2) K, B ≠ 0 → B ∈ box K (A*m) (A*n) →
        ∀ M : ℕ, Certificate m n A M (MvPolynomial.map (Int.castRingHom K) V) B := by
  refine ⟨multiplier ℤ m n A,multiplier_integral_degree m n A,
    fun _ hM => multiplier_margin hM,
    fun _ _ hu hv => multiplier_eval_int_ne_zero h ha hmn hn hu hv hw,?_⟩
  intro p _ K _ _ hp hp'
  rw [map_multiplier]
  exact ⟨fun _ _ hu hv => multiplier_not_mem_pointIdeal h ha hmn hn hu hv hw hp',
    fun B hB hbox M => universal_certificate_finite p ha hm hmn hp B hB hbox M⟩

end Singmaster
end

end Src118

section Src119

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {M : σ → ℕ} {g : σ} {x y : Fin 2 → σ} {S : Set (σ → W p s K)}
variable {m n q t : ℕ} {w : σ → ℝ} {ρ η : ℝ}
variable {ζ : σ → W p s K} {V : MvPolynomial (Fin 2) ℤ}
variable {F H : WP (Fin 2) s K}

open OAI.NumberTheory.ABC.Zero (jump double_le_jump)
omit [Fact p.Prime] [NeZero s] in
theorem WittScale.elim_pos (h : WittScale s q) : 0 < (wElimCost s q) := by
  have hs : 0 < s := lt_of_lt_of_le (by decide) h.hs
  have hq := h.hq
  have h0 : 0 < slotFactor s q := by unfold slotFactor; positivity
  unfold wElimCost
  cases s-1 with
  | zero => exact h0
  | succ l =>
    rw [elimCost]
    have hj : ∀ i, 0 < i → 0 < jump i :=
      fun i hi => lt_of_lt_of_le (by omega) (double_le_jump i)
    exact Nat.add_pos_left (hj _ (hj _ h0)) _

namespace WProbeSite
variable [CharP K p] [PerfectRing K p]
variable (u : WProbeSite p s q t m n x y g M w ρ η)
include u

theorem of_conflict {a a' k l L j T i i' : ℕ}
    (h : Conflict j T (a,k) (a',l))
    (hm : 2*(wElimCost s q) < m) (hmn : m ≤ n) (hn : n ≤ L*l)
    (hj : 3*(2+2*(((wElimCost s q)+(wElimCost s q))*(2*L)+(wElimCost s q)+(wElimCost s q))) < j)
    (hsize : 10*n^2 < p) (hchar : (wElimCost s q)*(a+a'+4*(L*l)) < p)
    (hi : i ≤ L*l) (hi' : i' ≤ L*l)
    (hz : W.base (ζ (x 0)) = (a:K)+i)
    (hz' : W.base (ζ (x 1)) = (a':K)+i')
    (hg : W.base (ζ g) ≠ 0) : (WProbe (wCenters p s K x g y (![m,n])) M g w ζ (t+(200*q)) (wProbeCost s q t)) := by
  obtain ⟨G,hG,hmargin,_,hall⟩ := universal_grid_finite h u.scale.elim_pos hm hmn hn hj
  obtain ⟨hne,hcert⟩ := hall p K hsize hchar
  refine u.probe hg hG (hmargin t u.large) ?_ (fun B hB hb => hcert B hB hb t)
  have he : (fun j => W.base (ζ (x j))) =
      (fun j : Fin 2 => if j = 0 then (a:K)+i else (a':K)+i') :=
    funext (Fin.forall_fin_two.mpr ⟨hz,hz'⟩)
  rw [he]
  exact hne i i' hi hi'

end WProbeSite

theorem WProbe.pair {j c : ℕ}
    (h : WProbe S M g w ζ j c) (hg : 1 ≤ M g) (hz : ζ ∈ S) :
    ∃ f h L : WP σ s K,
      h = X (g,(0:Fin s))^(j*(p^(s-1))) * L ∧
      waeval ζ f ≠ 0 ∧ waeval ζ h = waeval ζ f ∧
      (∀ z ∈ S, Jet z ((((p:ℝ)^(s-1)))/2) f h) ∧
      Deg (scaledWt p w) (((j:ℝ)-1/2)*(((p:ℝ)^(s-1)))) f ∧
      WBox p M ((c:ℝ)*(((p:ℝ)^(s-1)))) f ∧ WBox p M ((j+c:ℝ)*(((p:ℝ)^(s-1)))) h ∧ WBox p M ((c:ℝ)*(((p:ℝ)^(s-1)))) L := by
  obtain ⟨f,hζ,hf,hd,L,hL,hjet⟩ := h
  refine ⟨f,_,L,rfl,hζ,((hjet ζ hz).waeval (by positivity)).symm,hjet,hd,hf,?_,hL⟩
  simpa only [Nat.cast_mul,Nat.cast_pow,add_mul] using
    (wBox_base_pow M g (j*(p^(s-1))) hg).mul hL

theorem witt_representatives [CharP K p] [PerfectRing K p]
    (u : WProbeSite p s q t m n x y g M w ρ η)
    {a a' k l L j T i i' : ℕ}
    (h : Conflict j T (a,k) (a',l))
    (hm : 2*(wElimCost s q) < m) (hmn : m ≤ n) (hn : n ≤ L*l)
    (hj : 3*(2+2*(((wElimCost s q)+(wElimCost s q))*(2*L)+(wElimCost s q)+(wElimCost s q))) < j)
    (hsize : 10*n^2 < p) (hchar : (wElimCost s q)*(a+a'+4*(L*l)) < p)
    (hi : i ≤ L*l) (hi' : i' ≤ L*l)
    (hz : W.base (ζ (x 0)) = (a:K)+i)
    (hz' : W.base (ζ (x 1)) = (a':K)+i')
    (hg : W.base (ζ g) ≠ 0) (hζ : ζ ∈ (wCenters p s K x g y (![m,n]))) :
    ∃ f h L' : WP σ s K,
      h = X (g,(0:Fin s))^((t+(200*q))*(p^(s-1))) * L' ∧
      waeval ζ f ≠ 0 ∧ waeval ζ h = waeval ζ f ∧
      (∀ z ∈ (wCenters p s K x g y (![m,n])), Jet z ((((p:ℝ)^(s-1)))/2) f h) ∧
      Deg (scaledWt p w) (((↑(t+(200*q)):ℝ)-1/2)*(((p:ℝ)^(s-1)))) f ∧
      WBox p M (((wProbeCost s q t):ℝ)*(((p:ℝ)^(s-1)))) f ∧ WBox p M ((↑(t+(200*q))+(wProbeCost s q t):ℝ)*(((p:ℝ)^(s-1)))) h ∧
      WBox p M (((wProbeCost s q t):ℝ)*(((p:ℝ)^(s-1)))) L' :=
  (u.of_conflict h hm hmn hn hj hsize hchar hi hi' hz hz' hg).pair u.hg hζ

end Singmaster
end

end Src119

section Src120

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators

variable {σ : Type*} [Fintype σ] {s : ℕ} [NeZero s]

def baseQuotExps (P : ℕ) (a : σ × Fin s →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => a (i,0) / P)

def baseRemExps (P : ℕ) (a : σ × Fin s →₀ ℕ) : σ × Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if i.2 = 0 then a i % P else a i)

@[simp] theorem baseQuotExps_apply (P : ℕ) (a : σ × Fin s →₀ ℕ) (i : σ) :
    baseQuotExps P a i = a (i,0)/P := by simp [baseQuotExps]

@[simp] theorem baseRemExps_apply (P : ℕ) (a : σ × Fin s →₀ ℕ) (i : σ × Fin s) :
    baseRemExps P a i = if i.2 = 0 then a i % P else a i := by simp [baseRemExps]

omit [Fintype σ] in
private theorem base_encode_injective : Function.Injective (fun i : σ => (i,(0:Fin s))) :=
  fun _ _ he => congrArg Prod.fst he

theorem monomial_eq_base_rem_mul_quot {K : Type*} [CommRing K] (P : ℕ)
    (a : σ × Fin s →₀ ℕ) (c : K) :
    monomial a c = monomial (baseRemExps P a) c *
      aeval (fun i => (X (i,(0:Fin s)) : WP σ s K)^P) (monomial (baseQuotExps P a) (1:K)) := by
  have hh : aeval (fun i => (X (i,(0:Fin s)) : WP σ s K)^P) =
      (rename (fun i => (i,(0:Fin s)))).comp (expand P) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  rw [hh, AlgHom.comp_apply, expand_monomial, rename_monomial, monomial_mul_monomial, mul_one]
  apply congrArg (fun m => monomial m c)
  apply Finsupp.ext
  rintro ⟨i,j⟩
  by_cases hj : j = 0
  · subst j
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective base_encode_injective]
    simpa [nsmul_eq_mul] using (Nat.mod_add_div (a (i,0)) P).symm
  · have hnr : (i,j) ∉ Set.range (fun i : σ => (i,(0:Fin s))) := by
      rintro ⟨x,hx⟩
      exact hj (congrArg Prod.snd hx).symm
    rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hnr]
    simp [hj]

private theorem weight_as_sum_real {η : Type*} [Fintype η] [DecidableEq η]
    (w : η → ℝ) (a : η →₀ ℕ) : Finsupp.weight w a = ∑ i, (a i:ℝ)*w i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [nsmul_eq_mul]

theorem weight_energy_baseRemExps (p P : ℕ) (a : σ × Fin s →₀ ℕ) :
    Finsupp.weight (energy p) (baseRemExps P a) = Finsupp.weight (energy p) a := by
  classical
  rw [weight_as_sum_real, weight_as_sum_real]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  by_cases hj : j = 0
  · subst j
    simp [energy]
  · simp [hj]

theorem weight_wt_baseRemExps_le (p P : ℕ) (hP : 0 < P) (a : σ × Fin s →₀ ℕ) :
    Finsupp.weight (wt p) (baseRemExps P a) ≤
      Finsupp.weight (energy p) a + (Fintype.card σ : ℝ)*(P-1:ℕ) := by
  classical
  rw [weight_as_sum_real, weight_as_sum_real]
  have hm : (∑ i : σ × Fin s, (if i.2 = 0 then ((P-1:ℕ):ℝ) else 0)) =
      (Fintype.card σ : ℝ)*(P-1:ℕ) := by
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq', nsmul_eq_mul]
  rw [← hm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  rintro ⟨i,j⟩ _
  by_cases hj : j = 0
  · subst j
    have hmod : (a (i,0)) % P ≤ P-1 := by have := Nat.mod_lt (a (i,0)) hP; omega
    simpa [wt,energy] using (Nat.cast_le.mpr hmod : (((a (i,0)) % P : ℕ):ℝ) ≤ (P-1:ℕ))
  · simp only [baseRemExps_apply, hj, ite_false, add_zero]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hj' : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
    have hj'' : (1:ℝ) ≤ (j.val:ℝ) := by exact_mod_cast hj'
    change (p:ℝ)^j.val ≤ (j.val:ℝ)*(p:ℝ)^j.val
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hj'' (pow_nonneg (Nat.cast_nonneg _) _)

theorem weight_baseQuotExps_scaledWt (p P : ℕ) (a : σ × Fin s →₀ ℕ)
    (v : σ → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (P:ℝ) * Finsupp.weight v (baseQuotExps P a) ≤
      Finsupp.weight (scaledWt p v) a := by
  classical
  rw [weight_as_sum_real, weight_as_sum_real, Finset.mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  have hdiv : (P:ℝ) * (baseQuotExps P a i : ℝ) ≤ (a (i,0):ℝ) := by
    rw [baseQuotExps_apply, ← Nat.cast_mul]
    exact Nat.cast_le.mpr (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
  calc
    _ ≤ (a (i,0):ℝ)*v i := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hdiv (hv i)
    _ = (a (i,0):ℝ)*scaledWt p v (i,0) := by simp [scaledWt,wt]
    _ ≤ ∑ j : Fin s, (a (i,j):ℝ)*scaledWt p v (i,j) :=
      Finset.single_le_sum (f := fun j : Fin s => (a (i,j):ℝ)*scaledWt p v (i,j))
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (scaledWt_nonneg p hv (i,j)))
        (Finset.mem_univ (0:Fin s))

end Singmaster
end

end Src120

section Src121

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open Finsupp (weight)

variable {σ K ι : Type*} [Field K] {p s : ℕ}
variable {v : ι → σ → ℝ} {td : ι → ℝ} {d wd : ℝ} {J : ℕ}
variable {h a : MvPolynomial σ K}
variable {Φ Ψ : Mixed σ s K}

def WEncoded (p : ℕ) [Fact p.Prime] [NeZero s] (d : ℝ) (J : ℕ)
    (h : MvPolynomial σ K) (wd : ℝ) (v : ι → σ → ℝ) (td : ι → ℝ)
    (Φ : Mixed σ s K) : Prop :=
  ∃ B : Mixed σ s K, WittDeg p wd B ∧ (∀ i, Deg (v i) (td i) B) ∧
    ∀ z : σ → W p s K, Rect z d J
      (ordShift (center z) (ordinary h * B)) (ordShift (center z) Φ)

theorem wDeg_ordinary {f : MvPolynomial σ K} {w : σ → ℝ} (hf : Deg w d f) :
    Deg w d (ordinary f : Mixed σ s K) :=
  fun k hk => hf k (support_map_subset _ _ hk)

theorem wDeg_disp (U : σ → WP σ s K) {w : σ → ℝ} (h : ∀ i, 0 ≤ w i)
    (k : σ →₀ ℕ) :
    Deg w (weight w k) (disp U k) := by
  simp only [disp,Finsupp.prod,Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul]
  exact Deg.prod (fun i _ => ((Deg.C (h i)).sub (Deg.X le_rfl)).pow _)

variable [Fact p.Prime] [NeZero s]

namespace WEncoded

theorem of_zero
    (hΦ : ∀ z : σ → W p s K, Rect z d J (ordShift (center z) Φ) 0) :
    WEncoded p d J h wd v td Φ := by
  refine ⟨0,WittDeg.zero,fun _ => Deg.zero,?_⟩
  intro z
  rw [mul_zero,map_zero]
  exact (hΦ z).symm

theorem zero : WEncoded p d J h wd v td (0 : Mixed σ s K) :=
  of_zero (fun _ => by rw [map_zero]; exact Rect.refl _)

theorem add (hΦ : WEncoded p d J h wd v td Φ) (hΨ : WEncoded p d J h wd v td Ψ) :
    WEncoded p d J h wd v td (Φ+Ψ) := by
  obtain ⟨B,hB,hb,hu⟩ := hΦ
  obtain ⟨A,hA,ha,hv⟩ := hΨ
  refine ⟨B+A,hB.add hA,fun i => (hb i).add (ha i),fun z => ?_⟩
  rw [mul_add,map_add,map_add]
  exact (hu z).add (hv z)

theorem sum {τ : Type*} {t : Finset τ} {a : τ → Mixed σ s K}
    (ha : ∀ i ∈ t, WEncoded p d J h wd v td (a i)) :
    WEncoded p d J h wd v td (∑ i ∈ t, a i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero ha

end WEncoded

omit [Fact p.Prime] [NeZero s] in
theorem wDiv_hasse_power (g r : MvPolynomial σ K) (j T : ℕ) (hj : 0 < j) (hT : 2*J ≤ T)
    (k : σ →₀ ℕ) (hk : k.degree ≤ 2*J) :
    g^(j*(T-2*J)) ∣ hasse k (g^(j*(T-2*J)) * g^(j*(2*J)) * r) := by
  have hd := Residual.dvd_hasse_prod_pow_mul ({()} : Finset Unit) (fun _ => g)
    (fun _ => j*T) r k hk
  simp only [Finset.prod_singleton] at hd
  rw [← pow_add,← Nat.mul_add,Nat.sub_add_cancel hT]
  apply dvd_trans _ hd
  apply pow_dvd_pow
  rw [Nat.mul_sub]
  exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_left _ hj) _

variable [CharP K p]

theorem wEncoded_term {m : WP σ s K} {w : ℝ} {r : MvPolynomial σ K}
    (hd : d < P p s * (J + 1))
    (hm : Deg (wt p) w m)
    (hw : w + P p s * (2 * J) ≤ wd)
    (hv : ∀ i j, 0 ≤ v i j)
    (hdiv : ∀ k : σ →₀ ℕ, k.degree ≤ 2*J → ∃ b,
      hasse k (h*r) = h*b ∧ ∀ i, Deg (v i) (td i - weight (v i) k) b) :
    WEncoded p d J h wd v td (C (m * aeval (basePow p s) (h*r))) := by
  rw [map_mul,taylor,Finset.mul_sum]
  apply WEncoded.sum
  intro k _
  rw [← mul_assoc]
  by_cases hk : k.degree ≤ 2*J
  · obtain ⟨b,hb,he⟩ := hdiv k hk
    rw [hb,map_mul,mul_left_comm,mul_assoc]
    refine ⟨_,?_,?_,fun _ => Rect.refl _⟩
    · refine (((WittDeg.C hm).mul (.ordinary b)).mul (degree_displacement k)).mono ?_
      rw [add_zero]
      exact le_trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) P_nonneg)) hw
    · intro i
      have hc : Deg (v i) 0 (C m) := Deg.C le_rfl
      have hh := (hc.mul (wDeg_ordinary (s:=s) (he i))).mul
        (wDeg_disp (basePow p s) (hv i) k)
      rwa [zero_add,sub_add_cancel] at hh
  · apply WEncoded.of_zero
    intro z
    rw [map_mul]
    refine ((rect_displacement z hd (lt_of_not_ge hk)).mul_left _).trans ?_
    rw [mul_zero]
    exact Rect.refl _

end Singmaster
end

end Src121

section Src122

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
open Finsupp (weight)

variable {σ K : Type*} [Field K]

theorem deg_hasse {w : σ → ℝ} {d : ℝ} {f : MvPolynomial σ K}
    (hf : Deg w d f) (k : σ →₀ ℕ) : Deg w (d-weight w k) (hasse k f) := by
  intro a ha
  have h := hf (a+k) (mem_support_of_mem_support_hasse ha)
  change weight w (a+k) ≤ d at h
  rw [map_add] at h
  exact le_sub_iff_add_le.mpr h

theorem keep_weight_mul_top {w : σ → ℝ} {d e : ℝ} {f g : MvPolynomial σ K}
    (hf : Deg w d f) (hg : Deg w e g) :
    keep (fun a => weight w a = d+e) (f*g) =
      keep (fun a => weight w a = d) f * keep (fun a => weight w a = e) g := by
  classical
  apply MvPolynomial.ext
  intro a
  rw [coeff_keep, coeff_mul, coeff_mul]
  have hanti {u : (σ →₀ ℕ) × (σ →₀ ℕ)} (hu : u ∈ Finset.antidiagonal a) :
      weight w u.1 + weight w u.2 = weight w a := by
    rw [← map_add, Finset.mem_antidiagonal.mp hu]
  split
  · rename_i ha
    apply Finset.sum_congr rfl
    intro u hu
    simp only [coeff_keep]
    by_cases hfu : f.coeff u.1 = 0
    · simp [hfu]
    by_cases hgu : g.coeff u.2 = 0
    · simp [hgu]
    have hfd : weight w u.1 ≤ d := hf _ (mem_support_iff.mpr hfu)
    have hgd : weight w u.2 ≤ e := hg _ (mem_support_iff.mpr hgu)
    have hsum := hanti hu
    have h1 : weight w u.1 = d := by linarith
    have h2 : weight w u.2 = e := by linarith
    simp [h1,h2]
  · rename_i ha
    symm
    apply Finset.sum_eq_zero
    intro u hu
    rw [coeff_keep,coeff_keep]
    by_cases h1 : weight w u.1 = d
    · have h2 : weight w u.2 ≠ e := fun h => ha ((hanti hu).symm.trans (by rw [h1,h]))
      simp only [h2,ite_false,mul_zero]
    · simp only [h1,ite_false,zero_mul]

theorem deg_of_mul_left_top {w : σ → ℝ} {d e : ℝ} {h q : MvPolynomial σ K}
    (hh : Deg w e h) (htop : ∃ a ∈ h.support, weight w a = e)
    (hq : Deg w d (h*q)) : Deg w (d-e) q := by
  classical
  by_cases hq0 : q = 0
  · rw [hq0]; exact Deg.zero
  obtain ⟨a,ha,hwa⟩ := htop
  obtain ⟨b,hb,hwb⟩ := Finset.exists_max_image q.support (weight w)
    (support_nonempty.mpr hq0)
  have hnt : keep (fun u => weight w u = e) h ≠ 0 :=
    support_nonempty.mp ⟨a,mem_support_keep.mpr ⟨ha,hwa⟩⟩
  have hnq : keep (fun u => weight w u = weight w b) q ≠ 0 :=
    support_nonempty.mp ⟨b,mem_support_keep.mpr ⟨hb,rfl⟩⟩
  have hk := keep_weight_mul_top hh hwb
  have hne : keep (fun u => weight w u = e+weight w b) (h*q) ≠ 0 :=
    hk ▸ mul_ne_zero hnt hnq
  obtain ⟨m,hm⟩ := support_nonempty.mpr hne
  obtain ⟨hms,hmw⟩ := mem_support_keep.mp hm
  have hhq := hq m hms
  change weight w m ≤ d at hhq
  change weight w m = e + weight w b at hmw
  rw [hmw] at hhq
  intro u hu
  exact (hwb u hu).trans (by linarith)

theorem deg_hasse_quot {w : σ → ℝ} {d : ℝ} {h Q q : MvPolynomial σ K}
    {k : σ →₀ ℕ} (hmul : hasse k (h*Q) = h*q) (h₀ : h ≠ 0)
    (hQ : Deg w d Q) : Deg w (d-weight w k) q := by
  classical
  obtain ⟨a,ha,hta⟩ := Finset.exists_max_image h.support (weight w)
    (support_nonempty.mpr h₀)
  have hh : Deg w (weight w a) h := hta
  have h := deg_hasse (hh.mul hQ) k
  rw [hmul] at h
  have h' := deg_of_mul_left_top hh ⟨a,ha,rfl⟩ h
  convert h' using 1
  ring

end Singmaster
end

end Src122

section Src123

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open Finsupp (weight)

variable {σ K ι : Type*} [Field K] {p s : ℕ}
variable {v : ι → σ → ℝ} {td : ι → ℝ} {d wd : ℝ} {J : ℕ}
variable {h a : MvPolynomial σ K}
variable {Φ Ψ : Mixed σ s K}
variable [Fact p.Prime] [NeZero s] [CharP K p] [Fintype σ]
variable {E : ℝ} {M : ι → ℝ} {R : WP σ s K}

theorem wEncoded_residual
    (hd : d < P p s * (J+1))
    (hE : Deg (energy p) E R)
    (hv : ∀ i j, 0 ≤ v i j)
    (hM : ∀ i, Deg (scaledWt p (v i)) (M i * P p s) R)
    (ht : ∀ i, Deg (v i) (td i - M i) a)
    (hw : E + Fintype.card σ * P p s + P p s * (2*J) ≤ wd)
    (hdiv : ∀ (q : MvPolynomial σ K) (k : σ →₀ ℕ), k.degree ≤ 2*J →
      h ∣ hasse k (h*a*q)) :
    WEncoded p d J h wd v td (C (aeval (basePow p s) (h*a) * R)) := by
  by_cases hh : h = 0
  · rw [hh,zero_mul,map_zero,zero_mul,map_zero]
    exact WEncoded.zero
  rw [R.as_sum,Finset.mul_sum,map_sum]
  apply WEncoded.sum
  intro m hm
  rw [monomial_eq_base_rem_mul_quot (p^(s-1))]
  change WEncoded _ _ _ _ _ _ _ (C (_ * (_ * aeval (basePow p s) _)))
  rw [mul_left_comm,← map_mul,mul_assoc h]
  refine wEncoded_term hd (Deg.monomial ?_) hw hv ?_
  · have hP : 0 < p^(s-1) := pow_pos (Fact.out : p.Prime).pos _
    refine (weight_wt_baseRemExps_le p _ hP m).trans (add_le_add (hE m hm) ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold P
    rw [← Nat.cast_pow]
    exact Nat.cast_le.mpr (Nat.sub_le _ _)
  · intro k hk
    obtain ⟨b,hb⟩ := hdiv (monomial (baseQuotExps (p^(s-1)) m) 1) k hk
    rw [mul_assoc h] at hb
    refine ⟨b,hb,fun i => deg_hasse_quot hb hh ?_⟩
    have hQ : weight (v i) (baseQuotExps (p^(s-1)) m) ≤ M i := by
      apply le_of_mul_le_mul_left _ (P_pos (p:=p) (s:=s))
      rw [mul_comm _ (M i)]
      have hl := weight_baseQuotExps_scaledWt p (p^(s-1)) m (v i) (hv i)
      rw [Nat.cast_pow] at hl
      exact hl.trans (hM i m hm)
    have he := (ht i).mul (Deg.monomial (r:=(1:K)) hQ)
    rwa [sub_add_cancel] at he

theorem wEncoded_first
    (hd : d < P p s * (J+1))
    (hE : Deg (energy p) E R)
    (hv : ∀ i j, 0 ≤ v i j)
    (hM : ∀ i, Deg (scaledWt p (v i)) (td i * P p s) R)
    (hw : E + Fintype.card σ * P p s + P p s * (2*J) ≤ wd) :
    WEncoded p d J 1 wd v td (C R) := by
  have ht : ∀ i, Deg (v i) (td i - td i) (1 : MvPolynomial σ K) :=
    fun _ => Deg.one (by rw [sub_self])
  simpa only [one_mul,map_one] using wEncoded_residual (h:=1) hd hE hv hM ht hw
    (fun _ _ _ => one_dvd _)

theorem wEncoded_second {g : MvPolynomial σ K} {j T : ℕ}
    (hj : 0 < j) (hT : 2*J ≤ T)
    (hd : d < P p s * (J+1))
    (hE : Deg (energy p) E R)
    (hv : ∀ i l, 0 ≤ v i l)
    (hM : ∀ i, Deg (scaledWt p (v i)) (M i * P p s) R)
    (ht : ∀ i, Deg (v i) (td i - M i) (g^(j*(2*J))))
    (hw : E + Fintype.card σ * P p s + P p s * (2*J) ≤ wd) :
    WEncoded p d J (g^(j*(T-2*J))) wd v td
      (C (aeval (basePow p s) (g^(j*T)) * R)) := by
  have he := wEncoded_residual (h:=g^(j*(T-2*J))) hd hE hv hM ht hw
    (fun q => wDiv_hasse_power g q j T hj hT)
  rwa [← pow_add,← Nat.mul_add,Nat.sub_add_cancel hT] at he

end Singmaster
end

end Src123

section Src124

noncomputable section
namespace Singmaster

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} [CommRing K] {p s : ℕ}

def wPhi₁ (T J : ℕ) (f h : WP σ s K) : WP σ s K :=
  ∑ u ∈ Finset.range (2*J+1), C (T.choose u : K) * f^(T-u) * (h-f)^u

theorem jet_wPhi₁ [Fact p.Prime] {f h : WP σ s K} {ζ : σ → W p s K}
    {P : ℝ} (hP : 0 ≤ P) {T J : ℕ} (hJT : 2*J ≤ T) (hj : Jet ζ (P/2) f h) :
    Jet ζ ((J:ℝ)*P) (wPhi₁ T J f h) (h^T) := by
  classical
  let term (u : ℕ) := C (T.choose u : K) * f^(T-u) * (h-f)^u
  have hsub : Finset.range (2*J+1) ⊆ Finset.range (T+1) :=
    Finset.range_subset_range.mpr (Nat.succ_le_succ hJT)
  have hfull : h^T = ∑ u ∈ Finset.range (T+1), term u := by
    have he := add_pow (h-f) f T
    rw [sub_add_cancel] at he
    rw [he]
    apply Finset.sum_congr rfl
    intro u hu
    simp only [term, map_natCast]
    ring
  apply Jet.symm
  rw [Jet, hfull]
  change High (wt p) ((J:ℝ)*P) (shift ζ
    ((∑ u ∈ Finset.range (T+1), term u) - ∑ u ∈ Finset.range (2*J+1), term u))
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, map_sum]
  apply High.sum
  intro u hu
  have hu' : 2*J+1 ≤ u := Nat.le_of_not_gt (fun h =>
    (Finset.mem_sdiff.mp hu).2 (Finset.mem_range.mpr h))
  have hu0 : 0 < u := by omega
  have hju : 2*(J:ℝ) ≤ u := by exact_mod_cast (show 2*J ≤ u by omega)
  have hs : High (wt p) ((u:ℝ)*(P/2)) ((shift ζ (h-f))^u) := hj.symm.high.pow hu0
  have hs' := hs.mono (show (J:ℝ)*P ≤ u*(P/2) by
    linarith [mul_le_mul_of_nonneg_right hju (show 0 ≤ P/2 by positivity)])
  simp only [term,map_mul,map_pow]
  exact hs'.mul_left (wt_nonneg p)

variable [DecidableEq σ] {M : σ → ℕ}

theorem wBox_wPhi₁ {f h : WP σ s K} {d : ℝ} (_hd : 0 ≤ d)
    (hf : WBox p M d f) (hh : WBox p M d h) {T J : ℕ} (hJT : 2*J ≤ T) :
    WBox p M ((T:ℝ)*d) (wPhi₁ T J f h) := by
  unfold wPhi₁
  apply WBox.sum
  intro u hu
  have huT : u ≤ T := (Nat.le_of_lt_succ (Finset.mem_range.mp hu)).trans hJT
  have hdiff : WBox p M d (h-f) := by
    simpa only [sub_eq_add_neg] using hh.add hf.neg
  rw [mul_assoc]
  refine (((hf.pow (T-u)).mul (hdiff.pow u)).C_mul _).mono ?_
  rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel huT]

omit [DecidableEq σ] in
theorem deg_scaledWt_wPhi₁ {f h : WP σ s K} (w : σ → ℝ) {d e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf' : Deg (scaledWt p w) e f)
    (hf : Deg (scaledWt p w) d f) (hh : Deg (scaledWt p w) d h)
    {T J : ℕ} :
    Deg (scaledWt p w) ((T:ℝ)*e+2*(J:ℝ)*d) (wPhi₁ T J f h) := by
  unfold wPhi₁
  apply Deg.sum
  intro u hu
  have huJ : (u:ℝ) ≤ 2*(J:ℝ) := by
    have hu' : u ≤ 2*J := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
    have hcast : (u:ℝ) ≤ ((2*J:ℕ):ℝ) := Nat.cast_le.mpr hu'
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
  rw [mul_assoc (C (T.choose u : K)) (f^(T-u)) ((h-f)^u)]
  have hdiff : Deg (scaledWt p w) d (h-f) := hh.sub hf
  have hpow := ((hf'.pow (T-u)).mul (hdiff.pow u)).C_mul (T.choose u : K)
  apply hpow.mono
  have hut : ((T-u:ℕ):ℝ) ≤ (T:ℝ) := Nat.cast_le.mpr (Nat.sub_le T u)
  exact add_le_add (mul_le_mul_of_nonneg_right hut he) (mul_le_mul_of_nonneg_right huJ hd)

end Singmaster
end

end Src124

section Src125

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators

def digitPoly (R : Type*) [CommRing R] {σ : Type*} {k : ℕ}
    (θ : σ) (d : Fin k → σ) : MvPolynomial σ R :=
  ∑ i : Fin k, (X θ)^i.val * X (d i)

def wDigits (K : Type*) [CommRing K] (p s : ℕ) [Fact p.Prime]
    {σ : Type*} {k : ℕ} (θ : σ) (d : Fin k → σ) : W p s (WP σ s K) :=
  ∑ i : Fin k, (wx θ)^i.val * wx (d i)

variable {K : Type*} [CommRing K] {σ : Type*} {k p s : ℕ} [Fact p.Prime]

theorem wDigits_base [NeZero s] (θ : σ) (d : Fin k → σ) :
    W.base (wDigits K p s θ d) =
      aeval (fun j => (X (j,(0:Fin s)) : WP σ s K)) (digitPoly K θ d) := by
  simp only [wDigits,digitPoly,map_sum,map_mul,map_pow,base_wx,aeval_X]

theorem map_waeval_wDigits {A : Type*} [CommRing A] [Algebra K A]
    (ζ : σ → W p s A) (θ : σ) (d : Fin k → σ) :
    W.map (waeval (R := K) ζ) (wDigits K p s θ d) =
      ∑ i : Fin k, (ζ θ)^i.val * ζ (d i) := by
  simp only [wDigits,map_sum,map_mul,map_pow,map_waeval_wx]

theorem wDigits_energy [CharP K p] (θ : σ) (d : Fin k → σ) :
    WEnergy (energy p) (wDigits K p s θ d) := by
  apply WEnergy.sum
  intro i _
  exact (WEnergy.wx.pow i.val).mul WEnergy.wx

theorem wDigits_wDeg (θ : σ) (d : Fin k → σ) (v : σ → ℝ) {e : ℝ}
    (h : ∀ i, (i.val:ℝ)*v θ + v (d i) ≤ e) :
    WDeg (scaledWt p v) e (wDigits K p s θ d) := by
  apply WDeg.sum
  intro i _
  have hθ : WDeg (scaledWt p v) (v θ) (wx (p := p) (s := s) (R := K) θ) :=
    WDeg.wx_scaled
  have hd : WDeg (scaledWt p v) (v (d i)) (wx (p := p) (s := s) (R := K) (d i)) :=
    WDeg.wx_scaled
  exact ((hθ.pow _).mul hd).mono (h i)

omit [Fact p.Prime] in

theorem digitPoly_deg (θ : σ) (d : Fin k → σ) (v : σ → ℝ) {e : ℝ}
    (h : ∀ i, (i.val:ℝ)*v θ + v (d i) ≤ e) :
    Deg v e (digitPoly K θ d) := by
  apply Deg.sum
  intro i _
  have hθ : Deg v (v θ) (X θ : MvPolynomial σ K) := Deg.X le_rfl
  have hd : Deg v (v (d i)) (X (d i) : MvPolynomial σ K) := Deg.X le_rfl
  exact ((hθ.pow _).mul hd).mono (h i)

end Singmaster
end

end Src125
