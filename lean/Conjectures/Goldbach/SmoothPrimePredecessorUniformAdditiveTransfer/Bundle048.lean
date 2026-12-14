import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle021
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle025
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle034
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle035
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle036
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle043
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle046
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle047

section
namespace SmoothPred.CResidual.C4
open Finset Real Filter D2 D5 D6 TransitionMarkFibre L5Box
open SmoothPred.V2.Intrinsic SmoothPred.V4 SmoothPred.V4.Actual SmoothPred.V4.Register
open scoped BigOperators ComplexConjugate Classical Matrix Matrix.Norms.L2Operator
noncomputable section

theorem attenuation_scale {σ : ℝ} (hσ : 0 < σ) (Q : ℝ) (hQ : 0 ≤ Q) :
    ∀ᶠ l : ℝ in atTop, ∀ (B : ℕ) (δ : ℝ), exp (l^σ) ≤ B →
      0 ≤ δ → δ ≤ exp (-(1:ℝ)/10*l^σ) →
      attenuation B δ ≤ 1 ∧ sqrt (attenuation B δ) ≤ l^(-Q) := by
  have h₁ := ((isLittleO_exp_neg_mul_rpow_atTop
    (by norm_num : (0:ℝ)<1/10) ((-Q+-Q)/σ)).bound (by norm_num : (0:ℝ)<1/2))
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop hσ).eventually h₁]
    with l hl hh B δ hb hδ he
  have hp := zero_lt_one.trans_le hl
  change ‖exp (-(1/10:ℝ)*l^σ)‖ ≤ 1/2 * ‖(l^σ)^((-Q+-Q)/σ)‖ at hh
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    ← Real.rpow_mul hp.le,mul_div_cancel₀ _ hσ.ne',Real.rpow_add hp,← sq,← neg_div] at hh
  have hz := Real.rpow_le_rpow_of_nonpos (exp_pos _) hb (by norm_num : -(1:ℝ)/10 ≤ 0)
  rw [Real.rpow_def_of_pos (exp_pos _),Real.log_exp,mul_comm (l^σ)] at hz
  have hs : attenuation B δ ≤ (l^(-Q))^2 := by
    unfold attenuation
    linarith only [hh,hz,he]
  have hs' : l^(-Q) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hl (neg_nonpos.mpr hQ)
  exact ⟨hs.trans (pow_le_one₀ (by positivity) hs'),
    (Real.sqrt_le_iff).mpr ⟨by positivity,hs⟩⟩

theorem eventual_price_scale {σ E A F : ℝ} (hσ : 0 < σ) (he : 0 ≤ E)
    (ha : 0 ≤ A) (hf : 0 ≤ F) (K : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ (B R : ℕ) (δ : ℝ),
      exp (l^σ) ≤ B → (R:ℝ)+1 ≤ l^F → 0 ≤ δ → δ ≤ exp (-(1:ℝ)/10*l^σ) →
      attenuation B δ ≤ 1 ∧ 4^K * priceCap K R (l^A) * sqrt (attenuation B δ) ≤ l^(-E) := by
  let C := (4:ℝ)^K * (4*(8*frameSize+1)) * 4^K
  have hC : 0 ≤ C := by unfold C frameSize; positivity
  let Q := E + 3*A + F*K + 1
  have hQ : 0 ≤ Q := by unfold Q; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop C,attenuation_scale hσ Q hQ]
    with l hl hcl h B R δ hb hr hδ hu
  have hp := zero_lt_one.trans_le hl
  obtain ⟨h₁,h₂⟩ := h B δ hb hδ hu
  refine ⟨h₁,?_⟩
  calc
    _ = C*(l^A)^3*((R:ℝ)+1)^K*sqrt (attenuation B δ) := by
      unfold priceCap baseCost C
      ring
    _ ≤ l*(l^A)^3*(l^F)^K*l^(-Q) := by
      apply mul_le_mul _ h₂ (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hcl (by positivity))
        (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast (x:=l^A) (n:=3),← Real.rpow_natCast (x:=l^F) (n:=K),
        ← Real.rpow_mul hp.le,← Real.rpow_mul hp.le,← Real.rpow_one l]
      simp only [Real.rpow_one]
      conv_lhs => lhs; lhs; lhs; rw [← Real.rpow_one l]
      rw [← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_add hp]
      congr 1
      unfold Q
      push_cast
      ring

theorem eventual_rank (K : ℕ) :
    ∀ᶠ l : ℝ in atTop, (rankCap K l:ℝ)+1 ≤ l^((2:ℝ)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*(K:ℝ)+1)] with l hl hk
  have hl' := zero_lt_one.trans_le hl
  have hh : l^((1:ℝ)/2) ≤ l :=
    (Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (1:ℝ)/2 ≤ 1)).trans_eq (Real.rpow_one l)
  have hc : (⌈l^((1:ℝ)/2)/2⌉₊:ℝ) ≤ 2*l :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ l^((1:ℝ)/2)/2)).le.trans (by linarith)
  rw [rankCap,Nat.cast_mul,Real.rpow_two]
  nlinarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg K),
    mul_le_mul_of_nonneg_right hk hl'.le,hl]


end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.CResidual.C4
open Finset Real Filter D2 D5 D6 TransitionMarkFibre L5Box
open SmoothPred.V2.Intrinsic SmoothPred.V4 SmoothPred.V4.Actual SmoothPred.V4.Register
open scoped BigOperators ComplexConjugate Classical Matrix Matrix.Norms.L2Operator
noncomputable section
universe u
variable {K J P d : ℕ} {m : SignedBox K}
variable {B : Type*} {pos : B → PhysicalState K J} {mask : B → Finset (PrimeTag P)}

def fullWeight (m : SignedBox K) (d : ℕ) : Weight K J := fun x y k =>
  edgeFactor (bandV m.s) m.B m.D d (x,y,k)

def gainPart (m : SignedBox K) (d : ℕ) (pos : B → PhysicalState K J)
    (mask : B → Finset (PrimeTag P)) (c : Weight K J) :=
  compressed pos mask (cKernel m d P pos c) - cMatrix m d pos mask c ∅ ∅

theorem gain_split (m : SignedBox K) (d : ℕ) (pos : B → PhysicalState K J)
    (mask : B → Finset (PrimeTag P)) :
    gainPart m d pos mask (fullWeight m d) =
      gainPart m d pos mask (exactWeight m d) - gainPart m d pos mask (compWeight m d) := by
  ext x y
  simp only [gainPart,Matrix.sub_apply,compressed,cKernel,cMatrix,fullWeight,actual_split,
    sub_mul,sum_sub_distrib]
  ring

set_option maxHeartbeats 1400000 in



theorem eventual_comp_saving {σ E A : ℝ} (hσ : 0 < σ) (he : 0 ≤ E)
    (ha : 0 ≤ A) (K : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ (B : Type u) [Fintype B] (J P d : ℕ) (m : SignedBox K)
      (pos : B → PhysicalState K J) (mask : B → Finset (PrimeTag P)) (s : ℝ),
      CFrame m pos mask s → 0 < d → m.D = l^A → exp (l^σ) ≤ m.B →
      (∀ i p, p ∈ m.s i → p ≤ P) → (∀ i p, p ∈ m.s i → exp (l^σ) ≤ (p:ℝ)) →
      (∀ b, (mask b).card ≤ rankCap K l) →
      ‖gainPart m d pos mask (compWeight m d)‖ ≤ l^(-E) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventual_rank K,
    eventual_price_scale hσ he ha (by norm_num : (0:ℝ)≤2) K] with
    l hl hr h B f J P d m pos mask s hframe hd hm hlo hp hp' hrank
  let δ := exp (-(1:ℝ)/10*l^σ)
  have hl' : 0 < l := zero_lt_one.trans_le hl
  have hδ : 0 < δ := Real.exp_pos _
  have hwin : CWindow m pos mask s (rankCap K l) δ := by
    refine ⟨hframe,hp,?_,hrank,hδ.le⟩
    intro i p hpi
    rw [one_div]
    refine (inv_anti₀ (Real.exp_pos _) (hp' i p hpi)).trans ?_
    unfold δ
    rw [← Real.exp_neg,Real.exp_le_exp]
    linarith [Real.rpow_pos_of_pos hl' σ]
  obtain ⟨hat,hcost⟩ := h m.B (rankCap K l) δ hlo hr hδ.le le_rfl
  refine (hwin.change_norm hd (comp_bound hframe.harmonic hd P J) hat).trans ?_
  rw [hm]
  exact hcost

set_option maxHeartbeats 1400000 in
theorem eventual_split_saving {σ E A : ℝ} (hσ : 0 < σ) (he : 0 ≤ E)
    (ha : 0 ≤ A) (K : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ (B : Type u) [Fintype B] (J P d : ℕ) (m : SignedBox K)
      (pos : B → PhysicalState K J) (mask : B → Finset (PrimeTag P)) (s : ℝ),
      CFrame m pos mask s → 0 < d → m.D = l^A → exp (l^σ) ≤ m.B →
      (∀ i p, p ∈ m.s i → p ≤ P) → (∀ i p, p ∈ m.s i → exp (l^σ) ≤ (p:ℝ)) →
      (∀ b, (mask b).card ≤ rankCap K l) →
      ‖represented pos mask (cKernel m d P pos (fullWeight m d))‖ ≤
        ‖cMatrix m d pos mask (fullWeight m d) ∅ ∅‖ +
        ‖gainPart m d pos mask (exactWeight m d)‖ + l^(-E) := by
  filter_upwards [eventual_comp_saving.{u} hσ he ha K] with
    l h B f J P d m pos mask s hf hd hm hlo hp hp' hrank
  have hh := h B J P d m pos mask s hf hd hm hlo hp hp' hrank
  refine (represented_norm_le pos mask _).trans ?_
  let z := cMatrix m d pos mask (fullWeight m d) ∅ ∅
  refine (norm_le_norm_sub_add _ z).trans ?_
  change ‖gainPart m d pos mask (fullWeight m d)‖ + ‖z‖ ≤ _
  rw [gain_split]
  linarith only [hh, norm_sub_le (gainPart m d pos mask (exactWeight m d))
    (gainPart m d pos mask (compWeight m d))]


end
end SmoothPred.CResidual.C4

end


section
namespace SmoothPred.L5Box.Offset
open Finset D5 D2 V2.Intrinsic V2.Count V5 CResidual.C4 TransitionMarkFibre
open scoped Classical
noncomputable section
variable {n R K J P : ℕ}

theorem cKernel_eq (b : SignedBox K) (d P : ℕ) (u v : (D5.PhysicalState K J)) :
    cKernel b d P id (fullWeight b d) u v = matrix b d P (bandV b.s) u v := rfl

def rootedMoment (n R : ℕ) (b : SignedBox K) (d : ℕ)
    (G : ℝ → ℝ → ℝ → (D5.PhysicalState K J) → Prop) (draw : Draw P)
    (s t ρ : ℝ) : ℂ :=
  let S := modelStates R (G s t ρ) draw
  D7.wpair S (fun _ => statePrefactor (bandV b.s) J) (D7.positionIndicator Prod.fst (1,0))
    ((D7.applyKernel S (cKernel b d P id (fullWeight b d)))^[n]
      (D7.positionIndicator Prod.fst (1,0)))

theorem rooted_draw (hR : 1 ≤ R) (b : SignedBox K) (d : ℕ)
    (G : ℝ → ℝ → ℝ → (D5.PhysicalState K J) → Prop) (draw : Draw P) (U V s t ρ : ℝ) :
    (lineDrawMass (tagSize (P:=P))) • rootedMoment n R b d G draw s t ρ =
      ∑ c ∈ codes (n:=n) (R:=R) (J:=J) (P:=P) (fun i => ↑(b.s i)) (gate b d),
        drawnContribution c draw (Walk.codeWeight (bandV b.s) b.B b.D d c *
          modelTest G U V 0 c s t ρ) := by
  let S := modelStates R (G s t ρ) draw
  let C := codes (n:=n) (R:=R) (J:=J) (P:=P) (fun i => ↑(b.s i)) (gate b d)
  let E := fullWeight (J:=J) b d
  let w : (D5.PhysicalState K J) → ℝ := fun _ => statePrefactor (bandV b.s) J
  have hBox (u : (D5.PhysicalState K J)) (hu : u ∈ S) := ((mem_modelStates _ _ _ _).mp hu).1
  have hPrim (u : (D5.PhysicalState K J)) (hu : u ∈ S) := ((mem_modelStates _ _ _ _).mp hu).2.1
  change _ • D7.wpair S w (D7.positionIndicator Prod.fst (1,0))
    ((D7.applyKernel S (Slots.matrix (choices b J d P) E))^[n]
      (D7.positionIndicator Prod.fst (1,0))) = _
  rw [offset_matrix_eq_code_sum (n:=n) (R:=R) S b d hBox hPrim E w]
  have hC : offsetCodes (n:=n) (R:=R) (J:=J) (P:=P) S b d =
      C.filter (fun c => localPathGate (G s t ρ) c ∧ lineDrawAllows c draw) := by
    ext c
    rw [offsetCodes_gate_iff hR,Finset.mem_filter,mem_codes]
    rfl
  rw [hC,Finset.sum_filter]
  simp only [Complex.real_smul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  have hE : V2.Walk.weightedProduct E w (modelPath c) =
      Walk.codeWeight (bandV b.s) b.B b.D d c :=
    Walk.pathWeight_code (rootIndex c identityRows) (bandV b.s) b.B b.D d identityRows_canonical
  rw [hE]
  by_cases hgate : localPathGate (G s t ρ) c <;> by_cases hLine : lineDrawAllows c draw <;>
    simp [modelTest,drawnContribution,hgate,hLine,Complex.real_smul,e]

end
end SmoothPred.L5Box.Offset

end


section
open Finset Set MeasureTheory
open scoped BigOperators Interval ENNReal
noncomputable section
namespace SmoothPred.L5Box.Offset
open D5 D2 V2.Count V2.BV V5 V2.Intrinsic TransitionMarkFibre
variable {n R K J P : ℕ}
private theorem sum_dc {X Y : Type*} [Fintype X] (C : Finset Y) (f : X × Y → ℂ) :
    (∑ i ∈ (univ : Finset X).product C, f i) = ∑ x : X, ∑ y ∈ C, f (x,y) :=
  Finset.sum_product ..

set_option maxHeartbeats 4000000 in
theorem model_integrated (hR : 1 ≤ R) (hn : 0 < n)
    (b : SignedBox K) (d : ℕ) (G : ℝ → ℝ → ℝ → (D5.PhysicalState K J) → Prop) (U V : ℝ)
    (F : (D5.Code n R K (J+1) P) → ℝ → ℝ → ℝ → ℂ)
    (hMeas : ∀ c ∈ compatibleCodes (fun i => ↑(b.s i)) (gate b d),
      Measurable (fun p : ℝ × ℝ × ℝ => F c p.1 p.2.1 p.2.2))
    (hEval : ∀ c ∈ compatibleCodes (fun i => ↑(b.s i)) (gate b d),
      ∀ s ∈ Icc (1:ℝ) 16, ∀ t ∈ Icc (1:ℝ) 2, ∀ ρ ∈ Icc (0:ℝ) 1,
        F c s t ρ = modelTest G U V 0 c s t ρ) :
    (∑ c ∈ compatibleCodes (fun i => ↑(b.s i)) (gate b d), ∑ γ : (DetOneRows (ZMod 1)),
        Walk.codeWeight (bandV b.s) b.B b.D d c * modelAtom 1 16 1 2 1 c (F c)) =
      modAverageFactor 1 • (∑ _γ : (DetOneRows (ZMod 1)), integralPath 1 16 1 2 (fun s t ρ =>
        ∑ draw : Draw P, lineDrawMass (tagSize (P:=P)) •
          rootedMoment n R b d (supportedGate (fun i => ↑(b.s i)) G) draw s t ρ)) := by
  classical
  let C : Finset (D5.Code n R K (J+1) P) := codes (fun i => ↑(b.s i)) (gate b d)
  let coeff (c : (D5.Code n R K (J+1) P)) (_γ : (DetOneRows (ZMod 1))) := Walk.codeWeight (bandV b.s) b.B b.D d c
  have hBands : ∀ i p, p ∈ (↑(b.s i) : Set ℕ) → p.Prime := b.hp
  have swap := signed_model_eq_expected (q:=1) (fun i => ↑(b.s i)) (gate b d) hn hBands (bandV b.s) d
    (fun _ => 1) (fun _ _ => 1) (fun x _ => ∏ j, mult b x j) (fun c _ => F c) 1 16 1 2
  simp only [coeff_code] at swap
  rw [swap]
  apply congrArg (fun z : ℂ => modAverageFactor 1 • z)
  apply Finset.sum_congr rfl
  intro γ hγ
  let term (i : Draw P × (D5.Code n R K (J+1) P)) (s t r : ℝ) :=
    drawnContribution i.2 i.1 (coeff i.2 γ * F i.2 s t r)
  let DC := (univ : Finset (Draw P)).product C
  have hTerm (i : Draw P × (D5.Code n R K (J+1) P)) (hi : i ∈ DC) : BoxIntegrable 1 16 1 2 (term i) := by
    rcases i with ⟨draw,c⟩
    have hc := (Finset.mem_product.mp hi).2
    by_cases hL : lineDrawAllows c draw
    · have hcL := (mem_codes _ _ _).mp hc
      have hap := alphabet_satisfies hn hcL.slots hBands
      have hcC : c ∈ compatibleCodes (fun i => ↑(b.s i)) (gate b d) :=
        mem_compatibleCodes.mpr ⟨hcL,compatible_of_lineDrawAllows hcL.primitive hap draw hL⟩
      apply boxIntegrable_bounded (M:=‖lineDrawMass (tagSize (P:=P))‖*‖coeff c γ‖)
        (by norm_num) (by norm_num) (by positivity)
      · unfold term
        simp only [drawnContribution,hL,ite_true,Complex.real_smul]
        exact ((hMeas c hcC).const_mul _).const_mul _
      · intro s hs t ht ρ hρ
        unfold term
        simp only [drawnContribution,hL,ite_true,norm_smul,norm_mul]
        rw [hEval c hcC s hs t ht ρ hρ,← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) (modelTest_norm_le_one G U V 0 c s t ρ)
    · have hzero : term (draw,c) = fun _ _ _ => 0 := by funext s t r; simp [term,drawnContribution,hL]
      rw [hzero]
      apply boxIntegrable_bounded (M:=0) (by norm_num) (by norm_num) le_rfl
      · exact measurable_const
      · simp
  calc
    _ = ∑ i ∈ DC, integralPath 1 16 1 2 (term i) := by
      rw [show DC = Finset.univ.product C from rfl,sum_dc C (fun i => integralPath 1 16 1 2 (term i))]
      apply Finset.sum_congr rfl
      intro draw hdraw
      apply Finset.sum_congr rfl
      intro c hc
      exact (integralPath_drawnContribution 1 16 1 2 c draw (coeff c γ) (F c)).symm
    _ = integralPath 1 16 1 2 (fun s t r => ∑ i ∈ DC, term i s t r) :=
      (integralPath_finset_sum DC term (by norm_num) (by norm_num) hTerm).symm
    _ = _ := by
      apply integralPath_congr (by norm_num) (by norm_num)
      intro s hs t ht ρ hρ
      rw [show DC = Finset.univ.product C from rfl,sum_dc C (fun i => term i s t ρ)]
      apply Finset.sum_congr rfl
      intro draw hdraw
      rw [rooted_draw hR b d (supportedGate (fun i => ↑(b.s i)) G) draw U V s t ρ]
      apply Finset.sum_congr rfl
      intro c hc
      by_cases hL : lineDrawAllows c draw
      · have hcL := (mem_codes _ _ _).mp hc
        have hap := alphabet_satisfies hn hcL.slots hBands
        have hcC : c ∈ compatibleCodes (fun i => ↑(b.s i)) (gate b d) :=
          mem_compatibleCodes.mpr ⟨hcL,compatible_of_lineDrawAllows hcL.primitive hap draw hL⟩
        change drawnContribution c draw (coeff c γ * F c s t ρ) = _
        rw [hEval c hcC s hs t ht ρ hρ,
          supportedGate_modelTest_eq hn hcL.slots G U V 0 s t ρ]
      · simp [term,drawnContribution,hL]

end SmoothPred.L5Box.Offset
end

end


section
namespace SmoothPred.L5Box.Offset
open Finset Real L5 CResidual L5Kernel TransitionMarkFibre D2 D5 SignedBox
open MarkBox (labelProdAt posNat posNat_inj restore restore_posNat weight_nonneg)
open scoped Classical ComplexConjugate
noncomputable section
variable {K J d : ℕ} (b : SignedBox K) (m : MarkBox K)
def weightOn (b : SignedBox K) (d : ℕ) (c r : ℕ → ℂ) (S : Finset (PhysicalState K J)) :=
  D7.energy S (fun _ => statePrefactor (bandV b.s) J) (fun u => b.endpoint J d c r u.1)
theorem weight_bound (hs : b.s=m.s) {S : Finset (PhysicalState K J)} (hS : S ⊆ m.enlarged J d)
 {c r : ℕ → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hv : ∀ i, 1/4 ≤ bandV b.s i)
    (hc : ∀ k ∈ Ioc (b.M/2) b.M, ‖c k‖ ≤ L)
    (hr : ∑ n ∈ longSet b.N b.Z, ‖r n‖^2 ≤ (b.N:ℝ)*L^2) :
    weightOn b d c r S ≤ (8*(d:ℝ)*b.B)*(((b.M*b.N:ℕ):ℝ)*L^4) := by

  let T := S.filter (fun u => b.endpoint J d c r u.1 ≠ 0)
  have live {u : PhysicalState K J} (hu : u ∈ T) :=
    extended_facts b m hs (hS (mem_filter.mp hu).1) (mem_filter.mp hu).2
  have iden {u : PhysicalState K J} (hu : u ∈ T) :
      ∃ v ∈ b.states J d, v.1 = u.1 ∧ labelProdAt u = labelProdAt v := by
    obtain ⟨v,hv,he⟩ := active_position b (mem_filter.mp hu).2
    exact ⟨v,hv,he,same_product b m hs (hS (mem_filter.mp hu).1) hv he⟩
  have z_upper (z : Pad K (J+1)) (hz : ∃ u ∈ T, u.2=z) : padD z ≤ 8*d*b.B := by
    obtain ⟨u,hu,rfl⟩ := hz
    obtain ⟨v,hv,_,h⟩ := iden hu
    change labelProdAt u ≤ _
    rw [h]
    exact b.z_upper _ ⟨v,hv,rfl⟩
  have ep {u : PhysicalState K J} (hu : u ∈ T) :
      endpoints u ∈ fibreSet b.M b.N b.Z ∧ b.endpoint J d c r u.1 = coeffAt c r u := by
    obtain ⟨v,hv,he,h⟩ := iden hu
    constructor
    · have hh := b.endpoints_mem hv
      unfold endpoints at hh ⊢
      rw [he,← h] at hh
      exact hh
    · rw [← he,b.endpoint_eq c r hv]
      unfold labelProdAt at h
      unfold coeffAt
      rw [he,h]
  have lpos {u : PhysicalState K J} (hu : u ∈ T) : 0 < labelProdAt u := by
    obtain ⟨v,hv,_,h⟩ := iden hu
    rw [h]; exact b.labelPos hv
  have hinj (z : Pad K (J+1)) : Set.InjOn (endpoints (K:=K) (J:=J))
      (↑(T.filter (fun u => u.2=z))) := by
    intro u hu v hv he
    obtain ⟨hu,hz⟩ := mem_filter.mp hu
    obtain ⟨hv,hz'⟩ := mem_filter.mp hv
    have hl : labelProdAt u = labelProdAt v := by unfold labelProdAt; rw [hz,hz']
    obtain ⟨k,_,_,_,hk⟩ := (live hu).factor
    obtain ⟨l,_,_,_,hl'⟩ := (live hv).factor
    have e : u.1.1.natAbs/labelProdAt u = v.1.1.natAbs/labelProdAt v := congrArg Prod.fst he
    rw [hk,hl',Nat.mul_div_cancel_left _ (lpos hu),Nat.mul_div_cancel_left _ (lpos hv)] at e
    refine Prod.ext (posNat_inj (live hu).nonneg (live hv).nonneg ?_)
      (hz.trans hz'.symm)
    exact Prod.ext (show u.1.1.natAbs=v.1.1.natAbs by rw [hk,hl',hl,e]) (show u.1.2.natAbs = v.1.2.natAbs from congrArg Prod.snd he)
  have hW : weightOn b d c r S = weightOn b d c r T := by
    symm
    apply sum_subset (filter_subset _ _)
    intro u hu hnot
    have hz : b.endpoint J d c r u.1 = 0 := by
      by_contra hn
      exact hnot (mem_filter.mpr ⟨hu,hn⟩)
    simp [hz]
  rw [hW]
  have hmap : ∀ u ∈ T, u.2 ∈ allPads b.s (J+1) := by
    intro u hu
    exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr (live hu |>.label i)
  unfold weightOn D7.energy
  rw [← sum_fiberwise_of_maps_to (g := Prod.snd) hmap]
  let Q := (8*(d:ℝ)*b.B)*(((b.M*b.N:ℕ):ℝ)*L^4)
  refine (sum_le_sum (g:=fun z => padW (bandMu b.s) z * Q) ?_).trans_eq ?_
  · intro z hz
    by_cases hu : ∃ u ∈ T, u.2=z
    · have hw : statePrefactor (bandV b.s) J = (padD z:ℝ) * padW (bandMu b.s) z :=
        (pad_density b.s (bandMu b.s) (bandV b.s) (bandMu_eq b.positive) hz).symm
      have hz' : (padD z:ℝ) ≤ 8*(d:ℝ)*b.B := by exact_mod_cast z_upper z hu
      have hpos := padW_nn (bandMu_nn b.s) z
      rw [← mul_sum,hw]
      have hf : (∑ u ∈ (T).filter (fun u => u.2=z), ‖b.endpoint J d c r u.1‖^2)
          ≤ ((b.M*b.N:ℕ):ℝ)*L^4 := by
        refine le_trans ?_ (b.fibre_mass hL hc hr)
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
          (s:=((T).filter (fun u => u.2=z)).image endpoints)
          (by intro p hp; obtain ⟨u,hu,rfl⟩ := mem_image.mp hp; exact (ep (mem_filter.mp hu).1).1)
          (fun _ _ _ => by positivity))
        rw [sum_image (hinj z)]
        apply le_of_eq
        apply sum_congr rfl
        intro u hu'
        rw [(ep (mem_filter.mp hu').1).2,coeffAt,norm_mul,norm_star,mul_pow]
        rfl
      refine (mul_le_mul (mul_le_mul_of_nonneg_right hz' hpos) hf (by positivity) (by positivity)).trans_eq ?_
      unfold Q; ring
    · have he : (T).filter (fun u => u.2=z) = ∅ := by
        ext u; simp only [mem_filter,notMem_empty,iff_false]; exact fun h => hu ⟨u,h⟩
      rw [he,sum_empty]
      exact mul_nonneg (padW_nn (bandMu_nn b.s) z) (by unfold Q; positivity)
  · rw [← sum_mul,padW_total _ (bandMu_one hv),one_mul]

end
end SmoothPred.L5Box.Offset

end


section
namespace SmoothPred.L5Box.Offset
open Finset Real L5 CResidual L5Kernel TransitionMarkFibre D2 D5 CResidual.C4
open MarkBox (labelProdAt posNat posNat_inj restore restore_posNat weight_nonneg slope)
open scoped Classical ComplexConjugate
noncomputable section
variable {K J d P : ℕ} (b : SignedBox K) (m : MarkBox K)
def width (d : ℕ) : ℝ := (b.H d:ℝ)/(m.U d:ℝ)^2
def seg (d : ℕ) (u : Point) : ℤ := ⌊slope u/width b m d⌋

theorem enlarged_seg_card {d : ℕ} (hd : 0 < d)
    (S : Finset (PhysicalState K J)) (hS : S ⊆ m.enlarged J d) (j : ℤ) :
    ((S.image Prod.fst).filter (fun p => seg b m d p = j)).card ≤ b.segBudget d := by
  let T := (S.image Prod.fst).filter (fun p => seg b m d p = j)
  have nn : ∀ p ∈ T, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
    intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_filter.mp hp).1
    exact (m.enlarged_geometry (hS hu)).1
  have hin : Set.InjOn posNat (↑T) := fun _ hp _ hq he => posNat_inj (nn _ hp) (nn _ hq) he
  change T.card ≤ _
  rw [← card_image_of_injOn hin]
  apply D7.slope_segment_uniform_card (C := 16) (H := b.H d) (m.hU hd)
    (T.image posNat) ((j:ℝ)*width b m d)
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
    have hδ : 0 < width b m d := div_pos (Nat.cast_pos.mpr (b.hH hd))
      (pow_pos (Nat.cast_pos.mpr (m.hU hd)) _)
    refine ⟨h.1,h.2,?_,?_⟩
    · change (j:ℝ) * width b m d ≤ slope q
      rw [← heq]
      exact (le_div_iff₀ hδ).mp (Int.floor_le _)
    · change slope q ≤ (j:ℝ)*width b m d + width b m d
      rw [← heq,← add_one_mul]
      exact ((div_lt_iff₀ hδ).mp (Int.lt_floor_add_one _)).le

theorem enlarged_band {d P : ℕ} (hd : 0 < d) {u v : PhysicalState K J}
    (hu : u ∈ m.enlarged J d) (hv : v ∈ m.enlarged J d)
    {k : PhysicalChoice K J} (hk : k ∈ choices b J d P u v) :
    |seg b m d v.1 - seg b m d u.1| ≤ 2 := by
  have h₁ := m.enlarged_geometry hu
  have h₂ := m.enlarged_geometry hv
  have hdet := (b.choices_step hk).det
  have hi : |crossV u.1 v.1| ≤ (b.H d:ℤ) := by exact_mod_cast hdet
  refine D7.determinant_band_implies_segment_band (C := 1) (m.hU hd) (b.hH hd)
    (posNat u.1) (posNat v.1) h₁.2.1.1 h₂.2.1.1 ?_
  change |crossV (restore (posNat u.1)) (restore (posNat v.1))| ≤ ((1:ℕ):ℤ) * b.H d
  rw [restore_posNat h₁.1,restore_posNat h₂.1,Nat.cast_one,one_mul]
  exact hi


theorem seg_overlap (S : Finset (PhysicalState K J)) (d : ℕ) (p : Point) :
    (((S.image Prod.fst).image (seg b m d)).filter fun j => |j - seg b m d p| ≤ 2).card ≤ 5 := by
  have hs : (((S.image Prod.fst).image (seg b m d)).filter fun j => |j - seg b m d p| ≤ 2) ⊆
      Icc (seg b m d p-2) (seg b m d p+2) := by
    intro j hj
    have h := abs_le.mp (mem_filter.mp hj).2
    exact mem_Icc.mpr (by omega)
  refine (card_le_card hs).trans ?_
  rw [Int.card_Icc]
  omega

def moment (d P R : ℕ) (S : Finset (PhysicalState K J)) :=
  ∑ p ∈ S.image Prod.fst, D7.energy S (fun _ => statePrefactor (bandV b.s) J)
    ((D7.applyKernel S (matrix b d P (bandV b.s)))^[R] (D7.positionIndicator Prod.fst p))

theorem detailed (hP : ∀ i p, p ∈ b.s i → p ≤ P)
    (d : ℕ) (S : Finset (PhysicalState K J)) (u : PhysicalState K J) (_ : u ∈ S)
    (v : PhysicalState K J) (_ : v ∈ S) :
    ((statePrefactor (bandV b.s) J:ℝ):ℂ) * matrix b d P (bandV b.s) u v =
      ((statePrefactor (bandV b.s) J:ℝ):ℂ) * star (matrix b d P (bandV b.s) v u) := by
  rw [matrix_star b hP _ u v]

theorem trace_moment (hP : ∀ i p, p ∈ b.s i → p ≤ P)
    (d R : ℕ) (S : Finset (PhysicalState K J)) :
    (moment b d P R S:ℂ) = traceOn S b d P (2*R) (bandV b.s) := by
  rw [moment,Complex.ofReal_sum]
  exact sum_congr rfl fun p _ =>
    (D7.even_position_pair_energy S (matrix b d P (bandV b.s))
      (fun _ => statePrefactor (bandV b.s) J) Prod.fst R (detailed b hP d S) p).symm

theorem pair_moment (hP : ∀ i p, p ∈ b.s i → p ≤ P)
    {S : Finset (PhysicalState K J)} (hS : S ⊆ m.enlarged J d)
    {R : ℕ} (hd : 0 < d) (hR : 2 ≤ R)
    {c r : ℕ → ℂ} {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hc : ∀ n ∈ Ioc (b.M/2) b.M, ‖c n‖ ≤ C) (hr : ∀ n ∈ longSet b.N b.Z, ‖r n‖ ≤ E) :
    let W := weightOn b d c r S
    ‖pairOn b d c r S (matrix b d P (bandV b.s))‖ ^ 2 ≤ 5 * W *
      (W ^ (1 - (1:ℝ)/R) *
        (((b.segBudget d:ℝ)*(C*E)^2 * moment b d P R S) ^ ((1:ℝ)/R))) := by
  have hband : ∀ u ∈ S, ∀ v ∈ S,
      ¬ |seg b m d v.1 - seg b m d u.1| ≤ 2 → matrix b d P (bandV b.s) u v = 0 := by
    intro u hu v hv h
    exact sum_eq_zero fun k hk => (h (enlarged_band b m hd (hS hu) (hS hv) hk)).elim
  have ht := D7.weighted_position_trace_pairing_sq S
    (S.image Prod.fst) ((S.image Prod.fst).image (seg b m d)) (matrix b d P (bandV b.s))
    (fun _ => statePrefactor (bandV b.s) J)
    Prod.fst (seg b m d) (fun j k => |j-k| ≤ 2)
    (fun _ _ => weight_nonneg J b.band_nonneg) (fun _ h => mem_image_of_mem _ h)
    (fun _ h => mem_image_of_mem _ h) hband (detailed b hP d S)
    (b.endpoint J d c r) 5 R hR (fun u _ => seg_overlap b m S d u.1)
    (C*E) (b.segBudget d) (by positivity) (Nat.cast_nonneg _)
    (fun p _ => b.endpoint_bound hC hE hc hr p)
    (fun j _ => Nat.cast_le.mpr (enlarged_seg_card b m hd S hS j))
  simpa only [Nat.cast_ofNat,moment,weightOn,pairOn] using ht


end
end SmoothPred.L5Box.Offset

end


section
open Finset Set
open scoped BigOperators Classical Matrix
noncomputable section
namespace SmoothPred.L5Box.Offset
open D5 D2 V5 V2.Count V2.Intrinsic TransitionMarkFibre CResidual.C4
variable {K J P : ℕ}
theorem offset_released_card_le (m : SignedBox K) {d : ℕ} {u v : (D5.PhysicalState K J)}
    {k : PhysicalChoice K J} (hk : k ∈ choices m J d P u v) :
    (stateTags v P \ stateTags u P).card ≤ K := by
  let C := stateTags v P \ stateTags u P
  have hU := choices_update m J d P u v k hk
  have hsub : C.image tagValue ⊆ Finset.univ.image (fun i : Fin K => (k i).2) := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hv,hu⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨i,j,hvij⟩ := (Finset.mem_filter.mp hv).2
    have hj := congrFun (hU i) j
    rw [Function.update_apply] at hj
    by_cases he : j=(k i).1
    · rw [ite_eq_left he] at hj
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hj.symm.trans hvij⟩
    · rw [ite_eq_right he] at hj
      exact (hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,j,hj.symm.trans hvij⟩)).elim
  calc
    _ = (C.image tagValue).card := (Finset.card_image_of_injective C tagValue_inj).symm
    _ ≤ (Finset.univ.image (fun i : Fin K => (k i).2)).card := Finset.card_le_card hsub
    _ ≤ _ := by simpa only [Finset.card_univ,Fintype.card_fin] using
      (Finset.card_image_le (s:=(Finset.univ:Finset (Fin K))) (f:=fun i => (k i).2))

def offsetKernel (m : SignedBox K) (d : ℕ)
    (x y : (RegisterState K J P)) : ℂ :=
  matrix m d P (bandV m.s) x.1 y.1 *
    (stateMask x.1 x.2.1 * stateMask y.1 y.2.1) x.2.2 y.2.2

set_option maxHeartbeats 2500000 in
theorem offsetKernel_rank_le (m : SignedBox K) (d : ℕ)
    {x y : (RegisterState K J P)} (hnt : offsetKernel m d x y ≠ 0) :
    registerRank x ≤ registerRank y+K := by
  have ha : matrix m d P (bandV m.s) x.1 y.1 ≠ 0 := by
    intro h
    apply hnt
    unfold offsetKernel
    rw [h,zero_mul]
  have hb : stateMask x.1 x.2.1 * stateMask y.1 y.2.1 ≠ 0 := by
    intro h
    apply hnt
    unfold offsetKernel
    rw [h]
    simp
  have hk : ∃ k, k ∈ choices m J d P x.1 y.1 := by
    by_contra! hn
    apply ha
    exact Finset.sum_eq_zero fun k hk => (hn k hk).elim
  obtain ⟨k,hk⟩ := hk
  have hrelease := offset_released_card_le m hk
  have hx : Disjoint (stateTags x.1 P) x.2.1 := by
    apply Finset.disjoint_left.mpr
    intro p hp hE
    exact hb (by rw [stateMask_zero_of_held hp hE,zero_mul])
  exact mask_transition_rank_bound tagSize (fun _ => Nat.succ_pos _)
    (stateTags x.1 P) (stateTags y.1 P) x.2.1 y.2.1 (fun p => tagLine p x.1.1)
    (fun p => tagLine p y.1.1) hx K hrelease hb

theorem offsetKernel_star (m : SignedBox K) (d : ℕ) (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (x y : RegisterState K J P) :
    offsetKernel m d x y =
      star (offsetKernel m d y x) := by
  have hA := matrix_star m (d:=d) hP (bandV m.s) x.1 y.1
  have hB : ((stateMask y.1 y.2.1 * stateMask x.1 x.2.1)ᴴ :
        Matrix (Draw P) (Draw P) ℂ) = stateMask x.1 x.2.1 * stateMask y.1 y.2.1 := by
    rw [Matrix.conjTranspose_mul,stateMask_conjTranspose,stateMask_conjTranspose]
  have h' := congrArg (fun A : Matrix (Draw P) (Draw P) ℂ => A x.2.2 y.2.2) hB
  unfold offsetKernel
  rw [star_mul',← hA]
  change _ = _ * ((stateMask y.1 y.2.1 * stateMask x.1 x.2.1)ᴴ :
    Matrix (Draw P) (Draw P) ℂ) x.2.2 y.2.2
  rw [h']


end SmoothPred.L5Box.Offset
end

end


section
open Finset Set
open scoped BigOperators Classical Matrix
noncomputable section
namespace SmoothPred.L5Box.Offset
open D5 D2 V5 V2.Count V2.Intrinsic TransitionMarkFibre CResidual.C4 Matrix
variable {K J P : ℕ}
private theorem iterate_univ_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : ι → ℂ) (n : ℕ) :
    ((D7.applyKernel (Finset.univ : Finset ι) (fun x y => A x y))^[n]) v = A^n *ᵥ v := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ',← Matrix.mulVec_mulVec]; rfl

private theorem univ_wpair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℝ) (x y : ι → ℂ) :
    D7.wpair (Finset.univ : Finset ι) (fun _ => w) x y =
      (w:ℂ)*(star x ⬝ᵥ y) := by
  unfold D7.wpair dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Pi.star_apply,mul_assoc]

private theorem transport_wpair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → (D5.PhysicalState K J)) (A : ι → ι → ℂ) (w : ℝ) (N : ℕ)
    (f : ι × Draw P → ℂ) (hf : heldBlock u *ᵥ f=f) :
    let g := maskEmbed u *ᵥ f
    (w:ℂ)*(star f ⬝ᵥ ((supportedDrawMatrix u A)^N *ᵥ f)) =
      D7.wpair (univ : Finset (ι × Finset (PrimeTag P) × Draw P))
        (fun _ => w) g (((D7.applyKernel univ (transportedDrawMatrix u A))^[N]) g) := by
  dsimp only
  rw [univ_wpair,iterate_univ_matrix]
  have h : (star (maskEmbed u *ᵥ f) ⬝ᵥ
      ((transportedDrawMatrix u A)^N *ᵥ (maskEmbed u *ᵥ f))) =
      (star f ⬝ᵥ ((supportedDrawMatrix u A)^N *ᵥ f)) :=
    maskEmbed_moment u A N hf
  exact congrArg (fun z : ℂ => (w:ℂ)*z) h.symm

private theorem transport_wpair_dec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (de : DecidableEq (ι × Draw P))
    (u : ι → (D5.PhysicalState K J)) (A : ι → ι → ℂ) (w : ℝ) (N : ℕ)
    (f : ι × Draw P → ℂ) (hf : heldBlock u *ᵥ f=f) :
    letI : DecidableEq (ι × Draw P) := de
    let g := maskEmbed u *ᵥ f
    (w:ℂ)*(star f ⬝ᵥ ((supportedDrawMatrix u A)^N *ᵥ f)) =
      D7.wpair (univ : Finset (ι × Finset (PrimeTag P) × Draw P))
        (fun _ => w) g (((D7.applyKernel univ (transportedDrawMatrix u A))^[N]) g) := by
  have hde : de = instDecidableEqProd := Subsingleton.elim _ _
  subst de
  exact transport_wpair u A w N f hf

set_option maxHeartbeats 700000 in
theorem offset_average_eq_registered
    (m : SignedBox K) (d R N : ℕ)
    (gate : ℝ → ℝ → ℝ → (D5.PhysicalState K J) → Prop) (s t ρ : ℝ) :
    let S := baseModelStates (P:=P) R (gate s t ρ)
    let T (x y : MaskedPoint S P) :=
      offsetKernel m d (ofMaskedPoint x) (ofMaskedPoint y)
    let v (x : MaskedPoint S P) := registeredInitial (ofMaskedPoint x)
    (∑ draw : Draw P, lineDrawMass (tagSize (P:=P)) •
      rootedMoment N R m d gate draw s t ρ) =
      D7.wpair (univ : Finset (MaskedPoint S P)) (fun _ => statePrefactor (bandV m.s) J) v
        (((D7.applyKernel univ T)^[N]) v) := by
  dsimp only
  let S := baseModelStates (P:=P) R (gate s t ρ)
  let U₀ (x : S) := x.val
  let A := cKernel (J:=J) m d P id (fullWeight m d)
  let w := statePrefactor (bandV m.s) J
  let g : (D5.PhysicalState K J) → ℂ := D7.positionIndicator Prod.fst (1,0)
  let f : S × Draw P → ℂ := liftHeld (fun _ u =>
    (Real.sqrt (lineDrawMass (tagSize (P:=P))):ℂ)*g u)
  let B (x y : S) := A x.val y.val
  let T : Matrix (MaskedPoint S P) (MaskedPoint S P) ℂ := transportedDrawMatrix U₀ B
  let v : MaskedPoint S P → ℂ := fun x => registeredInitial (ofMaskedPoint x)
  have hT (x y : MaskedPoint S P) :
      T x y = offsetKernel m d (ofMaskedPoint x) (ofMaskedPoint y) :=
    maskEmbed_transport_apply U₀ B x y
  have hv : maskEmbed U₀ *ᵥ f=v := maskEmbed_lifted_root_eq_registeredInitial S
  have hc : heldBlock U₀ *ᵥ f=f := heldBlock_liftHeld S _
  have h₁ := line_average_eq_supported_moment (P:=P) R (gate s t ρ) A w g N
  have hT' :
      (fun x y : MaskedPoint S P => offsetKernel m d
        (ofMaskedPoint x) (ofMaskedPoint y)) = (fun x y => T x y) :=
    funext fun x => funext fun y => (hT x y).symm
  simp only [Complex.real_smul,rootedMoment]
  rw [h₁,hT']
  change (w:ℂ)*(star f ⬝ᵥ ((supportedDrawMatrix U₀ B)^N *ᵥ f)) =
    D7.wpair univ (fun _ => w) v (((D7.applyKernel univ (fun x y => T x y))^[N]) v)
  rw [← hv]
  have hx := transport_wpair_dec (P:=P) (fun a b => Classical.propDecidable (a=b)) U₀ B w N f hc
  dsimp only [T] at hx ⊢
  with_reducible exact hx

end SmoothPred.L5Box.Offset
end

end


section
open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.L5Box.Offset
open D5 D2 V5 V2.Count V2.Intrinsic V4 V4.Register TransitionMarkFibre CResidual.C4
variable {K J P : ℕ}
private theorem stateMask_eq_zero_of_overlap {u : (D5.PhysicalState K J)} {E : Finset (PrimeTag P)}
    (h : ¬ Disjoint (stateTags u P) E) : stateMask u E = 0 := by
  rw [Finset.disjoint_left] at h
  push Not at h
  obtain ⟨p,hp,hE⟩ := h
  exact stateMask_zero_of_held hp hE

def middle (b : SignedBox K) (d : ℕ) (S : Finset (D5.PhysicalState K J)) (P H : ℕ) :=
  represented (goodPosition (S:=S) (P:=P) (H:=H)) goodMask
    (cKernel b d P goodPosition (fullWeight b d))

theorem middle_energy
    (S : Finset (D5.PhysicalState K J)) (H : ℕ) (b : SignedBox K) (d : ℕ)
    {ε : ℝ} (hε : ‖middle b d S P H‖ ≤ ε)
    (x : RankPoint S P → ℂ) :
    let T (u v : RankPoint S P) :=
      offsetKernel b d (rankToRegister u) (rankToRegister v)
    V5.energy univ (V3.act univ (V3.cutKernel rankAt H T) x) ≤ ε^2 * V5.energy univ x := by
  dsimp only
  refine active_energy_of_l2 _ _ (goodRankEquiv S P H) (middle b d S P H)
    ?_ ?_ x hε
  · intro i j
    have hi : rankAt (goodRankEquiv S P H i).val ≤ H := i.2.property.1
    have hj : rankAt (goodRankEquiv S P H j).val ≤ H := j.2.property.1
    simp only [V3.cutKernel,hi,hj,true_and,ite_true]
    rfl
  · intro i j h
    by_cases hi : rankAt i ≤ H
    · by_cases hj : rankAt j ≤ H
      · simp only [V3.cutKernel,hi,hj,true_and,ite_true]
        rcases h with h | h
        · have hs : ¬ Disjoint (stateTags i.1.val P) i.2.1 := by
            simpa only [goodRankPoints,Finset.mem_filter,Finset.mem_univ,true_and,hi] using h
          unfold offsetKernel rankToRegister
          rw [stateMask_eq_zero_of_overlap hs,zero_mul]
          simp
        · have hs : ¬ Disjoint (stateTags j.1.val P) j.2.1 := by
            simpa only [goodRankPoints,Finset.mem_filter,Finset.mem_univ,true_and,hj] using h
          unfold offsetKernel rankToRegister
          rw [stateMask_eq_zero_of_overlap hs,mul_zero]
          simp
      · simp only [V3.cutKernel,hj,and_false,ite_false]
    · simp only [V3.cutKernel,hi,false_and,ite_false]


theorem average_bound (b : SignedBox K) (m : MarkBox K) (hs : b.s=m.s)
    (hD : m.disjoint) (hP : ∀ i p, p ∈ b.s i → p ≤ P)
    (hv : ∀ i, 1/4 ≤ bandV b.s i)
    (d R H : ℕ) (G : ℝ → ℝ → ℝ → (D5.PhysicalState K J) → Prop) (s t ρ : ℝ)
    {ε : ℝ}
    (hε : ‖middle b d (baseModelStates (P:=P) H
      (supportedGate (fun i => ↑(b.s i)) G s t ρ)) P (R*K)‖ ≤ ε) :
    ‖∑ draw : Draw P, lineDrawMass (tagSize (P:=P)) •
      rootedMoment (2*R) H b d (supportedGate (fun i => ↑(b.s i)) G) draw s t ρ‖ ≤ ε^(2*R) := by
  let S := baseModelStates (P:=P) H (supportedGate (fun i => ↑(b.s i)) G s t ρ)
  let T (x y : MaskedPoint S P) := offsetKernel b d (ofMaskedPoint x) (ofMaskedPoint y)
  let v (x : MaskedPoint S P) := registeredInitial (ofMaskedPoint x)
  have hmass : 0 ≤ statePrefactor (bandV b.s) J := MarkBox.weight_nonneg _ b.band_nonneg
  have hv' : ∀ i, 0 < bandV b.s i := fun i => lt_of_lt_of_le (by norm_num) (hv i)
  have hP' : ∀ i p, p ∈ m.s i → p ≤ P := by rw [←hs]; exact hP
  have hNorm : ∀ i, ∑ p ∈ m.s i, ((p:ℝ)*bandV b.s i)⁻¹=1 := by
    intro i
    rw [← hs]
    simpa only [bandMu,mul_inv] using bandMu_one hv i
  have hinit : statePrefactor (bandV b.s) J * V5.energy univ v ≤ 1 := by
    have hb : (fun i => ↑(b.s i) : Fin K → Set ℕ) = m.bands := by rw [hs];rfl
    unfold v S
    rw [hb]
    exact markbox_registered_initial_mass_le_one m hD hP' _ hv' hNorm d H G 0 0 0 s t ρ 0
      (fun _ => 1) (SL2_detOneRows (ZMod 1) 1)
  rw [offset_average_eq_registered (P:=P) b d H (2*R) (supportedGate (fun i => ↑(b.s i)) G) s t ρ]
  exact model_moment_norm_le (univ : Finset (MaskedPoint S P)) T rankAt K R
    (statePrefactor (bandV b.s) J) ε v hmass ((norm_nonneg _).trans hε)
    (fun x _ y _ => offsetKernel_star b d hP (ofMaskedPoint x) (ofMaskedPoint y))
    (fun _ _ _ _ hn => offsetKernel_rank_le b d hn)
    (fun x _ hx => registeredInitial_rank_zero ({ofMaskedPoint x}:Finset (RegisterState K J P))
      (ofMaskedPoint x) (Finset.mem_singleton_self _) hx)
    hinit
    (fun x => middle_energy S (R*K) b d hε x)

end SmoothPred.L5Box.Offset
end

end


section
open Set Finset
open scoped BigOperators Interval ENNReal Matrix.Norms.L2Operator Classical
noncomputable section
namespace SmoothPred.L5Box.Offset
open D5 D2 V2.Count V2.BV V2.PhaseBV V2.Intrinsic TransitionMarkFibre V4
variable {R W K J P : ℕ}

def MiddleBound (b : SignedBox K) (m : MarkBox K) (J d P W R : ℕ)
    (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ) (η : ℝ) :=
  ∀ s ∈ Icc (1:ℝ) 16, ∀ t ∈ Icc (1:ℝ) 2, ∀ ρ ∈ Icc (0:ℝ) 1,
    ‖middle b d (baseModelStates (P:=P) W (supportedGate (fun i => ↑(b.s i))
      (realV1Gate (J:=J) m μ Z Δ ε (m.U d) m.height) s t ρ)) P (R*K)‖ ≤ η

theorem model_bound (hW : 1 ≤ W) (hR : 0 < R)
    (b : SignedBox K) (m : MarkBox K) (hs : b.s=m.s)
    (hdis : m.disjoint) (hP : ∀ i p, p ∈ b.s i → p ≤ P)
    (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (hv : ∀ i, 1/4 ≤ bandV b.s i) (d : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hMiddle : MiddleBound b m J d P W R μ Z Δ ε η) :
    let F := fun c : (D5.Code (2*R) W K (J+1) P) => codeF m μ Z Δ ε c (m.U d) m.height 0 (v1CodeMask m μ Z Δ ε c (1/16))
    ‖∑ c ∈ compatibleCodes (fun i => ↑(b.s i)) (gate b d), ∑ _γ : (DetOneRows (ZMod 1)),
       Walk.codeWeight (bandV b.s) b.B b.D d c *
        modelAtom 1 16 1 2 1 c (F c)‖ ≤ 15 * η^(2*R) := by
  dsimp only
  have hV : 0 < m.height := by
    have hn : 0 < m.N := by have := m.hN; omega
    unfold MarkBox.height; positivity
  rw [model_integrated hW (Nat.mul_pos (by decide) hR) b d
    (realV1Gate (J:=J) m μ Z Δ ε (m.U d) m.height) (m.U d) m.height _
    (fun c _ => v1CodeF_measurable m μ Z Δ ε c (m.U d) m.height 0)
    (fun c _ s _ t _ ρ hρ => v1CodeF_eq_realModel m μ Z Δ ε c hV.ne' 0 s t ρ hρ)]
  apply normalized_mod_avg_bound 1 _ (by positivity)
  intro γ
  apply integralPath_norm_le_box
  intro s hs' t ht ρ hρ
  exact average_bound b m hs hdis hP hv d R W
    (realV1Gate (J:=J) m μ Z Δ ε (m.U d) m.height) s t ρ (hMiddle s hs' t ht ρ hρ)

end SmoothPred.L5Box.Offset
end

end


section
namespace SmoothPred.L5Box.SignedBox
open Finset Real Filter L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5 D6
open scoped Classical ComplexConjugate Topology
noncomputable section
variable {K J Y d P R : ℕ} {m : SignedBox K} {L E F C A Q G : ℝ}
theorem shared_bound (hp : ∀ i p, p ∈ m.s i → p ≤ P)
    {u : Arc K J} (hu : u ∈ m.E J) : (decodeSlot u).sharedProd ≤ P^(K*J) := by
  obtain ⟨⟨z,⟨a,b⟩,⟨p,q⟩,k⟩,hy,rfl⟩ := mem_image.mp hu
  simp only [place,encodeArc,decodeSlot_arc]
  change padD z ≤ _
  have hz := (in_slotPackets.mp hy).1
  calc
    _ ≤ ∏ _i : Fin K, ∏ _j : Fin J, P := Finset.prod_le_prod fun i _ =>
      Finset.prod_le_prod fun j _ =>
        hp i _ (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hz i) j)
    _ = _ := by simp [← pow_mul,Nat.mul_comm]

theorem occupied_le {j : ℕ} (hp : ∀ i p, p ∈ m.s i → p ≤ P)
    (hj : j ∈ m.occupied J) : 2^j ≤ P^(K*J) := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
  exact (Nat.pow_log_le_self 2 (m.shared_pos hu).ne').trans (shared_bound hp hu)

theorem large_slice {c r : ℕ → ℂ} {G : ℝ} (hy : 0 < Y) (hL : 3 ≤ log Y)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P) (hp : P^(K*J) ≤ Y)
    (h : (m.B:ℝ)*((m.M*m.N:ℕ):ℝ)*(log Y)^(-G) < ‖m.fullPair J c r‖) :
    ∃ j ∈ m.occupied J, (↑(2^j:ℕ):ℝ)*m.B*((m.M*m.N:ℕ):ℝ)*(log Y)^(-(G+2)) <
      ‖m.slicePair J (2^j) c r‖ := by
  have h0 : 0 < log Y := by linarith
  have hs : m.occupied J ⊆ range (Nat.log 2 Y+1) := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide : 1<2)
      ((occupied_le hP hj).trans hp)))
  have hcard : ((m.occupied J).card:ℝ) ≤ 3*log Y := by
    have ht := card_le_card hs
    rw [card_range] at ht
    exact (Nat.cast_le.mpr ht).trans (fibre_dyadic_count (by linarith) hy)
  by_contra! hno
  rw [m.fullPair_decomp] at h
  apply (not_le.mpr h)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ m.occupied J, (m.B:ℝ)*((m.M*m.N:ℕ):ℝ)*(log Y)^(-(G+2)) := by
      refine sum_le_sum fun j hj => ?_
      rw [norm_mul,norm_inv,Complex.norm_natCast]
      apply (mul_le_mul_of_nonneg_left (hno j hj) (by positivity :
        (↑(2^j:ℕ):ℝ)⁻¹ ≥ 0)).trans
      simp only [mul_assoc,inv_mul_cancel_left₀ (by positivity : (↑(2^j:ℕ):ℝ) ≠ 0)]
      exact le_rfl
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (hcard.trans (by nlinarith : 3*log Y ≤ (log Y)^2))
        (by positivity)).trans ?_
      rw [← Real.rpow_two, mul_left_comm, ← Real.rpow_add h0]
      ring_nf
      exact le_rfl

end
end SmoothPred.L5Box.SignedBox

end


section
namespace SmoothPred.L5Box.SignedBox
open Finset Real Filter L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5 D6
open scoped Classical ComplexConjugate Topology
noncomputable section
variable {K J Y d P R : ℕ} {m : SignedBox K} {L E F C A Q G : ℝ}
theorem grow_root {S W V X F : ℝ} (hL : 48 ≤ L) (hlog : 1 ≤ log L)
    (hR : 2 ≤ R) (hV : 0 < V) (hw : 0 ≤ W) (hW : W ≤ 8*V*L^4)
    (hs : 0 ≤ S) (hS : S ≤ exp (R:ℝ)) (hf : 0 ≤ F)
    (hpair : X^2 ≤ 5 * W * (W^(1-(1:ℝ)/R) * ((S*F)^((1:ℝ)/R))))
    (hF : F ≤ 2*V*exp (-((G+8)*((2*R:ℕ):ℝ)*log L))) :
    X ≤ V*L^(-(G+2))/2 := by
  have hL' : 0 < L := by linarith
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast (show 1≤R by omega)
  have hp : 0 < (R:ℝ) := zero_lt_one.trans_le hR'
  have he : 0 ≤ 1-(1:ℝ)/R := sub_nonneg.mpr (div_le_self (by norm_num) hR')
  let A := 8*V*L^4
  have ha : 0 < A := by unfold A; positivity
  have hpair' : X^2 ≤ 5 * A * (A^(1-(1:ℝ)/R) * ((S*F)^((1:ℝ)/R))) := by
    apply hpair.trans
    unfold A
    gcongr
  have hb : S*F ≤ A*exp (-(2*((G+8)-1)*R*log L)) := by
    apply (mul_le_mul hS hF hf (exp_pos _).le).trans
    rw [show exp (R:ℝ)*(2*V*exp (-((G+8)*((2*R:ℕ):ℝ)*log L))) =
      2*V*exp ((R:ℝ)+ -((G+8)*((2*R:ℕ):ℝ)*log L)) by rw [exp_add]; ring]
    apply mul_le_mul _ (exp_le_exp.mpr ?_) (exp_pos _).le ha.le
    · unfold A
      have h4 : 1 ≤ L^(4:ℕ) := one_le_pow₀ (by linarith)
      nlinarith only [hV,mul_le_mul_of_nonneg_left h4 hV.le]
    · push_cast; nlinarith only [hlog,hp,mul_le_mul_of_nonneg_left hlog hp.le]
  apply (MarkBox.power_interp ha hs hf hp hpair' hb).trans
  rw [show -((G+8-1)*log L) = log L * (-(G+8-1)) by ring,← Real.rpow_def_of_pos hL']
  calc
    _ = 24*V*L^(-(G+3)) := by
      unfold A
      rw [← Real.rpow_natCast,mul_assoc (3:ℝ),mul_assoc (8*V),← Real.rpow_add hL']
      push_cast; ring_nf
    _ ≤ (L/2)*V*L^(-(G+3)) := by gcongr; linarith
    _ = V*L^(-(G+2))/2 := by
      rw [show -(G+2) = (1:ℝ)+ -(G+3) by ring,Real.rpow_add hL',Real.rpow_one]
      ring

end
end SmoothPred.L5Box.SignedBox

end


section
namespace SmoothPred.L5Box.SignedBox
open Finset Real Filter L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5 D6
open scoped Classical ComplexConjugate Topology
noncomputable section
variable {K J Y d P R : ℕ} {m : SignedBox K} {L E F C A Q G : ℝ}
open MarkBox MarkBox.VZone

abbrev depth (L : ℝ) := ⌈L^((1:ℝ)/2)/2⌉₊

theorem segment_scale (K : ℕ) (F : ℝ) :
    ∀ᶠ L : ℝ in atTop, 2 ≤ depth L ∧
      ∀ (m : SignedBox K) (d : ℕ), (m.H d:ℝ) ≤ 8 * exp (constD K * riseDV L) →
      (m.segBudget d:ℝ)*(L*L^F)^2 ≤ exp (depth L:ℝ) := by
  let c := 2*|1+F|+1
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [shrink_power (C := constD K) (show 21*thetaDV/100 < (1:ℝ)/2 by
      norm_num [thetaDV]) (by norm_num : (0:ℝ)<1/8),
    (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).eventually_ge_atTop
      (8*log 100000+4),
    (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).bound
      (show (0:ℝ)<1/(8*c) by positivity),eventually_ge_atTop (1:ℝ)] with L h1 h2 h3 hL
  have hlog : 0 ≤ log 100000 := log_nonneg (by norm_num)
  have hL' := zero_lt_one.trans_le hL
  have hr : L^((1:ℝ)/2)/2 ≤ (depth L:ℝ) := Nat.le_ceil _
  have hh : 0 ≤ log L := log_nonneg hL
  change ‖log L‖ ≤ 1/(8*c) * ‖L^((1:ℝ)/2)‖ at h3
  rw [Real.norm_of_nonneg hh,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,one_mul,
    le_div_iff₀ (by positivity)] at h3
  have he : 2*(1+F) * log L ≤ c * log L := by
    apply mul_le_mul_of_nonneg_right _ hh
    unfold c; linarith [le_abs_self (1+F)]
  refine ⟨by exact_mod_cast (show (2:ℝ) ≤ depth L by linarith),?_⟩
  intro m d hd
  have h4 : 1 ≤ exp (constD K * riseDV L) :=
    one_le_exp (mul_nonneg (constD_pos K).le (zero_le_one.trans (rise_oneV hL)))
  have hs : (m.segBudget d:ℝ) ≤ 100000 * exp (constD K * riseDV L) := by
    unfold segBudget
    push_cast
    linarith only [hd,h4]
  apply (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans
  conv_lhs => lhs;lhs;rw [← exp_log (by norm_num : (0:ℝ)<100000)]
  have hx : (L*L^F)^2 = exp (2*(1+F)*log L) := by
    rw [Real.rpow_def_of_pos hL']
    conv_lhs => lhs; lhs;rw [← exp_log hL']
    rw [← exp_add,← exp_nat_mul]
    congr 1;push_cast;ring
  rw [hx,← exp_add,← exp_add]
  apply exp_le_exp.mpr
  unfold riseDV;linarith only [h1,h2,h3,he,hr]

theorem slice_scale {j : ℕ} (p : ProfileV K (log Y)) (hy : 0 < Y)
    (hp : ∀ i u, u ∈ m.s i → u ≤ limitPV (log Y)) (hb : m.B ≤ limitPV (log Y)^K)
    (hj : j ∈ m.occupied (marks 1 (log Y))) :
    (m.H (2^j):ℝ) ≤ 8 * exp (constD K * riseDV (log Y)) ∧
    limitPV (log Y)^(K*marks 1 (log Y)) ≤ Y := by
  have hu := upperDV K p.one
  have h1 := occupied_le hp hj
  have hl : 1 ≤ limitPV (log Y)^K := m.hB.trans_le hb
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤8))
    have hh : m.H (2^j) ≤ 8*(2*limitPV (log Y)^(K*marks 1 (log Y))*limitPV (log Y)^K) := by
      unfold H
      rw [← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 16 h1) hb
    exact_mod_cast hh
  · have h2 := hu.trans ((exp_le_exp.mpr (p.p4.trans (by linarith [p.large] :
        log Y/4 ≤ log Y))).trans_eq (exp_log (by positivity)))
    have h3 : 2*limitPV (log Y)^(K*marks 1 (log Y))*limitPV (log Y)^K ≤ Y := by
      exact_mod_cast h2
    exact (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans
      ((Nat.le_mul_of_pos_right _ hl).trans h3)

end
end SmoothPred.L5Box.SignedBox

end


section
namespace SmoothPred.L5Box.SignedBox
open Finset Real Filter L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5 D6
open scoped Classical ComplexConjugate Topology
noncomputable section
variable {K J Y d P R : ℕ} {m : SignedBox K} {L E F C A Q G : ℝ}
open MarkBox MarkBox.VZone

def signedVol (m : SignedBox K) (d : ℕ) := (d:ℝ)*m.B*((m.M*m.N:ℕ):ℝ)
def signedRate (G L : ℝ) := exp (-((G+8)*(d6PathLength 1 L:ℝ)*log L))

theorem survive_by_trace {X : ℂ} {W T : ℝ} {c r : ℕ → ℂ}
    (hm : 0 < m.N) (hd : 0 < d) (hL : 48 ≤ L) (hlog : 1 ≤ log L) (hR : 2 ≤ depth L)
    (hS : (m.segBudget d:ℝ)*(L*L^F)^2 ≤ exp (depth L:ℝ))
    (hW : W ≤ 8*signedVol m d*L^4) (hw : 0 ≤ W) (ht : 0 ≤ T)
    (hbig : signedVol m d*L^(-(G+2)) < ‖m.slicePair J d c r‖)
    (hdiff : ‖m.slicePair J d c r - X‖ ≤ signedVol m d*L^(-(G+2))/2)
    (htrace : ‖X‖ ^ 2 ≤ 5 * W * (W ^ (1 - (1:ℝ)/depth L) *
        (((m.segBudget d:ℝ)*(L*L^F)^2 * T) ^ ((1:ℝ)/depth L)))) :
    2*signedVol m d * signedRate G L < T := by
  by_contra! h
  have hM : 0 < m.M := by have := m.hM;omega
  have hB := m.hB
  have hv : 0 < signedVol m d := by unfold signedVol; positivity
  have hx := grow_root (G:=G) hL hlog hR hv hw hW (by positivity) hS ht htrace h
  linarith only [hdiff,hx,hbig,norm_le_norm_sub_add (m.slicePair J d c r) X]

theorem survive {c r : ℕ → ℂ}
    (hm : 0 < m.N) (hd : 0 < d) (hL : 48 ≤ L) (hlog : 1 ≤ log L) (hR : 2 ≤ depth L)
    (hS : (m.segBudget d:ℝ)*(L*L^F)^2 ≤ exp (depth L:ℝ))
    (hv : ∀ i, 1/4 ≤ bandV m.s i)
    (hc : ∀ n ∈ Ioc (m.M/2) m.M, ‖c n‖ ≤ L)
    (hr : ∀ n ∈ longSet m.N m.Z, ‖r n‖ ≤ L^F)
    (he : ∑ n ∈ longSet m.N m.Z, ‖r n‖^2 ≤ (m.N:ℝ)*L^2)
    (hbig : signedVol m d*L^(-(G+2)) < ‖m.slicePair J d c r‖) :
    2*signedVol m d*signedRate G L < m.posEnergy J d (depth L) := by
  have hl : 0 < L := by linarith
  have hw := m.mass_bound J d hl.le hv hc he
  rw [show (8*(d:ℝ)*m.B)*(((m.M*m.N:ℕ):ℝ)*L^4) = 8*signedVol m d*L^4 by
    unfold signedVol; ring] at hw
  apply survive_by_trace hm hd hL hlog hR hS hw _ _ hbig _ (m.pair_trace J hd hR hl.le
    (by positivity) hc hr)
  · exact D7.energy_nonneg _ _ _ (fun _ _ => weight_nonneg _ m.band_nonneg)
  · exact sum_nonneg fun _ _ => D7.energy_nonneg _ _ _ (fun _ _ => weight_nonneg _ m.band_nonneg)
  · rw [sub_self,norm_zero];unfold signedVol;positivity

theorem slice_survives {c r : ℕ → ℂ}
    (p : ProfileV K (log Y)) (hy : 0 < Y) (hn : 0 < m.N)
    (hp : ∀ i u, u ∈ m.s i → u ≤ limitPV (log Y)) (hb : m.B ≤ limitPV (log Y)^K)
    (hlog : 1 ≤ log (log Y)) (hR : 2 ≤ depth (log Y))
    (hS : ∀ (m : SignedBox K) (d : ℕ), (m.H d:ℝ) ≤ 8 * exp (constD K * riseDV (log Y)) →
      (m.segBudget d:ℝ)*((log Y)*(log Y)^F)^2 ≤ exp (depth (log Y):ℝ))
    (hv : ∀ i, 1/4 ≤ bandV m.s i)
    (hc : ∀ n ∈ Ioc (m.M/2) m.M, ‖c n‖ ≤ log Y)
    (hr : ∀ n ∈ longSet m.N m.Z, ‖r n‖ ≤ (log Y)^F)
    (he : ∑ n ∈ longSet m.N m.Z, ‖r n‖^2 ≤ (m.N:ℝ)*(log Y)^2)
    (h : (m.B:ℝ)*((m.M*m.N:ℕ):ℝ)*(log Y)^(-G) < ‖m.fullPair (marks 1 (log Y)) c r‖) :
    ∃ j ∈ m.occupied (marks 1 (log Y)),
      (m.H (2^j):ℝ) ≤ 8 * exp (constD K * riseDV (log Y)) ∧
      signedVol m (2^j)*(log Y)^(-(G+2)) < ‖m.slicePair (marks 1 (log Y)) (2^j) c r‖ ∧
      2*signedVol m (2^j)*signedRate G (log Y) <
        m.posEnergy (marks 1 (log Y)) (2^j) (depth (log Y)) := by
  have hl := p.pos
  have ne : (m.occupied (marks 1 (log Y))).Nonempty := by
    by_contra hn
    rw [m.fullPair_decomp,not_nonempty_iff_eq_empty.mp hn,sum_empty,norm_zero] at h
    exact (not_lt.mpr (by positivity)) h
  obtain ⟨j,hj⟩ := ne
  obtain ⟨k,hk,hp'⟩ := large_slice hy (by linarith [p.large]) hp (slice_scale p hy hp hb hj).2 h
  have hH := (slice_scale p hy hp hb hk).1
  exact ⟨k,hk,hH,hp',survive hn (by positivity) (by linarith [p.large]) hlog hR
    (hS m _ hH) hv hc hr he hp'⟩

end
end SmoothPred.L5Box.SignedBox

end


section
namespace SmoothPred.L5Box.SignedBox
open Finset Real Filter L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5 D6
open scoped Classical ComplexConjugate Topology
noncomputable section
variable {K J Y d P R : ℕ} {m : SignedBox K} {L E F C A Q G : ℝ}
open MarkBox MarkBox.VZone

def growth (K : ℕ) := constD K + log 8
def lowerU (m : SignedBox K) (d : ℕ) := d*m.B*m.M/2

structure Geometry (m : SignedBox K) (L : ℝ) (d : ℕ) : Prop where
  hd : 0 < d
  hB : 1 < m.B
  hN : 2 ≤ m.N
  low : exp (L^(1/10:ℝ)/4) ≤ m.B
  step : (m.H d:ℝ) ≤ exp (growth K * L^(21/100:ℝ))
  broad : exp ((1/10)*L) ≤ (m.lowerU d:ℝ)
  broad' : exp ((1/10)*L) ≤ (m.U d:ℝ)
  gap : exp (L^(76/100:ℝ)/2)*(m.U d:ℝ) ≤ (m.N:ℝ)/2
  up : (m.N:ℝ) ≤ exp L
  floor : m.U d -1 ≤ m.lowerU d ∧ m.lowerU d ≤ m.U d

theorem growth_pos (K : ℕ) : 0 < growth K :=
  (add_pos) (constD_pos K) (log_pos (by norm_num))

theorem spatial_gap {σ : ℝ} (hσ : (76:ℝ)/100 < σ) (K : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y →
      log 4 + (log Y)^(76/100:ℝ)/2 + growth K * (log Y)^(21/100:ℝ) ≤
        bandWidth σ x := by
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually eventually_local_log_bounds,
    ht.eventually (shrink_power (C:=log 4+1+growth K) hσ
      (by positivity : (0:ℝ)<1/(2:ℝ)^σ))] with Y hl hs x X hx
  obtain ⟨_,h1,h2,h3,_⟩ := hl x hx.lower (by exact_mod_cast hx.le.trans hx.end_le)
  have h4 := h1.trans h2
  have h5 := Real.one_le_rpow h4 (by norm_num : (0:ℝ) ≤ 76/100)
  have h6 := Real.rpow_le_rpow_of_exponent_le h4 (by norm_num : (21:ℝ)/100 ≤ 76/100)
  have h7 : (log Y)^σ ≤ (2:ℝ)^σ*(log x)^σ := by
    rw [← mul_rpow (by norm_num) (by linarith)]
    exact rpow_le_rpow (by linarith) h3 (by linarith)
  apply le_trans _ (hs.trans ?_)
  · linarith only [h5,mul_le_mul_of_nonneg_left h6 (growth_pos K).le,
      mul_le_mul_of_nonneg_left h5 (log_nonneg (by norm_num : (1:ℝ)≤4))]
  · rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm (bandWidth _ _)]
    exact h7

theorem make_geometry {x σ : ℝ} (hm : m.M ≤ m.N) (hn : m.N ≤ Y)
    (hy : 0 < Y) (hL : 1 ≤ log Y)
    (hlo : exp ((log Y)^(1/10:ℝ)/4) ≤ m.B) (hB : 1 < m.B)
    (hM : (Y:ℝ)^((1:ℝ)/10) ≤ m.M)
    (hgap : log 4 + (log Y)^(76/100:ℝ)/2 + growth K * (log Y)^(21/100:ℝ) ≤ x^σ)
    (hoff : (m.M:ℝ) * exp (x^σ) < 2*m.N ∨ (m.N:ℝ) * exp (x^σ) < 2*m.M)
    (hd : 0 < d) (hH : (m.H d:ℝ) ≤ 8 * exp (constD K * riseDV (log Y))) :
    Geometry m (log Y) d := by
  have hstep : (m.H d:ℝ) ≤ exp (growth K * (log Y)^(21/100:ℝ)) := by
    apply hH.trans
    conv_lhs => lhs;rw [← exp_log (by norm_num : (0:ℝ)<8)]
    rw [← exp_add]
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (rise_oneV hL) (log_nonneg (by norm_num : (1:ℝ)≤8))
    unfold growth
    simp only [riseDV,thetaDV,mul_one] at *
    linarith
  have ht : 2 ≤ d*m.B := hB.trans_le (Nat.le_mul_of_pos_left _ hd)
  have hfloor : m.U d -1 ≤ m.lowerU d ∧ m.lowerU d ≤ m.U d := by unfold U lowerU;omega
  have hm' : m.M ≤ m.lowerU d := by
    have := Nat.mul_le_mul_right m.M ht
    unfold lowerU; omega
  have hlow : exp ((1/10)*log Y) ≤ (m.lowerU d:ℝ) := by
    rw [mul_comm,← Real.rpow_def_of_pos (by positivity)]
    exact hM.trans (Nat.cast_le.mpr hm')
  refine ⟨hd,hB,m.hM.trans hm,hlo,hstep,hlow,hlow.trans (Nat.cast_le.mpr hfloor.2),?_,
    by rw [exp_log (by positivity)];exact_mod_cast hn,hfloor⟩
  have ho : (m.M:ℝ) ≤ m.N := by exact_mod_cast hm
  have hr : (m.M:ℝ)*exp (x^σ) ≤ 2*m.N := by
    rcases hoff with h|h
    · exact h.le
    · exact (mul_le_mul_of_nonneg_right ho (exp_pos _).le).trans
        (h.le.trans (mul_le_mul_of_nonneg_left ho (by norm_num)))
  have hu : m.U d ≤ m.H d*m.M := by
    unfold U H
    rw [mul_assoc 16, mul_assoc 16];omega
  have h : 4*(exp ((log Y)^(76/100:ℝ)/2)*(m.U d:ℝ)) ≤ 2*m.N := by
    calc
      _ ≤ 4*(exp ((log Y)^(76/100:ℝ)/2)*(exp (growth K * (log Y)^(21/100:ℝ))*m.M)) := by
        gcongr
        exact (by exact_mod_cast hu : (m.U d:ℝ) ≤ (m.H d:ℝ)*m.M).trans
          (mul_le_mul_of_nonneg_right hstep (by positivity))
      _ = (m.M:ℝ) * exp (log 4 + (log Y)^(76/100:ℝ)/2 + growth K * (log Y)^(21/100:ℝ)) := by
        rw [exp_add,exp_add,exp_log (by norm_num)]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hgap) (by positivity)).trans hr
  linarith

end
end SmoothPred.L5Box.SignedBox

end


section
namespace SmoothPred.L5Box.SignedBox
open Finset Real Filter L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5 D6
open scoped Classical ComplexConjugate Topology
noncomputable section
variable {K J Y d P R : ℕ} {m : SignedBox K} {L E F C A Q G : ℝ}
open MarkBox MarkBox.VZone

theorem label_scale (h : ∀ i p, p ∈ m.s i → Qualified Y p) :
    ∀ i p, p ∈ m.s i → p ≤ limitPV (log Y) := by
  intro i p hp
  apply (Nat.le_floor_iff (exp_pos _).le).mpr
  exact (log_le_iff_le_exp (by exact_mod_cast (m.hp i _ hp).pos)).mp (h i p hp).2.2

theorem box_scale (hk : 0 < K) (hL : 4*log 8 ≤ (log Y)^(1/10:ℝ))
    (hne : (sliceMarks m.A m.B).Nonempty)
    (h : ∀ i p, p ∈ m.s i → Qualified Y p) :
    1 < m.B ∧ exp ((log Y)^(1/10:ℝ)/4) ≤ m.B ∧ m.B ≤ limitPV (log Y)^K := by
  obtain ⟨a,ha⟩ := hne
  obtain ⟨hl,hu⟩ := (mem_filter.mp ha).2
  have hp : 0 < a := m.hB.trans_le hl
  have hi : m.B ≤ limitPV (log Y)^K := by
    apply hl.trans
    rw [← m.hprod _ ha]
    calc
      _ ≤ ∏ _i : Fin K, limitPV (log Y) := Finset.prod_le_prod
        fun i _ => label_scale h i _ (m.hf a ha i)
      _ = _ := by simp
  let i : Fin K := ⟨0,hk⟩
  have hd : m.f a i ∣ a := (dvd_prod_of_mem (m.f a) (mem_univ i)).trans (dvd_of_eq (m.hprod a ha))
  have hp' : exp ((log Y)^(1/10:ℝ)/2) ≤ (m.f a i:ℝ) :=
    (le_log_iff_exp_le (by exact_mod_cast (m.hp i _ (m.hf a ha i)).pos)).mp (h i _ (m.hf a ha i)).2.1
  have h8 : 8 ≤ exp ((log Y)^(1/10:ℝ)/4) := (log_le_iff_le_exp (by norm_num)).mp (by linarith)
  have h4 : 4*exp ((log Y)^(1/10:ℝ)/4) ≤ 4*m.B := calc
    _ ≤ exp ((log Y)^(1/10:ℝ)/4)*exp ((log Y)^(1/10:ℝ)/4) :=
      mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    _ = exp ((log Y)^(1/10:ℝ)/2) := by rw [← exp_add]; congr 1;ring
    _ ≤ _ := hp'.trans (by exact_mod_cast (Nat.le_of_dvd hp hd).trans hu)
  exact ⟨by exact_mod_cast (show (1:ℝ) < m.B by linarith),by linarith,hi⟩

structure Witness (m : SignedBox K) (Y j : ℕ) (A Q H : ℝ) (c r : ℕ → ℂ) : Prop where
  labels : ∀ i p, p ∈ m.s i → Qualified Y p
  disjoint : ∀ i k p, p ∈ m.s i → p ∈ m.s k → i=k
  cap : ∀ i p, p ∈ m.s i → p ≤ limitPV (log Y)
  sharp : (limitPV (log Y):ℝ) ≤ exp ((log Y)^(1/5:ℝ))
  nonempty : (sliceMarks m.A m.B).Nonempty
  pad : PadData m.s m.f m.A Y m.Z m.B (marks 1 (log Y)) (padPower A Q H)
  power : m.D = (log Y)^H
  size : m.N ≤ Y
  geom : Geometry m (log Y) (2^j)
  live : j ∈ m.occupied (marks 1 (log Y))
  starts : 2 ≤ depth (log Y)
  segments : (m.segBudget (2^j):ℝ)*((log Y)*(log Y)^(longPower A Q H))^2 ≤ exp (depth (log Y):ℝ)
  short : ∀ n ∈ Ioc (m.M/2) m.M, ‖c n‖ ≤ log Y
  long : ∀ n ∈ longSet m.N m.Z, ‖r n‖ ≤ (log Y)^(longPower A Q H)
  outside : ∀ n ∉ longSet m.N m.Z, r n = 0
  norm : ∑ n ∈ longSet m.N m.Z, ‖r n‖^2 ≤ (m.N:ℝ)*(log Y)^2
  large : signedVol m (2^j)*(log Y)^(-(gapPower A Q+2)) <
    ‖m.slicePair (marks 1 (log Y)) (2^j) c r‖
  trace : 2*signedVol m (2^j)*signedRate (gapPower A Q) (log Y) <
    m.posEnergy (marks 1 (log Y)) (2^j) (depth (log Y))

end
end SmoothPred.L5Box.SignedBox

end


section
namespace SmoothPred.L5Box.SignedBox
open Finset Real Filter L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5 D6
open scoped Classical ComplexConjugate Topology
noncomputable section
variable {K J Y d P R : ℕ} {m : SignedBox K} {L E F C A Q G : ℝ}
open MarkBox MarkBox.VZone

set_option maxHeartbeats 2000000 in
theorem eventual_witness {A κ η σ ρ Q H : ℝ} (hA : 1 ≤ A)
    (hκ : (1:ℝ)/10 ≤ κ) (hκ₁ : κ < (1:ℝ)/5)
    (hη : 0 < η) (hη₁ : η < 1/4) (hσ : (76:ℝ)/100 < σ)
    (hκρ : κ ≤ ρ) (hρ₁ : ρ < 1) (hρσ : 1-ρ < σ)
    (hQ : 0 ≤ Q) (hH : 0 ≤ H) (hgap : κ < 1-ρ) (hk : 1 ≤ K) (Nbands : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y →
      let D := Real.exp (bandWidth σ x)
      ∀ (flip : Bool) (M N : ℕ),
      M ≤ N → N ≤ X → typeIIOffDiagonalBox (vaughanCut x) x D M N →
      ∀ T ⊆ range Nbands, ∀ hcard : T.card = K, ∀ α : ℝ, MajorZone A Y x α →
      let H₀ := markedBandPhase (localBands κ x) (range Nbands) T Y η
      (x:ℝ)/(log Y)^Q <
        ‖roughVaughanOffDiagonalBox κ D x X (if flip then N else M) (if flip then M else N) (H₀ α)‖ →
      ∃ (m : SignedBox K) (j : ℕ) (c r : ℕ → ℂ),
        m.M=M ∧ m.N=N ∧ m.Z=roughCut ρ x ∧
        m.s=(fun i => localBands κ x (T.orderIsoOfFin hcard i)) ∧
        m.A=markingProducts (localBands κ x) T ∧
        (∀ k, ¬ Rough (roughCut κ x) k → c k=0) ∧
        Witness m Y j A Q H c r := by
  have ht : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventual_graph_obstruction hA hκ hκ₁ hη hη₁ (show κ < σ by linarith)
      hκρ hρ₁ hρσ hQ hH hgap Nbands,
    eventual_qualified hκ hκ₁ Nbands,ht.eventually (eventually_profileV K),
    ht.eventually (segment_scale K (longPower A Q H)),spatial_gap hσ K,
    ht.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).eventually_ge_atTop
      (4*log 8)),ht.eventually (tendsto_log_atTop.eventually_ge_atTop 1),
    eventually_short_above,eventually_ge_atTop (2:ℕ)] with
    Y hgraph hqual hprof hs hspace h8 hlog hshort hy x X hx D flip M N hm hn hbox T hT
      hcard α hα H₀ hbig
  subst K
  have hne := Finset.card_pos.mp hk
  have hM := hshort x X hx M hbox.1
  have hM' : 2 ≤ M := by
    have : 1 < (Y:ℝ)^((1:ℝ)/10) := Real.one_lt_rpow (by exact_mod_cast hy : (1:ℝ)<Y) (by norm_num)
    exact_mod_cast this.trans_le hM
  have hN : 0 < N := by omega
  obtain ⟨B,c,r,hB,_,hne',hcut,ha,hc,hcs,hrs,he,hr,hpad⟩ :=
    hgraph x X hx flip M N hm hn hbox T hT hne α hα hbig
  let e := T.orderIsoOfFin (rfl : T.card = T.card)
  let J := marks 1 (log Y)
  have hj : (J:ℝ) ≤ log Y := (Nat.floor_le (by positivity : 0 ≤ (log Y)^((1:ℝ)/100))).trans
    ((Real.rpow_le_rpow_of_exponent_le hprof.one (by norm_num : (1:ℝ)/100 ≤ 1)).trans_eq
      (Real.rpow_one _))
  obtain ⟨f,hd,hpair⟩ := hpad e.toEquiv J hj
  let m : SignedBox T.card := ⟨M,N,roughCut ρ x,B,(log Y)^H,fun i => localBands κ x (e i),
    f,markingProducts (localBands κ x) T,hM',hB,hcut,hd.hp,hd.small,ha,hd.hf,hd.prod⟩
  have hlabels : ∀ i p, p ∈ m.s i → Qualified Y p :=
    fun i p hp => hqual x X hx _ (hT (e i).property) p hp
  have cap := label_scale hlabels
  obtain ⟨hb,hlo,hub⟩ := box_scale hk h8 hne' hlabels
  obtain ⟨j,hj,hstep,hlarge,htrace⟩ := slice_survives (m:=m) (G:=gapPower A Q)
    hprof (by omega) hN cap hub hlog hs.1 hs.2 hd.low hc hr he hpair
  have hgeo := make_geometry (m:=m) (x:=log x) (σ:=σ) hm (hn.trans hx.end_le)
    (by omega) hprof.one hlo hb hM (hspace x X hx) hbox.2.2.2.2 (by positivity) hstep
  refine ⟨m,j,c,r,rfl,rfl,rfl,rfl,rfl,hcs,hlabels,?_,cap,Nat.floor_le (exp_pos _).le,
    hne',hd,rfl,hn.trans hx.end_le,hgeo,hj,hs.1,hs.2 m _ hstep,hc,hr,hrs,he,hlarge,htrace⟩
  have hxl : 0 < log x := Real.log_pos (by exact_mod_cast hx.two : (1:ℝ)<x)
  have hp := canonicalBand_primeBands (Real.rpow_pos_of_pos hxl κ)
  intro i j p hi hj
  exact e.injective (Subtype.ext (hp.index_eq hi hj))

end
end SmoothPred.L5Box.SignedBox

end


section
namespace SmoothPred.L5Box.SignedBox
open Finset Real Filter L5 CResidual CResidual.C5 L5Kernel C4Cyclic TransitionMarkFibre D2 D5 D6
open scoped Classical ComplexConjugate Topology
noncomputable section
variable {K J Y d P R : ℕ} {m : SignedBox K} {L E F C A Q G : ℝ}
open MarkBox MarkBox.VZone



def CutBound (m : SignedBox K) (Y j : ℕ) (A Q H : ℝ) (c r : ℕ → ℂ) : Prop :=
  let L := log Y
  let d := 2^j
  let J := marks 1 L
  let R := depth L
  ∃ (X : ℂ) (W T : ℝ),
    0 ≤ W ∧ W ≤ 8*signedVol m d*L^4 ∧ 0 ≤ T ∧
    ‖m.slicePair J d c r - X‖ ≤ signedVol m d*L^(-(gapPower A Q+2))/2 ∧
    ‖X‖ ^ 2 ≤ 5 * W * (W ^ (1 - (1:ℝ)/R) *
        (((m.segBudget d:ℝ)*(L*L^(longPower A Q H))^2 * T) ^ ((1:ℝ)/R))) ∧
    T ≤ 2*signedVol m d*signedRate (gapPower A Q) L

theorem cut_contradiction {j : ℕ} {c r : ℕ → ℂ} {H : ℝ} (hL : 48 ≤ log Y)
    (hl : 1 ≤ log (log Y)) (hw : Witness m Y j A Q H c r)
    (hcut : CutBound m Y j A Q H c r) : False := by
  obtain ⟨X,W,T,hW,hWu,hT,herr,ht,hsmall⟩ := hcut
  exact (not_le.mpr (survive_by_trace (by have := hw.geom.hN; omega)
    hw.geom.hd hL hl hw.starts hw.segments hWu hW hT hw.large herr ht)) hsmall

theorem far_cost {x Y X : ℕ} {ε : ℝ} (hε : 0 < ε) (hL : 1 ≤ log Y)
    (hx : 1 ≤ X) (hu : X ≤ Y) (hεL : 9/ε ≤ log Y) :
    (x:ℝ)/(log Y)^(3:ℝ) ≤ ε*x/(1+log X/log 2)^2 := by
  have hl := zero_lt_one.trans_le hL
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hh : 0 ≤ log X := log_nonneg (by exact_mod_cast hx)
  have hh' := Real.log_le_log (show (0:ℝ) < X by exact_mod_cast hx) (Nat.cast_le.mpr hu)
  have h3 := Real.log_le_sub_one_of_pos (by positivity : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h3
  have hb : log X/log 2 ≤ 2*log Y := (div_le_iff₀ h2).mpr (by nlinarith)
  have h4 : 9 ≤ log Y*ε := (div_le_iff₀ hε).mp hεL
  rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,div_le_div_iff₀
    (by positivity) (by positivity)]
  calc
    _ ≤ (x:ℝ)*(3*log Y)^2 := by gcongr;linarith
    _ = 9*((x:ℝ)*(log Y)^2) := by ring
    _ ≤ log Y*ε*((x:ℝ)*(log Y)^2) := by gcongr
    _ = _ := by ring

def CutProducer (K : ℕ) (A H : ℝ) :=
  ∀ Nbands : ℕ, K ≤ Nbands → ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y →
    ∀ T ⊆ range Nbands, ∀ hcard : T.card=K, ∀ (m : SignedBox K) (j : ℕ) (c r : ℕ → ℂ),
      m.Z=roughCut (3/4) x →
      m.s=(fun i => localBands (1/10) x (T.orderIsoOfFin hcard i)) →
      m.A=markingProducts (localBands (1/10) x) T →
      (∀ k, ¬ Rough (roughCut (1/10) x) k → c k=0) →
      Witness m Y j A 3 H c r → CutBound m Y j A 3 H c r

set_option maxHeartbeats 1100000 in
theorem major_long_of_cut {η H : ℝ} (hη : 0 < η) (hη₁ : η < 1/4)
    (hA : 1 ≤ A) (hk : 1 ≤ K) (hh : 0 ≤ H) (h : CutProducer K A H) :
    MarkedSmall η (1/10) K (MajorZone A) roughVaughanLong := by
  apply markedSmall_long_of_farLayer (σ:=77/100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  apply farLayer_of_farBoxes
  intro N hN T hT ε hε
  obtain ⟨ht,hcard⟩ := mem_powersetCard.mp hT
  have hh' := eventual_witness (κ:=1/10) (σ:=77/100) (ρ:=3/4) (Q:=3) hA
    (by norm_num) (by norm_num) hη hη₁ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hh (by norm_num) hk N
  have hlim : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hh',h N hN,hlim.eventually_ge_atTop 48,hlim.eventually_ge_atTop (9/ε),
    hlim.eventually (tendsto_log_atTop.eventually_ge_atTop 1)] with Y hw hc hl hεL hlog
  intro x X hx α hα M hm hM U hu hU hbox
  apply le_trans _ (far_cost hε (by linarith) (hm.trans hM) hx.end_le hεL)
  apply le_of_not_gt
  intro hbig
  have hbad := fun flip M N hm hn hbox hbig =>
    hw x X hx flip M N hm hn hbox T ht hcard α hα hbig
  by_cases hm' : M ≤ U
  · obtain ⟨m,j,c,r,_,_,hz,hs,ha,hcr,hw'⟩ := hbad false M U hm' hU hbox hbig
    exact cut_contradiction hl hlog hw' (hc x X hx T ht hcard m j c r hz hs ha hcr hw')
  · obtain ⟨m,j,c,r,_,_,hz,hs,ha,hcr,hw'⟩ :=
      hbad true U M (by omega) hM (offBox_swap hbox) hbig
    exact cut_contradiction hl hlog hw' (hc x X hx T ht hcard m j c r hz hs ha hcr hw')

end
end SmoothPred.L5Box.SignedBox

end


section
open Set Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator Classical
noncomputable section
namespace SmoothPred.L5Box.Offset
open D5 D2 D6 V2.Count V2.BV V2.PhaseBV V2.Intrinsic TransitionMarkFibre V4 SignedBox
open MarkBox.VZone
variable {K : ℕ}
private theorem integrated_power_budget {L E : ℝ} {n : ℕ}
    (hL : 15 ≤ L) (hn : 1 ≤ n) :
    15*(L^(-(E+1)))^n ≤ exp (-(E*(n:ℝ)*log L)) := by
  have hL₀ : 0 < L := (by norm_num : (0:ℝ)<15).trans_le hL
  have hlog : log 15 ≤ log L := log_le_log (by norm_num) hL
  have hlog₀ : 0 ≤ log L := log_nonneg ((by norm_num : (1:ℝ)≤15).trans hL)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [rpow_def_of_pos hL₀,← exp_nat_mul,
    show (15:ℝ) = exp (log 15) by rw [exp_log (by norm_num)],← exp_add]
  apply exp_le_exp.mpr
  nlinarith only [hlog,mul_le_mul_of_nonneg_right hn' hlog₀]

def radius (m : MarkBox K) (d : ℕ) (L : ℝ) :=
  coordRadius (d6PathLength 1 L) ((8*m.H d:ℕ):ℝ)

def EBound (b : SignedBox K) (m : MarkBox K) (d : ℕ) (L G : ℝ)
    (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ) :=
  MiddleBound b m (marks 1 L) d (limitPV L) (radius m d L) (depth L) μ Z Δ ε (L^(-(G+9)))

set_option maxHeartbeats 1400000 in
theorem eventual_decay {C G : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G+8) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (b : SignedBox K) (m : MarkBox K) (d : ℕ),
      b.s=m.s → b.B=m.B → b.M=m.M → b.N=m.N →
      0 < d → m.disjoint → (∀ i p, p ∈ b.s i → p ≤ limitPV L) →
      exp ((1/10)*L) ≤ (m.U d:ℝ) → exp (L^(76/100:ℝ)/2)*(m.U d:ℝ) ≤ m.height →
      m.height ≤ exp (2*L) → ((8*m.H d:ℕ):ℝ) ≤ exp (C*L^(21/100:ℝ)) →
      (limitPV L:ℝ) ≤ exp (L^(1/5:ℝ)) →
      (∀ i, 1/4 ≤ bandV b.s i) → (∏ i, (bandV b.s i)⁻¹) ≤ exp C →
      ∀ (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
      (∀ i, (Z i:ℝ) ≤ exp (L^((1:ℝ)/5))) → (∀ i, 0 ≤ Δ i ∧ Δ i ≤ 1) →
      EBound b m d L G μ Z Δ ε →
      moment b d (limitPV L) (depth L)
        (m.enlargedTrimmed (marks 1 L) d (m.v1LocalGate μ Z Δ ε)) ≤
        2*signedVol b d*signedRate G L := by
  filter_upwards [eventually_signed_physical_model hC (by norm_num : (0:ℝ)<1/10) hG K,
    eventually_ge_atTop (15:ℝ)] with L htransfer hL
  intro b m d hs hb hm hn hd hdis hp hu hgap hheight hH hP hv htotal μ Z Δ ε hZ hΔ he
  have hL₀ : 0 < L := by linarith
  let n := d6PathLength 1 L
  let W := radius m d L
  let J := marks 1 L
  let R := depth L
  let P := limitPV L
  let S := m.enlargedTrimmed J d (m.v1LocalGate μ Z Δ ε)
  have hR : 0 < R := Nat.ceil_pos.mpr (by positivity)
  have hW : 1 ≤ W := Nat.ceil_pos.mpr (by positivity)
  have hV : 0 < m.height := by
    have hn' : 0 < m.N := by have := m.hN; omega
    unfold MarkBox.height; positivity
  let F := fun c : D5.Code n W K (J+1) P =>
    codeF m μ Z Δ ε c (m.U d) m.height 0 (v1CodeMask m μ Z Δ ε c (1/16))
  let Mdl := ∑ c ∈ compatibleCodes (fun i => ↑(b.s i)) (gate b d), ∑ _γ : DetOneRows (ZMod 1),
       Walk.codeWeight (bandV b.s) b.B b.D d c * modelAtom 1 16 1 2 1 c (F c)
  have hMdl : ‖Mdl‖ ≤ signedRate G L := by
    have hmid := model_bound hW hR b m hs hdis hp μ Z Δ ε hv d
      (show 0 ≤ L^(-(G+9)) by positivity) he
    refine hmid.trans ?_
    rw [show G+9=G+8+1 by ring]
    exact integrated_power_budget (E:=G+8) hL (show 1 ≤ 2*R by omega)
  have hp' : ∀ i p, p ∈ m.s i → p ≤ limitPV L := by rw [← hs]; exact hp
  have hReal := htransfer m b d (limitPV L) hs hb hd hdis hp' hu hgap hheight hH hP
    μ (bandV b.s) Z Δ ε (fun i => by linarith [hv i]) htotal hZ hΔ
  let Uv := (m.U d:ℝ)*m.height
  let X := moment b d P R S
  have hpv : 0 < Uv := mul_pos (Nat.cast_pos.mpr (m.hU hd)) hV
  have hqv : Uv ≤ signedVol b d := by
    have hu' : m.U d ≤ d*b.B*b.M := by rw [hb,hm]; exact Nat.div_le_self _ _
    have hv' : m.height ≤ (b.N:ℝ) := by rw [hn,MarkBox.height]; linarith [Nat.cast_nonneg (α:=ℝ) m.N]
    refine (mul_le_mul (Nat.cast_le.mpr hu') hv' hV.le (by positivity)).trans_eq ?_
    unfold signedVol; push_cast;ring
  have he' : ‖Uv⁻¹ • (X:ℂ)-Mdl‖ ≤ signedRate G L := by
    rw [show (X:ℂ) = traceOn S b d P n (bandV b.s) from trace_moment b hp d R S]
    exact hReal
  have hz := (norm_le_norm_sub_add (Uv⁻¹ • (X:ℂ)) Mdl).trans (add_le_add he' hMdl)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpv),Complex.norm_real,Real.norm_eq_abs] at hz
  have hh : |X| ≤ 2*Uv*signedRate G L := by
    have hquot : |X|/Uv ≤ 2*signedRate G L := by
      rw [div_eq_mul_inv,mul_comm |X|]; linarith only [hz]
    calc
      _ ≤ (2*signedRate G L)*Uv := (div_le_iff₀ hpv).mp hquot
      _ = _ := by ring
  exact ((le_abs_self X).trans hh).trans
    (mul_le_mul_of_nonneg_right (by gcongr) (exp_pos _).le)

end SmoothPred.L5Box.Offset
end

end


section
namespace SmoothPred.L5Box.Branch
open Finset Filter Real SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.CResidual.C4
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {K J : ℕ}
end
end SmoothPred.L5Box.Branch
namespace SmoothPred.L5Box
open TransitionMarkFibre D2 D3 D5
structure Branch (K : ℕ) where
  b : SignedBox K
  hb : 1 < b.B
  hn : 2 ≤ b.N
  mode : Option ℤ

namespace Branch
open Finset Real D6 SmoothPred.TransitionMarkFibre.MarkBox SmoothPred.CResidual.C4
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {K J : ℕ} (m : Branch K)
abbrev car := Offset.carrier m.b m.hb m.hn
abbrev complete (J d : ℕ) := m.b.states J d
def detMode (mode : Option ℤ) (e : SlotOp (Fin K) J ℕ) : ℤ :=
  (e.sharedProd:ℤ)*mode.getD ((e.oldProd:ℤ)-e.newProd)
def fullChoices (J d P : ℕ) (x y : PhysicalState K J) :=
  (choices m.b J d P x y).filter fun k =>
    crossV x.1 y.1 = detMode m.mode (decodeSlot (x,y,k))

theorem geometry {d : ℕ} {x : PhysicalState K J} (h : x ∈ m.complete J d) :
    (0 ≤ x.1.1 ∧ 0 ≤ x.1.2) ∧
    (m.car.U d ≤ x.1.1.natAbs ∧ x.1.1.natAbs ≤ 16*m.car.U d) ∧
    ((m.car.N+1)/2 ≤ x.1.2.natAbs ∧ x.1.2.natAbs ≤ 2*((m.car.N+1)/2)) ∧
    (∀ i j, x.2 i j ∈ m.car.s i) ∧ labelProdAt x ∣ x.1.1.natAbs :=
  m.car.enlarged_geometry (Offset.subset_enlarged m.b m.car rfl rfl rfl rfl h)
def badSource (J d : ℕ) (good : PhysicalState K J → Prop) :=
  (m.complete J d).filter (fun x => ¬ good x)
def badEdges (J d P : ℕ) (good : PhysicalState K J → Prop) : Finset (Directed K J) :=
  (m.badSource J d good).sigma (fun u => (m.complete J d).sigma (m.fullChoices J d P u))

theorem mem_badEdges {d P : ℕ} {good : PhysicalState K J → Prop} {e : Directed K J} :
    e ∈ m.badEdges J d P good ↔ e.1 ∈ m.complete J d ∧ ¬ good e.1 ∧
      e.2.1 ∈ m.complete J d ∧ e.2.2 ∈ m.fullChoices J d P e.1 e.2.1 := by
  unfold badEdges badSource
  simp only [mem_sigma,mem_filter]
  tauto

theorem source_canonical {d P : ℕ} (hd : 0 < d) {good : PhysicalState K J → Prop}
    {e : Directed K J} (he : e ∈ m.badEdges J d P good) :
    canonical e.1.1 (edgeComplement e.1.1) := by
  have hu := (m.mem_badEdges.mp he).1
  have h1 : 0 ≤ e.1.1.1 := (m.geometry hu).1.1
  have h2 : m.car.U d ≤ e.1.1.1.natAbs := (m.geometry hu).2.1.1
  have h3 := m.car.hU hd
  have h4 : IsCoprime e.1.1.1 e.1.1.2 := (m.b.vertexFacts hu).state.primitive
  exact edgeComplement_canonical ⟨by omega,h4⟩

def badEdgeCodes (J d P : ℕ) (good : PhysicalState K J → Prop) :=
  (m.badEdges J d P good).image edgeCode

def badEdgeFibre (J d P : ℕ) (good : PhysicalState K J → Prop) (c : EdgeCode K J) :=
  (m.badEdges J d P good).filter (fun e => edgeCode e = c)

theorem code_dst {d P : ℕ} {good : PhysicalState K J → Prop}
    {e : Directed K J} (he : e ∈ m.badEdges J d P good) :
    (edgeCode e).1.dst = e.2.1.2 := by
  exact (mem_choices.mp (mem_filter.mp (m.mem_badEdges.mp he).2.2.2).1).2.2.1

theorem root_range {d P : ℕ} (hd : 0 < d) {good : PhysicalState K J → Prop}
    {e : Directed K J} (he : e ∈ m.badEdges J d P good) :
    (0 ≤ e.1.1.1 ∧ 0 ≤ (edgeComplement e.1.1).1 ∧ 0 ≤ e.1.1.2) ∧
    (m.car.U d ≤ (edgeRoot e).u ∧ (edgeRoot e).u ≤ 16*m.car.U d) ∧
    ((m.car.N+1)/2 ≤ (edgeRoot e).v ∧ (edgeRoot e).v ≤ 2*((m.car.N+1)/2)) := by
  have hu := (m.mem_badEdges.mp he).1
  have hg := m.geometry hu
  exact ⟨⟨hg.1.1,(m.source_canonical hd he).2.1,hg.1.2⟩,hg.2.1,hg.2.2.1⟩

theorem edgeRoot_inj {d P : ℕ} (hd : 0 < d) {good : PhysicalState K J → Prop} {c : EdgeCode K J} :
    Set.InjOn (edgeRoot : Directed K J → D3.Root) ↑(m.badEdgeFibre J d P good c) := by
  intro e he f hf h
  obtain ⟨he, hec⟩ := mem_filter.mp he
  obtain ⟨hf, hfc⟩ := mem_filter.mp hf
  have hc : edgeCode e = edgeCode f := hec.trans hfc.symm
  have hg₁ := (m.root_range hd he).1
  have hg₂ := (m.root_range hd hf).1
  simp only [edgeRoot,D3.Root.mk.injEq] at h
  have hup : e.1.1 = f.1.1 := Prod.ext (by omega) (by omega)
  have hu : e.1 = f.1 := Prod.ext hup (by rw [← code_src e, ← code_src f,hc])
  have hzp : e.2.1.1 = f.2.1.1 := by
    have hz : (edgeCode e).2 = (edgeCode f).2 := congrArg Prod.snd hc
    have hs := place_extract (m.source_canonical hd he).1 e.2.1.1
    have ht := place_extract (m.source_canonical hd hf).1 f.2.1.1
    change extract e.1.1 (edgeComplement e.1.1) e.2.1.1 =
      extract f.1.1 (edgeComplement f.1.1) f.2.1.1 at hz
    rw [hup] at hs hz
    rw [hz,ht] at hs
    exact hs.symm
  have hv : e.2.1 = f.2.1 := Prod.ext hzp (by rw [← m.code_dst he, ← m.code_dst hf,hc])
  have hk : e.2.2 = f.2.2 := by
    funext i
    rw [← code_at e i, ← code_at f i,hc]
  obtain ⟨u,v,k⟩ := e
  obtain ⟨u',v',k'⟩ := f
  dsimp only at hu hv hk ⊢
  rw [hu,hv,hk]

theorem edgeRoot_unit {d P : ℕ} (hd : 0 < d) {good : PhysicalState K J → Prop}
    {e : Directed K J} (he : e ∈ m.badEdges J d P good) : (edgeRoot e).IsUnit := by
  obtain ⟨h1,h2,h3⟩ := (m.root_range hd he).1
  simp only [D3.Root.IsUnit,edgeRoot,Int.natCast_natAbs,abs_of_nonneg h1,abs_of_nonneg h2,
    abs_of_nonneg h3]
  have hu := (m.source_canonical hd he).1
  change e.1.1.1 * (edgeComplement e.1.1).2 -
    e.1.1.2*(edgeComplement e.1.1).1 = 1 at hu
  linear_combination hu

theorem first_fraction_bounds {d P : ℕ} (hd : 0 < d) {good : PhysicalState K J → Prop}
    {e : Directed K J} (he : e ∈ m.badEdges J d P good) :
    0 ≤ ((edgeRoot e).c:ℝ)/(edgeRoot e).u ∧
      ((edgeRoot e).c:ℝ)/(edgeRoot e).u ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  have hu0 : 0 < (edgeRoot e).u := (m.car.hU hd).trans_le (m.root_range hd he).2.1.1
  apply (div_le_one (Nat.cast_pos.mpr hu0)).2
  apply Nat.cast_le.mpr
  have hlt := (m.source_canonical hd he).2.2
  have hr := (m.root_range hd he).1
  unfold edgeRoot
  dsimp
  omega


theorem code_second_coord {d P : ℕ} (_hd : 0 < d) {good : PhysicalState K J → Prop}
    {e : Directed K J} (he : e ∈ m.badEdges J d P good) :
    (edgeCode e).2.2 = detMode m.mode (edgeCode e).1 :=
  (mem_filter.mp (m.mem_badEdges.mp he).2.2.2).2

end
end SmoothPred.L5Box.Branch

end


section
namespace SmoothPred.L5Box.Branch
open Finset Filter Real SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.CResidual.C4
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {K J : ℕ} (m : Branch K)
theorem edgeValid {d P : ℕ} {good : PhysicalState K J → Prop} {e : Directed K J}
    (he : e ∈ m.badEdges J d P good) : (edgeCode e).1.Valid m.car.bands :=
  (mem_choices.mp (mem_filter.mp (m.mem_badEdges.mp he).2.2.2).1).2.1

theorem edgeTags_prime {d P : ℕ} {good : PhysicalState K J → Prop} {e : Directed K J}
    (he : e ∈ m.badEdges J d P good) : ∀ p ∈ edgeTags (edgeCode e).1, p.Prime := by
  intro p hp
  unfold edgeTags at hp
  rcases mem_union.mp hp with hp|hp
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hp
    rw [code_src]
    exact m.car.hp _ _ ((m.geometry (m.mem_badEdges.mp he).1).2.2.2.1 i j)
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hp
    rw [m.code_dst he]
    exact m.car.hp _ _ ((m.geometry (m.mem_badEdges.mp he).2.2.1).2.2.2.1 i j)

private theorem slot_divides_horiz {d : ℕ} {u : PhysicalState K J}
    (hu : u ∈ m.complete J d) (i : Fin K) (j : Fin (J+1)) :
    (u.2 i j:ℤ) ∣ u.1.1 := by
  have h := m.geometry hu
  have hh : u.2 i j ∣ labelProdAt u := (dvd_prod_of_mem (u.2 i) (mem_univ j)).trans
    (dvd_prod_of_mem (fun i => ∏ j, u.2 i j) (mem_univ i))
  have hp := hh.trans h.2.2.2.2
  have hp' : (u.2 i j:ℤ) ∣ (u.1.1.natAbs:ℤ) := by exact_mod_cast hp
  simpa only [Int.natCast_natAbs,abs_of_nonneg h.1.1] using hp'



theorem edge_labelled_line {d P : ℕ} (hd : 0 < d) {good : PhysicalState K J → Prop}
    {c : EdgeCode K J} {p : ℕ} (hp : p ∈ edgeTags c.1)
    (hc : (m.badEdgeFibre J d P good c).Nonempty) :
    ∃ x y z w : ℤ, x*w-y*z=1 ∧ ∀ e ∈ m.badEdgeFibre J d P good c,
      (p:ℤ) ∣ ((edgeRoot e).u:ℤ)*x + ((edgeRoot e).c:ℤ)*y := by
  unfold edgeTags at hp
  rcases mem_union.mp hp with hp|hp
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hp
    refine ⟨1,0,0,1,by decide,?_⟩
    intro e he
    obtain ⟨he,hcode⟩ := mem_filter.mp he
    have hu := (m.mem_badEdges.mp he).1
    have hh := m.slot_divides_horiz hu i j
    have hc1 : (edgeCode e).1 = c.1 := congrArg Prod.fst hcode
    have hr : c.1.src i j = e.1.2 i j := by rw [← hc1,code_src]
    rw [hr,edgeRoot]
    simp only [Int.natCast_natAbs,abs_of_nonneg (m.root_range hd he).1.1,mul_one,mul_zero,add_zero]
    exact hh
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hp
    obtain ⟨e,he⟩ := hc
    obtain ⟨he,hcode⟩ := mem_filter.mp he
    have hv := (m.mem_badEdges.mp he).2.2.1
    have hz : c.2 = extract e.1.1 (edgeComplement e.1.1) e.2.1.1 := (congrArg Prod.snd hcode).symm
    have hep : D5.place e.1.1 (edgeComplement e.1.1) c.2 = e.2.1.1 := by
      rw [hz,place_extract (m.source_canonical hd he).1]
    have hcop : IsCoprime c.2.1 c.2.2 := (place_primitive (m.source_canonical hd he).1 c.2).mp
      (by rw [hep]; exact (m.b.vertexFacts hv).state.primitive)
    obtain ⟨w,z,hwz⟩ := hcop
    refine ⟨c.2.1,c.2.2,-z,w,by linear_combination hwz,?_⟩
    intro f hf
    obtain ⟨hf,hcode'⟩ := mem_filter.mp hf
    have hv' := (m.mem_badEdges.mp hf).2.2.1
    have hc1 : (edgeCode f).1 = c.1 := congrArg Prod.fst hcode'
    have hr : c.1.dst i j = f.2.1.2 i j := by rw [← hc1,m.code_dst hf]
    rw [hr,edgeRoot]
    have hgeom := (m.root_range hd hf).1
    simp only [Int.natCast_natAbs,abs_of_nonneg hgeom.1,abs_of_nonneg hgeom.2.1]
    have hz' : c.2 = extract f.1.1 (edgeComplement f.1.1) f.2.1.1 := (congrArg Prod.snd hcode').symm
    have he' : f.1.1.1*c.2.1+(edgeComplement f.1.1).1*c.2.2 = f.2.1.1.1 :=
      congrArg Prod.fst (by rw [hz',place_extract (m.source_canonical hd hf).1] :
        D5.place f.1.1 (edgeComplement f.1.1) c.2 = f.2.1.1)
    rw [he']
    exact m.slot_divides_horiz hv' i j




theorem edge_tau_range {d P : ℕ} (hd : 0 < d) {good : PhysicalState K J → Prop}
    {c : EdgeCode K J} {e : Directed K J} (he : e ∈ m.badEdgeFibre J d P good c) :
    (1:ℝ)/16 ≤ (c.2.1:ℝ)+angleOf (edgeRoot e)*(c.2.2:ℝ) ∧
      (c.2.1:ℝ)+angleOf (edgeRoot e)*(c.2.2:ℝ) ≤ 16 := by
  obtain ⟨he,hcode⟩ := mem_filter.mp he
  have g1 := m.geometry (m.mem_badEdges.mp he).1
  have g2 := m.geometry (m.mem_badEdges.mp he).2.2.1
  have hs := (m.root_range hd he).1
  have hU : (0:ℝ) < m.car.U d := by exact_mod_cast m.car.hU hd
  have hcast {z : ℤ} (hz : 0 ≤ z) : (z.natAbs:ℝ) = (z:ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) (Int.natAbs_of_nonneg hz)
  have h1 : (m.car.U d:ℝ) ≤ (e.1.1.1:ℝ) := by
    have h : (m.car.U d:ℝ) ≤ (e.1.1.1.natAbs:ℝ) := by exact_mod_cast g1.2.1.1
    rwa [hcast hs.1] at h
  have h2 : (e.1.1.1:ℝ) ≤ 16*(m.car.U d:ℝ) := by
    have h : (e.1.1.1.natAbs:ℝ) ≤ 16*(m.car.U d:ℝ) := by exact_mod_cast g1.2.1.2
    rwa [hcast hs.1] at h
  have h3 : (m.car.U d:ℝ) ≤ (e.2.1.1.1:ℝ) := by
    have h : (m.car.U d:ℝ) ≤ (e.2.1.1.1.natAbs:ℝ) := by exact_mod_cast g2.2.1.1
    rwa [hcast g2.1.1] at h
  have h4 : (e.2.1.1.1:ℝ) ≤ 16*(m.car.U d:ℝ) := by
    have h : (e.2.1.1.1.natAbs:ℝ) ≤ 16*(m.car.U d:ℝ) := by exact_mod_cast g2.2.1.2
    rwa [hcast g2.1.1] at h
  have hu : (0:ℝ) < (e.1.1.1:ℝ) := hU.trans_le h1
  have hz : c.2 = extract e.1.1 (edgeComplement e.1.1) e.2.1.1 := (congrArg Prod.snd hcode).symm
  have heq : D5.place e.1.1 (edgeComplement e.1.1) c.2 = e.2.1.1 := by
    rw [hz,place_extract (m.source_canonical hd he).1]
  have hp : ((e.1.1.1:ℝ)*(c.2.1:ℝ)+(edgeComplement e.1.1).1*(c.2.2:ℝ)) =
      (e.2.1.1.1:ℝ) := by exact_mod_cast congrArg Prod.fst heq
  have ht : (c.2.1:ℝ)+angleOf (edgeRoot e)*(c.2.2:ℝ) = (e.2.1.1.1:ℝ)/(e.1.1.1:ℝ) := by
    change (c.2.1:ℝ)+((edgeComplement e.1.1).1.natAbs:ℝ)/(e.1.1.1.natAbs:ℝ)*(c.2.2:ℝ) = _
    rw [hcast hs.1,hcast hs.2.1]
    apply (eq_div_iff hu.ne').2
    field_simp [hu.ne']
    linear_combination hp
  rw [ht,le_div_iff₀ hu,div_le_iff₀ hu]
  constructor <;> linarith

theorem bad_edge_fibre_wedge {d P : ℕ} (hd : 0 < d)
    (hUV : m.car.U d ≤ (m.car.N+1)/2) {good : PhysicalState K J → Prop}
    {c : EdgeCode K J} (hc : c ∈ m.badEdgeCodes J d P good)
    {ι : Type*} (I : Finset ι) (lo hi : ι → ℝ)
    (hab : ∀ i ∈ I, 0 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ 1)
    (hcov : ∀ e ∈ m.badEdgeFibre J d P good c, ∃ i ∈ I,
      angleOf (edgeRoot e) ∈ Set.Icc (lo i) (hi i)) :
    let S : ℝ := (∏ p ∈ edgeTags c.1, p : ℕ)
    ((m.badEdgeFibre J d P good c).card:ℝ)/((m.car.U d:ℝ)*(((m.car.N+1)/2:ℕ):ℝ)) ≤
      16*(16^2*(∑ i ∈ I, (hi i-lo i))/S +
        (I.card:ℝ)*(3*16/(m.car.U d:ℝ)+2*S/(m.car.U d:ℝ)^2)) := by
  let U := m.car.U d
  let V := (m.car.N+1)/2
  let F := m.badEdgeFibre J d P good c
  let Q := F.image edgeRoot
  let R (i : ι) := Q.filter fun q => angleOf q ∈ Set.Icc (lo i) (hi i)
  have hFne : F.Nonempty := by
    obtain ⟨e,he,hcode⟩ := mem_image.mp hc
    exact ⟨e, mem_filter.mpr ⟨he,hcode⟩⟩
  have hprime : ∀ p ∈ edgeTags c.1, p.Prime := by
    obtain ⟨e,he⟩ := hFne
    obtain ⟨he,hcode⟩ := mem_filter.mp he
    rw [← hcode]
    exact m.edgeTags_prime he
  have hQ : I.biUnion R = Q := by
    ext q
    rw [mem_biUnion]
    constructor
    · rintro ⟨i,_,h⟩
      exact (mem_filter.mp h).1
    · intro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      obtain ⟨i,hi',hp⟩ := hcov _ he
      exact ⟨i,hi',mem_filter.mpr ⟨h,hp⟩⟩
  have hun (i) (_ : i ∈ I) (q) (hq : q ∈ R i) : q.IsUnit := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_filter.mp hq).1
    exact m.edgeRoot_unit hd (mem_filter.mp he).1
  have hw : ∀ i ∈ I, ∀ q ∈ R i, U ≤ q.u ∧ q.u ≤ U+15*U ∧
      lo i ≤ angleOf q ∧ angleOf q ≤ hi i ∧ V ≤ q.v ∧ q.v ≤ V+V := by
    intro i _ q hq
    obtain ⟨hq',hl,hh⟩ := mem_filter.mp hq
    obtain ⟨e,he,rfl⟩ := mem_image.mp hq'
    obtain ⟨_,⟨h1,h2⟩,h3,h4⟩ := m.root_range hd (mem_filter.mp he).1
    exact ⟨h1,by dsimp [U]; omega,hl,hh,h3,by dsimp [V]; omega⟩
  have htags : ∀ p ∈ edgeTags c.1, ∃ x y z w : ℤ, x*w-y*z=1 ∧
      ∀ i ∈ I, ∀ q ∈ R i, (p:ℤ) ∣ (q.u:ℤ)*x+(q.c:ℤ)*y := by
    intro p hp
    obtain ⟨x,y,z,w,hunit,hdiv⟩ := m.edge_labelled_line hd hp hFne
    refine ⟨x,y,z,w,hunit,?_⟩
    intro i _ q hq
    obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_filter.mp hq).1
    exact hdiv _ he
  have hf := card_labelled_real_wedges_normalized (X := 15*U) (Y := V) (edgeTags c.1)
    I lo hi R (m.car.hU hd) hUV 15 (by norm_num)
    (by simp [U]) (by dsimp [V]; linarith [Nat.cast_nonneg (α := ℝ) ((m.car.N+1)/2)])
    hprime hab hun hw htags
  rw [hQ,show Q.card = F.card from card_image_of_injOn (m.edgeRoot_inj hd)] at hf
  simp only [show (15:ℝ)+1=16 by norm_num] at hf
  exact hf


end
end SmoothPred.L5Box.Branch

end
