import Mathlib
import Mathlib.Analysis.Calculus.MeanValue
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle024
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle041
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle042
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle043
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle050

section
open Finset Real Filter
open scoped Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.TransitionMarkFibre.MarkBox.VZone
open SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Count SmoothPred.V4.Actual
open SmoothPred.M3 SmoothPred.V5PhysicalCutoff
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

def ambientRate (B q τ : ℝ) :=
  (q^(-(1/4000:ℝ))*(1+|τ|)^(-(1/20:ℝ))+B^(-(1/600:ℝ)))*
    (1+log (2+B^(1/300:ℝ)))

def AmbientEstimate : Prop :=
  ∃ B₀ R : ℝ, 0 ≤ R ∧
    ∀ {K d D W q : ℕ} [NeZero q] {m : MarkBox K} {ρ : ℝ}
      {S T : Finset (Repeat.Node (Fin K))} (C : ChartEnvelope m d D W q ρ S T)
      (τ : ℝ) (a : ℤ) (γ : DetOneRows (ZMod q)),
      IsUnit (a:ZMod q) → B₀ ≤ (m.B:ℝ) →
      (q:ℝ) ≤ (m.B:ℝ)^(1/3600:ℝ) → |τ| ≤ 128*(m.B:ℝ)^(1/3600:ℝ) →
      ∀ {N : ℕ} [NeZero N], N=q*⌈(m.B:ℝ)^10⌉₊ → (m.B:ℝ)^10 ≤ N →
      (N:ℝ) ≤ (m.B:ℝ)^12 →
      ‖C.ambientMajor N τ a γ (cutoff C.windowLinear)‖ ≤ R*ambientRate m.B q τ

theorem ambientRate_lower (B q τ : ℝ) (hb : 0 < B) (hq : 0 < q) :
    B^(-(1/600:ℝ)) ≤ ambientRate B q τ := by
  have hlog := Real.log_nonneg (show 1 ≤ 2+B^(1/300:ℝ) by
    linarith [rpow_nonneg hb.le (1/300:ℝ)])
  unfold ambientRate
  exact (le_add_of_nonneg_left (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) (by linarith))

set_option maxHeartbeats 1500000 in
theorem principal_of_ambient (h : AmbientEstimate) (K : ℕ) (C v : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ PrincipalDecay K C v (1/4000) (1/20) (1/600) R := by
  obtain ⟨B₀,R,hR,hbound⟩ := h
  let M := Taylor.minorConstant 2000000000000
  have hm : 0 < M := Taylor.minorConstant_pos (by norm_num)
  refine ⟨R+M,by positivity,?_⟩
  filter_upwards [eventually_transition_subpower
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)≤1)
    (by norm_num : (0:ℝ)<1/3600) 1,
    eventually_transition_subpower
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)≤0)
    (by norm_num : (0:ℝ)<1/300) 2,
    eventually_transition_subpower
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)≤0)
    (by norm_num : (0:ℝ)<1) (max B₀ 81)] with L hsub hP hB
  intro m d P q iq a β μ ν Z Δ ε hBand hG hSpace hGcd hq hβ s hs t ht ρ hρ γ D S T H F
  have hB' := hB _ hG.lower
  have hP' := hP _ hG.lower
  have hsub' := hsub _ hG.lower
  simp only [one_mul,zero_mul,exp_zero,mul_one,Real.rpow_one] at hB' hP' hsub'
  obtain ⟨hb0,hb⟩ := max_le_iff.mp hB'
  have hb1 : (1:ℝ) ≤ m.B := by linarith only [hb]
  have hq' := hq.trans hsub'
  have hqb : (q:ℝ) ≤ m.B := hq'.trans (by
    simpa using rpow_le_rpow_of_exponent_le hb1 (by norm_num : (1:ℝ)/3600 ≤ 1))
  let τ := transitionOscillation m d D β s t
  have hτ : |τ| ≤ 128*(m.B:ℝ)^(1/3600:ℝ) :=
    (transitionOscillation_scale m hG.pos ⟨H.dLo,H.dHi⟩ β s t hs ht).2.trans
      (by linarith only [hβ,hsub'])
  obtain ⟨N,T₀,hN,_,hN0,_,hl,hu,_,_⟩ :=
    choose_period (by linarith only [hb] : (2:ℝ) ≤ m.B) (NeZero.pos q) hqb
  letI : NeZero N := ⟨hN0.ne'⟩
  have hn : (4:ℝ)*m.B ≤ N :=
    (show (4:ℝ)*m.B ≤ (m.B:ℝ)^2 by nlinarith only [hb]).trans
      ((pow_le_pow_right₀ hb1 (by norm_num : 2 ≤ 10)).trans hl)
  have ha := (ZMod.isUnit_intCast_iff_isCoprime a q).mpr ((Int.isCoprime_iff_gcd_eq_one.mpr hGcd).symm)
  have hh := hbound H τ a γ ha hb0 hq' hτ hN hl hu
  have hc := H.principal_of_major hN hn hBand.disj β (m.U d) m.height s t a γ _
    H.cutoff_eq_one hb hP' hq' hτ _ hh F
  have hr := ambientRate_lower _ _ τ (zero_lt_one.trans_le hb1)
    (Nat.cast_pos.mpr (NeZero.pos q))
  have hp : 0 ≤ ambientRate m.B q τ := (by positivity : 0 ≤ (m.B:ℝ)^(-(1/600:ℝ))).trans hr
  have hcap : R*ambientRate m.B q τ+M*(m.B:ℝ)^(-(1/600:ℝ)) ≤
      (R+M)*ambientRate m.B q τ := by
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hm.le)
  apply hc.trans
  rw [mul_assoc (R+M)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcap 2)
    (sum_nonneg fun _ _ => sq_nonneg _)

end SmoothPred.TransitionMarkFibre.MarkBox.VZone
namespace SmoothPred.Assembly
open SmoothPred.TransitionMarkFibre.MarkBox SmoothPred.TransitionMarkFibre.MarkBox.VZone

theorem exactGoal_of_ambient (h : AmbientEstimate) : ExactGoal := by
  obtain ⟨K,hk,hr⟩ := exists_transition_rank
  obtain ⟨R,hR,hp⟩ := principal_of_ambient h K (constD K) loD
  exact exactGoal_of_principal_decay hk hr (by norm_num) (by norm_num) (by norm_num) hR hp

end SmoothPred.Assembly
end

end


section
open Finset Real Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Count
open SmoothPred.M3 SmoothPred.M1WindowBound SmoothPred.M1Operator
open SmoothPred.M2PhysicalBridge SmoothPred.M2GramSupport SmoothPred.M2GateFibre SmoothPred.M2GoodGram
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K d D W q N : ℕ} [NeZero q] [NeZero N] {m : MarkBox K} {ρ : ℝ}
variable {S T : Finset (Repeat.Node (Fin K))} (C : ChartEnvelope m d D W q ρ S T)

theorem ChartEnvelope.cyclePos_injective :
    Function.Injective (cyclePos (N:=N) (V:=↥C.geoFin) Subtype.val) := by
  intro x y h
  apply Prod.ext
  · apply Subtype.ext
    exact Prod.ext (congrArg (fun z : Pos3 => z.1) h) (congrArg (fun z : Pos3 => z.2.1) h)
  · have hh := congrArg (fun z : Pos3 => (z.2.2:ZMod N)) h
    simpa only [cyclePos,ZMod.coe_valMinAbs] using hh

set_option maxHeartbeats 2000000 in
theorem ChartEnvelope.majorGroup_pair_certificate
    (L R : Finset (↥C.geoFin × ZMod N)) :
    ∃ C₀ : ℝ, 0<C₀ ∧
    ∀ {d' m' H : ℕ} [NeZero H] [NeZero m']
      (hN : N=q*d') (hH : H=q*m') (τ P : ℝ) (r : ℕ), r.Coprime m' →
      ∀ (a : (ZMod q)ˣ) (γ : (DetOneRows (ZMod q))) (w : X→X→ℂ) (σ δ : ℝ),
      WindowCertificate P (physicalW w C.windowLinear τ) σ → 0≤δ →
      ∀ (f : L→ℂ) (g : R→ℂ),
      let hB : (0:ℝ) < m.B := by exact_mod_cast (Nat.zero_lt_one.trans m.hB)
      let h1 : 0<C.A₁ := (rpow_pos_of_pos hB _).trans_le C.scale₁
      let h2 : 0<C.A₂ := (rpow_pos_of_pos hB _).trans_le C.scale₂
      let lp (i : L) := cyclePos Subtype.val i.val
      let rp (i : R) := cyclePos Subtype.val i.val
      let lcell := ringCells lp (C.cyclePos_injective.comp Subtype.val_injective) (NeZero.pos H) h1 h2 hB C.area
      let rcell := ringCells rp (C.cyclePos_injective.comp Subtype.val_injective) (NeZero.pos H) h1 h2 hB C.area
      let WW := realWindow P (physicalW w C.windowLinear τ)
      (∀ i j, ∀ x∈lcell.region i, ∀ y∈rcell.region j,
        ‖WW x y-WW (anchor C.A₁ C.A₂ m.B (lp i)) (anchor C.A₁ C.A₂ m.B (rp j))‖≤δ) →
      ‖finitePair (fun i j => majorGroupMatrix Subtype.val a
        (scaledRootColumn γ D C.C₁) (scaledRootColumn γ D C.C₂)
        (C.liftedWindow τ w) m' r (P/(m.B:ℝ)) i.val j.val) f g‖ ≤
        (C₀*(q:ℝ)^(-(1:ℝ)/4000)*σ +(q:ℝ)/(m.B:ℝ)^2*δ*
          (sqrt (Fintype.card ↥L:ℝ)*sqrt (Fintype.card ↥R:ℝ))) * (vectorNorm f*vectorNorm g) := by
  obtain ⟨C₀,hC₀,h⟩ := m3_single_group_certified (L:=↥L) (M:=↥R)
  refine ⟨C₀,hC₀,?_⟩
  intro d' m' H iH im hN hH τ P r hr a γ w σ δ hcert hδ f g
  dsimp only
  intro hmesh
  have hB : (0:ℝ) < m.B := by exact_mod_cast (Nat.zero_lt_one.trans m.hB)
  have h1 : 0<C.A₁ := (rpow_pos_of_pos hB _).trans_le C.scale₁
  have h2 : 0<C.A₂ := (rpow_pos_of_pos hB _).trans_le C.scale₂
  let keep (x : Row H) := jointlyCoprime H x.1
  have hp (x : ↥C.geoFin × ZMod N) : keep (ringRow H (cyclePos Subtype.val x)) := by
    exact C.cycle_primitive (R:=H) x
  have hh := h (q:=q) (R:=H) (m:=m') (hH.trans (mul_comm _ _)) a r hr
    (scaledRootColumn γ D C.C₁) (scaledRootColumn γ D C.C₂) (C.modular_columns_det_one γ)
    keep keep (fun _ hk => hk.coprime_dvd_right ⟨m',hH⟩) (fun _ hk => hk.coprime_dvd_right ⟨m',hH⟩) C.A₁ C.A₂ m.B P
    h1 h2 hB C.area (fun i => cyclePos Subtype.val i.val) (fun i => cyclePos Subtype.val i.val)
    (C.cyclePos_injective.comp Subtype.val_injective) (C.cyclePos_injective.comp Subtype.val_injective)
    (physicalW w C.windowLinear τ) f g σ δ hcert hδ hmesh
  refine le_trans (le_of_eq ?_) hh
  unfold finitePair
  apply congrArg norm
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have hval : (((a:ZMod q).val:ℤ):ZMod q)=(a:ZMod q) := by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have hp' := C.majorGroup_physical hN hH τ P r ((a:ZMod q).val:ℤ) γ w i.val j.val
  rw [hval] at hp'
  dsimp only
  rw [hp']
  simp only [rawRotated_spell,true_and,ite_true,hp,Complex.ofReal_natCast]

end SmoothPred.V4.Actual
end

end


section
namespace SmoothPred.M3
open Set Filter Real SmoothPred.M1Oscillation
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 1800000 in
def HasAxisChain (n : ℕ) (b M : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ F : ℕ → ℝ → ℂ, F 0=f ∧ (∀ k t, HasDerivAt (F k) (F (k+1) t) t) ∧
   (∀ k t, b < |t| → F k t = 0) ∧ (∀ t, ‖F n t‖ ≤ M)

namespace Axis
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 1800000 in
abbrev Jet (E : Type) := E × ℝ × ℝ × ℝ

set_option maxHeartbeats 1800000 in
def lift (x : ℝ→E) (u c t : ℝ) : Jet E := (x t,t⁻¹,u,c)
set_option maxHeartbeats 1800000 in
def tangent (v : E) (s : Jet E) : Jet E := (v,-s.2.1^2,0,0)

set_option maxHeartbeats 1800000 in
def amp (w : E→ℂ) (v : E) : ℕ → Jet E → ℂ
  | 0 => fun s => w s.1
  | k+1 => fun s => (s.2.2.1:ℂ) * (fderiv ℝ (amp w v k) s) (tangent v s)
       + amp w v k s * (Complex.I * ((-s.2.2.2 * s.2.1^2 : ℝ) : ℂ))

set_option maxHeartbeats 1800000 in
theorem smooth {w : E→ℂ} (hw : ContDiff ℝ ∞ w) (v : E) (k : ℕ) :
    ContDiff ℝ ∞ (amp w v k) := by
  induction k with
  | zero => exact hw.comp contDiff_fst
  | succ k ih =>
    rw [amp]
    have hd : ContDiff ℝ ∞ (fderiv ℝ (amp w v k)) := ih.fderiv_right (by simp)
    have ht : ContDiff ℝ ∞ (tangent v) := by unfold tangent; fun_prop
    have h1 := hd.clm_apply ht
    have h2 : ContDiff ℝ ∞ (fun s : Jet E => (s.2.2.1:ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun s : Jet E => s.2.2.1))
    have h3 : ContDiff ℝ ∞ (fun s : Jet E => ((-s.2.2.2*s.2.1^2:ℝ):ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun s : Jet E => -s.2.2.2*s.2.1^2))
    exact (h2.mul h1).add (ih.mul (contDiff_const.mul h3))

set_option maxHeartbeats 1800000 in
theorem lift_deriv {x : ℝ→E} {v : E} (hx : ∀ t, HasDerivAt x v t)
    (u c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (lift x u c) (tangent v (lift x u c t)) t := by
  have h : HasDerivAt (fun s : ℝ => s⁻¹) (-(t⁻¹)^2) t := by
    simpa [inv_pow] using (hasDerivAt_inv ht)
  exact (hx t).prodMk (h.prodMk ((hasDerivAt_const t u).prodMk (hasDerivAt_const t c)))

set_option maxHeartbeats 1800000 in
def chain (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => f
  | k+1 => deriv (chain f k)

set_option maxHeartbeats 1800000 in
theorem chain_off {f : ℝ→ℂ} {S : Set ℝ} (hS : IsClosed S)
    (hf : ∀ t, f t ≠ 0 → t ∈ S) (k : ℕ) {t : ℝ} (ht : t ∉ S) :
    chain f k t = 0 := by
  induction k generalizing t with
  | zero => exact not_ne_iff.mp (mt (hf t) ht)
  | succ k ih =>
    have hz : chain f k =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [hS.isOpen_compl.mem_nhds ht] with y hy using ih hy
    exact ((hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq hz).deriv
end Axis
end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Set Filter Real SmoothPred.M1Oscillation
open scoped Topology ContDiff
noncomputable section

namespace Axis
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 2000000 in
def formula (w : E → ℂ) (v : E) (x : ℝ → E) (L c d : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  (L:ℂ)^k * amp w v k (lift x L⁻¹ (c / L) t) * osc (c*t⁻¹ + d)

set_option maxHeartbeats 2000000 in
theorem formula_deriv {w : E→ℂ} (hw : ContDiff ℝ ∞ w) {x : ℝ→E} {v : E}
    (hx : ∀ t, HasDerivAt x v t) {L : ℝ} (hL : 1 ≤ L) (c d : ℝ) (k : ℕ)
    {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (formula w v x L c d k) (formula w v x L c d (k+1) t) t := by
  have ho : HasDerivAt (fun s : ℝ => s⁻¹) (-(t⁻¹)^2) t := by
    simpa [inv_pow] using (hasDerivAt_inv ht)
  have hg := osc_hasDeriv (((ho.const_mul c).add_const d))
  have hh := ((smooth hw v k).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (lift_deriv hx L⁻¹ (c/L) ht)
  have hp := (hh.const_mul ((L:ℂ)^k)).mul hg
  have hL' : (L:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by linarith)
  convert hp using 1
  · rfl
  simp only [formula,amp,Function.comp_apply,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_div,pow_succ,lift]
  field_simp
set_option maxHeartbeats 2000000 in
theorem formula_eq {w : E→ℂ} (hw : ContDiff ℝ ∞ w) {x : ℝ→E} {v : E}
    (hx : ∀ t, HasDerivAt x v t) {L : ℝ} (hL : 1 ≤ L) (c d : ℝ)
    {f : ℝ → ℂ} (hf : ∀ t, f t=w (x t)*osc (c*t⁻¹+d)) (k : ℕ)
    {t : ℝ} (ht : t ≠ 0) : chain f k t = formula w v x L c d k t := by
  induction k generalizing t with
  | zero => simp [chain,formula,amp,lift,hf]
  | succ k ih =>
    have he : chain f k =ᶠ[𝓝 t] formula w v x L c d k := by
      filter_upwards [isOpen_ne.mem_nhds ht] with s hs using ih hs
    exact ((formula_deriv hw hx hL c d k ht).congr_of_eventuallyEq he).deriv

set_option maxHeartbeats 2000000 in
theorem bound {w : E→ℂ} (hw : ContDiff ℝ ∞ w) (v : E)
    {S : Set E} (hS : IsCompact S) (a b D : ℝ) (ha : 0<a) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (x : ℝ → E), (∀ t, HasDerivAt x v t) →
      ∀ L c d : ℝ, 1≤L → ∀ (f : ℝ→ℂ), (∀ t, f t=w (x t)*osc (c*t⁻¹+d)) →
      (∀ t, f t ≠ 0 → x t ∈ S ∧ t ∈ Icc a b ∧ |c| ≤ L * D) →
      HasAxisChain n b (C*L^n) f := by
  have hc := hS.prod ((isCompact_Icc (a:=(0:ℝ)) (b:=a⁻¹)).prod
    ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod (isCompact_Icc (a:=-D) (b:=D))))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (smooth hw v n).continuous.continuousOn
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro x hx L c d hL f hf hs
  have hp : 0<L := by linarith
  let T := {t | x t ∈ S ∧ t ∈ Icc a b ∧ |c| ≤ L*D}
  have hT : IsClosed T := by
    have hcont : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
    exact (hS.isClosed.preimage hcont).inter (isClosed_Icc.inter
      (isClosed_le (continuous_const : Continuous (fun _ : ℝ => |c|)) (continuous_const : Continuous (fun _ : ℝ => L*D))))
  refine ⟨chain f,rfl,?_,?_,?_⟩
  · intro k t
    by_cases ht : t ∈ T
    · have ht0 := (ha.trans_le ht.2.1.1).ne'
      rw [formula_eq hw hx hL c d hf (k+1) ht0]
      apply (formula_deriv hw hx hL c d k ht0).congr_of_eventuallyEq
      filter_upwards [isOpen_ne.mem_nhds ht0] with s h using formula_eq hw hx hL c d hf k h
    · rw [chain_off hT hs (k+1) ht]
      apply (hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [hT.isOpen_compl.mem_nhds ht] with s h using chain_off hT hs k h
  · intro k t ht
    apply chain_off hT hs k
    intro h
    rw [abs_of_pos (ha.trans_le h.2.1.1)] at ht
    exact (not_lt_of_ge h.2.1.2) ht
  · intro t
    by_cases ht : t ∈ T
    · have ht0 := ha.trans_le ht.2.1.1
      have hle : |c/L| ≤ D := by
        rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]; exact ht.2.2
      have hmem := hC (lift x L⁻¹ (c/L) t)
        ⟨ht.1,⟨by exact inv_nonneg.mpr ht0.le,inv_anti₀ ha ht.2.1.1⟩,
         ⟨inv_nonneg.mpr hp.le,inv_le_one_of_one_le₀ hL⟩,abs_le.mp hle⟩
      rw [formula_eq hw hx hL c d hf n ht0.ne',formula,norm_mul,osc_norm,mul_one,
        norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_comm]
      exact mul_le_mul_of_nonneg_right (hmem.trans (le_max_right _ _)) (by positivity)
    · rw [chain_off hT hs n ht,norm_zero]
      positivity
end Axis
end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Set Filter Real SmoothPred.M1Oscillation SmoothPred.M1Operator SmoothPred.M1Energy
  SmoothPred.M1WindowBound SmoothPred.M1Fibre SmoothPred.M1BadTubes
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 2200000 in
theorem HasAxisChain.mono {n : ℕ} {b M M' : ℝ} {f : ℝ → ℂ} (h : HasAxisChain n b M f)
    (hle : M ≤ M') : HasAxisChain n b M' f := by
  obtain ⟨F,h0,hd,hs,hM⟩ := h
  exact ⟨F,h0,hd,hs,fun t => (hM t).trans hle⟩

set_option maxHeartbeats 2200000 in
theorem physical_axis_chains (w : X→X→ℂ) (R a b P₀ : ℝ) (ha : 0<a)
    (hw : ContDiff ℝ ∞ (Function.uncurry w))
    (hs : ∀ x y, w x y ≠ 0 → x∈rect R a b ∧ y∈rect R a b) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Vec), ‖p‖ ≤ P₀ → ∀ (τ : ℝ) (x y : Vec) (z : ℝ),
      HasAxisChain n b (C*(1+|τ|)^n) (fun t => physicalW w p τ (x.1,x.2,t) (y.1,y.2,z)) ∧
      HasAxisChain n b (C*(1+|τ|)^n) (fun t => physicalW w p τ (x.1,x.2,z) (y.1,y.2,t)) := by
  have hR : IsCompact (rect R a b) := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  let coef : Vec × X × X → ℝ := fun u => 2*π*dot u.1 u.2.1.1*dot u.1 u.2.2.1
  have hc : Continuous coef := by unfold coef dot; fun_prop
  obtain ⟨D,hD⟩ := ((isCompact_closedBall (0:Vec) P₀).prod (hR.prod hR)).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨C₁,hC₁,h₁⟩ := Axis.bound hw ((0,1),0) (hR.prod hR) a b D ha n
  obtain ⟨C₂,hC₂,h₂⟩ := Axis.bound hw (0,(0,1)) (hR.prod hR) a b D ha n
  refine ⟨max C₁ C₂,hC₁.trans (le_max_left _ _),?_⟩
  intro p hp τ x y z
  have hp' : p ∈ Metric.closedBall (0:Vec) P₀ := by simpa using hp
  let c := 2*π*τ*dot p x*dot p y
  have hc' (s t : ℝ) (hs' : (x,s)∈rect R a b) (ht' : (y,t)∈rect R a b) :
      |c| ≤ (1+|τ|)*D := by
    have hd := hD (p,(x,s),(y,t)) ⟨hp',hs',ht'⟩
    rw [Real.norm_eq_abs] at hd
    rw [show c=τ*coef (p,(x,s),(y,t)) by dsimp [c,coef]; ring,abs_mul]
    exact mul_le_mul (by linarith) hd (abs_nonneg _) (by positivity)
  have hL : 1 ≤ 1+|τ| := by simp
  have hd (u : Vec) (t : ℝ) : HasDerivAt (fun r : ℝ => (u,r)) (0,1) t :=
    (hasDerivAt_const t u).prodMk (hasDerivAt_id' t)
  constructor
  · refine HasAxisChain.mono (M:=C₁*(1+|τ|)^n) ?_
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    apply h₁ (fun t => ((x,t),(y,z))) (fun t => (hd x t).prodMk (hasDerivAt_const t (y,z)))
      (1+|τ|) c (-c*z⁻¹) hL
    · intro t
      change w (x,t) (y,z)*osc (c*(t⁻¹-z⁻¹)) = w (x,t) (y,z)*osc (c*t⁻¹ + -c*z⁻¹)
      rw [mul_sub,neg_mul,sub_eq_add_neg]
    · intro t ht
      have hw' : w (x,t) (y,z) ≠ 0 := fun h => ht (by
        change w (x,t) (y,z)*_ = 0; rw [h,zero_mul])
      have hh := hs _ _ hw'
      exact ⟨hh,hh.1.2,hc' t z hh.1 hh.2⟩
  · refine HasAxisChain.mono (M:=C₂*(1+|τ|)^n) ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    apply h₂ (fun t => ((x,z),(y,t))) (fun t => (hasDerivAt_const t (x,z)).prodMk (hd y t))
      (1+|τ|) (-c) (c*z⁻¹) hL
    · intro t
      change w (x,z) (y,t)*osc (c*(z⁻¹-t⁻¹)) = w (x,z) (y,t)*osc (-c*t⁻¹+c*z⁻¹)
      rw [mul_sub,neg_mul,sub_eq_add_neg,add_comm]
    · intro t ht
      have hw' : w (x,z) (y,t) ≠ 0 := fun h => ht (by
        change w (x,z) (y,t)*_ = 0; rw [h,zero_mul])
      have hh := hs _ _ hw'
      rw [abs_neg]
      exact ⟨hh,hh.2.2,hc' z t hh.1 hh.2⟩

end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Set Real SmoothPred.M1Operator SmoothPred.M1Energy
  SmoothPred.M1WindowBound SmoothPred.M1Fibre
open scoped ContDiff
noncomputable section

set_option maxHeartbeats 1800000 in
theorem physical_cycle_cutoff (w : X→X→ℂ) (R a b P₀ : ℝ) (ha : 0<a)
    (hw : ContDiff ℝ ∞ (Function.uncurry w))
    (hs : ∀ x y, w x y ≠ 0 → x∈rect R a b ∧ y∈rect R a b) (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (p : Vec), ‖p‖ ≤ P₀ → ∀ (τ : ℝ)
      (V : Type*) (geo : V → ℤ×ℤ) (A C B : ℝ), 0 < B →
      ∀ (N : ℕ) [NeZero N], b < (N:ℝ)/B/2 → ∀ (T : ℕ), 0 < T →
      ∀ (x y : V × ZMod N),
      let W := fun (i j : V) (s t : ZMod N) => cycleWeight geo A C B (physicalW w p τ) (i,s) (j,t)
      ‖W x.1 y.1 x.2 y.2-cutBoth T (W x.1 y.1) x.2 y.2‖≤
        ((N:ℝ)+(N:ℝ)^2)*(D*(1+|τ|)^n*|1/B|^n)/(4*(T:ℝ)/(N:ℝ))^n := by
  obtain ⟨D,hD,h⟩ := physical_axis_chains w R a b P₀ ha hw hs n
  refine ⟨D,hD,?_⟩
  intro p hp τ V geo A C B hB N _ hS T hT x y
  let u : Vec := (((geo x.1).1:ℝ)/A,((geo x.1).2:ℝ)/C)
  let v : Vec := (((geo y.1).1:ℝ)/A,((geo y.1).2:ℝ)/C)
  let H := fun s t => physicalW w p τ (u.1,u.2,s) (v.1,v.2,t)
  have hf : ∀ z, HasAxisChain n b (D*(1+|τ|)^n) (fun s => H s z) :=
    fun z => (h p hp τ u v z).1
  have hg : ∀ z, HasAxisChain n b (D*(1+|τ|)^n) (H z) :=
    fun z => (h p hp τ u v z).2
  unfold HasAxisChain at hf hg
  choose F hf0 hfd hfz hfM using hf
  choose G hg0 hgd hgz hgM using hg
  exact centered_two_axis_cutoff (n:=n) hT hB hS (M:=D*(1+|τ|)^n) (by positivity)
    H F G hf0 hg0 hfz hgz (fun y k _ => hfd y k) (fun x k _ => hgd x k) hfM hgM x.2 y.2

end
end SmoothPred.M3

end


section
namespace SmoothPred.M1WindowMesh

open MeasureTheory Set Real SmoothPred.M1Energy SmoothPred.M1Operator SmoothPred.M1Fibre
  SmoothPred.M1BadTubes SmoothPred.M1Sharp SmoothPred.M1Oscillation SmoothPred.M1ShiftFibre
  SmoothPred.M1WindowBound SmoothPred.M3

open scoped NNReal

noncomputable section

set_option maxHeartbeats 1000000 in
def clampInv (a x : ℝ) : ℝ := (max x a)⁻¹

set_option maxHeartbeats 1000000 in
theorem clampInv_bound (a x : ℝ) (ha : 0<a) :
    |clampInv a x|≤a⁻¹ := by
  have hp : 0 < max x a := ha.trans_le (le_max_right _ _)
  rw [clampInv,abs_of_nonneg (inv_nonneg.mpr hp.le)]
  exact inv_anti₀ ha (le_max_right _ _)

set_option maxHeartbeats 1000000 in
theorem clampInv_diff (a x y : ℝ) (ha : 0<a) :
    |clampInv a x-clampInv a y|≤|x-y|/a^2 := by
  let A := max x a
  let B := max y a
  have hA : 0<A := ha.trans_le (le_max_right _ _)
  have hB : 0<B := ha.trans_le (le_max_right _ _)
  have he : A⁻¹-B⁻¹=(B-A)/(A*B) := by field_simp [hA.ne',hB.ne']
  have hAB : a^2≤A*B := by
    rw [pow_two]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) ha.le hA.le
  change |A⁻¹-B⁻¹|≤_
  rw [he,abs_div,abs_of_nonneg (mul_nonneg hA.le hB.le),abs_sub_comm B A]
  exact (div_le_div_of_nonneg_right (abs_max_sub_max_le_abs x y a) (mul_nonneg hA.le hB.le)).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos ha) hAB)

set_option maxHeartbeats 1000000 in
theorem osc_lipschitz_real (x y : ℝ) : ‖osc x-osc y‖≤|x-y| := by
  have he : osc x-osc y = (osc (x-y)-1)*osc y := by
    rw [sub_mul,one_mul,← osc_add,sub_add_cancel]
  rw [he,norm_mul,osc_norm,mul_one]
  rw [← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

set_option maxHeartbeats 1000000 in
theorem abs_triple_sub_le (u v s U V S A B C α β γ : ℝ)
    (_hu : |u|≤A) (hV : |V|≤B) (hv : |v|≤B) (hU : |U|≤A)
    (hs : |s|≤C) (hα : |u-U|≤α) (hβ : |v-V|≤β) (hγ : |s-S|≤γ) :
    |u*v*s-U*V*S|≤α*B*C+A*β*C+A*B*γ := by
  have hA : 0≤A := (abs_nonneg _).trans hU
  have hB : 0≤B := (abs_nonneg _).trans hV
  have hC : 0≤C := (abs_nonneg _).trans hs
  have he : u*v*s-U*V*S = (u-U)*v*s+U*(v-V)*s+U*V*(s-S) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul]
  exact add_le_add (add_le_add
    (mul_le_mul (mul_le_mul hα hv (abs_nonneg _) ((abs_nonneg _).trans hα)) hs (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hα) hB))
    (mul_le_mul (mul_le_mul hU hβ (abs_nonneg _) hA) hs (abs_nonneg _) (mul_nonneg hA ((abs_nonneg _).trans hβ))))
    (mul_le_mul (mul_le_mul hU hV (abs_nonneg _) hA) hγ (abs_nonneg _) (mul_nonneg hA hB))

set_option maxHeartbeats 1000000 in
def realPhaseLipschitz (a P S τ : ℝ) : ℝ :=
  (2*Real.pi)*|τ| * ((2*(2*P)*(2*P*S)*(2*a⁻¹)) + ((2*P*S)^2)*(2/a^2))

set_option maxHeartbeats 1000000 in
theorem actualWeight_clamped_osc (w : X→X→ℂ) (p : Vec) (τ a : ℝ)
    (hs : ∀ x y, w x y≠0 → a≤x.2 ∧ a≤y.2) (x y : X) :
    actualWeight w p τ x y = w x y*osc ((2*Real.pi)*τ*dot p x.1*dot p y.1*
      (clampInv a x.2-clampInv a y.2)) := by
  unfold actualWeight clampInv
  by_cases h : w x y=0
  · simp [h]
  · rw [max_eq_left (hs x y h).1,max_eq_left (hs x y h).2]

set_option maxHeartbeats 1000000 in
theorem clamped_phase_diff (p : Vec) (τ a P S d : ℝ)
    (ha : 0<a) (hp : ‖p‖≤P) (_hS : 0≤S) (_hd : 0≤d)
    (x y x' y' : X) (hx : ‖x.1‖≤S) (hy : ‖y.1‖≤S)
    (hx' : ‖x'.1‖≤S) (hy' : ‖y'.1‖≤S)
    (hxx : ‖x.1-x'.1‖≤d) (hyy : ‖y.1-y'.1‖≤d)
    (hx2 : |x.2-x'.2|≤d) (hy2 : |y.2-y'.2|≤d) :
    |(2*Real.pi)*τ*dot p x.1*dot p y.1*(clampInv a x.2-clampInv a y.2) -
      (2*Real.pi)*τ*dot p x'.1*dot p y'.1*(clampInv a x'.2-clampInv a y'.2)|≤
      realPhaseLipschitz a P S τ*d := by
  have hp₀ : 0≤P := (norm_nonneg _).trans hp
  have hdot (h : Vec) (r : ℝ) (hh : ‖h‖ ≤ r) : |dot p h|≤2*P*r :=
    (dot_abs_le_norm _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num))
      hh (norm_nonneg _) (by positivity))
  have hdiff (h k : Vec) (hh : ‖h-k‖≤d) : |dot p h-dot p k|≤2*P*d := by
    rw [show dot p h-dot p k=dot p (h-k) by unfold dot; simp only [Prod.fst_sub,Prod.snd_sub]; ring]
    exact hdot _ _ hh
  have hi : |clampInv a x.2-clampInv a y.2|≤2*a⁻¹ :=
    (abs_sub _ _).trans ((add_le_add (clampInv_bound _ _ ha) (clampInv_bound _ _ ha)).trans_eq (by ring))
  have hid : |(clampInv a x.2-clampInv a y.2)-(clampInv a x'.2-clampInv a y'.2)|≤2*d/a^2 := by
    rw [show (clampInv a x.2-clampInv a y.2)-(clampInv a x'.2-clampInv a y'.2) =
      (clampInv a x.2-clampInv a x'.2)-(clampInv a y.2-clampInv a y'.2) by ring]
    refine (abs_sub _ _).trans ?_
    exact (add_le_add ((clampInv_diff a x.2 x'.2 ha).trans (div_le_div_of_nonneg_right hx2 (sq_nonneg _)))
      ((clampInv_diff a y.2 y'.2 ha).trans (div_le_div_of_nonneg_right hy2 (sq_nonneg _)))).trans_eq (by ring)
  have hT := abs_triple_sub_le (dot p x.1) (dot p y.1) (clampInv a x.2-clampInv a y.2)
    (dot p x'.1) (dot p y'.1) (clampInv a x'.2-clampInv a y'.2)
    (2*P*S) (2*P*S) (2*a⁻¹) (2*P*d) (2*P*d) (2*d/a^2)
    (hdot _ _ hx) (hdot _ _ hy') (hdot _ _ hy) (hdot _ _ hx') hi
    (hdiff _ _ hxx) (hdiff _ _ hyy) hid
  have hfac : (2*Real.pi)*τ*dot p x.1*dot p y.1*(clampInv a x.2-clampInv a y.2) -
      (2*Real.pi)*τ*dot p x'.1*dot p y'.1*(clampInv a x'.2-clampInv a y'.2) =
      ((2*Real.pi)*τ)*(dot p x.1*dot p y.1*(clampInv a x.2-clampInv a y.2)-
        dot p x'.1*dot p y'.1*(clampInv a x'.2-clampInv a y'.2)) := by ring
  rw [hfac,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
  exact (mul_le_mul_of_nonneg_left hT (by positivity)).trans_eq (by unfold realPhaseLipschitz; ring)

set_option maxHeartbeats 1000000 in
theorem physical_actualWeight_mesh (w : X→X→ℂ) (p : Vec) (τ a P S d M C : ℝ)
    (ha : 0<a) (hp : ‖p‖≤P) (hS : 0≤S) (hd : 0≤d)
    (hs : ∀ x y, w x y≠0 → a≤x.2 ∧ a≤y.2)
    (x y x' y' : X) (hx : ‖x.1‖≤S) (hy : ‖y.1‖≤S)
    (hx' : ‖x'.1‖≤S) (hy' : ‖y'.1‖≤S)
    (hxx : ‖x.1-x'.1‖≤d) (hyy : ‖y.1-y'.1‖≤d)
    (hx2 : |x.2-x'.2|≤d) (hy2 : |y.2-y'.2|≤d)
    (hM : ‖w x' y'‖≤M) (hw : ‖w x y-w x' y'‖≤C*d) :
    ‖actualWeight w p τ x y-actualWeight w p τ x' y'‖≤(C+M*realPhaseLipschitz a P S τ)*d := by
  let θ := (2*Real.pi)*τ*dot p x.1*dot p y.1*(clampInv a x.2-clampInv a y.2)
  let θ' := (2*Real.pi)*τ*dot p x'.1*dot p y'.1*(clampInv a x'.2-clampInv a y'.2)
  have hθ : |θ-θ'| ≤ realPhaseLipschitz a P S τ*d :=
    clamped_phase_diff p τ a P S d ha hp hS hd x y x' y' hx hy hx' hy' hxx hyy hx2 hy2
  rw [actualWeight_clamped_osc w p τ a hs x y,actualWeight_clamped_osc w p τ a hs x' y']
  change ‖w x y*osc θ-w x' y'*osc θ'‖≤_
  rw [show w x y*osc θ-w x' y'*osc θ' =
    (w x y-w x' y')*osc θ+w x' y'*(osc θ-osc θ') by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,osc_norm,mul_one]
  exact (add_le_add hw (mul_le_mul hM ((osc_lipschitz_real _ _).trans hθ) (norm_nonneg _)
    ((norm_nonneg _).trans hM))).trans_eq (by ring)

set_option maxHeartbeats 1000000 in
theorem actual_base_mesh_from_derivative (w : X→X→ℂ) (C d : ℝ)
    (hC : 0≤C) (hdiff : Differentiable ℝ (Function.uncurry w))
    (hderiv : ∀ x : X×X, ‖fderiv ℝ (Function.uncurry w) x‖≤C)
    (x y x' y' : X) (hx : ‖x-x'‖≤d) (hy : ‖y-y'‖≤d) :
    ‖w x y-w x' y'‖≤C*d := by
  let C₀ : ℝ≥0 := ⟨C,hC⟩
  have hLip : LipschitzWith C₀ (Function.uncurry w) :=
    lipschitzWith_of_nnNorm_fderiv_le hdiff (fun z => hderiv z)
  have hh := hLip.dist_le_mul (x,y) (x',y')
  rw [dist_eq_norm,dist_eq_norm] at hh
  refine hh.trans ?_
  apply mul_le_mul_of_nonneg_left _ hC
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  exact max_le hx hy

set_option maxHeartbeats 1000000 in
theorem pack_vector_bound {S : ℝ} {x : Real3} (hx : pointBound S x) :
    ‖(toReal3.symm x).1‖≤S := by
  change ‖(x.1,x.2.1)‖≤S
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le hx.1 hx.2.1

set_option maxHeartbeats 1000000 in
theorem pack_vector_diff {d : ℝ} {x x' : Real3} (h : pointDiff d x x') :
    ‖(toReal3.symm x).1-(toReal3.symm x').1‖≤d := by
  change ‖(x.1,x.2.1)-(x'.1,x'.2.1)‖≤d
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le h.1 h.2.1

set_option maxHeartbeats 1000000 in
theorem pack_diff {d : ℝ} {x x' : Real3} (h : pointDiff d x x') :
    ‖toReal3.symm x-toReal3.symm x'‖≤d := by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
  exact max_le (pack_vector_diff h) h.2.2




set_option maxHeartbeats 1000000 in
theorem physical_grid_mesh {R : ℕ} {A C B Q S : ℝ} (hB : 1≤B)
    (hA : B^((1:ℝ)/10)≤A) (hC : B^((1:ℝ)/10)≤C) (hQ : 0≤Q) (hS : 0≤S)
    (w : X→X→ℂ) (p : Vec) (τ a P M L : ℝ)
    (ha : 0<a) (hp : ‖p‖≤P) (hL : 0≤L)
    (hs : ∀ x y, w x y≠0 → a≤x.2 ∧ a≤y.2) (hw : ∀ x y, ‖w x y‖≤M)
    (hdiff : Differentiable ℝ (Function.uncurry w))
    (hderiv : ∀ x : X×X, ‖fderiv ℝ (Function.uncurry w) x‖≤L)
    {i j : Pos3} {x y : Real3} (hx : x∈gridCell R A C B i) (hy : y∈gridCell R A C B j)
    (hbx : pointBound S x) (hby : pointBound S y)
    (hbi : pointBound S (anchor A C B i)) (hbj : pointBound S (anchor A C B j)) :
    ‖realWindow Q (physicalW w p τ) x y -
      realWindow Q (physicalW w p τ) (anchor A C B i) (anchor A C B j)‖ ≤
      (2*Q*(L+M*realPhaseLipschitz a P S τ)+4*Real.pi*Q^2*M*(4*S+2))*((R:ℝ)*B^(-(1:ℝ)/10)) := by
  let d := (R:ℝ)*B^(-(1:ℝ)/10)
  let xi := anchor A C B i
  let yj := anchor A C B j
  have hBp : 0<B := zero_lt_one.trans_le hB
  have hd : 0≤d := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hBp.le _)
  have hxi : pointDiff d x xi := gridCell_mesh hB hA hC hx
  have hyj : pointDiff d y yj := gridCell_mesh hB hA hC hy
  have hma : ‖physicalW w p τ xi yj‖≤M :=
    (actualWeight_norm w p τ (toReal3.symm xi) (toReal3.symm yj)).trans_le (hw _ _)
  refine realWindow_grid_error hB hA hC hQ (physicalW w p τ) hx hy hbx hbj hma ?_
  exact physical_actualWeight_mesh w p τ a P S d M L ha hp hS hd hs
    (toReal3.symm x) (toReal3.symm y) (toReal3.symm xi) (toReal3.symm yj)
    (pack_vector_bound hbx) (pack_vector_bound hby) (pack_vector_bound hbi) (pack_vector_bound hbj)
    (pack_vector_diff hxi) (pack_vector_diff hyj) hxi.2.2 hyj.2.2 (hw _ _)
    (actual_base_mesh_from_derivative w L d hL hdiff hderiv _ _ _ _ (pack_diff hxi) (pack_diff hyj))



end
end SmoothPred.M1WindowMesh

end


section
namespace SmoothPred.M3
open Finset Set MeasureTheory Real
open SmoothPred.M2GramSupport SmoothPred.M2GateFibre SmoothPred.M2SL2Lift SmoothPred.M2GoodGram
open SmoothPred.M2DetBridge SmoothPred.M6Elimination
open SmoothPred.M1WindowBound SmoothPred.M1WindowMesh
open SmoothPred.M1Fibre (dot)
open scoped ENNReal BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate Classical

noncomputable section

set_option maxHeartbeats 2200000 in
abbrev PhysicalX := SmoothPred.M1Operator.X
set_option maxHeartbeats 2200000 in
abbrev PhysicalVec := SmoothPred.M1Fibre.Vec

set_option maxHeartbeats 2200000 in
def physicalMeshError (R : ℕ) (B Q a P₀ S τ M C : ℝ) : ℝ :=
  (2*Q*(C+M*realPhaseLipschitz a P₀ S τ)+4*Real.pi*Q^2*M*(4*S+2))*((R:ℝ)*B^(-(1:ℝ)/10))

set_option maxHeartbeats 2200000 in
theorem physicalMeshError_nonneg (R : ℕ) (B Q a P₀ S τ M C : ℝ)
    (hB : 0≤B) (hQ : 0≤Q) (ha : 0≤a) (hP₀ : 0≤P₀) (hS : 0≤S)
    (hM : 0≤M) (hC : 0≤C) :
    0≤physicalMeshError R B Q a P₀ S τ M C := by
  unfold physicalMeshError realPhaseLipschitz
  positivity

variable {L M : Type*} [Fintype L] [Fintype M]





set_option maxHeartbeats 2200000 in
theorem m3_single_group_physical :
    ∃ C₀ : ℝ, 0<C₀ ∧
    ∀ {R m q : ℕ} [NeZero R] [NeZero q] [NeZero m]
      (hR : R=m*q) (c : (ZMod q)ˣ) (r : ℕ), r.Coprime m →
      ∀ (u v : Vec q), det u v=1 →
      ∀ (keepL keepR : Row R → Prop) [DecidablePred keepL] [DecidablePred keepR],
      (∀ a, keepL a → jointlyCoprime q a.1) → (∀ a, keepR a → jointlyCoprime q a.1) →
      ∀ (A C B Q : ℝ) (hA : 0<A) (hC : 0<C) (hB : 0<B) (hprod : A*C=B)
        (lp : L → Pos3) (rp : M → Pos3) (hl : Function.Injective lp) (hr : Function.Injective rp)
        (w : PhysicalX→PhysicalX→ℂ) (p : PhysicalVec) (f : L → ℂ) (g : M → ℂ)
        (σ τ a P₀ S M₀ C₁ : ℝ),
        1≤B → B^((1:ℝ)/10)≤A → B^((1:ℝ)/10)≤C →
        0<a → ‖p‖≤P₀ → 0≤S → 0≤M₀ → 0≤C₁ →
        (∀ x y, w x y≠0 → a≤x.2 ∧ a≤y.2) →
        (∀ x y, ‖w x y‖≤M₀) →
        Differentiable ℝ (Function.uncurry w) →
        (∀ x : PhysicalX×PhysicalX, ‖fderiv ℝ (Function.uncurry w) x‖≤C₁) →
        WindowCertificate Q (physicalW w p τ) σ →
        (∀ i, pointBound S (anchor A C B (lp i))) →
        (∀ j, pointBound S (anchor A C B (rp j))) →
        (∀ i x, x∈gridCell R A C B (lp i) → pointBound S x) →
        (∀ j y, y∈gridCell R A C B (rp j) → pointBound S y) →
        let K := realWindow Q (physicalW w p τ)
        let δ := physicalMeshError R B Q a P₀ S τ M₀ C₁
        ‖finitePair (fun i j =>
          ((1:ℂ)/(B:ℂ)^2)*rawRotated (c:ZMod q) (r:ZMod R) u v keepL keepR
            (ringRow R (lp i)) (ringRow R (rp j))*
          K (anchor A C B (lp i)) (anchor A C B (rp j))) f g‖ ≤
        (C₀*(q:ℝ)^(-(1:ℝ)/4000)*σ +
          (q:ℝ)/B^2*δ*(sqrt (Fintype.card L:ℝ)*sqrt (Fintype.card M:ℝ)))*
        (vectorNorm f*vectorNorm g) := by
  obtain ⟨C₀,hC₀,hcore⟩ := m3_single_group_certified (L:=L) (M:=M)
  refine ⟨C₀,hC₀,?_⟩
  intro R m q iR iq im hR c r hrc u v huv keepL keepR iL iRR hL hR' A C B Q hA hC hB hprod
    lp rp hl hr w p f g σ τ a P₀ S M₀ C₁ hB1 hA1 hC1 ha hp hS hM hC₁ hs hw hD hDV hcert hi hj hx hy
  dsimp only
  let δ := physicalMeshError R B Q a P₀ S τ M₀ C₁
  have hδ : 0≤δ := physicalMeshError_nonneg R B Q a P₀ S τ M₀ C₁ hB.le hcert.P_nonneg
    ha.le ((norm_nonneg p).trans hp) hS hM hC₁
  apply hcore hR c r hrc u v huv keepL keepR hL hR' A C B Q hA hC hB hprod lp rp hl hr
    (physicalW w p τ) f g σ δ hcert hδ
  intro i j x hxi y hyj
  exact physical_grid_mesh hB1 hA1 hC1 hcert.P_nonneg hS w p τ a P₀ M₀ C₁
    ha hp hC₁ hs hw hD hDV hxi hyj (hx i x hxi) (hy j y hyj) (hi i) (hj j)

end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Real
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Classical
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

set_option maxHeartbeats 1500000 in
theorem finitePair_operator (A : Matrix X X ℂ) {E : ℝ} (hE : 0≤E)
    (h : ∀ f g : X → ℂ, ‖finitePair A f g‖≤E*(vectorNorm f*vectorNorm g)) :
    ‖A‖ ≤ E := by
  change ‖Matrix.toEuclideanCLM (𝕜:=ℂ) A‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ hE
  intro v
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  let g := WithLp.ofLp v
  let f := A.mulVec g
  change vectorNorm f ≤ E * vectorNorm g
  have hs : finitePair A f g = ((vectorNorm f:ℝ):ℂ)^2 := by
    unfold vectorNorm
    rw [← Complex.ofReal_pow, sq_sqrt (by positivity),Complex.ofReal_sum]
    unfold finitePair
    apply sum_congr rfl
    intro i _
    calc
      _ = conj (f i) * (A.mulVec g i) := by
        simp only [Matrix.mulVec,dotProduct,mul_sum]
        apply sum_congr rfl
        intros
        ring
      _ = _ := by
        change conj (f i)*f i = ((‖f i‖^2:ℝ):ℂ)
        rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hh := h f g
  have hf : 0≤vectorNorm f := sqrt_nonneg _
  rw [hs,norm_pow,Complex.norm_real,Real.norm_of_nonneg hf] at hh
  by_cases hp : 0<vectorNorm f
  · apply le_of_mul_le_mul_left _ hp
    nlinarith only [hh]
  · exact (not_lt.mp hp).trans (mul_nonneg hE (sqrt_nonneg _))

set_option maxHeartbeats 1500000 in
theorem vectorNorm_sub (S : Finset X) (f : X→ℂ) :
    vectorNorm (fun i : S => f i) ≤ vectorNorm f := by
  apply sqrt_le_sqrt
  exact (sum_coe_sort S (fun i => ‖f i‖^2)).le.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))

set_option maxHeartbeats 1500000 in
theorem finitePair_restrict (A : Matrix X X ℂ) (S T : Finset X)
    (hz : ∀ x y, x ∉ S ∨ y ∉ T → A x y=0) (f g : X→ℂ) :
    finitePair A f g =
      finitePair (fun (i : S) (j : T) => A i j) (fun i => f i) (fun j => g j) := by
  unfold finitePair
  symm
  refine (sum_coe_sort S (fun i => ∑ j : T, conj (f i)*g j*A i j)).trans ?_
  trans ∑ i ∈ S, ∑ j, conj (f i)*g j*A i j
  · apply sum_congr rfl
    intro i _
    refine (sum_coe_sort T (fun j => conj (f i)*g j*A i j)).trans ?_
    apply sum_subset (subset_univ _)
    intro j _ hj
    rw [hz _ _ (Or.inr hj),mul_zero]
  · apply sum_subset (subset_univ _)
    intro i _ hi
    exact sum_eq_zero fun j _ => by rw [hz _ _ (Or.inl hi),mul_zero]

set_option maxHeartbeats 1500000 in
theorem restricted_operator (A : Matrix X X ℂ) (S T : Finset X)
    (hz : ∀ x y, x ∉ S ∨ y ∉ T → A x y=0) {E : ℝ} (hE : 0≤E)
    (h : ∀ (f : S → ℂ) (g : T → ℂ),
      ‖finitePair (fun (i : S) (j : T) => A i j) f g‖≤E*(vectorNorm f*vectorNorm g)) :
    ‖A‖ ≤ E := by
  apply finitePair_operator A hE
  intro f g
  rw [finitePair_restrict A S T hz f g]
  exact (h _ _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (vectorNorm_sub S f) (vectorNorm_sub T g) (sqrt_nonneg _) (sqrt_nonneg _)) hE)

end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set Real SmoothPred.D5
open SmoothPred.M2GramSupport SmoothPred.M2GateFibre SmoothPred.M2SL2Lift SmoothPred.M2GoodGram
open SmoothPred.M2DetBridge SmoothPred.M6Elimination
open SmoothPred.M1WindowBound SmoothPred.M1WindowMesh
open scoped Matrix Matrix.Norms.L2Operator Classical
noncomputable section

set_option maxHeartbeats 2000000 in
theorem physical_single_operator {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ} [NeZero N]
    (L H : Finset (V × ZMod N)) :
    ∃ C₀ : ℝ, 0<C₀ ∧
    ∀ {R m q d : ℕ} [NeZero R] [NeZero q] [NeZero m]
      (hN : N=q*d) (hR : R=q*m) (c : (ZMod q)ˣ) (r : ℕ), r.Coprime m →
      ∀ (u v : Vec q), det u v=1 →
      ∀ (geo : V → ℤ × ℤ), Function.Injective geo →
      ∀ (A C B Q : ℝ), 0<A → 0<C → A*C=B →
      ∀ (w : PhysicalX→PhysicalX→ℂ) (p : PhysicalVec)
        (σ τ a P₀ S M₀ C₁ : ℝ),
        1≤B → B^((1:ℝ)/10)≤A → B^((1:ℝ)/10)≤C →
        0<a → ‖p‖≤P₀ → 0≤S → 0≤M₀ → 0≤C₁ →
        (∀ x y, w x y≠0 → a≤x.2 ∧ a≤y.2) →
        (∀ x y, ‖w x y‖≤M₀) →
        Differentiable ℝ (Function.uncurry w) →
        (∀ x : PhysicalX×PhysicalX, ‖fderiv ℝ (Function.uncurry w) x‖≤C₁) →
        WindowCertificate Q (physicalW w p τ) σ →
        (∀ i ∈ L ∪ H, pointBound S (anchor A C B (cyclePos geo i))) →
        (∀ i ∈ L ∪ H, ∀ x, x∈gridCell R A C B (cyclePos geo i) → pointBound S x) →
        (∀ i ∈ L ∪ H, jointlyCoprime q (ringRow R (cyclePos geo i)).1) →
        ∀ M : Matrix (V×ZMod N) (V×ZMod N) ℂ,
        (∀ x y, x ∉ L ∨ y ∉ H → M x y = 0) →
        (∀ x ∈ L, ∀ y ∈ H, M x y =
          (B:ℂ)⁻¹ * cycleWeight geo A C B (physicalW w p τ) x y *
          cycleResidue geo c u v x.1 y.1 (ZMod.cast x.2) (ZMod.cast y.2)*
          realGroup q m r (Q/B) (cycleDet geo x.1 y.1-x.2.valMinAbs+y.2.valMinAbs)) →
        ‖M‖ ≤ C₀*(q:ℝ)^(-(1:ℝ)/4000)*σ +
          (q:ℝ)/B^2*physicalMeshError R B Q a P₀ S τ M₀ C₁*
            (sqrt (L.card:ℝ)*sqrt (H.card:ℝ)) := by
  obtain ⟨C₀,hC₀,hg⟩ := m3_single_group_physical (L:=↥L) (M:=↥H)
  refine ⟨C₀,hC₀,?_⟩
  intro R m q d iR iq im hN hR c r hrc u v huv geo hgeo A C B Q hA hC hprod w p σ τ a P₀ S M₀ C₁
    hB1 hA1 hC1 ha hp hS hM hC₁ hs hw hD hDV hcert hi hx hprim M hz he
  have hB : 0<B := by linarith
  have hδ := physicalMeshError_nonneg R B Q a P₀ S τ M₀ C₁ hB.le hcert.P_nonneg
    ha.le ((norm_nonneg p).trans hp) hS hM hC₁
  have hσ := hcert.sigma_nonneg
  apply restricted_operator M L H hz (by positivity)
  intro f g
  let keep : Row R → Prop := fun i => jointlyCoprime q i.1
  have hinj : Function.Injective (cyclePos (N:=N) geo) := by
    intro x y h
    simp only [cyclePos,Prod.mk.injEq] at h
    exact Prod.ext (hgeo (Prod.ext h.1 h.2.1)) (by
      simpa only [ZMod.coe_valMinAbs] using congrArg (fun z : ℤ => (z:ZMod N)) h.2.2)
  have hl (i : L) : i.val ∈ L ∪ H := mem_union_left H i.property
  have hr (j : H) : j.val ∈ L ∪ H := mem_union_right L j.property
  have hh := hg (hR.trans (Nat.mul_comm q m)) c r hrc u v huv keep keep
    (fun _ h => h) (fun _ h => h) A C B Q hA hC hB hprod
    (fun i : L => cyclePos geo i.val) (fun j : H => cyclePos geo j.val)
    (hinj.comp Subtype.val_injective) (hinj.comp Subtype.val_injective)
    w p f g σ τ a P₀ S M₀ C₁ hB1 hA1 hC1 ha hp hS hM hC₁ hs hw hD hDV hcert
    (fun i => hi _ (hl i)) (fun j => hi _ (hr j))
    (fun i => hx _ (hl i)) (fun j => hx _ (hr j))
  simp only [Fintype.card_coe] at hh
  refine le_trans (le_of_eq ?_) hh
  apply congrArg norm
  apply congrArg (fun K : L → H → ℂ => finitePair K f g)
  funext i j
  rw [he _ i.property _ j.property,cycle_true_eq hN hR geo c u v huv A C B Q hA hC hprod]
  simp only [rawRotated_spell,keep,hprim _ (hl i),hprim _ (hr j),and_self,ite_true]

end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set MeasureTheory Real
open SmoothPred.M2GramSupport SmoothPred.M2GateFibre SmoothPred.M2SL2Lift SmoothPred.M2GoodGram
open SmoothPred.M2DetBridge SmoothPred.M6Elimination
open SmoothPred.M1WindowBound SmoothPred.M1WindowMesh
open SmoothPred.M1Fibre (dot)
open scoped ENNReal BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate Classical

noncomputable section

set_option maxHeartbeats 2200000 in
private theorem rotated_uniform_entry_norm {R q : ℕ} [NeZero R] [NeZero q]
    (c : ZMod q) (r : ZMod R) (u v : Vec q) (keepL keepR : Row R → Prop)
    [DecidablePred keepL] [DecidablePred keepR] (x y : Row R) :
    ‖rotatedM2 c r u v keepL keepR x y‖ ≤ (q:ℝ)/(R:ℝ)^3 := by
  unfold rotatedM2
  split
  · rw [norm_div,norm_pow,Complex.norm_natCast,norm_mul,norm_mul,Complex.norm_natCast,norm_wave,mul_one]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := determinantWeight_gate c
      (lin u v (red (q:=q) x.1).1 (red (q:=q) x.1).2,ZMod.cast x.2)
      (lin u v (red (q:=q) y.1).1 (red (q:=q) y.1).2,ZMod.cast y.2)
    have h₁ : ∀ i j : Row q, qGate i j ≤ 1 := by
      intro i j
      unfold qGate
      split <;> norm_num
    exact mul_le_of_le_one_right (by positivity) (h.trans (h₁ _ _))
  · rw [norm_zero]
    positivity




set_option maxHeartbeats 2200000 in
theorem m3_single_group_uniform :
    ∃ C₀ : ℝ, 0<C₀ ∧
    ∀ {L M : Type*} [Fintype L] [Fintype M],
    ∀ {R m q : ℕ} [NeZero R] [NeZero q] [NeZero m]
      (hR : R=m*q) (c : (ZMod q)ˣ) (r : ℕ), r.Coprime m →
      ∀ (u v : Vec q), det u v=1 →
      ∀ (keepL keepR : Row R → Prop) [DecidablePred keepL] [DecidablePred keepR],
      (∀ a, keepL a → jointlyCoprime q a.1) → (∀ a, keepR a → jointlyCoprime q a.1) →
      ∀ (A C B P : ℝ) (hA : 0<A) (hC : 0<C) (hB : 0<B) (hprod : A*C=B)
        (lp : L → Pos3) (rp : M → Pos3) (hl : Function.Injective lp) (hr : Function.Injective rp)
        (W : Real3 → Real3 → ℂ) (f : L → ℂ) (g : M → ℂ) (σ δ : ℝ),
        0≤σ → 0≤δ →
        let V := (volume : Measure Real3)
        let T := ringCells lp hl (NeZero.pos R) hA hC hB hprod
        let S := ringCells rp hr (NeZero.pos R) hA hC hB hprod
        let K := realWindow P W
        (∀ (x : Real3) (q' : M), IntegrableOn (K x) (S.region q') V) →
        (∀ p' q', IntegrableOn (fun x => ∫ y in S.region q', K x y ∂V) (T.region p') V) →
        (∀ p' q', ∀ x ∈ T.region p', ∀ y ∈ S.region q',
          ‖K x y-K (anchor A C B (lp p')) (anchor A C B (rp q'))‖≤δ) →
        (∀ i, l2Energy V (realAct V K (S.spread g i)) ≤ σ^2*l2Energy V (S.spread g i)) →
        (∀ i, MemLp (realAct V K (S.spread g i)) 2 V) →
        ‖finitePair (fun p' q' =>
          ((1:ℂ)/(B:ℂ)^2)*rawRotated (c:ZMod q) (r:ZMod R) u v keepL keepR
            (ringRow R (lp p')) (ringRow R (rp q'))*
          K (anchor A C B (lp p')) (anchor A C B (rp q'))) f g‖ ≤
        (C₀*(q:ℝ)^(-(1:ℝ)/4000)*σ +
          (q:ℝ)/B^2*δ*(sqrt (Fintype.card L:ℝ)*sqrt (Fintype.card M:ℝ)))*
        (vectorNorm f*vectorNorm g) := by
  obtain ⟨C₀,hC₀,hFinite⟩ := pre_rotated_norm
  refine ⟨C₀,hC₀,?_⟩
  intro L M instL instM R m q iR iq im hR c r hrc u v huv keepL keepR iL iRR hL hR' A C B P hA hC hB hprod
    lp rp hl hr W f g σ δ hσ hδ
  dsimp only
  intro hY hX herr hS hO
  let V := (volume : Measure Real3)
  let T := ringCells lp hl (NeZero.pos R) hA hC hB hprod
  let S := ringCells rp hr (NeZero.pos R) hA hC hB hprod
  let K := realWindow P W
  let F := rotatedM2 (c:ZMod q) (r:ZMod R) u v keepL keepR
  have hBnorm := hFinite hR c r hrc u v huv keepL keepR hL hR'
  have ho (i : Row R) : MemLp (tensorAct V F K (S.spread g) i) 2 V := by
    change MemLp (fun x => ∑ j, F i j * realAct V K (S.spread g j) x) 2 V
    exact memLp_finsetSum (univ : Finset (Row R)) (fun j _ => (hO j).const_mul (F i j))
  have hmain := sampled_tensor_pair T S rfl F K (fun p => anchor A C B (lp p))
    (fun q' => anchor A C B (rp q')) f g hBnorm hσ hδ
    (show (0:ℝ)≤(q:ℝ)/(R:ℝ)^3 by positivity) (rotated_uniform_entry_norm _ _ _ _ _ _)
    hY hX herr hS (fun i => (memLp_two_iff_integrable_sq_norm (hO i).aestronglyMeasurable).mp (hO i)) ho
  have hscale : T.area*((q:ℝ)/(R:ℝ)^3) = (q:ℝ)/B^2 := by
    change (R:ℝ)^3/B^2*((q:ℝ)/(R:ℝ)^3) = _
    have hh : (R:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne R
    field_simp
  have hK (p : L) (q' : M) :
      (T.area:ℂ)*F (T.residue p) (S.residue q') =
      ((1:ℂ)/(B:ℂ)^2)*rawRotated (c:ZMod q) (r:ZMod R) u v keepL keepR
        (ringRow R (lp p)) (ringRow R (rp q')) := by
    have hT : (T.area:ℂ)=(R:ℂ)^3/(B:ℂ)^2 := by
      change (((R:ℝ)^3/B^2:ℝ):ℂ) = _
      push_cast
      rfl
    rw [hT]
    unfold rawRotated
    change (R:ℂ)^3/(B:ℂ)^2*F (T.residue p) (S.residue q') =
      1/(B:ℂ)^2*((R:ℂ)^3*F (T.residue p) (S.residue q'))
    ring
  simp_rw [hK,hscale] at hmain
  exact hmain

set_option maxHeartbeats 2200000 in
theorem m3_single_group_uniform_certified :
    ∃ C₀ : ℝ, 0<C₀ ∧
    ∀ {L M : Type*} [Fintype L] [Fintype M],
    ∀ {R m q : ℕ} [NeZero R] [NeZero q] [NeZero m]
      (hR : R=m*q) (c : (ZMod q)ˣ) (r : ℕ), r.Coprime m →
      ∀ (u v : Vec q), det u v=1 →
      ∀ (keepL keepR : Row R → Prop) [DecidablePred keepL] [DecidablePred keepR],
      (∀ a, keepL a → jointlyCoprime q a.1) → (∀ a, keepR a → jointlyCoprime q a.1) →
      ∀ (A C B P : ℝ) (hA : 0<A) (hC : 0<C) (hB : 0<B) (hprod : A*C=B)
        (lp : L → Pos3) (rp : M → Pos3) (hl : Function.Injective lp) (hr : Function.Injective rp)
        (W : Real3 → Real3 → ℂ) (f : L → ℂ) (g : M → ℂ) (σ δ : ℝ),
        WindowCertificate P W σ → 0≤δ →
        let V := (volume : Measure Real3)
        let T := ringCells lp hl (NeZero.pos R) hA hC hB hprod
        let S := ringCells rp hr (NeZero.pos R) hA hC hB hprod
        let K := realWindow P W
        (∀ p' q', ∀ x ∈ T.region p', ∀ y ∈ S.region q',
          ‖K x y-K (anchor A C B (lp p')) (anchor A C B (rp q'))‖≤δ) →
        ‖finitePair (fun p' q' =>
          ((1:ℂ)/(B:ℂ)^2)*rawRotated (c:ZMod q) (r:ZMod R) u v keepL keepR
            (ringRow R (lp p')) (ringRow R (rp q'))*
          K (anchor A C B (lp p')) (anchor A C B (rp q'))) f g‖ ≤
        (C₀*(q:ℝ)^(-(1:ℝ)/4000)*σ +
          (q:ℝ)/B^2*δ*(sqrt (Fintype.card L:ℝ)*sqrt (Fintype.card M:ℝ)))*
        (vectorNorm f*vectorNorm g) := by
  obtain ⟨C₀,hC₀,hcore⟩ := m3_single_group_uniform
  refine ⟨C₀,hC₀,?_⟩
  intro L M instL instM R m q iR iq im hR c r hrc u v huv keepL keepR iL iRR hL hR' A C B P hA hC hB hprod
    lp rp hl hr W f g σ δ hcert hδ
  dsimp only
  intro hMesh
  let S := ringCells rp hr (NeZero.pos R) hA hC hB hprod
  have hWindow := window_cell_regularity hcert.P_nonneg hcert.continuousW R A C B
  have hInp (i : Row R) := hcert.energyLp (S.spread g i) (∑ p, ‖g p‖)
    (S.spread_measurable g i) (S.spread_bounded g i) (S.spread_memLp g i)
  exact hcore hR c r hrc u v huv keepL keepR hL hR' A C B P hA hC hB hprod lp rp hl hr W f g σ δ
    hcert.sigma_nonneg hδ (fun x q' => hWindow.1 x (rp q')) (fun p' q' => hWindow.2 (lp p') (rp q'))
    hMesh (fun i => (hInp i).1) (fun i => (hInp i).2)

set_option maxHeartbeats 2200000 in
theorem m3_single_group_uniform_physical :
    ∃ C₀ : ℝ, 0<C₀ ∧
    ∀ {L M : Type*} [Fintype L] [Fintype M],
    ∀ {R m q : ℕ} [NeZero R] [NeZero q] [NeZero m]
      (hR : R=m*q) (c : (ZMod q)ˣ) (r : ℕ), r.Coprime m →
      ∀ (u v : Vec q), det u v=1 →
      ∀ (keepL keepR : Row R → Prop) [DecidablePred keepL] [DecidablePred keepR],
      (∀ a, keepL a → jointlyCoprime q a.1) → (∀ a, keepR a → jointlyCoprime q a.1) →
      ∀ (A C B Q : ℝ) (hA : 0<A) (hC : 0<C) (hB : 0<B) (hprod : A*C=B)
        (lp : L → Pos3) (rp : M → Pos3) (hl : Function.Injective lp) (hr : Function.Injective rp)
        (w : PhysicalX→PhysicalX→ℂ) (p : PhysicalVec) (f : L → ℂ) (g : M → ℂ)
        (σ τ a P₀ S M₀ C₁ : ℝ),
        1≤B → B^((1:ℝ)/10)≤A → B^((1:ℝ)/10)≤C →
        0<a → ‖p‖≤P₀ → 0≤S → 0≤M₀ → 0≤C₁ →
        (∀ x y, w x y≠0 → a≤x.2 ∧ a≤y.2) →
        (∀ x y, ‖w x y‖≤M₀) →
        Differentiable ℝ (Function.uncurry w) →
        (∀ x : PhysicalX×PhysicalX, ‖fderiv ℝ (Function.uncurry w) x‖≤C₁) →
        WindowCertificate Q (physicalW w p τ) σ →
        (∀ i, pointBound S (anchor A C B (lp i))) →
        (∀ j, pointBound S (anchor A C B (rp j))) →
        (∀ i x, x∈gridCell R A C B (lp i) → pointBound S x) →
        (∀ j y, y∈gridCell R A C B (rp j) → pointBound S y) →
        let K := realWindow Q (physicalW w p τ)
        let δ := physicalMeshError R B Q a P₀ S τ M₀ C₁
        ‖finitePair (fun i j =>
          ((1:ℂ)/(B:ℂ)^2)*rawRotated (c:ZMod q) (r:ZMod R) u v keepL keepR
            (ringRow R (lp i)) (ringRow R (rp j))*
          K (anchor A C B (lp i)) (anchor A C B (rp j))) f g‖ ≤
        (C₀*(q:ℝ)^(-(1:ℝ)/4000)*σ +
          (q:ℝ)/B^2*δ*(sqrt (Fintype.card L:ℝ)*sqrt (Fintype.card M:ℝ)))*
        (vectorNorm f*vectorNorm g) := by
  obtain ⟨C₀,hC₀,hcore⟩ := m3_single_group_uniform_certified
  refine ⟨C₀,hC₀,?_⟩
  intro L M instL instM R m q iR iq im hR c r hrc u v huv keepL keepR iL iRR hL hR' A C B Q hA hC hB hprod
    lp rp hl hr w p f g σ τ a P₀ S M₀ C₁ hB1 hA1 hC1 ha hp hS hM hC₁ hs hw hD hDV hcert hi hj hx hy
  dsimp only
  let δ := physicalMeshError R B Q a P₀ S τ M₀ C₁
  have hδ : 0≤δ := physicalMeshError_nonneg R B Q a P₀ S τ M₀ C₁ hB.le hcert.P_nonneg
    ha.le ((norm_nonneg p).trans hp) hS hM hC₁
  apply hcore hR c r hrc u v huv keepL keepR hL hR' A C B Q hA hC hB hprod lp rp hl hr
    (physicalW w p τ) f g σ δ hcert hδ
  intro i j x hxi y hyj
  exact physical_grid_mesh hB1 hA1 hC1 hcert.P_nonneg hS w p τ a P₀ M₀ C₁
    ha hp hC₁ hs hw hD hDV hxi hyj (hx i x hxi) (hy j y hyj) (hi i) (hj j)

set_option maxHeartbeats 2200000 in
theorem physical_operator_uniform :
    ∃ C₀ : ℝ, 0<C₀ ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ} [NeZero N]
    (L H : Finset (V × ZMod N)),
    ∀ {R m q d : ℕ} [NeZero R] [NeZero q] [NeZero m]
      (hN : N=q*d) (hR : R=q*m) (c : (ZMod q)ˣ) (r : ℕ), r.Coprime m →
      ∀ (u v : Vec q), det u v=1 →
      ∀ (geo : V → ℤ × ℤ), Function.Injective geo →
      ∀ (A C B Q : ℝ), 0<A → 0<C → A*C=B →
      ∀ (w : PhysicalX→PhysicalX→ℂ) (p : PhysicalVec)
        (σ τ a P₀ S M₀ C₁ : ℝ),
        1≤B → B^((1:ℝ)/10)≤A → B^((1:ℝ)/10)≤C →
        0<a → ‖p‖≤P₀ → 0≤S → 0≤M₀ → 0≤C₁ →
        (∀ x y, w x y≠0 → a≤x.2 ∧ a≤y.2) →
        (∀ x y, ‖w x y‖≤M₀) →
        Differentiable ℝ (Function.uncurry w) →
        (∀ x : PhysicalX×PhysicalX, ‖fderiv ℝ (Function.uncurry w) x‖≤C₁) →
        WindowCertificate Q (physicalW w p τ) σ →
        (∀ i ∈ L ∪ H, pointBound S (anchor A C B (cyclePos geo i))) →
        (∀ i ∈ L ∪ H, ∀ x, x∈gridCell R A C B (cyclePos geo i) → pointBound S x) →
        (∀ i ∈ L ∪ H, jointlyCoprime q (ringRow R (cyclePos geo i)).1) →
        ∀ M : Matrix (V×ZMod N) (V×ZMod N) ℂ,
        (∀ x y, x ∉ L ∨ y ∉ H → M x y = 0) →
        (∀ x ∈ L, ∀ y ∈ H, M x y =
          (B:ℂ)⁻¹ * cycleWeight geo A C B (physicalW w p τ) x y *
          cycleResidue geo c u v x.1 y.1 (ZMod.cast x.2) (ZMod.cast y.2)*
          realGroup q m r (Q/B) (cycleDet geo x.1 y.1-x.2.valMinAbs+y.2.valMinAbs)) →
        ‖M‖ ≤ C₀*(q:ℝ)^(-(1:ℝ)/4000)*σ +
          (q:ℝ)/B^2*physicalMeshError R B Q a P₀ S τ M₀ C₁*
            (sqrt (L.card:ℝ)*sqrt (H.card:ℝ)) := by
  obtain ⟨C₀,hC₀,hg⟩ := m3_single_group_uniform_physical
  refine ⟨C₀,hC₀,?_⟩
  intro V iV dV N iN L H R m q d iR iq im hN hR c r hrc u v huv geo hgeo A C B Q hA hC hprod w p σ τ a P₀ S M₀ C₁
    hB1 hA1 hC1 ha hp hS hM hC₁ hs hw hD hDV hcert hi hx hprim M hz he
  have hB : 0<B := by linarith
  have hδ := physicalMeshError_nonneg R B Q a P₀ S τ M₀ C₁ hB.le hcert.P_nonneg
    ha.le ((norm_nonneg p).trans hp) hS hM hC₁
  have hσ := hcert.sigma_nonneg
  apply restricted_operator M L H hz (by positivity)
  intro f g
  let keep : Row R → Prop := fun i => jointlyCoprime q i.1
  have hinj : Function.Injective (cyclePos (N:=N) geo) := by
    intro x y h
    simp only [cyclePos,Prod.mk.injEq] at h
    exact Prod.ext (hgeo (Prod.ext h.1 h.2.1)) (by
      simpa only [ZMod.coe_valMinAbs] using congrArg (fun z : ℤ => (z:ZMod N)) h.2.2)
  have hl (i : L) : i.val ∈ L ∪ H := mem_union_left H i.property
  have hr (j : H) : j.val ∈ L ∪ H := mem_union_right L j.property
  have hh := hg (L:=↥L) (M:=↥H) (hR.trans (Nat.mul_comm q m)) c r hrc u v huv keep keep
    (fun _ h => h) (fun _ h => h) A C B Q hA hC hB hprod
    (fun i : L => cyclePos geo i.val) (fun j : H => cyclePos geo j.val)
    (hinj.comp Subtype.val_injective) (hinj.comp Subtype.val_injective)
    w p f g σ τ a P₀ S M₀ C₁ hB1 hA1 hC1 ha hp hS hM hC₁ hs hw hD hDV hcert
    (fun i => hi _ (hl i)) (fun j => hi _ (hr j))
    (fun i => hx _ (hl i)) (fun j => hx _ (hr j))
  simp only [Fintype.card_coe] at hh
  refine le_trans (le_of_eq ?_) hh
  apply congrArg norm
  apply congrArg (fun K : L → H → ℂ => finitePair K f g)
  funext i j
  rw [he _ i.property _ j.property,cycle_true_eq hN hR geo c u v huv A C B Q hA hC hprod]
  simp only [rawRotated_spell,keep,hprim _ (hl i),hprim _ (hr j),and_self,ite_true]

end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set Real SmoothPred.C4Cyclic
open scoped Matrix Matrix.Norms.L2Operator Classical
noncomputable section
variable {N : ℕ} [NeZero N]
theorem cutBoth_scaled (T : ℕ) (W : ZMod N → ZMod N → ℂ) (x y : ZMod N) (c : ℂ) :
    cutBoth T (fun i j => c*W i j) x y = c*cutBoth T W x y := by
  have hh (f : ZMod N → ℂ) (k : ZMod N) :
      normalized (fun i => c*f i) k = c*normalized f k := by
    unfold normalized
    rw [← mul_div_assoc,mul_sum]; simp only [mul_assoc]
  unfold cutBoth
  simp only [coeff2,hh,mul_sum,mul_assoc]

end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set Real SmoothPred.D5
open SmoothPred.M2GramSupport SmoothPred.M2GateFibre SmoothPred.M2SL2Lift SmoothPred.M2GoodGram
open SmoothPred.M2DetBridge SmoothPred.M6Elimination
open SmoothPred.M1WindowBound SmoothPred.M1WindowMesh SmoothPred.M1Energy
open scoped Matrix Matrix.Norms.L2Operator Classical ContDiff
noncomputable section

set_option maxHeartbeats 2500000 in
def physicalTable {N : ℕ} [NeZero N] {V : Type*} (geo : V → ℤ × ℤ) (A C B : ℝ)
    (w : PhysicalX→PhysicalX→ℂ) (p : PhysicalVec) (τ : ℝ)
    (i j : V) (s t : ZMod N) : ℂ :=
  (B:ℂ)⁻¹ * cycleWeight geo A C B (physicalW w p τ) (i,s) (j,t)

set_option maxHeartbeats 2500000 in
theorem physical_groups_combined (w : PhysicalX→PhysicalX→ℂ) (R₀ a b P₀ : ℝ) (ha : 0<a)
    (hw : ContDiff ℝ ∞ (Function.uncurry w))
    (hs : ∀ x y, w x y ≠ 0 → x∈rect R₀ a b ∧ y∈rect R₀ a b) (n : ℕ) :
    ∃ C₀ D : ℝ, 0<C₀ ∧ 0≤D ∧ ∀ {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
      {N q d : ℕ} [NeZero N] [NeZero q] (hN : N=q*d)
      (L H : Finset (V × ZMod N)) (m r : I → ℕ),
      (∀ i, 0 < m i) → (∀ i, r i < m i) → (∀ i, (r i).Coprime (m i)) →
      (∀ i j, i≠j → (r i:ℝ)/m i ≠ (r j:ℝ)/m j) →
      ∀ (c : (ZMod q)ˣ) (u v : Vec q), det u v=1 →
      ∀ (geo : V → ℤ × ℤ), Function.Injective geo →
      ∀ (A C B Q : ℝ), 0<A → 0<C → A*C=B →
      ∀ (p : PhysicalVec) (σ τ S M₀ C₁ E J ε : ℝ) (T : ℕ),
        1≤B → B^((1:ℝ)/10)≤A → B^((1:ℝ)/10)≤C →
        ‖p‖≤P₀ → 0≤S → 0≤M₀ → 0≤C₁ →
        (∀ x y, ‖w x y‖≤M₀) →
        (∀ x : PhysicalX×PhysicalX, ‖fderiv ℝ (Function.uncurry w) x‖≤C₁) →
        WindowCertificate Q (physicalW w p τ) σ →
        (∀ i ∈ L ∪ H, pointBound S (anchor A C B (cyclePos geo i))) →
        (∀ j, ∀ i ∈ L ∪ H, ∀ x, x∈gridCell (q*m j) A C B (cyclePos geo i) → pointBound S x) →
        (∀ j, ∀ i ∈ L ∪ H, jointlyCoprime q (ringRow (q*m j) (cyclePos geo i)).1) →
        0<T → b<(N:ℝ)/B/2 → 2*(q:ℝ)*(Q/B)<1 →
        (∀ i j, i≠j → 2*(Q/B+E)<1/((q:ℝ)*m i*m j)) → (T:ℝ)/N≤E →
        0≤J → 0≤ε →
        (∀ x y : V × ZMod N, x∉L ∨ y∉H → physicalTable geo A C B w p τ x.1 y.1 x.2 y.2=0) →
        (∀ x∈L, ∀ y∈H, |((cycleDet geo x.1 y.1-x.2.valMinAbs+y.2.valMinAbs:ℤ):ℝ)|≤J) →
        (∀ i, C₀*(q:ℝ)^(-(1:ℝ)/4000)*σ +
          (q:ℝ)/B^2*physicalMeshError (q*m i) B Q a P₀ S τ M₀ C₁*
            (sqrt (L.card:ℝ)*sqrt (H.card:ℝ)) ≤ ε) →
        ‖∑ i, majorGroupMatrix geo c u v (physicalTable (N:=N) geo A C B w p τ) (m i) (r i) (Q/B)‖ ≤
        ε+(1+(Fintype.card I:ℝ))*
          (((B⁻¹*M₀)*((q:ℝ)*(2+2*Real.pi*J)/(N:ℝ)))*sqrt ((L.card:ℝ)*(H.card:ℝ))+
            (Fintype.card (V×ZMod N):ℝ)*(B⁻¹*(((N:ℝ)+(N:ℝ)^2)*(D*(1+|τ|)^n*|1/B|^n)/(4*(T:ℝ)/(N:ℝ))^n))) := by
  obtain ⟨C₀,hC₀,hop⟩ := physical_operator_uniform
  obtain ⟨D,hD,hcut⟩ := physical_cycle_cutoff w R₀ a b P₀ ha hw hs n
  refine ⟨C₀,D,hC₀,hD,?_⟩
  intro V I iV dV iI N q d iN iq hN L H m r hm hr hc hd c u v huv geo hg A C B Q hA hC hprod
    p σ τ S M₀ C₁ E J ε T hB1 hA1 hC1 hp hS hM hC₁ hwm hDV hcert hi hx hprim hT hb hsep hgap hTE hJ hε hz hJact hbudget
  have hB : 0<B := by linarith
  have hQ := hcert.P_nonneg
  refine exact_major_groups_norm hN m r hm hr hd (by positivity) hsep hgap T hTE geo c u v
    (physicalTable geo A C B w p τ) L H _ J ε _ (by positivity) hJ hε (by positivity) ?_ hz hJact ?_ ?_
  · intro x y
    unfold physicalTable cycleWeight physicalW M1Operator.actualWeight
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hB.le,norm_mul,M1Oscillation.osc_norm,mul_one]
    exact mul_le_mul_of_nonneg_left (hwm _ _) (by positivity)
  · intro x y
    unfold physicalTable
    rw [cutBoth_scaled,← mul_sub,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hB.le]
    exact mul_le_mul_of_nonneg_left (hcut p hp τ V geo A C B hB N hb T hT x y) (by positivity)
  · intro i
    letI : NeZero (m i) := ⟨(hm i).ne'⟩
    refine (hop L H (m:=m i) (R:=q*m i) hN rfl c (r i) (hc i) u v huv geo hg A C B Q hA hC hprod
      w p σ τ a P₀ S M₀ C₁ hB1 hA1 hC1 ha hp hS hM hC₁
      (fun x y h => ⟨(hs x y h).1.2.1,(hs x y h).2.2.1⟩) hwm (hw.differentiable (by simp))
      hDV hcert hi (hx i) (hprim i) _ ?_ (fun _ _ _ _ => rfl)).trans (hbudget i)
    intro x y h
    exact (congrArg (fun z : ℂ => z * cycleResidue geo c u v x.1 y.1 (ZMod.cast x.2) (ZMod.cast y.2) * realGroup q (m i) (r i) (Q/B) (cycleDet geo x.1 y.1-x.2.valMinAbs+y.2.valMinAbs)) (hz x y h)).trans (by simp)

end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Real
noncomputable section



theorem cycle_support_volume {V : Type*} [Fintype V] {N : ℕ} [NeZero N]
    {A C B S : ℝ} (hA : 1≤A) (hC : 1≤C) (hB : A*C=B) (hS : 0≤S)
    (hLarge : (2*S+1)^3≤B) (hN : (N:ℝ)≤B^12)
    (L R : Finset (V×ZMod N))
    (hV : (Fintype.card V:ℝ)≤(2*S*A+1)*(2*S*C+1))
    (hL : (L.card:ℝ)≤(Fintype.card V:ℝ)*(2*S*B+1))
    (hR : (R.card:ℝ)≤(Fintype.card V:ℝ)*(2*S*B+1)) :
    (Fintype.card (V×ZMod N):ℝ)≤B^15 ∧ sqrt ((L.card:ℝ)*(R.card:ℝ))≤B^3 := by
  have h1B : 1≤B := hB ▸ one_le_mul_of_one_le_of_one_le hA hC
  have h0B : 0≤B := zero_le_one.trans h1B
  let X := 2*S+1
  have hX : 1≤X := by dsimp [X]; linarith
  have h2 : X^2≤B := (pow_le_pow_right₀ hX (by decide : 2≤3)).trans hLarge
  have hV' : (Fintype.card V:ℝ)≤X^2*B := by
    refine hV.trans ((mul_le_mul (show 2*S*A+1≤X*A by dsimp [X]; nlinarith only [hA])
      (show 2*S*C+1≤X*C by dsimp [X]; nlinarith only [hC])
      (by positivity [zero_le_one.trans hC]) (by positivity [zero_le_one.trans hX,zero_le_one.trans hA])).trans_eq ?_)
    rw [← hB]
    ring
  have hV'' : (Fintype.card V:ℝ)≤B^2 := by nlinarith only [hV',mul_le_mul_of_nonneg_right h2 h0B]
  have hWidth : 2*S*B+1≤X*B := by dsimp [X]; nlinarith only [h1B]
  have hcard {n : ℕ} (hn : (n:ℝ)≤(Fintype.card V:ℝ)*(2*S*B+1)) : (n:ℝ)≤B^3 := by
    calc
      _ ≤ _ := hn
      _ ≤ (X^2*B)*(X*B) := mul_le_mul hV' hWidth (by positivity) (by positivity)
      _ = X^3*B^2 := by ring
      _ ≤ B^3 := by
        calc _ ≤ B*B^2 := mul_le_mul_of_nonneg_right hLarge (sq_nonneg _)
             _ = _ := by ring
  constructor
  · rw [Fintype.card_prod,Nat.cast_mul,ZMod.card]
    calc
      _ ≤ B^2*B^12 := mul_le_mul hV'' hN (by positivity) (by positivity)
      _ = B^14 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1B (by decide)
  · calc
      _ ≤ sqrt (B^3*B^3) := sqrt_le_sqrt (mul_le_mul (hcard hL) (hcard hR) (by positivity) (by positivity))
      _ = _ := by rw [← pow_two,sqrt_sq (pow_nonneg h0B _)]

end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Real SmoothPred.C4Cyclic
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {N : ℕ} [NeZero N]

theorem geo_card_of_ibox (geo : V → ℤ×ℤ) (hi : Function.Injective geo)
    (a b : ℤ) (A C : ℕ) (hg : ∀ x, geo x ∈ ibox a A ×ˢ ibox b C) :
    Fintype.card V ≤ A*C := by
  have h := card_le_card_of_injOn geo (s:=univ) (t:=ibox a A ×ˢ ibox b C) (fun x _ => hg x) hi.injOn
  simpa only [card_univ,card_product,card_ibox] using h

theorem support_card_of_centered (L : Finset (V×ZMod N)) (T : ℕ)
    (hL : ∀ x∈L, |x.2.valMinAbs|≤T) : L.card ≤ Fintype.card V * (2*T+1) := by
  have h := card_le_card_of_injOn (fun x : V×ZMod N => (x.1,x.2.valMinAbs))
    (s:=L) (t:=(univ:Finset V) ×ˢ ibox (-(T:ℤ)) (2*T+1))
    (fun x hx => by
      apply mem_product.mpr
      refine ⟨mem_univ _,mem_ibox.mpr ?_⟩
      have hg := abs_le.mp (hL x hx)
      constructor
      · exact hg.1
      · push_cast
        omega)
    (fun x _ y _ he => Prod.ext (congrArg (fun p : V×ℤ => p.1) he) (ZMod.injective_valMinAbs (congrArg (fun p : V×ℤ => p.2) he)))
  simpa only [card_univ,card_product,card_ibox] using h

theorem support_volume_of_linear_card {B C S : ℝ}
    (hB : 1≤B) (hC : 0≤C) (hS : 0≤S)
    (hLarge : C*(2*S+3)≤B) (hN : (N:ℝ)≤B^12)
    (hV : (Fintype.card V:ℝ)≤C*B)
    (L R : Finset (V×ZMod N))
    (hL : ∀ x∈L, |(x.2.valMinAbs:ℝ)|≤S*B)
    (hR : ∀ x∈R, |(x.2.valMinAbs:ℝ)|≤S*B) :
    (Fintype.card (V×ZMod N):ℝ)≤B^15 ∧ sqrt ((L.card:ℝ)*(R.card:ℝ))≤B^3 := by
  let T := ⌈S*B⌉₊
  have hT : (T:ℝ)≤S*B+1 := (Nat.ceil_lt_add_one (by positivity : 0≤S*B)).le
  have hT' : S*B≤(T:ℝ) := Nat.le_ceil _
  have hV' : (Fintype.card V:ℝ)≤B^2 := by
    have hc := mul_le_mul_of_nonneg_left (show (1:ℝ)≤2*S+3 by linarith) hC
    nlinarith only [hLarge,hc,hV,mul_le_mul_of_nonneg_right (show C≤B by linarith) (by positivity : 0≤B)]
  have hcard (K : Finset (V×ZMod N)) (hK : ∀ x∈K, |(x.2.valMinAbs:ℝ)|≤S*B) : (K.card:ℝ)≤B^3 := by
    have h₁ := support_card_of_centered K T (fun x hx => by
      have h := (hK x hx).trans hT'
      rw [← Int.cast_abs] at h
      exact_mod_cast h)
    have h₁' : (K.card:ℝ)≤(Fintype.card V:ℝ)*(2*(T:ℝ)+1) := by exact_mod_cast h₁
    have ht : 2*(T:ℝ)+1≤(2*S+3)*B := by nlinarith only [hT,hB]
    calc
      _ ≤ _ := h₁'
      _ ≤ (C*B)*((2*S+3)*B) := mul_le_mul hV ht (by positivity) (by positivity)
      _ = (C*(2*S+3))*B^2 := by ring
      _ ≤ B^3 := (mul_le_mul_of_nonneg_right hLarge (sq_nonneg _)).trans_eq (by ring)
  constructor
  · rw [Fintype.card_prod,Nat.cast_mul,ZMod.card]
    calc
      _ ≤ B^2*B^12 := mul_le_mul hV' hN (by positivity) (by positivity)
      _ = B^14 := by ring
      _ ≤ _ := pow_le_pow_right₀ hB (by decide)
  · calc
      _ ≤ sqrt (B^3*B^3) := sqrt_le_sqrt (mul_le_mul (hcard L hL) (hcard R hR) (by positivity) (by positivity))
      _ = _ := by rw [← pow_two,sqrt_sq (by positivity)]

end
end SmoothPred.M3

end


section
open Finset Real Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Count
open SmoothPred.M3 SmoothPred.M1WindowBound SmoothPred.M1Operator SmoothPred.M1Sharp
open SmoothPred.M2PhysicalBridge SmoothPred.M2GramSupport SmoothPred.M2GoodGram
open SmoothPred.V5PhysicalCutoff SmoothPred.C4Cyclic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K d D W q N : ℕ} [NeZero q] [NeZero N] {m : MarkBox K} {ρ : ℝ}
variable {S T : Finset (Repeat.Node (Fin K))} (C : ChartEnvelope m d D W q ρ S T)

def ChartEnvelope.cycleSupport (N : ℕ) [NeZero N] : Finset (↥C.geoFin × ZMod N) :=
  univ.filter (fun x => |(x.2.valMinAbs:ℝ)|≤3*(m.B:ℝ))

theorem ChartEnvelope.mem_cycleSupport (x : ↥C.geoFin × ZMod N) :
    x∈C.cycleSupport N ↔ |(x.2.valMinAbs:ℝ)|≤3*(m.B:ℝ) := by
  simp only [ChartEnvelope.cycleSupport,mem_filter,Finset.mem_univ,true_and]

theorem ChartEnvelope.area_pos : 0<(m.B:ℝ) ∧ 0<C.A₁ ∧ 0<C.A₂ := by
  have hb : (0:ℝ) < m.B := by exact_mod_cast (Nat.zero_lt_one.trans m.hB)
  exact ⟨hb,(rpow_pos_of_pos hb _).trans_le C.scale₁,(rpow_pos_of_pos hb _).trans_le C.scale₂⟩

theorem ChartEnvelope.geo_scale (x : ↥C.geoFin) :
    |(x.val.1:ℝ)|≤(6*132096)*C.A₁ ∧ |(x.val.2:ℝ)|≤(2*132096)*C.A₂ := by
  obtain ⟨u,_,hu⟩ := Finset.mem_image.mp x.property
  have hu' := C.sample_domain u
  rw [←hu]
  exact ⟨hu'.2.1,hu'.2.2.1⟩

theorem ChartEnvelope.geo_card :
    (Fintype.card ↥C.geoFin:ℝ) ≤ (2000000000000:ℝ)*m.B := by
  obtain ⟨a₁,a₂,B₁,B₂,hbox,hprod,_⟩ := C.chart_ibox_scale
  have hc := geo_card_of_ibox (V:=↥C.geoFin) Subtype.val Subtype.val_injective a₁ a₂ B₁ B₂ (by
    intro x
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp x.property
    rw [←hv]
    exact hbox v)
  exact (show (Fintype.card ↥C.geoFin:ℝ)≤(B₁:ℝ)*B₂ by exact_mod_cast hc).trans hprod

theorem ChartEnvelope.cycle_volume (hLarge : (20000000000000:ℝ) ≤ m.B) (hN : (N:ℝ)≤(m.B:ℝ)^12) :
    (Fintype.card (↥C.geoFin×ZMod N):ℝ)≤(m.B:ℝ)^15 ∧
    Real.sqrt (((C.cycleSupport N).card:ℝ)*((C.cycleSupport N).card:ℝ))≤(m.B:ℝ)^3 := by
  exact support_volume_of_linear_card (by linarith : 1≤(m.B:ℝ))
    (by norm_num : (0:ℝ)≤2000000000000) (by norm_num : (0:ℝ)≤3)
    (show (2000000000000:ℝ)*(2*3+3) ≤ m.B by linarith) hN C.geo_card
    (C.cycleSupport N) (C.cycleSupport N) (fun x hx => (C.mem_cycleSupport x).mp hx)
    (fun x hx => (C.mem_cycleSupport x).mp hx)

private theorem abs_div_le_iff₀ {a c d : ℝ} (hd : 0<d) : |a/d| ≤ c ↔ |a| ≤ c*d := by
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]

theorem ChartEnvelope.cycle_card_strong (hB : 1≤(m.B:ℝ)) :
    ((C.cycleSupport N).card:ℝ) ≤ (14000000000000:ℝ)*(m.B:ℝ)^2 := by
  have hc := support_card_of_centered (C.cycleSupport N) (3*m.B) (by
    intro x hx
    have hh := (C.mem_cycleSupport x).mp hx
    rw [←Int.cast_abs] at hh
    exact_mod_cast hh)
  have hh : ((C.cycleSupport N).card:ℝ) ≤ (Fintype.card ↥C.geoFin:ℝ)*(6*(m.B:ℝ)+1) := by
    have hc' : (C.cycleSupport N).card ≤ Fintype.card ↥C.geoFin * (6*m.B+1) := by simpa only [←mul_assoc,show (2:ℕ)*3=6 by decide] using hc
    exact_mod_cast hc'
  have h6 : 6*(m.B:ℝ)+1≤7*(m.B:ℝ) := by linarith
  calc
    _ ≤ _ := hh
    _ ≤ ((2000000000000:ℝ)*m.B)*(7*(m.B:ℝ)) := mul_le_mul C.geo_card h6 (by positivity) (by positivity)
    _ = _ := by ring

theorem ChartEnvelope.cycle_anchor_bound (x : ↥C.geoFin×ZMod N) (hx : x∈C.cycleSupport N) :
    pointBound 1000000 (anchor C.A₁ C.A₂ m.B (cyclePos Subtype.val x)) := by
  obtain ⟨hB,hA,hC⟩ := C.area_pos
  have hg := C.geo_scale x.1
  have hu := (abs_div_le_iff₀ hA).2 hg.1
  have hv := (abs_div_le_iff₀ hC).2 hg.2
  have hw := (abs_div_le_iff₀ hB).2 ((C.mem_cycleSupport x).mp hx)
  exact ⟨hu.trans (by norm_num),hv.trans (by norm_num),hw.trans (by norm_num)⟩

private theorem axis_bound {R : ℕ} {S : ℝ} (hS : 0<S) (hR : (R:ℝ)≤S) {b : ℤ}
    {x : ℝ} (hx : x∈axisCell R S b) (hb : |(b:ℝ)/S|≤1000000) : |x|≤2000000 := by
  have hl : (b:ℝ)/S < x := hx.1
  have hu : x ≤ ((b:ℝ)+R)/S := hx.2
  rw [add_div] at hu
  have ho : (R:ℝ)/S≤1 := (div_le_iff₀ hS).2 (by simpa using hR)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hb).1],by linarith [(abs_le.mp hb).2]⟩

theorem ChartEnvelope.cycle_grid_bound (hB : 1≤(m.B:ℝ)) (hq : (q:ℝ)≤(m.B:ℝ)^(1/300:ℝ))
    (j : ℕ×ℕ) (hj : j∈rationalGroups ((m.B:ℝ)^(1/300:ℝ)))
    (x : ↥C.geoFin×ZMod N) (hx : x∈C.cycleSupport N)
    (y : Real3) (hy : y∈gridCell (q*j.1) C.A₁ C.A₂ m.B (cyclePos Subtype.val x)) :
    pointBound 2000000 y := by
  obtain ⟨b0,a0,c0⟩ := C.area_pos
  have hj' := (mem_rationalGroups (rpow_nonneg (zero_le_one.trans hB) _)).mp hj
  have hm : (j.1:ℝ)≤(m.B:ℝ)^(1/300:ℝ) := hj'.2.1
  have hR : ((q*j.1:ℕ):ℝ)≤(m.B:ℝ)^((1:ℝ)/10) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (m.B:ℝ)^(1/300:ℝ)*(m.B:ℝ)^(1/300:ℝ) := mul_le_mul hq hm (Nat.cast_nonneg _) (by positivity)
      _ = (m.B:ℝ)^(1/300+1/300:ℝ) := (rpow_add b0 _ _).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le hB (by norm_num)
  have hRb : (m.B:ℝ)^((1:ℝ)/10) ≤ m.B := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hB (show (1:ℝ)/10≤1 by norm_num)
  have ha := C.cycle_anchor_bound x hx
  exact ⟨axis_bound a0 (hR.trans C.scale₁) hy.1 ha.1,
    axis_bound c0 (hR.trans C.scale₂) hy.2.1 ha.2.1,
    axis_bound b0 (hR.trans hRb) hy.2.2 ha.2.2⟩

theorem ChartEnvelope.cycle_support_gap (x y : ↥C.geoFin×ZMod N)
    (hx : x∈C.cycleSupport N) (hy : y∈C.cycleSupport N) :
    |((cycleDet Subtype.val x.1 y.1-x.2.valMinAbs+y.2.valMinAbs : ℤ):ℝ)| ≤
      (500000000000:ℝ)*m.B := by
  obtain ⟨hb,hA,hC⟩ := C.area_pos
  obtain ⟨hx1,hx2⟩ := C.geo_scale x.1
  obtain ⟨hy1,hy2⟩ := C.geo_scale y.1
  have hb₁ := (C.mem_cycleSupport x).mp hx
  have hb₂ := (C.mem_cycleSupport y).mp hy
  have hd : |(x.1.val.1:ℝ)*(y.1.val.2:ℝ)-(x.1.val.2:ℝ)*(y.1.val.1:ℝ)| ≤
      (24*132096^2:ℝ)*m.B := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,←C.area]
    calc
      _ ≤ ((6*132096)*C.A₁)*((2*132096)*C.A₂)+((2*132096)*C.A₂)*((6*132096)*C.A₁) :=
        (add_le_add) (mul_le_mul hx1 hy2 (abs_nonneg _) (by positivity))
          (mul_le_mul hx2 hy1 (abs_nonneg _) (by positivity))
      _ = _ := by ring
  unfold cycleDet SmoothPred.M2DetBridge.det
  push_cast
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_sub ((x.1.val.1:ℝ)*(y.1.val.2:ℝ)-(x.1.val.2:ℝ)*(y.1.val.1:ℝ))
    (x.2.valMinAbs:ℝ)) le_rfl).trans ?_
  refine (add_le_add (add_le_add hd hb₁) hb₂).trans ?_
  nlinarith

theorem ChartEnvelope.cutoff_support_zero (τ : ℝ) (x y : ↥C.geoFin×ZMod N)
    (h : x∉C.cycleSupport N ∨ y∉C.cycleSupport N) :
    physicalTable Subtype.val C.A₁ C.A₂ m.B (cutoff C.windowLinear) C.windowLinear τ x.1 y.1 x.2 y.2 = 0 := by
  let bx := toReal3.symm (anchor C.A₁ C.A₂ m.B (cyclePos Subtype.val x))
  let by' := toReal3.symm (anchor C.A₁ C.A₂ m.B (cyclePos Subtype.val y))
  have hc : cutoff C.windowLinear bx by'=0 := by
    by_contra hc
    obtain ⟨hL,hR,_⟩ := cutoff_support _ _ _ hc
    have hb := C.area_pos.1
    have hm1 : x∈C.cycleSupport N := (C.mem_cycleSupport x).mpr (by
      rw [←abs_div_le_iff₀ hb]
      change |bx.2|≤3
      exact abs_le.mpr ⟨by linarith [hL.2.1],hL.2.2⟩)
    have hm2 : y∈C.cycleSupport N := (C.mem_cycleSupport y).mpr (by
      rw [←abs_div_le_iff₀ hb]
      change |by'.2|≤3
      exact abs_le.mpr ⟨by linarith [hR.2.1],hR.2.2⟩)
    exact h.elim (fun hh => hh hm1) (fun hh => hh hm2)
  unfold physicalTable cycleWeight physicalW actualWeight
  rw [show cutoff C.windowLinear _ _ = 0 from hc,zero_mul,mul_zero]

end SmoothPred.V4.Actual
end

end


section
namespace SmoothPred.M3
open Set Filter Real SmoothPred.M1Oscillation SmoothPred.M1Operator SmoothPred.M1Energy
  SmoothPred.M1WindowBound SmoothPred.M1Fibre SmoothPred.M1BadTubes
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 2200000 in
theorem joint_axis_chains (w : Vec→X→X→ℂ) (R a b P₀ : ℝ) (ha : 0<a)
    (hw : ContDiff ℝ ∞ (fun e : Vec × X × X => w e.1 e.2.1 e.2.2))
    (hs : ∀ p x y, w p x y ≠ 0 → x∈rect R a b ∧ y∈rect R a b) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Vec), ‖p‖ ≤ P₀ → ∀ (τ : ℝ) (x y : Vec) (z : ℝ),
      HasAxisChain n b (C*(1+|τ|)^n) (fun t => physicalW (w p) p τ (x.1,x.2,t) (y.1,y.2,z)) ∧
      HasAxisChain n b (C*(1+|τ|)^n) (fun t => physicalW (w p) p τ (x.1,x.2,z) (y.1,y.2,t)) := by
  have hR : IsCompact (rect R a b) := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  let coef : Vec × X × X → ℝ := fun u => 2*π*dot u.1 u.2.1.1*dot u.1 u.2.2.1
  have hc : Continuous coef := by unfold coef dot; fun_prop
  obtain ⟨D,hD⟩ := ((isCompact_closedBall (0:Vec) P₀).prod (hR.prod hR)).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨C₁,hC₁,h₁⟩ := Axis.bound hw (0,(0,1),0) ((isCompact_closedBall (0:Vec) P₀).prod (hR.prod hR)) a b D ha n
  obtain ⟨C₂,hC₂,h₂⟩ := Axis.bound hw (0,0,(0,1)) ((isCompact_closedBall (0:Vec) P₀).prod (hR.prod hR)) a b D ha n
  refine ⟨max C₁ C₂,hC₁.trans (le_max_left _ _),?_⟩
  intro p hp τ x y z
  have hp' : p ∈ Metric.closedBall (0:Vec) P₀ := by simpa using hp
  let c := 2*π*τ*dot p x*dot p y
  have hc' (s t : ℝ) (hs' : (x,s)∈rect R a b) (ht' : (y,t)∈rect R a b) :
      |c| ≤ (1+|τ|)*D := by
    have hd := hD (p,(x,s),(y,t)) ⟨hp',hs',ht'⟩
    rw [Real.norm_eq_abs] at hd
    rw [show c=τ*coef (p,(x,s),(y,t)) by dsimp [c,coef]; ring,abs_mul]
    exact mul_le_mul (by linarith) hd (abs_nonneg _) (by positivity)
  have hL : 1 ≤ 1+|τ| := by simp
  have hd (u : Vec) (t : ℝ) : HasDerivAt (fun r : ℝ => (u,r)) (0,1) t :=
    (hasDerivAt_const t u).prodMk (hasDerivAt_id' t)
  constructor
  · refine HasAxisChain.mono (M:=C₁*(1+|τ|)^n) ?_
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    apply h₁ (fun t => (p,(x,t),(y,z))) (fun t => (hasDerivAt_const t p).prodMk ((hd x t).prodMk (hasDerivAt_const t (y,z))))
      (1+|τ|) c (-c*z⁻¹) hL
    · intro t
      change w p (x,t) (y,z)*osc (c*(t⁻¹-z⁻¹)) = w p (x,t) (y,z)*osc (c*t⁻¹ + -c*z⁻¹)
      rw [mul_sub,neg_mul,sub_eq_add_neg]
    · intro t ht
      have hw' : w p (x,t) (y,z) ≠ 0 := fun h => ht (by
        change w p (x,t) (y,z)*_ = 0; rw [h,zero_mul])
      have hh := hs p _ _ hw'
      exact ⟨⟨hp',hh⟩,hh.1.2,hc' t z hh.1 hh.2⟩
  · refine HasAxisChain.mono (M:=C₂*(1+|τ|)^n) ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    apply h₂ (fun t => (p,(x,z),(y,t))) (fun t => (hasDerivAt_const t p).prodMk ((hasDerivAt_const t (x,z)).prodMk (hd y t)))
      (1+|τ|) (-c) (c*z⁻¹) hL
    · intro t
      change w p (x,z) (y,t)*osc (c*(z⁻¹-t⁻¹)) = w p (x,z) (y,t)*osc (-c*t⁻¹+c*z⁻¹)
      rw [mul_sub,neg_mul,sub_eq_add_neg,add_comm]
    · intro t ht
      have hw' : w p (x,z) (y,t) ≠ 0 := fun h => ht (by
        change w p (x,z) (y,t)*_ = 0; rw [h,zero_mul])
      have hh := hs p _ _ hw'
      rw [abs_neg]
      exact ⟨⟨hp',hh⟩,hh.2.2,hc' z t hh.1 hh.2⟩

set_option maxHeartbeats 2200000 in
theorem joint_cycle_cutoff (w : Vec→X→X→ℂ) (R a b P₀ : ℝ) (ha : 0<a)
    (hw : ContDiff ℝ ∞ (fun e : Vec × X × X => w e.1 e.2.1 e.2.2))
    (hs : ∀ p x y, w p x y ≠ 0 → x∈rect R a b ∧ y∈rect R a b) (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (p : Vec), ‖p‖ ≤ P₀ → ∀ (τ : ℝ)
      (V : Type*) (geo : V → ℤ×ℤ) (A C B : ℝ), 0 < B →
      ∀ (N : ℕ) [NeZero N], b < (N:ℝ)/B/2 → ∀ (T : ℕ), 0 < T →
      ∀ (x y : V × ZMod N),
      let W := fun (i j : V) (s t : ZMod N) => cycleWeight geo A C B (physicalW (w p) p τ) (i,s) (j,t)
      ‖W x.1 y.1 x.2 y.2-cutBoth T (W x.1 y.1) x.2 y.2‖≤
        ((N:ℝ)+(N:ℝ)^2)*(D*(1+|τ|)^n*|1/B|^n)/(4*(T:ℝ)/(N:ℝ))^n := by
  obtain ⟨D,hD,h⟩ := joint_axis_chains w R a b P₀ ha hw hs n
  refine ⟨D,hD,?_⟩
  intro p hp τ V geo A C B hB N _ hS T hT x y
  let u : Vec := (((geo x.1).1:ℝ)/A,((geo x.1).2:ℝ)/C)
  let v : Vec := (((geo y.1).1:ℝ)/A,((geo y.1).2:ℝ)/C)
  let H := fun s t => physicalW (w p) p τ (u.1,u.2,s) (v.1,v.2,t)
  have hf : ∀ z, HasAxisChain n b (D*(1+|τ|)^n) (fun s => H s z) :=
    fun z => (h p hp τ u v z).1
  have hg : ∀ z, HasAxisChain n b (D*(1+|τ|)^n) (H z) :=
    fun z => (h p hp τ u v z).2
  unfold HasAxisChain at hf hg
  choose F hf0 hfd hfz hfM using hf
  choose G hg0 hgd hgz hgM using hg
  exact centered_two_axis_cutoff (n:=n) hT hB hS (M:=D*(1+|τ|)^n) (by positivity)
    H F G hf0 hg0 hfz hgz (fun y k _ => hfd y k) (fun x k _ => hgd x k) hfM hgM x.2 y.2

end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Real
theorem actual_derivative_scale {B τ D : ℝ} (hb : 1≤B) (hD : 0≤D)
    (hτ : |τ|≤B^(1/600:ℝ)) :
    D*(1+|τ|)^28800 ≤ (D*2^28800)*B^48 := by
  have h : 1+|τ| ≤ 2*B^(1/600:ℝ) := by
    linarith only [one_le_rpow hb (by norm_num : (0:ℝ) ≤ 1/600),hτ]
  have hv (n a : ℕ) (hh : (1/600:ℝ)*n=a) : (B^(1/600:ℝ))^n=B^a := by
    rw [← rpow_natCast, ←rpow_mul (zero_le_one.trans hb), hh, rpow_natCast]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 28800) hD).trans_eq
  rw [mul_pow,hv 28800 48 (by norm_num),mul_assoc]

end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Real Filter

theorem eventual_derivative_scale :
    ∀ᶠ B : ℝ in atTop, ∀ τ D : ℝ, 0≤D → |τ|≤128*B^(1/3600:ℝ) →
    D*(1+|τ|)^28800 ≤ (D*2^28800)*B^48 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/600-1/3600)).eventually_ge_atTop 128] with B hb hbig
  intro τ D hd ht
  apply actual_derivative_scale hb hd
  apply ht.trans
  apply (mul_le_mul_of_nonneg_right hbig (by positivity : 0 ≤ B^(1/3600:ℝ))).trans_eq
  rw [←rpow_add (by linarith only [hb] : 0<B),sub_add_cancel]

end SmoothPred.M3

end


section
namespace SmoothPred.M3
open SmoothPred.M1Operator SmoothPred.M1Energy SmoothPred.M1Fibre
open SmoothPred.M1WindowBound SmoothPred.M1ShiftNorm SmoothPred.M1SharpPhysical
open scoped NNReal

noncomputable section

theorem physical_slice_C1 (w : X→X→ℂ) (C : ℝ) (hC : 0≤C)
    (hw : ContDiff ℝ 1 (Function.uncurry w))
    (hwD : ∀ x : X×X, ‖fderiv ℝ (Function.uncurry w) x‖≤C) :
    (∀ x, ContDiff ℝ 1 (w x)) ∧ (∀ x y, ‖fderiv ℝ (w x) y‖≤C) := by
  constructor
  · intro x
    exact hw.comp ((contDiff_const : ContDiff ℝ 1 (fun _ : X => x)).prodMk contDiff_id)
  · intro x y
    let C₀ : ℝ≥0 := ⟨C,hC⟩
    have hlip : LipschitzWith C₀ (Function.uncurry w) :=
      lipschitzWith_of_nnNorm_fderiv_le hw.differentiable_one (fun z => hwD z)
    have hs : LipschitzWith C₀ (w x) := by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      have hh := hlip.dist_le_mul (x,u) (x,v)
      change dist (w x u) (w x v) ≤ C₀*dist (x,u) (x,v) at hh
      rw [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg)] at hh
      exact hh
    exact norm_fderiv_le_of_lipschitz ℝ hs

theorem physical_certificate_high_global_C1 (w : X→X→ℂ)
    (p : Vec) (τ R R₀ U P a b P₀ η M₀ C : ℝ)
    (ha : 0<a) (hab : a≤b) (hR : 0<R) (hRR : R≤R₀) (hb : b≤R₀)
    (hU : 1≤U) (hUbig : 2*R₀^2+2*R₀<U) (hP : 1≤P)
    (hP₀ : 0<P₀) (hη : 0<η) (hτ : 1≤|τ|) (hM : 0≤M₀) (hC : 0≤C) (hp : ‖p‖≤P₀)
    (hw : ContDiff ℝ 1 (Function.uncurry w))
    (hw₀ : ∀ x y, ‖w x y‖≤M₀) (hwD : ∀ x : X×X, ‖fderiv ℝ (Function.uncurry w) x‖≤C)
    (hs : ∀ x y, w x y≠0 → x∈rect R a b ∧ y∈rect R a b ∧ η≤|dot p x.1|) :
    WindowCertificate P (physicalW w p τ)
      (sharpFactor U P*Real.sqrt (decayPrefactor R a b U P₀ η M₀ C*m1Decay τ)) := by
  obtain ⟨hsmooth,hderiv⟩ := physical_slice_C1 w C hC hw hwD
  exact physical_certificate_high w p τ R R₀ U P a b P₀ η M₀ C ha hab hR hRR hb hU hUbig hP
    hP₀ hη hτ hM hC hp hw.continuous hsmooth hw₀ hderiv hs


end
end SmoothPred.M3

end


section
namespace SmoothPred.M1Threshold

open Real SmoothPred.M1SharpPhysical SmoothPred.M1ShiftNorm

noncomputable section



theorem sharp_factor_polylog (Y U δ : ℝ) (hY : 0<Y) (hL : 1≤Real.log Y)
    (hU : 1≤U) (_hδ : 0≤δ) :
    sharpFactor U (Y^δ) ≤ (4+2*Real.log U+2*δ)*Real.log Y := by
  have hu0 : 0<U := zero_lt_one.trans_le hU
  have hpol : 0<Y^δ := Real.rpow_pos_of_pos hY δ
  unfold sharpFactor
  rw [Real.log_mul hu0.ne' hpol.ne',Real.log_rpow hY]
  nlinarith [Real.log_nonneg hU,mul_nonneg (show 0≤4+2*Real.log U by linarith [Real.log_nonneg hU])
    (sub_nonneg.mpr hL)]

theorem power_absorb (L Q A K c : ℝ) (hL : 1≤L) (hc : 0 ≤ c)
    (hA : K+1≤A*c) (hQ : L^A≤Q) :
    L*Q^(-c)≤ L^(-K) := by
  have hLp : 0<L := zero_lt_one.trans_le hL
  have h₁ := rpow_le_rpow_of_nonpos (rpow_pos_of_pos hLp A) hQ (neg_nonpos.mpr hc)
  have h₂ : L*(L^A)^(-c) ≤ L^(-K) := by
    have he : L*(L^A)^(-c)=L^(1+A*(-c)) := by
      calc
        _ = L^(1:ℝ)*L^(A*(-c)) := by rw [Real.rpow_one,Real.rpow_mul hLp.le]
        _ = _ := (Real.rpow_add hLp _ _).symm
    rw [he]
    apply rpow_le_rpow_of_exponent_le hL
    linarith [mul_neg A c]
  exact (mul_le_mul_of_nonneg_left h₁ hLp.le).trans h₂



theorem branch_log_absorbed (L q t K : ℝ) (hL : 1≤L) (hK : 0≤K)
    (h : L^(4000*(K+1)) ≤ max q t) :
    (L^(4000*(K+1))≤q ∧ L*q^(-(1/4000:ℝ))≤L^(-K)) ∨
    (L^(4000*(K+1))≤t ∧ L*t^(-(1/20:ℝ))≤L^(-K)) := by
  rcases le_max_iff.mp h with hq | ht
  · exact Or.inl ⟨hq,power_absorb L q _ K (1/4000) hL (by norm_num) (by ring_nf; norm_num) hq⟩
  · exact Or.inr ⟨ht,power_absorb L t _ K (1/20) hL (by norm_num) (by nlinarith) ht⟩

theorem sqrt_decay_factor (C τ : ℝ) (hC : 0≤C) :
    Real.sqrt (C*m1Decay τ) = Real.sqrt C*|τ|^(-(1/20:ℝ)) := by
  rw [Real.sqrt_mul hC]
  unfold m1Decay
  rw [Real.sqrt_eq_rpow (|τ|^(-(1/10:ℝ))),← Real.rpow_mul (abs_nonneg _)]
  norm_num




end
end SmoothPred.M1Threshold

end


section
namespace SmoothPred.V5PhysicalCutoff
open MeasureTheory Real SmoothPred.M1Fibre SmoothPred.M1Energy SmoothPred.M1InputClip
open SmoothPred.M1WindowBound SmoothPred.M1SharpPhysical SmoothPred.M1ShiftNorm
open SmoothPred.M1Threshold SmoothPred.M1Trivial SmoothPred.M3
open scoped ContDiff
noncomputable section

theorem certificate_mono {P a b : ℝ} {W : Real3 → Real3 → ℂ}
    (h : WindowCertificate P W a) (hab : a ≤ b) : WindowCertificate P W b := by
  refine ⟨h.P_nonneg,h.sigma_nonneg.trans hab,h.continuousW,?_⟩
  intro F N hF hFN hMem
  obtain ⟨h1,h2⟩ := h.energyLp F N hF hFN hMem
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.sigma_nonneg hab 2)
      (l2Energy_nonneg _ _)),h2⟩

private theorem reciprocal_low (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1) :
    (1:ℝ) ≤ 2*(1+x)^(-(1/20:ℝ)) := by
  have hp : 0 < 1+x := by linarith
  have h₂ : (2:ℝ)^(1/20:ℝ) ≤ 2 := by
    calc
      _ ≤ (2:ℝ)^(1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num)
      _ = _ := rpow_one _
  have hr : (1+x)^(1/20:ℝ) ≤ 2 :=
    (rpow_le_rpow (by linarith) (by linarith : 1+x ≤ 2) (by norm_num)).trans h₂
  rw [rpow_neg hp.le,← div_eq_mul_inv]
  exact (le_div_iff₀ (rpow_pos_of_pos hp _)).mpr (by simpa only [one_mul,one_div] using hr)

private theorem reciprocal_high (x : ℝ) (hx : 1 ≤ x) :
    x^(-(1/20:ℝ)) ≤ 2*(1+x)^(-(1/20:ℝ)) := by
  have hp : 0 < 1+x := by linarith
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hr : (1+x)^(1/20:ℝ) ≤ 2*x^(1/20:ℝ) := by
    refine (rpow_le_rpow (by linarith) (by linarith : 1+x ≤ 2*x) (by norm_num)).trans ?_
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx0.le]
    apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hx0.le _)
    conv_rhs => rw [← rpow_one (2:ℝ)]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [rpow_neg hp.le,rpow_neg hx0.le,← div_eq_mul_inv,← one_div]
  exact (div_le_div_iff₀ (rpow_pos_of_pos hx0 _) (rpow_pos_of_pos hp _)).mpr (by simpa only [one_mul] using hr)

private theorem sharp_factor_bound {U P : ℝ} (hU : 1 ≤ U) (hP : 1 ≤ P) :
    sharpFactor U P ≤ (6+2*log U)*(1+log (2+P)) := by
  have hu : 0<U := zero_lt_one.trans_le hU
  have hp : 0<P := zero_lt_one.trans_le hP
  have hlog : log P ≤ log (2+P) := log_le_log hp (by linarith)
  have hlog₀ : 0 ≤ log (2+P) := log_nonneg (by linarith)
  rw [sharpFactor,log_mul hu.ne' hp.ne']
  nlinarith [mul_nonneg (log_nonneg hU) hlog₀]

def cutoffR : ℝ := 2000000
def cutoffU : ℝ := 10000000000000

theorem uniform_cutoff_certificate :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      (∀ p z, ‖fderiv ℝ (Function.uncurry (cutoff p)) z‖ ≤ C) ∧
      ∀ (p : Vec) (τ P : ℝ), ‖p‖ ≤ 48 → 1 ≤ P →
      WindowCertificate P (physicalW (cutoff p) p τ)
        (D*(1+log (2+P))*(1+|τ|)^(-(1/20:ℝ))) := by
  obtain ⟨C,hC,hCD⟩ := cutoff_uniform_fderiv
  let T := sqrt (trivialBudget cutoffR 1)
  let G := decayPrefactor cutoffR (1/2) 3 cutoffU 48 (1/32) 1 C
  let R := T + sqrt G
  let D := (6+2*log cutoffU)*(2*R)
  have hU : 1 ≤ cutoffU := by norm_num [cutoffU]
  have hUbig : 2*cutoffR^2+2*cutoffR < cutoffU := by norm_num [cutoffR,cutoffU]
  have hR0 : 0 < cutoffR := by norm_num [cutoffR]
  have hGR : 0 ≤ G :=
    decayPrefactor_nonneg _ _ _ _ _ _ _ _ hR0.le (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hC
  have hR : 0 ≤ R := add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hD : 0 ≤ D := mul_nonneg (by linarith [log_nonneg hU]) (by positivity)
  refine ⟨C,D,hC,hD,hCD,?_⟩
  intro p τ P hp hP
  have hs : 0 ≤ sharpFactor cutoffU P := sharpFactor_nonneg _ _ hU hP
  have ha : 0 ≤ (1+|τ|)^(-(1/20:ℝ)) := rpow_nonneg (by positivity) _
  let F := sharpFactor cutoffU P
  let a := (1+|τ|)^(-(1/20:ℝ))
  have hbound (σ : ℝ) (hσ : σ ≤ 2*R*a) : F*σ ≤ D*(1+log (2+P))*a := by
    have hlog : 0 ≤ log (2+P) := log_nonneg (by linarith)
    refine (mul_le_mul_of_nonneg_left hσ hs).trans ?_
    refine (mul_le_mul_of_nonneg_right (sharp_factor_bound hU hP) (by positivity : 0≤2*R*a)).trans_eq ?_
    unfold D
    ring
  by_cases ht : 1 ≤ |τ|
  · have cert := physical_certificate_high_global_C1 (cutoff p) p τ
      cutoffR cutoffR cutoffU P (1/2) 3 48 (1/32) 1 C
      (by norm_num) (by norm_num) hR0 le_rfl (by norm_num [cutoffR])
      hU hUbig hP (by norm_num) (by norm_num) ht (by norm_num) hC hp
      (cutoff_contDiff _) (cutoff_norm _) (hCD _) (cutoff_support _)
    apply certificate_mono cert
    change F * sqrt (G*m1Decay τ) ≤ _
    apply hbound
    rw [sqrt_decay_factor _ _ hGR]
    have hh := reciprocal_high |τ| ht
    calc
      _ ≤ sqrt G*(2*a) := mul_le_mul_of_nonneg_left hh (sqrt_nonneg _)
      _ ≤ R*(2*a) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sqrt_nonneg _)) (by positivity)
      _ = _ := by ring
  · have cert := physical_certificate_low (cutoff p) p τ cutoffR cutoffR cutoffU P (1/2) 3 1
      (by norm_num) hR0.le le_rfl (by norm_num [cutoffR])
      hU hUbig hP (by norm_num) (cutoff_contDiff (n:=1) _).continuous (cutoff_norm _)
      (fun x y h => ⟨(cutoff_support _ _ _ h).1,(cutoff_support _ _ _ h).2.1⟩)
    apply certificate_mono cert
    change F*T ≤ _
    apply hbound
    have hh := reciprocal_low |τ| (abs_nonneg _) (le_of_not_ge ht)
    calc
      T = T*1 := (mul_one _).symm
      _ ≤ T*(2*a) := mul_le_mul_of_nonneg_left hh (sqrt_nonneg _)
      _ ≤ R*(2*a) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sqrt_nonneg _)) (by positivity)
      _ = _ := by ring

end
end SmoothPred.V5PhysicalCutoff

end


section
open Finset Real Filter
open scoped Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Count
open SmoothPred.M3 SmoothPred.M1WindowBound SmoothPred.M1Operator SmoothPred.M1Sharp
open SmoothPred.M2PhysicalBridge SmoothPred.M2GramSupport SmoothPred.M2GoodGram
open SmoothPred.V5PhysicalCutoff SmoothPred.C4Cyclic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.TransitionMarkFibre.MarkBox.VZone
variable {K d D W q N : ℕ} [NeZero q] [NeZero N] {m : MarkBox K} {ρ : ℝ}
variable {S T : Finset (Repeat.Node (Fin K))} (C : ChartEnvelope m d D W q ρ S T)

theorem ChartEnvelope.anchor_on_support (i : ↥C.geoFin × ZMod N)
    (hi : i ∈ C.cycleSupport N ∪ C.cycleSupport N) :
    pointBound 2000000 (anchor C.A₁ C.A₂ m.B (cyclePos Subtype.val i)) := by
  rw [union_idempotent] at hi
  obtain ⟨h₁,h₂,h₃⟩ := C.cycle_anchor_bound i hi
  exact ⟨h₁.trans (by norm_num),h₂.trans (by norm_num),h₃.trans (by norm_num)⟩

theorem ChartEnvelope.primitive_on_support (j : ℕ×ℕ)
    (hj : j ∈ rationalGroups ((m.B:ℝ)^(1/300:ℝ)))
    (i : ↥C.geoFin × ZMod N) (_hi : i ∈ C.cycleSupport N ∪ C.cycleSupport N) :
    jointlyCoprime q (ringRow (q*j.1) (cyclePos Subtype.val i)).1 := by
  have hm := ((mem_rationalGroups (by positivity : 0 ≤ (m.B:ℝ)^(1/300:ℝ))).mp hj).1
  letI : NeZero (q*j.1) := ⟨(Nat.mul_pos (NeZero.pos q) hm).ne'⟩
  have hc := C.cycle_primitive (R:=q*j.1) i
  unfold jointlyCoprime at hc ⊢
  exact hc.coprime_dvd_right (dvd_mul_right _ _)

theorem period_fits {B N : ℝ} (hb : 81 ≤ B) (hn : B^10 ≤ N) : 3 < N/B/2 := by
  have hb0 : 0<B := by linarith
  rw [lt_div_iff₀ (by norm_num : (0:ℝ)<2),lt_div_iff₀ hb0]
  exact (show 3*2*B < B^2 by nlinarith).trans_le
    ((pow_le_pow_right₀ (by linarith : 1≤B) (by norm_num : 2≤10)).trans hn)

theorem ambient_tail {B q τ U R : ℝ} (hb : 1 ≤ B) (hq : 0 < q) (hu : 0 ≤ U) :
    R*ambientRate B q τ + 2*(2+2*Real.pi+2*U)/B^2 ≤
      (R+2*(2+2*Real.pi+2*U))*ambientRate B q τ := by
  have hb0 := zero_lt_one.trans_le hb
  have hh : (B^2)⁻¹ ≤ ambientRate B q τ := by
    rw [←Real.rpow_natCast,←Real.rpow_neg hb0.le]
    exact (Real.rpow_le_rpow_of_exponent_le hb (by norm_num : -((2:ℕ):ℝ) ≤ -(1/600:ℝ))).trans
      (ambientRate_lower B q τ hb0 hq)
  rw [add_mul,div_eq_mul_inv]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity))


end SmoothPred.V4.Actual
end

end
