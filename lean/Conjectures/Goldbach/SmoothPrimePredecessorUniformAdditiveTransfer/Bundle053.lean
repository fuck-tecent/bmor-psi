import Mathlib
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle009
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle021
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle022
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle027
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle034
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle035
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle036

section
open Set Finset Real Filter
open scoped BigOperators Classical Topology Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.TransitionMarkFibre.MarkBox.VZone
open SmoothPred.D6 SmoothPred.D5 SmoothPred.V2.Intrinsic SmoothPred.V2.PhaseBV
open SmoothPred.V2.Count SmoothPred.V4 SmoothPred.V4.Actual
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

def EmptyMiddleBound (K : ℕ) (C v A E : ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P q : ℕ) [NeZero q]
      (a : ℤ) (β : ℝ) (ξ : ℕ → ℂ)
      (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
    m.BandData 1 L C v P μ V Z Δ ε → Geometry m L C d → SpacingData 1 L Z Δ ε →
    Int.gcd a (q:ℤ) = 1 → (q:ℝ) ≤ exp (L^(1/20:ℝ)) →
    |β| *(m.M:ℝ)*m.N ≤ 16*exp (L^(1/20:ℝ)) →
    L^A < max (q:ℝ) (|β| *(m.M:ℝ)*m.N) → (∀ i, ‖ξ i‖ ≤ 1) →
    ∀ s ∈ Icc (1:ℝ) 16, ∀ t ∈ Icc (1:ℝ) 2, ∀ ρ ∈ Icc (0:ℝ) 1,
      ∀ γ : DetOneRows (ZMod q),
        let S := baseModelStates (P:=P) (coordRadius (d6PathLength 1 L) (m.H d))
          (supportedGate m.bands (realV1Gate (J:=marks 1 L) m μ Z Δ ε
            (m.U d:ℝ) m.height) s t ρ)
        ‖emptyMiddle S P (rankCap K L) m d V β (m.U d:ℝ) m.height s t ρ a ξ γ‖ ≤ L^(-E)

theorem model_states_v1 {K J P W : ℕ} (m : MarkBox K) (μ : Fin K → ℕ → ℝ)
    (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ) (U V s t ρ : ℝ) :
    ∀ u ∈ baseModelStates (P:=P) W
      (supportedGate m.bands (realV1Gate (J:=J) m μ Z Δ ε U V) s t ρ),
      StateGate m μ Z Δ ε ρ u := by
  intro u hu
  obtain ⟨_,hp,hg,hl⟩ := Finset.mem_filter.mp hu
  exact ⟨hp,hl,hg.1.2.2.1,hg.1.2.2.2,fun I hi => hg.2.2 ⟨I,hi⟩⟩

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

set_option maxHeartbeats 6500000 in
theorem energy_of_emptyMiddle {K : ℕ} {C v A E : ℝ} (hC : 0 ≤ C) (hv : 0 < v)
    (hE : 0 ≤ E) (hK : 2*(E+2) < d6ReuseExponent 1 K)
    (hEmpty : EmptyMiddleBound K C v A (E+2)) : Energy K C v A E := by
  let C' := C+2
  have hCC' : C≤C' := by dsimp [C']; linarith
  unfold Energy
  filter_upwards [hEmpty, eventually_good_middle hv (by linarith : 0≤E+2) hK,
    eventually_v1_physical_energy_model (C:=C') (hC.trans hCC')
      (by norm_num : (0:ℝ)<1/5) hE K,
    eventually_ge_atTop (15:ℝ), eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (show (0:ℝ)<1/10 by norm_num)).eventually_ge_atTop (log 10000),
    (tendsto_rpow_atTop (show (0:ℝ)<1/20 by norm_num)).eventually_ge_atTop (log 16)]
    with L h₀ hchange htransfer hL15 hL hSpacing hQ
  intro m d P α ξ μ V Z Δ ε hB hG hSpace hFreq hξ
  obtain ⟨a,q,β,hq,hgcd,hq',rfl,hβ,hminor⟩ := hFreq
  letI : NeZero q := ⟨hq.ne'⟩
  let J := marks 1 L
  let R := ⌈L^((1:ℝ)/2)/2⌉₊
  let n := d6PathLength 1 L
  let W := coordRadius n (m.H d)
  have hn : n=2*R := rfl
  have hL₀ : 0 < L := zero_lt_one.trans hL
  have hW : 1 ≤ W := Nat.ceil_pos.mpr (by positivity)
  have hR : 0 < R := Nat.ceil_pos.mpr (by positivity)
  have hV := m.height_round.1
  have hN : 1 ≤ n := by rw [hn]; omega
  have hRank : rankCap K L = R*K := Nat.mul_comm _ _
  have hcop (i : Fin K) (p : ℕ) (hp : p ∈ m.s i) : p.Coprime q := by
    refine (m.hp i p hp).coprime_iff_not_dvd.mpr fun hdiv => ?_
    have hlt : (q:ℝ) < p := by
      refine hq'.trans_lt (lt_of_lt_of_le (exp_lt_exp.mpr ?_) (hB.scale i p hp).1)
      exact rpow_lt_rpow_of_exponent_lt hL (by norm_num)
    exact not_lt_of_ge (Nat.cast_le.mpr (Nat.le_of_dvd hq hdiv)) hlt
  obtain ⟨S,hS⟩ := hSpace.scales
  have hZ (i : Fin K) : (Z i:ℝ) ≤ exp (L^((1:ℝ)/5)) := by
    refine (hS i).2.2.1.trans (exp_le_exp.mpr ?_)
    nlinarith only [(hS i).2.1,(hS i).1,(rpow_pos_of_pos hL₀ (1/10:ℝ)).le]
  have hΔ (i : Fin K) : 0≤Δ i ∧ Δ i≤1 := by
    have hLarge : (10000:ℝ) ≤ exp (S i) :=
      (log_le_iff_le_exp (by norm_num : (0:ℝ)<10000)).mp (hSpacing.trans (hS i).1)
    rw [(hS i).2.2.2.1,exp_neg,←div_eq_mul_inv]
    exact ⟨by positivity,(div_le_iff₀ (exp_pos _)).mpr (by simpa using hLarge)⟩
  have hβ' : |β| *(m.M:ℝ)*(m.N:ℝ) ≤ exp (C'*L^((1:ℝ)/20)) := by
    have hh : (16:ℝ) ≤ exp (L^((1:ℝ)/20)) :=
      (log_le_iff_le_exp (by norm_num : (0:ℝ)<16)).mp hQ
    calc
      _ ≤ 16*exp (L^((1:ℝ)/20)) := hβ
      _ ≤ exp (L^((1:ℝ)/20))*exp (L^((1:ℝ)/20)) :=
        mul_le_mul_of_nonneg_right hh (exp_pos _).le
      _ ≤ _ := by rw [←exp_add]; apply exp_le_exp.mpr; dsimp [C']
                  nlinarith only [mul_nonneg hC (rpow_pos_of_pos hL₀ (1/20:ℝ)).le]
  have hH : (m.H d:ℝ) ≤ exp (C'*L^(21/100:ℝ)) :=
    hG.step.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCC' (by positivity)))
  have hν (i : Fin K) : ∑ p ∈ m.s i, ((p:ℝ)*V i)⁻¹=1 := by
    simpa only [mul_inv,div_eq_mul_inv,mul_comm] using hB.law.sum_div i
  let F := fun c : Code n W K (J+1) P =>
    codeF m μ Z Δ ε c (m.U d:ℝ) m.height β (v1CodeMask m μ Z Δ ε c (1/16))
  let Mdl := ∑ c ∈ compatibleCodes m.bands (slotEdge m.markGate (padGate d)),
    ∑ γ : DetOneRows (ZMod q),
      coefficient V d ξ (modularPhase a) (fun _ _ => 1) c γ * modelAtom 1 16 1 2 q c (F c)
  have hMdl : ‖Mdl‖ ≤ exp (-(E*(n:ℝ)*log L)) := by
    apply le_trans _ (integrated_power_budget (E:=E) hL15 hN)
    unfold Mdl F
    rw [hn]
    apply v1_signed_model_bound hW hR m hB.disj hB.bound μ V Z Δ ε hB.law.positive hν d hV β a ξ (by positivity)
    intro s hs t ht ρ hρ γ
    let S₁ := baseModelStates (P:=P) W (supportedGate m.bands
      (realV1Gate (J:=J) m μ Z Δ ε (m.U d:ℝ) m.height) s t ρ)
    let T := goodMiddle (S:=S₁) (P:=P) (H:=R*K) m d V β (m.U d:ℝ) m.height s t ρ a ξ γ
    let T₀ := emptyMiddle S₁ P (R*K) m d V β (m.U d:ℝ) m.height s t ρ a ξ γ
    have hGate := model_states_v1 (J:=J) (W:=W) (P:=P) m μ Z Δ ε (m.U d:ℝ) m.height s t ρ
    let C₁ (H : ℕ) : Prop :=
      ‖goodMiddle (S:=S₁) (P:=P) (H:=H) m d V β (m.U d:ℝ) m.height s t ρ a ξ γ -
        emptyMiddle S₁ P H m d V β (m.U d:ℝ) m.height s t ρ a ξ γ‖ ≤ L^(-(E+2))
    let C₀ (H : ℕ) : Prop :=
      ‖emptyMiddle S₁ P H m d V β (m.U d:ℝ) m.height s t ρ a ξ γ‖ ≤ L^(-(E+2))
    have hC₁ : ‖T-T₀‖ ≤ L^(-(E+2)) := (congrArg C₁ hRank).mp
      (hchange m d P C ρ μ V Z Δ ε S₁ hB hGate hG.pos q β (m.U d:ℝ) m.height
        s t a ξ hξ γ)
    have hC₀ : ‖T₀‖ ≤ L^(-(E+2)) := (congrArg C₀ hRank).mp
      (h₀ m d P q a β ξ μ V Z Δ ε hB hG hSpace hgcd hq' hβ hminor hξ s hs t ht ρ hρ γ)
    have hscale : 2*L^(-(E+2)) ≤ L^(-(E+1)) := by
      calc
        _ ≤ L*L^(-(E+2)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by
          conv_lhs => lhs; rw [←rpow_one L]
          rw [←rpow_add hL₀,show 1+ -(E+2)= -(E+1) by ring]
    exact ((norm_le_norm_sub_add T T₀).trans (add_le_add hC₁ hC₀)).trans
      (by linarith only [hscale])
  have hReal := htransfer m d P q hG.pos hB.disj (fun i p hp => ⟨hB.bound i p hp,hcop i p hp⟩)
    hG.broad hG.gap hG.small hH (by simpa using hB.sharp)
    (hq'.trans (by have : (0:ℝ)≤exp (L^(1/20:ℝ)) := (exp_pos _).le; linarith))
    μ V Z Δ ε β a ξ hB.law.positive (hB.total.trans (exp_le_exp.mpr hCC')) hξ hβ' hZ hΔ
  let Uv := (m.U d:ℝ)*m.height
  let X := m.enlargedEnergy J d P R V ((a:ℝ)/(q:ℝ)+β) ξ (m.v1LocalGate μ Z Δ ε)
  have hp : 0 < Uv := mul_pos (Nat.cast_pos.mpr (m.hU hG.pos)) hV
  have hqv : Uv ≤ m.volume d := mul_le_mul_of_nonneg_left m.height_round.2 (by positivity)
  have he : ‖Uv⁻¹ • (X:ℂ)-Mdl‖ ≤ exp (-(E*(n:ℝ)*log L)) := hReal
  have hz := (norm_le_norm_sub_add (Uv⁻¹ • (X:ℂ)) Mdl).trans (add_le_add he hMdl)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),Complex.norm_real,Real.norm_eq_abs] at hz
  have hh : |X| ≤ 2*Uv*exp (-(E*(n:ℝ)*log L)) := by
    have hquot : |X|/Uv ≤ 2*exp (-(E*(n:ℝ)*log L)) := by
      rw [div_eq_mul_inv,mul_comm |X|]; linarith only [hz]
    calc
      _ ≤ (2*exp (-(E*(n:ℝ)*log L)))*Uv := (div_le_iff₀ hp).mp hquot
      _ = _ := by ring
  exact ((le_abs_self X).trans hh).trans (by gcongr)

end SmoothPred.TransitionMarkFibre.MarkBox.VZone
end

end


section
open Real Filter
open scoped Classical Topology
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K : ℕ}

def transitionOscillation (m : MarkBox K) (d D : ℕ) (β s t : ℝ) : ℝ :=
  β * ((m.U d:ℝ)*s) * (m.height*t) / ((D:ℝ)*m.B)

theorem transitionOscillation_scale (m : MarkBox K) {d D : ℕ}
    (hd : 0<d) (hD : d≤D ∧ D<2*d)
    (β s t : ℝ) (hs : s ∈ Set.Icc (1:ℝ) 16) (ht : t ∈ Set.Icc (1:ℝ) 2) :
    (|β| *(m.M:ℝ)*m.N)/12 ≤ |transitionOscillation m d D β s t| ∧
      |transitionOscillation m d D β s t| ≤ 8*(|β| *(m.M:ℝ)*m.N) := by
  let n := d*m.B*m.M
  have hB := m.hB
  have hn : 2≤n := by
    dsimp [n]
    have hN : 1≤d*m.B := Nat.mul_pos hd (by omega)
    exact m.hM.trans (by simpa using Nat.mul_le_mul_right m.M hN)
  have hU₁ : ((n:ℝ)/3) ≤ m.U d := by
    have h := (show n≤3*(n/2) by omega)
    change (n:ℝ)/3≤(n/2:ℕ)
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr
    have h' : (n:ℝ)≤3*((n/2:ℕ):ℝ) := by exact_mod_cast h
    linarith only [h']
  have hU₂ : (m.U d:ℝ) ≤ (n:ℝ)/2 := by
    have h := (show 2*(n/2)≤n by omega)
    change ((n/2:ℕ):ℝ)≤(n:ℝ)/2
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have h' : 2*((n/2:ℕ):ℝ)≤(n:ℝ) := by exact_mod_cast h
    linarith only [h']
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hb0 : 0<(m.B:ℝ) := Nat.cast_pos.mpr (by omega)
  have hD0 : 0<(D:ℝ) := Nat.cast_pos.mpr (hd.trans_le hD.1)
  have hD₁ : (d:ℝ)≤D := by exact_mod_cast hD.1
  have hD₂ : (D:ℝ)≤2*d := by exact_mod_cast hD.2.le
  have hprod₀ : 0<(D:ℝ)*m.B := mul_pos hD0 hb0
  have hprod₁ : 0<(d:ℝ)*m.B := mul_pos hd0 hb0
  have hDlow : (d:ℝ)*m.B≤(D:ℝ)*m.B := mul_le_mul_of_nonneg_right hD₁ hb0.le
  have hDhi : (D:ℝ)*m.B≤(2*d:ℝ)*m.B := mul_le_mul_of_nonneg_right hD₂ hb0.le
  have hHeight : m.height=(m.N:ℝ)/2 := rfl
  have hUpos : 0 < (m.U d:ℝ) := Nat.cast_pos.mpr (m.hU hd)
  have hpl : 0 < (m.U d:ℝ)*s := mul_pos hUpos (zero_lt_one.trans_le hs.1)
  have hpr : 0 < m.height*t := mul_pos m.height_round.1 (zero_lt_one.trans_le ht.1)
  have hl : (n:ℝ)/3≤(m.U d:ℝ)*s := hU₁.trans (le_mul_of_one_le_right hUpos.le hs.1)
  have hr : (m.N:ℝ)/2 ≤ m.height*t :=
    hHeight ▸ le_mul_of_one_le_right m.height_round.1.le ht.1
  have hl' : (m.U d:ℝ)*s≤((n:ℝ)/2)*16 :=
    mul_le_mul hU₂ hs.2 (zero_le_one.trans hs.1) (by positivity)
  have hr' : m.height*t≤((m.N:ℝ)/2)*2 :=
    mul_le_mul hHeight.le ht.2 (zero_le_one.trans ht.1) (by positivity)
  unfold transitionOscillation
  rw [abs_div,abs_of_pos hprod₀,abs_mul,abs_mul,abs_of_pos hpl,abs_of_pos hpr]
  constructor
  · apply (le_div_iff₀ hprod₀).mpr
    calc
      _ ≤ ((|β| *(m.M:ℝ)*m.N)/12)*((2*d:ℝ)*m.B) :=
        mul_le_mul_of_nonneg_left hDhi (by positivity)
      _ = |β| *((n:ℝ)/3)*((m.N:ℝ)/2) := by dsimp [n]; push_cast; ring
      _ ≤ _ := by gcongr
  · apply (div_le_iff₀ hprod₀).mpr
    calc
      _ ≤ |β| *(((n:ℝ)/2)*16)*(((m.N:ℝ)/2)*2) := by gcongr
      _ = 8*(|β| *(m.M:ℝ)*m.N)*((d:ℝ)*m.B) := by dsimp [n]; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDlow (by positivity)

theorem transition_chart_coord_bound (m : MarkBox K) {d D n : ℕ}
    (hd : 0<d) (hD : d≤D) (hn : 1≤n)
    {u : Point} (hu : |u.2| ≤ (coordRadius n (m.H d):ℤ)) :
    |(u.2:ℝ)|≤546*(n:ℝ)*(D:ℝ)*m.B := by
  have hH : 0 < m.H d := m.hH hd
  have hHD : (m.H d:ℝ) ≤ 2*(D:ℝ)*m.B := by
    unfold MarkBox.H
    push_cast
    gcongr
  have hW : (coordRadius n (m.H d):ℝ) ≤ 273*(n:ℝ)*(m.H d:ℝ) := by
    unfold coordRadius
    apply (Nat.ceil_lt_add_one (by positivity)).le.trans
    have hh : (1:ℝ) ≤ (n:ℝ)*(m.H d:ℝ) := by exact_mod_cast Nat.mul_pos hn hH
    linarith only [hh]
  have hu' : |(u.2:ℝ)| ≤ (coordRadius n (m.H d):ℝ) := by
    exact_mod_cast hu
  calc
    _ ≤ 273*(n:ℝ)*(m.H d:ℝ) := hu'.trans hW
    _ ≤ 273*(n:ℝ)*(2*(D:ℝ)*m.B) := mul_le_mul_of_nonneg_left hHD (by positivity)
    _ = _ := by ring

end SmoothPred.V4.Actual
end

end


section
open Real Filter
open scoped Classical Topology
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D6 SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

private theorem q_term_le_one {q : ℝ} (hq : 1≤q) : q^(-(1:ℝ)/4000)≤1 := by
  simpa only [one_rpow] using
    (rpow_le_rpow_of_nonpos zero_lt_one hq (by norm_num : -(1:ℝ)/4000≤0))

theorem logminor_q_or_real (L A q t osc : ℝ) (hL : 1<L) (hA : 0≤A)
    (hq : 1≤q) (ht : 0≤t) (hτ : t/12≤|osc|) (hminor : L^A < max q t) :
    q^(-(1:ℝ)/4000) * (1+|osc|)^(-(1:ℝ)/20) ≤
      (12:ℝ)^(1/20:ℝ) * L^(-A/4000) := by
  have hL₀ : 0<L := zero_lt_one.trans hL
  have hLA : 1≤L^A := one_le_rpow hL.le hA
  have hOsc : (1:ℝ)≤1+|osc| := by linarith [abs_nonneg osc]
  have h₁ : 1≤(12:ℝ)^(1/20:ℝ) := one_le_rpow (by norm_num) (by norm_num)
  have h₀ : (1+|osc|)^(-(1:ℝ)/20)≤1 := by
    simpa only [one_rpow] using (rpow_le_rpow_of_nonpos zero_lt_one hOsc (by norm_num))
  rw [lt_max_iff] at hminor
  rcases hminor with h | h
  · calc
      _ ≤ q^(-(1:ℝ)/4000) := mul_le_of_le_one_right (by positivity) h₀
      _ ≤ (L^A)^(-(1:ℝ)/4000) :=
        rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hLA) h.le (by norm_num)
      _ = L^(-A/4000) := by rw [←rpow_mul hL₀.le]; congr 1; ring
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h₁
  · have hpos : 0 < L^A/12 := by positivity
    have hb : L^A/12≤1+|osc| := (div_le_div_of_nonneg_right h.le (by norm_num)).trans
      (hτ.trans (by linarith))
    calc
      _ ≤ (1+|osc|)^(-(1:ℝ)/20) :=
        mul_le_of_le_one_left (by positivity) (q_term_le_one hq)
      _ ≤ (L^A/12)^(-(1:ℝ)/20) := rpow_le_rpow_of_nonpos hpos hb (by norm_num)
      _ = (12:ℝ)^(1/20:ℝ) * L^(-A/20) := by
        rw [Real.div_rpow (by positivity) (by norm_num),←rpow_mul hL₀.le,
          show A*(-(1:ℝ)/20)= -A/20 by ring,
          show -(1:ℝ)/20= -(1/20:ℝ) by ring,Real.rpow_neg (by norm_num : (0:ℝ)≤12)]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le hL.le (by linarith)) (by positivity)

theorem eventually_minor_axis_budget (C E A : ℝ) (hC : 0≤C) (hE : 0≤E)
    (hA : 4000*(E+1)≤A) :
    ∀ᶠ L : ℝ in atTop, ∀ q t osc : ℝ, 1≤q → 0≤t → t/12≤|osc| →
      L^A < max q t →
      C*q^(-(1:ℝ)/4000)*(1+|osc|)^(-(1:ℝ)/20) ≤ L^(-E) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    eventually_ge_atTop (C*(12:ℝ)^(1/20:ℝ))] with L hL hlarge
  intro q t osc hq ht hτ hminor
  have hL₀ : 0<L := zero_lt_one.trans hL
  calc
    _ = C*(q^(-(1:ℝ)/4000)*(1+|osc|)^(-(1:ℝ)/20)) := by ring
    _ ≤ C*((12:ℝ)^(1/20:ℝ) * L^(-A/4000)) :=
      mul_le_mul_of_nonneg_left (logminor_q_or_real L A q t osc hL (by linarith) hq ht hτ hminor) hC
    _ ≤ L*L^(-A/4000) := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = L^(1-A/4000) := by rw [sub_eq_add_neg,Real.rpow_add hL₀,Real.rpow_one,neg_div]
    _ ≤ _ := rpow_le_rpow_of_exponent_le hL.le (by linarith)

theorem eventually_B_axis_budget (C E : ℝ) (hC : 0≤C) (hE : 0≤E) :
    ∀ᶠ L : ℝ in atTop, ∀ B : ℝ, exp ((1/2)*L^(1/10:ℝ))≤B →
      C*B^(-(1:ℝ)/1000) ≤ L^(-E) := by
  filter_upwards [exp_absorb (b:=1/10) (c:=1/2000) (a:=0)
    (by norm_num) (by norm_num) (by norm_num) hE C] with L hL
  intro B hB
  have h := rpow_le_rpow_of_nonpos (exp_pos _) hB (by norm_num : -(1:ℝ)/1000≤0)
  refine (mul_le_mul_of_nonneg_left h hC).trans ?_
  rw [← exp_mul,show (1/2*L^(1/10:ℝ))*(-(1:ℝ)/1000)= -((1/2000)*L^(1/10:ℝ)) by ring]
  simpa using hL

set_option maxHeartbeats 1200000 in
theorem eventually_beta_axis_budget (C E : ℝ) (hC : 0≤C) (hE : 0≤E) :
    ∀ᶠ L : ℝ in atTop, ∀ t β : ℝ, exp L≤t →
      |β| * t≤16*exp (L^(1/20:ℝ)) →
      C*|β| *(d6PathLength 1 L:ℝ) ≤ L^(-E) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    shrink_power (C:=1) (by norm_num : (1:ℝ)/20<1) (by norm_num : (0:ℝ)<1/2),
    exp_absorb (b:=1) (c:=1/2) (a:=1/2)
      (by norm_num) (by norm_num) (by norm_num) hE (48*C)] with L hL hscale hTail
  intro t β ht hβ
  rw [one_mul,rpow_one] at hscale
  have hθ : |β|≤16*exp (-(L/2)) := by
    calc
      _ ≤ 16*exp (L^(1/20:ℝ))/t := (le_div_iff₀ ((exp_pos _).trans_le ht)).mpr hβ
      _ ≤ 16*exp (L^(1/20:ℝ))/exp L :=
        div_le_div_of_nonneg_left (by positivity) (exp_pos _) ht
      _ = 16*exp (L^(1/20:ℝ)-L) := by rw [mul_div_assoc,←exp_sub]
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
  calc
    _ ≤ C*(16*exp (-(L/2)))*(3*L^(1/2:ℝ)) := by
      gcongr
      exact (d6_path_scale hL (by norm_num : (0:ℝ)≤1)).2
    _ = (48*C)*L^(1/2:ℝ)*exp (-((1/2:ℝ)*L^(1:ℝ))) := by rw [rpow_one]; ring_nf
    _ ≤ _ := hTail

end SmoothPred.V4.Actual
end

end


section
open Finset Set Real Filter
open scoped BigOperators Classical Topology Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.TransitionMarkFibre.MarkBox.VZone
open SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V5
open SmoothPred.V2.Intrinsic SmoothPred.V2.PhaseBV SmoothPred.V2.Count
open SmoothPred.V4 SmoothPred.V4.Actual
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

def ChartAnalytic (K : ℕ) (C v A E : ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P q : ℕ) [NeZero q]
      (a : ℤ) (β : ℝ) (ξ : ℕ → ℂ)
      (μ : Fin K → ℕ → ℝ) (ν : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
    m.BandData 1 L C v P μ ν Z Δ ε → Geometry m L C d → SpacingData 1 L Z Δ ε →
    Int.gcd a (q:ℤ)=1 → (q:ℝ) ≤ exp (L^(1/20:ℝ)) →
    |β| * (m.M:ℝ)*m.N ≤ 16*exp (L^(1/20:ℝ)) →
    L^A < max (q:ℝ) (|β| * (m.M:ℝ)*m.N) → (∀ i, ‖ξ i‖ ≤ 1) →
    ∀ s ∈ Icc (1:ℝ) 16, ∀ t ∈ Icc (1:ℝ) 2, ∀ ρ ∈ Icc (0:ℝ) 1,
      ∀ γ : DetOneRows (ZMod q), ∀ D (S T : Finset (Repeat.Node (Fin K))),
        ChartEnvelope m d D (coordRadius (d6PathLength 1 L) (m.H d)) q ρ S T →
        ∀ f : Repeat.Node (Fin K)→ℂ,
        V5.energy S (V5.applyKernel T
          (enlargedNumerical D ν (transitionRawPhase D d β (m.U d:ℝ) m.height s t ρ a ξ γ)) f) ≤
          (L^(-E))^2 * V5.energy T f

set_option maxHeartbeats 2200000 in
theorem emptyMiddle_of_chart_analytic {K : ℕ} {C v A E : ℝ} (hv : 0<v) (hE : 0≤E)
    (hAna : ChartAnalytic K C v A (E+1)) : EmptyMiddleBound K C v A E := by
  filter_upwards [hAna,eventually_gt_atTop (1:ℝ),eventually_ge_atTop (1030:ℝ),
    (tendsto_rpow_atTop (show (0:ℝ)<1/10 by norm_num)).eventually_ge_atTop (2*log 32),
    exp_absorb (b:=1/10) (c:=1) (a:=0) (by norm_num) (by norm_num) (by norm_num)
      (by positivity : 0≤E+1) (257*(K:ℝ)*v⁻¹)] with L hA hL hLg hB hSmall
  intro m d P q iq a β ξ μ ν Z Δ ε hBand hG hSpace hGcd hq hβ hMinor hξ s hs t ht ρ hρ γ
  dsimp only
  let J := marks 1 L
  let W := coordRadius (d6PathLength 1 L) (m.H d)
  let gate := realV1Gate (J:=J) m μ Z Δ ε (m.U d:ℝ) m.height
  let S := baseModelStates (P:=P) W (supportedGate m.bands gate s t ρ)
  let B := GoodStateMask S P (rankCap K L)
  let pos : B → PhysicalState K J := goodPosition
  let mask : B → Finset (PrimeTag P) := goodMask
  let θ := v⁻¹ * exp (-(L^(1/10:ℝ)))
  have hL₀ : 0<L := lt_trans zero_lt_one hL
  have hBool : 32 ≤ m.B := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_ofNat]
    exact ((log_le_iff_le_exp (by norm_num : (0:ℝ)<32)).mp (by linarith)).trans hG.lower
  have hCoprime (i : Fin K) (p : ℕ) (hp : p∈m.s i) : p.Coprime q := by
    apply (m.hp i p hp).coprime_iff_not_dvd.mpr
    intro hd
    have hlt : (q:ℝ) < p := hq.trans_lt
      ((exp_lt_exp.mpr (rpow_lt_rpow_of_exponent_lt hL (by norm_num))).trans_le (hBand.scale i p hp).1)
    have hh := Nat.le_of_dvd (NeZero.pos q) hd
    exact (not_le_of_gt hlt) (Nat.cast_le.mpr hh)
  have hp (b : B) : (pos b)∈S := b.val.1.property
  have hData (b : B) := model_states_v1 (J:=J) (W:=W) (P:=P)
    m μ Z Δ ε (m.U d) m.height s t ρ (pos b) (hp b)
  have hHeight (b : B) : |(pos b).1.2|≤(W:ℤ) := by
    have hh := ((mem_boxedStates _).mp (mem_filter.mp (hp b)).1).2.1
    have h' : ((pos b).1.2.natAbs:ℤ) ≤ (W:ℤ) := by exact_mod_cast hh
    simpa only [Int.natCast_natAbs] using h'
  have hfirst (b : B) : realV1First m ρ (pos b) := ((mem_filter.mp (hp b)).2.2.1).2.1
  have hInj : Function.Injective (fun b : B => (pos b,mask b)) := by
    intro x y hxy
    have h₁ := congrArg Prod.fst hxy
    have h₂ := congrArg Prod.snd hxy
    exact Subtype.ext (Prod.ext (Subtype.ext h₁) h₂)
  have hνNorm (i : Fin K) : ∑ p ∈ m.s i, Repeat.atoms m.s ν i p=1 := by
    rw [← hBand.law.sum_div i]
    apply sum_congr rfl
    intro p hp
    simp only [Repeat.atoms,hp,ite_true,mul_inv,div_eq_mul_inv,mul_comm]
  have hAt (i : Fin K) (p : ℕ) (hp : p∈m.s i) : Repeat.atoms m.s ν i p≤θ :=
    Repeat.atoms_bound m.s ν v hv hBand.lower hp (L^(1/10:ℝ)) (hBand.scale i p hp).1
  have hAnalytic := hA m d P q a β ξ μ ν Z Δ ε hBand hG hSpace hGcd hq hβ hMinor hξ s hs t ht ρ hρ γ
  have hh := empty_norm_of_chart_energy pos mask hInj m d W hG.pos hBool hBand.disj hBand.bound
    hCoprime hHeight ν hBand.law.positive β (m.U d) m.height s t ρ a ξ hξ γ
    (fun z => (hData z).prim) (fun z => z.property.2) (fun z => (hData z).labels)
    (fun z => ⟨(hData z).lo,(hData z).hi⟩) hfirst hνNorm
    (show 0≤θ by dsimp [θ]; positivity)
    (show 0≤L^(-(E+1)) by positivity) hAt hAnalytic
  change ‖emptyMiddle S P (rankCap K L) m d ν β (m.U d:ℝ) m.height s t ρ a ξ γ‖ ≤ L^(-E)
  apply hh.trans
  have hhSmall : 257*((K:ℝ)*θ) ≤ L^(-(E+1)) := by
    simpa only [θ,Real.rpow_zero,mul_one,one_mul,mul_assoc] using hSmall
  calc
    _ ≤ 515*(L^(-(E+1))+L^(-(E+1))) := by gcongr
    _ = 1030*L^(-(E+1)) := by ring
    _ ≤ L*L^(-(E+1)) := mul_le_mul_of_nonneg_right hLg (by positivity)
    _ = _ := by
      conv_lhs => lhs; rw [←Real.rpow_one L]
      rw [←Real.rpow_add hL₀]; congr 1; ring

theorem energy_of_chart_analytic {K : ℕ} {C v A E : ℝ} (hC : 0≤C) (hv : 0<v) (hE : 0≤E)
    (hK : 2*(E+2)<d6ReuseExponent 1 K) (h : ChartAnalytic K C v A (E+2+1)) :
    Energy K C v A E :=
  energy_of_emptyMiddle hC hv hE hK
    (emptyMiddle_of_chart_analytic hv (by positivity : 0≤E+2) h)

end SmoothPred.TransitionMarkFibre.MarkBox.VZone
end

end


