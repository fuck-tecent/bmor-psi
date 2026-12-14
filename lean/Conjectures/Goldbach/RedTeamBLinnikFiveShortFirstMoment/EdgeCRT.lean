import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.EdgeCRTPair
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ContractEdge
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.BaseMoment
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.SignalCorr
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.EdgeDefs

/-! Applying the finite contraction to three independent coordinates of the exponent labels.
The multiplier definitions and cyclic shifts are those of the Goldbach-Proofs contributors in
BlueLinnikSubpowerTripleVariance.IterateKernel and CutToGrid. -/

noncomputable section
open Finset Filter GBLin GBLin.Fiber
open scoped Classical BigOperators
namespace Five.Line

namespace Edge
open Aux Contract

variable {q l Q d e f T m : ℕ} [NeZero T]
  {R : ℝ} {n : ZMod q}

private def freq (T M m : ℕ) [NeZero T] (key : (Fin d × Fin e × Fin f) ≃ Fin l)
    (a : Fin d) (s : Fin e) (r : Fin f) (j : ZMod T) : ℝ :=
  ‖𝔼 i, phase j (shifts T M l m (key (a,s,r)) i)‖

private theorem freq_le (M m : ℕ) [NeZero m] (key : (Fin d × Fin e × Fin f) ≃ Fin l)
    (a : Fin d) (s : Fin e) (r : Fin f) (j : ZMod T) :
    freq T M m key a s r j ≤ 1 := by
  unfold freq
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun i _ => ?_)
  exact (phase_waves.unit _ _).le

private theorem freq_level (M m : ℕ) (key : (Fin d × Fin e × Fin f) ≃ Fin l) :
    level (freq T M m key) = CP.density phase (shifts T M l m) := by
  funext j
  unfold level CP.density
  calc
    _ = 𝔼 u : Fin d × Fin e × Fin f, freq T M m key u.1 u.2.1 u.2.2 j ^ 2 := by
      simp only [← univ_product_univ, expect_product]
    _ = _ := by
      refine Fintype.expect_equiv key _ _ fun u => ?_
      simp only [freq, CP.sym, phase_comm j]

private theorem signal_energy {b : ℕ} (key : (Fin d × Fin e × Fin f) ≃ Fin l)
    (hw : ∀ x : ZMod q, R ≤ active q l x → Strong (2*q) T l m (signal q T (l*m) x))
    (G : Tri (Fin b) → Prop) (x : ZMod Q → Tri (Fin b) → ZMod q)
    (h : ∀ u r, ok (active Q d) G u r → R ≤ active q l (x u r)) :
    Energy (active Q d) G (univ.erase (0 : ZMod T)) (level (freq T (2*q) m key))
      (fun u r => amp (signal q T (l*m) (x u r))) := by
  rw [freq_level]
  exact fun u r hr => (hw _ (h u r hr)).2

private theorem middle_le [NeZero m] (x y : ZMod q) (a b c : Fin l)
    (hx : Strong (2*q) T l m (signal q T (l*m) x))
    (hy : Strong (2*q) T l m (signal q T (l*m) y))
    (he : (∑ j ∈ univ.erase (0 : ZMod T),
        amp (signal q T (l*m) x) j * amp (signal q T (l*m) y) j *
          (‖𝔼 i, phase j (shifts T (2*q) l m a i)‖ *
           ‖𝔼 i, phase j (shifts T (2*q) l m b i)‖ *
           ‖𝔼 i, phase j (shifts T (2*q) l m c i)‖)) ≤ 0.996)
    (z : ZMod T) : 0.001 ≤ middle q T l m x y a b c z := by
  refine le_trans ?_ (Five.corr_le (signal q T (l*m) x) (signal q T (l*m) y)
    (shifts T (2*q) l m a) (shifts T (2*q) l m b) (shifts T (2*q) l m c) z)
  have hμ := mul_le_mul hx.1 hy.1 (by norm_num) ((by norm_num : (0:ℝ) ≤ 0.999).trans hx.1)
  exact (by norm_num : (0.001:ℝ) ≤ 0.999*0.999 - 0.996).trans (sub_le_sub hμ he)

theorem ready [NeZero m] [NeZero Q] [NeZero d] [NeZero e] [NeZero f]
    (ho : Odd Q) (hs : Squarefree Q) (hp : 2^d ≡ 1 [MOD Q])
    (hr : 0 < R) (hl : ∀ n : ZMod q, Nonempty (Layout q l Q d e f n R))
    (hw : ∀ x : ZMod q, R ≤ active q l x → Strong (2*q) T l m (signal q T (l*m) x)) :
    Ready q T l m := by
  intro n
  obtain ⟨L⟩ := hl n
  have hg := signal_energy L.key hw L.GB L.x L.x_act
  have hg' := signal_energy L.key hw L.GA L.y L.y_act
  obtain ⟨t,a,b,c,s,r,hx,hy,he⟩ := Contract.edge L.target (Alias.aliasPos Q d)
    (Base.active_nonneg Q d) (Base.mean Q d) (univ.erase (0 : ZMod T))
    (freq T (2*q) m L.key) (fun a s r j _ => freq_le _ _ _ a s r j)
    (fun _ _ _ _ _ => norm_nonneg _) hg hg' (Base.hellinger ho hs hp L.target)
    L.probA L.probB
  have h₁ := L.x_act _ _ hx
  have h₂ := L.y_act _ _ hy
  refine ⟨_, _, _, _, _, L.balance t a b c s r, hr.trans_le h₁, hr.trans_le h₂, ?_⟩
  exact middle_le _ _ _ _ _ (hw _ h₁) (hw _ h₂) he

end Edge

theorem fitted {Q A B d e f : ℕ} [NeZero Q] [NeZero d] {K : ℝ} {P P' : ℕ}
    (ho : Odd Q) (hs : Squarefree Q) (hp : 2^d ≡ 1 [MOD Q])
    (hA : Aux.GoodWheel K 0.00001 P d A e) (hB : Aux.GoodWheel K 0.00001 P' (d*e) B f)
    (ha : Q.Coprime A) (hb : (Q*A).Coprime B)
    (hw : StrongWheel (Q*A*B) (d*e*f) (0.000000005 * Real.exp K)) :
    Fitted (Q*A*B) (d*e*f) := by
  let : NeZero e := ⟨hA.dpos.ne'⟩
  let : NeZero f := ⟨hB.dpos.ne'⟩
  unfold Fitted
  filter_upwards [hw] with T hT
  intro hne m hm ha' hlog
  exact Edge.ready ho hs hp (R := 0.000000005 * Real.exp K) (by positivity)
    (Edge.layout hp hA hB ha hb) (hT m ha' hlog)

end Five.Line
