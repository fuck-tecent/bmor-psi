import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle011
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle016
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle032
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle034
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle036
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle037
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle041
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle042

section
namespace SmoothPred.M3.Taylor
open Finset Real Filter
open scoped BigOperators Classical
noncomputable section

def minorConstant (G : ℝ) : ℝ :=
  (32*Real.exp (32*π))^2 * 129^2 * (8+20*G) * 3600

theorem minorConstant_pos {G : ℝ} (hG : 0≤G) : 0 < minorConstant G := by
  unfold minorConstant
  positivity

set_option maxHeartbeats 900000 in
theorem minor_budget {B τ G : ℝ} {q : ℕ} (hB : 1 ≤ B) (hG : 0≤G)
    (hq : (q:ℝ) ≤ B^((1:ℝ)/3600)) (ht : |τ| ≤ 128*B^((1:ℝ)/3600)) :
    sepCost (q^3) τ * (8*G*B^(-(1/10:ℝ))+(4+6*G)/(B^((1:ℝ)/300)/2)) *
      (1+log (2*B)) ≤ minorConstant G * B^(-(1/600:ℝ)) := by
  have hB0 : 0 < B := by linarith
  let X := B^((1:ℝ)/3600)
  let P := B^((1:ℝ)/300)
  have hX : 1 ≤ X := one_le_rpow hB (by norm_num)
  have hx : 0 < X := by linarith
  have hp : 0 < P := by unfold P; positivity
  have ht' : 1+|τ| ≤ 129*X := by change |τ| ≤ 128*X at ht; linarith
  have hl : 1+log (2*B) ≤ 3600*X := by
    have h1 := log_le_sub_one_of_pos hx
    have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    rw [log_mul (by norm_num) hB0.ne']
    have h3 : log X = ((1:ℝ)/3600)*log B := log_rpow hB0 _
    linarith
  have hx₁ : B^(-(1/10:ℝ)) ≤ P⁻¹ := by
    rw [show P=B^((1:ℝ)/300) from rfl,← rpow_neg hB0.le]
    exact rpow_le_rpow_of_exponent_le hB (by norm_num)
  have hg : 8*G*B^(-(1/10:ℝ)) + (4+6*G)/(P/2) ≤ (8+20*G)*P⁻¹ := by
    refine (add_le_add (mul_le_mul_of_nonneg_left hx₁ (by positivity : 0≤8*G))
      (le_refl ((4+6*G)/(P/2)))).trans_eq ?_
    field_simp
    <;> ring
  have hq' : ((q^3:ℕ):ℝ) ≤ X^3 := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hq _
  have hs : sepCost (q^3) τ ≤ X^3*(32*exp (32*π))^2*(129*X)^2 :=
    mul_le_mul (mul_le_mul_of_nonneg_right hq' (sq_nonneg _))
      (pow_le_pow_left₀ (by positivity) ht' 2) (sq_nonneg _) (by positivity)
  have hl₀ : 0 ≤ 1+log (2*B) := by
    have := log_nonneg (by linarith : 1 ≤ 2*B)
    positivity
  have hpow : X^6*P⁻¹=B^(-(1/600:ℝ)) := by
    dsimp [X,P]
    rw [←rpow_natCast,←rpow_mul hB0.le,←rpow_neg hB0.le,←rpow_add hB0]
    congr 1
    norm_num
  refine (mul_le_mul (mul_le_mul hs hg (by positivity) (by positivity)) hl hl₀
    (by positivity)).trans_eq ?_
  rw [←hpow]
  unfold minorConstant
  ring

theorem eventual_minor_budget :
    ∀ᶠ L : ℝ in atTop, ∀ (B τ G : ℝ) (q : ℕ),
      exp ((1/2:ℝ)*L^(1/10:ℝ)) ≤ B → 0≤G →
      (q:ℝ) ≤ exp (L^(1/20:ℝ)) → |τ| ≤ 128*exp (L^(1/20:ℝ)) →
      sepCost (q^3) τ * (8*G*B^(-(1/10:ℝ))+(4+6*G)/(B^((1:ℝ)/300)/2)) *
        (1+log (2*B)) ≤ minorConstant G * B^(-(1/600:ℝ)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_transition_subpower
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)≤1)
    (by norm_num : (0:ℝ)<1/3600) 1] with L hL h B τ G q hB hG hq ht
  have hs := h B hB
  simp only [one_mul] at hs
  have hB' : 1 ≤ B := (one_le_exp (by positivity : 0 ≤ (1/2:ℝ)*L^(1/10:ℝ))).trans hB
  exact minor_budget hB' hG (hq.trans hs) (ht.trans (mul_le_mul_of_nonneg_left hs (by norm_num)))


end
end SmoothPred.M3.Taylor

end


section
open Finset Set Real MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V2.Intrinsic
open SmoothPred.V5 SmoothPred.V2.Count SmoothPred.M3 SmoothPred.M3.Taylor
open SmoothPred.M2PhysicalBridge SmoothPred.M2GramSupport SmoothPred.M2GateFibre
open SmoothPred.C4Cyclic SmoothPred.CResidual.C4
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K d D W q : ℕ} [NeZero q] {m : MarkBox K} {ρ : ℝ}
variable {S T : Finset (Repeat.Node (Fin K))} (C : ChartEnvelope m d D W q ρ S T)


def ChartEnvelope.chartMinor (Ω : Set SmoothPred.L5Kernel.Torus) (β U V s t : ℝ) (a : ℤ) (γ : (DetOneRows (ZMod q))) :
    Matrix (↥(S∪T)) (↥(S∪T)) ℂ :=
  fun i j =>
    ((m.B:ℂ)⁻¹)*e ((β*(U*s)*(V*t)/((D:ℝ)*m.B))*(tau ρ i.val.1)*(tau ρ j.val.1)*
      ((((C.sample i).2.2:ℝ)/(m.B:ℝ))⁻¹-(((C.sample j).2.2:ℝ)/(m.B:ℝ))⁻¹)) *
    physicalResidue (a:ZMod q) (scaledRootColumn γ D C.C₁) (scaledRootColumn γ D C.C₂)
      (C.sample i) (C.sample j) *
    SmoothPred.L5Kernel.arc Ω (SmoothPred.L5Kernel.det (C.coord i) (C.coord j)) (C.sample i).2.2 (C.sample j).2.2

theorem ChartEnvelope.chartMinor_bound {Ω : Set SmoothPred.L5Kernel.Torus} (hΩ : MeasurableSet Ω)
    {P : ℝ} (hP : 2≤P) (hminor : ∀ θ : ℝ, (θ:SmoothPred.L5Kernel.Torus)∈Ω → ¬OnMajor q m.B P θ)
    (a₁ a₂ : ℤ) (B₁ B₂ : ℕ) (hbox : ∀ i : (↥(S∪T)), C.coord i∈ibox a₁ B₁ ×ˢ ibox a₂ B₂)
    (hd : m.disjoint) (β U V s t : ℝ) (a : ℤ) (γ : (DetOneRows (ZMod q)))
    {G κ : ℝ} (hp : P/2 ≤ m.B) (hG : 0≤G) (hprod : (B₁:ℝ)*(B₂:ℝ)≤G*m.B)
    (hside : (↑(max B₁ B₂):ℝ) ≤ G*(m.B:ℝ)^(1-κ)) :
    ‖C.chartMinor Ω β U V s t a γ‖ ≤ sepCost (Fintype.card (Row q)) (β*(U*s)*(V*t)/((D:ℝ)*m.B)) *
      (8*G*(m.B:ℝ)^(-κ)+(4+6*G)/(P/2)) * (1+Real.log (2*(m.B:ℝ))) := by
  let b (i : (↥(S∪T))) := (C.sample i).2.2
  let u (i : (↥(S∪T))) := tau ρ i.val.1
  let y (i : (↥(S∪T))) := (b i:ℝ)/(m.B:ℝ)
  let r (i : (↥(S∪T))) : Row q :=
    (rotatedPoint γ D C.C₁ C.C₂ (C.coord i),(b i:ZMod q))
  let ψ (x : Row q) (j : (↥(S∪T))) := determinantWeight (a:ZMod q) x (r j)
  have hh : C.chartMinor Ω β U V s t a γ =
      minorMatrix Ω m.B C.coord b (β*(U*s)*(V*t)/((D:ℝ)*m.B)) u y r ψ := by
    ext i j
    push_cast
    rfl
  have hi : Function.Injective (indexed C.coord b) := by
    intro i j h
    apply C.sample_injective hd
    exact Prod.ext (congrArg (fun z : (ℤ×ℤ)×ℤ => z.1.1) h)
      (Prod.ext (congrArg (fun z : (ℤ×ℤ)×ℤ => z.1.2) h) (congrArg (fun z : (ℤ×ℤ)×ℤ => z.2) h))
  have hB : (0:ℝ) < m.B := by exact_mod_cast (Nat.zero_lt_one.trans m.hB)
  have hu (i : (↥(S∪T))) : |u i|≤16 := by
    have ht := (C.nodes i.val i.property).2.2.1
    have ht₀ : 0≤u i := by change 0≤tau ρ i.val.1; linarith [ht.1]
    rw [abs_of_nonneg ht₀]
    exact ht.2
  have hy (i : (↥(S∪T))) : 1≤y i := by
    apply (le_div_iff₀ hB).mpr
    rw [one_mul]
    exact_mod_cast (C.sample_domain i).2.2.2.1
  have hψ (x : Row q) (j : (↥(S∪T))) : ‖ψ x j‖≤1 := by
    unfold ψ determinantWeight
    split
    · exact (SmoothPred.M6Elimination.norm_wave _).le
    · simp
  rw [hh]
  exact matrix_minor_scales hΩ (NeZero.pos q) hB hP hminor a₁ a₂ B₁ B₂ C.coord b
    hbox hi _ u y hu hy r ψ hψ hp hG hprod hside

end SmoothPred.V4.Actual
end

end


section
open Finset Real Set
open scoped Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Count
open SmoothPred.M3 SmoothPred.M3.Taylor SmoothPred.C4Cyclic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K d D W q : ℕ} [NeZero q] {m : MarkBox K} {ρ : ℝ}
variable {S T : Finset (Repeat.Node (Fin K))} (C : ChartEnvelope m d D W q ρ S T)

private theorem centered_ibox_mem {R : ℝ} (hR : 0≤R) {x : ℤ} (hx : |(x:ℝ)|≤R) :
    x ∈ ibox (-(⌈R⌉₊:ℤ)) (2*⌈R⌉₊+1) := by
  have hh : (x:ℝ)≤⌈R⌉₊ := (le_abs_self _).trans (hx.trans (Nat.le_ceil R))
  have hh' : -((⌈R⌉₊:ℕ):ℝ)≤x := (neg_le_neg (hx.trans (Nat.le_ceil R))).trans (neg_abs_le _)
  have hu : x≤(⌈R⌉₊:ℤ) := by exact_mod_cast hh
  have hl : -(⌈R⌉₊:ℤ)≤x := by exact_mod_cast hh'
  apply mem_ibox.mpr
  push_cast
  omega

theorem ChartEnvelope.chart_ibox_scale : ∃ a₁ a₂ : ℤ, ∃ B₁ B₂ : ℕ,
    (∀ i : ↥(S∪T), C.coord i∈ibox a₁ B₁ ×ˢ ibox a₂ B₂) ∧
    (B₁:ℝ)*(B₂:ℝ)≤(2000000000000:ℝ)*m.B ∧
    (↑(max B₁ B₂):ℝ)≤(2000000000000:ℝ)*(m.B:ℝ)^(1-(1:ℝ)/10) := by
  have hB : (1:ℝ) ≤ m.B := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.zero_lt_one.trans m.hB).ne')
  have hB₀ : (0:ℝ) < m.B := zero_lt_one.trans_le hB
  have hL : (1:ℝ) ≤ (m.B:ℝ)^((1:ℝ)/10) := one_le_rpow hB (by norm_num)
  have h1 : 1≤C.A₁ := hL.trans C.scale₁
  have h2 : 1≤C.A₂ := hL.trans C.scale₂
  have hbpow : (m.B:ℝ)^(1-(1:ℝ)/10)*(m.B:ℝ)^((1:ℝ)/10)=(m.B:ℝ) := by
    rw [←rpow_add hB₀,sub_add_cancel,rpow_one]
  have h1' : C.A₁≤(m.B:ℝ)^(1-(1:ℝ)/10) := by
    apply le_of_mul_le_mul_right (a := (m.B:ℝ)^((1:ℝ)/10)) _ (by positivity)
    rw [hbpow]
    exact (mul_le_mul_of_nonneg_left C.scale₂ (by linarith : 0≤C.A₁)).trans_eq C.area
  have h2' : C.A₂≤(m.B:ℝ)^(1-(1:ℝ)/10) := by
    apply le_of_mul_le_mul_right (a := (m.B:ℝ)^((1:ℝ)/10)) _ (by positivity)
    rw [hbpow]
    exact (mul_le_mul_of_nonneg_left C.scale₁ (by linarith : 0≤C.A₂)).trans_eq ((mul_comm _ _).trans C.area)
  let a := (6*132096:ℝ)*C.A₁
  let b := (2*132096:ℝ)*C.A₂
  let N₁ := 2*⌈a⌉₊+1
  let N₂ := 2*⌈b⌉₊+1
  have hb₁ : (N₁:ℝ)≤(1600000:ℝ)*C.A₁ := by
    dsimp [N₁]; push_cast
    have h := Nat.ceil_lt_add_one (a:=a) (by dsimp [a]; positivity)
    dsimp [a] at h
    linarith
  have hb₂ : (N₂:ℝ)≤(540000:ℝ)*C.A₂ := by
    dsimp [N₂]; push_cast
    have h := Nat.ceil_lt_add_one (a:=b) (by dsimp [b]; positivity)
    dsimp [b] at h
    linarith
  refine ⟨-(⌈a⌉₊:ℤ),-(⌈b⌉₊:ℤ),N₁,N₂,?_,?_,?_⟩
  · intro i
    exact Finset.mem_product.mpr ⟨centered_ibox_mem (by dsimp [a]; positivity) (C.sample_domain i).2.1,
      centered_ibox_mem (by dsimp [b]; positivity) (C.sample_domain i).2.2.1⟩
  · calc
      _ ≤ ((1600000:ℝ)*C.A₁)*((540000:ℝ)*C.A₂) := mul_le_mul hb₁ hb₂ (by positivity) (by positivity)
      _ = (864000000000:ℝ)*m.B := by rw [←C.area]; ring
      _ ≤ _ := by gcongr; norm_num
  · push_cast
    apply max_le
    · exact hb₁.trans ((mul_le_mul_of_nonneg_left h1' (by norm_num)).trans (by gcongr; norm_num))
    · exact hb₂.trans ((mul_le_mul_of_nonneg_left h2' (by norm_num)).trans (by gcongr; norm_num))

theorem ChartEnvelope.true_minor_bound {P : ℝ} (hP : 2≤P)
    (hgap : 2*(P/(m.B:ℝ))<1/((q:ℝ)*P^2)) (hPB : P/2 ≤ m.B)
    (hd : m.disjoint) (β U V s t : ℝ) (a : ℤ) (γ : (DetOneRows (ZMod q))) :
    ‖C.chartMinor (majorPart q m.B P)ᶜ β U V s t a γ‖ ≤
      sepCost (Fintype.card (SmoothPred.M2GramSupport.Row q)) (β*(U*s)*(V*t)/((D:ℝ)*m.B)) *
      (8*(2000000000000:ℝ)*(m.B:ℝ)^(-(1:ℝ)/10)+(4+6*(2000000000000:ℝ))/(P/2)) *
      (1+Real.log (2*(m.B:ℝ))) := by
  obtain ⟨hm,hminor⟩ := complement_ok (NeZero.pos q) (show 1≤P by linarith) hgap
  obtain ⟨a₁,a₂,B₁,B₂,hbox,hprod,hside⟩ := C.chart_ibox_scale
  simpa only [neg_div] using C.chartMinor_bound hm hP hminor a₁ a₂ B₁ B₂ hbox hd β U V s t a γ
    hPB (by norm_num : (0:ℝ)≤2000000000000) hprod hside

end SmoothPred.V4.Actual
end

end


section
open Finset Real Set
open scoped Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Count
open SmoothPred.M3 SmoothPred.M3.Taylor SmoothPred.C4Cyclic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K d D W q : ℕ} [NeZero q] {m : MarkBox K} {ρ : ℝ}
variable {S T : Finset (Repeat.Node (Fin K))} (C : ChartEnvelope m d D W q ρ S T)
open Filter

set_option maxHeartbeats 850000 in
theorem ChartEnvelope.true_minor_power
    (hd : m.disjoint) (β U V s t : ℝ) (a : ℤ) (γ : (DetOneRows (ZMod q)))
    (hb : 81 ≤ (m.B:ℝ)) (hP : 2 ≤ (m.B:ℝ)^((1:ℝ)/300))
    (hq : (q:ℝ) ≤ (m.B:ℝ)^((1:ℝ)/3600))
    (ht : |β*(U*s)*(V*t)/((D:ℝ)*m.B)| ≤ 128*(m.B:ℝ)^((1:ℝ)/3600)) :
    ‖C.chartMinor (majorPart q m.B ((m.B:ℝ)^((1:ℝ)/300)))ᶜ β U V s t a γ‖ ≤
       minorConstant 2000000000000*(m.B:ℝ)^(-(1/600:ℝ)) := by
  have hb1 : 1 ≤ (m.B:ℝ) := by linarith
  have hb0 : 0 < (m.B:ℝ) := by linarith
  have hqp := hq.trans (rpow_le_rpow_of_exponent_le hb1 (by norm_num : (1:ℝ)/3600 ≤ 1/300))
  have hgap := actual_arc_gap hb (by exact_mod_cast show 1 ≤ q from NeZero.pos q : (1:ℝ) ≤ q) hqp
  dsimp only at hgap
  have hgap' := lt_of_le_of_lt (show 2*((m.B:ℝ)^(1/300:ℝ)/m.B) ≤
    2*((m.B:ℝ)^(1/300:ℝ)/m.B+(m.B:ℝ)^(1/300:ℝ)/m.B) by
       linarith [div_nonneg (by positivity : 0 ≤ (m.B:ℝ)^(1/300:ℝ)) hb0.le]) hgap
  have hpB : (m.B:ℝ)^(1/300:ℝ) ≤ m.B := by
    simpa using rpow_le_rpow_of_exponent_le hb1 (by norm_num : (1/300:ℝ) ≤ 1)
  have H := C.true_minor_bound hP hgap' (by linarith) hd β U V s t a γ
  have hc : Fintype.card (SmoothPred.M2GramSupport.Row q) = q^3 := by
    simp only [Fintype.card_prod,ZMod.card]
    ring
  simp only [hc,neg_div] at H
  exact H.trans (minor_budget hb1 (by norm_num : (0:ℝ)≤2000000000000) hq ht)


set_option maxHeartbeats 800000 in
theorem eventual_true_minor_power :
    ∀ᶠ L : ℝ in atTop, ∀ {K d D W q : ℕ} [NeZero q] {m : MarkBox K} {ρ : ℝ}
      {S T : Finset (Repeat.Node (Fin K))} (C : ChartEnvelope m d D W q ρ S T),
      m.disjoint → exp ((1/2:ℝ)*L^(1/10:ℝ)) ≤ m.B →
      (q:ℝ) ≤ exp (L^(1/20:ℝ)) →
      ∀ β s t : ℝ, s ∈ Set.Icc (1:ℝ) 16 → t ∈ Set.Icc (1:ℝ) 2 →
      |β| *(m.M:ℝ)*m.N ≤ 16*exp (L^(1/20:ℝ)) →
      ∀ (a : ℤ) (γ : DetOneRows (ZMod q)),
      ‖C.chartMinor (majorPart q m.B ((m.B:ℝ)^((1:ℝ)/300)))ᶜ β (m.U d) m.height s t a γ‖ ≤
         minorConstant 2000000000000*(m.B:ℝ)^(-(1/600:ℝ)) := by
  filter_upwards [eventually_transition_subpower
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)≤1)
    (by norm_num : (0:ℝ)<1/3600) 1,
    eventually_transition_subpower
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)≤0)
    (by norm_num : (0:ℝ)<1/300) 2,
    eventually_transition_subpower
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)≤0)
    (by norm_num : (0:ℝ)<1) 81] with L hsub hP hB
  intro K d D W q hq m ρ S T C hd hb hq' β s t hs ht hβ a γ
  have hB' := hB _ hb
  have hP' := hP _ hb
  have hsub' := hsub _ hb
  simp only [one_mul, zero_mul, exp_zero, mul_one, Real.rpow_one] at hB' hP' hsub'
  apply C.true_minor_power hd β (m.U d) m.height s t a γ hB' hP' (hq'.trans hsub')
  have htau := (transitionOscillation_scale m (by have := C.dHi; omega : 0<d)
    ⟨C.dLo,C.dHi⟩ β s t hs ht).2
  exact htau.trans (by linarith)

end SmoothPred.V4.Actual
end

end


section
open Finset Real
open scoped Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Count
open SmoothPred.M3 SmoothPred.M1WindowBound SmoothPred.M1Operator
open SmoothPred.M2PhysicalBridge SmoothPred.M2GramSupport SmoothPred.M2GateFibre
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K d D W q N : ℕ} [NeZero q] [NeZero N] {m : MarkBox K} {ρ : ℝ}
variable {S T : Finset (Repeat.Node (Fin K))} (C : ChartEnvelope m d D W q ρ S T)

open SmoothPred.D2 SmoothPred.V2.Intrinsic SmoothPred.M1Sharp

theorem ChartEnvelope.literal_entry {d' : ℕ} (hN : N=q*d') (hn : (4:ℝ)*m.B≤N)
    (β U V s t : ℝ) (a : ℤ) (γ : DetOneRows (ZMod q)) (w : X→X→ℂ)
    (hw : ∀ i j, w (C.windowPoint i) (C.windowPoint j)=1)
    (i j : ↥(S∪T)) :
    C.principalKernel β U V s t a γ i j =
      C.cycleMatrix N (β*(U*s)*(V*t)/((D:ℝ)*m.B)) a γ w (C.toCycle N i) (C.toCycle N j) := by
  rw [C.principal_physical_window β U V s t a γ w i j (hw i j)]
  unfold ChartEnvelope.cycleMatrix literalDetKernel baseCycle ChartEnvelope.liftedWindow
  rw [cycleRes_eq hN]
  have hh : (cycleDet Subtype.val (C.toCycle N i).1 (C.toCycle N j).1 =
      (C.toCycle N i).2.valMinAbs - (C.toCycle N j).2.valMinAbs) ↔
      markGap (C.sample i) (C.sample j) = 0 := by
    rw [← C.cyclePos_toCycle hn i,← C.cyclePos_toCycle hn j,cycleMarkGap]
    omega
  simp only [hh,cycleWeight,C.cyclePos_toCycle hn,mul_ite,mul_one,mul_zero]

theorem ChartEnvelope.minor_entry {d' : ℕ} (hN : N=q*d') (hn : (4:ℝ)*m.B≤N)
    (β U V s t : ℝ) (a : ℤ) (γ : DetOneRows (ZMod q)) (w : X→X→ℂ)
    (hw : ∀ i j, w (C.windowPoint i) (C.windowPoint j)=1)
    (P : ℝ) (i j : ↥(S∪T)) :
    C.chartMinor (majorPart q m.B P)ᶜ β U V s t a γ i j =
      exactMinor q m.B P (baseCycle Subtype.val (a:ZMod q) (scaledRootColumn γ D C.C₁)
        (scaledRootColumn γ D C.C₂) (C.liftedWindow (β*(U*s)*(V*t)/((D:ℝ)*m.B)) w))
        (fun x y => cycleDet Subtype.val x.1 y.1) (fun x => x.2.valMinAbs)
        (C.toCycle N i) (C.toCycle N j) := by
  unfold exactMinor baseCycle ChartEnvelope.liftedWindow
  rw [cycleRes_eq hN]
  have hcast (z : ↥(S∪T)) : (C.toCycle N z).2.valMinAbs=(C.sample z).2.2 :=
    congrArg (fun x => x.2.2) (C.cyclePos_toCycle hn z)
  simp only [cycleWeight,C.cyclePos_toCycle hn,hcast]
  unfold ChartEnvelope.chartMinor
  have hphase : ∀ z : ℝ, e z=SmoothPred.M1Oscillation.osc ((2*Real.pi)*z) := fun _ => rfl
  rw [hphase]
  have hww : physicalW w C.windowLinear (β*(U*s)*(V*t)/((D:ℝ)*m.B))
      (anchor C.A₁ C.A₂ (m.B:ℝ) (C.sample i)) (anchor C.A₁ C.A₂ (m.B:ℝ) (C.sample j)) =
      SmoothPred.M1Oscillation.osc ((2*Real.pi) *
        (β*(U*s)*(V*t)/((D:ℝ)*m.B)*tau ρ i.val.1*tau ρ j.val.1*
          ((((C.sample i).2.2:ℝ)/(m.B:ℝ))⁻¹-(((C.sample j).2.2:ℝ)/(m.B:ℝ))⁻¹))) := by
    change actualWeight w C.windowLinear _ (C.windowPoint i) (C.windowPoint j) = _
    unfold actualWeight
    rw [hw,one_mul,C.windowPoint_linear i,C.windowPoint_linear j]
    have hY (z : ↥(S∪T)) : (C.windowPoint z).2=((C.sample z).2.2:ℝ)/(m.B:ℝ) := rfl
    rw [hY,hY]
    congr 1
    ring
  rw [hww]
  rfl

end SmoothPred.V4.Actual
end

end


section
open Finset Real
open scoped Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Count
open SmoothPred.M3 SmoothPred.M1WindowBound SmoothPred.M1Operator
open SmoothPred.M2PhysicalBridge SmoothPred.M2GramSupport SmoothPred.M2GateFibre
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K d D W q N : ℕ} [NeZero q] [NeZero N] {m : MarkBox K} {ρ : ℝ}
variable {S T : Finset (Repeat.Node (Fin K))} (C : ChartEnvelope m d D W q ρ S T)

open SmoothPred.D2 SmoothPred.V2.Intrinsic SmoothPred.M1Sharp

def ChartEnvelope.ambientMajor (N : ℕ) [NeZero N] (τ : ℝ) (a : ℤ)
    (γ : DetOneRows (ZMod q)) (w : X → X → ℂ) :
    Matrix (↥C.geoFin × ZMod N) (↥C.geoFin × ZMod N) ℂ :=
  let P := (m.B:ℝ)^(1/300:ℝ)
  ∑ mr ∈ rationalGroups P, exactMajorGroup q m.B P
    (baseCycle Subtype.val (a:ZMod q) (scaledRootColumn γ D C.C₁)
      (scaledRootColumn γ D C.C₂) (C.liftedWindow τ w))
    (fun x y => cycleDet Subtype.val x.1 y.1) (fun x => x.2.valMinAbs) mr

set_option maxHeartbeats 1500000 in
theorem ChartEnvelope.principal_of_major {d' : ℕ} (hN : N=q*d') (hn : (4:ℝ)*m.B≤N)
    (hd : m.disjoint) (β U V s t : ℝ) (a : ℤ) (γ : DetOneRows (ZMod q)) (w : X→X→ℂ)
    (hw : ∀ i j, w (C.windowPoint i) (C.windowPoint j)=1)
    (hb : 81 ≤ (m.B:ℝ)) (hP : 2 ≤ (m.B:ℝ)^(1/300:ℝ))
    (hq : (q:ℝ) ≤ (m.B:ℝ)^(1/3600:ℝ))
    (ht : |β*(U*s)*(V*t)/((D:ℝ)*m.B)| ≤ 128*(m.B:ℝ)^(1/3600:ℝ))
    (δ : ℝ) (ha : ‖C.ambientMajor N (β*(U*s)*(V*t)/((D:ℝ)*m.B)) a γ w‖ ≤ δ)
    (x : ↥(S∪T) → ℂ) :
    energy univ (applyKernel univ (C.principalKernel β U V s t a γ) x) ≤
      (δ+Taylor.minorConstant 2000000000000*(m.B:ℝ)^(-(1/600:ℝ)))^2 * energy univ x := by
  let P := (m.B:ℝ)^(1/300:ℝ)
  let τ := β*(U*s)*(V*t)/((D:ℝ)*m.B)
  let A := C.ambientMajor N τ a γ w
  let J := A.submatrix (C.toCycle N) (C.toCycle N)
  let M := C.chartMinor (majorPart q m.B P)ᶜ β U V s t a γ
  have hj : ‖J‖ ≤ δ :=
    matrix_norm_of_energy J δ ((norm_nonneg A).trans ha)
      (matrix_to_restriction A _ (C.toCycle_injective hn hd) J (fun _ _ => rfl) δ ha)
  have hm := C.true_minor_power hd β U V s t a γ hb hP hq ht
  have hb1 : 1 ≤ (m.B:ℝ) := by linarith
  have hpq := hq.trans (rpow_le_rpow_of_exponent_le hb1 (by norm_num : (1:ℝ)/3600 ≤ 1/300))
  have hgap := actual_arc_gap hb (by exact_mod_cast NeZero.pos q : (1:ℝ) ≤ q) hpq
  dsimp only at hgap
  have hg : 2*(P/(m.B:ℝ)) < 1/((q:ℝ)*P^2) := by
    dsimp [P]
    linarith [show 0 ≤ (m.B:ℝ)^(1/300:ℝ)/m.B by positivity]
  have hh : ‖J+M‖ ≤ _ := (norm_add_le J M).trans (add_le_add hj hm)
  refine matrix_to_restriction (J+M) id Function.injective_id _ ?_ _ hh x
  intro i j
  rw [C.literal_entry hN hn β U V s t a γ w hw i j]
  unfold ChartEnvelope.cycleMatrix
  rw [literal_kernel_split q (NeZero.pos q) (m.B:ℝ) P (by linarith) (by linarith [show P=(m.B:ℝ)^(1/300:ℝ) from rfl]) hg,
    Matrix.add_apply,← C.minor_entry hN hn β U V s t a γ w hw P i j]
  rfl

end SmoothPred.V4.Actual
end

end


section
open Real Finset
open scoped BigOperators Classical
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V2.Intrinsic
open SmoothPred.V5 SmoothPred.V2.Count
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
variable {K d D W q : ℕ} [NeZero q] {m : MarkBox K} {ρ : ℝ}
variable {S T : Finset (Repeat.Node (Fin K))} (C : ChartEnvelope m d D W q ρ S T)
include C

theorem ChartEnvelope.diag_bound
    (ν : Fin K → ℝ) (hν : ∀ i, 0<ν i) (u : ↥(S∪T)) :
    ‖(normalizedTagDiag m.B ν u.val.2:ℂ)‖ ≤ sqrt (∏ i, (ν i)⁻¹) := by
  have hu := C.nodes u.val u.property
  have hB : (0:ℝ) < m.B := Nat.cast_pos.mpr (zero_lt_one.trans m.hB)
  have hl : ∀ i, 0 < u.val.2 i := fun i => (m.hp i _ (Fintype.mem_piFinset.mp hu.1 i)).pos
  have hBl : (m.B:ℝ) ≤ tagProductNat u.val.2 := Nat.cast_le.mpr (m.hA _ hu.2.1).1
  obtain ⟨h₀,h₁⟩ := normalizedTagDiag_bound hB ν hν _ hl hBl
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₀]
  exact h₁

theorem ChartEnvelope.transport_enlarged (hd : 0 < d)
    (ν : Fin K → ℝ) (hν : ∀ i, 0<ν i) (R : ℝ) (hR : (∏ i, (ν i)⁻¹) ≤ R)
    (ξ : ℕ → ℂ) (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    (H : Repeat.Node (Fin K) → Repeat.Node (Fin K) → ℂ)
    (L : ↥(S∪T) → ↥(S∪T) → ℂ)
    (heq : ∀ u v : ↥(S∪T), H u.val v.val =
      (((d:ℝ)/D:ℝ):ℂ) *
      ((normalizedTagDiag m.B ν u.val.2:ℂ)*star (ξ (tagProductNat u.val.2))) *
      ((normalizedTagDiag m.B ν v.val.2:ℂ)*ξ (tagProductNat v.val.2)) *
      L u v)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hL : ∀ x, energy univ (applyKernel univ L x) ≤ δ^2 * energy univ x)
    (x : Repeat.Node (Fin K) → ℂ) :
    energy S (applyKernel T H x) ≤ (R*δ)^2 * energy T x := by
  let H' := fun (u v : ↥(S∪T)) => H u.val v.val
  let a := fun u : ↥(S∪T) => (((d:ℝ)/D:ℝ):ℂ) *
    ((normalizedTagDiag m.B ν u.val.2:ℂ)*star (ξ (tagProductNat u.val.2)))
  let b := fun v : ↥(S∪T) => ((normalizedTagDiag m.B ν v.val.2:ℂ)*ξ (tagProductNat v.val.2))
  let M := ∏ i, (ν i)⁻¹
  have hM : 0 ≤ M := prod_nonneg fun i _ => inv_nonneg.mpr (hν i).le
  have hdD : ‖(((d:ℝ)/D:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (div_le_one (Nat.cast_pos.mpr (hd.trans_le C.dLo))).mpr (Nat.cast_le.mpr C.dLo)
  have ha : ∀ u ∈ univ, ‖a u‖ ≤ sqrt M := by
    intro u _
    unfold a
    rw [norm_mul,norm_mul,norm_star]
    exact (mul_le_of_le_one_left (by positivity) hdD).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hξ _)).trans (C.diag_bound ν hν u))
  have hb : ∀ u ∈ univ, ‖b u‖ ≤ sqrt M := by
    intro u _
    unfold b
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hξ _)).trans (C.diag_bound ν hν u)
  apply union_transport (Finset.subset_union_left : S ⊆ S ∪ T) Finset.subset_union_right
    H' H (R*δ) (fun _ _ => rfl) _ x
  intro y
  have hh := diagonal_transport univ univ L H' a b (sqrt M) (sqrt M) δ ha hb
    (fun u _ v _ => heq u v) hL y
  rw [Real.mul_self_sqrt hM] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg hM hδ) (mul_le_mul_of_nonneg_right hR hδ) 2)
    (sum_nonneg fun _ _ => sq_nonneg _))

theorem ChartEnvelope.transport_principal (hd : 0 < d)
    (ν : Fin K → ℝ) (hν : ∀ i, 0<ν i) (R : ℝ) (hR : (∏ i, (ν i)⁻¹) ≤ R)
    (β U V s t : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (hξ : ∀ i, ‖ξ i‖ ≤ 1) (γ : DetOneRows (ZMod q))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hL : ∀ x, energy univ (applyKernel univ (C.principalKernel β U V s t a γ) x) ≤
      δ^2 * energy univ x)
    (x : Repeat.Node (Fin K) → ℂ) :
    energy S (applyKernel T
      (enlargedNumerical D ν (principalRawPhase D d m.B β U V s t ρ a ξ γ)) x) ≤
      (R*δ)^2 * energy T x :=
  C.transport_enlarged hd ν hν R hR ξ hξ _ _
    (C.principalNumerical_factor hd ν hν β U V s t a ξ γ) δ hδ hL x

end SmoothPred.V4.Actual
end

end


section
open Finset Set
open scoped BigOperators Classical
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.V5
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K : ℕ}

theorem eligibleGate_symm (D : ℕ) (u v : (Repeat.Node (Fin K))) : eligibleGate D u v ↔ eligibleGate D v u := by
  unfold eligibleGate crossV
  constructor <;> intro h <;> linear_combination -h

theorem all_tag_mass (s : Fin K → Finset ℕ) (μ : Fin K → ℕ → ℝ)
    (hn : ∀ i, ∑ p∈s i, μ i p=1) :
    ∑ a ∈ Fintype.piFinset s, D1.listWeight μ a=1 := by
  unfold D1.listWeight
  rw [←Finset.prod_univ_sum]
  simp [hn]

theorem enlargedNumerical_row (m : MarkBox K) (D : ℕ) (ρ : ℝ)
    (ν : Fin K → ℝ) (hν : ∀ i, 0<ν i)
    (hNorm : ∀ i, ∑ p∈m.s i, Repeat.atoms m.s ν i p=1)
    (U : Finset (Repeat.Node (Fin K))) (u : (Repeat.Node (Fin K))) (w : Point) (hw : V5.det u.1 w=1)
    (hτ : (1/16:ℝ) ≤ rootCoord 1 ρ u.1)
    (hNode : ∀ j∈U, 1/16 ≤ rootCoord 1 ρ j.1 ∧ rootCoord 1 ρ j.1≤16 ∧
      j.2∈Fintype.piFinset m.s ∧ ∀ i, 0<j.2 i)
    (g : (Repeat.Node (Fin K)) → (Repeat.Node (Fin K)) → ℂ) {η : ℝ} (hη : 0≤η)
    (hg : ∀ j∈U, eligibleGate D u j → ‖g u j‖≤η) :
    ∑ j∈U, ‖enlargedNumerical D ν g u j‖*Repeat.weight 1 j ≤
      (257*η)*Repeat.weight 1 u := by
  let T := U.filter (eligibleGate D u)
  let μ := Repeat.atoms m.s ν
  have hμ (i : Fin K) (p : ℕ) : 0≤μ i p := by
    unfold μ Repeat.atoms
    split
    · exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (hν i).le)
    · exact le_rfl
  have hwu : 0<Repeat.weight 1 u := by simp [Repeat.weight,Repeat.tagRoot_pos]
  apply (div_le_iff₀ hwu).mp
  have hsum : (∑ j∈U, ‖enlargedNumerical D ν g u j‖*Repeat.weight 1 j) =
      ∑ j∈T, ‖Repeat.numerical ν g u j‖*Repeat.weight 1 j := by
    unfold T
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro j hj
    by_cases h : eligibleGate D u j <;> simp only [enlargedNumerical,h,ite_true,ite_false,norm_zero,zero_mul]
  rw [hsum,div_eq_mul_inv,sum_mul]
  have hb : ∑ j∈T, η*D1.listWeight μ j.2 ≤ 257*η := by
    have hf (b : Fin K → ℕ) (hb : b∈Fintype.piFinset m.s) :
        ((T.filter fun j => j.2=b).card)≤257 := by
      let S := T.filter (fun j => j.2=b)
      have hgeo (j : (Repeat.Node (Fin K))) (hj : j∈S) :
        V5.det u.1 j.1 = (D:ℤ)*(Repeat.tagProduct u.2-Repeat.tagProduct b) ∧
          1/16 ≤ rootCoord 1 ρ j.1 ∧ rootCoord 1 ρ j.1≤16 := by
        obtain ⟨hj',r'⟩ := mem_filter.mp hj
        obtain ⟨hj'',g'⟩ := mem_filter.mp hj'
        refine ⟨?_,(hNode j hj'').1,(hNode j hj'').2.1⟩
        simpa only [V5.det,eligibleGate,crossV,mul_comm,r'] using g'
      have hh := Repeat.fibre257 S u.1 w ((D:ℤ)*(Repeat.tagProduct u.2-Repeat.tagProduct b))
        1 ρ b hw hτ hgeo
      simpa only [S,filter_filter,and_self] using hh
    calc
      _ ≤ ((257:ℝ)*η)* ∑ b ∈ Fintype.piFinset m.s, D1.listWeight μ b :=
        fiber_budget T (Fintype.piFinset m.s) Prod.snd (D1.listWeight μ)
          (fun j => η*D1.listWeight μ j.2) η 257 hη
          (fun _ _ => prod_nonneg (fun i _ => hμ i _))
          (fun j hj => (hNode j (mem_filter.mp hj).1).2.2.1)
          hf (fun _ _ => le_rfl)
      _ = _ := by rw [all_tag_mass m.s μ hNorm,mul_one]
  apply le_trans _ hb
  apply sum_le_sum
  intro j hj
  obtain ⟨hUj,he⟩ := mem_filter.mp hj
  have h := hNode j hUj
  exact (by simpa only [div_eq_mul_inv] using Repeat.ratio_le m.s ν g 1 (by norm_num) hν u j h.2.2.1 h.2.2.2 :
    (‖Repeat.numerical ν g u j‖*Repeat.weight 1 j)*(Repeat.weight 1 u)⁻¹ ≤
      ‖g u j‖*D1.listWeight μ j.2).trans
    (mul_le_mul_of_nonneg_right (hg j hUj he) (prod_nonneg fun i _ => hμ i _))

theorem enlargedNumerical_schur (m : MarkBox K) (D : ℕ) (ρ : ℝ)
    (ν : Fin K → ℝ) (hν : ∀ i, 0<ν i)
    (hNorm : ∀ i, ∑ p∈m.s i, Repeat.atoms m.s ν i p=1)
    (S T : Finset (Repeat.Node (Fin K)))
    (hNode : ∀ u∈S∪T, (∃ w,V5.det u.1 w=1) ∧
      1/16 ≤ rootCoord 1 ρ u.1 ∧ rootCoord 1 ρ u.1≤16 ∧
      u.2∈Fintype.piFinset m.s ∧ ∀ i, 0<u.2 i)
    (g : (Repeat.Node (Fin K)) → (Repeat.Node (Fin K)) → ℂ) {η : ℝ} (hη : 0≤η)
    (hg : ∀ u∈S,∀ v∈T, eligibleGate D u v → ‖g u v‖≤η) (f : (Repeat.Node (Fin K)) → ℂ) :
    Real.sqrt (V5.energy S (V5.applyKernel T (enlargedNumerical D ν g) f)) ≤
      (257*η)*Real.sqrt (V5.energy T f) := by
  have hn : 0≤257*η := by positivity
  have hwt (u : (Repeat.Node (Fin K))) : 0 < Repeat.weight 1 u := by simp [Repeat.weight,Repeat.tagRoot_pos]
  have H := V5.weighted_schur_norm S T (enlargedNumerical D ν g)
    (Repeat.weight 1) (Repeat.weight 1) (257*η) (257*η) hn hn
    (fun u _ => hwt u) (fun u _ => hwt u)
    (fun u hu => by
      obtain ⟨⟨w,hw⟩,hτ,_,_,_⟩ := hNode u (mem_union_left _ hu)
      exact enlargedNumerical_row m D ρ ν hν hNorm T u w hw hτ
        (fun v hv => (hNode v (mem_union_right _ hv)).2) g hη (hg u hu))
    (fun v hv => by
      obtain ⟨⟨w,hw⟩,hτ,_,_,_⟩ := hNode v (mem_union_right _ hv)
      let g' (u v : (Repeat.Node (Fin K))) := g v u
      have hy := enlargedNumerical_row m D ρ ν hν hNorm S v w hw hτ
        (fun u hu => (hNode u (mem_union_left _ hu)).2) g' hη
        (fun u hu he => hg u hu v hv ((eligibleGate_symm D u v).mpr he))
      refine le_trans (le_of_eq ?_) hy
      apply sum_congr rfl
      intro u _
      by_cases he : eligibleGate D u v
      · have he' := (eligibleGate_symm D u v).mp he
        simp only [enlargedNumerical,he,he',ite_true,Repeat.numerical,g',mul_comm (Repeat.tagRoot u.2)]
      · have he' : ¬eligibleGate D v u := fun e => he ((eligibleGate_symm D u v).mpr e)
        simp only [enlargedNumerical,he,he',ite_false,norm_zero,zero_mul]) f
  rw [←pow_two,Real.sqrt_sq hn] at H
  exact H

end SmoothPred.V4.Actual
end

end


section
open Real Finset Set
open scoped BigOperators Classical
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V2.Intrinsic
open SmoothPred.V5 SmoothPred.V2.Count SmoothPred.V2.PhaseBV
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K d D q n : ℕ} [NeZero q] {m : MarkBox K}

theorem enlargedNumerical_sub (D : ℕ) (ν : Fin K → ℝ) (g h : (Repeat.Node (Fin K)) → (Repeat.Node (Fin K)) → ℂ)
    (u v : (Repeat.Node (Fin K))) :
    enlargedNumerical D ν g u v - enlargedNumerical D ν h u v =
      enlargedNumerical D ν (fun x y => g x y-h x y) u v := by
  unfold enlargedNumerical Repeat.numerical
  split <;> simp [smul_sub]

theorem chart_phase_perturbation {ρ : ℝ} {S T : Finset (Repeat.Node (Fin K))}
    (C : ChartEnvelope m d D (coordRadius n (m.H d)) q ρ S T) (hd : 0<d) (hn : 1≤n)
    (ν : Fin K → ℝ) (hν : ∀ i, 0<ν i)
    (hNorm : ∀ i, ∑ p∈m.s i, Repeat.atoms m.s ν i p=1)
    (β s t : ℝ) (hs : s∈Icc (1:ℝ) 16)
    (a : ℤ) (ξ : ℕ → ℂ) (hξ : ∀ n, ‖ξ n‖≤1) (γ : (DetOneRows (ZMod q)))
    (hPrim : ∀ u∈S∪T, IsCoprime u.1.1 u.1.2)
    (f : (Repeat.Node (Fin K)) → ℂ) :
    let g := transitionRawPhase D d β (m.U d:ℝ) m.height s t ρ a ξ γ
    let h := principalRawPhase D d (m.B:ℝ) β (m.U d:ℝ) m.height s t ρ a ξ γ
    Real.sqrt (V5.energy S (fun u =>
      V5.applyKernel T (enlargedNumerical D ν g) f u -
      V5.applyKernel T (enlargedNumerical D ν h) f u)) ≤
      (257*((2*Real.pi)*17472*|β| *(n:ℝ)))*Real.sqrt (V5.energy T f) := by
  dsimp only
  let g := transitionRawPhase (K:=K) D d β (m.U d:ℝ) m.height s t ρ a ξ γ
  let h := principalRawPhase (K:=K) D d (m.B:ℝ) β (m.U d:ℝ) m.height s t ρ a ξ γ
  have hNode : ∀ u∈S∪T, (∃ w,V5.det u.1 w=1) ∧
      1/16 ≤ rootCoord 1 ρ u.1 ∧ rootCoord 1 ρ u.1≤16 ∧
      u.2∈Fintype.piFinset m.s ∧ ∀ i, 0<u.2 i := by
    intro u hu
    let w := smallCompanion u.1
    have hw : unitRow u.1 w := (smallCompanion_spec (hPrim u hu)).1
    have hwd : V5.det u.1 w=1 := by simpa only [V5.det,unitRow,mul_comm] using hw
    have hνu := (C.nodes u hu).1
    have hlo := (C.nodes u hu).2.2.1.1
    have hhi := (C.nodes u hu).2.2.1.2
    refine ⟨⟨w,hwd⟩,by rw [coord_tau]; exact hlo,by rw [coord_tau]; exact hhi,hνu,?_⟩
    intro i
    exact (m.hp i _ (Fintype.mem_piFinset.mp hνu i)).pos
  have hEq (u : (Repeat.Node (Fin K))) : V5.applyKernel T (enlargedNumerical D ν g) f u -
      V5.applyKernel T (enlargedNumerical D ν h) f u =
      V5.applyKernel T (enlargedNumerical D ν (fun x y => g x y-h x y)) f u := by
    simp only [V5.applyKernel,←Finset.sum_sub_distrib,←sub_mul,enlargedNumerical_sub]
  change Real.sqrt (V5.energy S (fun u =>
    V5.applyKernel T (enlargedNumerical D ν g) f u -
      V5.applyKernel T (enlargedNumerical D ν h) f u)) ≤
    257*((2*Real.pi)*17472*|β| *(n:ℝ))*Real.sqrt (V5.energy T f)
  simp_rw [hEq]
  exact enlargedNumerical_schur m D ρ ν hν hNorm S T hNode _ (by positivity)
    (fun u hu v hv _ => chart_phase_error C hd hn β s t hs a ξ hξ γ u v
      (mem_union_left _ hu) (mem_union_right _ hv)) f

end SmoothPred.V4.Actual
end

end


section
open Finset Set
open scoped BigOperators Classical
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.V5
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K : ℕ}

theorem enlargedNumerical_row_linear (m : MarkBox K) (D : ℕ) (l₁ l₂ : ℝ)
    (ν : Fin K → ℝ) (hν : ∀ i, 0<ν i)
    (hNorm : ∀ i, ∑ p∈m.s i, Repeat.atoms m.s ν i p=1)
    (U : Finset (Repeat.Node (Fin K))) (u : (Repeat.Node (Fin K))) (w : Point) (hw : V5.det u.1 w=1)
    (hτ : (1/16:ℝ) ≤ rootCoord l₁ l₂ u.1)
    (hNode : ∀ j∈U, 1/16 ≤ rootCoord l₁ l₂ j.1 ∧ rootCoord l₁ l₂ j.1≤16 ∧
      j.2∈Fintype.piFinset m.s ∧ ∀ i, 0<j.2 i)
    (g : (Repeat.Node (Fin K)) → (Repeat.Node (Fin K)) → ℂ) {η : ℝ} (hη : 0≤η)
    (hg : ∀ j∈U, eligibleGate D u j → ‖g u j‖≤η) :
    ∑ j∈U, ‖enlargedNumerical D ν g u j‖*Repeat.weight 1 j ≤
      (257*η)*Repeat.weight 1 u := by
  let T := U.filter (eligibleGate D u)
  let μ := Repeat.atoms m.s ν
  have hμ (i : Fin K) (p : ℕ) : 0≤μ i p := by
    unfold μ Repeat.atoms
    split
    · exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (hν i).le)
    · exact le_rfl
  have hwu : 0<Repeat.weight 1 u := by simp [Repeat.weight,Repeat.tagRoot_pos]
  apply (div_le_iff₀ hwu).mp
  have hsum : (∑ j∈U, ‖enlargedNumerical D ν g u j‖*Repeat.weight 1 j) =
      ∑ j∈T, ‖Repeat.numerical ν g u j‖*Repeat.weight 1 j := by
    unfold T
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro j hj
    by_cases h : eligibleGate D u j <;> simp only [enlargedNumerical,h,ite_true,ite_false,norm_zero,zero_mul]
  rw [hsum,div_eq_mul_inv,sum_mul]
  have hb : ∑ j∈T, η*D1.listWeight μ j.2 ≤ 257*η := by
    have hf (b : Fin K → ℕ) (hb : b∈Fintype.piFinset m.s) :
        ((T.filter fun j => j.2=b).card)≤257 := by
      let S := T.filter (fun j => j.2=b)
      have hgeo (j : (Repeat.Node (Fin K))) (hj : j∈S) :
        V5.det u.1 j.1 = (D:ℤ)*(Repeat.tagProduct u.2-Repeat.tagProduct b) ∧
          1/16 ≤ rootCoord l₁ l₂ j.1 ∧ rootCoord l₁ l₂ j.1≤16 := by
        obtain ⟨hj',r'⟩ := mem_filter.mp hj
        obtain ⟨hj'',g'⟩ := mem_filter.mp hj'
        refine ⟨?_,(hNode j hj'').1,(hNode j hj'').2.1⟩
        simpa only [V5.det,eligibleGate,crossV,mul_comm,r'] using g'
      have hh := Repeat.fibre257 S u.1 w ((D:ℤ)*(Repeat.tagProduct u.2-Repeat.tagProduct b))
        l₁ l₂ b hw hτ hgeo
      simpa only [S,filter_filter,and_self] using hh
    calc
      _ ≤ ((257:ℝ)*η)* ∑ b ∈ Fintype.piFinset m.s, D1.listWeight μ b :=
        fiber_budget T (Fintype.piFinset m.s) Prod.snd (D1.listWeight μ)
          (fun j => η*D1.listWeight μ j.2) η 257 hη
          (fun _ _ => prod_nonneg (fun i _ => hμ i _))
          (fun j hj => (hNode j (mem_filter.mp hj).1).2.2.1)
          hf (fun _ _ => le_rfl)
      _ = _ := by rw [all_tag_mass m.s μ hNorm,mul_one]
  apply le_trans _ hb
  apply sum_le_sum
  intro j hj
  obtain ⟨hUj,he⟩ := mem_filter.mp hj
  have h := hNode j hUj
  exact (by simpa only [div_eq_mul_inv] using Repeat.ratio_le m.s ν g 1 (by norm_num) hν u j h.2.2.1 h.2.2.2 :
    (‖Repeat.numerical ν g u j‖*Repeat.weight 1 j)*(Repeat.weight 1 u)⁻¹ ≤
      ‖g u j‖*D1.listWeight μ j.2).trans
    (mul_le_mul_of_nonneg_right (hg j hUj he) (prod_nonneg fun i _ => hμ i _))

theorem enlargedNumerical_schur_linear (m : MarkBox K) (D : ℕ) (l₁ l₂ : ℝ)
    (ν : Fin K → ℝ) (hν : ∀ i, 0<ν i)
    (hNorm : ∀ i, ∑ p∈m.s i, Repeat.atoms m.s ν i p=1)
    (S T : Finset (Repeat.Node (Fin K)))
    (hNode : ∀ u∈S∪T, (∃ w,V5.det u.1 w=1) ∧
      1/16 ≤ rootCoord l₁ l₂ u.1 ∧ rootCoord l₁ l₂ u.1≤16 ∧
      u.2∈Fintype.piFinset m.s ∧ ∀ i, 0<u.2 i)
    (g : (Repeat.Node (Fin K)) → (Repeat.Node (Fin K)) → ℂ) {η : ℝ} (hη : 0≤η)
    (hg : ∀ u∈S,∀ v∈T, eligibleGate D u v → ‖g u v‖≤η) (f : (Repeat.Node (Fin K)) → ℂ) :
    Real.sqrt (V5.energy S (V5.applyKernel T (enlargedNumerical D ν g) f)) ≤
      (257*η)*Real.sqrt (V5.energy T f) := by
  have hn : 0≤257*η := by positivity
  have hwt (u : (Repeat.Node (Fin K))) : 0 < Repeat.weight 1 u := by simp [Repeat.weight,Repeat.tagRoot_pos]
  have H := V5.weighted_schur_norm S T (enlargedNumerical D ν g)
    (Repeat.weight 1) (Repeat.weight 1) (257*η) (257*η) hn hn
    (fun u _ => hwt u) (fun u _ => hwt u)
    (fun u hu => by
      obtain ⟨⟨w,hw⟩,hτ,_,_,_⟩ := hNode u (mem_union_left _ hu)
      exact enlargedNumerical_row_linear m D l₁ l₂ ν hν hNorm T u w hw hτ
        (fun v hv => (hNode v (mem_union_right _ hv)).2) g hη (hg u hu))
    (fun v hv => by
      obtain ⟨⟨w,hw⟩,hτ,_,_,_⟩ := hNode v (mem_union_right _ hv)
      let g' (u v : (Repeat.Node (Fin K))) := g v u
      have hy := enlargedNumerical_row_linear m D l₁ l₂ ν hν hNorm S v w hw hτ
        (fun u hu => (hNode u (mem_union_left _ hu)).2) g' hη
        (fun u hu he => hg u hu v hv ((eligibleGate_symm D u v).mpr he))
      refine le_trans (le_of_eq ?_) hy
      apply sum_congr rfl
      intro u _
      by_cases he : eligibleGate D u v
      · have he' := (eligibleGate_symm D u v).mp he
        simp only [enlargedNumerical,he,he',ite_true,Repeat.numerical,g',mul_comm (Repeat.tagRoot u.2)]
      · have he' : ¬eligibleGate D v u := fun e => he ((eligibleGate_symm D u v).mpr e)
        simp only [enlargedNumerical,he,he',ite_false,norm_zero,zero_mul]) f
  rw [←pow_two,Real.sqrt_sq hn] at H
  exact H


end SmoothPred.V4.Actual
end

end


section
open Finset Set Real
open scoped BigOperators Classical
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V2.Intrinsic
open SmoothPred.V5 SmoothPred.V2.Count SmoothPred.V2.PhaseBV
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K d D q W : ℕ} [NeZero q] {m : MarkBox K}

set_option maxHeartbeats 1900000 in
theorem ChartEnvelope.schur_reduced {ρ : ℝ} {S T : Finset (Repeat.Node (Fin K))}
    (C : ChartEnvelope m d D W q ρ S T) (hd : 0<d)
    (ν : Fin K → ℝ) (hν : ∀ i, 0<ν i)
    (hNorm : ∀ i, ∑ p∈m.s i, Repeat.atoms m.s ν i p=1)
    (g : (Repeat.Node (Fin K)) → (Repeat.Node (Fin K)) → ℂ) {η : ℝ} (hη : 0≤η)
    (hg : ∀ u∈S,∀ v∈T, eligibleGate D u v → ‖g u v‖≤η) (f : (Repeat.Node (Fin K)) → ℂ) :
    Real.sqrt (V5.energy S (V5.applyKernel T (enlargedNumerical D ν g) f)) ≤
      (257*η)*Real.sqrt (V5.energy T f) := by
  let r (u : (Repeat.Node (Fin K))) : (Repeat.Node (Fin K)) := (if h : u∈S∪T then C.coord ⟨u,h⟩ else u.1,u.2)
  have hre (u : (Repeat.Node (Fin K))) (hu : u∈S∪T) : r u=(C.coord ⟨u,hu⟩,u.2) := by exact Prod.ext (dite_eq_left hu) rfl
  have hr : Set.InjOn r (↑(S∪T)) := by
    intro u hu v hv e
    have eh := congrArg Prod.fst ((hre u hu).symm.trans (e.trans (hre v hv)))
    have et := congrArg Prod.snd ((hre u hu).symm.trans (e.trans (hre v hv)))
    have hs : u.1=v.1 := calc
      _ = place C.C₁ C.C₂ (C.coord ⟨u,hu⟩) := C.coord_placed ⟨u,hu⟩
      _ = place C.C₁ C.C₂ (C.coord ⟨v,hv⟩) := congrArg (place C.C₁ C.C₂) eh
      _ = _ := (C.coord_placed ⟨v,hv⟩).symm
    exact Prod.ext hs et
  have hgates (u : (Repeat.Node (Fin K))) (hu : u∈S∪T) (v : (Repeat.Node (Fin K))) (hv : v∈S∪T) :
      eligibleGate D u v ↔ eligibleGate 1 (r u) (r v) := by
    rw [hre u hu,hre v hv]
    exact (C.det_gate hd ⟨u,hu⟩ ⟨v,hv⟩).trans (by
      unfold eligibleGate crossV SmoothPred.M2DetBridge.det ChartEnvelope.sample
      simp only [one_mul,Nat.cast_one,tagProductNat,Repeat.tagProduct,Nat.cast_prod])
  have hRS : Set.InjOn r ↑S := fun u hu v hv e => hr (Finset.mem_union_left _ hu) (Finset.mem_union_left _ hv) e
  have hRT : Set.InjOn r ↑T := fun u hu v hv e => hr (Finset.mem_union_right _ hu) (Finset.mem_union_right _ hv) e
  let back (z : (Repeat.Node (Fin K))) : (Repeat.Node (Fin K)) := if H : ∃ u∈S∪T, r u=z then H.choose else z
  have hBack (u : (Repeat.Node (Fin K))) (hu : u∈S∪T) : back (r u)=u := by
    unfold back
    have H : ∃ v∈S∪T, r v=r u := ⟨u,hu,rfl⟩
    rw [dite_eq_left H]
    exact hr H.choose_spec.1 hu H.choose_spec.2
  let g' (u v : (Repeat.Node (Fin K))) := g (back u) (back v)
  have hEntry (u : (Repeat.Node (Fin K))) (hu : u∈S) (v : (Repeat.Node (Fin K))) (hv : v∈T) :
      enlargedNumerical D ν g u v=enlargedNumerical 1 ν g' (r u) (r v) := by
    have hu' := Finset.mem_union_left T hu
    have hv' := Finset.mem_union_right S hv
    have hg' := hgates u hu' v hv'
    have hp (w : (Repeat.Node (Fin K))) (hw : w∈S∪T) : (r w).2=w.2 := rfl
    simp only [enlargedNumerical,hg',Repeat.numerical,g',hBack u hu',hBack v hv',hp u hu',hp v hv']
  rw [energy_image_rect S T r r hRS hRT _ _ hEntry f,←energy_image_input T r hRT f]
  let l₁ := C.linear.choose / C.A₁
  let l₂ := C.linear.choose_spec.choose / C.A₂
  have hNode (z : (Repeat.Node (Fin K))) (hz : z∈S.image r ∪ T.image r) :
      (∃ w, V5.det z.1 w=1) ∧
      1/16 ≤ rootCoord l₁ l₂ z.1 ∧ rootCoord l₁ l₂ z.1≤16 ∧
      z.2∈Fintype.piFinset m.s ∧ ∀ i, 0<z.2 i := by
    rw [←Finset.image_union] at hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    rw [hre u hu]
    let w := smallCompanion (C.coord ⟨u,hu⟩)
    have hCopr : IsCoprime (C.coord ⟨u,hu⟩).1 (C.coord ⟨u,hu⟩).2 :=
      (C.nodes u hu).2.2.2.choose_spec.2.1
    have hw : unitRow (C.coord ⟨u,hu⟩) w := (smallCompanion_spec hCopr).1
    have hwd : V5.det (C.coord ⟨u,hu⟩) w=1 := by simpa only [V5.det,unitRow,mul_comm] using hw
    have hTau : rootCoord l₁ l₂ (C.coord ⟨u,hu⟩)=tau ρ u.1 := by
      rw [C.linearAt_placed ⟨u,hu⟩]
      unfold rootCoord ChartEnvelope.linearAt ChartEnvelope.sample l₁ l₂
      ring
    have ht := (C.nodes u hu).2.2.1
    have hνu := (C.nodes u hu).1
    exact ⟨⟨w,hwd⟩,by rw [hTau]; exact ht.1,by rw [hTau]; exact ht.2,hνu,
      fun i => (m.hp i _ (Fintype.mem_piFinset.mp hνu i)).pos⟩
  exact enlargedNumerical_schur_linear m 1 l₁ l₂ ν hν hNorm
    (S.image r) (T.image r) hNode g' hη
    (fun u Hleft v Hright he => by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp Hleft
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp Hright
      unfold g'
      rw [hBack u (Finset.mem_union_left _ hu),hBack v (Finset.mem_union_right _ hv)]
      exact hg u hu v hv ((hgates u (Finset.mem_union_left _ hu) v (Finset.mem_union_right _ hv)).mpr he))
    (onImage T r f)

theorem chart_phase_perturbation_reduced {ρ L : ℝ} {S T : Finset (Repeat.Node (Fin K))}
    (C : ChartEnvelope m d D (coordRadius (d6PathLength 1 L) (m.H d)) q ρ S T) (hd : 0<d)
    (hn : 1≤d6PathLength 1 L)
    (ν : Fin K → ℝ) (hν : ∀ i, 0<ν i)
    (hNorm : ∀ i, ∑ p∈m.s i, Repeat.atoms m.s ν i p=1)
    (β s t : ℝ) (hs : s∈Icc (1:ℝ) 16)
    (a : ℤ) (ξ : ℕ → ℂ) (hξ : ∀ n, ‖ξ n‖≤1) (γ : (DetOneRows (ZMod q)))
    (f : (Repeat.Node (Fin K)) → ℂ) :
    let g := transitionRawPhase D d β (m.U d:ℝ) m.height s t ρ a ξ γ
    let h := principalRawPhase D d (m.B:ℝ) β (m.U d:ℝ) m.height s t ρ a ξ γ
    Real.sqrt (V5.energy S (fun u =>
      V5.applyKernel T (enlargedNumerical D ν g) f u -
      V5.applyKernel T (enlargedNumerical D ν h) f u)) ≤
      (257*((2*Real.pi)*17472*|β| *(d6PathLength 1 L:ℝ)))*Real.sqrt (V5.energy T f) := by
  dsimp only
  let g := transitionRawPhase (K:=K) D d β (m.U d:ℝ) m.height s t ρ a ξ γ
  let h := principalRawPhase (K:=K) D d (m.B:ℝ) β (m.U d:ℝ) m.height s t ρ a ξ γ
  have hEq (u : (Repeat.Node (Fin K))) : V5.applyKernel T (enlargedNumerical D ν g) f u -
      V5.applyKernel T (enlargedNumerical D ν h) f u =
      V5.applyKernel T (enlargedNumerical D ν (fun x y => g x y-h x y)) f u := by
    simp only [V5.applyKernel,←Finset.sum_sub_distrib,←sub_mul,enlargedNumerical_sub]
  change Real.sqrt (V5.energy S (fun u =>
    V5.applyKernel T (enlargedNumerical D ν g) f u -
      V5.applyKernel T (enlargedNumerical D ν h) f u)) ≤ _
  simp_rw [hEq]
  exact C.schur_reduced hd ν hν hNorm _ (by positivity)
    (fun u hu v hv _ => chart_phase_error C hd hn β s t hs a ξ hξ γ u v
      (Finset.mem_union_left _ hu) (Finset.mem_union_right _ hv)) f

end SmoothPred.V4.Actual
end

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox.VZone
open Finset Real Filter SmoothPred.D6 SmoothPred.D2 SmoothPred.D5
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : MarkBox K}


theorem eventually_mark_log (R : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {K d : ℕ} (m : MarkBox K), Geometry m L R d →
      log (m.B:ℝ) ≤ L ∧
      1+log (2+(m.B:ℝ)^(1/300:ℝ)) ≤ 4*L := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    shrink_power (C := R) (by norm_num : (21:ℝ)/100 < 1) (by norm_num : (0:ℝ)<1)]
    with L hL hs
  intro K d m hgeom
  have hb1 : (1:ℝ) ≤ m.B := by exact_mod_cast (le_of_lt m.hB)
  have hb0 := zero_lt_one.trans_le hb1
  have hd := hgeom.pos
  have hb : (m.B:ℝ) ≤ m.H d := by
    exact_mod_cast (show m.B ≤ m.H d by
      unfold MarkBox.H
      simpa using Nat.mul_le_mul_right m.B (show 1 ≤ 2*d by omega))
  have hlog : log (m.B:ℝ) ≤ L := by
    rw [rpow_one,one_mul] at hs
    exact (Real.log_le_iff_le_exp hb0).mpr (hb.trans (hgeom.step.trans (exp_le_exp.mpr hs)))
  refine ⟨hlog, ?_⟩
  have hp : (m.B:ℝ)^(1/300:ℝ) ≤ m.B := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hb1
      (by norm_num : (1:ℝ)/300 ≤ 1)
  have hlog' := Real.log_le_log (by positivity : (0:ℝ)<2+(m.B:ℝ)^(1/300:ℝ))
    (show 2+(m.B:ℝ)^(1/300:ℝ) ≤ 3*m.B by linarith)
  rw [Real.log_mul (by norm_num) hb0.ne'] at hlog'
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

theorem eventually_geometry_budget {e f g C E A : ℝ} (he : 0 < e) (hf : 0 < f)
    (hg : 0 < g) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hA : (E+2)/min e f ≤ A) (R : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {K d : ℕ} (m : MarkBox K) (q : ℕ) (β τ : ℝ),
      Geometry m L R d → 0 < q → |β| *(m.M:ℝ)*m.N/12 ≤ |τ| →
      L^A < max (q:ℝ) (|β| *(m.M:ℝ)*m.N) →
      C*((q:ℝ)^(-e)*(1+|τ|)^(-f)+(m.B:ℝ)^(-g))*(1+log (m.B:ℝ)) ≤ L^(-E) ∧
      C*((q:ℝ)^(-e)*(1+|τ|)^(-f)+(m.B:ℝ)^(-g))*
        (1+log (2+(m.B:ℝ)^(1/300:ℝ))) ≤ L^(-E) := by
  filter_upwards [eventually_m3_budget he hf hg (by norm_num : (0:ℝ)<1/2) hC hE hA,
    eventually_mark_log R,eventually_ge_atTop (1:ℝ)] with L hc hl hL
  intro K d m q β τ hgeom hq ht hminor
  obtain ⟨hlog,hlog'⟩ := hl m hgeom
  have h := fun ν => hc q _ τ _ ν (by exact_mod_cast hq) ht hminor hgeom.lower
  exact ⟨h _ (by linarith),h _ hlog'⟩


end
end SmoothPred.TransitionMarkFibre.MarkBox.VZone

end


section
open Finset Real Filter
open scoped BigOperators Classical Topology
noncomputable section
namespace SmoothPred.TransitionMarkFibre.MarkBox.VZone
open SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V5
open SmoothPred.V2.Intrinsic SmoothPred.V2.PhaseBV SmoothPred.V2.Count
open SmoothPred.V4 SmoothPred.V4.Actual
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

def PrincipalEstimate (K : ℕ) (C v A E : ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P q : ℕ) [NeZero q]
      (a : ℤ) (β : ℝ)
      (μ : Fin K → ℕ → ℝ) (ν : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
    m.BandData 1 L C v P μ ν Z Δ ε → Geometry m L C d → SpacingData 1 L Z Δ ε →
    Int.gcd a (q:ℤ)=1 → (q:ℝ) ≤ exp (L^(1/20:ℝ)) →
    |β| * (m.M:ℝ)*m.N ≤ 16*exp (L^(1/20:ℝ)) →
    L^A < max (q:ℝ) (|β| * (m.M:ℝ)*m.N) →
    ∀ s ∈ Set.Icc (1:ℝ) 16, ∀ t ∈ Set.Icc (1:ℝ) 2, ∀ ρ ∈ Set.Icc (0:ℝ) 1,
      ∀ γ : DetOneRows (ZMod q), ∀ D (S T : Finset (Repeat.Node (Fin K))),
        ∀ H : ChartEnvelope m d D (coordRadius (d6PathLength 1 L) (m.H d)) q ρ S T,
        ∀ f : ↥(S∪T)→ℂ,
        V5.energy univ (V5.applyKernel univ
          (H.principalKernel β (m.U d:ℝ) m.height s t a γ) f) ≤
          (L^(-E))^2 * V5.energy univ f

theorem energy_main_error {I J : Type*} (S : Finset I) (T : Finset J)
    (x y : I → ℂ) (f : J → ℂ) {R C δ ε : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ δ)
    (hcap : C*δ+ε ≤ R) (hy : energy S y ≤ (C*δ)^2*energy T f)
    (he : sqrt (energy S (fun i => x i - y i)) ≤ ε*sqrt (energy T f)) :
    energy S x ≤ R^2*energy T f := by
  have hx : 0 ≤ energy S x := sum_nonneg fun _ _ => sq_nonneg _
  have hf : 0 ≤ energy T f := sum_nonneg fun _ _ => sq_nonneg _
  have h := sqrt_energy_stability S x y
  have heq : energy S (fun i => y i - x i) = energy S (fun i => x i - y i) := by
    apply sum_congr rfl
    intro i _
    rw [norm_sub_rev]
  rw [heq] at h
  have hy' := Real.sqrt_le_sqrt hy
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0 ≤ C*δ)] at hy'
  have h' := h.trans (add_le_add hy' he)
  rw [← add_mul] at h'
  have hh := pow_le_pow_left₀ (sqrt_nonneg _) (h'.trans
    (mul_le_mul_of_nonneg_right hcap (sqrt_nonneg _))) 2
  rwa [Real.sq_sqrt hx,mul_pow,Real.sq_sqrt hf] at hh

theorem chart_of_principal {K : ℕ} {C v A E : ℝ} (hE : 0 ≤ E)
    (hp : PrincipalEstimate K C v A (E+1)) :
    ChartAnalytic K C v A E := by
  filter_upwards [hp,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (exp C+1),
    eventually_beta_axis_budget (257*((2*Real.pi)*17472)) (E+1) (by positivity)
      (by positivity)] with L hmain hL hbig herr
  intro m d P q iq a β ξ μ ν Z Δ ε hBand hG hSpace hGcd hq hβ hMinor hξ s hs t ht ρ hρ γ D S T H F
  have hL0 := zero_lt_one.trans_le hL
  have hn : 1 ≤ d6PathLength 1 L := by
    exact_mod_cast ((one_le_rpow hL (by norm_num : (0:ℝ)≤1/2)).trans
      (d6_path_scale hL (by norm_num : (0:ℝ)≤1)).1)
  have hNorm (i : Fin K) : ∑ p∈m.s i, Repeat.atoms m.s ν i p=1 := by
    rw [← hBand.law.sum_div i]
    apply sum_congr rfl
    intro p hp
    simp only [Repeat.atoms,hp,ite_true,mul_inv,div_eq_mul_inv,mul_comm]
  have hmain' := hmain m d P q a β μ ν Z Δ ε hBand hG hSpace hGcd hq hβ hMinor
    s hs t ht ρ hρ γ D S T H
  have hh := H.transport_principal hG.pos ν hBand.law.positive (exp C) hBand.total
    β _ _ s t a ξ hξ γ _ (by positivity : 0 ≤ L^(-(E+1))) hmain' F
  have he := chart_phase_perturbation_reduced (L:=L) H hG.pos hn ν hBand.law.positive hNorm β s t hs a ξ hξ γ F
  apply energy_main_error S T _ _ F (exp_pos _).le (by positivity : 0 ≤ L^(-(E+1))) _ hh he
  have ha := herr _ β hG.range.1 (by rw [← mul_assoc]; exact hβ)
  calc
    _ ≤ (exp C+1)*L^(-(E+1)) := by linarith only [ha]
    _ ≤ L*L^(-(E+1)) := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = _ := by
      conv_lhs => lhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL0]; congr 1; ring

end SmoothPred.TransitionMarkFibre.MarkBox.VZone
end

end


section
namespace SmoothPred
open Filter Finset L5Box
open scoped BigOperators Classical

set_option maxHeartbeats 900000 in


theorem eventually_major_progressionEstimate {A κ η : ℝ} (hA : 1 ≤ A)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hη : 0 < η) (N : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → ∀ Z ∈ Icc x X,
      ∀ T ⊆ range N, T.Nonempty → ∀ α : ℝ, MajorZone A Y x α →
        ProgressionEstimate (typeICut κ x) x Z
          (markedBandPhase (localBands κ x) (range N) T Y η α)
          ((1+|CI Y η|) * ((x:ℝ)/Real.log (x:ℝ)^8)) := by
  let s := A+5
  have hs : 2 ≤ s := by unfold s; linarith
  obtain ⟨K,hK,hco⟩ := eventually_cofactor_bound hκ hκ₁ hη hs N 6
  have he : 0 < η/10 := by positivity
  filter_upwards [eventually_block_start hco, eventually_block_start
    (eventually_typeIScales hκ hκ₁ N), eventually_block_start
    (eventually_markingProducts_bounds hκ hκ₁ N he),
    eventually_block_start (eventually_exp_lower hκ hs (cutoffPower 4 (6+1+2))),
    eventually_block_start eventually_Farey_cap, eventually_cap_lower hη,
    eventually_phase_budget hA, eventually_block_start (eventually_dyadic_price hs hK)]
    with Y hco' hsc hpr hex hfa hcap hph hprice
  intro x X hx Z hZ T hT hne α hα ι u y W hy hW
  obtain ⟨hxZ,hZX⟩ := mem_Icc.mp hZ
  have hxY := hx.le.trans hx.end_le
  have hZY := hZX.trans hx.end_le
  have hZ2 := hZX.trans hx.upper
  let M := typeIProductCut x
  let Q := typeICut κ x
  let B := Real.log (x:ℝ)^s
  let F := markingProducts (localBands κ x) T
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx.two
  have hb : 0 < B := Real.rpow_pos_of_pos (Real.log_pos hx1) _
  obtain ⟨hQ,hM,hMx,hF,hscale⟩ := hsc x X hx
  have hQx : Q ≤ x := by
    have h := (hscale x (mem_Icc.mpr ⟨le_rfl,by omega⟩) 1 (mem_Icc.mpr ⟨le_rfl,hM⟩)).2.1
    have hQ2 : Q ≤ Q^2 := by
      simpa only [pow_one] using pow_le_pow_right₀ hQ (show 1 ≤ 2 by norm_num)
    exact hQ2.trans (h.trans (min_le_right _ _))
  obtain ⟨b,m,δ,hde,hm,hmB,hδ⟩ := hph x X hx α hα
  let price := K * (4 * (x:ℝ)/B^6)
  have hprice0 : 0 ≤ price := by unfold price; positivity
  have hblock (l : ℕ) (hl : 1 ≤ l) (hlM : l ≤ M) (hS : (dyadicBandSlice F l).Nonempty) :
      ‖typeICofactorSum u y W (dyadicBandSlice F l)
        (markedBandCoeff (localBands κ x) (range N) T Y η) α x Z (dyadicCofactorCap Z l)‖ ≤ price := by
    let H := dyadicCofactorCap Z l
    let J := l/2+1
    have hlx := hlM.trans hMx
    have hJ : J ≤ l := by unfold J; omega
    have hh := hscale Z (mem_Icc.mpr ⟨hxZ,hZ2⟩) l (mem_Icc.mpr ⟨hl,hlM⟩)
    have hlH : x ≤ l*H := cap_mul_lower hl hlx hxZ
    have hHY : H ≤ Y := (min_le_right _ _).trans hZY
    have hHx : H ≤ 4*x := (min_le_right _ Z).trans (by omega)
    have hfarey := hfa x X hx l Q H hl hQ hQx hlH hh.1
    obtain ⟨a,ha⟩ := hS
    obtain ⟨haF,haI⟩ := mem_inter.mp ha
    obtain ⟨hal,har⟩ := mem_Ioc.mp haI
    obtain ⟨ha0,ha1⟩ := hpr x X hx T hT hne a haF
    have hupper : (l:ℝ) ≤ 2*(x:ℝ)^(η/10) := by
      have ha2 : (l:ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast (show l ≤ 2*a by omega)
      exact ha2.trans (mul_le_mul_of_nonneg_left ha1 zero_le_two)
    have hH := hcap x X hx l H hupper hlH
    have hJlo : 2*B^cutoffPower 4 (6+1+2) ≤ (J:ℝ) := by
      have he' : 4*B^cutoffPower 4 (6+1+2) ≤ Real.exp (bandWidth κ x) := hex x X hx
      have har' : (a:ℝ) ≤ l := by exact_mod_cast har
      have hJ' : (l:ℝ) ≤ 2*(J:ℝ) := by exact_mod_cast (show l ≤ 2*J by unfold J; omega)
      linarith only [he',ha0,har',hJ']
    rw [hde]
    refine (hco' x X hx Z Y hxY hZY (range N) T (Subset.refl _) hT H m J Q hHx hHY hH
      hm hmB hJlo hQ hQx hfarey b δ hδ (dyadicBandSlice F l) (dyadicA_range hl F)
      (fun a ha => div_pred_le_dyadicCofactorCap_of_mem ha) u y W hy hW).trans ?_
    have hmul : J*H ≤ 4*x := (Nat.mul_le_mul_right H hJ).trans hh.2.2
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by exact_mod_cast hmul : (J:ℝ)*H ≤ 4*(x:ℝ)) (by positivity)) hK.le
  have hdy := norm_typeI_markedBandPhase_le_dyadic u y W (localBands κ x) (range N) T η α
    (by have := hx.two; omega : 1 ≤ x) hxZ hZY (fun i hi => (hy i hi).1)
    hM (hF T hT hne) hprice0 hblock
  refine hdy.trans ((hprice x X hx M hM hMx).trans ?_)
  exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (abs_nonneg _))

end SmoothPred

end


section
namespace SmoothPred
open Filter Finset



private theorem majorI_log_budget (x X : ℕ) (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε)
    (hx : 2 ≤ x) (hxX : x ≤ X) (hX : X ≤ 2 * x)
    (hL : 1 ≤ Real.log (x : ℝ)) (hlarge : 10 * M / ε ≤ Real.log (x : ℝ)) :
    (2 * Real.log (X : ℝ) + 1) * (M * ((x : ℝ) / (Real.log (x : ℝ)) ^ (8 : ℕ))) ≤
      (ε / 2) * (x : ℝ) := by
  let L := Real.log (x : ℝ)
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hxpos : 0 < (x : ℝ) := zero_lt_two.trans_le hxR
  have hXpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXR : (X : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hX
  have hlog : Real.log (X : ℝ) ≤ 2 * L := by
    calc
      _ ≤ Real.log (2 * (x : ℝ)) := Real.log_le_log hXpos hXR
      _ = Real.log 2 + L := Real.log_mul (by norm_num) hxpos.ne'
      _ ≤ 2 * L := by linarith only [Real.log_le_log zero_lt_two hxR]
  have hfactor : 2 * Real.log (X : ℝ) + 1 ≤ 5 * L := by linarith only [hL, hlog]
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hpow : L ^ (2 : ℕ) ≤ L ^ (8 : ℕ) := pow_le_pow_right₀ hL (by norm_num)
  have hfrac : (x : ℝ) / L ^ (8 : ℕ) ≤ (x : ℝ) / L ^ (2 : ℕ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg x) (pow_pos hLpos 2) hpow
  have hMlarge : 10 * M ≤ ε * L := by
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hlarge
  have hMsmall : 5 * M ≤ (ε / 2) * L := by linarith only [hMlarge]
  calc
    _ ≤ (5 * L) * (M * ((x : ℝ) / L ^ (2 : ℕ))) :=
      mul_le_mul hfactor (mul_le_mul_of_nonneg_left hfrac hM) (by positivity) (by positivity)
    _ = 5 * M * (x : ℝ) / L := by
      field_simp [hLpos.ne']
    _ ≤ _ := by
      apply (div_le_iff₀ hLpos).mpr
      calc
        _ ≤ ((ε / 2) * L) * (x : ℝ) := mul_le_mul_of_nonneg_right hMsmall (Nat.cast_nonneg x)
        _ = _ := by ring

private theorem eventually_majorI_marked {A κ : ℝ} {K : ℕ} (hA : 1 ≤ A)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η)
    (N : ℕ) (T : Finset ℕ) (hT : T ∈ (range N).powersetCard K)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X, BlockRange x X Y → ∀ a : ℝ, MajorZone A Y x a →
      ‖roughVaughanLog (vaughanCut x) x X (roughCut κ x)
        (markedBandPhase (localBands κ x) (range N) T Y η a)‖ ≤ ε * (x : ℝ) ∧
      ‖roughVaughanShort (vaughanCut x) x X (roughCut κ x)
        (markedBandPhase (localBands κ x) (range N) T Y η a)‖ ≤ ε * (x : ℝ) := by
  obtain ⟨M, hM, hcenter⟩ := center_factor_bounded η
  obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hεhalf : 0 < ε / 2 := by positivity
  have hnatLog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := hnatLog.eventually_ge_atTop (max 1 (10 * M / ε))
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_major_progressionEstimate hA hκ hκ₁ hη N,
    eventually_block_start (eventually_localBands_bounds hκ hκ₁ N),
    eventually_block_start (eventually_roughCut_bounds hκ hκ₁),
    eventually_block_start (eventually_truncVaughan_errors_le hκ hM hεhalf),
    eventually_block_start hlarge] with Y hY hready hbands hcuts herr hlog
  intro x X hx a ha
  have hx₂ : 2 ≤ x := hx.two
  let H := markedBandPhase (localBands κ x) (range N) T Y η a
  let B := (1 + |CI Y η|) * ((x : ℝ) / (Real.log (x : ℝ)) ^ (8 : ℕ))
  obtain ⟨hprime, hband⟩ := hbands x X hx
  have hs (i : ℕ) (hi : i ∈ range N) (p : ℕ) (hp : p ∈ localBands κ x i) : p ^ 2 ≤ Y :=
    (hband i hi p hp).2.2.trans (hx.le.trans hx.end_le)
  have hnorm (n : ℕ) (hn : n ∈ Ioc x X) : ‖H n‖ ≤ M := by
    obtain ⟨hnx, hnX⟩ := Finset.mem_Ioc.mp hn
    exact (norm_markedBandPhase_le hprime hTsub (by omega) ((Nat.sub_le n 1).trans (hnX.trans hx.end_le))
      η a hs).trans (hcenter Y hY)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hPprefix (t : ℕ) (ht : t ∈ Icc x X) :
      ProgressionEstimate (vaughanCut x ^ 2 * roughCut κ x ^ roughOrder x) x t H B := by
    change ProgressionEstimate (typeICut κ x) x t H B
    exact hready x X hx t ht T hTsub hTne a ha
  have hZ : 1 ≤ roughCut κ x := (by norm_num : 1 ≤ 2).trans (hcuts x X hx).1
  have hterms := norm_truncVaughan_le_of_progressionEstimate (vaughanCut x) x X (roughCut κ x)
    (roughOrder x) (vaughanCut_le x) (by omega) hx.le hZ H B hB hPprefix
  have herr' := herr x X hx X hx.le hx.upper H hnorm
  have hlogLarge := max_le_iff.mp (hlog x X hx)
  have hboundB : B ≤ M * ((x : ℝ) / (Real.log (x : ℝ)) ^ (8 : ℕ)) :=
    mul_le_mul_of_nonneg_right (hcenter Y hY) (by positivity)
  have hbudget : (2 * Real.log (X : ℝ) + 1) * B ≤ (ε / 2) * (x : ℝ) :=
    (mul_le_mul_of_nonneg_left hboundB (by positivity [Real.log_natCast_nonneg X])).trans
      (majorI_log_budget x X M ε hM.le hε hx.two hx.le hx.upper hlogLarge.1 hlogLarge.2)
  have hshortBudget : B ≤ (ε / 2) * (x : ℝ) := by
    have hfactor : 1 ≤ 2 * Real.log (X : ℝ) + 1 := by linarith [Real.log_natCast_nonneg X]
    exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hfactor hB :
      B ≤ (2 * Real.log (X : ℝ) + 1) * B).trans hbudget
  constructor
  · calc
      _ ≤ ‖roughVaughanLog (vaughanCut x) x X (roughCut κ x) H -
             truncVaughanLog (vaughanCut x) x X (roughCut κ x) (roughOrder x) H‖ +
            ‖truncVaughanLog (vaughanCut x) x X (roughCut κ x) (roughOrder x) H‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ (ε / 2) * (x : ℝ) + (ε / 2) * (x : ℝ) :=
        (add_le_add herr'.1 (hterms.1.trans hbudget))
      _ = _ := by ring
  · calc
      _ ≤ ‖roughVaughanShort (vaughanCut x) x X (roughCut κ x) H -
             truncVaughanShort (vaughanCut x) x X (roughCut κ x) (roughOrder x) H‖ +
            ‖truncVaughanShort (vaughanCut x) x X (roughCut κ x) (roughOrder x) H‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ (ε / 2) * (x : ℝ) + (ε / 2) * (x : ℝ) :=
        (add_le_add herr'.2 (hterms.2.trans hshortBudget))
      _ = _ := by ring



theorem majorI_markedSmall {A κ η : ℝ} {K : ℕ} (hA : 1 ≤ A)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hK : 1 ≤ K) (hη : 0 < η) :
    MarkedSmall η κ K (MajorZone A) roughVaughanLog ∧
      MarkedSmall η κ K (MajorZone A) roughVaughanShort := by
  constructor
  · intro N _ T hT ε hε
    filter_upwards [eventually_majorI_marked hA hκ hκ₁ hK hη N T hT ε hε] with Y hY
    exact fun x X hx a ha => (hY x X hx a ha).1
  · intro N _ T hT ε hε
    filter_upwards [eventually_majorI_marked hA hκ hκ₁ hK hη N T hT ε hε] with Y hY
    exact fun x X hx a ha => (hY x X hx a ha).2

end SmoothPred

end


section
namespace SmoothPred.Assembly

open SmoothPred.TransitionMarkFibre
open Filter Finset
open scoped BigOperators Classical



def ExactGoal : Prop :=
  by
    classical
    exact
      let term : ℕ → ℝ → ℂ := fun p a =>
        (Real.log (p : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * a * (p : ℝ) : ℝ) : ℂ) * Complex.I)
      let primes : ℕ → Finset ℕ := fun X =>
        (Finset.Icc 3 (2 * X)).filter Nat.Prime
      let smooth : ℕ → Finset ℕ := fun X =>
        (primes X).filter (fun p : ℕ =>
          ∀ q ∈ (p - 1).primeFactors, q ^ (2 : ℕ) ≤ 2 * X)
      ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ a : ℝ,
        ‖(∑ p ∈ smooth X, term p a) -
          ((1 - Real.log 2 : ℝ) : ℂ) * (∑ p ∈ primes X, term p a)‖ ≤ ε * (X : ℝ)



theorem exactGoal_of_zone_producers
    (hMajor : ∀ η ∈ Set.Ioo (0:ℝ) (1/4), ∀ A : ℝ, 1≤A →
      ∃ K : ℕ, 1≤K ∧ MarkedSmall η (1/10) K (MajorZone A) roughVaughanLong)
    (hTransition : ∀ η ∈ Set.Ioo (0:ℝ) (1/4), ∀ A : ℝ, 1≤A →
      ∃ K : ℕ, 1≤K ∧ RectSmall η (1/10) K (TransitionZone A) (77/100))
    (hDeep : ∀ η ∈ Set.Ioo (0:ℝ) (1/4), ∀ A : ℝ, 1≤A →
      ∃ K : ℕ, 1≤K ∧ OrderedDeep η A K) :
    ExactGoal := by
  unfold ExactGoal
  apply frozen_of_weights_and_mangoldt weightEstimate
  intro η hη
  obtain ⟨A,hA,hready⟩ := exists_minorIReady
  obtain ⟨KM,hKM,hM⟩ := hMajor η hη A hA
  obtain ⟨KT,hKT,hT⟩ := hTransition η hη A hA
  obtain ⟨KD,hKD,hD⟩ := hDeep η hη A hA
  have hI := majorI_markedSmall (K:=KM) (η:=η) (κ:=1/10)
    hA (by norm_num) (by norm_num) hKM hη.1
  have hME : MarkedEstimates η (1/10) KM (MajorZone A) := ⟨hI.1,hI.2,hM⟩
  have hTE := markedEstimates_transition_of_farBoxes hready (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hKT (far_box_of_rect hT)
  have hDE := markedEstimates_deep_of_farBoxes hready (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hKD (far_box_of_rect (rectSmall_of_orderedDeep hKD hD))
  exact uniform_of_marked_estimates hA (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num) hME hTE hDE



theorem exactGoal_of_majorLong_and_transition
    (hMajor : ∀ η ∈ Set.Ioo (0:ℝ) (1/4), ∀ A : ℝ, 1≤A →
      ∃ K : ℕ, 1≤K ∧ MarkedSmall η (1/10) K (MajorZone A) roughVaughanLong)
    (hTransition : ∀ η ∈ Set.Ioo (0:ℝ) (1/4), ∀ A : ℝ, 1≤A →
      ∃ K : ℕ, 1≤K ∧ RectSmall η (1/10) K (TransitionZone A) (77/100)) :
    ExactGoal := by
  apply exactGoal_of_zone_producers hMajor hTransition
  intro η _ A _
  obtain ⟨K,hK,hReuse⟩ := MarkBox.exists_reuse
  exact ⟨K,hK,MarkBox.ordered_deep hK hReuse η A⟩



end SmoothPred.Assembly

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox.VZone
open Finset Real Filter SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K J : ℕ} (m : MarkBox K)
variable {m : MarkBox K} {θ E v C δ L A : ℝ}
abbrev thetaDV : ℝ := 1
abbrev kappaDV : ℝ := 1/10
theorem theta_divV : thetaDV/10 = kappaDV := by norm_num [thetaDV,kappaDV]
def limitPV (L : ℝ) := ⌊exp (L^(thetaDV/5))⌋₊
def massWV (L : ℝ) := loD⁻¹ * exp (-(L^kappaDV))
def scaleSV (L : ℝ) (e : Fin K → ℕ) (i : Fin K) := canonicalBandScale (L^kappaDV) (e i)
def levelZV (L : ℝ) (e : Fin K → ℕ) (i : Fin K) := ⌊exp (2*scaleSV L e i/15)⌋₊
def levelΔV (L : ℝ) (e : Fin K → ℕ) (i : Fin K) := 10000*exp (-(scaleSV L e i))
def levelεV (L : ℝ) (e : Fin K → ℕ) (i : Fin K) := exp (-(scaleSV L e i/4))

theorem scale_capV {e : Fin K → ℕ} (he : StrictMono e) (hl : 0 < L)
    (hs : ∀ i, m.s i = canonicalBand (L^kappaDV) (e i)) :
    m.lowerCap (levelZV L e) := by
  intro I hi t ht
  let k := I.max' hi
  let J := I.erase k
  have hsub : J.image e ⊆ range (e k) := by
    intro u hu
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hu
    obtain ⟨hne,hmem⟩ := mem_erase.mp hi'
    exact mem_range.mpr (he (lt_of_le_of_ne (I.le_max' _ hmem) hne))
  have hu : (∑ i ∈ J, 2*scaleSV L e i) ≤ 2*scaleSV L e k/15 := by
    let f := fun j => 2 * canonicalBandScale (L^kappaDV) j
    calc
      _ = ∑ i ∈ J.image e, f i := (sum_image he.injective.injOn).symm
      _ ≤ ∑ j ∈ range (e k), f j := sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => by unfold f canonicalBandScale; positivity)
      _ ≤ _ := by
        unfold f scaleSV canonicalBandScale
        rw [← mul_sum, ← sum_mul]
        have eq := geom_sum_mul (16:ℝ) (e k)
        have h : (∑ i ∈ range (e k), (16:ℝ)^i)*15 ≤ 16^(e k) := by linarith
        nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ L^kappaDV)]
  apply (Nat.le_floor_iff (exp_pos _).le).mpr
  push_cast
  refine le_trans ?_ (exp_le_exp.mpr hu)
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ =>
    (mem_canonicalBand.mp ((hs i) ▸ ht i : t i ∈ canonicalBand (L^kappaDV) (e i))).2.2)

theorem scale_marginV {e : Fin K → ℕ}
    (hs : ∀ i, m.s i = canonicalBand (L^kappaDV) (e i)) :
    m.margin (levelΔV L e) := by
  intro i p hp
  rw [hs] at hp
  have h : exp (scaleSV L e i) < (p:ℝ) := (mem_canonicalBand.mp hp).2.1
  unfold levelΔV
  rw [exp_neg, ← div_eq_mul_inv, ← mul_div_assoc]
  exact (div_lt_div_of_pos_left (by norm_num) (exp_pos _) h).trans
    (div_lt_div_of_pos_right (by norm_num) (exp_pos _))

theorem eventually_band_scaleV (e : Fin K → ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ i, L^kappaDV ≤ scaleSV L e i ∧ 2*scaleSV L e i ≤ L^(thetaDV/5) := by
  apply eventually_all.mpr
  intro i
  filter_upwards [shrink_power (C := 2*(16:ℝ)^(e i)) (by norm_num [thetaDV,kappaDV] :
    kappaDV < thetaDV/5) (by norm_num : (0:ℝ)<1),eventually_gt_atTop (0:ℝ)] with L hs hl
  exact ⟨le_canonicalBandScale (by positivity) _, by
    simpa only [scaleSV,canonicalBandScale,mul_assoc,one_mul] using hs⟩

def labelDV (L : ℝ) (e : Fin K → ℕ) (i : Fin K) := canonicalBand (L^kappaDV) (e i)
def VdV (L : ℝ) (e : Fin K → ℕ) (i : Fin K) := ∑ p ∈ labelDV L e i, (p:ℝ)⁻¹
def μdV (L : ℝ) (e : Fin K → ℕ) (i : Fin K) (p : ℕ) := (VdV L e i)⁻¹ * (p:ℝ)⁻¹

structure CanonicalV (L : ℝ) (e : Fin K → ℕ) : Prop where
  hl : 1 ≤ L
  mono : StrictMono e
  scales : ∀ i, L^kappaDV ≤ scaleSV L e i ∧ 2*scaleSV L e i ≤ L^(thetaDV/5)
  weights : ∀ i, loD ≤ VdV L e i ∧ VdV L e i ≤ 2*log 2
  lower : L⁻¹ ≤ ∏ i, (VdV L e i)⁻¹

theorem eventually_canonicalV (e : Fin K → ℕ) (he : StrictMono e) :
    ∀ᶠ L : ℝ in atTop, CanonicalV L e := by
  have hθ : 0 < kappaDV := by norm_num [kappaDV]
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_band_scaleV e,
    (tendsto_rpow_atTop hθ).eventually eventually_canonicalBand_reciprocals_bounds,
    eventually_ge_atTop ((2*log 2)^K)] with L hl hs hw hc
  have hh : ∀ i, loD ≤ VdV L e i ∧ VdV L e i ≤ 2*log 2 := fun i => hw (e i)
  refine ⟨hl,he,hs,hh,?_⟩
  rw [prod_inv_distrib]
  have hv : ∀ i, 0 < VdV L e i := fun i => loD_pos.trans_le (hh i).1
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le (prod_pos fun i _ => hv i)
  calc
    _ ≤ ∏ _i : Fin K, (2*log 2) := Finset.prod_le_prod₀ (fun i _ => (hv i).le)
      (fun i _ => (hh i).2)
    _ ≤ L := by simpa using hc

variable {e : Fin K → ℕ}
namespace CanonicalV
variable (h : CanonicalV L e)
include h

theorem pos : 0 < L := zero_lt_one.trans_le h.hl
theorem prime : PrimeBands (canonicalBand (L^kappaDV)) :=
  canonicalBand_primeBands (Real.rpow_pos_of_pos h.pos _)
theorem vp (i : Fin K) : 0 < VdV L e i := loD_pos.trans_le (h.weights i).1
theorem scaled (i : Fin K) (p : ℕ) (hp : p ∈ labelDV L e i) :
    exp (L^kappaDV) ≤ p ∧ (p:ℝ) ≤ exp (L^(thetaDV/5)) := by
  obtain ⟨_,ha,hb⟩ := mem_canonicalBand.mp hp
  exact ⟨(exp_le_exp.mpr (h.scales i).1).trans ha.le,hb.trans (exp_le_exp.mpr (h.scales i).2)⟩
theorem cap (i : Fin K) (p : ℕ) (hp : p ∈ labelDV L e i) : p ≤ limitPV L :=
  (Nat.le_floor_iff (exp_pos _).le).mpr (h.scaled i p hp).2
theorem nn (i : Fin K) (p : ℕ) : 0 ≤ μdV L e i p :=
  mul_nonneg (inv_nonneg.mpr (h.vp i).le) (by positivity)
theorem prob (i : Fin K) : ∑ p ∈ labelDV L e i, μdV L e i p = 1 := by
  unfold μdV
  rw [← mul_sum]
  exact inv_mul_cancel₀ (h.vp i).ne'
theorem den (i : Fin K) (p : ℕ) (hp : p ∈ labelDV L e i) :
    (p:ℝ) * μdV L e i p = (VdV L e i)⁻¹ := by
  have hp' := (exp_pos _).trans_le (h.scaled i p hp).1
  unfold μdV
  rw [mul_left_comm,mul_inv_cancel₀ hp'.ne',mul_one]
theorem small (i : Fin K) (p : ℕ) (hp : p ∈ labelDV L e i) : μdV L e i p ≤ massWV L := by
  unfold μdV massWV
  rw [exp_neg]
  exact mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le loD_pos (h.weights i).1) (by
      simpa only [one_div] using one_div_le_one_div_of_le (exp_pos _) (h.scaled i p hp).1)
    (by positivity) (inv_nonneg.mpr loD_pos.le)

theorem data (hm : m.s = labelDV L e) :
    m.BandData thetaDV L (constD K) loD (limitPV L) (μdV L e) (VdV L e)
      (levelZV L e) (levelΔV L e) (levelεV L e) ∧
    SpacingData thetaDV L (levelZV L e) (levelΔV L e) (levelεV L e) := by
  have hs : ∀ i, m.s i = canonicalBand (L^kappaDV) (e i) := fun i => congrFun hm i
  have hl := h.pos
  refine ⟨⟨?_,hm.symm ▸ h.cap,?_,Nat.floor_le (exp_pos _).le,
    ⟨h.vp,h.nn,?_,?_⟩,fun i => (h.weights i).1,?_,scale_capV h.mono hl hs,
    scale_marginV hs,fun i => (exp_pos _).le,?_⟩,⟨scaleSV L e,?_⟩⟩
  · intro i j p hi hj
    rw [hs] at hi hj
    exact h.mono.injective (h.prime.index_eq hi hj)
  · intro i p hp
    rw [hm] at hp
    rw [theta_divV]
    exact h.scaled i p hp
  · rw [hm]; exact h.prob
  · rw [hm]; exact h.den
  · calc
      _ ≤ ∏ _i : Fin K, loD⁻¹ := Finset.prod_le_prod₀
        (fun i _ => inv_nonneg.mpr (h.vp i).le) (fun i _ => by
          simpa only [one_div] using one_div_le_one_div_of_le loD_pos (h.weights i).1)
      _ ≤ exp (constD K) := by
        simp only [prod_const,card_univ,Fintype.card_fin]
        apply le_trans _ (add_one_le_exp _)
        unfold constD; linarith [(Nat.cast_nonneg (α := ℝ) K)]
  · intro i
    rw [theta_divV]
    exact exp_le_exp.mpr (by linarith [(h.scales i).1])
  · intro i
    rw [theta_divV]
    refine ⟨(h.scales i).1,?_,Nat.floor_le (exp_pos _).le,rfl,rfl⟩
    linarith [(h.scales i).1,(h.scales i).2,show 0 ≤ L^kappaDV by positivity]
end CanonicalV


end
end SmoothPred.TransitionMarkFibre.MarkBox.VZone

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox.VZone
open Finset Real Filter SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K J : ℕ} (m : MarkBox K)
variable {m : MarkBox K} {θ E v C δ L A : ℝ}
def riseDV (L : ℝ) := L^(21*thetaDV/100)

theorem rise_oneV (hl : 1 ≤ L) : 1 ≤ riseDV L :=
  Real.one_le_rpow hl (by norm_num [thetaDV])

theorem upperDV (K : ℕ) (hl : 1 ≤ L) :
    ((2*limitPV L^(K*marks thetaDV L)*limitPV L^K:ℕ):ℝ) ≤ exp (constD K * riseDV L) := by
  have hL := zero_lt_one.trans_le hl
  have hP : (limitPV L:ℝ) ≤ exp (L^(thetaDV/5)) := Nat.floor_le (exp_pos _).le
  have hJ : (marks thetaDV L:ℝ) ≤ L^(thetaDV/100) := Nat.floor_le (by positivity)
  have hr := rise_oneV hl
  have hm : L^(thetaDV/100)*L^(thetaDV/5) = riseDV L := by
    rw [← Real.rpow_add hL, riseDV]
    congr 1; ring
  have hle : L^(thetaDV/5) ≤ riseDV L :=
    Real.rpow_le_rpow_of_exponent_le hl (by norm_num [thetaDV])
  push_cast
  calc
    _ ≤ exp 1 * exp (L^(thetaDV/5))^(K*marks thetaDV L)*exp (L^(thetaDV/5))^K :=
      mul_le_mul (mul_le_mul (by linarith [add_one_le_exp (1:ℝ)]) (pow_le_pow_left₀
        (by positivity) hP _) (by positivity) (by positivity))
          (pow_le_pow_left₀ (by positivity) hP _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
      push_cast
      have h1 := mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ L^(thetaDV/5))
      rw [hm] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) K)
      have h3 := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) K)
      have h4 := mul_nonneg (pow_nonneg (inv_nonneg.mpr loD_pos.le) K)
        (zero_le_one.trans hr)
      unfold constD
      linarith only [h2,h3,h4,hr]

theorem step_boundV (hl : 1 ≤ L) (hb : m.B ≤ limitPV L^K)
    (hp : ∀ i p, p ∈ m.s i → p ≤ limitPV L) {j : ℕ}
    (hj : j ∈ m.occupied (marks thetaDV L)) :
    (m.H (2^j):ℝ) ≤ exp (constD K * riseDV L) := by
  apply le_trans _ (upperDV K hl)
  exact Nat.cast_le.mpr (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (occupied_le hp hj)) hb)

theorem mark_upperV (K : ℕ) (hl : 1 ≤ L) :
    ((2*limitPV L^K:ℕ):ℝ) ≤ exp (constD K * riseDV L) := by
  have hL := zero_lt_one.trans_le hl
  have hP : 1 ≤ limitPV L :=
    (Nat.le_floor_iff (exp_pos _).le).mpr (by simpa using one_le_exp (by positivity :
      0 ≤ L^(thetaDV/5)))
  apply le_trans _ (upperDV K hl)
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _
    (pow_pos hP _)))

structure ProfileV (K : ℕ) (L : ℝ) : Prop where
  large : 100 ≤ L
  p4 : constD K * riseDV L ≤ L/4
  rough : constD K * riseDV L ≤ L^(1-kappaDV)
  index : constD K * riseDV L ≤ log 2 * L
  gap : log 4 + L^((76/100:ℝ))/2 + constD K * riseDV L ≤ L^(77/100:ℝ)
  base : 2*log 2 ≤ L^kappaDV
  low : 8 ≤ exp (L^kappaDV)

theorem eventually_profileV (K : ℕ) : ∀ᶠ L : ℝ in atTop, ProfileV K L := by
  filter_upwards [eventually_ge_atTop (100:ℝ),
    shrink_power (C := constD K) (by norm_num [thetaDV] : 21*thetaDV/100 < (1:ℝ))
      (by norm_num : (0:ℝ)<1/4),
    shrink_power (C := constD K) (by norm_num [thetaDV,kappaDV] : 21*thetaDV/100 < 1-kappaDV)
      (by norm_num : (0:ℝ)<1),
    shrink_power (C := constD K) (by norm_num [thetaDV] : 21*thetaDV/100 < (1:ℝ))
      (log_pos (by norm_num : (1:ℝ)<2)),
    shrink_power (C := constD K + log 4) (by norm_num [thetaDV] :
      21*thetaDV/100 < (77/100:ℝ)) (by norm_num : (0:ℝ)<1/2),
    (tendsto_rpow_atTop (by norm_num [kappaDV] : 0 < kappaDV)).eventually_ge_atTop (log 8),
    (tendsto_rpow_atTop (by norm_num [kappaDV] : 0 < kappaDV)).eventually_ge_atTop (2*log 2)]
    with L hl h4 hr hi hg h8 h2l
  rw [rpow_one] at h4 hi
  rw [one_mul] at hr
  refine ⟨hl,by unfold riseDV; linarith,hr,hi,?_,h2l,(log_le_iff_le_exp (by norm_num)).mp h8⟩
  have h1 : 1 ≤ L := by linarith
  have h2 := mul_le_mul_of_nonneg_left (rise_oneV h1) (log_nonneg (by norm_num : (1:ℝ)≤4))
  have h3 := rpow_le_rpow_of_exponent_le h1 (by norm_num [thetaDV] :
    (76/100:ℝ) ≤ (77/100:ℝ))
  unfold riseDV at *
  linarith

namespace ProfileV
variable (h : ProfileV K L)
include h
theorem one : 1 ≤ L := by linarith [h.large]
theorem pos : 0 < L := zero_lt_one.trans_le h.one
theorem card {S : Finset ℕ}
    (hb : ∀ j ∈ S, ((2^j:ℕ):ℝ) ≤ exp (constD K * riseDV L)) :
    (S.card:ℝ) ≤ 2*L := by
  have hs : S ⊆ range (⌊L⌋₊+1) := by
    intro j hj
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply (Nat.le_floor_iff h.pos.le).mpr
    have hh := (log_le_iff_le_exp (by positivity)).mpr (hb j hj)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at hh
    exact le_of_mul_le_mul_right (hh.trans (h.index.trans_eq (mul_comm _ _)))
      (log_pos (by norm_num))
  have hc := card_le_card hs
  rw [card_range] at hc
  apply (Nat.cast_le.mpr hc).trans
  push_cast
  linarith [Nat.floor_le h.pos.le,h.one]

theorem roughP : (limitPV L:ℝ) ≤ exp (L^(1-kappaDV)) := by
  exact (Nat.floor_le (exp_pos _).le).trans (exp_le_exp.mpr
    (rpow_le_rpow_of_exponent_le h.one (by norm_num [thetaDV,kappaDV])))

theorem bucket {B x : ℕ} (hx : 0 < x) (hl : L = log (x:ℝ)) (hb : B ≤ limitPV L^K) :
    2*B ≤ roughCut kappaDV x ∧ (2*B)^4 ≤ x := by
  have hh := (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hb)).trans (mark_upperV K h.one)
  constructor
  · apply (Nat.le_floor_iff (exp_pos _).le).mpr
    exact hh.trans (exp_le_exp.mpr (hl ▸ h.rough))
  · have hh' := pow_le_pow_left₀ (by positivity) hh 4
    rw [← exp_nat_mul] at hh'
    have h' : (4:ℕ) * (constD K * riseDV L) ≤ log (x:ℝ) := by
      push_cast; linarith [h.p4]
    have hl' := hh'.trans ((exp_le_exp.mpr h').trans_eq (exp_log (by positivity)))
    exact_mod_cast hl'

theorem minM {x M : ℕ} (hx : 0 < x) (hl : L = log (x:ℝ))
    (hm : vaughanCut x < M) : exp (1/5*L) ≤ M ∧ 2 ≤ M := by
  have hg : exp (1/5*L) ≤ M := by
    rw [hl,mul_comm, ← Real.rpow_def_of_pos (by positivity)]
    exact ((Nat.floor_lt (by positivity)).mp hm).le
  refine ⟨hg,?_⟩
  have h' : (2:ℝ) ≤ M := by linarith [add_one_le_exp (1/5*L),h.large]
  exact_mod_cast h'
end ProfileV

theorem ProfileV.graph {x d : ℕ} (h : ProfileV K L) (hx : 0 < x) (hl : L = log (x:ℝ))
    (hbox : typeIIOffDiagonalBox (vaughanCut x) x (ratioD L) m.M m.N)
    (hord : m.M ≤ m.N) (hd : 0 < d) (hH : (m.H d:ℝ) ≤ exp (constD K * riseDV L))
    (hlo : exp ((1/2)*L^(1/10:ℝ)) ≤ m.B) :
    Geometry m L (constD K) d := by
  obtain ⟨hm,_,hmn,hup,hgap⟩ := hbox
  obtain ⟨hu,hU,_⟩ := m.geomU hd
  have hN : (m.N:ℝ) ≤ 8*x := by
    have hN' := (Nat.le_mul_of_pos_left m.N (by have := m.hM; omega : 0 < m.M)).trans hup
    exact_mod_cast hN'
  have hx' : exp L = (x:ℝ) := by rw [hl,exp_log (by positivity)]
  have hM : (m.M:ℝ) ≤ m.U d := Nat.cast_le.mpr hu
  refine ⟨hd,(h.minM hx hl hm).1.trans hM,?_,?_,?_,by simpa [riseDV,thetaDV] using hH,hlo,?_⟩
  · have ho : (m.M:ℝ) ≤ m.N := Nat.cast_le.mpr hord
    have hr : (m.M:ℝ) * ratioD L ≤ 2 * m.N := by
      rcases hgap with hg|hg
      · exact hg.le
      · exact (mul_le_mul_of_nonneg_right ho (exp_pos _).le).trans
          (hg.le.trans (mul_le_mul_of_nonneg_left ho (by norm_num)))
    have he : 4*(exp (L^((76/100:ℝ))/2)*(m.U d:ℝ)) ≤ 2*(m.N:ℝ) := by
      calc
        _ ≤ 4*(exp (L^((76/100:ℝ))/2) * (exp (constD K*riseDV L)*m.M)) := by
          gcongr
          exact (by exact_mod_cast hU : (m.U d:ℝ) ≤ (m.H d:ℝ)*m.M).trans
            (mul_le_mul_of_nonneg_right hH (by positivity))
        _ = (m.M:ℝ) * exp (log 4 + L^((76/100:ℝ))/2 + constD K*riseDV L) := by
          rw [exp_add,exp_add,exp_log (by norm_num)]
          ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h.gap) (by positivity)).trans hr
    unfold height; linarith
  · rw [exp_sub,hx',exp_log (by norm_num),height,← mul_div_assoc]
    have hh : (x:ℝ) ≤ (m.M:ℝ)*m.N := by exact_mod_cast hmn
    exact div_le_div_of_nonneg_right (hh.trans
      (mul_le_mul_of_nonneg_right hM (by positivity))) (by norm_num)
  · rw [two_mul,exp_add,hx',height]
    have hxl : 4 ≤ (x:ℝ) := by linarith [h.large,add_one_le_exp L]
    nlinarith

  · rw [hx']
    exact ⟨by exact_mod_cast hmn,by exact_mod_cast hup⟩

end
end SmoothPred.TransitionMarkFibre.MarkBox.VZone

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K J : ℕ} (m : MarkBox K)
theorem raw_onStates_has_position {d : ℕ} {u : PhysicalState K J} {a b : ℕ → ℂ}
    (h : m.raw_onStates J d a b u ≠ 0) : ∃ v ∈ m.states J d, v.1=u.1 := by
  by_contra hno
  exact h (by unfold raw_onStates raw_endpoint; rw [dite_eq_right hno])

theorem raw_enlarged_edge_support (hdis : m.disjoint) {d P : ℕ}
    {V : Fin K → ℝ} {t : ℝ} {a b ξ : ℕ → ℂ}
    {u v : PhysicalState K J} (hu : u ∈ m.enlarged J d) (hv : v ∈ m.enlarged J d)
    (h₁ : m.raw_onStates J d a b u ≠ 0) (h₂ : m.raw_onStates J d a b v ≠ 0)
    (hne : m.fullMat J d P V t ξ u v ≠ 0) :
    u ∈ m.states J d ∧ v ∈ m.states J d := by
  have ex : ∃ k, k ∈ m.fullChoices J d P u v := by
    by_contra! h
    apply hne
    exact sum_eq_zero fun k hk => (h k hk).elim
  obtain ⟨k,hk⟩ := ex
  have h := mem_options.mp (m.choices_enlarged_converse hdis hu hv (m.raw_onStates_has_position h₁) (m.raw_onStates_has_position h₂) (m.raw_onStates_vertical h₁) (m.raw_onStates_vertical h₂) hk)
  exact ⟨mem_union.mpr (Or.inl (mem_image.mpr ⟨_,h,rfl⟩)),
    mem_union.mpr (Or.inr (mem_image.mpr ⟨_,h,rfl⟩))⟩

theorem raw_restrict_enlarged (hdis : m.disjoint) {d P : ℕ}
    (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ)
    {S : Finset (PhysicalState K J)} (hS : S ⊆ m.enlarged J d) :
    m.raw_fullPair J d P V t a b ξ S =
    m.raw_fullPair J d P V t a b ξ (S ∩ m.states J d) := by
  rw [raw_pair_as_edges,raw_pair_as_edges]
  symm
  refine sum_subset (product_subset_product inter_subset_left inter_subset_left) ?_
  rintro ⟨u,v⟩ h hnot
  obtain ⟨hu,hv⟩ := mem_product.mp h
  dsimp only
  by_cases h₁ : m.raw_onStates J d a b u = 0
  · rw [h₁,star_zero,mul_zero,zero_mul]
  by_cases h₂ : m.raw_onStates J d a b v = 0
  · rw [h₂,mul_zero,mul_zero]
  by_cases he : m.fullMat J d P V t ξ u v = 0
  · rw [he,zero_mul,mul_zero]
  obtain ⟨hu',hv'⟩ := m.raw_enlarged_edge_support hdis (hS hu) (hS hv)
    h₁ h₂ he
  exact (hnot (mem_product.mpr ⟨mem_inter.mpr ⟨hu,hu'⟩,mem_inter.mpr ⟨hv,hv'⟩⟩)).elim


theorem raw_fullPair_enlargedTrimmed_eq_trimmed (hdis : m.disjoint) (J d P : ℕ)
    (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ) (good : PhysicalState K J → Prop) :
    m.raw_fullPair J d P V t a b ξ (m.enlargedTrimmed J d good) =
    m.raw_fullPair J d P V t a b ξ (m.trimmed J d good) := by
  rw [m.raw_restrict_enlarged hdis V t a b ξ (S:=m.enlargedTrimmed J d good) (Finset.filter_subset _ _),
    m.raw_restrict_complete hdis V t a b ξ (S:=m.trimmed J d good) (Finset.filter_subset _ _)]
  have h : m.enlargedTrimmed J d good ∩ m.states J d =
      m.trimmed J d good ∩ m.states J d := by
    ext u
    simp only [Finset.mem_inter,enlargedTrimmed,trimmed,Finset.mem_filter]
    constructor
    · rintro ⟨⟨_,hg⟩,hu⟩
      exact ⟨⟨(m.active_frame hu).1,hg⟩,hu⟩
    · rintro ⟨⟨hu,hg⟩,hs⟩
      exact ⟨⟨m.complete_subset_enlarged J d hu,hg⟩,hs⟩
  rw [h]

theorem raw_enlarged_energy {d : ℕ} (hd : 0 < d)
    (V : Fin K → ℝ) (hV : ∀ i, 0 ≤ V i)
    (hn : ∀ i, ∑ p ∈ m.s i, (V i)⁻¹ / (p:ℝ) = 1)
    (a b : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    (S : Finset (PhysicalState K J)) (hS : S ⊆ m.enlarged J d) :
    D7.energy S (fun _ => statePrefactor V J) (m.raw_onStates J d a b) ≤ m.energyBudget d := by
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
    (m.listSum_le J V hV hn) (fun _ p => ‖m.raw_endpoint J d a b (restore p)‖)
    (Real.log_nonneg (show 1 ≤ (m.N:ℝ)+1 by simp))
    (fun _ _ p _ => ⟨norm_nonneg _,m.raw_endpoint_bound a b ha hb _⟩)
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

theorem raw_enlarged_pair_trace {d P R : ℕ} (hd : 0 < d) (hR : 2 ≤ R)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (V : Fin K → ℝ) (hV : ∀ i, 0 ≤ V i)
    (hn : ∀ i, ∑ p ∈ m.s i, (V i)⁻¹ / (p:ℝ) = 1)
    (t : ℝ) (a b ξ : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    (good : PhysicalState K J → Prop) :
    ‖m.raw_fullPair J d P V t a b ξ (m.enlargedTrimmed J d good)‖ ^ 2 ≤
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
    (m.raw_endpoint J d a b) 5 R hR hover
    (Real.log (m.N+1:ℝ)) (m.segBudget d) (Real.log_nonneg (by simp)) (Nat.cast_nonneg _)
    (fun p _ => m.raw_endpoint_bound a b ha hb p)
    (fun j _ => Nat.cast_le.mpr (m.enlarged_seg_card hd S hS j))
  dsimp only at ht
  rw [Nat.cast_ofNat] at ht
  have he := m.raw_enlarged_energy hd V hV hn a b ha hb S hS
  have he₀ := D7.energy_nonneg S (fun _ => statePrefactor V J) (m.raw_onStates J d a b)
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


end
end SmoothPred.TransitionMarkFibre.MarkBox

end
