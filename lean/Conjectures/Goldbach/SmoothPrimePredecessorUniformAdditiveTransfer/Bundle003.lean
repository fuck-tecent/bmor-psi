import Mathlib
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle001
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle002

section
section
open Real Finset
noncomputable section
namespace SmoothPred.D5

def boxN (U : ℝ) := ⌊16*U⌋₊ + 1
def boxT (U V : ℝ) := ⌊V/U⌋₊ + 1
def boxH (B U V : ℝ) := ⌊V/(2*B*U)⌋₊

structure BoxScale (B U V : ℝ) (P q r : ℕ) : Prop where
  base : 1 ≤ B
  wide : B^8 ≤ U
  tall : 4*B^9*U ≤ V
  lower : B^8 ≤ (r:ℝ)
  upper : B^9*r ≤ U*V
  height : (q:ℝ)*P ≤ B
  logcost : (1 + log (17*P*V:ℝ))^3 ≤ B^2

variable {B U V : ℝ} {P q r : ℕ}

theorem BoxScale.bounds (h : BoxScale B U V P q r) :
    0 < U ∧ U ≤ V ∧
    16*U < (boxN U:ℝ) ∧ (boxN U:ℝ) ≤ 17*U ∧
    V < U*boxT U V ∧ (boxT U V:ℝ)*U ≤ 2*V ∧
    V ≤ 4*B*U*boxH B U V ∧ 2*B*U*boxH B U V ≤ V := by
  have hb : 0 < B := zero_lt_one.trans_le h.base
  have hu : 1 ≤ U := (one_le_pow₀ h.base).trans h.wide
  have hu' := zero_lt_one.trans_le hu
  have hv : 4*B*U ≤ V := by
    apply le_trans _ h.tall
    gcongr
    exact le_self_pow₀ h.base (by decide)
  have huv : U ≤ V := by nlinarith [mul_le_mul_of_nonneg_right h.base hu'.le]
  have hv' := hu'.trans_le huv
  have hn : (boxN U:ℝ) = (⌊16*U⌋₊:ℝ) + 1 := by simp [boxN]
  have ht : (boxT U V:ℝ) = (⌊V/U⌋₊:ℝ) + 1 := by simp [boxT]
  rw [hn,ht]
  refine ⟨hu',huv,Nat.lt_floor_add_one _,?_,?_,?_,?_,?_⟩
  · linarith [Nat.floor_le (show 0 ≤ 16*U by positivity)]
  · rw [mul_comm]
    exact (div_lt_iff₀ hu').mp (Nat.lt_floor_add_one _)
  · have h1 := (le_div_iff₀ hu').mp (Nat.floor_le (show 0 ≤ V/U by positivity))
    linarith
  · have h1 := (div_lt_iff₀ (show 0 < 2*B*U by positivity)).mp
      (Nat.lt_floor_add_one (V/(2*B*U)))
    unfold boxH
    linarith
  · rw [mul_comm]
    exact (le_div_iff₀ (show 0 < 2*B*U by positivity)).mp
      (Nat.floor_le (show 0 ≤ V/(2*B*U) by positivity))

theorem BoxScale.toBudget (h : BoxScale B U V P q r) :
    Budget B P q (boxH B U V) r (boxN U) (boxT U V) := by
  obtain ⟨hu,huv,hn,hn',ht,_,hh,hh'⟩ := h.bounds
  have hb := zero_lt_one.trans_le h.base
  have hv := hu.trans_le huv
  have hlarge : B^8 ≤ (boxH B U V:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*B*U by positivity)
    linarith [h.tall]
  have hhp := (show 0 < B^8 by positivity).trans_le hlarge
  have hnp : 0 < (boxN U:ℝ) := by linarith
  refine ⟨h.base,?_,hlarge,by linarith [h.wide],h.lower,?_,h.height,?_⟩
  · apply le_of_mul_le_mul_left _ hu
    linarith
  · apply le_of_mul_le_mul_left _ hb
    calc
      _ = B^9*r := by ring
      _ ≤ U*V := h.upper
      _ ≤ U*(4*B*U*boxH B U V) := mul_le_mul_of_nonneg_left hh hu.le
      _ = B*((boxH B U V:ℝ)*(2*U)^2) := by ring
      _ ≤ _ := by gcongr; linarith
  · rcases eq_zero_or_pos P with hp|hp
    · simpa [hp] using (one_le_pow₀ h.base : 1 ≤ B^2)
    apply le_trans _ h.logcost
    apply pow_le_pow_left₀ (add_nonneg zero_le_one (log_natCast_nonneg _))
    apply add_le_add_right
    apply Real.log_le_log (by push_cast; positivity)
    push_cast
    have hx : U*boxH B U V ≤ V := by
      nlinarith [mul_le_mul_of_nonneg_right h.base (show 0 ≤ U*boxH B U V by positivity)]
    calc
      _ ≤ (P:ℝ)*boxH B U V*(17*U) := by gcongr
      _ = 17*P*(U*boxH B U V:ℝ) := by ring
      _ ≤ _ := by gcongr


theorem real_rectangular_path_bound {ι : Type*} {W : ℕ} {a : ℤ} {α : ℝ}
    (J : Finset ι) (D : ι → PathEdge) (hD : ∀ i ∈ J, BoundedEdge q W (D i))
    (hne : ∃ p, pathSlope J D p ≠ 0)
    (h : BoxScale B U V (8*J.card*q*W^2) q r)
    (hq : 0 < q) (hcop : IsCoprime (r:ℤ) a)
    (herr : |α - (a:ℝ) / r| ≤ 1 / (r:ℝ)^2)
    (S Z : Finset Point) (R : Point → Finset Point)
    (hS : ∀ p ∈ S, U ≤ p.1 ∧ (p.1:ℝ) ≤ 16*U ∧ 0 ≤ p.2 ∧ p.2 < p.1)
    (hz : ∀ p ∈ S, ∀ z ∈ Z, 0 ≤ dotV p z)
    (hR : ∀ p ∈ S, ∀ t, t ∈ R p ↔ unitRow p t ∧ vertical Z V t)
    (w : Point → ℂ) (hw : ∀ p ∈ S, ‖w p‖ ≤ 1) :
    ‖∑ p ∈ S, w p * ∑ t ∈ R p, e (α * pathPhase J D p t 0)‖ ≤ 173400 * U*V/B := by
  obtain ⟨hu,huv,hn,hn',ht,ht',_,_⟩ := h.bounds
  have hbox : ∀ p ∈ S, InBox (boxN U) p := by
    intro p hp
    obtain ⟨hu',h16,hc,hcu⟩ := hS p hp
    have hpn : p.1 < (boxN U:ℤ) := by exact_mod_cast h16.trans_lt hn
    exact ⟨hc.trans hcu.le,hpn,hc,hcu.trans hpn⟩
  have hbig : 8 ≤ boxH B U V * boxN U := by
    have hh : 1 ≤ boxH B U V := by
      exact_mod_cast (show (1:ℝ) ≤ boxH B U V from (one_le_pow₀ h.base).trans h.toBudget.hlarge)
    have hu1 := (one_le_pow₀ h.base).trans h.wide
    have hn8 : 8 ≤ boxN U := by exact_mod_cast (show (8:ℝ) ≤ boxN U by linarith)
    exact hn8.trans (Nat.le_mul_of_pos_left _ hh)
  apply le_trans (rectangular_path_bound J D hD hne h.toBudget hq hcop herr hbig S Z R hbox
    hu (fun p hp => (hS p hp).1) ht hz hR w hw)
  apply div_le_div_of_nonneg_right _ (zero_le_one.trans h.base)
  calc
    _ ≤ 300*(17*U)^2*boxT U V := by gcongr
    _ = 86700*U*((boxT U V:ℝ)*U) := by ring
    _ ≤ 86700*U*(2*V) := by gcongr
    _ = _ := by ring

end SmoothPred.D5
end
end


section
open Real Finset Filter
open scoped Topology
noncomputable section
namespace SmoothPred.D5

private theorem shrink {a b C c : ℝ} (hab : a < b) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, C*L^a ≤ c*L^b := by
  have ht : Tendsto (fun L : ℝ => C*L^(a-b)) atTop (𝓝 (0:ℝ)) := by
    simpa only [neg_sub,mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).const_mul C
  filter_upwards [ht.eventually (Iio_mem_nhds hc),eventually_gt_atTop (0:ℝ)] with L hs hL
  have h := mul_le_mul_of_nonneg_right hs.le (rpow_nonneg hL.le b)
  rw [mul_assoc,← rpow_add hL,sub_add_cancel] at h
  exact h



theorem eventually_box_scales {θ δ : ℝ} (hθ : 0 < θ) (ht : θ < 1)
    (hd : 0 < δ) (C A : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (U V : ℝ) (P q r : ℕ),
      0 < q → exp (δ*L) ≤ U → exp (L^(9*θ/10)/2)*U ≤ V →
      exp (L-A) ≤ U*V → V ≤ exp (2*L) →
      exp (L^θ) ≤ (r:ℝ) → (r:ℝ) ≤ exp (L-L^θ) →
      (q:ℝ)*P ≤ exp (C*L^(72*θ/100)) →
      BoxScale (exp (L^(85*θ/100))) U V P q r := by
  let d := 85*θ/100
  have hd0 : 0 < d := by unfold d; positivity
  have hd1 : d < 1 := by unfold d; linarith
  have hdt : d < θ := by unfold d; linarith
  have hd9 : d < 9*θ/10 := by unfold d; linarith
  have hd7 : 72*θ/100 < d := by unfold d; linarith
  have hl : ∀ᶠ L : ℝ in atTop, ‖Real.log L‖ ≤ (1/3:ℝ)*‖L^d‖ :=
    (isLittleO_log_rpow_atTop hd0).def (by norm_num)
  filter_upwards [shrink (C:=8) hd1 hd, shrink (C:=9) hd9 (show (0:ℝ)<1/4 by norm_num),
    shrink (C:=9) hdt (show (0:ℝ)<1/2 by norm_num),
    shrink (C:=C) hd7 (show (0:ℝ)<1 by norm_num),
    shrink (C:=1) hd1 (show (0:ℝ)<1 by norm_num),
    shrink (C:=A) hθ (show (0:ℝ)<1/2 by norm_num),
    shrink (C:=log 4) (show (0:ℝ)<9*θ/10 by positivity) (show (0:ℝ)<1/4 by norm_num),
    hl,eventually_ge_atTop (30:ℝ)] with L hu hv hr hc hdL ha h4 hlog hL
  simp only [rpow_zero,rpow_one,one_mul] at hu hc hdL ha h4
  have hLp : 0 < L := by linarith
  have hx : 0 ≤ L^d := by positivity
  intro U V P q r hq hU hV hUV hV' hrl hru hp
  have hu0 := (exp_pos _).trans_le hU
  have hv0 := lt_of_lt_of_le (by positivity) hV
  change BoxScale (exp (L^d)) U V P q r
  refine ⟨one_le_exp hx,?_,?_,?_,?_,hp.trans (exp_le_exp.mpr hc),?_⟩
  · rw [← Real.exp_nat_mul]
    apply le_trans _ hU
    exact exp_le_exp.mpr (by norm_num; linarith)
  · apply le_trans _ hV
    apply mul_le_mul_of_nonneg_right _ hu0.le
    rw [← Real.exp_nat_mul, ← Real.exp_log (show (0:ℝ)<4 by norm_num), ← Real.exp_add]
    exact exp_le_exp.mpr (by norm_num; linarith)
  · rw [← Real.exp_nat_mul]
    exact (exp_le_exp.mpr (by norm_num; linarith : (↑(8:ℕ):ℝ)*L^d ≤ L^θ)).trans hrl
  · apply le_trans _ hUV
    apply le_trans (mul_le_mul_of_nonneg_left hru (by positivity))
    rw [← Real.exp_nat_mul,← Real.exp_add]
    exact exp_le_exp.mpr (by norm_num; linarith)
  · rcases eq_zero_or_pos P with hp0|hp0
    · simpa [hp0] using (one_le_pow₀ (one_le_exp hx) : 1 ≤ exp (L^d)^2)
    have hp1 : (P:ℝ) ≤ exp L := by
      have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
      exact (le_mul_of_one_le_left (Nat.cast_nonneg P) hq1).trans
        (hp.trans (exp_le_exp.mpr (hc.trans hdL)))
    have hh : log (17*P*V:ℝ) ≤ log 17 + L + 2*L := by
      have hle : (17*P*V:ℝ) ≤ 17*exp L*exp (2*L) := by gcongr
      apply le_trans (Real.log_le_log (by positivity) hle)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        log_exp,log_exp]
    have hf : 1 + log (17*P*V:ℝ) ≤ L^2 := by
      nlinarith [log_le_sub_one_of_pos (show (0:ℝ)<17 by norm_num)]
    have hpoly : (L^2)^3 ≤ exp (L^d)^2 := by
      simp only [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg (log_nonneg
        (show 1 ≤ L by linarith))] at hlog
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow,Real.log_pow,Real.log_pow,Real.log_exp]
      norm_num
      linarith
    exact le_trans ((show Odd 3 by decide).pow_le_pow.mpr hf) hpoly

end SmoothPred.D5
end
end


section
open Filter
open scoped Topology

namespace SmoothPred




theorem stretched_exp_absorbs_moment {σ γ β E K C c : ℝ}
    (hσ : σ < β) (hγ : γ < β)
    (hE : 0 ≤ E) (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 < c)
    (N : ℝ → ℝ) (hN : ∀ᶠ L in atTop, N L ≤ K * L^σ) :
    ∀ᶠ L in atTop,
      Real.exp (C * L^γ) * Real.exp (-(c * L^β)) ≤
        Real.exp (-(E * N L * Real.log L)) := by
  let ε₁ := c/(4*(C+1))
  let ε₂ := c/(4*(E*K+1))
  have hε₁ : 0 < ε₁ := div_pos hc (by positivity)
  have hε₂ : 0 < ε₂ := div_pos hc (by positivity)
  have hCε : C*ε₁ ≤ c/4 := by
    dsimp [ε₁]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 4*(C+1))]
    nlinarith
  have hEKε : (E*K)*ε₂ ≤ c/4 := by
    dsimp [ε₂]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 4*(E*K+1))]
    nlinarith
  have hpow : Tendsto (fun L : ℝ => L^(γ-β)) atTop (𝓝 (0:ℝ)) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hγ)
  have hsmall₁ : ∀ᶠ L in atTop, L^(γ-β) < ε₁ :=
    hpow.eventually (Iio_mem_nhds hε₁)
  have hsmall₂ : ∀ᶠ L in atTop,
      ‖Real.log L‖ ≤ ε₂ * ‖L^(β-σ)‖ :=
    (isLittleO_log_rpow_atTop (sub_pos.mpr hσ)).def hε₂
  filter_upwards [hN,hsmall₁,hsmall₂,eventually_ge_atTop (1:ℝ)] with L hNL h1 h2 hL
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hLog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hβ : 0 ≤ L^β := Real.rpow_nonneg hLp.le _
  have hp₁ : L^γ ≤ ε₁ * L^β := by
    have h := mul_le_mul_of_nonneg_right h1.le hβ
    rw [← Real.rpow_add hLp, sub_add_cancel] at h
    exact h
  have hp₂ : Real.log L ≤ ε₂ * L^(β-σ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hLog,
      abs_of_nonneg (Real.rpow_nonneg hLp.le (β-σ))] using h2
  have hb₁ : C*L^γ ≤ (c/4)*L^β := calc
    _ ≤ C*(ε₁*L^β) := mul_le_mul_of_nonneg_left hp₁ hC
    _ = (C*ε₁)*L^β := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCε hβ
  have hb₂ : E*N L*Real.log L ≤ (c/4)*L^β := calc
    _ ≤ E*(K*L^σ)*Real.log L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNL hE) hLog
    _ ≤ E*(K*L^σ)*(ε₂*L^(β-σ)) := mul_le_mul_of_nonneg_left hp₂
      (mul_nonneg hE (mul_nonneg hK (Real.rpow_nonneg hLp.le _)))
    _ = ((E*K)*ε₂)*(L^σ*L^(β-σ)) := by ring
    _ = ((E*K)*ε₂)*L^β := by rw [← Real.rpow_add hLp, add_sub_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right hEKε hβ
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [hb₁,hb₂,show 0 ≤ c*L^β from mul_nonneg hc.le hβ]


theorem weighted_mass_absorbs_moment {σ γ β E K C c : ℝ}
    (hσ : σ < β) (hγ : γ < β)
    (hE : 0 ≤ E) (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 < c)
    (N A B : ℝ → ℝ) (hN : ∀ᶠ L in atTop, N L ≤ K * L^σ)
    (hA : ∀ᶠ L in atTop, A L ≤ Real.exp (C * L^γ))
    (hB : ∀ᶠ L in atTop, 0 ≤ B L ∧ B L ≤ Real.exp (-(c * L^β))) :
    ∀ᶠ L in atTop, A L*B L ≤ Real.exp (-(E*N L*Real.log L)) := by
  filter_upwards [hA,hB,stretched_exp_absorbs_moment hσ hγ hE hK hC hc N hN] with L ha hb ht
  exact (mul_le_mul ha hb.2 hb.1 (Real.exp_pos _).le).trans ht




theorem eventually_segment_prefactor {γ σ C a k : ℝ}
    (hγ : γ < σ) (hC : 0 ≤ C) (ha : 0 < a) (hk : 0 < k)
    (R : ℝ → ℝ) (hR : ∀ᶠ L in atTop, a*L^σ ≤ R L) :
    ∀ᶠ L in atTop, Real.exp (C*L^γ) ≤ L^(k*R L) := by
  let ε := k*a/(C+1)
  have hε : 0 < ε := div_pos (mul_pos hk ha) (by positivity)
  have hsmall : ∀ᶠ L in atTop, L^(γ-σ) < ε := by
    have h : Tendsto (fun L : ℝ => L^(γ-σ)) atTop (𝓝 (0:ℝ)) := by
      simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hγ)
    exact h.eventually (Iio_mem_nhds hε)
  filter_upwards [hR,hsmall,eventually_ge_atTop (Real.exp 1)] with L hLR hLs hL
  have hLp : 0 < L := (Real.exp_pos 1).trans_le hL
  have hLog : 1 ≤ Real.log L := by
    simpa using Real.log_le_log (Real.exp_pos 1) hL
  have hσ : 0 ≤ L^σ := Real.rpow_nonneg hLp.le _
  have h1 := mul_le_mul_of_nonneg_right hLs.le hσ
  rw [← Real.rpow_add hLp, sub_add_cancel] at h1
  have hCe : C*ε ≤ k*a := by
    dsimp [ε]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < C+1)]
    nlinarith [mul_nonneg hk.le ha.le]
  have hr0 : 0 ≤ R L := (mul_nonneg ha.le hσ).trans hLR
  rw [Real.rpow_def_of_pos hLp (k*R L)]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ C*(ε*L^σ) := mul_le_mul_of_nonneg_left h1 hC
    _ = (C*ε)*L^σ := by ring
    _ ≤ (k*a)*L^σ := mul_le_mul_of_nonneg_right hCe hσ
    _ = k*(a*L^σ) := by ring
    _ ≤ k*R L := mul_le_mul_of_nonneg_left hLR hk.le
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hLog (mul_nonneg hk.le hr0)




theorem trace_pairing_log_saving {L S B F K D b f k E : ℝ} {R : ℕ}
    (hL : 1 ≤ L) (hR : 2 ≤ R)
    (hS : 0 ≤ S) (_hB : 0 ≤ B) (hF : 0 ≤ F) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hf : 0 ≤ f)
    (hB' : B ≤ L^b) (hF' : F ≤ L^f) (hK' : K ≤ L^((R:ℝ)*k))
    (hD' : D ≤ L^(-(2*(R:ℝ)*E)))
    (hp : S^2 ≤ B*F^(2-(1:ℝ)/R)*(K*D)^((1:ℝ)/R)) :
    S ≤ L^(b/2+f+k/2-E) := by
  let p := (1:ℝ)/R
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hRp : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hp0 : 0 ≤ p := div_nonneg zero_le_one hRp.le
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [div_le_iff₀ hRp, one_mul]
    exact_mod_cast (show 1 ≤ R by omega)
  have hf1 : F^(2-p) ≤ L^(2*f) := by
    calc
      _ ≤ (L^f)^(2-p) := Real.rpow_le_rpow hF hF' (by linarith)
      _ = L^(f*(2-p)) := (Real.rpow_mul hLp.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by nlinarith [mul_nonneg hf hp0])
  have hk1 : (K*D)^p ≤ L^(k-2*E) := by
    have hKD : K*D ≤ L^((R:ℝ)*k+(-(2*(R:ℝ)*E))) := by
      rw [Real.rpow_add hLp]
      exact mul_le_mul hK' hD' hD (Real.rpow_nonneg hLp.le _)
    calc
      _ ≤ (L^((R:ℝ)*k+(-(2*(R:ℝ)*E))))^p :=
        Real.rpow_le_rpow (mul_nonneg hK hD) hKD hp0
      _ = L^(((R:ℝ)*k+(-(2*(R:ℝ)*E)))*p) := (Real.rpow_mul hLp.le _ _).symm
      _ = _ := by
        congr 1
        dsimp [p]
        field_simp [hRp.ne']; ring
  apply (sq_le_sq₀ hS (Real.rpow_nonneg hLp.le _)).mp
  calc
    _ ≤ B*F^(2-p)*(K*D)^p := hp
    _ ≤ L^b * L^(2*f) * L^(k-2*E) := by
      refine mul_le_mul ?_ hk1 (Real.rpow_nonneg (mul_nonneg hK hD) _) (by positivity)
      exact mul_le_mul hB' hf1 (Real.rpow_nonneg hF _) (Real.rpow_nonneg hLp.le _)
    _ = L^(b+2*f+(k-2*E)) := by rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
    _ = _ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hLp.le]
      congr 1
      push_cast
      ring

end SmoothPred
end


section
open Real Finset Filter
noncomputable section
namespace SmoothPred.D5



structure PathData where
  J : Finset ℕ
  D : ℕ → PathEdge
  q : ℕ
  W : ℕ
  S : Finset Point
  Z : Finset Point
  R : Point → Finset Point
  w : Point → ℂ

def PathData.rootSum (d : PathData) (α : ℝ) : ℂ :=
  ∑ p ∈ d.S, d.w p * ∑ t ∈ d.R p, e (α * pathPhase d.J d.D p t 0)

structure PathData.Admissible (d : PathData) (U V Y : ℝ) : Prop where
  pos : 0 < d.q
  edges : ∀ j ∈ d.J, BoundedEdge d.q d.W (d.D j)
  nonzero : ∃ p, pathSlope d.J d.D p ≠ 0
  height : (d.q:ℝ)*(↑(8*d.J.card*d.q*d.W^2:ℕ):ℝ) ≤ Y
  first : ∀ p ∈ d.S, U ≤ p.1 ∧ (p.1:ℝ) ≤ 16*U ∧ 0 ≤ p.2 ∧ p.2 < p.1
  horizontal : ∀ p ∈ d.S, ∀ z ∈ d.Z, 0 ≤ dotV p z
  second : ∀ p ∈ d.S, ∀ t, t ∈ d.R p ↔ unitRow p t ∧ vertical d.Z V t
  row : ∀ p ∈ d.S, ‖d.w p‖ ≤ 1




theorem eventually_nonzero_family {ι : Type*} {θ δ E K C : ℝ}
    (hθ : 0 < θ) (ht : θ < 1) (hd : 0 < δ)
    (he : 0 ≤ E) (hk : 0 ≤ K) (hc : 0 ≤ C) (A : ℝ)
    (N : ℝ → ℝ) (hN : ∀ᶠ L in atTop, N L ≤ K*L^(θ/2)) :
    ∀ᶠ L : ℝ in atTop, ∀ (U V α : ℝ) (a : ℤ) (r : ℕ),
      exp (δ*L) ≤ U → exp (L^(9*θ/10)/2)*U ≤ V →
      exp (L-A) ≤ U*V → V ≤ exp (2*L) →
      exp (L^θ) ≤ (r:ℝ) → (r:ℝ) ≤ exp (L-L^θ) →
      IsCoprime (r:ℤ) a → |α - (a:ℝ)/r| ≤ 1/(r:ℝ)^2 →
      ∀ (I : Finset ι) (d : ι → PathData) (ω : ι → ℂ),
        (∀ i ∈ I, (d i).Admissible U V (exp (C*L^(72*θ/100)))) →
        (∑ i ∈ I, ‖ω i‖) ≤ exp (C*L^(72*θ/100)) →
        ‖(∑ i ∈ I, ω i * (d i).rootSum α) / ((U*V:ℝ):ℂ)‖ ≤
          exp (-(E*N L*log L)) := by
  have hmoment := SmoothPred.stretched_exp_absorbs_moment
    (show θ/2 < 85*θ/100 by linarith) (show 72*θ/100 < 85*θ/100 by linarith)
    he hk hc (show (0:ℝ)<1/2 by norm_num) N hN
  have hlarge := (tendsto_rpow_atTop (show 0 < 85*θ/100 by positivity)).eventually_ge_atTop
    (2*log 173400)
  filter_upwards [eventually_box_scales hθ ht hd C A,hmoment,hlarge] with L hs hm hl
  intro U V α a r hu hv huv hv' hr hr' hcop herr I d ω hdata hω
  have hp := (exp_pos _).trans_le huv
  let B := exp (L^(85*θ/100))
  have hb : 0 < B := exp_pos _
  have hbound : ∀ i ∈ I, ‖(d i).rootSum α‖ ≤ 173400*U*V/B := by
    intro i hi
    have h := hdata i hi
    have hbox := hs U V _ _ r h.pos hu hv huv hv' hr hr' h.height
    exact real_rectangular_path_bound (d i).J (d i).D h.edges h.nonzero hbox h.pos
      hcop herr (d i).S (d i).Z (d i).R h.first h.horizontal h.second (d i).w h.row
  have hconst : 173400/B ≤ exp (-(1/2*L^(85*θ/100))) := by
    unfold B
    rw [div_le_iff₀ (exp_pos _), ← exp_add, ← Real.log_le_iff_le_exp (by norm_num)]
    linarith
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp]
  calc
    _ ≤ ∑ i ∈ I, ‖ω i * (d i).rootSum α‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ I, ‖ω i‖ * (173400*U*V/B) := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound i hi) (norm_nonneg _)
    _ = (∑ i ∈ I, ‖ω i‖) * (173400/B) * (U*V) := by rw [← Finset.sum_mul]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hp.le
      exact (mul_le_mul hω hconst (by positivity) (exp_pos _).le).trans hm

end SmoothPred.D5
end
end


section
open Real Finset
noncomputable section
namespace SmoothPred.D5

def crossV (z w : Point) : ℤ := z.1*w.2-z.2*w.1

theorem slope_step {p z w : Point} {U b H : ℝ} (hu : 0 < U)
    (hp : U ≤ p.1) (hp' : (p.1:ℝ) ≤ b*U)
    (hz : U ≤ dotV p z) (hw : U ≤ dotV p w)
    (hd : |(crossV z w:ℝ)| ≤ H) :
    |(w.2:ℝ)/dotV p w - (z.2:ℝ)/dotV p z| ≤ b*H/U := by
  have hz' := hu.trans_le hz
  have hw' := hu.trans_le hw
  have hp0 := hu.trans_le hp
  have h : (w.2:ℝ)*dotV p z - (z.2:ℝ)*dotV p w = p.1*(crossV z w:ℝ) := by
    simp only [dotV,crossV,Int.cast_sub,Int.cast_mul]
    ring
  rw [div_sub_div _ _ hw'.ne' hz'.ne',mul_comm (dotV p w) (z.2:ℝ),h,abs_div,abs_mul,abs_of_pos hp0,
    abs_of_pos (mul_pos hw' hz')]
  calc
    _ ≤ (b*U*H)/(U*U) := by
      have h0 := (abs_nonneg _).trans hd
      have hb := hp0.trans_le hp'
      apply div_le_div₀ (mul_nonneg hb.le h0) (mul_le_mul hp' hd (abs_nonneg _) hb.le) <;> first | positivity | exact mul_le_mul hw hz hu.le hw'.le
    _ = _ := by field_simp

theorem column_height {p : Point} {U b H : ℝ} {n : ℕ} (z : ℕ → Point)
    (hu : 0 < U) (hb : 1 ≤ b) (hH : 0 ≤ H)
    (hp : U ≤ p.1) (hp' : (p.1:ℝ) ≤ b*U)
    (hc : 0 ≤ p.2) (hcu : p.2 < p.1) (hz0 : z 0 = (1,0))
    (hz : ∀ j ≤ n, U ≤ dotV p (z j) ∧ dotV p (z j) ≤ b*U)
    (hd : ∀ j < n, |(crossV (z j) (z (j+1)):ℝ)| ≤ H)
    (j : ℕ) (hj : j ≤ n) :
    |((z j).1:ℝ)| ≤ b + b^2*n*H ∧ |((z j).2:ℝ)| ≤ b^2*n*H := by
  have hb0 := zero_lt_one.trans_le hb
  have hsl : ∀ k ≤ n, |((z k).2:ℝ)/dotV p (z k)| ≤ k*(b*H/U) := by
    intro k hk
    induction k with
    | zero => simp [hz0]
    | succ k ih =>
      have hk' : k < n := hk
      have ht := slope_step hu hp hp' (hz k hk'.le).1 (hz (k+1) hk).1 (hd k hk')
      rw [Nat.cast_succ,add_mul,one_mul]
      rw [add_comm ((k:ℝ)*(b*H/U))]
      exact (show ∀ x y : ℝ, |x| ≤ |x-y| + |y| from fun x y => by simpa using abs_add_le (x-y) y) _ _ |>.trans (add_le_add ht (ih hk'.le))
  have hpos := hu.trans_le (hz j hj).1
  have hy : |((z j).2:ℝ)| ≤ b^2*n*H := by
    have hh := hsl j hj
    rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos] at hh
    calc
      _ ≤ _ := hh
      _ ≤ (n:ℝ)*(b*H/U)*(b*U) := by gcongr; exact (hz j hj).2
      _ = _ := by field_simp
  refine ⟨?_,hy⟩
  have hpu := hu.trans_le hp
  have hcc : (0:ℝ) ≤ p.2 := by exact_mod_cast hc
  have hcp : (p.2:ℝ) ≤ p.1 := by exact_mod_cast hcu.le
  apply le_of_mul_le_mul_left _ hpu
  rw [← abs_of_pos hpu,← abs_mul]
  have hrew : (p.1:ℝ)*(z j).1 = dotV p (z j) - p.2*((z j).2:ℝ) := by unfold dotV; ring
  rw [hrew,abs_of_pos hpu]
  apply le_trans (abs_sub _ _)
  rw [abs_of_pos hpos,abs_mul,abs_of_nonneg hcc,mul_add]
  exact add_le_add ((hz j hj).2.trans (by rw [mul_comm]; gcongr))
    (mul_le_mul hcp hy (abs_nonneg _) hpu.le)

def labelProd (S : Finset ℕ) := ∏ a ∈ S, a

def consecutive (z : ℕ → Point) (G : ℕ → Finset ℕ) (j : ℕ) : PathEdge :=
  ⟨z j, z (j+1), labelProd (G j), labelProd (G (j+1))⟩

theorem consecutive_edges {p : Point} {U b H : ℝ} {n W : ℕ} (z : ℕ → Point)
    (hu : 0 < U) (hb : 1 ≤ b) (hH : 0 ≤ H)
    (hp : U ≤ p.1) (hp' : (p.1:ℝ) ≤ b*U)
    (hc : 0 ≤ p.2) (hcu : p.2 < p.1) (hz0 : z 0 = (1,0))
    (hz : ∀ j ≤ n, U ≤ dotV p (z j) ∧ dotV p (z j) ≤ b*U)
    (hd : ∀ j < n, |(crossV (z j) (z (j+1)):ℝ)| ≤ H)
    (hW : b + b^2*n*H ≤ W)
    (S : Finset ℕ) (G : ℕ → Finset ℕ) (hG : ∀ j ≤ n, G j ⊆ S) :
    ∀ i ∈ range n, BoundedEdge (labelProd S) W (consecutive z G i) := by
  have hcoord : ∀ j ≤ n, (z j).1.natAbs ≤ W ∧ (z j).2.natAbs ≤ W := by
    intro j hj
    have h := column_height z hu hb hH hp hp' hc hcu hz0 hz hd j hj
    have cv : ∀ t : ℤ, |(t:ℝ)| ≤ W → t.natAbs ≤ W := by
      intro t ht
      apply Int.ofNat_le.mp
      rw [Int.natCast_natAbs]
      exact_mod_cast ht
    exact ⟨cv _ (h.1.trans hW),cv _ (by linarith [h.2])⟩
  have hdiv : ∀ j ≤ n, labelProd (G j) ∣ labelProd S :=
    fun j hj => Finset.prod_dvd_prod_of_subset (G j) S (fun a => a) (hG j hj)
  intro i hi
  have hi' := mem_range.mp hi
  exact ⟨hdiv i hi'.le,hdiv (i+1) hi',(hcoord i hi'.le).1,(hcoord i hi'.le).2,
    hcoord (i+1) hi'⟩

end SmoothPred.D5
end
end

end


section
section
open Real Finset
noncomputable section
namespace SmoothPred.D5



abbrev Code (n W K M P : ℕ) :=
  (Fin n → Fin (2*W+1) × Fin (2*W+1)) × (Fin K → Fin M → Fin P) ×
  (Fin n → Fin K → Fin M × Fin P)

variable {ι : Type*} {n W K M P : ℕ}

theorem code_bound (I : Finset ι) (c : ι → Code n W K M P) (hinj : Set.InjOn c I) :
    I.card ≤ ((2*W+1)*(2*W+1))^n * ((P^M)^K * ((M*P)^K)^n) := by
  classical
  have h := card_le_univ (I.image c)
  rw [card_image_of_injOn hinj] at h
  simpa only [Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using h



def pathWeight (K M n : ℕ) (V : Fin K → ℝ) (d : ℝ) (D : Fin n → ℝ) (η : ℂ) : ℂ :=
  η * (((∏ i, (V i)⁻¹)^M * ∏ j, (((M:ℝ)^K)⁻¹ * (∏ i, (V i)⁻¹) * (d/D j)) : ℝ):ℂ)

theorem path_weight_bound {V : Fin K → ℝ} {d R : ℝ} {D : Fin n → ℝ} {η : ℂ}
    (hη : ‖η‖ ≤ 1) (hV : ∀ i, 0 < V i) (hR : (∏ i, (V i)⁻¹) ≤ R)
    (hd : 0 < d) (hD : ∀ j, d ≤ D j) (hM : 0 < M) :
    ‖pathWeight K M n V d D η‖ ≤ R^M * ((((M:ℝ)^K)⁻¹ * R)^n) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hv : 0 < ∏ i, (V i)⁻¹ := prod_pos fun i _ => inv_pos.mpr (hV i)
  have hr := hv.trans_le hR
  have hx : ∀ j, 0 < D j := fun j => hd.trans_le (hD j)
  have hw : ∀ j, 0 ≤ ((M:ℝ)^K)⁻¹ * (∏ i, (V i)⁻¹) * (d/D j) :=
    fun j => mul_nonneg (by positivity) (div_nonneg hd.le (hx j).le)
  unfold pathWeight
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (pow_nonneg hv.le M) (prod_nonneg fun j _ => hw j))]
  apply le_trans (mul_le_of_le_one_left (mul_nonneg (pow_nonneg hv.le M) (prod_nonneg fun j _ => hw j)) hη)
  apply mul_le_mul (pow_le_pow_left₀ hv.le hR M) _ (prod_nonneg fun j _ => hw j) (by positivity)
  apply le_trans (Finset.prod_le_prod₀ (fun j _ => hw j) (g := fun _ => ((M:ℝ)^K)⁻¹ * R) ?_)
  · simp
  · intro j _
    exact (mul_le_of_le_one_right (by positivity) ((div_le_one (hx j)).mpr (hD j))).trans
      (mul_le_mul_of_nonneg_left hR (by positivity))


theorem total_weight_bound
    (I : Finset ι) (c : ι → Code n W K M P) (hinj : Set.InjOn c I)
    {V : Fin K → ℝ} {d R : ℝ} (D : ι → Fin n → ℝ) (η : ι → ℂ)
    (hη : ∀ i ∈ I, ‖η i‖ ≤ 1) (hV : ∀ i, 0 < V i) (hR : (∏ i, (V i)⁻¹) ≤ R)
    (hd : 0 < d) (hD : ∀ i ∈ I, ∀ j, d ≤ D i j) (hM : 0 < M) :
    (∑ i ∈ I, ‖pathWeight K M n V d (D i) (η i)‖) ≤
      (2*W+1:ℝ)^(2*n) * ((P:ℝ)^(K*(M+n))) * R^(M+n) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hr : 0 < R := lt_of_lt_of_le (prod_pos fun i _ => inv_pos.mpr (hV i)) hR
  have hc := code_bound I c hinj
  have hmass := sum_le_card_nsmul I (fun i => ‖pathWeight K M n V d (D i) (η i)‖)
    _ (fun i hi => path_weight_bound (hη i hi) hV hR hd (hD i hi) hM)
  rw [nsmul_eq_mul] at hmass
  apply hmass.trans
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc) (by positivity))
  push_cast
  rw [pow_mul, sq, mul_add K, pow_add, pow_add R, mul_pow (M:ℝ), mul_pow ((M:ℝ)^K)⁻¹, inv_pow,
    ← pow_mul (P:ℝ) M, mul_comm M K, pow_mul (P:ℝ) K n, mul_pow ((M:ℝ)^K)]
  field_simp
  exact le_rfl

end SmoothPred.D5
end
end


section
open Real Finset
noncomputable section
namespace SmoothPred.D5

variable {n W K M P : ℕ} {C A B R : ℝ}



structure PathCost (n W K M P : ℕ) (R C A B : ℝ) : Prop where
  ca : 1 ≤ A
  cb : 0 ≤ C*B
  len : (M:ℝ)+n ≤ 5*A
  count : (8:ℝ)*n ≤ exp (C*B)
  width : 2*(W:ℝ)+1 ≤ exp (C*B)
  alphabet : (P:ℝ) ≤ exp (C*B)
  mass : R ≤ exp (C*B)

def jointCost (K : ℕ) (C A B : ℝ) := exp ((20+10*(K:ℝ))*C*(A*B))

theorem PathCost.mass_bound (h : PathCost n W K M P R C A B) (hr : 0 ≤ R) :
    (2*W+1:ℝ)^(2*n) * ((P:ℝ)^(K*(M+n))) * R^(M+n) ≤ jointCost K C A B := by
  have hn : (n:ℝ) ≤ 5*A := by linarith [h.len,Nat.cast_nonneg (α:=ℝ) M]
  have ha := zero_le_one.trans h.ca
  refine le_trans (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) h.width (2*n))
    (pow_le_pow_left₀ (by positivity) h.alphabet (K*(M+n))) (by positivity) (by positivity))
    (pow_le_pow_left₀ hr h.mass (M+n)) (by positivity) (by positivity)) ?_
  unfold jointCost
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
  apply exp_le_exp.mpr
  push_cast
  have hx := mul_le_mul_of_nonneg_right h.len h.cb
  have hy := mul_le_mul_of_nonneg_right hn h.cb
  have hz := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) K)
  have ht := mul_nonneg ha h.cb
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) ht]

theorem PathCost.height_bound (h : PathCost n W K M P R C A B)
    (S : Finset ℕ) (hs : S.card ≤ K*(M+n)) (hp : ∀ p ∈ S, p ≤ P) :
    (labelProd S:ℝ)*(↑(8*n*labelProd S*W^2:ℕ):ℝ) ≤ jointCost K C A B := by
  have hq : (labelProd S:ℝ) ≤ exp ((K:ℝ)*(M+n)*(C*B)) := by
    unfold labelProd
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _p ∈ S, exp (C*B) :=
        prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
          (fun p hps => le_trans (Nat.cast_le.mpr (hp p hps)) h.alphabet)
      _ = exp ((S.card:ℝ)*(C*B)) := by rw [prod_const,← exp_nat_mul]
      _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) h.cb)
  have hw : (W:ℝ) ≤ exp (C*B) := by linarith [h.width,Nat.cast_nonneg (α:=ℝ) W]
  push_cast
  refine le_trans (mul_le_mul hq (mul_le_mul (mul_le_mul h.count hq (by positivity)
    (by positivity)) (pow_le_pow_left₀ (by positivity) hw 2) (by positivity) (by positivity))
    (by positivity) (by positivity)) ?_
  unfold jointCost
  rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
  apply exp_le_exp.mpr
  push_cast
  have hx := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.len h.cb)
    (Nat.cast_nonneg (α:=ℝ) K)
  have hy := mul_le_mul_of_nonneg_right h.ca h.cb
  linarith [h.cb]

theorem jointCost_rpow {θ L C : ℝ} (hl : 0 < L) (K : ℕ) :
    jointCost K C (L^(θ/2)) (L^(22*θ/100)) =
      exp (((20+10*(K:ℝ))*C)*L^(72*θ/100)) := by
  unfold jointCost
  rw [← Real.rpow_add hl,show θ/2+22*θ/100=72*θ/100 by ring]

end SmoothPred.D5
end
end


section
open Real Finset
noncomputable section
namespace SmoothPred.D5

variable {n W K M P : ℕ}

def signedCoord (W : ℕ) (x : Fin (2*W+1)) : ℤ := (x.val:ℤ) - W

theorem signedCoord_bound (x : Fin (2*W+1)) : (signedCoord W x).natAbs ≤ W := by
  unfold signedCoord
  have hx := x.isLt
  omega

def vertex (c : Code n W K M P) : ℕ → Point
  | 0 => (1,0)
  | j+1 => if h : j < n then
      (signedCoord W (c.1 ⟨j,h⟩).1,signedCoord W (c.1 ⟨j,h⟩).2) else (0,0)

def listAt (c : Code n W K M P) : ℕ → Fin K → Fin M → ℕ
  | 0 => fun i m => (c.2.1 i m).val+1
  | j+1 => fun i m => if h : j < n then
      if m = (c.2.2 ⟨j,h⟩ i).1 then (c.2.2 ⟨j,h⟩ i).2.val + 1 else listAt c j i m
    else listAt c j i m

def active (c : Code n W K M P) (j : ℕ) : Finset ℕ :=
  univ.image (fun t : Fin K × Fin M => listAt c j t.1 t.2)

def alphabet (c : Code n W K M P) : Finset ℕ :=
  active c 0 ∪ univ.image (fun t : Fin n × Fin K => (c.2.2 t.1 t.2).2.val+1)

theorem alphabet_card (c : Code n W K M P) : (alphabet c).card ≤ K*(M+n) := by
  unfold alphabet active
  apply le_trans (card_union_le _ _)
  apply le_trans (Nat.add_le_add card_image_le card_image_le)
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin]
  exact le_of_eq (by ring)

theorem alphabet_range (c : Code n W K M P) {p : ℕ} (hp : p ∈ alphabet c) :
    0 < p ∧ p ≤ P := by
  rcases mem_union.mp hp with hl|hr
  · obtain ⟨t,_,rfl⟩ := mem_image.mp hl
    exact ⟨Nat.succ_pos _,(c.2.1 t.1 t.2).isLt⟩
  · obtain ⟨t,_,rfl⟩ := mem_image.mp hr
    exact ⟨Nat.succ_pos _,(c.2.2 t.1 t.2).2.isLt⟩

theorem list_mem (c : Code n W K M P) (j : ℕ) (i : Fin K) (m : Fin M) :
    listAt c j i m ∈ alphabet c := by
  induction j with
  | zero => exact mem_union_left _ (mem_image.mpr ⟨(i,m),mem_univ _,rfl⟩)
  | succ j ih =>
    rw [listAt]
    split
    · rename_i h
      dsimp only
      split
      · exact mem_union_right _ (mem_image.mpr ⟨(⟨j,h⟩,i),mem_univ _,rfl⟩)
      · exact ih
    · exact ih

theorem active_subset (c : Code n W K M P) (j : ℕ) : active c j ⊆ alphabet c := by
  intro p hp
  obtain ⟨t,_,rfl⟩ := mem_image.mp hp
  exact list_mem c j t.1 t.2

theorem code_edges (c : Code n W K M P) (hw : 1 ≤ W) :
    ∀ j ∈ range n, BoundedEdge (labelProd (alphabet c)) W
      (consecutive (vertex c) (active c) j) := by
  have hc : ∀ j : ℕ, ((vertex c j).1).natAbs ≤ W ∧ ((vertex c j).2).natAbs ≤ W := by
    rintro (_|j)
    · simpa [vertex] using hw
    · rw [vertex]
      split
      · exact ⟨signedCoord_bound _,signedCoord_bound _⟩
      · simp
  have hd : ∀ j, labelProd (active c j) ∣ labelProd (alphabet c) :=
    fun j => Finset.prod_dvd_prod_of_subset _ _ (fun a => a) (active_subset c j)
  intro j _
  exact ⟨hd j,hd (j+1),(hc j).1,(hc j).2,hc (j+1)⟩

end SmoothPred.D5
end
end


section
open Real Finset Filter
noncomputable section
namespace SmoothPred.D5

variable {n W K M P : ℕ}

def codedEdges (c : Code n W K M P) := consecutive (vertex c) (active c)
def codedVertices (c : Code n W K M P) := (range (n+1)).image (vertex c)

structure RootBox where
  S : Finset Point
  R : Point → Finset Point
  w : Point → ℂ

def RootBox.val (b : RootBox) (c : Code n W K M P) (α : ℝ) : ℂ :=
  ∑ p ∈ b.S, b.w p * ∑ t ∈ b.R p, e (α * pathPhase (range n) (codedEdges c) p t 0)

structure RootBox.Valid (b : RootBox) (c : Code n W K M P) (U V : ℝ) : Prop where
  nonzero : ∃ p, pathSlope (range n) (codedEdges c) p ≠ 0
  first : ∀ p ∈ b.S, U ≤ p.1 ∧ (p.1:ℝ) ≤ 16*U ∧ 0 ≤ p.2 ∧ p.2 < p.1
  horizontal : ∀ p ∈ b.S, ∀ z ∈ codedVertices c, 0 ≤ dotV p z
  second : ∀ p ∈ b.S, ∀ t, t ∈ b.R p ↔ unitRow p t ∧ vertical (codedVertices c) V t
  row : ∀ p ∈ b.S, ‖b.w p‖ ≤ 1





theorem eventually_coded_family {θ δ E C : ℝ}
    (hθ : 0 < θ) (ht : θ < 1) (hd : 0 < δ)
    (he : 0 ≤ E) (hc : 0 ≤ C) (A : ℝ) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (U V α : ℝ) (a : ℤ) (r : ℕ),
      exp (δ*L) ≤ U → exp (L^(9*θ/10)/2)*U ≤ V →
      exp (L-A) ≤ U*V → V ≤ exp (2*L) →
      exp (L^θ) ≤ (r:ℝ) → (r:ℝ) ≤ exp (L-L^θ) →
      IsCoprime (r:ℤ) a → |α - (a:ℝ)/r| ≤ 1/(r:ℝ)^2 →
      ∀ (n W M P : ℕ) (R d : ℝ) (v : Fin K → ℝ),
        0 < M → 1 ≤ W → 0 < d → (∀ i, 0 < v i) → (∏ i, (v i)⁻¹) ≤ R →
        PathCost n W K M P R C (L^(θ/2)) (L^(22*θ/100)) →
        ∀ (I : Finset (Code n W K M P)) (b : Code n W K M P → RootBox)
          (D : Code n W K M P → Fin n → ℝ) (η : Code n W K M P → ℂ),
          (∀ i ∈ I, (b i).Valid i U V) →
          (∀ i ∈ I, ‖η i‖ ≤ 1) → (∀ i ∈ I, ∀ j, d ≤ D i j) →
          ‖(∑ i ∈ I, pathWeight K M n v d (D i) (η i) * (b i).val i α) / ((U*V:ℝ):ℂ)‖ ≤
            exp (-(E*n*log L)) := by
  let C' := (20+10*(K:ℝ))*C
  have hc' : 0 ≤ C' := by unfold C'; positivity
  have hmoment := SmoothPred.stretched_exp_absorbs_moment
    (show θ/2 < 85*θ/100 by linarith) (show 72*θ/100 < 85*θ/100 by linarith)
    he (show (0:ℝ) ≤ 5 by norm_num) hc' (show (0:ℝ)<1/2 by norm_num)
    (fun L => 5*L^(θ/2)) (Eventually.of_forall fun _ => le_rfl)
  have hlarge := (tendsto_rpow_atTop (show 0 < 85*θ/100 by positivity)).eventually_ge_atTop
    (2*log 173400)
  filter_upwards [eventually_box_scales hθ ht hd C' A,hmoment,hlarge,eventually_ge_atTop (1:ℝ)]
    with L hs hm hl hL
  intro U V α a r hu hv huv hv' hr hr' hcop herr n W M P R d v hM hw hd' hV hR hcost I b D η hdata hη hD
  have hp := (exp_pos _).trans_le huv
  let B := exp (L^(85*θ/100))
  have hb : 0 < B := exp_pos _
  have hr0 : 0 ≤ R := le_trans (prod_nonneg fun i _ => (inv_pos.mpr (hV i)).le) hR
  have hmass := (total_weight_bound I id (Set.injOn_id _) D η hη hV hR hd' hD hM).trans
    (hcost.mass_bound hr0)
  rw [jointCost_rpow (zero_lt_one.trans_le hL)] at hmass
  have hbound : ∀ i ∈ I, ‖(b i).val i α‖ ≤ 173400*U*V/B := by
    intro i hi
    have h := hdata i hi
    have hq : 0 < labelProd (alphabet i) := prod_pos fun p hpi => (alphabet_range i hpi).1
    have height := hcost.height_bound (alphabet i) (alphabet_card i) (fun _ hi' => (alphabet_range i hi').2)
    rw [jointCost_rpow (zero_lt_one.trans_le hL)] at height
    have hbox := hs U V _ _ r hq hu hv huv hv' hr hr' height
    have hbox' : BoxScale B U V (8*(range n).card*labelProd (alphabet i)*W^2)
        (labelProd (alphabet i)) r := by rw [card_range]; exact hbox
    exact real_rectangular_path_bound (range n) (codedEdges i) (code_edges i hw)
      h.nonzero hbox' hq hcop herr (b i).S (codedVertices i) (b i).R h.first h.horizontal h.second
      (b i).w h.row
  have hconst : 173400/B ≤ exp (-(1/2*L^(85*θ/100))) := by
    unfold B
    rw [div_le_iff₀ (exp_pos _), ← exp_add, ← Real.log_le_iff_le_exp (by norm_num)]
    linarith
  let ω := fun i => pathWeight K M n v d (D i) (η i)
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp]
  calc
    _ ≤ ∑ i ∈ I, ‖ω i * (b i).val i α‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ I, ‖ω i‖ * (173400*U*V/B) := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound i hi) (norm_nonneg _)
    _ = (∑ i ∈ I, ‖ω i‖) * (173400/B) * (U*V) := by rw [← Finset.sum_mul]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hp.le
      apply le_trans ((mul_le_mul hmass hconst (by positivity) (exp_pos _).le).trans hm)
      apply exp_le_exp.mpr
      apply neg_le_neg
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith [hcost.len,Nat.cast_nonneg (α:=ℝ) M]) he) (log_nonneg hL)

end SmoothPred.D5
end
end


section
open Filter Finset
open scoped Topology BigOperators

namespace SmoothPred.D6


noncomputable def d6SlotCount (θ L : ℝ) : ℕ := ⌊L^(θ/100)⌋₊ + 1

noncomputable def d6PathLength (θ L : ℝ) : ℕ := 2*⌈L^(θ/2)/2⌉₊

noncomputable def d6CandidateCount (θ L : ℝ) : ℝ :=
  (d6PathLength θ L:ℝ)+(d6SlotCount θ L:ℝ)

noncomputable def d6ReuseExponent (θ : ℝ) (K : ℕ) : ℝ :=
  θ*((K:ℝ)/100-1/2)

noncomputable def d6HighRow (θ : ℝ) (K : ℕ) (L : ℝ) : ℝ :=
  d6CandidateCount θ L / (d6SlotCount θ L:ℝ)^K +
    d6CandidateCount θ L ^ K * Real.exp (-(L^(θ/10)/4))

private theorem d6_rpow_pow {L : ℝ} (hL : 0 ≤ L) (u : ℝ) (q : ℕ) :
    (L^u)^q=L^(u*(q:ℝ)) := by rw [Real.rpow_mul hL,Real.rpow_natCast]

theorem d6_slot_scale {θ L : ℝ} (hL : 1 ≤ L) (hθ : 0≤θ) :
    L^(θ/100) ≤ (d6SlotCount θ L:ℝ) ∧
    (d6SlotCount θ L:ℝ) ≤ 2*L^(θ/100) := by
  have hp : 1 ≤ L^(θ/100) := Real.one_le_rpow hL (by positivity)
  unfold d6SlotCount
  push_cast
  exact ⟨(Nat.lt_floor_add_one _).le,by linarith [Nat.floor_le (zero_le_one.trans hp)]⟩

theorem d6_path_scale {θ L : ℝ} (hL : 1 ≤ L) (hθ : 0≤θ) :
    L^(θ/2) ≤ (d6PathLength θ L:ℝ) ∧
    (d6PathLength θ L:ℝ) ≤ 3*L^(θ/2) := by
  have hp : 1 ≤ L^(θ/2) := Real.one_le_rpow hL (by positivity)
  unfold d6PathLength
  push_cast
  exact ⟨by linarith [Nat.le_ceil (L^(θ/2)/2)],
    by linarith [Nat.ceil_lt_add_one (show (0:ℝ) ≤ L^(θ/2)/2 by positivity)]⟩

theorem d6_candidate_scale {θ L : ℝ} (hL : 1 ≤ L) (hθ : 0≤θ) :
    d6CandidateCount θ L ≤ 5*L^(θ/2) := by
  have hs := (d6_slot_scale hL hθ).2
  have hn := (d6_path_scale hL hθ).2
  have hp := Real.rpow_le_rpow_of_exponent_le hL (show θ/100≤θ/2 by linarith)
  unfold d6CandidateCount
  linarith


theorem eventually_d6_slots_small {θ : ℝ} (hθ : 0<θ) :
    ∀ᶠ L in atTop, 20*d6SlotCount θ L ≤ d6PathLength θ L := by
  have hlarg : ∀ᶠ L : ℝ in atTop, 40 ≤ L^(49*θ/100) :=
    (tendsto_rpow_atTop (show (0:ℝ)<49*θ/100 by positivity)).eventually_ge_atTop 40
  filter_upwards [hlarg,eventually_ge_atTop (1:ℝ)] with L hlarge hL
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hs := (d6_slot_scale hL hθ.le).2
  have hn := (d6_path_scale hL hθ.le).1
  have hv : 40*L^(θ/100) ≤ L^(θ/2) := calc
    _ ≤ L^(49*θ/100)*L^(θ/100) := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by rw [← Real.rpow_add hLp]; congr 1; ring
  have hreal : 20*(d6SlotCount θ L:ℝ)≤(d6PathLength θ L:ℝ) := by linarith
  exact_mod_cast hreal



theorem eventually_exp_rpow_le_rpow_neg {β c B : ℝ} (hβ : 0<β) (hc : 0 < c) (hB : 0 ≤ B) :
    ∀ᶠ L : ℝ in atTop, Real.exp (-(c*L^β)) ≤ L^(-B) := by
  let ε := c/(B+1)
  have hε : 0<ε := div_pos hc (by positivity)
  have hεB : B*ε ≤ c := by
    dsimp [ε]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < B+1)]
    nlinarith
  have hlog := (isLittleO_log_rpow_atTop hβ).def hε
  filter_upwards [hlog,eventually_ge_atTop (1:ℝ)] with L hlog hL
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hpow : 0 ≤ L^β := by positivity
  have hlog' : Real.log L≤ε*L^β := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hL),abs_of_nonneg hpow] using hlog
  have hv : B*Real.log L ≤ c*L^β := calc
    _ ≤ B*(ε*L^β) := mul_le_mul_of_nonneg_left hlog' hB
    _ = (B*ε)*L^β := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hεB hpow
  rw [Real.rpow_def_of_pos hLp (-B)]
  apply Real.exp_le_exp.mpr
  linarith only [hv]



theorem eventually_d6_high_row_bound {θ : ℝ} (hθ : 0<θ) (K : ℕ)
    (hs : 0 ≤ d6ReuseExponent θ K) :
    ∀ᶠ L : ℝ in atTop, d6HighRow θ K L ≤ 6*L^(-d6ReuseExponent θ K) := by
  let s := d6ReuseExponent θ K
  let β := θ/10
  let B := 1+(θ/2)*(K:ℝ)+s
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ht := eventually_exp_rpow_le_rpow_neg (β := β) (c := (1:ℝ)/4)
    (by dsimp [β]; positivity) (by norm_num) hB
  filter_upwards [ht,eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((5:ℝ)^K)] with L htail hL h5
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hm : L^(θ/100)≤(d6SlotCount θ L:ℝ) := (d6_slot_scale hL hθ.le).1
  have hm0 : 0<(d6SlotCount θ L:ℝ) := by
    exact (Real.rpow_pos_of_pos hLp _).trans_le hm
  have hA := d6_candidate_scale hL hθ.le
  have hA0 : 0 ≤ d6CandidateCount θ L := by unfold d6CandidateCount; positivity
  have hfirst : d6CandidateCount θ L/(d6SlotCount θ L:ℝ)^K ≤ 5*L^(-s) := calc
    _ ≤ (5*L^(θ/2))/(L^(θ/100))^K :=
      by
        apply (div_le_div_iff₀ (pow_pos hm0 _) (by positivity)).mpr
        calc
          _ ≤ (5*L^(θ/2))*(L^(θ/100))^K := mul_le_mul_of_nonneg_right hA (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm K) (by positivity)
    _ = _ := by
      rw [d6_rpow_pow hLp.le, mul_div_assoc,←Real.rpow_sub hLp]
      have hExp : θ/2-(θ/100)*(K:ℝ)=-s := by dsimp [s,d6ReuseExponent]; ring
      rw [hExp]
  have ht' : Real.exp (-(L^(θ/10)/4)) ≤ L^(-B) := by
    have he : L^(θ/10)/4=(1:ℝ)/4*L^(θ/10) := by ring
    rw [he]
    exact htail
  have hsecond : d6CandidateCount θ L ^ K * Real.exp (-(L^(θ/10)/4)) ≤ L^(-s) := calc
    _ ≤ (5*L^(θ/2))^K * L^(-B) :=
      mul_le_mul (pow_le_pow_left₀ hA0 hA K) ht' (by positivity) (by positivity)
    _ = (5:ℝ)^K * (L^((θ/2)*(K:ℝ))*L^(-B)) := by
      rw [mul_pow,d6_rpow_pow hLp.le,mul_assoc]
    _ ≤ L * (L^((θ/2)*(K:ℝ))*L^(-B)) :=
      mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = L^(-s) := by
      nth_rw 1 [←Real.rpow_one L]
      rw [← Real.rpow_add hLp,← Real.rpow_add hLp]
      congr 1
      dsimp [B]
      ring
  unfold d6HighRow
  linarith







theorem eventually_d6_residue_decay {θ W v : ℝ} (hθ : 0<θ) (hW : 0 ≤ W) (hv : 0 < v) :
    ∀ᶠ L : ℝ in atTop, ∀ B p bins V : ℝ,
      Real.exp (L^(θ/10)) ≤ B → Real.exp (L^(θ/10)) ≤ p →
      0 ≤ bins → bins ≤ W*(1+L^(θ/5)) → v ≤ V →
      (2/B+bins/p)/V ≤ Real.exp (-(L^(θ/10)/2)) := by
  let C := (2+2*W)/v
  have htail := eventually_exp_rpow_le_rpow_neg
    (β := θ/10) (c := (1:ℝ)/2) (B := 1+θ/5) (by positivity) (by norm_num) (by positivity)
  filter_upwards [htail,eventually_ge_atTop (1:ℝ),eventually_ge_atTop C] with L ht hL hC
  intro B p bins V hB hp hbins hbinsU hV
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let lam := L^(θ/10)
  let P := L^(θ/5)
  have hP : 1 ≤ P := Real.one_le_rpow hL (by positivity)
  have hV0 : 0 < V := hv.trans_le hV
  have hnum0 : 0≤2/B+bins/p := by
    have hB0 := (Real.exp_pos lam).trans_le hB
    have hp0 := (Real.exp_pos lam).trans_le hp
    positivity
  have hB' : B⁻¹ ≤ Real.exp (-lam) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos lam) hB
  have hp' : p⁻¹ ≤ Real.exp (-lam) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos lam) hp
  have hb : bins≤2*W*P := by
    have h := mul_le_mul_of_nonneg_left (show 1+P≤2*P by linarith) hW
    exact hbinsU.trans (by nlinarith only [h])
  have hpart1 : 2/B≤2*P*Real.exp (-lam) := calc
    _ = 2*B⁻¹ := div_eq_mul_inv _ _
    _ ≤ 2*Real.exp (-lam) := mul_le_mul_of_nonneg_left hB' (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hpart2 : bins/p≤2*W*P*Real.exp (-lam) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hb hp' (inv_nonneg.mpr ((Real.exp_pos lam).trans_le hp).le) (by positivity)
  have hnum : 2/B+bins/p ≤ (2+2*W)*P*Real.exp (-lam) := by
    linarith only [hpart1,hpart2]
  have hscaled : (2/B+bins/p)/V ≤ C*P*Real.exp (-lam) := calc
    _ ≤ (2/B+bins/p)/v := by
      apply (div_le_div_iff₀ hV0 hv).mpr
      exact mul_le_mul_of_nonneg_left hV hnum0
    _ ≤ ((2+2*W)*P*Real.exp (-lam))/v := (div_le_div_iff_of_pos_right hv).mpr hnum
    _ = _ := by dsimp [C]; ring
  have ht' : Real.exp (-(lam/2)) ≤ L^(-(1+θ/5)) := by
    have he : lam/2=(1:ℝ)/2*L^(θ/10) := by dsimp [lam]; ring
    rw [he]
    exact ht
  have hpoly : L*P*Real.exp (-(lam/2))≤1 := calc
    _ ≤ L*P*L^(-(1+θ/5)) := mul_le_mul_of_nonneg_left ht' (by positivity)
    _ = _ := by
      nth_rw 1 [← Real.rpow_one L]
      dsimp only [P]
      rw [←Real.rpow_add hLp,←Real.rpow_add hLp]
      have hf : (1:ℝ)+θ/5+-(1+θ/5)=0 := by ring
      rw [hf,Real.rpow_zero]
  have hx : Real.exp (-lam)=Real.exp (-(lam/2))*Real.exp (-(lam/2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ C*P*Real.exp (-lam) := hscaled
    _ ≤ L*P*Real.exp (-lam) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (zero_le_one.trans hP)) (Real.exp_pos _).le
    _ = (L*P*Real.exp (-(lam/2)))*Real.exp (-(lam/2)) := by rw [hx]; ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le


theorem d6_fixed_K_exists {θ E : ℝ} (hθ : 0<θ) :
    ∃ K : ℕ, 0 < K ∧ E+2 < d6ReuseExponent θ K / 4 := by
  obtain ⟨K,hK⟩ := exists_nat_gt (max 0 (100*(4*(E+2)/θ+1/2)))
  have hKpos : (0:ℝ)<(K:ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
  have hK' : 100*(4*(E+2)/θ+1/2)<(K:ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hK
  have hs : 4*(E+2)/θ < (K:ℝ)/100-1/2 := by linarith
  have hh : 4*(E+2) < ((K:ℝ)/100-1/2)*θ := (div_lt_iff₀ hθ).mp hs
  refine ⟨K, by exact_mod_cast hKpos, ?_⟩
  unfold d6ReuseExponent
  nlinarith only [hh]



theorem eventually_d6_high_row_sharp {θ E : ℝ} (hθ : 0<θ) (hE : 0 ≤ E) (K : ℕ)
    (hK : E+2 < d6ReuseExponent θ K / 4) :
    ∀ᶠ L : ℝ in atTop, d6HighRow θ K L ≤ L^(-(4*(E+2))) := by
  let s := d6ReuseExponent θ K
  have hs : 0 ≤ s := by linarith
  have hgap : 0 < s-4*(E+2) := by linarith
  have hlarge : ∀ᶠ L : ℝ in atTop, 6 ≤ L^(s-4*(E+2)) :=
    (tendsto_rpow_atTop hgap).eventually_ge_atTop 6
  filter_upwards [eventually_d6_high_row_bound hθ K hs,hlarge,eventually_ge_atTop (1:ℝ)]
    with L hh hbig hL
  have hLp : 0 < L := zero_lt_one.trans_le hL
  calc
    _ ≤ 6*L^(-s) := hh
    _ ≤ L^(s-4*(E+2))*L^(-s) := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = _ := by rw [← Real.rpow_add hLp]; congr 1; ring



theorem d6_charged_power {L E C r : ℝ} {N q d : ℕ}
    (hL : 1 ≤ L) (hE : 0 ≤ E) (hC0 : 0 ≤ C) (hC : C ≤ L)
    (hr0 : 0 ≤ r) (hr : r ≤ L^(-((d:ℝ)*(E+2)))) (hq : N ≤ d*q) :
    C^N*r^q ≤ L^(-((E+1)*(N:ℝ))) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hE2 : 0 ≤ E+2 := by positivity
  have hqr : (N:ℝ)≤(d:ℝ)*(q:ℝ) := by exact_mod_cast hq
  have hbound : -((d:ℝ)*(E+2))*(q:ℝ)≤-((E+2)*(N:ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hqr hE2
    nlinarith only [h]
  have hrow : r^q ≤ L^(-((E+2)*(N:ℝ))) := calc
    _ ≤ (L^(-((d:ℝ)*(E+2))))^q := pow_le_pow_left₀ hr0 hr _
    _ = L^(-((d:ℝ)*(E+2))*(q:ℝ)) := d6_rpow_pow hLp.le _ _
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL hbound
  calc
    _ ≤ L^N*L^(-((E+2)*(N:ℝ))) :=
      mul_le_mul (pow_le_pow_left₀ hC0 hC _) hrow (pow_nonneg hr0 _) (pow_nonneg hLp.le _)
    _ = _ := by
      rw [← Real.rpow_natCast,← Real.rpow_add hLp]
      congr 1
      ring



noncomputable def d6LowEnvelope (θ c C : ℝ) (L : ℝ) : ℝ :=
  (2*C)^d6PathLength θ L *
    Real.exp (-(c*L^(θ/10)))^((d6PathLength θ L+4)/5)

noncomputable def d6HighEnvelope (θ C : ℝ) (K : ℕ) (L : ℝ) : ℝ :=
  ((2:ℝ)^K*C)^d6PathLength θ L *
    d6HighRow θ K L ^ ((d6PathLength θ L+3)/4)







theorem eventually_d6_envelopes_save {θ E c C : ℝ} (hθ : 0<θ) (hE : 0 ≤ E)
    (hc : 0 < c) (hC : 0 ≤ C) (K : ℕ)
    (hK : E+2 < d6ReuseExponent θ K / 4) :
    ∀ᶠ L : ℝ in atTop,
      d6LowEnvelope θ c C L + d6HighEnvelope θ C K L ≤
        L^(-(E*(d6PathLength θ L:ℝ))) := by
  have hlow := eventually_exp_rpow_le_rpow_neg
    (β := θ/10) (c := c) (B := 5*(E+2)) (by positivity) hc (by positivity)
  have hhigh := eventually_d6_high_row_sharp hθ hE K hK
  filter_upwards [hlow,hhigh,eventually_ge_atTop (2*C:ℝ),
    eventually_ge_atTop ((2:ℝ)^K*C),eventually_ge_atTop (2:ℝ)]
    with L hl hh hcl hch hL2
  let N := d6PathLength θ L
  have hL : 1 ≤ L := (by norm_num : (1:ℝ)≤2).trans hL2
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hN : 0 < N := by
    have hl := (d6_path_scale hL hθ.le).1
    have hp : 0<(N:ℝ) := (Real.rpow_pos_of_pos hLp (θ/2)).trans_le hl
    exact_mod_cast hp
  have h4 : N≤4*((N+3)/4) := by omega
  have h5 : N≤5*((N+4)/5) := by omega
  have hlow' : d6LowEnvelope θ c C L ≤ L^(-((E+1)*(N:ℝ))) := by
    exact d6_charged_power hL hE (by positivity) hcl (Real.exp_pos _).le
      (by norm_num at hl ⊢; exact hl) h5
  have hhigh' : d6HighEnvelope θ C K L ≤ L^(-((E+1)*(N:ℝ))) := by
    have hr : 0 ≤ d6HighRow θ K L := by unfold d6HighRow d6CandidateCount; positivity
    exact d6_charged_power hL hE (by positivity) hch hr
      (by norm_num at hh ⊢; exact hh) h4
  have h2pow : 2 ≤ L^(N:ℝ) := calc
    _ ≤ L^1 := by simpa using hL2
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by exact_mod_cast hN)
  calc
    _ ≤ L^(-((E+1)*(N:ℝ)))+L^(-((E+1)*(N:ℝ))) := add_le_add hlow' hhigh'
    _ = 2*L^(-((E+1)*(N:ℝ))) := by ring
    _ ≤ L^(N:ℝ)*L^(-((E+1)*(N:ℝ))) := mul_le_mul_of_nonneg_right h2pow (by positivity)
    _ = _ := by rw [←Real.rpow_add hLp]; congr 1; ring



theorem d6_reuse_patterns_card (K N : ℕ) :
    (univ : Finset (Fin N → Finset (Fin K))).card=2^(K*N) := by
  classical
  simp [pow_mul]



theorem d6_high_patterns_mass {K N : ℕ} (S : Finset (Fin N → Finset (Fin K)))
    (mass : (Fin N → Finset (Fin K)) → ℝ) (Cfree Creuse C ρ : ℝ)
    (hf : 0 ≤ Cfree) (hr : 0 ≤ Creuse) (hfC : Cfree ≤ C) (hrC : Creuse ≤ C)
    (hρ0 : 0≤ρ) (hρ1 : ρ≤1)
    (hhigh : ∀ p∈S, N≤4*((univ.filter (fun j => (p j).Nonempty)).card))
    (hprefix : ∀ p∈S, let r := (univ.filter (fun j => (p j).Nonempty)).card
      mass p ≤ Cfree^(N-r)*(Creuse*ρ)^r) :
    (∑ p∈S,mass p)≤((2:ℝ)^K*C)^N*ρ^((N+3)/4) := by
  classical
  let q := (N+3)/4
  have hc : 0 ≤ C := hf.trans hfC
  have hcard : S.card≤2^(K*N) := by
    rw [← d6_reuse_patterns_card K N]
    exact card_le_card (subset_univ _)
  have hcardf : (S.card:ℝ)≤(2:ℝ)^(K*N) := by exact_mod_cast hcard
  have hm (p : Fin N → Finset (Fin K)) (hp : p∈S) : mass p ≤ C^N*ρ^q := by
    let r := (univ.filter (fun j => (p j).Nonempty)).card
    have hreg : r ≤ N := by
      simpa [r] using (card_filter_le (univ:Finset (Fin N)) (fun j => (p j).Nonempty))
    have hmult : N≤4*r := hhigh p hp
    have hqr : q ≤ r := by dsimp [q]; omega
    have hpart : Cfree^(N-r)*Creuse^r ≤ C^N := calc
      _ ≤ C^(N-r)*C^r := mul_le_mul (pow_le_pow_left₀ hf hfC _) (pow_le_pow_left₀ hr hrC _)
        (pow_nonneg hr _) (pow_nonneg hc _)
      _ = _ := by rw [←pow_add,Nat.sub_add_cancel hreg]
    calc
      _ ≤ Cfree^(N-r)*(Creuse*ρ)^r := hprefix p hp
      _ = (Cfree^(N-r)*Creuse^r)*ρ^r := by rw [mul_pow,mul_assoc]
      _ ≤ C^N*ρ^q := mul_le_mul hpart (pow_le_pow_of_le_one hρ0 hρ1 hqr)
        (pow_nonneg hρ0 _) (pow_nonneg hc _)
  calc
    _ ≤ ∑ _p∈S,C^N*ρ^q := sum_le_sum hm
    _ = (S.card:ℝ)*(C^N*ρ^q) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2:ℝ)^(K*N)*(C^N*ρ^q) := mul_le_mul_of_nonneg_right hcardf
      (mul_nonneg (pow_nonneg hc _) (pow_nonneg hρ0 _))
    _ = _ := by rw [pow_mul,mul_pow,mul_assoc]



theorem eventually_d6_actual_main_save {θ E c C : ℝ} (hθ : 0<θ) (hE : 0 ≤ E)
    (hc : 0 < c) (hC : 0 ≤ C) (K : ℕ) (hK : E+2 < d6ReuseExponent θ K/4)
    (zeroMain : ℝ → ℝ)
    (hpath : ∀ᶠ L : ℝ in atTop,
      |zeroMain L|≤d6LowEnvelope θ c C L+d6HighEnvelope θ C K L) :
    ∀ᶠ L : ℝ in atTop, |zeroMain L|≤L^(-(E*(d6PathLength θ L:ℝ))) := by
  filter_upwards [hpath,eventually_d6_envelopes_save hθ hE hc hC K hK] with L h1 h2
  exact h1.trans h2

end SmoothPred.D6
end

end


section
section
open Real Finset Filter SmoothPred.D6
noncomputable section
namespace SmoothPred.D5

def coordRadius (n : ℕ) (H : ℝ) := ⌈16 + 16^2*(n:ℝ)*H⌉₊



theorem eventually_actual_cost {θ C : ℝ} (hθ : 0 < θ) (ht : θ < 1) (hc : 0 ≤ C) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (H R : ℝ) (P : ℕ), 0 ≤ H →
      H ≤ exp (C*L^(21*θ/100)) → R ≤ exp C → (P:ℝ) ≤ exp (L^(θ/5)) →
      PathCost (d6PathLength θ L) (coordRadius (d6PathLength θ L) H)
        K (d6SlotCount θ L) P R (C+1) (L^(θ/2)) (L^(22*θ/100)) := by
  let d := 22*θ/100
  have hd : 0 < d := by unfold d; positivity
  have hlog : ∀ᶠ L : ℝ in atTop, ‖Real.log L‖ ≤ (1/2:ℝ)*‖L^d‖ :=
    (isLittleO_log_rpow_atTop hd).def (by norm_num)
  have hg := (tendsto_rpow_atTop hd).eventually_ge_atTop (2*log 1600)
  filter_upwards [eventually_ge_atTop (1:ℝ),hlog,hg] with L hl h1 h2
  intro H R P hH hH' hR hP
  have hlp := zero_lt_one.trans_le hl
  have ha := Real.one_le_rpow hl (show 0 ≤ θ/2 by positivity)
  have hb := Real.one_le_rpow hl hd.le
  have hbl := Real.log_nonneg hl
  simp only [Real.norm_eq_abs,abs_of_nonneg hbl,abs_of_nonneg (zero_le_one.trans hb)] at h1
  have hm : 1600*L^(θ/2) ≤ exp (L^d) := by
    rw [← log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hlp]
    nlinarith
  have hbase : L^d ≤ (C+1)*L^d := by nlinarith
  have hn := (d6_path_scale hl hθ.le).2
  have hsum := d6_candidate_scale hl hθ.le
  unfold d6CandidateCount at hsum
  refine ⟨ha,by positivity,by linarith,?_,?_,?_,?_⟩
  · exact le_trans (by linarith : 8*(d6PathLength θ L:ℝ) ≤ exp (L^d)) (exp_le_exp.mpr hbase)
  · have hce := Nat.ceil_lt_add_one (show 0 ≤ 16 + 16^2*(d6PathLength θ L:ℝ)*H by positivity)
    have hex := one_le_exp (show 0 ≤ C*L^(21*θ/100) by positivity)
    have he := Real.rpow_le_rpow_of_exponent_le hl (show 21*θ/100 ≤ d by unfold d; linarith)
    have h4 := mul_le_mul hn hH' hH (by positivity)
    have h5 := one_le_mul_of_one_le_of_one_le ha hex
    unfold coordRadius
    calc
      _ ≤ 1600*L^(θ/2)*exp (C*L^(21*θ/100)) := by
        have aux : ∀ x y z u v : ℝ, x < 16 + 16^2*y*z+1 → y*z ≤ 3*u*v → 1 ≤ u*v → 2*x+1 ≤ 1600*u*v := by intros; linarith
        exact aux _ _ _ _ _ hce h4 h5
      _ ≤ exp (L^d)*exp (C*L^(21*θ/100)) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ ≤ _ := by
        rw [← exp_add]
        apply exp_le_exp.mpr
        change L^d+C*L^(21*θ/100) ≤ (C+1)*L^d
        linarith [mul_le_mul_of_nonneg_left he hc]
  · exact hP.trans (exp_le_exp.mpr ((Real.rpow_le_rpow_of_exponent_le hl
      (show θ/5 ≤ d by unfold d; linarith)).trans hbase))
  · exact hR.trans (exp_le_exp.mpr (by change C ≤ (C+1)*L^d; nlinarith))

end SmoothPred.D5
end
end


section
open Finset
namespace SmoothPred.D5



structure Record (n K M : ℕ) where
  cols : Fin n → Point
  initial : Fin K → Fin M → ℕ
  changes : Fin n → Fin K → Fin M × ℕ

variable {n W K M P : ℕ}

structure Record.Bounded (r : Record n K M) (W P : ℕ) : Prop where
  coords : ∀ j, (r.cols j).1.natAbs ≤ W ∧ (r.cols j).2.natAbs ≤ W
  init : ∀ i m, 0 < r.initial i m ∧ r.initial i m ≤ P
  added : ∀ j i, 0 < (r.changes j i).2 ∧ (r.changes j i).2 ≤ P

def encodeCoord (x : ℤ) (hx : x.natAbs ≤ W) : Fin (2*W+1) :=
  ⟨(x+W).toNat,by omega⟩

def encodeLabel (x : ℕ) (hx : 0 < x ∧ x ≤ P) : Fin P := ⟨x-1,by omega⟩

def encodeRecord (r : Record n K M) (h : r.Bounded W P) : Code n W K M P :=
  (fun j => (encodeCoord _ (h.coords j).1,encodeCoord _ (h.coords j).2),
   fun i m => encodeLabel _ (h.init i m),
   fun j i => ((r.changes j i).1,encodeLabel _ (h.added j i)))

def decodeRecord (c : Code n W K M P) : Record n K M :=
  ⟨fun j => vertex c (j.val+1), fun i m => listAt c 0 i m,
    fun j i => ((c.2.2 j i).1,(c.2.2 j i).2.val + 1)⟩

private theorem coord_roundtrip (x : ℤ) (hx : x.natAbs ≤ W) :
    signedCoord W (encodeCoord x hx) = x := by
  unfold signedCoord encodeCoord
  simp only
  omega

private theorem label_roundtrip (x : ℕ) (hx : 0 < x ∧ x ≤ P) :
    (encodeLabel x hx).val + 1 = x := by unfold encodeLabel; simp only; omega

theorem decode_encode_record (r : Record n K M) (h : r.Bounded W P) :
    decodeRecord (encodeRecord r h) = r := by
  cases r with
  | mk u a d =>
    simp only [decodeRecord,encodeRecord,vertex,Fin.isLt,dite_eq_left,Fin.eta,coord_roundtrip,
      Prod.mk.eta,listAt,label_roundtrip]

theorem decode_bounded (c : Code n W K M P) : (decodeRecord c).Bounded W P := by
  constructor
  · intro j
    simp only [decodeRecord,vertex,Fin.isLt,dite_eq_left,Fin.eta]
    exact ⟨signedCoord_bound _,signedCoord_bound _⟩
  · intro i m
    exact ⟨Nat.succ_pos _,(c.2.1 i m).isLt⟩
  · intro j i
    exact ⟨Nat.succ_pos _,(c.2.2 j i).2.isLt⟩

theorem encode_decode_record (c : Code n W K M P) :
    encodeRecord (decodeRecord c) (decode_bounded c) = c := by
  apply Prod.ext
  · funext j
    simp only [encodeRecord,decodeRecord,vertex,Fin.isLt,dite_eq_left,Fin.eta]
    apply Prod.ext <;> apply Fin.ext <;> simp [encodeCoord,signedCoord]
  · apply Prod.ext
    · funext i m
      apply Fin.ext
      simp [encodeRecord,decodeRecord,encodeLabel,listAt]
    · funext j i
      apply Prod.ext
      · rfl
      · apply Fin.ext
        simp [encodeRecord,decodeRecord,encodeLabel]

def recordEquiv (n W K M P : ℕ) :
    {r : Record n K M // r.Bounded W P} ≃ Code n W K M P where
  toFun r := encodeRecord r.val r.property
  invFun c := ⟨decodeRecord c,decode_bounded c⟩
  left_inv r := Subtype.ext (decode_encode_record r.val r.property)
  right_inv c := encode_decode_record c

theorem record_sum (I : Finset {r : Record n K M // r.Bounded W P})
    (F : Record n K M → ℂ) :
    ∑ r ∈ I, F r.val =
      ∑ c ∈ I.map (recordEquiv n W K M P).toEmbedding, F (decodeRecord c) := by
  rw [sum_map]
  apply sum_congr rfl
  intro r _
  exact congrArg F (decode_encode_record r.val r.property).symm

end SmoothPred.D5
end


section
open Finset
open scoped BigOperators InnerProductSpace
namespace SmoothPred.D7

noncomputable def wpair {S : Type*} (states : Finset S) (w : S → ℝ)
    (v z : S → ℂ) : ℂ :=
  ∑ s ∈ states, (w s : ℂ) * star (v s) * z s


noncomputable def applyKernel {S : Type*} (states : Finset S) (A : S → S → ℂ)
    (v : S → ℂ) (s : S) : ℂ := ∑ t ∈ states, A s t * v t



theorem kernel_symmetric {S : Type*} (states : Finset S) (A : S → S → ℂ) (w : S → ℝ)
    (hA : ∀ s ∈ states, ∀ t ∈ states, (w s : ℂ) * A s t = (w t : ℂ) * star (A t s))
    (v z : S → ℂ) :
    wpair states w (applyKernel states A v) z = wpair states w v (applyKernel states A z) := by
  unfold wpair applyKernel
  simp only [star_sum, star_mul, mul_sum, sum_mul]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun t ht => sum_congr rfl fun s hs => ?_
  calc
    _ = (star (v t) * z s) * ((w s : ℂ) * star (A s t)) := by ring
    _ = (star (v t) * z s) * ((w t : ℂ) * A t s) := by rw [hA t ht s hs]
    _ = _ := by ring

private theorem wpair_iterates_swap {S : Type*} (states : Finset S) (w : S → ℝ)
    (T : (S → ℂ) → (S → ℂ))
    (hsym : ∀ v z, wpair states w (T v) z = wpair states w v (T z))
    (n : ℕ) (v z : S → ℂ) :
    wpair states w (T^[n] v) z = wpair states w v (T^[n] z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', hsym, ih, ← Function.iterate_succ_apply]



noncomputable def pathWeight {S : Type*} [DecidableEq S]
    (states : Finset S) (A : S → S → ℂ) : ℕ → S → S → ℂ
  | 0, s, t => if s = t then 1 else 0
  | n+1, s, t => ∑ u ∈ states, A s u * pathWeight states A n u t

theorem iterated_kernel_pathWeight {S : Type*} [DecidableEq S]
    (states : Finset S) (A : S → S → ℂ) (n : ℕ) (v : S → ℂ) (s : S) (hs : s ∈ states) :
    ((applyKernel states A)^[n] v) s =
      ∑ t ∈ states, pathWeight states A n s t * v t := by
  induction n generalizing s with
  | zero =>
    simp [pathWeight, ite_mul, hs]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (∑ u ∈ states, A s u * ((applyKernel states A)^[n] v) u) = _
    simp only [pathWeight, sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun u hu => ?_
    rw [ih u hu, mul_sum]
    exact sum_congr rfl fun t ht => by ring



noncomputable def positionIndicator {S P : Type*} [DecidableEq P] (pos : S → P)
    (p : P) : S → ℂ := fun s => if pos s = p then 1 else 0

private theorem pathWeight_position {S P : Type*} [DecidableEq S] [DecidableEq P]
    (states : Finset S) (A : S → S → ℂ) (pos : S → P) (n : ℕ)
    (p : P) (s : S) (hs : s ∈ states) :
    ((applyKernel states A)^[n] (positionIndicator pos p)) s =
      ∑ t ∈ states with pos t = p, pathWeight states A n s t := by
  rw [iterated_kernel_pathWeight states A n _ s hs, sum_filter]
  exact sum_congr rfl fun t _ => by by_cases h : pos t = p <;> simp [positionIndicator,h]




theorem position_pair_pathWeight {S P : Type*} [DecidableEq S] [DecidableEq P]
    (states : Finset S) (A : S → S → ℂ) (w : S → ℝ) (pos : S → P) (n : ℕ)
    (p : P) :
    wpair states w (positionIndicator pos p)
      ((applyKernel states A)^[n] (positionIndicator pos p)) =
      ∑ s ∈ states with pos s = p,
        ∑ t ∈ states with pos t = p, (w s : ℂ) * pathWeight states A n s t := by
  rw [wpair, sum_filter]
  refine sum_congr rfl fun s hs => ?_
  by_cases hp : pos s = p
  · have hval : positionIndicator pos p s = 1 := by simp [positionIndicator, hp]
    rw [ite_eq_left hp, hval, star_one, mul_one, pathWeight_position states A pos n p s hs, mul_sum]
  · simp [positionIndicator, hp]

private theorem wpair_self {S : Type*} (states : Finset S) (w : S → ℝ) (u : S → ℂ) :
    wpair states w u u = ((∑ s ∈ states, w s * ‖u s‖ ^ 2 : ℝ) : ℂ) := by
  rw [wpair, Complex.ofReal_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
  ring



theorem even_position_pair_energy {S P : Type*} [DecidableEq P]
    (states : Finset S) (A : S → S → ℂ) (w : S → ℝ) (pos : S → P) (R : ℕ)
    (hA : ∀ s ∈ states, ∀ t ∈ states, (w s : ℂ) * A s t = (w t : ℂ) * star (A t s))
    (p : P) :
    wpair states w (positionIndicator pos p)
      ((applyKernel states A)^[2*R] (positionIndicator pos p)) =
      ((∑ s ∈ states, w s *
        ‖((applyKernel states A)^[R] (positionIndicator pos p)) s‖ ^ 2 : ℝ) : ℂ) := by
  let T := applyKernel states A
  let u := positionIndicator pos p
  change wpair states w u (T^[2*R] u) = _
  rw [two_mul, Function.iterate_add_apply,
    ← wpair_iterates_swap states w T (kernel_symmetric states A w hA), wpair_self]



noncomputable def goodKernel {S : Type*} (A : S → S → ℂ)
    (good : S → Prop) [DecidablePred good] : S → S → ℂ :=
  fun s t => if good s ∧ good t then A s t else 0


theorem goodKernel_balanced {S : Type*} (states : Finset S) (A : S → S → ℂ)
    (w : S → ℝ) (good : S → Prop) [DecidablePred good]
    (hA : ∀ s ∈ states, ∀ t ∈ states, (w s : ℂ) * A s t = (w t : ℂ) * star (A t s))
    (s : S) (hs : s ∈ states) (t : S) (ht : t ∈ states) :
    (w s : ℂ) * goodKernel A good s t = (w t : ℂ) * star (goodKernel A good t s) := by
  by_cases h : good s ∧ good t
  · simpa only [goodKernel, ite_eq_left h, ite_eq_left h.symm] using hA s hs t ht
  · have hr : ¬ (good t ∧ good s) := fun x => h x.symm
    simp [goodKernel, h, hr]



theorem constant_weight_balanced {S : Type*} (states : Finset S) (A : S → S → ℂ)
    (w : ℝ)
    (hA : ∀ s ∈ states, ∀ t ∈ states, A s t = star (A t s))
    (s : S) (hs : s ∈ states) (t : S) (ht : t ∈ states) :
    (w : ℂ) * A s t = (w : ℂ) * star (A t s) := by rw [hA s hs t ht]


noncomputable def restrictBy {S : Type*} (P : S → Prop) [DecidablePred P]
    (v : S → ℂ) : S → ℂ := fun s => if P s then v s else 0

private theorem applied_segment_split {S J : Type*} [DecidableEq J]
    (states : Finset S) (segments : Finset J) (A : S → S → ℂ)
    (idx : S → J) (hidx : ∀ s ∈ states, idx s ∈ segments) (v : S → ℂ) (s : S) :
    applyKernel states A v s =
      ∑ j ∈ segments, applyKernel states A (restrictBy (fun t => idx t = j) v) s := by
  simp only [applyKernel]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [← mul_sum]
  have h : (∑ j ∈ segments, restrictBy (fun t => idx t = j) v t) = v t := by
    simp [restrictBy, hidx t ht]
  rw [h]




theorem pairing_segment_split {S J : Type*} [DecidableEq J]
    (states : Finset S) (segments : Finset J) (A : S → S → ℂ) (w : S → ℝ)
    (idx : S → J) (near : J → J → Prop) [DecidableRel near]
    (hidx : ∀ s ∈ states, idx s ∈ segments)
    (hband : ∀ s ∈ states, ∀ t ∈ states, ¬ near (idx t) (idx s) → A s t = 0)
    (v : S → ℂ) :
    wpair states w v (applyKernel states A v) =
      ∑ j ∈ segments, wpair states w (restrictBy (fun s => near j (idx s)) v)
        (applyKernel states A (restrictBy (fun t => idx t = j) v)) := by
  let out (j : J) := restrictBy (fun s => near j (idx s)) v
  let inp (j : J) := restrictBy (fun t => idx t = j) v
  calc
    _ = ∑ s ∈ states, ∑ j ∈ segments, (w s : ℂ) * star (out j s) * applyKernel states A (inp j) s := by
      rw [wpair]
      refine sum_congr rfl fun s hs => ?_
      rw [applied_segment_split states segments A idx hidx v s, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      by_cases hn : near j (idx s)
      · simp [out, inp, restrictBy, hn]
      · have hzero : applyKernel states A (inp j) s = 0 := by
          unfold applyKernel
          refine sum_eq_zero fun t ht => ?_
          by_cases h : idx t = j
          · rw [hband s hs t ht (by simpa only [h] using hn), zero_mul]
          · simp [inp, restrictBy, h]
        change applyKernel states A (restrictBy (fun t => idx t = j) v) s = 0 at hzero
        simp only [inp, hzero, mul_zero]
    _ = _ := by rw [sum_comm]; rfl

end SmoothPred.D7
end


section
open Finset
namespace SmoothPred.D5

def canonical (p s : Point) : Prop := unitRow p s ∧ 0 ≤ s.1 ∧ s.1 < p.1

theorem canonical_unique {p s t : Point} (hs : canonical p s) (ht : canonical p t) : t = s := by
  obtain ⟨k,rfl⟩ := (slide_iff hs.1).mp ht.1
  obtain ⟨_,hs0,hsp⟩ := hs
  obtain ⟨_,ht0,htp⟩ := ht
  simp only [slide] at ht0 htp
  have hu := hs0.trans hsp.le
  rcases lt_trichotomy k 0 with h|h|h
  · have h1 : k ≤ -1 := by omega
    linarith [mul_le_mul_of_nonneg_right h1 hu]
  · simp [slide,h]
  · have h1 : 1 ≤ k := by omega
    linarith [mul_le_mul_of_nonneg_right h1 hu]

theorem exists_unique_root {p : Point} (hu : 0 < p.1) (hp : IsCoprime p.1 p.2) :
    ∃! s, canonical p s := by
  obtain ⟨a,b,hab⟩ := hp
  have hs : unitRow p (-b,a) := by
    simp only [unitRow]
    linarith
  let s := slide p (-b,a) (-((-b)/p.1))
  have he : s.1 = (-b) % p.1 := by
    unfold s slide
    simp only
    rw [Int.emod_def]
    ring
  have hcan : canonical p s := by
    refine ⟨(slide_iff hs).mpr ⟨_,rfl⟩,?_,?_⟩
    · rw [he]
      exact Int.emod_nonneg _ hu.ne'
    · rw [he]
      exact Int.emod_lt_of_pos _ hu
  exact ⟨s,hcan,fun _ ht => canonical_unique hcan ht⟩

def place (p s z : Point) : Point := (p.1*z.1+s.1*z.2,p.2*z.1+s.2*z.2)
def extract (p s t : Point) : Point := (s.2*t.1-s.1*t.2,p.1*t.2-p.2*t.1)

theorem place_extract {p s : Point} (hs : unitRow p s) (t : Point) :
    place p s (extract p s t) = t := by
  unfold unitRow at hs
  ext <;> simp only [place,extract]
  · linear_combination t.1*hs
  · linear_combination t.2*hs

theorem extract_place {p s : Point} (hs : unitRow p s) (z : Point) :
    extract p s (place p s z) = z := by
  unfold unitRow at hs
  ext <;> simp only [place,extract]
  · linear_combination z.1*hs
  · linear_combination z.2*hs

theorem place_cross {p s : Point} (hs : unitRow p s) (z w : Point) :
    crossV (place p s z) (place p s w) = crossV z w := by
  unfold unitRow at hs
  simp only [place,crossV]
  linear_combination (z.1*w.2-z.2*w.1)*hs

theorem place_primitive {p s : Point} (hs : unitRow p s) (z : Point) :
    IsCoprime (place p s z).1 (place p s z).2 ↔ IsCoprime z.1 z.2 := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨a*p.1+b*p.2,a*s.1+b*s.2,?_⟩
    simp only [place] at h
    linarith
  · rintro ⟨a,b,h⟩
    refine ⟨a*s.2-b*p.2,b*p.1-a*s.1,?_⟩
    have he := extract_place hs z
    calc
      _ = a*(extract p s (place p s z)).1 + b*(extract p s (place p s z)).2 := by
        simp only [extract]; ring
      _ = _ := by rw [he,h]

theorem unique_physical_path (P : ℕ → Point) (hu : 0 < (P 0).1)
    (hp : IsCoprime (P 0).1 (P 0).2) :
    ∃! t : Point × (ℕ → Point), canonical (P 0) t.1 ∧ t.2 0 = (1,0) ∧
      ∀ j, place (P 0) t.1 (t.2 j) = P j := by
  obtain ⟨s,hs,_⟩ := exists_unique_root hu hp
  refine ⟨(s,fun j => extract (P 0) s (P j)),⟨hs,?_,fun j => place_extract hs.1 _⟩,?_⟩
  · simpa [place] using extract_place hs.1 (1,0)
  · rintro ⟨w,z⟩ ⟨hw,_,hz⟩
    have he : w = s := canonical_unique hs hw
    subst w
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    exact (extract_place hs.1 (z j)).symm.trans (congrArg (extract (P 0) s) (hz j))

theorem path_closes {p s : Point} (hs : unitRow p s) (z : Point) :
    place p s z = p ↔ z = (1,0) := by
  constructor
  · intro hz
    have h := extract_place hs z
    rw [hz] at h
    exact h.symm.trans (by simpa [place] using extract_place hs (1,0))
  · rintro rfl
    simp [place]

theorem physical_phase (p s : Point) (z : ℕ → Point) (G : ℕ → Finset ℕ) (n : ℕ) :
    pathPhase (range n) (consecutive z G) (p.1,s.1) (p.2,s.2) 0 =
      ∑ j ∈ range n,
        (((place p s (z j)).1:ℝ)*(place p s (z (j+1))).2 / labelProd (G j) -
          ((place p s (z (j+1))).1:ℝ)*(place p s (z j)).2 / labelProd (G (j+1))) := by
  simp only [pathPhase,consecutive,edgePhase,dotV,place,Int.cast_add,Int.cast_mul,zero_mul,add_zero]

end SmoothPred.D5
end


section
open Finset
noncomputable section
namespace SmoothPred.D5.Slots

variable {S κ : Type*} [DecidableEq S]

def consEmb : (Σ _ : S, Σ _ : κ, List (S × κ)) ↪ List (S × κ) where
  toFun x := (x.1,x.2.1)::x.2.2
  inj' := by
    rintro ⟨a,b,l⟩ ⟨x,y,r⟩ h
    simp only [List.cons.injEq,Prod.mk.injEq] at h
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
    rfl

variable (states : Finset S) (choices : S → S → Finset κ)


def walks : ℕ → S → S → Finset (List (S × κ))
  | 0, s, t => if s = t then {[]} else ∅
  | n+1, s, t =>
    (states.sigma fun u => (choices s u).sigma fun _ =>
      walks n u t).map consEmb

def pathProd (E : S → S → κ → ℂ) : S → List (S × κ) → ℂ
  | _, [] => 1
  | s, (u,k)::l => E s u k * pathProd E u l

def matrix (E : S → S → κ → ℂ) (s t : S) := ∑ k ∈ choices s t, E s t k

theorem trace_paths (E : S → S → κ → ℂ) (n : ℕ) (s t : S) :
    D7.pathWeight states (matrix choices E) n s t =
      ∑ l ∈ walks states choices n s t, pathProd E s l := by
  induction n generalizing s with
  | zero => by_cases h : s = t <;> simp [D7.pathWeight,walks,h,pathProd]
  | succ n ih =>
    rw [D7.pathWeight,walks,sum_map,sum_sigma]
    apply sum_congr rfl
    intro u _
    rw [ih,matrix,sum_mul,sum_sigma]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]
    rfl

theorem position_paths {P : Type*} [DecidableEq P] (E : S → S → κ → ℂ)
    (w : S → ℝ) (pos : S → P) (n : ℕ) (p : P) :
    D7.wpair states w (D7.positionIndicator pos p)
      ((D7.applyKernel states (matrix choices E))^[n] (D7.positionIndicator pos p)) =
      ∑ s ∈ states with pos s = p, ∑ t ∈ states with pos t = p,
        ∑ l ∈ walks states choices n s t, (w s : ℂ)*pathProd E s l := by
  rw [D7.position_pair_pathWeight]
  simp only [trace_paths,mul_sum]

def legal : S → S → List (S × κ) → Prop
  | s, t, [] => s = t
  | s, t, (u,k)::l => u ∈ states ∧ k ∈ choices s u ∧ legal u t l

theorem mem_walks (n : ℕ) (s t : S) (l : List (S × κ)) :
    l ∈ walks states choices n s t ↔ l.length = n ∧ legal states choices s t l := by
  induction n generalizing s l with
  | zero =>
    cases l with
    | nil => by_cases h : s = t <;> simp [walks,legal,h]
    | cons x l => by_cases h : s = t <;> simp [walks,h]
  | succ n ih =>
    rw [walks,mem_map]
    constructor
    · rintro ⟨⟨u,k,r⟩,hm,rfl⟩
      obtain ⟨hu,hk,hl⟩ := (show u ∈ states ∧ k ∈ choices s u ∧ r ∈ walks states choices n u t
        by simpa only [mem_sigma] using hm)
      have hx := (ih u r).mp hl
      exact ⟨congrArg Nat.succ hx.1,hu,hk,hx.2⟩
    · cases l with
      | nil => simp
      | cons x l =>
        obtain ⟨u,k⟩ := x
        rintro ⟨he,hm⟩
        rw [legal] at hm
        refine ⟨⟨u,k,l⟩,?_,rfl⟩
        exact mem_sigma.mpr ⟨hm.1,mem_sigma.mpr ⟨hm.2.1,(ih u l).mpr
          ⟨Nat.succ.inj he,hm.2.2⟩⟩⟩

def pathSum (φ : S → S → κ → ℝ) : S → List (S × κ) → ℝ
  | _, [] => 0
  | s, (u,k)::l => φ s u k + pathSum φ u l

omit [DecidableEq S] in
theorem pathProd_phase (E : S → S → κ → ℂ) (φ : S → S → κ → ℝ) (α : ℝ)
    (s : S) (l : List (S × κ)) :
    pathProd (fun a b k => E a b k * e (α*φ a b k)) s l =
      pathProd E s l * e (α * pathSum φ s l) := by
  induction l generalizing s with
  | nil => simp [pathProd,pathSum,e]
  | cons x l ih =>
    obtain ⟨u,k⟩ := x
    rw [pathProd,pathProd,pathSum,ih,mul_add,e_add]
    ring

end SmoothPred.D5.Slots
end
end

end


section
section
open Finset SmoothPred.D2
noncomputable section
namespace SmoothPred.D5

variable {n W K J P : ℕ}

def codeOp (c : Code n W K (J+1) P) (j : Fin n) : SlotOp (Fin K) J ℕ :=
  SlotOp.ofSrc (fun i => (c.2.2 j i).1) (listAt c j.val) (fun i => (c.2.2 j i).2.val+1)

theorem codeOp_src (c : Code n W K (J+1) P) (j : Fin n) :
    (codeOp c j).src = listAt c j.val := by
  funext i m
  simp [codeOp,SlotOp.ofSrc,SlotOp.src]

theorem codeOp_dst (c : Code n W K (J+1) P) (j : Fin n) :
    (codeOp c j).dst = listAt c (j.val+1) := by
  funext i m
  rw [SlotOp.dst_eq_update,codeOp_src]
  simp only [Function.update_apply,codeOp,SlotOp.ofSrc,listAt,Fin.isLt,dite_eq_left,Fin.eta]

theorem valid_prod {a : SlotOp (Fin K) J ℕ} {B : Fin K → Set ℕ}
    (hd : ∀ i j x, x ∈ B i → x ∈ B j → i=j) (h : a.Valid B) :
    labelProd (univ.image (fun t : Fin K × Fin (J+1) => a.src t.1 t.2)) = a.srcProd := by
  have hs := (a.valid_iff_src B).mp h
  have hi : Set.InjOn (fun t : Fin K × Fin (J+1) => a.src t.1 t.2) ↑(univ : Finset (Fin K × Fin (J+1))) := by
    rintro ⟨i,k⟩ _ ⟨j,l⟩ _ he
    change a.src i k = a.src j l at he
    have heq := hd i j _ ((hs i).2.1 k) (he.symm ▸ (hs j).2.1 l)
    subst j
    rw [(hs i).1 he]
  unfold labelProd SlotOp.srcProd
  rw [prod_image hi,Fintype.prod_prod_type]

theorem codeOp_denoms (c : Code n W K (J+1) P) (j : Fin n) {B : Fin K → Set ℕ}
    (hd : ∀ i k x, x ∈ B i → x ∈ B k → i=k) (h : (codeOp c j).Valid B) :
    labelProd (active c j.val) = (codeOp c j).srcProd ∧
    labelProd (active c (j.val+1)) = (codeOp c j).dstProd := by
  have h1 := valid_prod hd h
  have h2 := valid_prod hd ((SlotOp.valid_reverse_iff _ _).mpr h)
  simp only [codeOp_src] at h1
  simp only [SlotOp.src_reverse,SlotOp.srcProd_reverse,codeOp_dst] at h2
  exact ⟨h1,h2⟩

def placeR (p s z : Point) : ℝ × ℝ := ((place p s z).1,(place p s z).2)

theorem codeOp_phase (c : Code n W K (J+1) P) (j : Fin n) {B : Fin K → Set ℕ}
    (hd : ∀ i k x, x ∈ B i → x ∈ B k → i=k) (h : (codeOp c j).Valid B)
    (p s : Point) (α : ℝ) :
    (codeOp c j).phaseArg (placeR p s (vertex c j.val))
      (placeR p s (vertex c (j.val+1))) α =
    α*edgePhase (consecutive (vertex c) (active c) j.val) (p.1,s.1) (p.2,s.2) 0 := by
  obtain ⟨hx,hy⟩ := codeOp_denoms c j hd h
  simp only [SlotOp.phaseArg,placeR,place,Int.cast_add,Int.cast_mul,edgePhase,consecutive,
    dotV,zero_mul,add_zero,hx,hy]

theorem code_prefactors (V : Fin K → ℝ) (d : ℝ) (D : Fin n → ℝ) (η : ℂ) :
    pathWeight K (J+1) n V d D η =
      η * ((statePrefactor V J * ∏ j, slotPrefactor V (d/D j) J : ℝ):ℂ) := by
  simp only [pathWeight,statePrefactor,slotPrefactor,Fintype.card_fin,prod_pow]

end SmoothPred.D5
end
end


section
open Finset SmoothPred.D2
noncomputable section
namespace SmoothPred.D5

variable {n W K J P : ℕ}

def sharedValues (c : Code n W K (J+1) P) (j : Fin n) : ℝ := (codeOp c j).sharedProd

def labelPhase (ξ : ℕ → ℂ) (c : Code n W K (J+1) P) :=
  ∏ j, ξ (codeOp c j).newProd * star (ξ (codeOp c j).oldProd)

theorem labelPhase_norm (ξ : ℕ → ℂ) (hξ : ∀ a, ‖ξ a‖ ≤ 1) (c : Code n W K (J+1) P) :
    ‖labelPhase ξ c‖ ≤ 1 := by
  unfold labelPhase
  rw [norm_prod]
  apply prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro j _
  rw [norm_mul,norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hξ _)).trans (hξ _)

def physicalWeight (v : Fin K → ℝ) (d α : ℝ) (ξ : ℕ → ℂ)
    (c : Code n W K (J+1) P) (p s : Point) : ℂ :=
  ((statePrefactor v J:ℝ):ℂ) * ∏ j : Fin n,
    (codeOp c j).edgeWeight (placeR p s (vertex c j.val)) (placeR p s (vertex c (j.val+1))) α
      (fun a => ((slotPrefactor v (d/a) J:ℝ):ℂ)) ξ (phaseExp (2*Real.pi))

private theorem e_sum (f : ℕ → ℝ) (m : ℕ) :
    (∏ j ∈ range m, e (f j)) = e (∑ j ∈ range m, f j) := by
  induction m with
  | zero => simp [e]
  | succ m ih => rw [prod_range_succ,sum_range_succ,ih,e_add]

theorem physical_weight_eq (v : Fin K → ℝ) (d α : ℝ) (ξ : ℕ → ℂ)
    (c : Code n W K (J+1) P) (p s : Point) {B : Fin K → Set ℕ}
    (hd : ∀ i k x, x ∈ B i → x ∈ B k → i=k)
    (hc : ∀ j, (codeOp c j).Valid B) :
    physicalWeight v d α ξ c p s =
      pathWeight K (J+1) n v d (sharedValues c) (labelPhase ξ c) *
      e (α * pathPhase (range n) (codedEdges c) (p.1,s.1) (p.2,s.2) 0) := by
  let f : ℕ → ℝ := fun j => α * edgePhase (codedEdges c j) (p.1,s.1) (p.2,s.2) 0
  have hphase : ∀ j : Fin n, phaseExp (2*Real.pi)
      ((codeOp c j).phaseArg (placeR p s (vertex c j.val)) (placeR p s (vertex c (j.val+1))) α) =
      e (f j.val) := by
    intro j
    rw [codeOp_phase c j hd (hc j)]
    unfold phaseExp e
    rw [mul_comm _ Complex.I]
    rfl
  have he : (∏ j : Fin n, e (f j.val)) =
      e (α * pathPhase (range n) (codedEdges c) (p.1,s.1) (p.2,s.2) 0) := by
    rw [← Finset.prod_range (fun i => e (f i)),e_sum]
    unfold pathPhase
    rw [Finset.mul_sum]
  rw [code_prefactors,← he]
  simp only [physicalWeight,SlotOp.edgeWeight,hphase,prod_mul_distrib,sharedValues,
    labelPhase,Complex.ofReal_mul,Complex.ofReal_prod]
  ring

end SmoothPred.D5
end
end


section
open Finset Filter Real SmoothPred.D2 SmoothPred.D6
noncomputable section
namespace SmoothPred.D5

def RootBox.physical {n W K J P : ℕ} (b : RootBox) (c : Code n W K (J+1) P)
    (v : Fin K → ℝ) (d α : ℝ) (ξ : ℕ → ℂ) :=
  ∑ p ∈ b.S, ∑ s ∈ b.R p, b.w p * physicalWeight v d α ξ c (p.1,s.1) (p.2,s.2)

theorem physical_root_sum {n W K J P : ℕ} (b : RootBox) (c : Code n W K (J+1) P)
    (v : Fin K → ℝ) (d α : ℝ) (ξ : ℕ → ℂ) {B : Fin K → Set ℕ}
    (hd : ∀ i k x, x ∈ B i → x ∈ B k → i=k)
    (hc : ∀ j, (codeOp c j).Valid B) :
    b.physical c v d α ξ =
      pathWeight K (J+1) n v d (sharedValues c) (labelPhase ξ c) * b.val c α := by
  unfold RootBox.physical RootBox.val
  simp only [mul_sum]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro s _
  rw [physical_weight_eq v d α ξ c _ _ hd hc]
  ring

def marks (θ L : ℝ) := ⌊L^(θ/100)⌋₊

abbrev Actual (K P : ℕ) (θ L H : ℝ) :=
  Code (d6PathLength θ L) (coordRadius (d6PathLength θ L) H) K (marks θ L + 1) P



theorem eventually_physical_family {θ δ E C : ℝ}
    (hθ : 0 < θ) (ht : θ < 1) (hd : 0 < δ)
    (he : 0 ≤ E) (hc : 0 ≤ C) (A : ℝ) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (U V α : ℝ) (a : ℤ) (r : ℕ),
      exp (δ*L) ≤ U → exp (L^(9*θ/10)/2)*U ≤ V →
      exp (L-A) ≤ U*V → V ≤ exp (2*L) →
      exp (L^θ) ≤ (r:ℝ) → (r:ℝ) ≤ exp (L-L^θ) →
      IsCoprime (r:ℤ) a → |α - (a:ℝ)/r| ≤ 1/(r:ℝ)^2 →
      ∀ (H d : ℝ) (P : ℕ) (v : Fin K → ℝ) (ξ : ℕ → ℂ) (B : Fin K → Set ℕ),
        0 ≤ H → H ≤ exp (C*L^(21*θ/100)) → (P:ℝ) ≤ exp (L^(θ/5)) →
        0 < d → (∀ i, 0 < v i) → (∏ i, (v i)⁻¹) ≤ exp C →
        (∀ m, ‖ξ m‖ ≤ 1) → (∀ i k x, x ∈ B i → x ∈ B k → i=k) →
        ∀ (I : Finset (Actual K P θ L H)) (b : Actual K P θ L H → RootBox),
          (∀ i ∈ I, (b i).Valid i U V) →
          (∀ i ∈ I, ∀ j, (codeOp i j).Valid B) →
          (∀ i ∈ I, ∀ j, d ≤ ((codeOp i j).sharedProd:ℝ)) →
          ‖(∑ i ∈ I, (b i).physical i v d α ξ) / ((U*V:ℝ):ℂ)‖ ≤
            exp (-(E*d6PathLength θ L*log L)) := by
  filter_upwards [eventually_coded_family hθ ht hd he (show 0 ≤ C+1 by positivity) A K,
    eventually_actual_cost hθ ht hc K] with L hcode hcost
  intro U V α a r hu hv huv hv' hr hr' hcop herr H d P v ξ B hH hH' hP hd' hV hR hξ hB I b hb hop hshare
  have hrad : 1 ≤ coordRadius (d6PathLength θ L) H := by
    unfold coordRadius
    apply Nat.ceil_pos.mpr
    positivity
  have hcost' := hcost H (exp C) P hH hH' le_rfl hP
  have hbound := hcode U V α a r hu hv huv hv' hr hr' hcop herr _ _ _ _ (exp C) d v
    (Nat.succ_pos (marks θ L)) hrad hd' hV hR hcost' I b sharedValues (labelPhase ξ) hb
    (fun i _ => labelPhase_norm ξ hξ i) hshare
  have hsum := sum_congr (s₁ := I) rfl
    (fun i hi => physical_root_sum (b i) i v d α ξ hB (hop i hi))
  rw [hsum]
  exact hbound

end SmoothPred.D5
end
end

end
