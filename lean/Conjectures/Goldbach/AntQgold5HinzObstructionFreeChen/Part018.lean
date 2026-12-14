import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part017
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part016
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part008
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part015
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Module.Connected

section
namespace GoldbachDot.HinzEulerSlopePositivity
open Complex

 

theorem local_geometric_three_four_one {a : ℝ} (ha : 0≤a) (ha1 : a<1) {ζ : ℂ} (hζ : ‖ζ‖≤1) :
    0 ≤ 3*((a:ℂ)/(1-a)).re + 4*((a:ℂ)*ζ/(1-(a:ℂ)*ζ)).re +
      ((a:ℂ)*ζ^2/(1-(a:ℂ)*ζ^2)).re := by
  have h₀ : ‖(a:ℂ)‖<1 := by rw [Complex.norm_of_nonneg ha]; exact ha1
  have h₁ : ‖(a:ℂ)*ζ‖<1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hζ).trans_lt h₀
  have h₂ : ‖(a:ℂ)*ζ^2‖<1 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hζ)).trans_lt h₀
  have geo {u : ℂ} (hu : ‖u‖<1) : HasSum (fun n : ℕ => u^(n+1)) (u/(1-u)) := by
    simpa only [pow_succ',div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hu).mul_left u
  rw [← ((hasSum_re (geo h₀)).mul_left 3 |>.add ((hasSum_re (geo h₁)).mul_left 4)
    |>.add (hasSum_re (geo h₂))).tsum_eq]
  apply tsum_nonneg
  intro n
  have hzn : ‖ζ^(n+1)‖≤1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hζ
  have hsq : 0≤1-‖ζ^(n+1)‖^2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hzn)
  simp only [← ofReal_pow,mul_pow,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  rw [← pow_mul, pow_mul', sq, mul_re, ← sq, ← sq, ← sq_norm_sub_sq_re]
  convert (show 0 ≤ a^(n+1)*(2*((ζ^(n+1)).re+1)^2+(1-‖ζ^(n+1)‖^2)) by positivity) using 1
  ring


theorem weighted_geometric_three_four_one {ι : Type*} (a l : ι → ℝ) (ζ : ι → ℂ)
    (ha : ∀ i, 0≤a i ∧ a i<1) (hl : ∀ i, 0≤l i) (hζ : ∀ i, ‖ζ i‖≤1)
    (s0 : Summable (fun i => l i*((a i:ℂ)/(1-a i)).re))
    (s1 : Summable (fun i => l i*((a i:ℂ)*ζ i/(1-(a i:ℂ)*ζ i)).re))
    (s2 : Summable (fun i => l i*((a i:ℂ)*(ζ i)^2/(1-(a i:ℂ)*(ζ i)^2)).re)) :
    0 ≤ 3*(∑' i, l i*((a i:ℂ)/(1-a i)).re) +
      4*(∑' i, l i*((a i:ℂ)*ζ i/(1-(a i:ℂ)*ζ i)).re) +
      (∑' i, l i*((a i:ℂ)*(ζ i)^2/(1-(a i:ℂ)*(ζ i)^2)).re) := by
  rw [← tsum_mul_left,← tsum_mul_left,
    ← (s0.mul_left 3).tsum_add (s1.mul_left 4),← ((s0.mul_left 3).add (s1.mul_left 4)).tsum_add s2]
  apply tsum_nonneg
  intro i
  have h := mul_nonneg (hl i) (local_geometric_three_four_one (ha i).1 (ha i).2 (hζ i))
  nlinarith only [h]


open HinzEulerDerivative

theorem real_logderiv_three_four_one {ι : Type*} (N : ι → ℝ) (W : ι → ℂ)
    (hN : ∀ j, 2≤N j) (hW : ∀ j, ‖W j‖≤1)
    (hsum : ∀ σ : ℝ, 1<σ → Summable fun j => (N j)^(-σ))
    {x : ℝ} (hx : 1<x) (y : ℝ) :
    3*(logDeriv (fun s => exp (∑' j, localLog (N j) 1 s)) (x:ℂ)).re +
      4*(logDeriv (fun s => exp (∑' j, localLog (N j) (W j) s)) ((x:ℂ)+I*(y:ℂ))).re +
      (logDeriv (fun s => exp (∑' j, localLog (N j) ((W j)^2) s))
        ((x:ℂ)+2*I*(y:ℂ))).re ≤ 0 := by
  let z1 : ℂ := (x:ℂ)+I*(y:ℂ)
  let z2 : ℂ := (x:ℂ)+2*I*(y:ℂ)
  have hx0 : 1 < (x:ℂ).re := by simpa using hx
  have hx1 : 1 < z1.re := by simpa [z1,Complex.mul_re] using hx
  have hx2 : 1 < z2.re := by simpa [z2,Complex.mul_re] using hx
  have hW2 j : ‖(W j)^2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hW j)
  change 3*(logDeriv (fun s => exp (∑' j, localLog (N j) 1 s)) (x:ℂ)).re +
      4*(logDeriv (fun s => exp (∑' j, localLog (N j) (W j) s)) z1).re +
      (logDeriv (fun s => exp (∑' j, localLog (N j) ((W j)^2) s)) z2).re ≤ 0
  rw [logDeriv_euler N (fun _ => 1) hN (by simp) hsum hx0,
    logDeriv_euler N W hN hW hsum hx1,
    logDeriv_euler N (fun j => (W j)^2) hN hW2 hsum hx2]
  let A (j : ι) := (N j)^(-x)
  let Z (j : ι) := W j * exp (-(I*(y:ℂ))*(Real.log (N j):ℂ))
  let l (j : ι) := Real.log (N j)
  have hN0 (j) : 0<N j := by linarith [hN j]
  have hN1 (j) : 1<N j := by linarith [hN j]
  have ha (j) : 0≤A j ∧ A j<1 :=
    ⟨Real.rpow_nonneg (hN0 j).le _,Real.rpow_lt_one_of_one_lt_of_neg (hN1 j) (by linarith)⟩
  have hl (j) : 0≤l j := Real.log_nonneg (hN1 j).le
  have hZ (j) : ‖Z j‖≤1 := by
    simpa [Z,norm_mul,norm_exp,Complex.mul_re] using hW j
  have u0 (j) : localPower (N j) 1 (x:ℂ) = (A j:ℂ) := by
    unfold localPower A
    rw [one_mul,Real.rpow_def_of_pos (hN0 j), ofReal_exp]
    congr 1
    push_cast
    ring
  have u1 (j) : localPower (N j) (W j) z1 = (A j:ℂ)*Z j := by
    have h := u0 j
    rw [localPower,one_mul] at h
    simp only [localPower,z1,neg_add,add_mul,exp_add,Z]
    rw [h]
    ring
  have u2 (j) : localPower (N j) ((W j)^2) z2 = (A j:ℂ)*Z j^2 := by
    have h := u0 j
    rw [localPower,one_mul] at h
    simp only [localPower,z2,neg_add,add_mul,exp_add,Z]
    have he : -(2*I*(y:ℂ))*(Real.log (N j):ℂ) =
      (2:ℕ)* (-(I*(y:ℂ))*(Real.log (N j):ℂ)) := by push_cast; ring
    rw [h,he,exp_nat_mul]
    ring
  let L0 (j : ι) := l j*((A j:ℂ)/(1-A j)).re
  let L1 (j : ι) := l j*((A j:ℂ)*Z j/(1-(A j:ℂ)*Z j)).re
  let L2 (j : ι) := l j*((A j:ℂ)*Z j^2/(1-(A j:ℂ)*Z j^2)).re
  have e0 (j) : (localSlope (N j) 1 (x:ℂ)).re = -L0 j := by
    simp [localSlope,u0,L0,l,div_eq_mul_inv,Complex.mul_re]
    ring
  have e1 (j) : (localSlope (N j) (W j) z1).re = -L1 j := by
    simp [localSlope,u1,L1,l,div_eq_mul_inv,Complex.mul_re]
    ring
  have e2 (j) : (localSlope (N j) ((W j)^2) z2).re = -L2 j := by
    simp [localSlope,u2,L2,l,div_eq_mul_inv,Complex.mul_re]
    ring
  have hs0 := (summable_localSlope_norm N (fun _ => 1) hN (by simp) hsum hx0).of_norm
  have hs1 := (summable_localSlope_norm N W hN hW hsum hx1).of_norm
  have hs2 := (summable_localSlope_norm N (fun j => (W j)^2) hN hW2 hsum hx2).of_norm
  have H0 : Summable L0 := by simpa only [e0, neg_neg] using ((hasSum_re hs0.hasSum).summable.neg)
  have H1 : Summable L1 := by simpa only [e1, neg_neg] using ((hasSum_re hs1.hasSum).summable.neg)
  have H2 : Summable L2 := by simpa only [e2, neg_neg] using ((hasSum_re hs2.hasSum).summable.neg)
  rw [re_tsum hs0,re_tsum hs1,re_tsum hs2]
  simp_rw [e0,e1,e2,tsum_neg]
  have h := weighted_geometric_three_four_one A l Z ha hl hZ H0 H1 H2
  change 0 ≤ 3*(∑' j, L0 j)+4*(∑' j, L1 j)+(∑' j, L2 j) at h
  linarith

end GoldbachDot.HinzEulerSlopePositivity

end

section
namespace GoldbachDot.HinzEulerLower
open Complex HinzEulerPositivity

 

theorem euler_norm_lower {ι : Type*} (u : ι → ℂ) (hs : Summable fun j => ‖u j‖)
    (h₁ : ∀ j, ‖u j‖<1) :
    Real.exp (-(∑' j, ‖u j‖)) ≤ ‖factorL u‖ := by
  have hs' := hs.of_norm.clog_one_sub.neg
  rw [factorL,norm_exp,Real.exp_le_exp,re_tsum hs']
  have hh (j : ι) : -‖u j‖ ≤ (-log (1-u j)).re := by
    have h0 : 1-u j ≠ 0 := by
      intro he
      have h := h₁ j
      rw [← sub_eq_zero.mp he,norm_one] at h
      exact (lt_irrefl _ h)
    have hn : 0 < ‖1-u j‖ := norm_pos_iff.mpr h0
    have hg := Real.log_le_sub_one_of_pos hn
    have ht : ‖1-u j‖ ≤ 1+‖u j‖ := by simpa using norm_sub_le (1:ℂ) (u j)
    rw [neg_re,Complex.log_re]
    linarith
  simpa only [tsum_neg] using (hs.neg.tsum_le_tsum hh (hasSum_re hs'.hasSum).summable)

end GoldbachDot.HinzEulerLower

end

section
namespace GoldbachDot.HinzGoldenSlope
open Complex HinzGoldenEuler HinzGoldenEulerBoundary HinzMitsuiModes
open HinzEulerDerivative HinzEulerPositivity HinzEulerSlopePositivity HinzEulerLower
open scoped Classical NumberField Topology
open Filter Set
noncomputable section
set_option maxHeartbeats 900000 in
local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (1 : ℚ) 1)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
set_option maxHeartbeats 900000 in
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

set_option maxHeartbeats 900000 in
abbrev PS := IsDedekindDomain.HeightOneSpectrum (𝓞 K)
set_option maxHeartbeats 900000 in
noncomputable def N (p : PS) : ℝ := Ideal.absNorm p.asIdeal

set_option maxHeartbeats 900000 in
theorem N_ge_two (p : PS) : 2≤N p := by
  have h0 : Ideal.absNorm p.asIdeal ≠ 0 := fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm p.asIdeal ≠ 1 := fun h => p.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have h : 2 ≤ Ideal.absNorm p.asIdeal := by omega
  change (2:ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ)
  exact_mod_cast h

set_option maxHeartbeats 900000 in
noncomputable def W {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (k : ℤ) (p : PS) : ℂ :=
  idealMode ht hn hr k (toGoldenIdeals p.asIdeal)

set_option maxHeartbeats 900000 in
theorem hj (p : PS) : toGoldenIdeals p.asIdeal≠⊥ := by
  intro h
  have sole : toGoldenIdeals (⊥ : Ideal (𝓞 K)) = ⊥ := Ideal.map_bot
  exact p.ne_bot (toGoldenIdeals.injective (h.trans sole.symm))

set_option maxHeartbeats 900000 in
theorem Wnorm {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (k : ℤ) (p : PS) :
    ‖W ht hn hr k p‖=1 := idealMode_norm ht hn hr k _ (hj p)

set_option maxHeartbeats 900000 in
theorem N_summable {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (σ : ℝ) (hσ : 1<σ) :
    Summable fun p : PS => (N p)^(-σ) := by
  have hsum0 := goldenAngular_summable ht hn hr 0 (σ:ℂ) (by simpa using hσ)
  let E : PS ↪ Ideal HinzVaughan.GI := ⟨fun p => toGoldenIdeals p.asIdeal,
    fun p q h => IsDedekindDomain.HeightOneSpectrum.ext (toGoldenIdeals.injective h)⟩
  have h := hsum0.comp_injective E.injective
  change Summable (fun p : PS => ‖idealMode ht hn hr 0 (toGoldenIdeals p.asIdeal) *
      (Ideal.absNorm (toGoldenIdeals p.asIdeal):ℂ)^(-(σ:ℂ))‖) at h
  have he (p : PS) : ‖idealMode ht hn hr 0 (toGoldenIdeals p.asIdeal) *
      (Ideal.absNorm (toGoldenIdeals p.asIdeal):ℂ)^(-(σ:ℂ))‖ = (N p)^(-σ) := by
    rw [mode_zero ht hn hr (hj p),one_mul,transport_absNorm]
    change ‖(N p:ℂ)^(-(σ:ℂ))‖ = (N p)^(-σ)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [N_ge_two p])]
    simp
  simpa only [he] using h

set_option maxHeartbeats 900000 in
theorem angularL_logEuler_eq {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) {z : ℂ} (hz : 1<z.re) :
    angularL ht hn hr k z = exp (∑' p : PS, localLog (N p) (W ht hn hr k p) z) := by
  have hp := goldenAngularEuler_hasProd ht hn hr k z hz
  have hu (p : PS) : localPower (N p) (W ht hn hr k p) z =
      W ht hn hr k p * (Ideal.absNorm p.asIdeal:ℂ)^(-z) := by
    have hp0 : 0<N p := by linarith [N_ge_two p]
    have hc : (N p:ℂ)≠0 := by exact_mod_cast hp0.ne'
    change W ht hn hr k p * exp (-z*(Real.log (N p):ℂ)) =
      W ht hn hr k p * (N p:ℂ)^(-z)
    rw [Complex.cpow_def_of_ne_zero hc,← Complex.ofReal_log hp0.le,mul_comm (-z)]
  have hp' : HasProd (fun p : PS => (1-localPower (N p) (W ht hn hr k p) z)⁻¹)
      (angularL ht hn hr k z) :=
    hp.congr_fun (fun p => congrArg (fun x : ℂ => (1-x)⁻¹) (hu p))
  have hpow : Summable (fun p : PS => ‖localPower (N p) (W ht hn hr k p) z‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (N_summable ht hn hr z.re hz)
    intro p
    rw [norm_localPower (by linarith [N_ge_two p]),Wnorm,one_mul]
  exact (factorL_eq_of_hasProd _ hpow.of_norm (fun p =>
    (localPower_small (N_ge_two p) (Wnorm ht hn hr k p).le hz.le).trans_lt (by norm_num)) hp').symm

set_option maxHeartbeats 900000 in
theorem angularL_logDeriv_three_four_one {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) {x : ℝ} (hx : 1<x) (y : ℝ) :
    3*(logDeriv (angularL ht hn hr 0) (x:ℂ)).re +
      4*(logDeriv (angularL ht hn hr k) ((x:ℂ)+I*(y:ℂ))).re +
      (logDeriv (angularL ht hn hr (2*k)) ((x:ℂ)+2*I*(y:ℂ))).re ≤ 0 := by
  have hopen : IsOpen {z : ℂ | 1<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have he (j : ℤ) (z : ℂ) (hz : 1<z.re) :
      logDeriv (angularL ht hn hr j) z =
        logDeriv (fun s => exp (∑' p : PS, localLog (N p) (W ht hn hr j p) s)) z := by
    apply Filter.EventuallyEq.eq_of_nhds
    apply logDeriv_congr_nhds
    filter_upwards [hopen.mem_nhds hz] with u hu
    exact angularL_logEuler_eq ht hn hr j hu
  rw [he 0 _ (by simpa using hx),he k _ (by simpa [Complex.mul_re] using hx),
    he (2*k) _ (by simpa [Complex.mul_re] using hx)]
  have h0 (p : PS) : W ht hn hr 0 p=1 := mode_zero ht hn hr (hj p)
  have h₂ (p : PS) : W ht hn hr (2*k) p=(W ht hn hr k p)^2 := mode_double ht hn hr k (hj p)
  simpa only [h0,h₂] using real_logderiv_three_four_one N (W ht hn hr k) N_ge_two
    (fun p => (Wnorm ht hn hr k p).le) (N_summable ht hn hr) hx y

end
end GoldbachDot.HinzGoldenSlope

end

section
namespace GoldbachDot.HinzGoodCircle
open Complex Set Metric MeromorphicOn Function

 

theorem exists_radius_avoiding_zeros {f : ℂ → ℂ} {R a b : ℝ}
    (ha : 0≤a) (hab : a<b) (hb : b≤R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (h0 : f 0≠0) :
    ∃ ρ : ℝ, a<ρ ∧ ρ<b ∧ ∀ z∈sphere (0:ℂ) ρ, f z≠0 := by
  have hR : 0<R := ((ha.trans_lt hab).trans_le hb)
  have h0b : (0:ℂ)∈closedBall 0 R := mem_closedBall_self hR.le
  have ho0 : meromorphicOrderAt f 0 = 0 :=
    (hf 0 h0b).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h0
  have ho := (hf.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem
    ⟨⟨0,h0b⟩,(convex_closedBall (0:ℂ) R).isPreconnected⟩).mp
      ⟨0,h0b,by simp [ho0]⟩
  let d := divisor f (closedBall (0:ℂ) R)
  have hd : d.support.Finite := d.finiteSupport (isCompact_closedBall _ _)
  have hfin : (norm '' d.support : Set ℝ).Finite := hd.image _
  obtain ⟨ρ,hρ,hn⟩ := ((Set.Ioo_infinite hab).sdiff hfin).nonempty
  refine ⟨ρ,hρ.1,hρ.2,?_⟩
  intro z hz hfz
  have hzr : ‖z‖=ρ := mem_sphere_zero_iff_norm.mp hz
  have hzR : z∈closedBall (0:ℂ) R := mem_closedBall_zero_iff.mpr (hzr.le.trans (hρ.2.le.trans hb))
  have hδ : d z≠0 := by
    intro hd0
    have h := hd0
    dsimp only [d] at h
    rw [divisor_apply hf.meromorphicOn hzR,WithTop.untop₀_eq_zero] at h
    exact (hf z hzR).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp
      (h.resolve_right (ho z hzR)) hfz
  exact hn ⟨z,hδ,hzr⟩

end GoldbachDot.HinzGoodCircle

end

section
namespace GoldbachDot.HinzCanonicalResidual
open Complex Metric Set MeromorphicOn Function

 

theorem residual_norm_on_sphere {f g : ℂ → ℂ} {R : ℝ} (hR : 0<R)
    (D : Complex.ECanonicalDecomp f g R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hn : ∀ w ∈ sphere (0:ℂ) R, f w≠0)
    {w : ℂ} (hw : w∈sphere (0:ℂ) R) : ‖g w‖=‖f w‖ := by
  have hwb : w∈closedBall (0:ℂ) R := sphere_subset_closedBall hw
  have ha := hf w hwb
  have ho : meromorphicOrderAt f w = 0 :=
    ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hn w hw)
  have hh := D.log_norm_eq hwb ho hR
  rw [ha.meromorphicTrailingCoeffAt_of_ne_zero (hn w hw)] at hh
  have hsum1 : (∑ᶠ i, (divisor f (ball (0:ℂ) R) i : ℝ)*Real.log ‖canonicalFactor R i w‖) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro i
    by_cases hi : divisor f (ball (0:ℂ) R) i = 0
    · simp [hi]
    · have hi' := (divisor f (ball (0:ℂ) R)).supportWithinDomain hi
      rw [norm_canonicalFactor_eval_circle_eq_one hi' hw, Real.log_one, mul_zero]
  have hsum2 : (∑ᶠ i, (divisor f (sphere (0:ℂ) R) i : ℝ)*Real.log ‖w-i‖) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro i
    by_cases hi : i ∈ sphere (0:ℂ) R
    · have hh' : meromorphicOrderAt f i = 0 :=
        (hf i (sphere_subset_closedBall hi)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hn i hi)
      rw [divisor_apply (hf.meromorphicOn.mono_set sphere_subset_closedBall) hi, hh']
      simp
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem (divisor f (sphere (0:ℂ) R)) hi]
      simp
  rw [hsum1,hsum2,sub_zero,zero_add] at hh
  exact Real.strictMonoOn_log.injOn (norm_pos_iff.mpr (D.ne_zero w hwb))
    (norm_pos_iff.mpr (hn w hw)) hh


theorem residual_center_norm_lower {f g : ℂ → ℂ} {R : ℝ} (hR : 0<R)
    (D : Complex.ECanonicalDecomp f g R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hn : ∀ w ∈ sphere (0:ℂ) R, f w≠0) (h0 : f 0≠0) : ‖f 0‖ ≤ ‖g 0‖ := by
  have hb : (0:ℂ) ∈ closedBall 0 R := mem_closedBall_self hR.le
  have hb' : (0:ℂ) ∈ ball 0 R := mem_ball_self hR
  have ha := hf 0 hb
  have ho : meromorphicOrderAt f 0 = 0 :=
    ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h0
  have hh := D.log_norm_eq hb ho hR
  rw [ha.meromorphicTrailingCoeffAt_of_ne_zero h0] at hh
  have hsum1 : 0 ≤ (∑ᶠ i, (divisor f (ball (0:ℂ) R) i : ℝ)*Real.log ‖canonicalFactor R i 0‖) := by
    apply finsum_nonneg
    intro i
    by_cases hi : divisor f (ball (0:ℂ) R) i = 0
    · simp [hi]
    · have hbi := (divisor f (ball (0:ℂ) R)).supportWithinDomain hi
      have hin : ‖i‖ < R := mem_ball_zero_iff.mp hbi
      have hi0 : i ≠ 0 := by
        intro he; subst i
        exact hi (by rw [divisor_apply (hf.meromorphicOn.mono_set ball_subset_closedBall) hb',ho]; simp)
      have hcan : ‖canonicalFactor R i 0‖ = R/‖i‖ := by
        rw [canonicalFactor_apply, mul_zero, sub_zero, zero_sub, norm_div, norm_pow,
          norm_mul, Complex.norm_of_nonneg hR.le, norm_neg]
        field_simp
      have hd : 0 ≤ divisor f (ball (0:ℂ) R) i :=
        (hf.mono ball_subset_closedBall).divisor_nonneg i
      apply mul_nonneg (by exact_mod_cast hd)
      rw [hcan]
      exact Real.log_nonneg ((le_div_iff₀ (norm_pos_iff.mpr hi0)).mpr (by linarith))
  have hsum2 : (∑ᶠ i, (divisor f (sphere (0:ℂ) R) i : ℝ)*Real.log ‖0-i‖) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro i
    by_cases hi : i ∈ sphere (0:ℂ) R
    · have hh' : meromorphicOrderAt f i = 0 :=
        (hf i (sphere_subset_closedBall hi)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hn i hi)
      rw [divisor_apply (hf.meromorphicOn.mono_set sphere_subset_closedBall) hi, hh']
      simp
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem (divisor f (sphere (0:ℂ) R)) hi]
      simp
  rw [hsum2,sub_zero] at hh
  exact (Real.log_le_log_iff (norm_pos_iff.mpr h0) (norm_pos_iff.mpr (D.ne_zero 0 hb))).mp (by linarith)


open Filter
open scoped Topology

 



private theorem diff_of_exp_eq {U : Set ℂ} (hU : IsOpen U) {L g : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L U) (hg : ContinuousOn g U) (he : EqOn (exp ∘ g) L U) :
    DifferentiableOn ℂ g U := by
  intro z hz
  have hgc : ContinuousAt g z := (hg z hz).continuousAt (hU.mem_nhds hz)
  have hLc : DifferentiableAt ℂ L z := (hL z hz).differentiableAt (hU.mem_nhds hz)
  have hs := Complex.hasStrictDerivAt_exp (g z)
  let inv := hs.localInverse Complex.exp (Complex.exp (g z)) (g z) (Complex.exp_ne_zero _)
  have hi : DifferentiableAt ℂ inv (L z) := by
    rw [← he hz]
    exact (hs.to_localInverse (Complex.exp_ne_zero _)).hasDerivAt.differentiableAt
  have heq : (fun w ↦ inv (L w)) =ᶠ[𝓝 z] g := by
    have hlocal := hgc.eventually (hs.eventually_left_inverse (Complex.exp_ne_zero _))
    filter_upwards [hlocal, hU.mem_nhds hz] with w hw hwU
    simpa only [← he hwU, Function.comp_apply] using hw
  exact ((hi.comp z hLc).congr_of_eventuallyEq heq.symm).differentiableWithinAt

theorem normalized_residual_log {f g : ℂ → ℂ} {R B : ℝ} (hR : 0<R)
    (D : Complex.ECanonicalDecomp f g R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hn : ∀ w ∈ sphere (0:ℂ) R, f w≠0) (h0 : f 0≠0)
    (hB : ∀ w ∈ sphere (0:ℂ) R, ‖f w‖ ≤ B) :
    ∃ l : ℂ → ℂ, DifferentiableOn ℂ l (ball 0 R) ∧ l 0 = 0 ∧
      EqOn (fun z => exp (l z)*g 0) g (ball 0 R) ∧
      ∀ w ∈ ball (0:ℂ) R, (l w).re ≤ Real.log (B/‖f 0‖) := by
  have hb : (0:ℂ)∈ball 0 R := mem_ball_self hR
  have hg0 := D.ne_zero 0 (ball_subset_closedBall hb)
  have hgsmall : ∀ z ∈ ball (0:ℂ) R, ‖g z‖≤B := by
    intro z hz
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (D.analyticOnNhd.differentiableOn.diffContOnCl_ball subset_rfl) _ (subset_closure hz)
    intro w hw
    have hw' : w ∈ sphere (0:ℂ) R := frontier_ball_subset_sphere hw
    exact (residual_norm_on_sphere hR D hf hn hw').le.trans (hB w hw')
  let : ContractibleSpace (ball (0:ℂ) R) := contractibleSpace_ball hR
  have hsc : IsSimplyConnected (ball (0:ℂ) R) := by
    change SimplyConnectedSpace (ball (0:ℂ) R)
    infer_instance
  have hdiff := D.analyticOnNhd.differentiableOn.mono ball_subset_closedBall
  obtain ⟨q,hq,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball
    hdiff.continuousOn (by rintro ⟨z,hz,hz0⟩; exact D.ne_zero z (ball_subset_closedBall hz) hz0)
  have hqdiff := diff_of_exp_eq isOpen_ball hdiff hq he
  have hl (w) (hw : w∈ball (0:ℂ) R) : exp (q w-q 0)*g 0 = g w := by
    rw [exp_sub,show exp (q w)=g w from he hw,show exp (q 0)=g 0 from he hb,div_mul_cancel₀ _ hg0]
  refine ⟨fun x => q x-q 0,hqdiff.sub_const _,sub_self _,hl,?_⟩
  intro w hw
  have hgpos : 0 < ‖g 0‖ := norm_pos_iff.mpr hg0
  have hfpos : 0 < ‖f 0‖ := norm_pos_iff.mpr h0
  have hL := congrArg norm (hl w hw)
  rw [norm_mul,norm_exp] at hL
  have hr : Real.exp ((q w-q 0).re) ≤ B/‖f 0‖ := by
    rw [le_div_iff₀ hfpos]
    exact (mul_le_mul_of_nonneg_left (residual_center_norm_lower hR D hf hn h0)
      (Real.exp_nonneg _)).trans (hL.le.trans (hgsmall w hw))
  have hpos : 0 < B/‖f 0‖ := (Real.exp_pos _).trans_le hr
  exact (Real.le_log_iff_exp_le hpos).mpr hr

end GoldbachDot.HinzCanonicalResidual

end
