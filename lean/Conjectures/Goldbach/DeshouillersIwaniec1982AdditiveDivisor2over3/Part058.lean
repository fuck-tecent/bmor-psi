import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part057
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part055

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary DiAdditiveResearch.Signed Filter
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 550000 in
def windowBudget (W : ℝ → ℂ) (x : ℝ) := ‖deriv W x‖+‖W x‖/x
set_option maxHeartbeats 550000 in
def shapeBox : Set DivisorShape :=
  (Icc (-8:ℝ) 8 ×ˢ (Icc (-8:ℝ) 8 ×ˢ Icc (0:ℝ) 64)) ×ˢ
    (Metric.closedBall (0:ℂ) 1 ×ˢ (Metric.closedBall (0:ℂ) 1 ×ˢ Metric.closedBall (0:ℂ) 1))

set_option maxHeartbeats 550000 in
theorem shapeBox_compact : IsCompact shapeBox :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))

set_option maxHeartbeats 550000 in
theorem normalized_window_coeff {z : ℂ} {B : ℝ} (hB : 0 ≤ B) (hz : ‖z‖ ≤ B) :
    ‖z/(B:ℂ)‖ ≤ 1 ∧ (B:ℂ)*(z/(B:ℂ))=z := by
  by_cases hb : B=0
  · subst B;have h : z=0 := norm_le_zero_iff.mp hz;simp [h]
  have hpos := hB.lt_of_ne (Ne.symm hb)
  have hne : (B:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  refine ⟨?_,by field_simp⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hB]
  exact (div_le_one hpos).mpr hz

set_option maxHeartbeats 550000 in
theorem actual_shape_data (W : ℝ → ℂ) (h g i : ℕ) (R p : ℝ) {x : ℝ} (hx : 0 < x) (hp : p ∈ Icc (0:ℝ) 64) :
    let B := windowBudget W x
    let S := actualShape W h g i R x p B
    0 ≤ B ∧ S ∈ shapeBox ∧ (B:ℂ)*S.2.1=deriv W x ∧ (B:ℂ)*S.2.2.1=W x/((x+h:ℝ):ℂ) ∧
      (B:ℂ)*S.2.2.2=W x/(x:ℂ) := by
  let B := windowBudget W x
  have hB : 0 ≤ B := by dsimp [B,windowBudget];positivity
  have hv : ‖W x‖/x ≤ B := le_add_of_nonneg_left (norm_nonneg _)
  have hd : ‖deriv W x‖ ≤ B := le_add_of_nonneg_right (by positivity)
  have hw : ‖W x/(x:ℂ)‖ ≤ B := by simpa only [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] using hv
  have hw' : ‖W x/((x+h:ℝ):ℂ)‖ ≤ B := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < x+(h:ℝ))]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) hx (by linarith [Nat.cast_nonneg (α:=ℝ) h])).trans hv
  obtain ⟨ha₁,ha₂⟩ := normalized_window_coeff hB hd
  obtain ⟨hb₁,hb₂⟩ := normalized_window_coeff hB hw'
  obtain ⟨hc₁,hc₂⟩ := normalized_window_coeff hB hw
  refine ⟨hB,⟨⟨clipShift_mem _,clipShift_mem _,hp⟩,?_,?_,?_⟩,ha₂,hb₂,hc₂⟩ <;> simpa only [Metric.mem_closedBall,dist_zero_right] using ‹_›

set_option maxHeartbeats 550000 in
theorem mixed_const {F : ℝ → ℝ → ℂ} {D : ℝ} (h : MixedBound F D) (c : ℂ) :
    MixedBound (fun a b => c*F a b) (‖c‖*D) := by
  obtain ⟨X,Y,hX,hY,bound⟩ := h
  refine ⟨fun a b => c*X a b,fun a b => c*Y a b,fun a ha b hb => (hX a ha b hb).const_mul _,
    fun a ha b hb => (hY a ha b hb).const_mul _,?_⟩
  intro a ha b hb;rw [norm_mul];exact mul_le_mul_of_nonneg_left (bound a ha b hb) (norm_nonneg c)
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary DiAdditiveResearch.Signed Filter
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 800000 in
def timeDomain (b : Bool) : Set ℝ := if b then Icc 1 8 else Icc 0 (Real.log 8)
set_option maxHeartbeats 800000 in
def windowTrace (b : Bool) (F : ℝ → ℝ → ℝ → ℂ) (a c t : ℝ) :=
  if b then F a c t/(t:ℂ) else F a c (Real.exp t)

set_option maxHeartbeats 800000 in
theorem timeDomain_compact (b : Bool) : IsCompact (timeDomain b) := by cases b <;> exact isCompact_Icc

set_option maxHeartbeats 800000 in
theorem actual_mixed_jet (intrinsic : Bool) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ) (h g i : ℕ) (R x p V : ℝ), 0 < x → 0 ≤ R → V ≠ 0 →
    p ∈ Icc (0:ℝ) 64 →
    (∀ a b, p*Real.sqrt (boundedCoordinate b/boundedCoordinate a) ∈ Icc (1/64:ℝ) 64) →
    ∀ t ∈ timeDomain intrinsic,
      MixedBound (fun a b => iteratedDeriv j (windowTrace intrinsic (smoothBoxWindow W h g i R x p V) a b) t)
        (R*windowBudget W x*C/Real.sqrt |V|) := by
  obtain ⟨C,hC,H⟩ := chart_mixed_jets (chartAmplitude_smooth intrinsic) shapeBox_compact (timeDomain_compact intrinsic) j
  refine ⟨C,hC,?_⟩
  intro W h g i R x p V hx hR hv hp hr t ht
  let B := windowBudget W x
  let S := actualShape W h g i R x p B
  let c := (R:ℂ)*(B:ℂ)
  obtain ⟨hB,hS,h₁,h₂,h₃⟩ := actual_shape_data W h g i R p hx hp
  let F := smoothBoxWindow W h g i R x p V
  have Hjet (a b : ℝ) : iteratedDeriv j (windowTrace intrinsic F a b) t =
      c*iteratedDeriv j (fun z => chartIntegral V (chartAmplitude intrinsic (S,a,b,z))) t := by
    have eq : windowTrace intrinsic F a b =ᶠ[𝓝 t] fun s => c*chartIntegral V (chartAmplitude intrinsic (S,a,b,s)) := by
      cases intrinsic
      · change t ∈ Icc 0 (Real.log 8) at ht
        have ht' : Real.exp t < 16 := by
          have e := Real.exp_le_exp.mpr ht.2;rw [Real.exp_log (by norm_num)] at e;linarith
        filter_upwards [(Real.continuous_exp.continuousAt.eventually_lt_const ht')] with s hs
        simpa [windowTrace,F,c,S,kernelTime] using chart_represents_window W h g i R x p V B false a b s (hr a b) hs.le h₁ h₂ h₃
      · change t ∈ Icc 1 8 at ht
        filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : (1/2:ℝ)<t) (by linarith [ht.2] : t<16)] with s hs
        have eqs : kernelTime true s=s := positiveTime_eq hs.1.le
        have E := chart_represents_window W h g i R x p V B true a b s (hr a b) (eqs.trans_le hs.2.le) h₁ h₂ h₃
        simpa only [eqs,ite_true,windowTrace,F,c,S] using E
    rw [eq.iteratedDeriv_eq j,iteratedDeriv_const_mul_field]
  change MixedBound (fun a b => iteratedDeriv j (windowTrace intrinsic F a b) t) _
  simp_rw [Hjet]
  have hc : ‖c‖ = R*B := by simp [c,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR,abs_of_nonneg (show 0 ≤ B from hB)]
  have bound := mixed_const (H S hS t ht V hv) c
  rw [hc] at bound
  convert bound using 1 <;> ring

set_option maxHeartbeats 800000 in
theorem mixed_mono {F : ℝ → ℝ → ℂ} {C D : ℝ} (h : MixedBound F C) (hCD : C ≤ D) : MixedBound F D := by
  obtain ⟨X,Y,hX,hY,bound⟩ := h
  exact ⟨X,Y,hX,hY,fun a ha b hb => (bound a ha b hb).trans hCD⟩

set_option maxHeartbeats 800000 in
theorem uniform_mixed_jets (intrinsic : Bool) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ) (h g i : ℕ) (R x p V : ℝ), 0 < x → 0 ≤ R → V ≠ 0 →
    p ∈ Icc (0:ℝ) 64 →
    (∀ a b, p*Real.sqrt (boundedCoordinate b/boundedCoordinate a) ∈ Icc (1/64:ℝ) 64) →
    ∀ j ≤ N, ∀ t ∈ timeDomain intrinsic,
      MixedBound (fun a b => iteratedDeriv j (windowTrace intrinsic (smoothBoxWindow W h g i R x p V) a b) t)
        (R*windowBudget W x*C/Real.sqrt |V|) := by
  choose C hC H using actual_mixed_jet intrinsic
  let K := ∑ j ∈ Finset.range (N+1),C j
  refine ⟨K,Finset.sum_nonneg (fun j _ => hC j),?_⟩
  intro W h g i R x p V hx hR hv hp hr j hj t ht
  have hB : 0 ≤ windowBudget W x := by unfold windowBudget;positivity
  have hK : C j ≤ K := Finset.single_le_sum (fun j _ => hC j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  apply mixed_mono (H j W h g i R x p V hx hR hv hp hr t ht)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK (mul_nonneg hR hB)) (Real.sqrt_nonneg _)
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Signed Filter
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 850000 in
theorem windowConstant_factor (D E B : ℝ) : windowConstant (B*D) (B*E) = B*windowConstant D E := by
  unfold windowConstant;ring

set_option maxHeartbeats 850000 in
/-- Unconditional large sieve for any frequency subrectangle of a dyadic box
touching the actual retained stationary set, at the actual longitudinal weight. -/
theorem retained_arithmetic_rectangle {ν ε : ℝ} (hν : 0 < ν) (hν' : ν < 1/6)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) (h : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ ∀ᶠ M : ℝ in atTop, ∀ (g i j : ℕ) (k l : ℤ) (Δ H K x : ℝ),
    g ∈ h.divisors → (i,j) ∈ radialGrid (weilDivisorLimit M h g) → M^(2/3:ℝ) ≤ Δ →
    x ∈ Icc (M/2) (4*M) → 1/2 ≤ H → 1/2 ≤ K →
    H ≤ |(k:ℝ)| → |(k:ℝ)| ≤ 2*H → K ≤ |(l:ℝ)| → |(l:ℝ)| ≤ 2*K →
    retainedMode M Δ (M^ν) g (i,j) k l →
    ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (U B : Finset ℕ) (flip : Bool),
    (∀ u ∈ U,0 < u) → (∀ b ∈ B,0 < b) →
    (∀ u ∈ U,(u:ℝ)/H ∈ Icc (1:ℝ) (3/2)) → (∀ b ∈ B,(b:ℝ)/K ∈ Icc (1:ℝ) (3/2)) →
    let R := (2:ℝ)^j
    let Q := ((h/g:ℕ):ℝ)*H
    let τ := 2*Real.pi*Real.sqrt (Q*K)/(2:ℝ)^i
    let z := Real.sqrt (x/(h:ℝ))*τ
    let Y := 8*z
    ‖arithmeticRectangle W h g i M R x flip U B‖ ≤
      D*(R*windowBudget W x/Real.sqrt (z/2))*((2+Real.log (2/τ))/Y*
      Real.sqrt (C*(Y^2+Q)*((Q+1)*Y)^ε*(∑ u ∈ U,‖frequencyCoeff flip u‖^2))*
      Real.sqrt (C*(Y^2+K)*((K+1)*Y)^ε*(B.card:ℝ))) := by
  obtain ⟨N,hN,HD⟩ := stationary_sieve_domain hν hν' h
  obtain ⟨C,hC,S⟩ := arithmetic_rectangle_hessian_bound hε hε'
  obtain ⟨A,hA,HA⟩ := uniform_mixed_jets true N
  obtain ⟨E,hE,HE⟩ := uniform_mixed_jets false 6
  refine ⟨C,4*windowConstant A E,hC,mul_nonneg (by norm_num) (windowConstant_nonneg hA hE),?_⟩
  filter_upwards [HD,eventually_ge_atTop (1:ℝ)] with M dom hm
  intro g i j k l Δ H K x hg hs hΔ hx hH hK uk ku bl lb hret W hW U B flip hu hb hU hB
  have hg' := Nat.pos_of_mem_divisors hg
  have hh := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2
  have hd := Nat.div_pos (Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hg)) hg'
  have eq : (g:ℝ)*((h/g:ℕ):ℝ) = h := by exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)
  have hM := zero_lt_one.trans_le hm
  have hx0 : 0 < x := by linarith [hx.1]
  have H0 : 0 < H := by linarith
  have K0 : 0 < K := by linarith
  let R := (2:ℝ)^j
  let τ := 2*Real.pi*Real.sqrt (((h/g:ℕ):ℝ)*H*K)/(2:ℝ)^i
  let z := Real.sqrt (x/(h:ℝ))*τ
  let v := orientation flip*Real.sqrt (x/((g:ℝ)*(h/g:ℕ)))
  let p := Real.sqrt (H*x/((g:ℝ)*K))/R
  let V := v*τ/2
  have hR : 0 < R := by dsimp [R];positivity
  have dom' := dom g i j k l Δ H K x hg hs hΔ hx.1 hH hK uk ku bl lb hret
  change 0 < τ ∧ 8*τ ≤ 1/100 ∧ 1 ≤ |z| ∧ Real.sqrt (2/τ) ≤ |z|^(N-1) at dom'
  have hz0 : 0 < z := mul_pos (Real.sqrt_pos.mpr (div_pos hx0 (Nat.cast_pos.mpr hh))) dom'.1
  rw [abs_of_pos hz0] at dom'
  have ev : |v*τ|=z := by
    dsimp only [v];rw [eq,mul_assoc];change |orientation flip*z|=z
    cases flip <;> simp only [orientation,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_one_mul,abs_neg,abs_of_pos hz0]
  have eV : |V|=z/2 := by dsimp only [V];rw [abs_div,ev,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have V0 : V ≠ 0 := abs_pos.mp (by rw [eV];positivity)
  have rho := stationary_band_radius hM hx hg' H0 K0 uk ku bl lb hret
  have hpR := rho 1 1
  have coord : boundedCoordinate 1=1 := (boundedCoordinate_eq (by norm_num : (1:ℝ) ∈ Icc 1 (3/2))).2
  change p*Real.sqrt (boundedCoordinate 1/boundedCoordinate 1) ∈ Icc (1/32:ℝ) 32 at hpR
  simp [coord] at hpR
  have hp : p ∈ Icc (0:ℝ) 64 := ⟨by linarith [hpR.1],by linarith [hpR.2]⟩
  have hr (a b : ℝ) : p*Real.sqrt (boundedCoordinate b/boundedCoordinate a) ∈ Icc (1/64:ℝ) 64 :=
    ⟨by linarith [(rho a b).1],by linarith [(rho a b).2]⟩
  have B0 : 0 ≤ windowBudget W x := by dsimp [windowBudget];positivity
  let T := R*windowBudget W x/Real.sqrt |V|
  have hT : 0 ≤ T := by dsimp [T];positivity
  have H₁ := HA W h g i R x p V hx0 hR.le V0 hp hr
  have H₂ := HE W h g i R x p V hx0 hR.le V0 hp hr
  have hab : Real.sqrt (2/τ) ≤ |v*τ|^(N-1) := ev ▸ dom'.2.2.2
  have out := S W hW h g i M R x H K hM hx hR H0 K0 hg' hd U B flip hu hb hU hB N (T*A) (T*E) hN
    (mul_nonneg hT hA) (mul_nonneg hT hE) dom'.2.1 (ev ▸ dom'.2.2.1) hab
    (fun j hj t ht => by
      rw [show T*A = R*windowBudget W x*A/Real.sqrt |V| by dsimp only [T];ring]
      exact H₁ j hj t ht)
    (fun j hj t ht => by
      rw [show T*E = R*windowBudget W x*E/Real.sqrt |V| by dsimp only [T];ring]
      exact H₂ j hj t ht)
  dsimp only at out ⊢
  rw [windowConstant_factor,show |orientation flip*Real.sqrt (x/((g:ℝ)*(h/g:ℕ)))*τ|=z from ev] at out
  dsimp only [T] at out;rw [eV] at out
  apply out.trans_eq
  dsimp only [R,z,τ];ring
end
end DiAdditiveResearch.Arithmetic
end
