import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series40
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series42
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series50
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series56
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series59
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series62
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series64
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series65

-- Adapted for this bundle from SuperPolyChar2.Part64AxisOneEndpoint. See entry for licenses and changes.
section Part64AxisOneEndpoint
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2A
open GoldbachF2tExp2CorrAux.Part27a2B GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part34 Part36b1b Part63
open scoped Classical
noncomputable section
noncomputable local instance localFinite67x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite67x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
theorem axisOne_long_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) (C B : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d l z : ℕ,
    3*(Nat.clog 2 n)^2+l ≤ d → 68*n ≤ J*(n-2*d) → (z:ℝ)+1 ≤ δ*(n:ℝ) →
    ∀ h : K[X], IsMonicOfDegree h (n+2) →
    ∀ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ),
    (∀ A : MonicDegK K (l+(n+1-d-l)), ‖α A.val‖ ≤ compactDivisorMass A.val ^ C) →
    (∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C) →
    (∀ M, ∀ E ∈ L M, E.Monic ∧ E.natDegree ≤ z) →
    (∀ M, ∀ E ∈ L M, ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) →
    ‖compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n+1-d-l)
      (compactAxisCoupled h α β (compactAxisShortTag L γ)) / (qK K:ℂ)^(n+1)‖ * (n:ℝ)^B ≤ 1 := by
  obtain ⟨R,hR,N₁,hN₁⟩ := compact_axis_pair_params hJ
  obtain ⟨N₂,hN₂⟩ := axisOne_offdiagonal_uniform K hJ C B
  let p := 2*compactAxisAlphaCut (B+3) (2*C+2) C
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  have hq' : (1:ℝ) < qK K := by exact_mod_cast hq
  obtain ⟨δ,hδ,hδR,habs⟩ := compact_axis_gain_absorb (qK K:ℝ) hq' hR J C (2*(B+p)+2)
  obtain ⟨A,hA,hτ⟩ := compact_axis_tau_envelope K hδ
  obtain ⟨N₃,hN₃⟩ := habs A hA
  refine ⟨δ,hδ,max 4 (max N₁ (max N₂ N₃)),?_⟩
  intro n hn d l z hg hw hz h hh α β L γ hα hβ hL hγ
  obtain ⟨hn₀,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hn₁,hn''⟩ := max_le_iff.mp hn'
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hn''
  obtain ⟨v,H,D,hJv,hH,hv,_,hRD,hpoly,hD,hbH,hsch⟩ := hN₁ n hn₁ _ hq
  obtain ⟨r,k,m,hr,_,_,ha,hm,hk,hmon,ht,hρ,hpay⟩ := hN₂ n hn₂ d l v hg hw hJv
  let T : K[X] → K[X] → Finset K[X] := fun M F =>
    if F = 0 then ∅ else (L M).filter (fun E => E ∣ F)
  have hT (M F) : T M F ⊆ monicDivisorsK F := by
    by_cases hf : F = 0
    · simp [T,hf]
    intro E hE
    rw [show T M F = (L M).filter (fun E => E ∣ F) from ite_eq_right hf] at hE
    exact (mem_monicDivisorsK hf).mpr ⟨(hL _ _ (mem_filter.mp hE).1).1,(mem_filter.mp hE).2⟩
  have hTag (M F : K[X]) (hf : F ≠ 0) :
      compactAxisTag T γ M F = compactAxisShortTag L γ M F := by
    simp only [compactAxisTag,T,ite_eq_right hf,compactAxisShortTag]
  have hsame : compactAxisCoupled h α β (compactAxisShortTag L γ) =
      compactAxisCoupled h α β (compactAxisTag T γ) := by
    funext D₀ A₀ M F
    by_cases hf : F = 0
    · simp [compactAxisCoupled,hf,muK_zero]
    · simp only [compactAxisCoupled,hTag M F hf]
  have hγ' (M F) (E) (hE : E ∈ T M F) :
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C := by
    by_cases hf : F = 0
    · simp [T,hf] at hE
    rw [show T M F = (L M).filter (fun E => E ∣ F) from ite_eq_right hf] at hE
    exact hγ _ _ (mem_filter.mp hE).1
  have hshort : 2*z ≤ H := by
    have hRD' : (n:ℝ) ≤ (R:ℝ)*D := by exact_mod_cast hRD
    have hsz : (2:ℝ)*(z:ℝ) ≤ D := by
      calc
        (2:ℝ)*(z:ℝ) ≤ 2*δ*n := by linarith only [hz]
        _ ≤ 2*δ*((R:ℝ)*D) := mul_le_mul_of_nonneg_left hRD' (by positivity)
        _ ≤ D := by rw [← mul_assoc]; exact mul_le_of_le_one_left (by positivity) hδR
    have hd : 2*z ≤ D := by exact_mod_cast hsz
    omega
  have hq0 : 0 < (qK K:ℝ) := zero_lt_one.trans hq'
  have hcard : (qK K:ℝ)^(z+1) ≤ (qK K:ℝ)^(δ*(n:ℝ)) := by
    rw [← Real.rpow_natCast (qK K:ℝ) (z+1),Nat.cast_add,Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le hq'.le hz
  rw [hsame]
  refine (hpay h hh α β T γ hα hβ hT hγ').2 ?_
  exact (axisOne_signed_cross_bound ⟨0,hJ⟩ hmon.injective hh hn₀ ha hm hk hr hρ ht
    hH hv hpoly hD hbH hsch β _ L γ hTag hL hβ hγ
    (mul_pos hA (Real.rpow_pos_of_pos hq0 _)) hcard (hτ n) hshort).trans
      (hN₃ n hn₃ D hRD)

set_option maxHeartbeats 4000000 in
theorem axisOne_source_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0< J) (C B : ℕ) :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ n : ℕ, N≤ n → ∀ d l z : ℕ,
    3*(Nat.clog 2 n)^2+l≤ d → 68*n≤ J*(n-2*d) → (z:ℝ)+1≤η*(n:ℝ) →
    ∀ h : K[X], IsMonicOfDegree h (n+2) →
    ∀ (α β : K[X]→ℂ) (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ),
    (∀ A : MonicDegK K (n+1-d), ‖α A.val‖≤ compactDivisorMass A.val^C) →
    (∀ D : MonicDegK K d, ‖β D.val‖≤ compactDivisorMass D.val^C) →
    (∀ M E, E∈ L M → E.Monic ∧ E.natDegree≤ z) →
    (∀ M E, E∈ L M → ‖γ M E‖≤ compactDivisorMass M^C * compactDivisorMass E^C) →
    ‖axisOneSourceSum (n+2) h d l α β (compactAxisShortTag L γ) / (qK K:ℂ)^(n+1)‖ *
      (n:ℝ)^B≤1 := by
  obtain ⟨η,hη,N,hN⟩ := axisOne_long_uniform K hJ C B
  refine ⟨η,hη,max N 1,?_⟩
  intro n hn d l z hdi hwin hz h hh α β L γ hα hβ hL hγ
  have hn₁ : 1≤ n := (le_max_right _ _).trans hn
  have hd : 2*d≤ n := by
    by_contra! h
    rw [show n-2*d=0 by omega,Nat.mul_zero] at hwin
    omega
  have hdl : d+l≤ n+1 := by omega
  have he : l+(n+1-d-l)=n+1-d := by omega
  have hp := hN n ((le_max_left _ _).trans hn) d l z hdi hwin hz h hh α β L γ
    (by rwa [he]) hβ hL hγ
  rw [axisOne_source_eq (by omega : d+l≤ n+2-1) (by omega : 1≤ n+2)
    hh α β (compactAxisShortTag L γ),show n+2-1=n+1 by omega]
  exact hp

end
end SuperPolyChar2.Part64

end Part64AxisOneEndpoint

-- Adapted for this bundle from SuperPolyChar2.Part64CollarPair. See entry for licenses and changes.
section Part64CollarPair
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S94Ch3 SuperPolyChar2.Part63.S94Splice
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite67x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def clip (k : ℕ) (w : ℕ→ℝ) (i : ℕ) : ℝ := if i≤ k then w i else 0

set_option maxHeartbeats 4000000 in
theorem clip_companion {k n : ℕ} (kn : k≤ n) {w : ℕ→ℝ}
    (hw : Companion k w) : Companion n (clip k w) := by
  refine ⟨ite_eq_right (show ¬ n+1≤ k by omega),fun d => ?_⟩
  rw [clip]
  split
  · have kℝ : (k:ℝ)≤ n := by exact_mod_cast kn
    exact (hw.2 d).trans (by linarith only [kℝ])
  · rw [abs_zero]
    positivity

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem clip_divisor {k n : ℕ} (kn : k≤ n) (w : ℕ→ℝ) (F : K[X]) :
    movingSmoothDivisor n (clip k w) F = movingSmoothDivisor k w F := by
  unfold movingSmoothDivisor
  simp only [clip,ite_mul,zero_mul,←sum_filter]
  rw [show (range (n+1)).filter (fun i => i≤ k) = range (k+1) from by
    ext i
    simp only [mem_filter,mem_range]; omega]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem bracket_right_linear {I : Type*} (m : ℕ) (H : K[X]) (S : Finset I) (w : I→ℝ)
    (A : K[X]→ℝ) (B : I→K[X]→ℝ) :
    movingGatedBracket m H A (fun F => ∑ i∈ S,w i*B i F) =
      ∑ i∈ S,w i*movingGatedBracket m H A (B i) := by
  unfold movingGatedBracket
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro F _
  by_cases hf : IsCoprime H F.val
  · simp only [hf,ite_true]
    exact sum_congr rfl (fun i _ => by ring)
  · simp only [hf,ite_false,mul_zero,sum_const_zero]

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem unequal_row_expansion (n : ℕ) (H : K[X]) (w v : ℕ→ℝ) :
    movingGatedBracket (n-1) H (movingSmoothDivisor n w) (movingSmoothDivisor n v) =
      ∑ p∈ fullBox n,w p.1*v p.2*rowCell (n-1) H p.1 p.2 := by
  unfold movingSmoothDivisor fullBox rowCell
  rw [movingGatedBracket_linear_left,sum_product]
  apply sum_congr rfl
  intro i _
  rw [bracket_right_linear]
  simp only [mul_sum,mul_assoc]

set_option maxHeartbeats 4000000 in
def PairSupport (n : ℕ) (w v : ℕ→ℝ) : Prop :=
  ∀ i j : ℕ, i≤ n → j≤ n → w i≠0 → v j≠0 →
    i+j+n/2500 ≤ n-1 ∨
      (499*n ≤ 1000*i ∧ 1000*i ≤ 501*n ∧ 499*n ≤ 1000*j ∧ 1000*j ≤ 501*n)

set_option maxHeartbeats 4000000 in
theorem corner_to_mul {n d : ℕ} (hn : 0< n) (hc : InCorner n d) :
    499*n ≤ 1000*d ∧ 1000*d ≤ 501*n := by
  have nr : 0<(n:ℝ) := by exact_mod_cast hn
  have L := (le_div_iff₀ nr).mp hc.1
  have U := (div_le_iff₀ nr).mp hc.2
  constructor
  · exact_mod_cast (show (499:ℝ)*n≤1000*d by linarith only [L])
  · exact_mod_cast (show (1000:ℝ)*d≤501*n by linarith only [U])

set_option maxHeartbeats 4000000 in
theorem unequal_error_exp (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ C : ℝ, 0< C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ H : K[X], H.Monic → H.natDegree=n → ∀ w v : ℕ→ℝ,
      Companion n w → Companion n v → PairSupport n w v →
      |movingGatedBracket (n-1) H (movingSmoothDivisor n w) (movingSmoothDivisor n v) /
          (qK K:ℝ)^(n-1)-idealWeighted n H w v| ≤ C*(n:ℝ)^4*(qK K:ℝ)^(-(7/20000:ℝ)*n) := by
  obtain ⟨C,c0,T⟩ := unequal_cell_uniform K
  refine ⟨C,c0,?_⟩
  filter_upwards [T,eventually_ge_atTop 1] with n TN N
  intro H hm hd w v hw hv supp
  let R := C*(qK K:ℝ)^(-(7/20000:ℝ)*n)
  let B := ((n:ℝ)/2)^2*R
  have B0 : 0≤ B := by unfold B R; positivity
  let A := fullBox n
  have e : movingGatedBracket (n-1) H (movingSmoothDivisor n w) (movingSmoothDivisor n v) /
          (qK K:ℝ)^(n-1)-idealWeighted n H w v =
          ∑ p∈ A, w p.1*v p.2*errorCell (n-1) H p.1 p.2 := by
    rw [unequal_row_expansion,sum_div,idealWeighted,←sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    unfold errorCell
    ring
  rw [e]
  have cardR : (A.card:ℝ)≤(2*n:ℝ)^2 := by
    have a : A.card=(n+1)^2 := by simp [A,fullBox,pow_two]
    exact_mod_cast (a.trans_le (Nat.pow_le_pow_left (by omega) 2) : A.card≤(2*n)^2)
  calc
    _ ≤ ∑ p∈ A, |w p.1*v p.2*errorCell (n-1) H p.1 p.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p∈ A, B := by
      apply sum_le_sum
      intro p hp
      by_cases wi : w p.1=0
      · simpa only [wi,zero_mul,abs_zero] using B0
      by_cases vj : v p.2=0
      · simpa only [vj,mul_zero,zero_mul,abs_zero] using B0
      obtain ⟨I,J⟩ := mem_product.mp hp
      have Z := TN H hm hd p.1 p.2
        (supp p.1 p.2 (Nat.lt_succ_iff.mp (mem_range.mp I)) (Nat.lt_succ_iff.mp (mem_range.mp J)) wi vj)
      unfold B R
      rw [abs_mul,abs_mul,pow_two]
      exact mul_le_mul (mul_le_mul (hw.2 _) (hv.2 _) (abs_nonneg _) (by positivity)) Z
        (abs_nonneg _) (by positivity)
    _ ≤ (2*n:ℝ)^2*B := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right cardR B0
    _ = _ := by unfold B R; ring

set_option maxHeartbeats 4000000 in
private theorem pow_exp_zero {b : ℝ} (b₀ : 0< b) (r : ℕ) (C : ℝ) :
    Tendsto (fun n : ℕ => C*(n:ℝ)^r*Real.exp (-b*n)) atTop (𝓝 0) := by
  have L := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r:ℝ) b b₀).comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_apply,Real.rpow_natCast,mul_assoc,mul_zero] using L.const_mul C

set_option maxHeartbeats 4000000 in
theorem unequal_error_small (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (ε : ℝ) (e₀ : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ H : K[X], H.Monic → H.natDegree=n → ∀ w v : ℕ→ℝ,
      Companion n w → Companion n v → PairSupport n w v →
      |movingGatedBracket (n-1) H (movingSmoothDivisor n w) (movingSmoothDivisor n v) /
          (qK K:ℝ)^(n-1)-idealWeighted n H w v| < ε := by
  obtain ⟨C,_,HF⟩ := unequal_error_exp K
  let b := (7/20000:ℝ)*Real.log (qK K)
  have q₁ : 1<(qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  have b₀ : 0< b := mul_pos (by norm_num) (Real.log_pos q₁)
  filter_upwards [HF,(pow_exp_zero b₀ 4 C).eventually (gt_mem_nhds e₀)] with n hn he
  intro H hm hd w v hw hv hS
  apply lt_of_le_of_lt (hn H hm hd w v hw hv hS)
  rw [Real.rpow_def_of_pos (qK_cast_pos (K:=K)),
    show Real.log (qK K)*(-(7/20000:ℝ)*n) = -b*n by unfold b; ring]
  exact he

end
end SuperPolyChar2.Part64

end Part64CollarPair

-- Adapted for this bundle from SuperPolyChar2.Part64CollarEuler. See entry for licenses and changes.
section Part64CollarEuler
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S94Ch3 SuperPolyChar2.Part63.S94Splice
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
private theorem diff_abs {n : ℕ} {w : ℕ→ℝ} (h : Companion n w) (i : ℕ) :
    |EulerSummation.diff w i| ≤ n := by
  unfold EulerSummation.diff
  have e : |w i-w (i+1)| ≤ |w i| + |w (i+1)| := by simpa using abs_sub_le (w i) 0 (w (i+1))
  exact e.trans ((add_le_add (h.2 i) (h.2 (i+1))).trans_eq (by ring))

set_option maxHeartbeats 4000000 in
def EulerPlateau (n : ℕ) (w v : ℕ→ℝ) (t : ℝ) : Prop :=
  ∀ i j : ℕ, i+j< n/5 → EulerSummation.diff w i*EulerSummation.diff v j = t

set_option maxHeartbeats 4000000 in
theorem ideal_plateau_bound {n : ℕ} {H : K[X]} (hn : 0< n) (ha : Admissible n H)
    {w v : ℕ→ℝ} (hw : Companion n w) (hv : Companion n v) {t : ℝ} (ht : |t| ≤ 1)
    (plateau : EulerPlateau n w v t) :
    |idealWeighted n H w v - t*movingSingular H| ≤
      ((n:ℝ)^2+2)*Real.exp (ch1EulerConst K*(n:ℝ)^((1:ℝ)/4))/(ch2EulerR K)^(n/5) := by
  let R := ch2EulerR K
  let T := Real.exp (ch1EulerConst K*(n:ℝ)^((1:ℝ)/4))
  let Δ := EulerSummation.diff w
  let Θ := EulerSummation.diff v
  let A := ch1Cum H
  let S := range (n+1)
  have r1 : 1< R := ch2_eulerR_pos (K:=K)
  have r₀ : 0< R := zero_lt_one.trans r1
  rw [ideal_eq_raw ha.1.ne_zero, ch1_raw_sbp ha.1.ne_zero _ _ hw.1 hv.1]
  change |(∑ i∈ S,∑ j∈ S, Δ i*Θ j*A i j)-t*movingSingular H| ≤ _
  let Z := ∑ i∈ S,∑ j∈ S,A i j
  have eq : (∑ i∈ S,∑ j∈ S, Δ i*Θ j*A i j)-t*Z =
      ∑ i∈ S,∑ j∈ S,(Δ i*Θ j-t)*A i j := by
    unfold Z
    simp only [mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have per (i j : ℕ) :
      |(Δ i*Θ j-t)*A i j| * R^(n/5) ≤ ((n:ℝ)^2+1)*(|A i j| * R^(i+j)) := by
    by_cases hh : i+j< n/5
    · rw [show Δ i*Θ j=t from plateau i j hh,sub_self,zero_mul,abs_zero,zero_mul]
      positivity
    · rw [abs_mul,mul_assoc]
      apply mul_le_mul _ (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ r1.le (le_of_not_gt hh)) (abs_nonneg _)) (by positivity) (by positivity)
      apply (show |Δ i*Θ j-t| ≤ |Δ i*Θ j| + |t| from by
        simpa using abs_sub_le (Δ i*Θ j) 0 t).trans
      rw [abs_mul,pow_two]
      exact add_le_add
        (mul_le_mul (diff_abs hw i) (diff_abs hv j) (abs_nonneg _) (Nat.cast_nonneg _)) ht
  have e1 : |(∑ i∈ S,∑ j∈ S, Δ i*Θ j*A i j)-t*Z| ≤ ((n:ℝ)^2+1)*T/R^(n/5) := by
    rw [eq]
    apply (le_div_iff₀ (pow_pos r₀ _)).mpr
    apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (pow_nonneg r₀.le _)).trans
    rw [sum_mul]
    have hs : (∑ i∈ S, |∑ j∈ S,(Δ i*Θ j-t)*A i j| * R^(n/5)) ≤
        ((n:ℝ)^2+1)*(∑ i∈ S,∑ j∈ S,|A i j| * R^(i+j)) := by
      simp only [mul_sum]
      apply sum_le_sum
      intro i _
      apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (pow_nonneg r₀.le _)).trans
      rw [sum_mul]
      exact sum_le_sum (fun j _ => per i j)
    exact hs.trans (mul_le_mul_of_nonneg_left
      (ch1_euler_weighted_bound ha.1.ne_zero hn.ne' ha.2.1.le) (by positivity))
  have e2 : |t*Z-t*movingSingular H| ≤ T/R^(n/5) := by
    rw [←mul_sub,abs_mul]
    calc
      _ ≤ 1 * (T/R^(n+1)) :=
        mul_le_mul ht (by
          rw [abs_sub_comm]
          exact ch1_jointEuler_tail ha.1.ne_zero ha.2.2 hn.ne' ha.2.1.le)
          (abs_nonneg _) (by norm_num)
      _ ≤ _ := by
        rw [one_mul]
        exact div_le_div_of_nonneg_left (by positivity)
          (pow_pos r₀ _) (pow_le_pow_right₀ r1.le (by omega))
  rw [show (∑ i∈ S,∑ j∈ S, Δ i*Θ j*A i j)-t*movingSingular H =
      ((∑ i∈ S,∑ j∈ S,Δ i*Θ j*A i j)-t*Z)+(t*Z-t*movingSingular H) by ring]
  exact ((abs_add_le _ _).trans (add_le_add e1 e2)).trans_eq (by ring)

set_option maxHeartbeats 4000000 in
private theorem euler_envelope_zero {R : ℝ} (r1 : 1< R) (C : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ)^2+2)*Real.exp (C*(n:ℝ)^((1:ℝ)/4))/R^(n/5))
      atTop (𝓝 0) := by
  let L := Real.log R/12
  let D := max C 0
  have l₀ : 0< L := div_pos (Real.log_pos r1) (by norm_num)
  have d₀ : 0≤ D := le_max_right _ _
  have r₀ := zero_lt_one.trans r1
  let z := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2:ℕ):ℝ) L l₀).comp tendsto_natCast_atTop_atTop
  have Z : Tendsto (fun n : ℕ => 3*(n:ℝ)^2*Real.exp (-L*n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.rpow_natCast,mul_assoc,mul_zero] using z.const_mul (3:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Z
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (max (30:ℕ) ⌈(D/L)^2⌉₊)] with n hn
    have N := (le_max_left ..).trans hn
    have n₁ : (1:ℝ)≤ n := by exact_mod_cast (show 1≤ n by omega)
    have Dn : (D/L)^2≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right (30:ℕ) ⌈(D/L)^2⌉₊).trans hn)
    have dB : D≤ Real.sqrt n * L :=
      (div_le_iff₀ l₀).mp ((Real.le_sqrt (div_nonneg d₀ l₀.le) (by positivity)).mpr Dn)
    have expo : C*(n:ℝ)^((1:ℝ)/4) ≤ L*(n:ℝ) := calc
      _ ≤ D*(n:ℝ)^((1:ℝ)/4) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ D*Real.sqrt n := by
        rw [Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n₁ (by norm_num)) d₀
      _ ≤ (Real.sqrt n*L)*Real.sqrt n := mul_le_mul_of_nonneg_right dB (Real.sqrt_nonneg _)
      _ = _ := by rw [show (Real.sqrt n*L)*Real.sqrt n=L*(Real.sqrt n)^2 by ring,Real.sq_sqrt (by positivity)]
    have adm : (n:ℝ)≤6*((n/5:ℕ):ℝ) := by exact_mod_cast (show n≤6*(n/5) by omega)
    have den : Real.exp (2*L*(n:ℝ))≤ R^(n/5) := by
      rw [←Real.rpow_natCast,Real.rpow_def_of_pos r₀]
      apply Real.exp_le_exp.mpr
      have rr := mul_le_mul_of_nonneg_left adm (Real.log_pos r1).le
      dsimp only [L]
      linarith only [rr]
    have hn₂ : ((n:ℝ)^2+2) ≤ 3*(n:ℝ)^2 := by nlinarith only [n₁]
    calc
      _ ≤ (3*(n:ℝ)^2)*Real.exp (L*n)/R^(n/5) :=
        div_le_div_of_nonneg_right (mul_le_mul hn₂ (Real.exp_le_exp.mpr expo) (by positivity)
          (by positivity)) (by positivity)
      _ ≤ (3*(n:ℝ)^2)*Real.exp (L*n)/Real.exp (2*L*n) :=
        div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) den
      _ = _ := by
        rw [mul_div_assoc,←Real.exp_sub]
        congr 2
        ring

set_option maxHeartbeats 4000000 in
theorem unequal_pair_plateau_limit (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (ε : ℝ) (e₀ : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
      ∀ w v : ℕ→ℝ, ∀ t : ℝ, Companion n w → Companion n v →
      PairSupport n w v → |t| ≤ 1 → EulerPlateau n w v t →
      dist (movingGatedBracket (n-1) H (movingSmoothDivisor n w) (movingSmoothDivisor n v) /
        scale n H) t < ε := by
  have e : 0<ε/20 := by positivity
  have L := (euler_envelope_zero (ch2_eulerR_pos (K:=K)) (ch1EulerConst K)).eventually (gt_mem_nhds e)
  filter_upwards [unequal_error_small K (ε/20) e,L,eventually_ge_atTop 1] with n KN J N
  intro H ha w v t hw hv supp ht he
  let Q := (qK K:ℝ)^(n-1)
  let σ := movingSingular H
  let B := movingGatedBracket (n-1) H (movingSmoothDivisor n w) (movingSmoothDivisor n v)
  let I := idealWeighted n H w v
  have q₀ : 0< Q := pow_pos (qK_cast_pos (K:=K)) _
  have s₁ : (1:ℝ)/9≤σ := movingSingular_ge_ninth ha.2.2
  have s₀ : 0<σ := by linarith
  have a : |B/Q-I| < ε/20 := KN H ha.1 ha.2.1 w v hw hv supp
  have b : |I-t*σ| < ε/20 := (ideal_plateau_bound (show 0< n by omega) ha hw hv ht he).trans_lt J
  rw [Real.dist_eq]
  change |B/(Q*σ)-t| < ε
  rw [show B/(Q*σ)-t = ((B/Q-I)+(I-t*σ))/σ by field_simp [q₀.ne',s₀.ne']; ring,
    abs_div,abs_of_pos s₀]
  apply (div_lt_iff₀ s₀).mpr
  have bb := abs_add_le (B/Q-I) (I-t*σ)
  have tS := mul_le_mul_of_nonneg_left s₁ e₀.le
  linarith only [a,b,bb,tS,e₀]

end
end SuperPolyChar2.Part64

end Part64CollarEuler

-- Adapted for this bundle from SuperPolyChar2.Part64CollarSplice. See entry for licenses and changes.
section Part64CollarSplice
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S94Ch3 SuperPolyChar2.Part63.S94Splice
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

inductive DivisorWeightKind
  | low | fixed | rem | rev | collar

set_option maxHeartbeats 4000000 in
def divisorWeight (s : DivisorWeightKind) (x : ℝ) (k : ℕ) : ℕ→ℝ :=
  match s with
  | .low => s86SmoothDegreeWeight x k
  | .fixed => gWeight k
  | .rem => uWeight x k
  | .rev => reverseWeight k (uWeight x k)
  | .collar => hWeight x k

set_option maxHeartbeats 4000000 in
theorem companion_divisorWeight (s : DivisorWeightKind) {x : ℝ} (hx : 20000< x)
    {k : ℕ} (hk : 0< k) : Companion k (divisorWeight s x k) := by
  cases s
  · exact companion_w x k
  · exact companion_g hk
  · exact companion_u x hk
  · exact companion_reverse_u hx hk
  · exact companion_H hx hk

set_option maxHeartbeats 4000000 in
private theorem ne_clip {k i : ℕ} {w : ℕ→ℝ} (h : clip k w i≠0) :
    i≤ k ∧ w i≠0 := by
  by_cases hi : i≤ k
  · exact ⟨hi,by simpa only [clip,ite_eq_left hi] using h⟩
  · exact (h (ite_eq_right hi)).elim

set_option maxHeartbeats 4000000 in
private theorem low_nonzero {x : ℝ} {k d : ℕ} (h : s86SmoothDegreeWeight x k d≠0) :
    2*d< k := by
  by_contra! B
  have z : (k:ℝ)≤2*d := by exact_mod_cast B
  exact h (by unfold s86SmoothDegreeWeight halfWeight
              rw [max_eq_left (by linarith only [z] : (k:ℝ)/2-d≤0),zero_mul])

set_option maxHeartbeats 4000000 in
private theorem low_early {x : ℝ} (hx : 20000< x) {n k i : ℕ}
    (hn : 5000≤ n) (hk : n-1≤ k) (h : i< n/5) :
    EulerSummation.diff (clip k (s86SmoothDegreeWeight x k)) i = 1 := by
  unfold EulerSummation.diff
  rw [clip,ite_eq_left (show i≤ k by omega), clip,ite_eq_left (show i+1≤ k by omega)]
  exact ch2_smooth_early_diff (by linarith only [hx]) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
private theorem collar_early {x : ℝ} (hx : 20000< x) {n k i : ℕ}
    (hn : 5000≤ n) (hk : n-1≤ k) (h : i< n/5) :
    EulerSummation.diff (clip k (hWeight x k)) i = 0 := by
  unfold EulerSummation.diff
  rw [clip,ite_eq_left (show i≤ k by omega), clip,ite_eq_left (show i+1≤ k by omega)]
  exact hDiff_zero_left hx (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem two_low_support {x : ℝ} {n k l : ℕ} (hn : 5000≤ n)
    (hk : k≤ n) (hl : l≤ n) :
    PairSupport n (clip k (s86SmoothDegreeWeight x k)) (clip l (s86SmoothDegreeWeight x l)) := by
  intro i j _ _ hi hj
  have L := low_nonzero (ne_clip hi).2
  have U := low_nonzero (ne_clip hj).2
  by_cases h : i+j+n/2500≤ n-1
  · exact Or.inl h
  · exact Or.inr ⟨by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
theorem pair_support_symm {n : ℕ} {w v : ℕ→ℝ} (h : PairSupport n w v) :
    PairSupport n v w := by
  intro i j hi hj vi wj
  rcases h j i hj hi wj vi with a | ⟨l₁,r₁,l₂,r₂⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨l₂,r₂,l₁,r₁⟩

set_option maxHeartbeats 4000000 in
theorem collar_partner_support (s : DivisorWeightKind) {x : ℝ} (hx : 20000< x)
    {n k l : ℕ} (hn : 5000≤ n) (hk : n-1≤ k ∧ k≤ n) (hl : n-1≤ l ∧ l≤ n) :
    PairSupport n (clip k (hWeight x k)) (clip l (divisorWeight s x l)) := by
  intro i j _ _ wi vj
  obtain ⟨ik,wi⟩ := ne_clip wi
  obtain ⟨jl,vj⟩ := ne_clip vj
  have n0 : 0< n := by omega
  have k0 : 0< k := by omega
  have I := corner_to_mul n0 (collar_in_corner hx hn hk ik wi)
  cases s
  · change s86SmoothDegreeWeight x l j≠0 at vj
    have D := low_nonzero vj
    let U := (hWeight_support hx k0 ik wi).2
    have kR : 0<(k:ℝ) := by exact_mod_cast k0
    have kN : (k:ℝ)≤ n := by exact_mod_cast hk.2
    have IR := (div_lt_iff₀ kR).mp U
    have In : 10000*i≤5001*n := by
      exact_mod_cast (show (10000:ℝ)*i≤5001*n by linarith only [IR,kN])
    by_cases h : i+j+n/2500≤ n-1
    · exact Or.inl h
    · exact Or.inr ⟨I.1,I.2,by omega,by omega⟩
  · exact Or.inl (collar_splice_pure hx hn hk hl ik wi vj)
  · have J := corner_to_mul n0 (remainder_in_corner hx hn hl vj)
    exact Or.inr ⟨I.1,I.2,J.1,J.2⟩
  · have J := corner_to_mul n0 (reversed_remainder_in_corner hx hn hl jl vj)
    exact Or.inr ⟨I.1,I.2,J.1,J.2⟩
  · have J := corner_to_mul n0 (collar_in_corner hx hn hl jl vj)
    exact Or.inr ⟨I.1,I.2,J.1,J.2⟩

set_option maxHeartbeats 4000000 in
def DivisorPairLimit (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (p r : DivisorWeightKind) (target : ℝ) : Prop :=
  ∀ x : ℝ, 20000< x → ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    ∀ H : K[X], Admissible n H →
      dist (movingGatedBracket (n-1) H
        (movingSmoothDivisor (n-1) (divisorWeight p x (n-1)))
        (movingSmoothDivisor n (divisorWeight r x n))/scale n H) target < ε

set_option maxHeartbeats 4000000 in
theorem unequal_ch1 : DivisorPairLimit K .low .low 1 := by
  intro x hx ε e
  filter_upwards [unequal_pair_plateau_limit K ε e, eventually_ge_atTop 5000] with n U N
  intro H ha
  let w := clip (n-1) (s86SmoothDegreeWeight x (n-1))
  let v := clip n (s86SmoothDegreeWeight x n)
  have p : EulerPlateau n w v 1 := by
    intro i j h
    change EulerSummation.diff (clip (n-1) (s86SmoothDegreeWeight x (n-1))) i *
      EulerSummation.diff (clip n (s86SmoothDegreeWeight x n)) j=1
    rw [low_early hx N (show n-1≤ n-1 by omega) (show i< n/5 by omega),
      low_early hx N (show n-1≤ n by omega) (show j< n/5 by omega),one_mul]
  have L := U H ha w v 1
    (clip_companion (by omega) (companion_w x (n-1)))
    (clip_companion (by omega) (companion_w x n))
    (two_low_support N (by omega) (by omega)) (by norm_num) p
  rw [show movingSmoothDivisor n w = movingSmoothDivisor (n-1) (s86SmoothDegreeWeight x (n-1)) from
      funext (clip_divisor (by omega) _),
    show movingSmoothDivisor n v = movingSmoothDivisor n (s86SmoothDegreeWeight x n) from
      funext (clip_divisor (by omega) _)] at L
  exact L

set_option maxHeartbeats 4000000 in
theorem unequal_collar_left (s : DivisorWeightKind) : DivisorPairLimit K .collar s 0 := by
  intro x hx ε e
  filter_upwards [unequal_pair_plateau_limit K ε e, eventually_ge_atTop 5000] with n U N
  intro H ha
  let w := clip (n-1) (hWeight x (n-1))
  let v := clip n (divisorWeight s x n)
  have p : EulerPlateau n w v 0 := by
    intro i j h
    change EulerSummation.diff (clip (n-1) (hWeight x (n-1))) i * EulerSummation.diff v j=0
    rw [collar_early hx N (show n-1≤ n-1 by omega) (show i< n/5 by omega),zero_mul]
  have L := U H ha w v 0
    (clip_companion (by omega) (companion_H hx (by omega)))
    (clip_companion (by omega) (companion_divisorWeight s hx (by omega)))
    (collar_partner_support s hx N ⟨by omega,by omega⟩ ⟨by omega,by omega⟩) (by norm_num) p
  rw [show movingSmoothDivisor n w = movingSmoothDivisor (n-1) (hWeight x (n-1)) from
      funext (clip_divisor (by omega) _),
    show movingSmoothDivisor n v = movingSmoothDivisor n (divisorWeight s x n) from
      funext (clip_divisor (by omega) _)] at L
  exact L

set_option maxHeartbeats 4000000 in
theorem unequal_collar_right (s : DivisorWeightKind) : DivisorPairLimit K s .collar 0 := by
  intro x hx ε e
  filter_upwards [unequal_pair_plateau_limit K ε e, eventually_ge_atTop 5000] with n U N
  intro H ha
  let w := clip (n-1) (divisorWeight s x (n-1))
  let v := clip n (hWeight x n)
  have p : EulerPlateau n w v 0 := by
    intro i j h
    change EulerSummation.diff w i * EulerSummation.diff (clip n (hWeight x n)) j=0
    rw [collar_early hx N (show n-1≤ n by omega) (show j< n/5 by omega),mul_zero]
  have L := U H ha w v 0
    (clip_companion (by omega) (companion_divisorWeight s hx (by omega)))
    (clip_companion (by omega) (companion_H hx (by omega)))
    (pair_support_symm (collar_partner_support s hx N ⟨by omega,by omega⟩ ⟨by omega,by omega⟩))
    (by norm_num) p
  rw [show movingSmoothDivisor n w = movingSmoothDivisor (n-1) (divisorWeight s x (n-1)) from
      funext (clip_divisor (by omega) _),
    show movingSmoothDivisor n v = movingSmoothDivisor n (hWeight x n) from
      funext (clip_divisor (by omega) _)] at L
  exact L

end
end SuperPolyChar2.Part64

end Part64CollarSplice

-- Adapted for this bundle from SuperPolyChar2.Part64AssemblyLimit. See entry for licenses and changes.
section Part64AssemblyLimit
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part63.S94Splice Part46f
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
noncomputable local instance localFinite67x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
def CompactLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000 < x → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
      dist (compactCorrelation x n H / scale n H) 1 < ε

set_option maxHeartbeats 4000000 in
def MixedOneLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000 < x → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
      dist (movingGatedBracket (n-1) H
        (movingSmoothDivisor (n-1) (s86SmoothDegreeWeight x (n-1))) movingLambda /
        scale n H) 1 < ε

set_option maxHeartbeats 4000000 in
def MixedTwoLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000 < x → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
      dist (movingGatedBracket (n-1) H movingLambda
        (movingSmoothDivisor n (s86SmoothDegreeWeight x n)) / scale n H) 1 < ε

set_option maxHeartbeats 4000000 in
def CofactorLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000 < x → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
      |movingGatedBracket (n-1) H
        (movingSmoothCofactor (n-1) (s86SmoothDegreeWeight x (n-1)))
        (movingSmoothCofactor n (s86SmoothDegreeWeight x n))| / scale n H < ε

set_option maxHeartbeats 4000000 in
def CollarComparison (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 20000 < x → ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
    dist (mixedMangoldt n H / scale n H) (compactCorrelation x n H / scale n H) ≤
      C * smoothCollarRate x

set_option maxHeartbeats 4000000 in
theorem goldbach_scale_pos {n : ℕ} {H : K[X]} (ha : Admissible n H) : 0 < scale n H :=
  mul_pos (pow_pos (qK_cast_pos (K:=K)) _)
    ((show (0:ℝ) < 1/9 by norm_num).trans_le (movingSingular_ge_ninth ha.2.2))

set_option maxHeartbeats 4000000 in
private theorem sub_abs_le (x y : ℝ) : |x-y| ≤ |x|+|y| := by
  simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le x 0 y

set_option maxHeartbeats 4000000 in
theorem compact_limit_of_channels (L : MixedOneLimit K) (R : MixedTwoLimit K)
    (B : CofactorLimit K) : CompactLimit K := by
  intro x hx ε he
  have hp : 0 < ε/7 := by positivity
  filter_upwards [L x hx _ hp, R x hx _ hp, B x hx _ hp,
    unequal_ch1 (K:=K) x hx _ hp, unequal_collar_left (K:=K) .low x hx _ hp,
    unequal_collar_right (K:=K) .low x hx _ hp, eventually_gt_atTop (1:ℕ)]
    with n hL hR hB h1 hC₀ hC₁ hn
  intro H ha
  let S := scale n H
  let br := movingGatedBracket (n-1) H
  let D₀ := movingSmoothDivisor (K:=K) (n-1) (s86SmoothDegreeWeight x (n-1))
  let D₁ := movingSmoothDivisor (K:=K) n (s86SmoothDegreeWeight x n)
  let G₀ := movingSmoothCofactor (K:=K) (n-1) (s86SmoothDegreeWeight x (n-1))
  let G₁ := movingSmoothCofactor (K:=K) n (s86SmoothDegreeWeight x n)
  let C₀ := movingSmoothDivisor (K:=K) (n-1) (hWeight x (n-1))
  let C₁ := movingSmoothDivisor (K:=K) n (hWeight x n)
  let a := br D₀ movingLambda / S - 1
  let b := br movingLambda D₁ / S - 1
  let c := br D₀ D₁ / S - 1
  let d := br C₀ D₁ / S
  let e := br D₀ C₁ / S
  let f := br G₀ G₁ / S
  have ea : |a| < ε/7 := by simpa only [Real.dist_eq] using hL H ha
  have eb : |b| < ε/7 := by simpa only [Real.dist_eq] using hR H ha
  have ec : |c| < ε/7 := by simpa only [Real.dist_eq, divisorWeight] using h1 H ha
  have ed : |d| < ε/7 := by simpa only [Real.dist_eq, sub_zero, divisorWeight] using hC₀ H ha
  have ee : |e| < ε/7 := by simpa only [Real.dist_eq, sub_zero, divisorWeight] using hC₁ H ha
  have ef : |f| < ε/7 := by
    unfold f S
    rw [abs_div,abs_of_pos (goldbach_scale_pos ha)]
    exact hB H ha
  have id : compactCorrelation x n H / S - 1 = a+b-c-d-e+f := by
    rw [compactCorrelation_channels x hn ha.1 ha.2.1]
    dsimp only [S,br,D₀,D₁,G₀,G₁,C₀,C₁,a,b,c,d,e,f]
    ring
  change dist (compactCorrelation x n H / S) 1 < ε
  rw [Real.dist_eq,id]
  have hab := abs_add_le a b
  have habc := sub_abs_le (a+b) c
  have habcd := sub_abs_le (a+b-c) d
  have habcde := sub_abs_le (a+b-c-d) e
  have habcdef := abs_add_le (a+b-c-d-e) f
  linarith only [ea,eb,ec,ed,ee,ef,hab,habc,habcd,habcde,habcdef,he]

set_option maxHeartbeats 4000000 in
theorem uniform_limit_of_mangoldt
    (h : ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      ∀ H : K[X], Admissible n H → dist (mixedMangoldt n H / scale n H) 1 < ε) :
    UniformLimit K := by
  intro ε he
  have hq : (0:ℝ) < qK K := qK_cast_pos (K:=K)
  have half : 0 < ε/2 := by positivity
  have ht := (Part63.MovingPrimePower.power_bound_tendsto (K:=K)).const_mul (qK K : ℝ)
  rw [mul_zero] at ht
  have hsmall := ht.eventually (gt_mem_nhds (show 0 < ε/18 by positivity))
  filter_upwards [h (ε/2) half, hsmall, eventually_gt_atTop (1:ℕ)]
    with n hm hs hn
  intro H ha
  let E : ℝ := 2 * ((n:ℝ)^2 * (Real.sqrt (qK K))^n)
  have eq : (qK K : ℝ)^n = (qK K : ℝ)^(n-1) * qK K := by
    conv_lhs => rw [show n = n-1+1 by omega, pow_succ]
  have qr (y : ℝ) : (qK K : ℝ) * (y / (qK K : ℝ)^n) = y / (qK K : ℝ)^(n-1) := by
    rw [eq]
    field_simp
  have hs' : E / (qK K : ℝ)^(n-1) < ε/18 := by
    change (qK K : ℝ) * (E / (qK K : ℝ)^n) < ε/18 at hs
    rwa [qr] at hs
  have s : 0 < Part63.movingSingular H :=
    ((show (0:ℝ) < 1/9 by norm_num).trans_le (movingSingular_ge_ninth ha.2.2))
  have es : E / scale n H < ε/2 := by
    rw [scale, ← div_div, div_lt_iff₀ s]
    apply hs'.trans_le
    calc
      ε/18 = (ε/2) * (1/9) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (movingSingular_ge_ninth ha.2.2) half.le
  have hdiff :
      dist (mixedMangoldt n H / scale n H)
        ((n:ℝ)*((n-1:ℕ):ℝ)*Part64.count n H/scale n H) < ε/2 := by
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (goldbach_scale_pos ha)]
    exact (div_le_div_of_nonneg_right (mixed_power_error hn ha) (goldbach_scale_pos ha).le).trans_lt es
  have htri := dist_triangle ((n:ℝ)*((n-1:ℕ):ℝ)*Part64.count n H/scale n H)
    (mixedMangoldt n H / scale n H) 1
  rw [dist_comm _ (mixedMangoldt n H / scale n H)] at htri
  linarith only [htri,hdiff,hm H ha]

set_option maxHeartbeats 4000000 in
theorem uniform_limit_of_actual_channels (L : MixedOneLimit K) (R : MixedTwoLimit K)
    (B : CofactorLimit K) (A : CollarComparison K) : UniformLimit K := by
  obtain ⟨C,hC⟩ := A
  exact uniform_limit_of_mangoldt
    (uniform_from_smooth_compact_collar (C:=C) (compact_limit_of_channels L R B) hC)

end
end SuperPolyChar2.Part64

end Part64AssemblyLimit

-- Adapted for this bundle from SuperPolyChar2.Part64AssemblyShell. See entry for licenses and changes.
section Part64AssemblyShell
namespace SuperPolyChar2.Part64

open Polynomial Finset Filter Part63 Part63.S94Splice Part63.S86CaseTwo Part46f Part46h1
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
noncomputable local instance localFinite67x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
def divisorPair (x : ℝ) (n : ℕ) (H : K[X]) (a b : DivisorWeightKind) : ℝ :=
  movingGatedBracket (n-1) H (movingSmoothDivisor (n-1) (divisorWeight a x (n-1)))
    (movingSmoothDivisor n (divisorWeight b x n))

set_option maxHeartbeats 4000000 in
def unequalDivisorShell (x : ℝ) (n : ℕ) (H : K[X]) : ℝ :=
  divisorPair x n H .collar .fixed + divisorPair x n H .collar .rem -
  divisorPair x n H .collar .rev + divisorPair x n H .fixed .collar +
  divisorPair x n H .rem .collar - divisorPair x n H .rev .collar +
  divisorPair x n H .collar .collar

set_option maxHeartbeats 4000000 in
def criticalLeft (x : ℝ) (n : ℕ) (H : K[X]) : ℝ :=
  movingGatedBracket (n-1) H (movingSmoothCollar (n-1) (s86SmoothDegreeWeight x (n-1)))
    (fixedGammaUnnormalized n)

set_option maxHeartbeats 4000000 in
def criticalRight (x : ℝ) (n : ℕ) (H : K[X]) : ℝ :=
  movingGatedBracket (n-1) H (fixedGammaUnnormalized (n-1))
    (movingSmoothCollar n (s86SmoothDegreeWeight x n))

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem mixedMangoldt_eq (n : ℕ) (H : K[X]) :
    mixedMangoldt n H = movingGatedBracket (n-1) H movingLambda movingLambda := by
  rw [mixedMangoldt, movingGatedBracket, monics,
    sum_image Subtype.val_injective.injOn]
  rfl

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem unequal_exact_gap (x : ℝ) {n : ℕ} (hn : 1< n) {H : K[X]} (ha : Admissible n H) :
    mixedMangoldt n H - compactCorrelation x n H =
      - criticalLeft x n H - criticalRight x n H + unequalDivisorShell x n H := by
  rw [mixedMangoldt_eq]
  unfold compactCorrelation criticalLeft criticalRight unequalDivisorShell divisorPair movingGatedBracket
  simp only [← sum_add_distrib, ← sum_sub_distrib, ← sum_neg_distrib, divisorWeight]
  apply sum_congr rfl
  intro Q _
  have hQ : Q.val ∈ monics K (n-1) := mem_monic_layer.mpr Q.property
  have hP := short_add_mem (by omega) ha.1 ha.2.1 hQ
  by_cases hq : IsCoprime H Q.val
  · simp only [ite_eq_left hq]
    have w₀ := movingSmoothWeight_complement (by omega : 0< n-1) hQ (s86SmoothDegreeWeight x (n-1))
    have w₁ := movingSmoothWeight_complement (by omega : 0< n) hP (s86SmoothDegreeWeight x n)
    rw [w₀, w₁, fixed_low_splice, fixed_low_splice]
    rw [← actual_fixedGamma (n-1) (by omega) hQ, ← actual_fixedGamma n (by omega) hP]
    rw [cofactor_eq_divisor_reverse (n-1) (uWeight x (n-1)) Q.val, cofactor_eq_divisor_reverse n (uWeight x n) (Q.val + H)]
    rw [actual_divisor_collar x (by omega) hQ, actual_divisor_collar x (by omega) hP]
    ring
  · simp [hq]

end
end SuperPolyChar2.Part64

end Part64AssemblyShell

-- Adapted for this bundle from SuperPolyChar2.Part64AssemblyCollar. See entry for licenses and changes.
section Part64AssemblyCollar
namespace SuperPolyChar2.Part64

open Polynomial Filter Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
def CriticalCollarBound (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 20000 < x → ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
    |criticalLeft x n H| / scale n H + |criticalRight x n H| / scale n H ≤ C * smoothCollarRate x

set_option maxHeartbeats 4000000 in
private theorem subnorm (a b : ℝ) : |a-b| ≤ |a|+|b| := by
  simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le a 0 b

set_option maxHeartbeats 4000000 in
theorem unequal_shell_limit (x : ℝ) (hx : 20000 < x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
      |unequalDivisorShell x n H / scale n H| < ε := by
  have hp : 0 < ε/8 := by positivity
  filter_upwards [
    unequal_collar_left (K:=K) .fixed x hx _ hp, unequal_collar_left (K:=K) .rem x hx _ hp,
    unequal_collar_left (K:=K) .rev x hx _ hp, unequal_collar_right (K:=K) .fixed x hx _ hp,
    unequal_collar_right (K:=K) .rem x hx _ hp, unequal_collar_right (K:=K) .rev x hx _ hp,
    unequal_collar_left (K:=K) .collar x hx _ hp]
    with n h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro H ha
  let s := scale n H
  let a := divisorPair x n H .collar .fixed / s
  let b := divisorPair x n H .collar .rem / s
  let c := divisorPair x n H .collar .rev / s
  let d := divisorPair x n H .fixed .collar / s
  let e := divisorPair x n H .rem .collar / s
  let f := divisorPair x n H .rev .collar / s
  let g := divisorPair x n H .collar .collar / s
  have ea : |a| < ε/8 := by simpa only [a,s,divisorPair,Real.dist_eq,sub_zero] using h₁ H ha
  have eb : |b| < ε/8 := by simpa only [b,s,divisorPair,Real.dist_eq,sub_zero] using h₂ H ha
  have ec : |c| < ε/8 := by simpa only [c,s,divisorPair,Real.dist_eq,sub_zero] using h₃ H ha
  have ed : |d| < ε/8 := by simpa only [d,s,divisorPair,Real.dist_eq,sub_zero] using h₄ H ha
  have ee : |e| < ε/8 := by simpa only [e,s,divisorPair,Real.dist_eq,sub_zero] using h₅ H ha
  have ef : |f| < ε/8 := by simpa only [f,s,divisorPair,Real.dist_eq,sub_zero] using h₆ H ha
  have eg : |g| < ε/8 := by simpa only [g,s,divisorPair,Real.dist_eq,sub_zero] using h₇ H ha
  have hi : unequalDivisorShell x n H / s = a+b-c+d+e-f+g := by
    simp only [unequalDivisorShell,a,b,c,d,e,f,g,add_div,sub_div]
  change |unequalDivisorShell x n H / s| < ε
  rw [hi]
  have h₁ := abs_add_le a b
  have h₂ := subnorm (a+b) c
  have h₃ := abs_add_le (a+b-c) d
  have h₄ := abs_add_le (a+b-c+d) e
  have h₅ := subnorm (a+b-c+d+e) f
  have h₆ := abs_add_le (a+b-c+d+e-f) g
  linarith only [ea,eb,ec,ed,ee,ef,eg,h₁,h₂,h₃,h₄,h₅,h₆,he]

set_option maxHeartbeats 4000000 in
theorem collar_comparison_of_bound (hc : CriticalCollarBound K) : CollarComparison K := by
  obtain ⟨C,hC⟩ := hc
  refine ⟨C+1, fun x hx => ?_⟩
  have hpos : 0 < smoothCollarRate x :=
    div_pos (Real.log_pos ((show (1:ℝ) ≤ 20000 by norm_num).trans_lt hx))
      (Real.rpow_pos_of_pos ((show (0:ℝ) ≤ 20000 by norm_num).trans_lt hx) _)
  filter_upwards [hC x hx, unequal_shell_limit (K:=K) x hx hpos, eventually_gt_atTop (1:ℕ)]
    with n hc' hs hn
  intro H ha
  have hq := goldbach_scale_pos ha
  rw [Real.dist_eq, ← sub_div, unequal_exact_gap x hn ha, add_div, sub_div, neg_div]
  calc
    _ ≤ |- (criticalLeft x n H / scale n H) - criticalRight x n H / scale n H| +
        |unequalDivisorShell x n H / scale n H| := abs_add_le _ _
    _ ≤ |criticalLeft x n H| / scale n H +
        |criticalRight x n H| / scale n H + |unequalDivisorShell x n H / scale n H| := by
      have u := subnorm (-(criticalLeft x n H / scale n H)) (criticalRight x n H / scale n H)
      rw [abs_neg, abs_div, abs_div, abs_of_pos hq] at u
      exact add_le_add_left u _
    _ ≤ (C+1) * smoothCollarRate x := by
      rw [add_mul,one_mul]
      exact add_le_add (hc' H ha) (hs H ha).le

end
end SuperPolyChar2.Part64

end Part64AssemblyCollar

-- Adapted for this bundle from SuperPolyChar2.Part64CollarChTwoRows. See entry for licenses and changes.
section Part64CollarChTwoRows
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS
open SuperPolyChar2.Part47e SuperPolyChar2.Part46f SuperPolyChar2.Part46h1 SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite67x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def ColumnRow (left : Bool) (n : ℕ) (h D : K[X]) : ℝ :=
  if left then movingGatedBracket (n-1) h (fun F=> if D∣F then 1 else 0) movingLambda
  else movingGatedBracket (n-1) h movingLambda (fun F=> if D∣F then 1 else 0)

set_option maxHeartbeats 4000000 in
def Column (left : Bool) (n : ℕ) (h : K[X]) (w : ℕ→ℝ) : ℝ :=
  if left then movingGatedBracket (n-1) h (movingSmoothDivisor (n-1) w) movingLambda
  else movingGatedBracket (n-1) h movingLambda (movingSmoothDivisor n w)

set_option maxHeartbeats 4000000 in
def divisorSide (left : Bool) (n : ℕ) : ℕ := if left then n-1 else n

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem column_rows (left : Bool) (n : ℕ) (h : K[X]) (w : ℕ→ℝ) :
    Column left n h w = ∑ d∈ range (divisorSide left n+1),w d *
      ∑ D∈ monics K d,(muK D:ℝ)*ColumnRow left n h D := by
  cases left
  · simp only [Column,ColumnRow,divisorSide,Bool.false_eq_true,ite_false]
    unfold movingSmoothDivisor
    rw [bracket_right_linear]
    apply sum_congr rfl
    intro d _
    congr 1
    rw [show movingMuRow d = fun F : K[X] =>
      ∑ D∈ monics K d,(muK D:ℝ)*(if D∣F then 1 else 0) from by
        funext F
        unfold movingMuRow
        exact sum_congr rfl (fun D _=> by by_cases e:D∣F <;> simp [e])]
    exact bracket_right_linear (n-1) h _ _ _ _
  · simp only [Column,ColumnRow,divisorSide,ite_true]
    unfold movingSmoothDivisor
    rw [movingGatedBracket_linear_left]
    apply sum_congr rfl
    intro d _
    congr 1
    rw [show movingMuRow d = fun F : K[X] =>
      ∑ D∈ monics K d,(muK D:ℝ)*(if D∣F then 1 else 0) from by
        funext F
        unfold movingMuRow
        exact sum_congr rfl (fun D _=> by by_cases e:D∣F <;> simp [e])]
    exact movingGatedBracket_linear_left (n-1) h _ _ _ _

set_option maxHeartbeats 4000000 in
theorem short_column_bound {n : ℕ} {h D : K[X]} (hn : 3≤ n) (hh : h≠0) (hd : h.natDegree=n)
    (dm : D.Monic) (dr : 2*D.natDegree≤ n-1) :
    let q : ℝ := qK K
    |ColumnRow false n h D - (if IsCoprime D h then q^(n-1)/(residueUnitCount D:ℝ) else 0)| ≤
      (3*(D.natDegree:ℝ)+2)*(Real.sqrt q)^n+n := by
  let q : ℝ := qK K
  simp only [ColumnRow, Bool.false_eq_true, ite_false]
  rw [ch2_single_row]
  by_cases c : IsCoprime D h
  · simp only [c,ite_true]
    have A := ch2_gated_AP_bound hh dm c (show 0< n-1 by omega) dr
    rw [hd] at A
    apply A.trans
    have e : 1 ≤ Real.sqrt q := by
      apply Real.one_le_sqrt.mpr
      unfold q
      linarith [qK_cast_ge_two (K:=K)]
    gcongr
    omega
  · simp only [c,ite_false,sub_self,abs_zero]
    positivity

set_option maxHeartbeats 4000000 in
theorem long_column_to_trace {n : ℕ} (hn : 0< n) {h D : K[X]} (hm : h.Monic) (hd : h.natDegree=n) :
    ColumnRow true n h D =
      ∑ G∈ traceStratum K n (coeffTrace h-1), if IsCoprime h G ∧ D∣G+h then movingLambda G else 0 := by
  unfold ColumnRow
  simp only [ite_true, movingGatedBracket]
  rw [←trace_reflect_add_sum hn hm hd]
  unfold monics
  rw [sum_image Subtype.val_injective.injOn]
  apply sum_congr rfl
  intro F _
  rw [show F.val+h+h=F.val by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero],
    equal_coprime_reflection]
  by_cases Fh : IsCoprime h F.val <;> by_cases FD : D∣ F.val <;> simp [Fh,FD]

set_option maxHeartbeats 4000000 in
def LongColumnAP (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ C : ℝ, 0< C ∧ ∀ {n : ℕ} {H D : K[X]}, 3≤ n → H.Monic → H.natDegree=n →
    D.Monic → 2*D.natDegree≤ n-1 →
    |ColumnRow true n H D -
      (if IsCoprime D H then (qK K:ℝ)^(n-1)/(residueUnitCount D:ℝ) else 0)| ≤
        C*((3*(D.natDegree:ℝ)+2)*(Real.sqrt (qK K))^n+n)

set_option maxHeartbeats 4000000 in
theorem uniform_column_row (L : LongColumnAP K) :
    ∃ C : ℝ, 0< C ∧ ∀ (left : Bool) {n : ℕ} {H D : K[X]},
      3≤ n → H.Monic → H.natDegree=n → D.Monic → 2*D.natDegree≤ n-1 →
      |ColumnRow left n H D -
        (if IsCoprime D H then (qK K:ℝ)^(n-1)/(residueUnitCount D:ℝ) else 0)| ≤
          C*((3*(D.natDegree:ℝ)+2)*(Real.sqrt (qK K))^n+n) := by
  obtain ⟨C,c₀,A⟩ := L
  refine ⟨max C 1,lt_of_lt_of_le c₀ (le_max_left ..),?_⟩
  intro side n H D n₀ Hm Hd Dm Dd
  cases side
  · exact (short_column_bound n₀ Hm.ne_zero Hd Dm Dd).trans
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (le_max_right C (1:ℝ)) (by positivity :
          0≤(3*(D.natDegree:ℝ)+2)*(Real.sqrt (qK K))^n+n))
  · exact (A n₀ Hm Hd Dm Dd).trans
      (mul_le_mul_of_nonneg_right (le_max_left C (1:ℝ)) (by positivity))

set_option maxHeartbeats 4000000 in
theorem gate_long_column_AP (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    LongColumnAP K := by
  refine ⟨1,by norm_num,?_⟩
  intro n H D hn hm hd dm _
  rw [one_mul]
  have e : ColumnRow true n H D =
      ∑ F∈ monics K (n-1), if IsCoprime H F ∧ D∣F then
        (Part53AdditiveVaughanArithmetic.mangoldt (F+H):ℝ) else 0 := by
    unfold ColumnRow movingGatedBracket monics
    rw [sum_image Subtype.val_injective.injOn]
    simp only [ite_true]
    apply sum_congr rfl
    intro F _
    by_cases hc : IsCoprime H F.val <;> by_cases hd' : D∣F.val <;>
      simp [hc,hd',movingLambda]
  rw [e]
  by_cases c : IsCoprime D H
  · rw [ite_eq_left c]
    have A := trace_ch2_reflected_AP (show 0 < n by omega) hm hd dm c
    rw [hd] at A
    exact A.trans (add_le_add (mul_le_mul_of_nonneg_right
      (show (D.natDegree:ℝ) ≤ 3*(D.natDegree:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) D.natDegree])
      (pow_nonneg (Real.sqrt_nonneg (qK K:ℝ)) n)) le_rfl)
  · rw [ite_eq_right c,trace_ch2_reflected_nonunit c, sub_self, abs_zero]
    positivity

end
end SuperPolyChar2.Part64

end Part64CollarChTwoRows

-- Adapted for this bundle from SuperPolyChar2.Part64CollarChTwoLimit. See entry for licenses and changes.
section Part64CollarChTwoLimit
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS
open SuperPolyChar2.Part47e SuperPolyChar2.Part46f SuperPolyChar2.Part46h1 SuperPolyChar2.Part63 SuperPolyChar2.Part63.S94Ch3
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite67x6 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
private theorem source_degree (b : Bool) (n : ℕ) :
    n-1≤ divisorSide b n ∧ divisorSide b n≤ n := by cases b <;> simp [divisorSide]

set_option maxHeartbeats 4000000 in
theorem column_cut_le {b : Bool} {x : ℝ} (hx : 12≤ x) {n : ℕ} (hn : 3≤ n)
    (hnx : x≤ n) :
    let c := ch2SmoothCut x (divisorSide b n)
    2*c≤ n-1 ∧ (c:ℝ)≤(1/2-1/x)*n := by
  intro c
  let k := divisorSide b n
  have kN := source_degree b n
  have x₀ : 0< x := by linarith
  have kN' : (k:ℝ)≤ n := by exact_mod_cast kN.2
  have zero : 0≤(1/2-1/x:ℝ) := by
    have L : 1/x≤1/(12:ℝ) := one_div_le_one_div_of_le (by norm_num) hx
    linarith
  have A : (c:ℝ)≤(1/2-1/x)*n :=
    (Nat.floor_le (mul_nonneg zero (by positivity : 0≤(k:ℝ)))).trans
      (mul_le_mul_of_nonneg_left kN' zero)
  have e : 1 ≤ (n:ℝ)/x := (le_div_iff₀ x₀).mpr (by simpa only [one_mul] using hnx)
  have N : (2:ℝ)*c+1 ≤ n := by
    have F : ((1/2-1/x)*(n:ℝ))=(n:ℝ)/2-(n:ℝ)/x := by ring
    rw [F] at A
    linarith only [A,e]
  have N' : 2*c+1≤ n := by exact_mod_cast N
  exact ⟨by omega,A⟩

set_option maxHeartbeats 4000000 in
theorem column_ideal_exp (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ C : ℝ,0< C ∧ ∀ (b : Bool) {x : ℝ} {n : ℕ} {h : K[X]}, 12≤ x → 3≤ n → x≤ n →
      h.Monic → h.natDegree=n →
      let k := divisorSide b n
      let w := s86SmoothDegreeWeight x k
      |Column b n h w/(qK K:ℝ)^(n-1)-(∑ d∈ range (k+1),w d*ch2Coeff h d)| ≤
        C*(n:ℝ)^3*(qK K:ℝ)^(-(n:ℝ)/x) := by
  obtain ⟨D,d₀,B⟩ := uniform_column_row (gate_long_column_AP K)
  let q : ℝ := qK K
  have q₀ : 0< q := qK_cast_pos (K:=K)
  have q₁ : 1≤ q := by linarith [qK_cast_ge_two (K:=K)]
  refine ⟨6*D*q,by positivity,?_⟩
  intro b x n h hx hn hnx hm hd k w
  let c := ch2SmoothCut x k
  let Q := q^(n-1)
  let Z := Real.sqrt q
  let E := D*(6*(n:ℝ)*Z^n)
  let R := (n:ℝ)/2
  have R₀ : 0≤ R := by unfold R; positivity
  have E₀ : 0≤ E := by unfold E Z; positivity
  have Q₀ : 0< Q := pow_pos q₀ _
  have Z₁ : 1≤ Z := Real.one_le_sqrt.mpr q₁
  have kN := source_degree b n
  have k₀ : 0 < k := by change 0< divisorSide b n; omega
  have kN' : (k:ℝ)≤ n := by exact_mod_cast kN.2
  have N' : (1:ℝ)≤ n := by exact_mod_cast (show 1≤ n by omega)
  obtain ⟨c₁,c₂⟩ := column_cut_le (b:=b) hx hn hnx
  change 2*c ≤ n-1 at c₁
  obtain ⟨_,w0⟩ := ch2_smooth_cut_spec hx k₀
  have wR (d : ℕ) : |w d| ≤ R :=
    ((companion_w x k).2 d).trans (by unfold R; linarith only [kN'])
  have term (d : ℕ) (dc : d≤ c) :
      |(∑ M∈ monics K d,(muK M:ℝ)*ColumnRow b n h M)-Q*ch2Coeff h d| ≤ q^c*E := by
    rw [ch2Coeff,mul_sum,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    refine (sum_le_sum (g := fun _ => E) (fun M hM => ?_)).trans ?_
    · obtain ⟨mm,dd⟩ := mem_monic_layer.mp hM
      have ed := B b hn hm hd mm (by rw [dd]; omega)
      rw [dd] at ed
      have ex : (3*(d:ℝ)+2)*Z^n+n≤6*(n:ℝ)*Z^n := by
        have nn : (d:ℝ)≤ n := by exact_mod_cast (show d≤ n by change d≤ ch2SmoothCut x k at dc; omega)
        have Zp : 1≤ Z^n := one_le_pow₀ Z₁
        have p : (n:ℝ)≤ n*Z^n := le_mul_of_one_le_right (by positivity) Zp
        have q := mul_le_mul_of_nonneg_right (show 3*(d:ℝ)+2≤5*n by linarith only [nn,N'])
            (pow_nonneg (zero_le_one.trans Z₁) n)
        linarith only [p,q]
      have eq : (muK M:ℝ)*ColumnRow b n h M -
          Q*(if IsCoprime M h then (muK M:ℝ)/(residueUnitCount M:ℝ) else 0) =
          (muK M:ℝ)*(ColumnRow b n h M -
            (if IsCoprime M h then Q/(residueUnitCount M:ℝ) else 0)) := by
        by_cases hM0 : IsCoprime M h <;> simp only [hM0,ite_true,ite_false,mul_zero] <;> ring
      rw [eq,abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) (show |(muK M:ℝ)| ≤ 1 by exact_mod_cast abs_muK_le_one M)).trans
      exact ed.trans (mul_le_mul_of_nonneg_left ex d₀.le)
    · rw [sum_const,nsmul_eq_mul,S94Corner.monics_card,Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q₁ dc) E₀
  let S := range (k+1)
  have whole : |Column b n h w-Q*(∑ d∈ S,w d*ch2Coeff h d)| ≤ (2*n:ℝ)*(R*(q^c*E)) := by
    rw [column_rows,mul_sum,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    have J (d : ℕ) (_ : d∈ S) :
        |w d*(∑ M∈ monics K d,(muK M:ℝ)*ColumnRow b n h M)-Q*(w d*ch2Coeff h d)| ≤ R*(q^c*E) := by
      by_cases dc : d≤ c
      · rw [show ∀ X Y : ℝ, w d*X-Q*(w d*Y) = w d*(X-Q*Y) from fun _ _ => by ring,abs_mul]
        exact mul_le_mul (wR d) (term d dc) (abs_nonneg _) R₀
      · rw [show w d=0 from w0 d (lt_of_not_ge dc),zero_mul,zero_mul,mul_zero,sub_self,abs_zero]
        positivity
    apply (sum_le_sum J).trans
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have e : (S.card:ℝ)=(k:ℝ)+1 := by simp only [S,card_range,Nat.cast_add,Nat.cast_one]
    rw [e]
    linarith only [N',kN']
  have Zq : Z^n=q^((n:ℝ)/2) := by
    unfold Z
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast q₀.le]
    congr 1
    ring
  have Qq : q^c*Z^n/Q ≤ q^(1-(n:ℝ)/x) := by
    rw [Zq,←Real.rpow_natCast q c,←Real.rpow_add q₀]
    unfold Q
    rw [←Real.rpow_natCast q (n-1),←Real.rpow_sub q₀]
    apply Real.rpow_le_rpow_of_exponent_le q₁
    have F : ((1/2-1/x)*(n:ℝ))=(n:ℝ)/2-(n:ℝ)/x := by ring
    have cm : (c:ℝ)≤(1/2-1/x)*n := c₂
    rw [Nat.cast_sub (show 1≤ n by omega),Nat.cast_one]
    rw [F] at cm
    linarith only [cm]
  change |Column b n h w/Q-(∑ d∈ S,w d*ch2Coeff h d)| ≤ _
  rw [show Column b n h w/Q-(∑ d∈ S,w d*ch2Coeff h d) =
    (Column b n h w-Q*(∑ d∈ S,w d*ch2Coeff h d))/Q by field_simp [Q₀.ne'],
    abs_div,abs_of_pos Q₀]
  apply (div_le_div_of_nonneg_right whole Q₀.le).trans
  calc
    _ = (6*D*(n:ℝ)^3)*(q^c*Z^n/Q) := by unfold R E; ring
    _ ≤ (6*D*(n:ℝ)^3)*q^(1-(n:ℝ)/x) :=
      mul_le_mul_of_nonneg_left Qq (by positivity)
    _ = _ := by rw [sub_eq_add_neg,Real.rpow_add q₀,Real.rpow_one]; unfold q; ring
set_option maxHeartbeats 4000000 in
private theorem euler_envelope_zero_ch2 {R : ℝ} (r1 : 1< R) (C : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ)^2+2)*Real.exp (C*(n:ℝ)^((1:ℝ)/4))/R^(n/5))
      atTop (𝓝 0) := by
  let L := Real.log R/12
  let D := max C 0
  have l₀ : 0< L := div_pos (Real.log_pos r1) (by norm_num)
  have d₀ : 0≤ D := le_max_right _ _
  have r₀ := zero_lt_one.trans r1
  let z := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2:ℕ):ℝ) L l₀).comp tendsto_natCast_atTop_atTop
  have Z : Tendsto (fun n : ℕ => 3*(n:ℝ)^2*Real.exp (-L*n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.rpow_natCast,mul_assoc,mul_zero] using z.const_mul (3:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Z
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (max (30:ℕ) ⌈(D/L)^2⌉₊)] with n hn
    have N := (le_max_left ..).trans hn
    have n₁ : (1:ℝ)≤ n := by exact_mod_cast (show 1≤ n by omega)
    have Dn : (D/L)^2≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right (30:ℕ) ⌈(D/L)^2⌉₊).trans hn)
    have dB : D≤ Real.sqrt n * L :=
      (div_le_iff₀ l₀).mp ((Real.le_sqrt (div_nonneg d₀ l₀.le) (by positivity)).mpr Dn)
    have expo : C*(n:ℝ)^((1:ℝ)/4) ≤ L*(n:ℝ) := calc
      _ ≤ D*(n:ℝ)^((1:ℝ)/4) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ D*Real.sqrt n := by
        rw [Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n₁ (by norm_num)) d₀
      _ ≤ (Real.sqrt n*L)*Real.sqrt n := mul_le_mul_of_nonneg_right dB (Real.sqrt_nonneg _)
      _ = _ := by rw [show (Real.sqrt n*L)*Real.sqrt n=L*(Real.sqrt n)^2 by ring,Real.sq_sqrt (by positivity)]
    have adm : (n:ℝ)≤6*((n/5:ℕ):ℝ) := by exact_mod_cast (show n≤6*(n/5) by omega)
    have den : Real.exp (2*L*(n:ℝ))≤ R^(n/5) := by
      rw [←Real.rpow_natCast,Real.rpow_def_of_pos r₀]
      apply Real.exp_le_exp.mpr
      have rr := mul_le_mul_of_nonneg_left adm (Real.log_pos r1).le
      dsimp only [L]
      linarith only [rr]
    have hn₂ : ((n:ℝ)^2+2) ≤ 3*(n:ℝ)^2 := by nlinarith only [n₁]
    calc
      _ ≤ (3*(n:ℝ)^2)*Real.exp (L*n)/R^(n/5) :=
        div_le_div_of_nonneg_right (mul_le_mul hn₂ (Real.exp_le_exp.mpr expo) (by positivity)
          (by positivity)) (by positivity)
      _ ≤ (3*(n:ℝ)^2)*Real.exp (L*n)/Real.exp (2*L*n) :=
        div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) den
      _ = _ := by
        rw [mul_div_assoc,←Real.exp_sub]
        congr 2
        ring

set_option maxHeartbeats 4000000 in
private theorem column_euler_bound {b : Bool} {x : ℝ} (hx : 12≤ x)
    {n : ℕ} (hn : 20≤ n) {H : K[X]} (ha : Admissible n H) :
    let k := divisorSide b n
    let w := s86SmoothDegreeWeight x k
    |(∑ d∈ range (k+1),w d*ch2Coeff H d)-movingSingular H| ≤
      ((n:ℝ)^2+2)*Real.exp (ch2EulerConst K*(n:ℝ)^((1:ℝ)/4))/(ch2EulerR K)^(n/5) := by
  intro k w
  let T := Real.exp (ch2EulerConst K*(n:ℝ)^((1:ℝ)/4))
  let R := ch2EulerR K
  let Z (j : ℕ) := ∑ d∈ range (j+1), ch2Cum H d
  let M := ∑ d∈ range (k+1),w d*ch2Coeff H d
  have Kspan := source_degree b n
  have k₀ : 0 < k := by change 0< divisorSide b n; omega
  have kN : k≤ n := Kspan.2
  have mK : n-1≤ k := Kspan.1
  have r₁ : 1< R := ch2_eulerR_pos (K:=K)
  have r₀ := zero_lt_one.trans r₁
  have n₀ : n≠0 := by omega
  have nR : (20:ℝ)≤ n := by exact_mod_cast hn
  have kR : (k:ℝ)≤ n := by exact_mod_cast kN
  have W := ch2_euler_weighted_bound ha.1.ne_zero n₀ ha.2.1.le
  have L : (∑ d∈ range (k+1),|ch2Cum H d| * R^d) ≤ T :=
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
      (fun _ _ _=> by positivity)).trans W
  have J : |M-Z k| ≤ (((n:ℝ)/2+1)*T)/R^(n/5) := by
    apply (le_div_iff₀ (pow_pos r₀ _)).mpr
    have h₁ : R^(n/5) ≤ R^(k/3) := pow_le_pow_right₀ r₁.le (by omega)
    calc
      _ ≤ |M-Z k| * R^(k/3) := mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
      _ ≤ (((k:ℝ)/2+1)*(∑ d∈ range (k+1), |ch2Cum H d| * R^d)) :=
        ch2_smooth_sbp_tail hx k₀ H r₁.le
      _ ≤ _ := mul_le_mul (by linarith only [kR]) L (by positivity) (by positivity)
  have tail : |Z n-movingSingular H| ≤ T/R^(n/5) := by
    rw [abs_sub_comm]
    exact (ch2_euler_value_tail ha.1.ne_zero ha.2.2 n₀ ha.2.1.le).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos r₀ _) (pow_le_pow_right₀ r₁.le (by omega)))
  have near : |Z k-Z n| ≤ T/R^(n/5) := by
    by_cases kEq : k=n
    · rw [kEq,sub_self,abs_zero]
      positivity
    · have ke : k=n-1 := by omega
      have zn : Z n = Z k + ch2Cum H n := by
        have e : n=k+1 := by omega
        unfold Z
        rw [show n+1=(k+1)+1 by omega,sum_range_succ,←e]
      rw [zn,sub_add_cancel_left,abs_neg]
      have E : |ch2Cum H n| * R^n ≤ T :=
        (single_le_sum (fun d _=> by positivity : ∀ d∈ range (n+1),0≤|ch2Cum H d| * R^d)
          (mem_range.mpr (by omega) : n∈ range (n+1))).trans W
      exact ((le_div_iff₀ (pow_pos r₀ n)).mpr E).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos r₀ _) (pow_le_pow_right₀ r₁.le (by omega)))
  have p : |Z k-movingSingular H| ≤ T/R^(n/5)+T/R^(n/5) := (abs_sub_le _ _ _).trans
    (add_le_add near tail)
  change |M-movingSingular H| ≤ _
  apply ((abs_sub_le _ _ _).trans (add_le_add J p)).trans
  rw [show (((n:ℝ)/2+1)*T)/R^(n/5)+(T/R^(n/5)+T/R^(n/5)) =
    ((n:ℝ)/2+3)*(T/R^(n/5)) by ring,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [nR]) (by positivity)

set_option maxHeartbeats 4000000 in
private theorem AP_envelope_small (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (C : ℝ) {x ε : ℝ} (x₀ : 0< x) (e₀ : 0<ε) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^3*(qK K:ℝ)^(-(n:ℝ)/x) < ε := by
  let b := Real.log (qK K)/x
  have q₁ : 1<(qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  have b₀ : 0< b := div_pos (Real.log_pos q₁) x₀
  have L := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((3:ℕ):ℝ) b b₀).comp tendsto_natCast_atTop_atTop
  have Y : Tendsto (fun n : ℕ=> C*(n:ℝ)^3*Real.exp (-b*n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.rpow_natCast,mul_assoc,mul_zero] using L.const_mul C
  filter_upwards [Y.eventually (gt_mem_nhds e₀)] with n H
  rw [Real.rpow_def_of_pos (qK_cast_pos (K:=K)),show Real.log (qK K)*(-(n:ℝ)/x) = -b*n
    by unfold b; ring]
  exact H

set_option maxHeartbeats 4000000 in
theorem unequal_ch2_both (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {x ε : ℝ} (hx : 20000< x) (e₀ : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H → ∀ b : Bool,
      dist (Column b n H (s86SmoothDegreeWeight x (divisorSide b n))/scale n H) 1 < ε := by
  obtain ⟨C,c₀,P⟩ := column_ideal_exp K
  have pε : 0<ε/20 := by positivity
  have x₀ : 0< x := by linarith
  have L := (euler_envelope_zero_ch2 (ch2_eulerR_pos (K:=K)) (ch2EulerConst K)).eventually (gt_mem_nhds pε)
  filter_upwards [L,AP_envelope_small K C x₀ pε, eventually_ge_atTop 20,
    eventually_ge_atTop ⌈x⌉₊] with n E A N X
  intro H ha b
  let q := (qK K:ℝ)^(n-1)
  let σ := movingSingular H
  let k := divisorSide b n
  let w := s86SmoothDegreeWeight x k
  let col := Column b n H w
  let I := ∑ d∈ range (k+1),w d*ch2Coeff H d
  have σ₁ : (1:ℝ)/9≤σ := movingSingular_ge_ninth ha.2.2
  have σ₀ : 0<σ := by linarith
  have q₀ : 0< q := pow_pos (qK_cast_pos (K:=K)) _
  have c : |col/q-I| < ε/20 :=
    (P b (by linarith only [hx] : 12≤ x) (show 3≤ n by omega) (Nat.ceil_le.mp X) ha.1 ha.2.1).trans_lt A
  have i : |I-σ| < ε/20 := (column_euler_bound (b:=b) (by linarith only [hx]) N ha).trans_lt E
  rw [Real.dist_eq]
  change |col/(q*σ)-1| < ε
  rw [show col/(q*σ)-1=((col/q-I)+(I-σ))/σ by field_simp [q₀.ne',σ₀.ne']; ring,
    abs_div,abs_of_pos σ₀]
  apply (div_lt_iff₀ σ₀).mpr
  have B := abs_add_le (col/q-I) (I-σ)
  have h := mul_le_mul_of_nonneg_right σ₁ e₀.le
  linarith only [B,c,i,h,e₀]

set_option maxHeartbeats 4000000 in
def HeadlineCh2 (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ,20000< x → ∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,
    ∀ H : K[X], Admissible n H →
    dist (movingGatedBracket (n-1) H (movingSmoothDivisor (n-1) (s86SmoothDegreeWeight x (n-1)))
      movingLambda/scale n H) 1 < ε ∧
    dist (movingGatedBracket (n-1) H movingLambda (movingSmoothDivisor n (s86SmoothDegreeWeight x n))
      /scale n H) 1 < ε

set_option maxHeartbeats 4000000 in
theorem unequal_headline_Ch2 : HeadlineCh2 K := by
  intro x hx ε e
  filter_upwards [unequal_ch2_both K hx e] with n Z
  exact fun h ha => ⟨Z h ha true,Z h ha false⟩

end
end SuperPolyChar2.Part64

end Part64CollarChTwoLimit

