import Conjectures.Goldbach.FfsumGap.GapCut
import Conjectures.Goldbach.FfsumGap.GapOff

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/


/- Source Part64AxisTwoPay -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part32a SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}
set_option maxHeartbeats 4000000 in
theorem pay_depth (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (C : ℝ) (J B : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      C*(N:ℝ)^J / (qK K:ℝ)^((Nat.clog 2 N)^2-gapN) ≤ 1/(N:ℝ)^B := by
  obtain ⟨c,hc'⟩ := exists_nat_ge C
  let U := c+J+B+2+gapN
  filter_upwards [eventually_ge_atTop (2^U : ℕ)] with N hN
  let u := Nat.clog 2 N
  have uU : U ≤ u := (Nat.le_log_of_pow_le (by decide : 1<2) hN).trans (Nat.log_le_clog _ _)
  have que : 2 ≤ qK K := Fintype.one_lt_card
  have bPow : N ≤ qK K^u := (Nat.le_pow_clog (by decide : 1<2) N).trans
    (Nat.pow_le_pow_left que _)
  have u0 : 1 ≤ u := by unfold U at uU;omega
  have qf : 0 < (qK K:ℝ) := qK_cast_pos
  have Nq : 0 < (N:ℝ) := by exact_mod_cast ((pow_pos (by decide : 0 < (2:ℕ)) U).trans_le hN)
  have cu : c ≤ qK K^u := by
    have H : u ≤ 2^u := le_of_lt Nat.lt_two_pow_self
    exact (show c ≤ u by unfold U at uU;omega).trans (H.trans (Nat.pow_le_pow_left que _))
  have gu : gapN ≤ u := by unfold U at uU; omega
  have hr : (J+B+1)*u ≤ u^2-gapN := by
    have D : J+B+2 ≤ u := by unfold U at uU;omega
    have H : (J+B+2)*u ≤ u*u := Nat.mul_le_mul_right _ D
    rw [sq]
    rw [show J+B+2=J+B+1+1 by omega,add_mul,one_mul] at H
    omega
  have G : (qK K:ℝ)^u*((qK K:ℝ)^u)^(J+B) ≤ (qK K:ℝ)^(u^2-gapN) := by
    rw [←pow_mul,←pow_add]

    have hh : u+u*(J+B) ≤ u^2-gapN := by
      rwa [show u+u*(J+B)=(J+B+1)*u by ring]
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ qK K by omega)) hh
  rw [div_le_div_iff₀ (pow_pos qf _) (pow_pos Nq _),one_mul, mul_assoc,←pow_add]
  exact (mul_le_mul (hc'.trans (by exact_mod_cast cu))
    (pow_le_pow_left₀ Nq.le (by exact_mod_cast bPow) _) (by positivity) (by positivity)).trans G

end
end SuperPolyChar2.Gap


/- Source Part64AxisTwoEndpointHelpers -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance AxisTwoEndpointHelpersfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance AxisTwoEndpointHelpersfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

set_option maxHeartbeats 4000000 in
def axisTwoRetainedDegrees (N d e : ℕ) : Finset ℕ :=
  (range ((Nat.clog 2 N)^2+1)).filter fun b => 2*b+(d+gapN) ≤ e

set_option maxHeartbeats 4000000 in
theorem axisTwo_retained_fit {N d e : ℕ} {b : ℕ} (h : b∈axisTwoRetainedDegrees N d e) :
    2*b+d+gapN ≤ e ∧ b ≤ (Nat.clog 2 N)^2 := by
  obtain ⟨x,y⟩ := mem_filter.mp h
  refine ⟨by omega,Nat.lt_succ_iff.mp (mem_range.mp x)⟩

set_option maxHeartbeats 4000000 in
theorem axisTwo_retained_gap {N d e : ℕ} (h : 3*(Nat.clog 2 N)^2+d ≤ e)
    {b : ℕ} (hb : b∈axisTwoRetainedDegrees N d e) :
    (Nat.clog 2 N)^2-gapN ≤ e-2*b-d-gapN := by
  have hb' := (axisTwo_retained_fit hb).2
  omega

set_option maxHeartbeats 4000000 in
theorem axisTwo_error_scale {N B : ℕ} (hN : 3 ≤ N) (z : ℝ)
    (hz : z*(N:ℝ)^(B+2) ≤ 3) :
    z*(N:ℝ)^(B+1) ≤ 1 := by
  have h3 : (3:ℝ) ≤ N := by exact_mod_cast hN
  have n0 : (0:ℝ) < N := by linarith
  have q : z*(N:ℝ)^(B+1) ≤ 3/(N:ℝ) := by
    apply (le_div_iff₀ n0).mpr
    rwa [mul_assoc,←pow_succ]
  exact q.trans ((div_le_one n0).mpr h3)

end
end SuperPolyChar2.Gap


/- Source Part64AxisTwoJointSchedule -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}
noncomputable local instance AxisTwoJointSchedulefintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance AxisTwoJointSchedulefintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

set_option maxHeartbeats 4000000 in
theorem axisTwo_joint_schedule (δ : ℝ) (hδ : 0 < δ) (hJ : 0 < J) (C A B : ℕ) :
    ∃ η C₀ : ℝ,0 < η ∧ 0 < C₀ ∧
    ∀ᶠ N : ℕ in atTop,∀ e d z : ℕ,
      3*(Nat.clog 2 N)^2+d ≤ e → 68*N ≤ J*(N-2*e) →
      (e:ℝ) ≤ (1/2-δ)*((N:ℝ)+gapN) → (z:ℝ)+1 ≤ η*N →
      let a := N-e-d
      let S := axisTwoRetainedDegrees N d e
      ∃ (ρ : Fin J → ℕ) (r k m : ℕ),0 < r ∧ e+d+a=N ∧
        r+2*m=a+1 ∧ r+a=2*k+1 ∧ (∀ i,0 < (ρ i) ∧ ρ i ≤ N ∧ 4*N ≤ qK K^(ρ i)) ∧
        (∀ (s Q H : K[X]),s.Monic → Q.Monic → Squarefree Q →
          IsCoprime (s^2*Q) H → H.Monic → H.natDegree=N+gapN →
          Q.natDegree+2*s.natDegree=e → s.natDegree ≤ (Nat.clog 2 N)^2 →
          1 ≤ compactWitnessDensity ρ (s^2*Q)*(N:ℝ)^(2*J) ∧
          axisTwoWError ρ r s Q H d a/((qK K:ℝ)^a*(qK K:ℝ)^d) ≤ C₀/(N:ℝ)^A) ∧
        ∀ (H : K[X]) (β : K[X]→ℂ) (L : K[X]→Finset K[X]) (ξ : K[X]→K[X]→ℂ),
          IsMonicOfDegree H (N+gapN) →
          (∀ F : MonicDegK K e,‖β F.val‖ ≤ compactDivisorMass F.val^C) →
          (∀ M T,T∈L M → T.Monic ∧ T.natDegree ≤ z) →
          (∀ M T,T∈L M → ‖ξ M T‖ ≤ compactDivisorMass M^C*compactDivisorMass T^C) →
          axisTwoOffDiagonal ρ S e d a r β (compactAxisShortTag L ξ) H ≤ 1/(N:ℝ)^B := by
  obtain ⟨η,hη,Ev⟩ := axisTwo_offdiag_eventually K hJ C B
  obtain ⟨C₀,hC₀,E⟩ := axisTwo_fixedM_w_uniform (K:=K) δ hδ hJ
  obtain ⟨Nw,Hw⟩ := E A
  refine ⟨η,C₀,hη,hC₀,?_⟩
  filter_upwards [Ev,eventually_ge_atTop Nw] with N nV nW
  obtain ⟨v,hv,V⟩ := nV
  intro e d z hg hh he hz a S
  obtain ⟨r,k,m,hr,_,_,ha,hm,hk,hmon,hsum,hρ,hW⟩ :=
    Hw N nW e d v (by omega) hh hv he
  let ρ := witnessDegree J (e+r+v)
  have hh : 0 < r := by have := (hρ ⟨0,hJ⟩).2.2.2;omega
  obtain ⟨size,cross⟩ := V S e d a r k m z ρ (fun _ hb => axisTwo_retained_fit hb)
    ha hm hk hr hmon.injective hsum hρ hz
  exact ⟨ρ,r,k,m,hh,ha,hm,hk,size,hW,cross⟩

end
end SuperPolyChar2.Gap


/- Source Part64AxisTwoEndpointArithmetic -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J N e d a r : ℕ}
noncomputable local instance AxisTwoEndpointArithmeticfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance AxisTwoEndpointArithmeticfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

set_option maxHeartbeats 4000000 in
theorem axisTwo_density_on_kept (ρ : Fin J → ℕ) (S : Finset ℕ)
    (hN : 4 ≤ N) (he : e ≤ N)
    (hρ : ∀ i,0 < ρ i ∧ ρ i ≤ N ∧ 4*N ≤ qK K^ρ i) :
    ∀ M∈compactAxisKept K e S,1 ≤ compactWitnessDensity ρ M.val*(N:ℝ)^(2*J) := by
  intro M _
  apply compact_axis_density_lower M.property.1.ne_zero hN ρ
  intro i
  refine ⟨(hρ i).1,(hρ i).2.1,?_⟩
  rw [M.property.2]
  exact (Nat.mul_le_mul_left _ he).trans (hρ i).2.2

set_option maxHeartbeats 4000000 in
theorem axisTwo_diag_of_actual_moment (ρ : Fin J → ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) (hN : 2 ≤ N) (Ng : gapN+1 ≤ N) (hr : 0 < r)
    (hg : 3*(Nat.clog 2 N)^2+d ≤ e)
    (B E : ℕ)
    (pay : (qK K:ℝ)^gapN*(N:ℝ)^(6*J+2*E)/(qK K:ℝ)^((Nat.clog 2 N)^2-gapN) ≤ 1/(N:ℝ)^B)
    (hm : ∀ π∈monicIrredFinsetK K r,
      axisTwoDiagSum ρ (axisTwoRetainedDegrees N d e) e d a β tag H π/
        (qK K:ℝ)^(e+d+a) ≤ (qK K:ℝ)^gapN*(N:ℝ)^(6*J)*((N:ℝ)+gapN+1)^E) :
    axisTwoDiagonal ρ (axisTwoRetainedDegrees N d e) e d a r β tag H ≤ 1/(N:ℝ)^B := by
  have n2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have gn : (gapN:ℝ)+1 ≤ N := by exact_mod_cast Ng
  have w : ((N:ℝ)+gapN+1)^E ≤ (N:ℝ)^(2*E) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  refine (axisTwo_diagonal_reindex ρ _ e d a r ((Nat.clog 2 N)^2-gapN) β tag H
    (fun _ hb => axisTwo_retained_gap hg hb) hr (C:=(qK K:ℝ)^gapN*(N:ℝ)^(6*J+2*E)) ?_).trans pay
  intro π hπ
  refine (hm π hπ).trans ((mul_le_mul_of_nonneg_left w (by positivity)).trans_eq ?_)
  rw [mul_assoc,←pow_add]

end
end SuperPolyChar2.Gap


/- Source Part64AxisTwoDiagMoment -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Part63 Part34 Part36b1b Part46f Part32a
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J N e d a r k z : ℕ}
noncomputable local instance AxisTwoDiagMomentfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance AxisTwoDiagMomentfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

set_option maxHeartbeats 4000000 in
def axisTwoDiagPoint (ρ : Fin J → ℕ) (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (H π M Q D A : K[X]) : ℝ :=
  ‖β M * (muK A:ℂ) * tag D A *
    (if π∣M*A*H then 0 else axisDivisorCount ρ M (axisD (π*Q) A)) /
      (compactWitnessDensity ρ M:ℂ)‖^2

set_option maxHeartbeats 4000000 in
theorem axisTwo_diag_eq_trueRows (ρ : Fin J → ℕ) (S : Finset ℕ)
    (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H π : K[X])
    (hroom : e+d+a=N) (hs : ∀ b∈S,2*b≤e) :
    axisTwoDiagSum ρ S e d a β tag H π =
      axisTwoTrueRows N d H (compactAxisKept K e S)
        (fun M D A _ => axisTwoDiagPoint ρ β tag H π M (sqfCoreK M) D A) := by
  let f (s Q : K[X]) := ∑ D : MonicDegK K d,∑ Z : degreeLT K a,
    ‖axisTwoSignedQ ρ β tag s Q H D.val a Z.val π‖^2
  have hx : axisTwoDiagSum ρ S e d a β tag H π =
      ∑ b ∈ S, ∑ s : MonicDegK K b, ∑ Q ∈ (univ : Finset (MonicDegK K (e-2*b))).filter
        (fun Q => Squarefree Q.val), f s.val Q.val := by
    unfold axisTwoDiagSum
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro s _
    simp_rw [sum_comm (s := (univ : Finset (degreeLT K a)))
      (t := (univ : Finset (MonicDegK K (e-2*b))))]
    rw [sum_comm (s := (univ : Finset (MonicDegK K d)))
      (t := (univ : Finset (MonicDegK K (e-2*b))))]
    simp only [f, sum_filter]
    apply sum_congr rfl
    intro Q _
    rw [sum_comm]
    by_cases hQ : Squarefree Q.val
    · rw [ite_eq_left hQ]
    · rw [ite_eq_right hQ]
      simp [axisTwoSignedQ,hQ]
  rw [hx, ← compact_axis_square_sum S hs f, axisTwoTrueRows]
  refine sum_congr rfl fun M _ => sum_congr rfl fun D _ => ?_
  let s := sqPartK M.val
  let Q := sqfCoreK M.val
  have ⟨sm, qm, hQ, hM⟩ := sqPartK_props M.property.1
  by_cases hC : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · rw [ite_eq_left hC]
    have hxtr := axisTwo_trace_mul_square sm qm
    change (∑ Z : degreeLT K a, ‖axisTwoSignedQ ρ β tag s Q H D.val a Z.val π‖^2) = _
    have hm' : s^2*Q=M.val := hM.symm
    have hgate : Squarefree Q ∧ IsCoprime (s^2*Q) D.val ∧ IsCoprime (s^2*Q*D.val) H := by
      rw [hm']
      exact ⟨hQ,hC⟩
    let g (B : K[X]) := axisTwoDiagPoint ρ β tag H π M.val Q D.val ((M.val*B+H)/ₘ D.val)
    have hbx (Z : degreeLT K a) : axisTwoBReal s Q H D.val a Z.val =
        axisTwoB D.val (axisTwoBStar M.val H D.val) a
          (prof H / prof M.val / prof D.val * bump K) Z.val := by
      unfold axisTwoBReal
      rw [← hM]
      rw [← hM] at hxtr
      rw [← hxtr]
    have hde : d+e≤N := by omega
    have hh : N-e-d=a := by omega
    have he := (axisTwo_trueB_box_sum (H:=H) M.property.1 D hC.1 hde g).symm
    rw [hh] at he
    refine Eq.trans ?_ he
    refine sum_congr rfl fun Z _ => ?_
    unfold axisTwoSignedQ
    dsimp only
    rw [ite_eq_left hgate]
    unfold g axisTwoDiagPoint axisTwoAReal
    rw [hbx,hm']
  · rw [ite_eq_right hC]
    change (∑ Z : degreeLT K a, ‖axisTwoSignedQ ρ β tag s Q H D.val a Z.val π‖^2) = _
    refine sum_eq_zero fun Z _ => ?_
    have hm' : s^2*Q=M.val := hM.symm
    have hgate : ¬(Squarefree Q ∧ IsCoprime (s^2*Q) D.val ∧ IsCoprime (s^2*Q*D.val) H) := by
      rw [hm']
      exact fun h => hC h.2
    change ‖axisTwoSignedQ ρ β tag s Q H D.val a Z.val π‖^2=0
    unfold axisTwoSignedQ
    dsimp only
    rw [ite_eq_right hgate,norm_zero,zero_pow (by decide : 2≠0)]

omit [CharP K 2] in

private theorem axisTwo_diag_short_tag
    (L : K[X] → Finset K[X]) (ξ : K[X] → K[X] → ℂ)
    (hL : ∀ D, ∀ E∈L D, E.Monic)
    (hξ : ∀ D, ∀ E∈L D, ‖ξ D E‖ ≤ compactDivisorMass D ^ 2 * compactDivisorMass E ^ 2)
    {D A : K[X]} (hA : A ≠ 0) :
    ‖compactAxisShortTag L ξ D A‖ ≤ compactDivisorMass D ^ 2 * compactDivisorMass A ^ 3 := by
  let U := (L D).filter fun E => E∣A
  have hs : U ⊆ monicDivisorsK A := by
    intro E hE
    obtain ⟨hem,hea⟩ := mem_filter.mp hE
    exact (mem_monicDivisorsK hA).mpr ⟨hL D E hem,hea⟩
  have hc : (U.card:ℝ) ≤ compactDivisorMass A := by
    unfold compactDivisorMass
    exact_mod_cast card_le_card hs
  have hp (E : K[X]) (he : E∈U) :
      ‖ξ D E‖ ≤ compactDivisorMass D ^ 2 * compactDivisorMass A ^ 2 := by
    obtain ⟨heL,heA⟩ := mem_filter.mp he
    exact (hξ D E heL).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (compactDivisorMass_mono heA hA) _)
      (sq_nonneg _))
  change ‖∑ E∈U, ξ D E‖ ≤ _
  calc
    _ ≤ ∑ E∈U,‖ξ D E‖ := norm_sum_le _ _
    _ ≤ ∑ _E∈U,compactDivisorMass D^2*compactDivisorMass A^2 := sum_le_sum hp
    _ = (U.card:ℝ)*(compactDivisorMass D^2*compactDivisorMass A^2) := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ compactDivisorMass A * (compactDivisorMass D^2*compactDivisorMass A^2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = compactDivisorMass D^2*compactDivisorMass A^3 := by ring

set_option maxHeartbeats 4000000 in
private theorem axisTwo_diag_point_bound
    (ρ : Fin J → ℕ) (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ)
    (hr : r ≤ a+1) (hodd : r+a=2*k+1) (hroom : e+d+a=N)
    (hρ : ∀ i, 0 < ρ i)
    {H π : K[X]} (Hm : IsMonicOfDegree H (N+gapN))
    (hπ : π∈monicIrredFinsetK K r)
    (D : MonicDegK K d) (A : MonicDegK K (N-d)) (M : MonicDegK K e)
    (hdvd : M.val∣D.val*A.val+H)
    (hp : 1 ≤ compactWitnessDensity ρ M.val * (N:ℝ)^(2*J))
    (hβ : ‖β M.val‖ ≤ compactDivisorMass M.val ^ 2)
    (htag : ‖tag D.val A.val‖ ≤ compactDivisorMass D.val ^ 2 * compactDivisorMass A.val ^ 3) :
    axisTwoDiagPoint ρ β tag H π M.val (sqfCoreK M.val) D.val A.val ≤
      (N:ℝ)^(6*J) * (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+H))^10 := by
  let Q := sqfCoreK M.val
  let S := sqPartK M.val
  obtain ⟨sm,qm,_,fac⟩ := sqPartK_props M.property.1
  have md : S.natDegree*2+Q.natDegree=e := by
    have hM' := M.property.2
    rw [fac,(sm.pow 2).natDegree_mul qm,natDegree_pow,Nat.mul_comm] at hM'
    exact hM'
  obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hπ
  have hk : k ≤ a := by omega
  have hL : ((π*Q)*A.val).natDegree=2*(S.natDegree+Q.natDegree+k)+1 := by
    rw [(pm.mul qm).natDegree_mul A.property.1, pm.natDegree_mul qm, pd, A.property.2]
    change r+Q.natDegree+(N-d)=_
    omega
  obtain ⟨cm,cd,_⟩ := axisD_monic_and_deg_of_odd_prod (pm.mul qm) A.property.1 hL
  have hdec : ‖axisDivisorCount ρ M.val (axisD (π*Q) A.val)‖ ≤ (N:ℝ)^J :=
    compact_axis_divisor_mass ⟨cd,cm⟩ hρ
      (fun i => (Nat.div_le_self ..).trans (by omega)) M.val
  have hx : ‖if π∣M.val*A.val*H then (0:ℂ) else axisDivisorCount ρ M.val (axisD (π*Q) A.val)‖ ≤
      (N:ℝ)^J := by
    split
    · simp
    · exact hdec
  let p := compactWitnessDensity ρ M.val
  have hp0 : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hpI : 1/p ≤ (N:ℝ)^(2*J) := (div_le_iff₀ hp0).mpr (by rwa [mul_comm])
  let t := compactDivisorMass (K:=K)
  let F := D.val*A.val
  have fm : F.Monic := D.property.1.mul A.property.1
  have fn : F.natDegree = N := by
    unfold F
    rw [D.property.1.natDegree_mul A.property.1,D.property.2,A.property.2]
    omega
  have fg : F+H ≠ 0 := by
    apply (axisOne_shift_degree (show F.IsMonicOfDegree N from ⟨fn,fm⟩) Hm).ne_zero
  have hβ' : ‖β M.val‖ ≤ t (F+H)^2 :=
    hβ.trans (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (compactDivisorMass_mono hdvd fg) _)
  have tF : 0 ≤ t F := compactDivisorMass_nonneg _
  have tG : 0 ≤ t (F+H) := compactDivisorMass_nonneg _
  have n0 : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have dD : D.val∣F := dvd_mul_right _ _
  have dA : A.val∣F := dvd_mul_left _ _
  have hTag' : ‖tag D.val A.val‖ ≤ t F ^ 5 := by
    refine htag.trans ((mul_le_mul
      (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (compactDivisorMass_mono dD fm.ne_zero) _)
      (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (compactDivisorMass_mono dA fm.ne_zero) _)
      (pow_nonneg (compactDivisorMass_nonneg _) _) (sq_nonneg _)).trans_eq ?_)
    rw [←pow_add]
  have hμ : ‖(muK A.val : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_muK_le_one A.val
  let X : ℂ := if π∣M.val*A.val*H then 0 else axisDivisorCount ρ M.val (axisD (π*Q) A.val)
  change ‖β M.val*(muK A.val:ℂ)*tag D.val A.val*X/(p:ℂ)‖^2 ≤
    (N:ℝ)^(6*J)*(t F*t (F+H))^10
  rw [norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp0,div_eq_mul_one_div]
  have b0 := (mul_le_of_le_one_right (norm_nonneg (β M.val)) hμ).trans hβ'
  have b1 := mul_le_mul b0 hTag' (norm_nonneg _) (sq_nonneg _)
  have b1n : 0 ≤ t (F+H)^2*t F^5 := mul_nonneg (sq_nonneg _) (pow_nonneg tF _)
  have b2 := mul_le_mul b1 (show ‖X‖ ≤ (N:ℝ)^J from hx) (norm_nonneg _) b1n
  have b2n : 0 ≤ t (F+H)^2*t F^5*(N:ℝ)^J := mul_nonneg b1n (pow_nonneg n0 _)
  have b3 := mul_le_mul b2 hpI (one_div_nonneg.mpr hp0.le) b2n
  have bn : 0 ≤ ‖β M.val‖*‖(muK A.val:ℂ)‖*‖tag D.val A.val‖*‖X‖*(1/p) := by
    exact mul_nonneg (by positivity) (one_div_nonneg.mpr hp0.le)
  refine (pow_le_pow_left₀ bn b3 2).trans ?_
  have hg1 := compactDivisorMass_one_le fg
  calc
    _ = (N:ℝ)^(6*J)*(t F^10*t (F+H)^4) := by
      rw [show 6*J=(J+2*J)*2 by omega,
        pow_mul (N:ℝ) (J+2*J) 2,pow_add (N:ℝ) J (2*J)]
      ring
    _ ≤ (N:ℝ)^(6*J)*(t F*t (F+H))^10 := by
      rw [mul_pow]
      have hP := pow_le_pow_right₀ hg1 (by decide : 4≤10)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP (pow_nonneg tF _)) (pow_nonneg n0 _)

set_option maxHeartbeats 4000000 in
theorem axisTwo_diag_moment (ρ : Fin J → ℕ) (S : Finset ℕ)
    (α β : K[X]→ℂ) (L : K[X]→Finset K[X]) (ξ : K[X]→K[X]→ℂ)
    (hroom : e+d+a=N) (hs : ∀ b∈S,2*b≤e)
    (hr : r ≤ a+1) (hodd : r+a=2*k+1) (hρ : ∀ i, 0 < ρ i)
    {H π : K[X]} (Hm : IsMonicOfDegree H (N+gapN)) (hπ : π∈monicIrredFinsetK K r)
    (hW : BrunAxisWeights (N+gapN-e) e z α β L ξ)
    (hp : ∀ M∈compactAxisKept K e S,
      1 ≤ compactWitnessDensity ρ M.val * (N:ℝ)^(2*J)) :
    axisTwoDiagSum ρ S e d a β (compactAxisShortTag L ξ) H π / (qK K:ℝ)^(e+d+a) ≤
      (qK K:ℝ)^gapN*(N:ℝ)^(6*J)*((N:ℝ)+gapN+1)^(2^24-1:ℕ) := by
  let R := compactAxisKept K e S
  let T (D A : K[X]) := compactDivisorMass (D*A)*compactDivisorMass (D*A+H)
  let w (M D A _ : K[X]) :=
    axisTwoDiagPoint ρ β (compactAxisShortTag L ξ) H π M (sqfCoreK M) D A
  let g (_M D A _B : K[X]) := T D A^10
  have hde : d+e≤N := by omega
  have hlocal (D : MonicDegK K d) (A : MonicDegK K (N-d))
      (M : MonicDegK K e) (hM : M∈axisTwoTrueModuli R H D.val A.val) :
      w M.val D.val A.val ((D.val*A.val+H)/ₘ M.val) ≤
        (N:ℝ)^(6*J)*g M.val D.val A.val ((D.val*A.val+H)/ₘ M.val) :=
    axisTwo_diag_point_bound ρ β (compactAxisShortTag L ξ) hr hodd hroom hρ
      Hm hπ D A M (mem_filter.mp hM).2.2 (hp M (mem_filter.mp hM).1)
      (hW.2.1 M)
      (axisTwo_diag_short_tag L ξ (fun D E hE => (hW.2.2.1 D E hE).1)
        hW.2.2.2 A.property.1.ne_zero)
  rw [axisTwo_diag_eq_trueRows ρ S β (compactAxisShortTag L ξ) H π hroom hs, hroom]
  change axisTwoTrueRows N d H R w / (qK K:ℝ)^N ≤ _
  have hb : axisTwoTrueRows N d H R w ≤ (N:ℝ)^(6*J)*axisTwoTrueRows N d H R g := by
    rw [axisTwo_trueRows_swap Hm.monic Hm.natDegree_eq hde,
      axisTwo_trueRows_swap Hm.monic Hm.natDegree_eq hde]
    simp only [mul_sum]
    exact sum_le_sum fun D _ => sum_le_sum fun A _ => sum_le_sum fun M hM => hlocal D A M hM
  have hG := axisTwo_trueRows_moment Hm.monic Hm.natDegree_eq hde R 10 g (fun _ _ _ _ => le_rfl)
  apply (div_le_iff₀ (pow_pos qK_cast_pos _)).mpr
  refine (hb.trans (mul_le_mul_of_nonneg_left hG (by positivity))).trans_eq ?_
  change (N:ℝ)^(6*J)*(((N:ℝ)+gapN+1)^(2^24-1:ℕ)*(qK K:ℝ)^(N+gapN))=_
  rw [pow_add (qK K:ℝ) N gapN]
  exact (show ∀ x y z q : ℝ,x*(y*(z*q))=q*x*y*z by intros; ring) _ _ _ _

end
end SuperPolyChar2.Gap


/- Source Part64AxisTwoEndpoint -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part34 Part46f SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
noncomputable local instance AxisTwoEndpointfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance AxisTwoEndpointfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

set_option maxHeartbeats 4000000 in
theorem goldbach_axis_two_inner_actual (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    GoldbachAxisTwoInner K := by
  intro δ hδ J hJ B
  let B' := B+2
  let p := axisTwoClipPower B' 2
  let E := (2^24-1 : ℕ)
  let L₀ := 2*(B+p)+2
  let A := 2*axisTwoPreprocessExp 2+2*B'+1
  obtain ⟨η,C₀,hη,hC₀,Sc⟩ := axisTwo_joint_schedule (K:=K) δ hδ hJ 2 A L₀
  have diagPay := pay_depth K ((qK K:ℝ)^gapN) (6*J+2*E) L₀
  obtain ⟨Q₀,hQ₀⟩ := exists_nat_ge ((qK K:ℝ)^gapN*C₀)
  refine ⟨η,1,hη,?_⟩
  filter_upwards [Sc,diagPay,eventually_ge_atTop Q₀,eventually_ge_atTop (qK K^gapN),
    eventually_ge_atTop 4,
    eventually_ge_atTop (2^(2*(2*axisTwoPreprocessExp 2+2*B'+2)+1))] with
      N ready pay nQ nq n4 nlarge
  intro H hh d e z hg hw he hde hz α β L ξ hW
  obtain ⟨ρ,r,k,m,hr,ha,hm,hk,hρ,wcap,cross⟩ := ready e d z hg hw he hz
  let S := axisTwoRetainedDegrees N d e
  let a := N-e-d
  have hfit : ∀ b∈S,2*b+d+gapN ≤ e := fun _ hb => (axisTwo_retained_fit hb).1
  have hcap := axisTwo_density_on_kept ρ S n4 (by omega : e ≤ N) hρ
  have off : axisTwoOffDiagonal ρ S e d a r β (compactAxisShortTag L ξ) H ≤ 1/(N:ℝ)^L₀ :=
    cross H β L ξ hh hW.2.1 hW.2.2.1 hW.2.2.2
  have diag : axisTwoDiagonal ρ S e d a r β (compactAxisShortTag L ξ) H ≤ 1/(N:ℝ)^L₀ := by
    refine axisTwo_diag_of_actual_moment ρ β (compactAxisShortTag L ξ) H (by omega) (gap_size (K:=K) nq).1 hr hg L₀ E pay ?_
    intro π hπ
    exact axisTwo_diag_moment ρ S α β L ξ ha (fun _ hb => by have := hfit _ hb; omega)
      (by omega) hk (fun i => (hρ i).1) hh hπ hW hcap
  have Werr : ‖axisTwoSourceSum (N+gapN) H d e α β (compactAxisShortTag L ξ)/(qK K:ℂ)^N-
      axisTwoSignedW ρ S d e a r (compactAxisAlphaClip N p α) β (compactAxisShortTag L ξ) H‖*
        (N:ℝ)^B' ≤ 3 := by

    refine axisTwo_source_preprocessed hh.monic hh.natDegree_eq hde (by omega) nq hg
      ρ r 2 B' hC₀.le (hQ₀.trans (by exact_mod_cast nQ)) nlarge α β L ξ
      hW.1 hW.2.1 (fun D T hT => (hW.2.2.1 D T hT).1) hW.2.2.2 ?_
    intro M hM hMH
    obtain ⟨sm,qm,sqf,eqM⟩ := sqPartK_props M.property.1
    have hb : (sqPartK M.val).natDegree ≤ (Nat.clog 2 N)^2 :=
      (axisTwo_retained_fit (mem_filter.mp hM).2).2
    have hn := congrArg natDegree eqM
    rw [(sm.pow 2).natDegree_mul qm,natDegree_pow,M.property.2] at hn
    have hc : IsCoprime ((sqPartK M.val)^2*sqfCoreK M.val) H := eqM ▸ hMH
    have qn : (sqfCoreK M.val).natDegree+2*(sqPartK M.val).natDegree=e := by omega
    have z := (wcap _ _ _ sm qm sqf hc hh.monic hh.natDegree_eq qn hb).2
    rw [←pow_add,show a+d=N-e by omega] at z
    exact z
  exact axisTwo_real_complete_of_bounds ρ S r d e a N p B α β (compactAxisShortTag L ξ) H n4 hfit hr
    (axisTwo_error_scale (by omega) _ Werr) diag off

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_two_actual (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    GoldbachBrunTwoPower K :=
  goldbach_twoPower_from_inner (goldbach_axis_two_inner_actual K)

end
end SuperPolyChar2.Gap
