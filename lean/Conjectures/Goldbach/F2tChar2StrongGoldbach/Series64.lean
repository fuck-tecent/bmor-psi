import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series03
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series28
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series39
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series47
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series50
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series51
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series54
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series55
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series56
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series58
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series60
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series61
import Mathlib.Tactic.ClearExcept

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoP6. See entry for licenses and changes.
section Part64AxisTwoP6
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f Part46h1 SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}
noncomputable local instance localFinite64x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
private theorem axisTwo_powers_dominate (hJ : 0 < J) (L : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 16*N/J ≤ r → 8*(N:ℝ)^L ≤ (qK K:ℝ)^r := by
  let q : ℝ := qK K
  have q1 : 1 < q := by linarith [qK_cast_ge_two (K:=K)]
  have q0 := zero_lt_one.trans q1
  let c := Real.log q/(J:ℝ)
  have cj : 0 < (J:ℝ) := by positivity
  have c0 : 0 < c := div_pos (Real.log_pos q1) cj
  have H := (isLittleO_pow_exp_pos_mul_atTop L c0).bound (show (0:ℝ) < 1/8 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually H,
    eventually_ge_atTop J] with N hN jN
  intro r hr
  have m := Nat.mod_add_div (16*N) J
  have l := Nat.mod_lt (16*N) hJ
  have rr := Nat.mul_le_mul_left J hr
  have RR : N ≤ J*r := by omega
  have hRR : (N:ℝ) ≤ (J:ℝ)*r := by exact_mod_cast RR
  have hN0 : 0 ≤ (N:ℝ) := by positivity
  change ‖(N:ℝ)^L‖ ≤ (1/8:ℝ)*‖Real.exp (c*(N:ℝ))‖ at hN
  rw [Real.norm_of_nonneg (pow_nonneg hN0 _),Real.norm_of_nonneg (Real.exp_pos _).le] at hN
  change 8*(N:ℝ)^L ≤ q^r
  refine le_trans (show 8*(N:ℝ)^L ≤ Real.exp (c*(N:ℝ)) by linarith) ?_
  rw [←Real.rpow_natCast,Real.rpow_def_of_pos q0]
  apply Real.exp_le_exp.mpr
  unfold c
  rw [div_mul_eq_mul_div,div_le_iff₀ cj]
  nlinarith only [mul_le_mul_of_nonneg_left hRR (Real.log_pos q1).le]

set_option maxHeartbeats 4000000 in
theorem axisTwo_fixedM_w_uniform (δ : ℝ) (hδ : 0 < δ) (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ e d v : ℕ,
      d ≤ e → 68*N ≤ J*(N-2*e) → J*v ≤ N →
      (e:ℝ) ≤ (1/2-δ)*((N:ℝ)+1) →
      let z := 16*N/J
      let a := N-e-d
      ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k+1=r+m ∧ e+d+a=N ∧
        r+2*m=a+1 ∧ r+a=2*k+1 ∧
      let ρ := witnessDegree J (e+r+v)
      StrictMono ρ ∧ (∑ i,ρ i)=e+r+v ∧
        (∀ i,0 < ρ i ∧ e+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r) ∧
      ∀ (s Q H : K[X]), s.Monic → Q.Monic → Squarefree Q →
        IsCoprime (s^2*Q) H → H.Monic → H.natDegree=N+1 →
        Q.natDegree+2*s.natDegree=e → s.natDegree ≤ (Nat.clog 2 N)^2 →
        1 ≤ compactWitnessDensity ρ (s^2*Q)*(N:ℝ)^(2*J) ∧
        axisTwoWError ρ r s Q H d a/((qK K:ℝ)^a*(qK K:ℝ)^d) ≤ C/(N:ℝ)^A := by
  obtain ⟨C,c0,w⟩ := compact_axis_weight_uniform (hayesSqrtRoots_charTwo K) hJ
  let q : ℝ := qK K
  have q0 : 0 < q := qK_cast_pos
  obtain ⟨Np,HP⟩ := eventually_atTop.mp (axisTwo_auxiliary_prime_uniform (K:=K) δ hδ)
  refine ⟨2*C+2,by positivity,?_⟩
  intro A
  obtain ⟨Nw,HW⟩ := w A
  obtain ⟨Ng,HG⟩ := eventually_atTop.mp (axisTwo_powers_dominate (K:=K) hJ (3*J+2+A))
  refine ⟨max Np (max Nw (max Ng (max (J+3) 10))),?_⟩
  intro N hN e d v de half hv eh z a
  have hNp : Np ≤ N := by omega
  have hNw : Nw ≤ N := by omega
  have hNg : Ng ≤ N := by omega
  have hNJ : J ≤ N := by omega
  have N3 : 3 ≤ N := by omega
  have N0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ez : e ≤ N/2 := by
    by_contra! nt
    have ee : N-2*e=0 := by omega
    rw [ee,mul_zero] at half
    omega
  obtain ⟨r,k,m,hr,hm,hkm,hd,hrm,hkr,hmon,hρsum,hρ,HB⟩ := HW N hNw e d v de half hv
  let ρ := witnessDegree J (e+r+v)
  refine ⟨r,k,m,hr,hm,hkm,hd,hrm,hkr,hmon,hρsum,hρ,?_⟩
  intro s Q H hs hQ sqf cop hmH dH dM ds
  let M := s^2*Q
  let p := compactWitnessDensity ρ M
  have MM : M.Monic := (hs.pow 2).mul hQ
  have dm : M.natDegree=e := by rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow];omega
  have hroom : (M.natDegree:ℝ) ≤ (1/2-δ)*((N+1:ℕ):ℝ) := by rwa [dm,Nat.cast_add,Nat.cast_one]
  obtain ⟨h,hM,hi,dh,hmod⟩ := HP (N+1) (by omega) M H MM cop.symm hroom
  have hdegh : h.natDegree=N-1 := by omega
  have degh : h.degree < (N:WithBot ℕ) := by
    rw [degree_eq_natDegree hM.ne_zero,hdegh]
    exact_mod_cast (show N-1 < N by omega)
  have qm : IsCoprime Q h :=
    axisTwo_small_coprime_prime hi hQ.ne_zero (by omega)
  obtain ⟨lo,ow⟩ := HB s Q h hs hQ sqf qm hM.ne_zero degh dM ds
  have plo : 1 ≤ p*(N:ℝ)^(2*J) := lo
  have hp : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le plo) (by positivity)
  have hdet : 1 ≤ z := by
    unfold z
    exact (Nat.le_div_iff_mul_le hJ).mpr (by omega)
  have rpos : 0 < r := by omega
  have I0 : 0 < (Iq K r:ℝ) := axisTwo_Iq_pos rpos
  have kn : k ≤ a := by omega
  have cap (F : K[X]) (mF : IsMonicOfDegree F (M.natDegree+a))
      (π : K[X]) (hπ : π∈ monicIrredFinsetK K r) :
      ‖axisDivisorCount ρ M (axisD (π*Q) F)‖ ≤ (N:ℝ)^J := by
    obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hπ
    have L : ((π*Q)*F).natDegree=2*(s.natDegree+Q.natDegree+k)+1 := by
      rw [(pm.mul hQ).natDegree_mul mF.monic,pm.natDegree_mul hQ,pd,mF.natDegree_eq,dm]
      omega
    have ⟨cm,cd,_⟩ := axisD_monic_and_deg_of_odd_prod (pm.mul hQ) mF.monic L
    exact compact_axis_divisor_mass ⟨cd,cm⟩ (fun i=> (hρ i).1)
      (fun i=> (Nat.div_le_self ..).trans (by omega)) M
  have W := axisTwo_w_fixedM_compare (d:=d) (a:=a) hs hQ rpos hmH.ne_zero hi hmod
    (by omega) (by omega : M.natDegree < h.natDegree)
    (by rw [dm,hd]; exact degh) hp (by positivity : 0 ≤ (N:ℝ)^J) cap
  let b := axisTwoMaskBudget ρ r s Q H h ((N:ℝ)^J)
  have b0 : 0 ≤ b := by unfold b axisTwoMaskBudget; positivity
  have sh : ((H.natDegree+h.natDegree:ℕ):ℝ)=2*(N:ℝ) := by
    rw [dH,hdegh,show N+1+(N-1)=2*N by omega,Nat.cast_mul]
    norm_num
  have ip : 1/(Iq K r:ℝ) ≤ (2*(N:ℝ))/q^r := by
    refine (div_le_div_iff₀ I0 (pow_pos q0 _)).mpr ?_
    rw [one_mul]
    have bl : q^r ≤ 2*(r:ℝ)*(Iq K r:ℝ) := by
      dsimp only [q]
      exact_mod_cast (show qK K^r≤2*r*Iq K r by simpa only [mul_assoc] using Iq_lower_bound (K:=K) rpos)
    exact bl.trans (by gcongr; exact_mod_cast (show r ≤ N by omega))
  have pinv : 1/p ≤ (N:ℝ)^(2*J) := (div_le_iff₀ hp).mpr (by rwa [mul_comm])
  have hb : b ≤ 1/(N:ℝ)^A := by
    unfold b axisTwoMaskBudget
    rw [sh]
    calc
      _ = (2*(N:ℝ)*(N:ℝ)^J)*(1/(Iq K r:ℝ))*(1/p) := by ring
      _ ≤ (2*(N:ℝ)*(N:ℝ)^J)*(2*(N:ℝ)/q^r)*(N:ℝ)^(2*J) := by gcongr
      _ = 4*(N:ℝ)^(3*J+2)/q^r := by
        rw [show 3*J+2=J+2*J+2 by omega,pow_add,pow_add]
        ring
      _ ≤ 1/(N:ℝ)^A := by
        rw [div_le_div_iff₀ (pow_pos q0 _) (pow_pos N0 _),one_mul,mul_assoc,←pow_add]
        have hh := HG N hNg r hr
        exact (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ)≤8) (by positivity)).trans hh
  have b2 : b^2 ≤ 1/(N:ℝ)^A := by
    have o : 1 ≤ (N:ℝ)^A := one_le_pow₀ (by exact_mod_cast (show 1 ≤ N by omega))
    have u : 1/(N:ℝ)^A ≤ 1 := (div_le_one (pow_pos N0 _)).mpr o
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_right (hb.trans u) b0).trans (by simpa only [one_mul] using hb)
  refine ⟨lo,?_⟩
  have div0 : 0 < (qK K:ℝ)^a*(qK K:ℝ)^d := by positivity
  apply (div_le_div_of_nonneg_right W div0.le).trans
  change (2*compactWError ρ s Q h d a r+2*((qK K:ℝ)^a*(qK K:ℝ)^d)*b^2) /
    ((qK K:ℝ)^a*(qK K:ℝ)^d) ≤ _
  rw [add_div,mul_div_assoc 2,show 2*((qK K:ℝ)^a*(qK K:ℝ)^d)*b^2 /
    ((qK K:ℝ)^a*(qK K:ℝ)^d)=2*b^2 by
      rw [mul_assoc,mul_div_assoc,mul_div_cancel_left₀ _ div0.ne']]
  have b2' := mul_le_mul_of_nonneg_left b2 (show (0:ℝ) ≤ 2 by norm_num)
  exact (add_le_add (mul_le_mul_of_nonneg_left ow (by norm_num)) b2').trans_eq (by ring)

end
end SuperPolyChar2.Part64

end Part64AxisTwoP6

-- Adapted for this bundle from SuperPolyChar2.Part64BrunAxisTwoRows. See entry for licenses and changes.
section Part64BrunAxisTwoRows
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part34 Part36b1b Part46f Part32a
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
noncomputable local instance localFinite64x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {N d e : ℕ} {H : K[X]}

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
def axisTwoTrueRows {V : Type*} [AddCommMonoid V] (N d : ℕ) (H : K[X])
    (R : Finset (MonicDegK K e)) (w : K[X] → K[X] → K[X] → K[X] → V) : V :=
  ∑ M∈ R, ∑ D : MonicDegK K d,
    if IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H then
      ∑ B∈ axisTwoBRows M.val D.val H (N+1-e),
        w M.val D.val ((M.val*B.val+H)/ₘ D.val) B.val
    else 0

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
def axisTwoTrueModuli (R : Finset (MonicDegK K e)) (H D A : K[X]) : Finset (MonicDegK K e) :=
  R.filter fun M => (IsCoprime M.val D ∧ IsCoprime (M.val*D) H) ∧ M.val ∣ D*A+H

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
def axisTwoTrueCoeff (H : K[X]) (α β : K[X] → ℂ)
    (tag : K[X]→K[X]→ℂ) (M D A B : K[X]) : ℂ :=
  if IsCoprime B H then α B*(β M*(muK A:ℂ)*tag D A) else 0

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem axisTwoTrueRows_eq_source (N e d : ℕ) (H : K[X]) (α β : K[X] → ℂ)
    (tag : K[X]→K[X]→ℂ) :
    axisTwoTrueRows N d H (univ : Finset (MonicDegK K e)) (axisTwoTrueCoeff H α β tag) =
      axisTwoSourceSum (N+1) H d e α β tag := by
  unfold axisTwoTrueRows axisTwoSourceSum
  refine sum_congr rfl fun M _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun D _ => ?_
  rw [mul_sum]
  by_cases hC : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · have hc' : IsCoprime (D.val*M.val) H := by simpa only [mul_comm] using hC.2
    rw [ite_eq_left hC,axisTwoBRows,sum_filter]
    refine sum_congr rfl fun B _ => ?_
    by_cases hB : IsCoprime B.val H <;> by_cases hdv : D.val ∣ M.val*B.val+H <;>
      by_cases ht : (M.val*B.val).nextCoeff=H.nextCoeff+1 <;>
      simp [axisTwoTrueCoeff,hC.1,hc',hB,hdv,ht]
    ring
  · rw [ite_eq_right hC]
    symm
    refine sum_eq_zero fun B _ => ?_
    rw [ite_eq_right ?_,mul_zero]
    intro h
    exact hC ⟨h.1,by simpa only [mul_comm M.val D.val] using h.2.1⟩

set_option maxHeartbeats 4000000 in
theorem axisTwo_trueRows_swap {V : Type*} [AddCommMonoid V]
    (hm : H.Monic) (hH : H.natDegree=N+1) (hde : d+e≤ N)
    (R : Finset (MonicDegK K e)) (w : K[X] → K[X] → K[X] → K[X] → V) :
    axisTwoTrueRows N d H R w =
      ∑ D : MonicDegK K d, ∑ A : MonicDegK K (N-d),
        ∑ M ∈ axisTwoTrueModuli R H D.val A.val,
          w M.val D.val A.val ((D.val*A.val+H)/ₘ M.val) := by
  have re (M : MonicDegK K e) (D : MonicDegK K d) :
      (if IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H then
        ∑ B∈ axisTwoBRows M.val D.val H (N+1-e),w M.val D.val ((M.val*B.val+H)/ₘ D.val) B.val
       else 0) =
      ∑ A : MonicDegK K (N-d),
        if (IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H) ∧ M.val∣D.val*A.val+H then
          w M.val D.val A.val ((D.val*A.val+H)/ₘ M.val) else 0 := by
    by_cases h : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
    · rw [ite_eq_left h, axisTwo_A_B_reindex hm hH D M hde]
      simp only [axisTwoARows,sum_filter,h,true_and]
    · simp [h]
  unfold axisTwoTrueRows
  simp_rw [re]
  rw [sum_comm (s:=R) (t:=(univ : Finset (MonicDegK K d)))]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_comm]
  simp only [axisTwoTrueModuli,sum_filter]

set_option maxHeartbeats 4000000 in
theorem axisTwo_trueRows_moment (hm : H.Monic) (hH : H.natDegree=N+1) (hde : d+e≤ N)
    (R : Finset (MonicDegK K e)) (c : ℕ) (w : K[X]→K[X]→K[X]→K[X]→ℝ)
    (hw : ∀ (D : MonicDegK K d) (A : MonicDegK K (N-d))
      (M : MonicDegK K e), M∈ axisTwoTrueModuli R H D.val A.val →
      w M.val D.val A.val ((D.val*A.val+H)/ₘ M.val) ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+H))^c) :
    axisTwoTrueRows N d H R w ≤ ((N:ℝ)+2)^(2^((c+2)*2)-1)*(qK K:ℝ)^(N+1) := by
  rw [axisTwo_trueRows_swap hm hH hde]
  let τ := compactDivisorMass (K:=K)
  let T (D : MonicDegK K d) (A : MonicDegK K (N-d)) :=
    τ (D.val*A.val)*τ (D.val*A.val+H)
  have he : d+(N-d)=N := by omega
  have hm' : IsMonicOfDegree H (d+(N-d)+1) := by rw [he]; exact ⟨hH,hm⟩
  refine le_trans (b := ∑ D : MonicDegK K d, ∑ A : MonicDegK K (N-d), T D A^(c+1)) ?_ ?_
  · refine sum_le_sum fun D _ => sum_le_sum fun A _ => ?_
    let U := axisTwoTrueModuli R H D.val A.val
    have hX := D.property.1.mul A.property.1
    have hY := axisOne_shift_degree (h:=H)
      ((show IsMonicOfDegree D.val d from ⟨D.property.2,D.property.1⟩).mul
        (show IsMonicOfDegree A.val (N-d) from ⟨A.property.2,A.property.1⟩)) hm'
    have hcard : (U.card:ℝ) ≤ τ (D.val*A.val+H) := by
      have hsub : U.image Subtype.val ⊆ monicDivisorsK (D.val*A.val+H) := by
        intro P hP
        obtain ⟨M,hM,heq⟩ := mem_image.mp hP
        rw [← heq]
        dsimp only [U] at hM
        rw [axisTwoTrueModuli,mem_filter] at hM
        exact (mem_monicDivisorsK hY.ne_zero).mpr ⟨M.property.1,hM.2.2⟩
      have hc := card_le_card hsub
      rw [card_image_of_injective _ Subtype.val_injective] at hc
      dsimp only [τ,compactDivisorMass]
      exact_mod_cast hc
    refine (sum_le_sum (s:=U) (fun M hM => hw D A M hM)).trans ?_
    rw [sum_const,nsmul_eq_mul,pow_succ']
    have ht := le_mul_of_one_le_left (compactDivisorMass_nonneg (D.val*A.val+H))
      (compactDivisorMass_one_le hX.ne_zero)
    have ht' : 0 ≤ T D A := mul_nonneg (compactDivisorMass_nonneg _) (compactDivisorMass_nonneg _)
    exact mul_le_mul_of_nonneg_right (hcard.trans ht) (pow_nonneg ht' _)
  · have hp := axisOne_shifted_product_moment d (N-d) (c+1) hm'
    rw [he] at hp
    exact hp

end
end SuperPolyChar2.Part64

end Part64BrunAxisTwoRows

-- Adapted for this bundle from SuperPolyChar2.Part64BrunAxisTwoInsert. See entry for licenses and changes.
section Part64BrunAxisTwoInsert
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part34 Part36b1b Part46f Part32a
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology BigOperators
noncomputable section
noncomputable local instance localFinite64x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite64x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {N d e r J : ℕ} {H : K[X]}
  {ρ : Fin J → ℕ}

set_option maxHeartbeats 4000000 in
def axisTwoWithW (ρ : Fin J → ℕ) (r N d : ℕ) (H : K[X]) (R : Finset (MonicDegK K e))
    (w : K[X]→K[X]→K[X]→K[X]→ℂ) : ℂ :=
  axisTwoTrueRows N d H R (fun M D A B =>
    w M D A B * axisTwoWeight ρ r (sqPartK M) (sqfCoreK M) H A)

set_option maxHeartbeats 4000000 in
private theorem gb_axisTwo_nested_cs {ι : Type*} (S : Finset ι)
    (w : ι → ℂ) (b c : ι → ℝ) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hw : ∀ i ∈ S, ‖w i‖^2 ≤ b i*c i) :
    ‖∑ i ∈ S, w i‖^2 ≤ (∑ i ∈ S, b i)*(∑ i ∈ S, c i) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sum_sq_le_sum_mul_sum_of_sq_le_mul S hb hc hw)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem axisTwo_trueRows_nonneg (R : Finset (MonicDegK K e)) (w : K[X]→K[X]→K[X]→K[X]→ℝ)
    (hw : ∀ M D A B, 0 ≤ w M D A B) : 0 ≤ axisTwoTrueRows N d H R w := by
  unfold axisTwoTrueRows
  refine sum_nonneg fun M _ => sum_nonneg fun D _ => ?_
  split
  · exact sum_nonneg fun B _ => hw _ _ _ _
  · exact le_rfl

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_trueRows_mul_cs (R : Finset (MonicDegK K e))
    (f g : K[X]→K[X]→K[X]→K[X]→ℂ) :
    ‖axisTwoTrueRows N d H R (fun M D A B => f M D A B * g M D A B)‖^2 ≤
      axisTwoTrueRows N d H R (fun M D A B => ‖f M D A B‖^2) *
      axisTwoTrueRows N d H R (fun M D A B => ‖g M D A B‖^2) := by
  let W (w : K[X]→K[X]→K[X]→K[X]→ℂ) (M : MonicDegK K e) (D : MonicDegK K d) :=
    if IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H then
      ∑ B∈ axisTwoBRows M.val D.val H (N+1-e), w M.val D.val ((M.val*B.val+H)/ₘ D.val) B.val else 0
  let W' (w : K[X]→K[X]→K[X]→K[X]→ℂ) (M : MonicDegK K e) (D : MonicDegK K d) : ℝ :=
    if IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H then
      ∑ B∈ axisTwoBRows M.val D.val H (N+1-e), ‖w M.val D.val ((M.val*B.val+H)/ₘ D.val) B.val‖^2 else 0
  let w := fun M D A B => f M D A B * g M D A B
  have hp (w : K[X]→K[X]→K[X]→K[X]→ℂ) (M : MonicDegK K e) (D : MonicDegK K d) : 0 ≤ W' w M D := by
    unfold W'
    split
    · exact sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl
  change ‖∑ M∈ R, ∑ D, W w M D‖^2 ≤ (∑ M∈ R, ∑ D, W' f M D)*(∑ M∈ R,∑ D,W' g M D)
  refine gb_axisTwo_nested_cs R _ _ _ (fun M _ => sum_nonneg fun D _ => hp f M D)
    (fun M _ => sum_nonneg fun D _ => hp g M D) ?_
  intro M _
  refine gb_axisTwo_nested_cs univ _ _ _ (fun D _ => hp f M D) (fun D _ => hp g M D) ?_
  intro D _
  by_cases h : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · dsimp only [W,W']
    rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    refine gb_axisTwo_nested_cs _ _ _ _ (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) ?_
    intro B _
    simp only [w,norm_mul,mul_pow,le_rfl]
  · simp [W,W',h]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem gb_axisTwo_trueRows_sub (R : Finset (MonicDegK K e))
    (f g : K[X]→K[X]→K[X]→K[X]→ℂ) :
    axisTwoTrueRows N d H R f - axisTwoTrueRows N d H R g =
      axisTwoTrueRows N d H R (fun M D A B => f M D A B - g M D A B) := by
  unfold axisTwoTrueRows
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun M _ => ?_
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun D _ => ?_
  by_cases h : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,sum_sub_distrib]
  · simp [h]

set_option maxHeartbeats 4000000 in
theorem axisTwo_trueRows_w_square (hm : H.Monic) (hH : H.natDegree=N+1) (hde : d+e≤ N)
    (ρ : Fin J → ℕ) (r : ℕ) (R : Finset (MonicDegK K e)) :
    axisTwoTrueRows N d H R (fun M _ A _ =>
      ‖axisTwoWeight ρ r (sqPartK M) (sqfCoreK M) H A-1‖^2) =
      ∑ M∈ R,axisTwoWError ρ r (sqPartK M.val) (sqfCoreK M.val) H d (N-e-d) := by
  unfold axisTwoTrueRows
  refine sum_congr rfl fun M _ => ?_
  unfold axisTwoWError
  rw [← (sqPartK_props M.property.1).2.2.2,M.property.2,
    show e+(N-e-d)=N-d by omega,
    compactShortSide,sum_filter,sum_image Subtype.val_injective.injOn]
  refine sum_congr rfl fun D _ => ?_
  by_cases hC : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · rw [ite_eq_left hC,ite_eq_left hC]
    exact axisTwo_A_B_reindex hm hH D M hde (fun A _ =>
      ‖axisTwoWeight ρ r (sqPartK M.val) (sqfCoreK M.val) H A-1‖^2)
  · rw [ite_eq_right hC,ite_eq_right hC]

set_option maxHeartbeats 4000000 in
theorem axisTwo_insert_weight_bound (hm : H.Monic) (hH : H.natDegree=N+1) (hde : d+e≤ N)
    (R : Finset (MonicDegK K e)) (ρ : Fin J → ℕ) (r c : ℕ)
    (w : K[X]→K[X]→K[X]→K[X]→ℂ) {V : ℝ} (hV : 0 ≤ V)
    (hw : ∀ (D : MonicDegK K d) (A : MonicDegK K (N-d))
      (M : MonicDegK K e), M∈ axisTwoTrueModuli R H D.val A.val →
      ‖w M.val D.val A.val ((D.val*A.val+H)/ₘ M.val)‖^2 ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+H))^c)
    (hE : ∀ M ∈ R, axisTwoWError ρ r (sqPartK M.val) (sqfCoreK M.val) H d (N-e-d) ≤
      V*(qK K:ℝ)^(N-e)) :
    ‖(axisTwoWithW ρ r N d H R w - axisTwoTrueRows N d H R w) / (qK K:ℂ)^N‖^2 ≤
      ((N:ℝ)+2)^(2^((c+2)*2)-1)*(qK K:ℝ)*V := by
  let q : ℝ := qK K
  let g (M _D A _B : K[X]) := axisTwoWeight ρ r (sqPartK M) (sqfCoreK M) H A - 1
  have q0 : 0 < q := qK_cast_pos
  have hcs := axisTwo_trueRows_mul_cs (N:=N) (d:=d) (H:=H) R w g
  have hmom := axisTwo_trueRows_moment hm hH hde R c (fun M D A B => ‖w M D A B‖^2) hw
  have hw₀ : 0 ≤ ((N:ℝ)+2)^(2^((c+2)*2)-1)*q^(N+1) := by positivity
  have hE' : axisTwoTrueRows N d H R (fun M D A B => ‖g M D A B‖^2) ≤ V*q^N := by
    dsimp only [g]
    rw [axisTwo_trueRows_w_square hm hH hde]
    calc
      _ ≤ ∑ _M ∈ R, V*q^(N-e) := sum_le_sum hE
      _ = (R.card:ℝ)*(V*q^(N-e)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ q^e*(V*q^(N-e)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        change (R.card:ℝ) ≤ (qK K:ℝ)^e
        exact_mod_cast ((card_le_card (subset_univ R)).trans_eq (by rw [card_univ,card_monicDegK]))
      _ = V*q^N := by
        rw [mul_left_comm,←pow_add,show e+(N-e)=N by omega]
  have hI : axisTwoWithW ρ r N d H R w - axisTwoTrueRows N d H R w =
      axisTwoTrueRows N d H R (fun M D A B => w M D A B * g M D A B) := by
    unfold axisTwoWithW
    rw [gb_axisTwo_trueRows_sub]
    simp only [g,mul_sub,mul_one]
  rw [hI,norm_div,norm_pow,Complex.norm_natCast,div_pow]
  apply (div_le_iff₀ (by positivity : 0 < (q^N)^2)).mpr
  have ha := mul_le_mul hmom hE' (axisTwo_trueRows_nonneg R _ (fun _ _ _ _ => sq_nonneg _)) hw₀
  refine (hcs.trans ha).trans_eq ?_
  rw [pow_succ q N]
  ring

set_option maxHeartbeats 4000000 in
theorem axisTwo_insert_weight_power (hm : H.Monic) (hH : H.natDegree=N+1) (hde : d+e≤ N)
    (hn : 2 ≤ N) (R : Finset (MonicDegK K e)) (ρ : Fin J → ℕ) (r c B : ℕ)
    (w : K[X]→K[X]→K[X]→K[X]→ℂ) {C : ℝ} (hC : 0 ≤ C) (hN : (qK K:ℝ)*C ≤ N)
    (hw : ∀ (D : MonicDegK K d) (A : MonicDegK K (N-d))
      (M : MonicDegK K e), M∈ axisTwoTrueModuli R H D.val A.val →
      ‖w M.val D.val A.val ((D.val*A.val+H)/ₘ M.val)‖^2 ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+H))^c)
    (hE : ∀ M ∈ R, axisTwoWError ρ r (sqPartK M.val) (sqfCoreK M.val) H d (N-e-d) /
      ((qK K:ℝ)^(N-e)) ≤ C/(N:ℝ)^(2*(2^((c+2)*2)-1)+2*B+1)) :
    ‖(axisTwoWithW ρ r N d H R w - axisTwoTrueRows N d H R w) / (qK K:ℂ)^N‖ * (N:ℝ)^B ≤ 1 := by
  let E := 2^((c+2)*2)-1
  let q : ℝ := qK K
  let x := ‖(axisTwoWithW ρ r N d H R w - axisTwoTrueRows N d H R w) / (qK K:ℂ)^N‖
  have hn' : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hP : ((N:ℝ)+2)^E ≤ (N:ℝ)^(2*E) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hq : 0 < q := qK_cast_pos
  have hp : 0 < (N:ℝ) := by linarith
  have h := axisTwo_insert_weight_bound hm hH hde R ρ r c w
    (V:=C/(N:ℝ)^(2*E+2*B+1)) (by positivity) hw
    (fun M hM => (div_le_iff₀ (pow_pos hq _)).mp (hE M hM))
  change x*(N:ℝ)^B ≤ 1
  apply le_of_sq_le_sq _ zero_le_one
  calc
    (x*(N:ℝ)^B)^2 = x^2*(N:ℝ)^(2*B) := by rw [mul_pow,←pow_mul,Nat.mul_comm B 2]
    _ ≤ (((N:ℝ)+2)^E*q*(C/(N:ℝ)^(2*E+2*B+1)))*(N:ℝ)^(2*B) :=
      mul_le_mul_of_nonneg_right h (pow_nonneg hp.le _)
    _ ≤ ((N:ℝ)^(2*E)*q*(C/(N:ℝ)^(2*E+2*B+1)))*(N:ℝ)^(2*B) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP hq.le) (by positivity)) (by positivity)
    _ = q*C/(N:ℝ) := by rw [pow_add _ (2*E+2*B) 1,pow_add _ (2*E) (2*B),pow_one]; field_simp
    _ ≤ 1^2 := by rw [one_pow]; exact (div_le_one hp).mpr hN

end
end SuperPolyChar2.Part64

end Part64BrunAxisTwoInsert

-- Adapted for this bundle from SuperPolyChar2.Part64BrunAxisTwoCut. See entry for licenses and changes.
section Part64BrunAxisTwoCut
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part34 Part36b1b Part46f Part32a
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology BigOperators
noncomputable section
noncomputable local instance localFinite64x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite64x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {N d e J : ℕ} {H : K[X]}

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_trueRows_norm_le (R : Finset (MonicDegK K e))
    (w : K[X]→K[X]→K[X]→K[X]→ℂ) :
    ‖axisTwoTrueRows N d H R w‖ ≤ axisTwoTrueRows N d H R (fun M D A B => ‖w M D A B‖) := by
  unfold axisTwoTrueRows
  refine (norm_sum_le _ _).trans <| sum_le_sum fun M _ => ?_
  refine (norm_sum_le _ _).trans <| sum_le_sum fun D _ => ?_
  by_cases h : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · rw [ite_eq_left h,ite_eq_left h]
    exact norm_sum_le _ _
  · rw [ite_eq_right h,ite_eq_right h,norm_zero]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem gb_axisTwo_rows_scale (R : Finset (MonicDegK K e)) (c : ℝ)
    (w : K[X]→K[X]→K[X]→K[X]→ℝ) :
    axisTwoTrueRows N d H R w*c =
      axisTwoTrueRows N d H R (fun M D A B => w M D A B*c) := by
  unfold axisTwoTrueRows
  simp only [sum_mul]
  refine sum_congr rfl fun M _ => sum_congr rfl fun D _ => ?_
  by_cases h : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · rw [ite_eq_left h,ite_eq_left h,sum_mul]
  · simp [h]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem axisTwo_trueCoeff_bound (hm : H.Monic) (hH : H.natDegree=N+1) (hde : d+e≤ N)
    (R : Finset (MonicDegK K e)) (C : ℕ) (α β : K[X]→ℂ)
    (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ)
    (hα : ∀ B : MonicDegK K (N+1-e), ‖α B.val‖ ≤ compactDivisorMass B.val^C)
    (hβ : ∀ M : MonicDegK K e, ‖β M.val‖ ≤ compactDivisorMass M.val^C)
    (hL : ∀ D E, E∈ L D → E.Monic)
    (hγ : ∀ D E, E∈ L D → ‖γ D E‖ ≤ compactDivisorMass D^C * compactDivisorMass E^C)
    (D : MonicDegK K d) (A : MonicDegK K (N-d))
    (M : MonicDegK K e) (hM : M∈ axisTwoTrueModuli R H D.val A.val) :
    let F := D.val*A.val
    let G := F+H
    let B := G /ₘ M.val
    let T := compactDivisorMass F * compactDivisorMass G
    ‖axisTwoTrueCoeff H α β (compactAxisShortTag L γ) M.val D.val A.val B‖ ≤ T^(4*C+1) ∧
      ‖α B‖ ≤ T^C := by
  let τ := compactDivisorMass (K:=K)
  let F := D.val*A.val
  let G := F+H
  let B := G /ₘ M.val
  let T := τ F*τ G
  change ‖axisTwoTrueCoeff H α β (compactAxisShortTag L γ) M.val D.val A.val B‖ ≤ T^(4*C+1) ∧
    ‖α B‖ ≤ T^C
  have hF : IsMonicOfDegree F N := by
    refine ⟨?_,D.property.1.mul A.property.1⟩
    dsimp only [F]
    rw [D.property.1.natDegree_mul A.property.1,D.property.2,A.property.2]
    omega
  have hG := axisOne_shift_degree hF (show IsMonicOfDegree H (N+1) from ⟨hH,hm⟩)
  have hdv : M.val∣G := by
    rw [axisTwoTrueModuli,mem_filter] at hM
    exact hM.2.2
  obtain ⟨hb,hB,_⟩ := compactBrun_quotient hG.monic M.property.1 hdv
  have hBdeg : B.natDegree=N+1-e := by
    change (G /ₘ M.val).natDegree=N+1-e
    rw [natDegree_divByMonic _ M.property.1]
    have hgdeg : G.natDegree=N+1 := hG.natDegree_eq
    rw [hgdeg,M.property.2]
  have hTF : τ F ≤ T := le_mul_of_one_le_right (compactDivisorMass_nonneg _) (compactDivisorMass_one_le hG.ne_zero)
  have hTG : τ G ≤ T := le_mul_of_one_le_left (compactDivisorMass_nonneg _) (compactDivisorMass_one_le hF.ne_zero)
  have hT : 0 ≤ T := (compactDivisorMass_nonneg _).trans hTF
  have hl (X : K[X]) (hX : X∣F) : τ X ≤ T := (compactDivisorMass_mono hX hF.ne_zero).trans hTF
  have hr (X : K[X]) (hX : X∣G) : τ X ≤ T := (compactDivisorMass_mono hX hG.ne_zero).trans hTG
  have hα' : ‖α B‖ ≤ T^C := (hα ⟨B,hb,hBdeg⟩).trans
    (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (hr _ ⟨M.val,by rw [mul_comm]; exact hB.symm⟩) _)
  have hβ' : ‖β M.val‖ ≤ T^C := (hβ M).trans
    (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (hr _ hdv) _)
  let S := (L D.val).filter (fun E => E∣A.val)
  have hS : S ⊆ monicDivisorsK A.val := by
    intro E hE
    exact (mem_monicDivisorsK A.property.1.ne_zero).mpr
      ⟨hL D.val E (mem_filter.mp hE).1,(mem_filter.mp hE).2⟩
  have hlabel (E : K[X]) (hE : E∈ S) : τ E ≤ T :=
    hl E ((mem_filter.mp hE).2.trans (dvd_mul_left A.val D.val))
  have htag : ‖compactAxisShortTag L γ D.val A.val‖ ≤ T^(2*C+1) := by
    refine (norm_sum_le _ _).trans ?_
    refine (compact_axis_short_tag_norm (M:=D.val) S γ (hl D.val (dvd_mul_right ..))
      hlabel (fun E hE => hγ D.val E (mem_filter.mp hE).1)).trans ?_
    have he : (S.card:ℝ) ≤ τ A.val := by
      unfold τ compactDivisorMass
      exact_mod_cast (card_le_card hS)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (he.trans (hl A.val (dvd_mul_left ..))) (pow_nonneg hT _)
  refine ⟨?_,hα'⟩
  unfold axisTwoTrueCoeff
  split
  · have hμ : ‖(muK A.val:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast abs_muK_le_one A.val
    simp only [norm_mul]
    have hβμ := (mul_le_mul_of_nonneg_left hμ (norm_nonneg (β M.val))).trans (by simpa only [mul_one] using hβ')
    have hβμG := mul_le_mul hβμ htag (norm_nonneg _) (pow_nonneg hT _)
    exact (mul_le_mul hα' hβμG (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)) (pow_nonneg hT _)).trans_eq (by
        rw [←pow_add,←pow_add]
        congr 1
        omega)
  · exact (norm_zero.trans_le (pow_nonneg hT _))

set_option maxHeartbeats 4000000 in
def axisTwoClipPower (B C : ℕ) : ℕ :=
  2*(2^((5*C+3)*2)-1)+B+2

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem gb_axisTwo_rows_sub (R : Finset (MonicDegK K e))
    (f g : K[X]→K[X]→K[X]→K[X]→ℂ) :
    axisTwoTrueRows N d H R f - axisTwoTrueRows N d H R g =
      axisTwoTrueRows N d H R (fun M D A B => f M D A B - g M D A B) := by
  unfold axisTwoTrueRows
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun M _ => ?_
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun D _ => ?_
  by_cases h : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,sum_sub_distrib]
  · simp [h]

set_option maxHeartbeats 4000000 in
theorem axisTwo_clip_error (hm : H.Monic) (hH : H.natDegree=N+1) (hde : d+e≤ N)
    (hn : 2 ≤ N) (hq : qK K ≤ N) (R : Finset (MonicDegK K e)) (C B : ℕ)
    (α β : K[X]→ℂ) (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ)
    (hα : ∀ B : MonicDegK K (N+1-e), ‖α B.val‖ ≤ compactDivisorMass B.val^C)
    (hβ : ∀ M : MonicDegK K e, ‖β M.val‖ ≤ compactDivisorMass M.val^C)
    (hL : ∀ D E, E∈ L D → E.Monic)
    (hγ : ∀ D E, E∈ L D → ‖γ D E‖ ≤ compactDivisorMass D^C * compactDivisorMass E^C) :
    ‖(axisTwoTrueRows N d H R (axisTwoTrueCoeff H α β (compactAxisShortTag L γ)) -
      axisTwoTrueRows N d H R
        (axisTwoTrueCoeff H (compactAxisAlphaClip N (axisTwoClipPower B C) α) β
          (compactAxisShortTag L γ))) / (qK K:ℂ)^N‖ * (N:ℝ)^B ≤ 1 := by
  let p := axisTwoClipPower B C
  let tag := compactAxisShortTag L γ
  let f := fun M D A B =>
    axisTwoTrueCoeff H α β tag M D A B - axisTwoTrueCoeff H (compactAxisAlphaClip N p α) β tag M D A B
  have hpoint (D : MonicDegK K d) (A : MonicDegK K (N-d))
      (M : MonicDegK K e) (hM : M∈ axisTwoTrueModuli R H D.val A.val) :
      ‖f M.val D.val A.val ((D.val*A.val+H)/ₘ M.val)‖*(N:ℝ)^p ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+H))^(5*C+1) := by
    let BB := (D.val*A.val+H)/ₘ M.val
    let T := compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+H)
    have ht : 0 ≤ T := mul_nonneg (compactDivisorMass_nonneg _) (compactDivisorMass_nonneg _)
    obtain ⟨hA,hB⟩ := axisTwo_trueCoeff_bound hm hH hde R C α β L γ hα hβ hL hγ D A M hM
    change ‖axisTwoTrueCoeff H α β tag M.val D.val A.val BB‖ ≤ T^(4*C+1) at hA
    change ‖α BB‖ ≤ T^C at hB
    change ‖f M.val D.val A.val BB‖*(N:ℝ)^p ≤ T^(5*C+1)
    by_cases hc : (N:ℝ)^p < ‖α BB‖
    · have hclip : axisTwoTrueCoeff H (compactAxisAlphaClip N p α) β tag M.val D.val A.val BB = 0 := by
        simp [axisTwoTrueCoeff,compactAxisAlphaClip,hc]
      dsimp only [f]
      rw [hclip,sub_zero]
      exact (mul_le_mul hA (hc.le.trans hB) (by positivity) (pow_nonneg ht _)).trans_eq (by
        rw [←pow_add]
        congr 1
        omega)
    · have hclip : axisTwoTrueCoeff H (compactAxisAlphaClip N p α) β tag M.val D.val A.val BB =
          axisTwoTrueCoeff H α β tag M.val D.val A.val BB := by
        simp only [axisTwoTrueCoeff,compactAxisAlphaClip,ite_eq_right hc]
      dsimp only [f]
      rw [hclip,sub_self,norm_zero,zero_mul]
      exact pow_nonneg ht _
  have hh := axisTwo_trueRows_moment hm hH hde R (5*C+1)
    (fun M D A B => ‖f M D A B‖*(N:ℝ)^p) hpoint
  let q : ℝ := qK K
  let E := 2^((5*C+3)*2)-1
  have hp : p=2*E+B+2 := rfl
  have hq0 : 0 < q := qK_cast_pos
  have hqN : q ≤ N := by dsimp only [q]; exact_mod_cast hq
  have hn' : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0:ℝ) < N := by linarith
  have hP : ((N:ℝ)+2)^E ≤ (N:ℝ)^(2*E) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  change axisTwoTrueRows N d H R (fun M D A B => ‖f M D A B‖*(N:ℝ)^p) ≤
    ((N:ℝ)+2)^E*q^(N+1) at hh
  rw [←gb_axisTwo_rows_scale] at hh
  rw [gb_axisTwo_rows_sub R]
  change ‖axisTwoTrueRows N d H R f/(qK K:ℂ)^N‖*(N:ℝ)^B ≤ 1
  rw [norm_div,norm_pow,Complex.norm_natCast,div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos hq0 _)).mpr
  rw [one_mul]
  apply le_of_mul_le_mul_right _ (pow_pos hn0 (2*E+2))
  calc
    _ = ‖axisTwoTrueRows N d H R f‖*(N:ℝ)^p := by
      rw [mul_assoc,←pow_add,hp,show B+(2*E+2)=2*E+B+2 by omega]
    _ ≤ axisTwoTrueRows N d H R (fun M D A B => ‖f M D A B‖)*(N:ℝ)^p :=
      mul_le_mul_of_nonneg_right (axisTwo_trueRows_norm_le R f) (by positivity)
    _ ≤ ((N:ℝ)+2)^E*q^(N+1) := hh
    _ ≤ (N:ℝ)^(2*E)*q^(N+1) := mul_le_mul_of_nonneg_right hP (by positivity)
    _ ≤ q^N*(N:ℝ)^(2*E+2) := by
      have ht : q ≤ (N:ℝ)^2 := hqN.trans (by nlinarith)
      calc
        _ = ((N:ℝ)^(2*E)*q^N)*q := by rw [pow_succ q N,mul_assoc]
        _ ≤ ((N:ℝ)^(2*E)*q^N)*(N:ℝ)^2 := mul_le_mul_of_nonneg_left ht (by positivity)
        _ = _ := by rw [pow_add (N:ℝ) (2*E) 2]; ring

set_option maxHeartbeats 4000000 in
def axisTwoSquareModes (N d e : ℕ) : Finset ℕ :=
  (range ((Nat.clog 2 N)^2+1)).filter fun b => 2*b+(d+1) ≤ e

set_option maxHeartbeats 4000000 in
theorem axisTwo_square_mode_fit {b : ℕ} (hb : b ∈ axisTwoSquareModes N d e) : 2*b+d+1 ≤ e := by
  have hh := (mem_filter.mp hb).2
  omega

set_option maxHeartbeats 4000000 in
private theorem gb_axisTwo_rows_card (hm : H.Monic) (hH : H.natDegree=N+1) (hde : d+e≤ N)
    (R : Finset (MonicDegK K e)) :
    axisTwoTrueRows N d H R (fun _ _ _ _ => (1:ℝ)) ≤ (R.card:ℝ)*(qK K:ℝ)^(N-e) := by

  unfold axisTwoTrueRows
  calc
    _ ≤ ∑ M∈ R, ∑ _D : MonicDegK K d,(qK K:ℝ)^(N-e-d) := by
      refine sum_le_sum fun M _ => sum_le_sum fun D _ => ?_
      by_cases hc : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
      · rw [ite_eq_left hc,axisTwo_A_B_reindex hm hH D M hde (fun _ _ => (1:ℝ))]
        have hcount := Part33a.card_monicDegK_ap_dvd (N:=N-d) (Q:=D.val) (D:=M.val) (C:=H)
          M.property.1 hc.1.symm (by rw [M.property.2];omega)
        change (axisTwoARows M.val D.val H (N-d)).card = _ at hcount
        rw [sum_const,nsmul_eq_mul,mul_one,hcount,M.property.2,Nat.cast_pow]
        rw [show N-d-e=N-e-d by omega]
      · rw [ite_eq_right hc]
        positivity
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,card_univ,card_monicDegK,Nat.cast_pow,←pow_add]
      rw [show d+(N-e-d)=N-e by omega]

set_option maxHeartbeats 4000000 in
theorem axisTwo_square_error (hm : H.Monic) (hH : H.natDegree=N+1) (hde : d+e≤ N)
    (hn : 2 ≤ N) (hq : qK K ≤ N)
    (hgap : 3*(Nat.clog 2 N)^2+d≤ e) (c B : ℕ)
    (hlarge : 2^(2*(2*(2^((c+2)*2)-1)+2*B+2)+1) ≤ N)
    (w : K[X]→K[X]→K[X]→K[X]→ℂ)
    (hw : ∀ (D : MonicDegK K d) (A : MonicDegK K (N-d))
      (M : MonicDegK K e), M∈ axisTwoTrueModuli (univ : Finset (MonicDegK K e)) H D.val A.val →
      ‖w M.val D.val A.val ((D.val*A.val+H)/ₘ M.val)‖^2 ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+H))^c) :
    ‖(axisTwoTrueRows N d H (univ : Finset (MonicDegK K e)) w -
      axisTwoTrueRows N d H (compactAxisKept K e (axisTwoSquareModes N d e)) w) /
      (qK K:ℂ)^N‖*(N:ℝ)^B ≤ 1 := by
  let u := Nat.clog 2 N
  let R := compactAxisBadSquare K e (u^2)
  let E := 2^((c+2)*2)-1
  let q : ℝ := qK K
  let S := axisTwoSquareModes N d e
  let Q := (univ : Finset (MonicDegK K e))
  let G (M : MonicDegK K e) :=
    ∑ D : MonicDegK K d, if IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H then
      ∑ B∈ axisTwoBRows M.val D.val H (N+1-e),w M.val D.val ((M.val*B.val+H)/ₘ D.val) B.val
      else 0
  have hu : 1 ≤ u := Nat.clog_pos (by decide) hn
  have ht : 2*u^2+(d+1) ≤ e := by
    have hu2 : 1 ≤ u^2 := one_le_pow₀ hu
    change 3*u^2+d ≤ e at hgap
    omega
  have hcut : compactAxisKept K e S = Q \ R := compact_axis_kept_eq K ht
  have hsub := sum_sdiff (f:=G) (subset_univ R)
  have hDiff : axisTwoTrueRows N d H Q w -
      axisTwoTrueRows N d H (compactAxisKept K e S) w = axisTwoTrueRows N d H R w := by
    unfold axisTwoTrueRows
    rw [hcut]
    change (∑ M∈ Q,G M) - (∑ M∈ Q \ R,G M) = _
    rw [←hsub,add_sub_cancel_left]
  have hA := axisTwo_trueRows_moment hm hH hde R c (fun M D A B => ‖w M D A B‖^2)
    (fun D A M hm => hw D A M (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2⟩))
  have hCS := axisTwo_trueRows_mul_cs (N:=N) (d:=d) (H:=H) R w (fun _ _ _ _ => 1)
  simp only [mul_one,norm_one,one_pow] at hCS
  have q0 : 0 < q := qK_cast_pos
  have hvc := gb_axisTwo_rows_card hm hH hde R
  have hcard : (R.card:ℝ) ≤ ((e:ℝ)+1)*q^e/q^(u^2) := by
    apply (le_div_iff₀ (pow_pos q0 _)).mpr
    dsimp only [q]
    exact_mod_cast compact_axis_bad_square_card K e (u^2)
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hn
  have N0 : 0 < (N:ℝ) := by linarith
  have hC : (R.card:ℝ)*q^(N-e) ≤ ((e:ℝ)+1)*q^N/q^(u^2) := by
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    rw [div_mul_eq_mul_div, mul_assoc,←pow_add,show e+(N-e)=N by omega]
  have hCS' : ‖axisTwoTrueRows N d H R w‖^2 ≤
      (((N:ℝ)+2)^E*q^(N+1))*(((e:ℝ)+1)*q^N/q^(u^2)) := by
    refine hCS.trans (mul_le_mul hA (hvc.trans hC) ?_ (by positivity))
    unfold axisTwoTrueRows
    refine sum_nonneg fun M _ => sum_nonneg fun D _ => ?_
    split
    · exact sum_nonneg fun _ _ => zero_le_one
    · exact le_rfl
  have hsc : ((N:ℝ)+1)^(2*E+2*B+2) ≤ q^(u^2) := by
    change _ ≤ (qK K:ℝ)^(u^2)
    exact_mod_cast compact_axis_clog_square_absorb (two_le_qK (K:=K)) hlarge
  have he' : (e:ℝ)+1 ≤ (N:ℝ)+1 := by exact_mod_cast (show e+1≤ N+1 by omega)
  have hq' : q ≤ (N:ℝ)+1 := by dsimp only [q]; exact_mod_cast hq.trans (Nat.le_succ N)
  have hp2 : ((N:ℝ)+2)^E ≤ ((N:ℝ)+1)^(2*E) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hpB : (N:ℝ)^(2*B) ≤ ((N:ℝ)+1)^(2*B) := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [hDiff,norm_div,norm_pow,Complex.norm_natCast,div_mul_eq_mul_div]
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow,div_pow,mul_pow,←pow_mul, Nat.mul_comm B 2,div_le_one (by positivity : 0 < (q^N)^2)]
  calc
    _ ≤ (((N:ℝ)+2)^E*q^(N+1))*(((e:ℝ)+1)*q^N/q^(u^2))*(N:ℝ)^(2*B) :=
      mul_le_mul_of_nonneg_right hCS' (by positivity)
    _ = (q^N)^2 * ((((N:ℝ)+2)^E*q)*((e:ℝ)+1)*(N:ℝ)^(2*B)/q^(u^2)) := by
      rw [pow_succ q N]
      ring
    _ ≤ (q^N)^2*1 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply (div_le_one (pow_pos q0 _)).mpr
      apply le_trans _ hsc
      rw [show 2*E+2*B+2=2*E+1+1+2*B by omega]
      simp only [pow_add,pow_one]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul hp2 hq' q0.le (by positivity)) he' (by positivity) (by positivity))
        hpB (by positivity) (by positivity)
    _ = _ := mul_one _

end
end SuperPolyChar2.Part64

end Part64BrunAxisTwoCut

-- Adapted for this bundle from SuperPolyChar2.Part64BrunAxisTwoSigned. See entry for licenses and changes.
section Part64BrunAxisTwoSigned
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part34 Part36b1b Part46f Part32a
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology BigOperators
noncomputable section
noncomputable local instance localFinite64x6 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite64x7 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {N d e r J : ℕ} {H : K[X]}

set_option maxHeartbeats 4000000 in
private theorem gb_axisTwo_ite_sum {ι : Type*} (S : Finset ι) (p : Prop)
    [Decidable p] (f : ι→ℂ) :
    (if p then ∑ x∈ S,f x else 0) = ∑ x∈ S, if p then f x else 0 := by
  by_cases hp : p <;> simp [hp]

set_option maxHeartbeats 4000000 in
theorem axisTwo_withW_eq_signed (ρ : Fin J → ℕ) (S : Finset ℕ) (r : ℕ)
    (hde : d+e≤ N) (hS : ∀ b∈ S,2*b≤ e) (α β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) :
    axisTwoWithW ρ r N d H (compactAxisKept K e S) (axisTwoTrueCoeff H α β tag) /
      (qK K:ℂ)^N =
      axisTwoSignedW ρ S d e (N-e-d) r α β tag H := by
  let a := N-e-d
  let f (s Q : K[X]) : ℂ :=
    let M := s^2*Q
    ∑ D : MonicDegK K d,
      if IsCoprime M D.val ∧ IsCoprime (M*D.val) H then
        ∑ B∈ axisTwoBRows M D.val H (N+1-e),
          let A := (M*B.val+H)/ₘ D.val
          axisTwoTrueCoeff H α β tag M D.val A B.val * axisTwoWeight ρ r s Q H A
      else 0
  have hs : axisTwoWithW ρ r N d H (compactAxisKept K e S) (axisTwoTrueCoeff H α β tag) =
      ∑ M∈ compactAxisKept K e S, f (sqPartK M.val) (sqfCoreK M.val) := by
    unfold axisTwoWithW axisTwoTrueRows
    refine sum_congr rfl fun M _ => ?_
    dsimp only [f]
    rw [← (sqPartK_props M.property.1).2.2.2]
  rw [hs,compact_axis_square_sum S hS f,axisTwoSignedW,show e+d+a=N by dsimp only [a]; omega]
  apply congrArg (fun x => x/(qK K:ℂ)^N)
  refine sum_congr rfl fun b _ => sum_congr rfl fun s _ => ?_
  simp only [sum_filter]
  simp_rw [f,gb_axisTwo_ite_sum (univ : Finset (MonicDegK K d))]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  have hrow (Q : MonicDegK K (e-2*b)) :
      (if Squarefree Q.val then
        if IsCoprime (s.val^2*Q.val) D.val ∧ IsCoprime (s.val^2*Q.val*D.val) H then
          ∑ B∈ axisTwoBRows (s.val^2*Q.val) D.val H (N+1-e),
            axisTwoTrueCoeff H α β tag (s.val^2*Q.val) D.val ((s.val^2*Q.val*B.val+H)/ₘ D.val) B.val *
              axisTwoWeight ρ r s.val Q.val H ((s.val^2*Q.val*B.val+H)/ₘ D.val)
        else 0 else 0) =
      ∑ Z : degreeLT K a, axisTwoSignedRow ρ r α β tag s.val Q.val H D.val a Z.val := by
    by_cases hQ : Squarefree Q.val
    · by_cases hg : IsCoprime (s.val^2*Q.val) D.val ∧ IsCoprime (s.val^2*Q.val*D.val) H
      · rw [ite_eq_left hQ,ite_eq_left hg]
        let W (B : K[X]) : ℂ :=
          let A := (s.val^2*Q.val*B+H)/ₘ D.val
          axisTwoTrueCoeff H α β tag (s.val^2*Q.val) D.val A B * axisTwoWeight ρ r s.val Q.val H A
        change (∑ B∈ axisTwoBRows (s.val^2*Q.val) D.val H (N+1-e), W B.val) = _
        rw [axisTwo_trueB_box_sum (H:=H) ((s.property.1.pow 2).mul Q.property.1) D hg.1 hde W]
        refine sum_congr rfl fun Z _ => ?_
        have hT := axisTwo_trace_mul_square s.property.1 Q.property.1
        have hb : axisTwoB D.val (axisTwoBStar (s.val^2*Q.val) H D.val) (N-e-d)
            ((s.val^2*Q.val).nextCoeff+H.nextCoeff+D.val.nextCoeff+1) Z.val =
            axisTwoBReal s.val Q.val H D.val a Z.val := by
          rw [axisTwoBReal,hT]
        rw [hb]
        unfold axisTwoSignedRow
        rw [ite_eq_left (show Squarefree Q.val ∧ IsCoprime (s.val^2*Q.val) D.val ∧
          IsCoprime (s.val^2*Q.val*D.val) H from ⟨hQ,hg⟩)]
        unfold W axisTwoTrueCoeff
        by_cases ge : IsCoprime (axisTwoBReal s.val Q.val H D.val a Z.val) H
        · simp only [ite_eq_left ge]
          unfold axisTwoAReal
          ring
        · simp only [ite_eq_right ge,zero_mul]
      · rw [ite_eq_left hQ,ite_eq_right hg]
        symm
        apply sum_eq_zero
        intro Z _
        exact ite_eq_right (fun h => hg h.2)
    · rw [ite_eq_right hQ]
      symm
      apply sum_eq_zero
      intro Z _
      exact ite_eq_right (fun h => hQ h.1)
  simp_rw [hrow]
  rw [sum_comm]

end
end SuperPolyChar2.Part64

end Part64BrunAxisTwoSigned

-- Adapted for this bundle from SuperPolyChar2.Part64BrunAxisTwoPreprocessed. See entry for licenses and changes.
section Part64BrunAxisTwoPreprocessed
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part34 Part36b1b Part46f Part32a
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology BigOperators
noncomputable section
noncomputable local instance localFinite64x8 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite64x9 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {N d e r J : ℕ} {H : K[X]}

set_option maxHeartbeats 4000000 in
def axisTwoPreprocessExp (C : ℕ) := 2^((2*(4*C+1)+2)*2)-1

set_option maxHeartbeats 4000000 in
private theorem gb_axisTwo_canonical_W_zero_of_nonunit (ρ : Fin J→ℕ) (r d a : ℕ)
    {M : K[X]} (hM : M.Monic) (hn : ¬ IsCoprime M H) :
    axisTwoWError ρ r (sqPartK M) (sqfCoreK M) H d a = 0 := by
  unfold axisTwoWError
  rw [←(sqPartK_props hM).2.2.2]
  have he : compactShortSide M H d = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro D hd
    exact hn (compactShortSide_mem.mp hd).2.2.of_mul_left_left
  rw [he,sum_empty]

set_option maxHeartbeats 4000000 in
theorem axisTwo_source_preprocessed
    (hm : H.Monic) (hH : H.natDegree=N+1) (hde : d+e≤ N)
    (hn : 2 ≤ N) (hq : qK K ≤ N) (hgap : 3*(Nat.clog 2 N)^2+d≤ e)
    (ρ : Fin J→ℕ) (r C B : ℕ) {Cw : ℝ} (hCw : 0≤ Cw) (hNw : (qK K:ℝ)*Cw≤ N)
    (hLarge : 2^(2*(2*axisTwoPreprocessExp C+2*B+2)+1) ≤ N)
    (α β : K[X]→ℂ) (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ)
    (hα : ∀ B : MonicDegK K (N+1-e), ‖α B.val‖ ≤ compactDivisorMass B.val^C)
    (hβ : ∀ M : MonicDegK K e, ‖β M.val‖ ≤ compactDivisorMass M.val^C)
    (hL : ∀ D E, E∈ L D → E.Monic)
    (hγ : ∀ D E, E∈ L D → ‖γ D E‖ ≤ compactDivisorMass D^C * compactDivisorMass E^C)
    (hW : ∀ M ∈ compactAxisKept K e (axisTwoSquareModes N d e),
      IsCoprime M.val H →
      axisTwoWError ρ r (sqPartK M.val) (sqfCoreK M.val) H d (N-e-d) /
        ((qK K:ℝ)^(N-e)) ≤ Cw/(N:ℝ)^(2*axisTwoPreprocessExp C+2*B+1)) :
    ‖axisTwoSourceSum (N+1) H d e α β (compactAxisShortTag L γ) / (qK K:ℂ)^N -
      axisTwoSignedW ρ (axisTwoSquareModes N d e) d e (N-e-d) r
        (compactAxisAlphaClip N (axisTwoClipPower B C) α) β (compactAxisShortTag L γ) H‖ *
      (N:ℝ)^B ≤ 3 := by
  let S := axisTwoSquareModes N d e
  let R := compactAxisKept K e S
  let p := axisTwoClipPower B C
  let a := N-e-d
  let α' := compactAxisAlphaClip N p α
  let tag := compactAxisShortTag L γ
  let w := axisTwoTrueCoeff H α β tag
  let w' := axisTwoTrueCoeff H α' β tag
  let c := 2*(4*C+1)
  let Q := (qK K:ℂ)^N
  let X := axisTwoTrueRows N d H (univ:Finset (MonicDegK K e)) w
  let Y := axisTwoTrueRows N d H R w
  let Z := axisTwoTrueRows N d H R w'
  let W := axisTwoWithW ρ r N d H R w'
  have hbound {R' : Finset (MonicDegK K e)} {f : K[X]→ℂ}
      (hf : ∀ B : MonicDegK K (N+1-e), ‖f B.val‖≤ compactDivisorMass B.val^C)
      (D : MonicDegK K d) (A : MonicDegK K (N-d))
      (M : MonicDegK K e) (hM : M∈ axisTwoTrueModuli R' H D.val A.val) :
      ‖axisTwoTrueCoeff H f β tag M.val D.val A.val ((D.val*A.val+H)/ₘ M.val)‖^2 ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+H))^c := by
    have h := (axisTwo_trueCoeff_bound hm hH hde R' C f β L γ hf hβ hL hγ D A M hM).1
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by rw [←pow_mul,Nat.mul_comm (4*C+1) 2])
  have hXY : ‖(X-Y)/Q‖*(N:ℝ)^B ≤ 1 :=
    axisTwo_square_error hm hH hde hn hq hgap c B hLarge w (hbound hα)
  have hYZ : ‖(Y-Z)/Q‖*(N:ℝ)^B ≤ 1 :=
    axisTwo_clip_error hm hH hde hn hq R C B α β L γ hα hβ hL hγ
  have hα' (B : MonicDegK K (N+1-e)) : ‖α' B.val‖ ≤ compactDivisorMass B.val^C :=
    (compact_axis_clip_norm N p α B.val).1.trans (hα B)
  have hWZ : ‖(W-Z)/Q‖*(N:ℝ)^B ≤ 1 := by
    refine axisTwo_insert_weight_power hm hH hde hn R ρ r c B w' hCw hNw (hbound hα') ?_
    intro M hM
    by_cases hc : IsCoprime M.val H
    · exact hW M hM hc
    · rw [gb_axisTwo_canonical_W_zero_of_nonunit ρ r d (N-e-d) M.property.1 hc,zero_div]
      positivity
  have hS' (b : ℕ) (hb : b∈ S) : 2*b≤ e := by
    have hh := axisTwo_square_mode_fit hb
    omega
  have hW' : W/Q=axisTwoSignedW ρ S d e a r α' β tag H :=
    axisTwo_withW_eq_signed ρ S r hde hS' α' β tag
  rw [←axisTwoTrueRows_eq_source,←hW']
  change ‖X/Q-W/Q‖*(N:ℝ)^B ≤ 3
  have he : X/Q-W/Q = ((X-Y)/Q+(Y-Z)/Q)-(W-Z)/Q := by ring
  rw [he]
  have hnorm := (norm_sub_le ((X-Y)/Q+(Y-Z)/Q) ((W-Z)/Q)).trans
    (add_le_add (norm_add_le ((X-Y)/Q) ((Y-Z)/Q)) (le_refl ‖(W-Z)/Q‖))
  refine (mul_le_mul_of_nonneg_right hnorm (by positivity : 0≤(N:ℝ)^B)).trans ?_
  rw [add_mul,add_mul]
  exact (add_le_add (add_le_add hXY hYZ) hWZ).trans (by norm_num)

end
end SuperPolyChar2.Part64

end Part64BrunAxisTwoPreprocessed

-- Adapted for this bundle from SuperPolyChar2.Part64LowBudget. See entry for licenses and changes.
section Part64LowBudget
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part63
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 4000000 in
def goldbachLowSquareCut (n : ℕ) : ℕ := (Nat.clog 2 n)^2

set_option maxHeartbeats 4000000 in
def goldbachLowAxisDegree (n i j : ℕ) : ℕ :=
  let b := goldbachLowSquareCut n
  if (n-1-i-j+b) % 2=1 then b else b+1

set_option maxHeartbeats 4000000 in
theorem goldbach_low_axis_parity (n i j : ℕ) :
    (n-1-i-j+goldbachLowAxisDegree n i j) % 2=1 ∧
      goldbachLowSquareCut n ≤ goldbachLowAxisDegree n i j ∧
      goldbachLowAxisDegree n i j ≤ goldbachLowSquareCut n+1 := by
  unfold goldbachLowAxisDegree
  dsimp only
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem goldbach_low_geometry {n i j r : ℕ} (hn : 20000≤ n) (hi : 100*i≤11*n)
    (hj : 100*j≤11*n) (hr : 7≤ r) (hrn : 500*r≤ n)
    (hParity : (n-1-i-j+r) % 2=1) :
    let a := n-1-i-j
    let k := (a+r)/2
    let m := (a+1-r)/2
    let H := n/1000
    let u := H/3
    let ρ₀ := 12*n/100
    let ρ₁ := 13*n/100
    a+i+j=n-1 ∧ n/1000≤ a ∧ 1≤ k ∧ 1≤ H ∧ r≤ a ∧
      r+2*m=a+1 ∧ r+a=2*k+1 ∧
      i+r+6*H+3≤ρ₁ ∧ j+r+6*H+3≤ρ₀ ∧
      2*ρ₀+5*H+3 ≤ m ∧ ρ₁+6*H+3 ≤ m ∧ ρ₀+ρ₁ ≤ m ∧
      ρ₀<ρ₁ ∧ ρ₁≤ n ∧ n/3≤ k ∧ 7≤ρ₀ ∧ n/10≤ρ₀ ∧
      3*u≤ k ∧ 3*u≤ H ∧ i+2*u≤ k ∧ j+2*u≤ k ∧
      n/5000≤ u-n/12000 := by
  dsimp only
  repeat' apply And.intro
  all_goals omega

set_option maxHeartbeats 4000000 in
theorem goldbach_low_geometry_spare {n i j r : ℕ} (hn : 20000≤ n)
    (hi : 100*i≤11*n) (hj : 100*j≤11*n) (hr : 7≤ r) (hrn : 500*r≤ n)
    (hParity : (n-1-i-j+r) % 2=1) :
    let a := n-1-i-j
    let k := (a+r)/2
    let m := (a+1-r)/2
    let H := n/1000
    let ρ₀ := 12*n/100
    k≤ n ∧ n/3 ≤ m ∧ 2*ρ₀+5*H+4 ≤ m ∧ 39*n/100≤ k ∧
      (k+i)/2+14*n/100≤ k ∧ (k+j)/2+14*n/100≤ k := by
  dsimp only
  repeat' apply And.intro
  all_goals omega

variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
theorem goldbach_low_even_square_margin {n k d : ℕ} {F P : K[X]}
    (hF : F≠0) (hd : F.natDegree≤ k+d) (hP : P.Monic) (hdiv : P^2∣F)
    (hRoom : (k+d)/2+14*n/100≤ k) :
    P.natDegree+14*n/100≤ k := by
  have hp := natDegree_le_of_dvd hdiv hF
  rw [hP.natDegree_pow] at hp
  omega

variable [Fintype K] [CharP K 2]

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem goldbach_low_total_axis_degree {D M H : K[X]} {n i j r : ℕ}
    (hi : D.natDegree=i) (hj : M.natDegree=j) (hH : H.natDegree=n)
    (hij : i+j≤ n) (hr : 16*n≤ qK K^r) :
    8*(D*M*H).natDegree ≤ qK K^r := by
  have hD := natDegree_mul_le (p:=D) (q:=M)
  have h := natDegree_mul_le (p:=D*M) (q:=H)
  rw [hi,hj] at hD
  rw [hH] at h
  omega

set_option maxHeartbeats 4000000 in
theorem goldbach_low_parameters_eventually (P : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      20000≤ n ∧ 12000*goldbachLowSquareCut n≤ n ∧
      (n+1)^P≤ qK K^(goldbachLowSquareCut n) ∧
      ∀ i j : ℕ,
        let r := goldbachLowAxisDegree n i j
        7≤ r ∧ 500*r≤ n ∧ (n-1-i-j+r) % 2=1 ∧
          16*n≤ qK K^r ∧ (n+1)^P≤ qK K^r := by
  let P₀ := max 2 P
  have hClog := (compactBrun_clog_div 2).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/24000))
  filter_upwards [eventually_ge_atTop (20000:ℕ),eventually_ge_atTop (2^(2*P₀+1):ℕ),
    compactBrun_clog_atTop.eventually (eventually_ge_atTop (3:ℕ)),hClog]
    with n hn hHuge hCl ht
  let b := goldbachLowSquareCut n
  have hnb : 24000*b≤ n := by
    clear * - n b ht hn
    have ht' := (div_lt_iff₀ (by positivity : (0:ℝ)< n)).mp ht
    have hReal : 24000*(Nat.clog 2 n:ℝ)^2≤(n:ℝ) := by linarith
    unfold b goldbachLowSquareCut
    exact_mod_cast hReal
  have hb : 9≤ b := by
    unfold b goldbachLowSquareCut
    exact Nat.pow_le_pow_left hCl 2
  have hp : (n+1)^P₀≤ qK K^b :=
    compact_axis_clog_square_absorb (two_le_qK (K:=K)) hHuge
  have hP : (n+1)^P≤ qK K^b :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)).trans hp
  have hl : 16*n≤(n+1)^P₀ := by
    have hs : 16≤ n+1 := by omega
    have hnn : 16*n≤(n+1)^2 := (Nat.mul_le_mul_left 16 (Nat.le_succ n)).trans
      (by simpa only [pow_two] using Nat.mul_le_mul_right (n+1) hs)
    exact hnn.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  refine ⟨hn, (by omega : 12000*b≤ n), hP, ?_⟩
  intro i j r
  obtain ⟨hp₀,hrb,hrb'⟩ := goldbach_low_axis_parity n i j
  have hbr : b≤ r := hrb
  have hbr' : r≤ b+1 := hrb'
  have hm : qK K^b≤ qK K^r := Nat.pow_le_pow_right Fintype.card_pos hbr
  refine ⟨?_,?_,hp₀,hl.trans (hp.trans hm),hP.trans hm⟩
  · clear * - hb hbr
    omega
  · clear * - hn hnb hbr'
    omega

set_option maxHeartbeats 4000000 in
theorem goldbach_low_error_power (Cq : ℝ) (hCq : 0≤ Cq) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ H : K[X], H≠0 → H.natDegree≤ n → ∀ i j : ℕ,
        100*i≤11*n → 100*j≤11*n →
        (compactLowError n (goldbachLowAxisDegree n i j) Cq H +
          ((i+1:ℕ):ℝ)/(qK K:ℝ)^(goldbachLowSquareCut n+1) +
          ((j+1:ℕ):ℝ)/(qK K:ℝ)^(goldbachLowSquareCut n+1))*(n:ℝ)^B ≤ 1 := by
  let q : ℝ := qK K
  let P := 9+(B+2)*2
  have hq : 1< q := (by norm_num : (1:ℝ)<2).trans_le (qK_cast_ge_two (K:=K))
  have hq0 : 0< q := zero_lt_one.trans hq
  obtain ⟨C,hC,hShort⟩ := compactLow_short_rate_exp (K:=K)
  have hGateE := compactLow_eventually_poly_exp hq (by norm_num : (0:ℝ)<1/4000)
    (show 0 ≤ Cq*64 by positivity) B 4
  have hShortE := compactLow_eventually_poly_exp hq (by norm_num : (0:ℝ)<1/2048000) hC B 5
  filter_upwards [goldbach_low_parameters_eventually (K:=K) P, hGateE,hShortE]
    with n hparams hGateE hShortE
  obtain ⟨hn,_,hbPow,hAxis⟩ := hparams
  intro H hH hd i j hi hj
  let b := goldbachLowSquareCut n
  let r := goldbachLowAxisDegree n i j
  let N : ℝ := (n:ℝ)+1
  have hN1 : 1≤ N := by unfold N; linarith [show (0:ℝ)≤ n by positivity]
  obtain ⟨_,hrn,_,_,hrPow⟩ := hAxis i j
  have hrle : r≤ n := by
    change 500*r≤ n at hrn
    clear * - hrn
    omega
  have hQr : N^P≤ q^r := by unfold N q; exact_mod_cast hrPow
  have hQb : N^(B+2) ≤ q^(b+1) := by
    have hb' : N^P≤ q^b := by unfold N q; exact_mod_cast hbPow
    exact (pow_le_pow_right₀ hN1 (by unfold P; clear * - B; omega)).trans
      (hb'.trans (pow_le_pow_right₀ hq.le (Nat.le_succ b)))
  have hn₁ : 31≤ n := (by decide : 31≤20000).trans hn
  have hii : i≤ n := by clear * - hi; omega
  have hjj : j≤ n := by clear * - hj; omega
  have hAX := compactLow_axis_regular_power hq0 hn₁ hrle hQr
  have hSquare := compactLow_square_regular_power hq0 hn₁ hii hjj hQb
  have hGE : (Cq*(64*N^4)*q^(-(1/4000:ℝ)*(n:ℝ)))*(n:ℝ)^B≤1/4 := by
    simpa only [mul_assoc] using hGateE
  have hSE := (mul_le_mul_of_nonneg_right (hShort hn hH hd)
      (by positivity : (0:ℝ)≤(n:ℝ)^B)).trans hShortE
  unfold compactLowError
  change (√(65536*N^8*((r:ℝ)+1)/q^r)+_+_+_+_)*(n:ℝ)^B≤1
  simp only [add_mul] at hSquare ⊢
  linarith only [hAX,hGE,hSE,hSquare]

set_option maxHeartbeats 4000000 in
theorem goldbach_low_error_n5 (Cq : ℝ) (hCq : 0≤ Cq) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H≠0 → H.natDegree≤ n → ∀ i j : ℕ,
      100*i≤11*n → 100*j≤11*n →
      compactLowError n (goldbachLowAxisDegree n i j) Cq H +
        ((i+1:ℕ):ℝ)/(qK K:ℝ)^(goldbachLowSquareCut n+1) +
        ((j+1:ℕ):ℝ)/(qK K:ℝ)^(goldbachLowSquareCut n+1) ≤ 1/(n:ℝ)^5 := by
  filter_upwards [goldbach_low_error_power (K:=K) Cq hCq 5, eventually_ge_atTop (1:ℕ)]
    with n he hn
  intro H hh hd i j hi hj
  have hp : (0:ℝ)< n := by exact_mod_cast hn
  exact (le_div_iff₀ (pow_pos hp _)).mpr (he H hh hd i j hi hj)

end
end SuperPolyChar2.Part64

end Part64LowBudget

-- Adapted for this bundle from SuperPolyChar2.Part63S94Ch3Ideal. See entry for licenses and changes.
section Part63S94Ch3Ideal
namespace SuperPolyChar2.Part63.S94Ch3
open Polynomial Finset Part46f Part46h1 Part36b1b S94Splice S86CaseTwo
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
theorem fullMean_eq_hitFactor {h : K[X]} (hh : h≠0) : fullMean h = ch1HitFactor h := by
  have H := ch1_rawKernel_factor h hh (D:=(1:K[X])) (E:=(1:K[X])) monic_one monic_one
  simpa [ch1RawKernel, fullMean, ch1PairKernel, muK_one, natDegree_normalize, isCoprime_one_left] using H

set_option maxHeartbeats 4000000 in
theorem pairMean_eq_coeff (h : K[X]) (i j : ℕ) : pairMean h i j = ch1Coeff h i j := by
  unfold pairMean ch1Coeff
  have e : (∑ D∈ monics K i,∑ E∈ monics K j,legalWeight h D E) =
      ∑ D∈ monics K i,∑ E∈ monics K j,ch1PairKernel h D E := by
    apply sum_congr rfl
    intro D _
    apply sum_congr rfl
    intro E _
    by_cases c : Legal h D E
    · have c' : IsCoprime D h ∧ IsCoprime E h ∧ IsCoprime D E := c
      simp [legalWeight,ch1PairKernel,c,c']
    · have c' : ¬ (IsCoprime D h ∧ IsCoprime E h ∧ IsCoprime D E) := c
      simp only [legalWeight,ch1PairKernel,c,c',ite_false]
  rw [e,div_eq_mul_inv,pow_add,mul_inv_rev,inv_pow,inv_pow]
  ring

set_option maxHeartbeats 4000000 in
theorem ideal_eq_raw {h : K[X]} (hh : h≠0) (n : ℕ) (w v : ℕ→ℝ) :
    idealWeighted n h w v =
      ∑ i∈ range (n+1),∑ j∈ range (n+1),w i*v j*
        (∑ D∈ monics K i,∑ E∈ monics K j,ch1RawKernel h D E) := by
  unfold idealWeighted fullBox
  rw [sum_product]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [fullMean_eq_hitFactor hh,pairMean_eq_coeff,←ch1_coeff_actual h hh]

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem legalWeight_comm (h D E : K[X]) :
    legalWeight h D E = legalWeight h E D := by
  have eq : Legal h D E ↔ Legal h E D :=
    ⟨fun z=> ⟨z.2.1,z.1,z.2.2.symm⟩,fun z=> ⟨z.2.1,z.1,z.2.2.symm⟩⟩
  simp only [legalWeight,eq,mul_comm (muK D:ℝ) (muK E:ℝ)]

set_option maxHeartbeats 4000000 in
theorem ideal_weighted_comm (n : ℕ) (h : K[X]) (w v : ℕ→ℝ) :
    idealWeighted n h w v = idealWeighted n h v w := by
  have e (i j : ℕ) : pairMean h i j = pairMean h j i := by
    unfold pairMean
    rw [sum_comm,Nat.add_comm i j]
    congr 1
    exact sum_congr rfl fun E _=> sum_congr rfl fun D _=> legalWeight_comm h D E
  unfold idealWeighted fullBox
  simp only [sum_product]
  rw [sum_comm]
  exact sum_congr rfl fun j _=> sum_congr rfl fun i _=> by rw [e,mul_comm (w i) (v j)]

set_option maxHeartbeats 4000000 in
def Companion (n : ℕ) (u : ℕ→ℝ) : Prop := u (n+1)=0 ∧ ∀ i, |u i|≤(n:ℝ)/2

set_option maxHeartbeats 4000000 in
private theorem halfWeight_bounds (n d : ℕ) :
    0≤ halfWeight n d ∧ halfWeight n d≤(n:ℝ)/2 :=
  ⟨le_max_left _ _,max_le (by positivity) (sub_le_self _ (Nat.cast_nonneg _))⟩

set_option maxHeartbeats 4000000 in
private theorem gWeight_bounds {n : ℕ} (hn : 0< n) (d : ℕ) :
    0≤ gWeight n d ∧ gWeight n d≤(n:ℝ)/2 := by
  by_cases g : gWeight n d=0
  · rw [g]
    exact ⟨le_refl _,by positivity⟩
  · have t := gWeight_support g
    have d0 : 0≤(d:ℝ)/n := by positivity
    have e : 0≤1/2-(d:ℝ)/n := by linarith only [t]
    let v : ℝ := (d:ℝ)/n
    have q₀ : 0≤(1/2-v)*Real.smoothTransition (v+1) :=
      mul_nonneg e (Real.smoothTransition.nonneg _)
    have p₀ : 0 ≤ splice v := mul_nonneg q₀ (Real.smoothTransition.nonneg _)
    have pp : splice v≤1/2 := calc
      _ ≤ (1/2-v)*Real.smoothTransition (v+1) :=
        mul_le_of_le_one_right q₀ (Real.smoothTransition.le_one _)
      _ ≤ 1/2-v := mul_le_of_le_one_right e (Real.smoothTransition.le_one _)
      _ ≤ _ := sub_le_self _ d0
    exact ⟨mul_nonneg (Nat.cast_nonneg _) p₀,(mul_le_mul_of_nonneg_left pp (Nat.cast_nonneg _)).trans_eq (by ring)⟩

set_option maxHeartbeats 4000000 in
private theorem diff_of_nonneg_abs {n : ℕ} {a b : ℝ}
    (a0 : 0≤ a) (a1 : a≤(n:ℝ)/2) (b0 : 0≤ b) (b1 : b≤(n:ℝ)/2) :
    |a-b|≤(n:ℝ)/2 := abs_le.mpr ⟨by linarith only [a0,b1],by linarith only [b0,a1]⟩

set_option maxHeartbeats 4000000 in
theorem companion_w (x : ℝ) (n : ℕ) : Companion n (s86SmoothDegreeWeight x n) := by
  constructor
  · unfold s86SmoothDegreeWeight halfWeight
    rw [Nat.cast_add,Nat.cast_one,max_eq_left (by linarith only [Nat.cast_nonneg (α:=ℝ) n]),
      zero_mul]
  · intro d
    rw [abs_of_nonneg (s94_smooth_weight_nonneg x n d)]
    exact s94_smooth_weight_le_half x n d

set_option maxHeartbeats 4000000 in
theorem companion_g {n : ℕ} (hn : 0< n) : Companion n (gWeight n) := by
  constructor
  · by_contra g
    have t := gWeight_support g
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    have h := (div_lt_iff₀ hn').mp t
    rw [Nat.cast_add,Nat.cast_one] at h
    linarith only [h,hn']
  · intro d
    rw [abs_of_nonneg (gWeight_bounds hn d).1]
    exact (gWeight_bounds hn d).2

set_option maxHeartbeats 4000000 in
theorem companion_u (x : ℝ) {n : ℕ} (hn : 0< n) : Companion n (uWeight x n) := by
  constructor
  · rw [uWeight,(companion_w x n).1,(companion_g hn).1,sub_zero]
  · intro d
    exact diff_of_nonneg_abs (s94_smooth_weight_nonneg x n d) (s94_smooth_weight_le_half x n d)
      (gWeight_bounds hn d).1 (gWeight_bounds hn d).2

set_option maxHeartbeats 4000000 in
theorem companion_reverse_u {x : ℝ} (hx : 20000< x) {n : ℕ} (hn : 0< n) :
    Companion n (reverseWeight n (uWeight x n)) := by
  constructor
  · unfold reverseWeight
    rw [show n-(n+1)=0 by omega]
    by_contra e
    have L := (uWeight_support hx hn e).1
    rw [Nat.cast_zero,zero_div] at L
    norm_num at L
  · exact fun d => (companion_u x hn).2 (n-d)

set_option maxHeartbeats 4000000 in
private theorem shoulder_bounds (x : ℝ) (n d : ℕ) :
    0≤ S86.shoulder x n d ∧ S86.shoulder x n d≤(n:ℝ)/2 := by
  have v₀ := s94_smooth_weight_nonneg x n d
  have v₁ : s86SmoothDegreeWeight x n d ≤ halfWeight n d :=
    mul_le_of_le_one_right (halfWeight_bounds n d).1 (Real.smoothTransition.le_one _)
  exact ⟨sub_nonneg.mpr v₁,(sub_le_self _ v₀).trans (halfWeight_bounds n d).2⟩

set_option maxHeartbeats 4000000 in
theorem companion_H {x : ℝ} (hx : 20000< x) {n : ℕ} (hn : 0< n) :
    Companion n (hWeight x n) := by
  constructor
  · unfold hWeight
    rw [S86.kernel_zero hx hn (Or.inr (by omega)),mul_zero]
  · intro d
    have n0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    have eq : hWeight x n d = S86.shoulder x n d-S86.shoulder x n (n-d) := by
      unfold hWeight S86.kernel
      field_simp
    rw [eq]
    exact diff_of_nonneg_abs (shoulder_bounds x n d).1 (shoulder_bounds x n d).2
      (shoulder_bounds x n (n-d)).1 (shoulder_bounds x n (n-d)).2

set_option maxHeartbeats 4000000 in
theorem hDiff_zero_left {x : ℝ} (hx : 20000< x) {n d : ℕ} (hn : 0< n) (hd : d< n/3) :
    EulerSummation.diff (hWeight x n) d=0 := by
  unfold EulerSummation.diff hWeight
  rw [S86.kernel_zero hx hn (Or.inl (show 100*d≤49*n by omega)),
    S86.kernel_zero hx hn (Or.inl (show 100*(d+1)≤49*n by omega)),mul_zero,sub_self]

set_option maxHeartbeats 4000000 in
private theorem diff_abs {n : ℕ} {u : ℕ→ℝ} (p : Companion n u) (i : ℕ) :
    |EulerSummation.diff u i|≤ n := by
  unfold EulerSummation.diff
  have h : |u i - u (i+1)|≤|u i|+|u (i+1)| := by simpa using abs_sub_le (u i) 0 (u (i+1))
  exact h.trans ((add_le_add (p.2 i) (p.2 (i+1))).trans_eq (by ring))

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem ideal_H_companion_bound {x : ℝ} (hx : 20000< x) {n : ℕ} (hn : 0< n)
    {h : K[X]} (h0 : h≠0) (hd : h.natDegree≤ n) (u : ℕ→ℝ) (hu : Companion n u) :
    |idealWeighted n h (hWeight x n) u| ≤
      (n:ℝ)^2*Real.exp (ch1EulerConst K*(n:ℝ)^((1:ℝ)/4))/(ch2EulerR K)^(n/3) := by
  rw [ideal_eq_raw h0, ch1_raw_sbp h0 _ _ (companion_H hx hn).1 hu.1]
  let H := EulerSummation.diff (hWeight x n)
  let U := EulerSummation.diff u
  let R := ch2EulerR K
  have r1 : 1< R := ch2_eulerR_pos (K:=K)
  have rp : 0< R^(n/3) := pow_pos (zero_lt_one.trans r1) _
  have hRow (i j : ℕ) :
      |H i*U j*ch1Cum h i j| * R^(n/3) ≤
        (n:ℝ)^2*(|ch1Cum h i j| * R^(i+j)) := by
    by_cases hi : i< n/3
    · rw [show H i=0 from hDiff_zero_left hx hn hi,zero_mul,zero_mul,abs_zero,zero_mul]
      positivity
    · rw [abs_mul,abs_mul,mul_assoc,pow_two]
      have s : |ch1Cum h i j| * R^(n/3)≤|ch1Cum h i j| * R^(i+j) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r1.le (by omega)) (abs_nonneg _)
      have d : |H i| * |U j|≤(n:ℝ)*(n:ℝ) :=
        mul_le_mul (diff_abs (companion_H hx hn) i) (diff_abs hu j) (abs_nonneg _) (Nat.cast_nonneg _)
      exact mul_le_mul d s (mul_nonneg (abs_nonneg _) rp.le) (by positivity)
  apply (le_div_iff₀ rp).mpr
  calc
    _ ≤ (∑ i∈ range (n+1),∑ j∈ range (n+1), |H i*U j*ch1Cum h i j|)*R^(n/3) := by
      apply mul_le_mul_of_nonneg_right _ rp.le
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _=> abs_sum_le_sum_abs _ _)
    _ ≤ (n:ℝ)^2*(∑ i∈ range (n+1),∑ j∈ range (n+1),|ch1Cum h i j| * R^(i+j)) := by
      simp only [sum_mul,mul_sum]
      exact sum_le_sum fun i _=> sum_le_sum fun j _=> hRow i j
    _ ≤ _ := mul_le_mul_of_nonneg_left (ch1_euler_weighted_bound h0 hn.ne' hd) (by positivity)

end
end SuperPolyChar2.Part63.S94Ch3

end Part63S94Ch3Ideal

-- Adapted for this bundle from SuperPolyChar2.Part64BrunAxisTwo. See entry for licenses and changes.
section Part64BrunAxisTwo
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part36b1b GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
noncomputable local instance localFinite64x10 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {n d e y z R k : ℕ} {H : K[X]} {I : Finset K[X]}

set_option maxHeartbeats 4000000 in
private theorem gb_brun_axisTwo_reindex (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (he : e ≤ n) (D : MonicDegK K d) (M : MonicDegK K e)
    (w : K[X] → K[X] → ℂ) :
    (∑ F ∈ compactCRTLayer (n-1) D.val M.val H,w (F.val /ₘ D.val) ((F.val+H)/ₘ M.val)) =
      ∑ B : MonicDegK K (n-e),
        if D.val ∣ M.val*B.val+H ∧ (M.val*B.val).nextCoeff=H.nextCoeff+1 then
          w ((M.val*B.val+H)/ₘ D.val) B.val else 0 := by
  rw [←sum_filter]
  symm
  have hN : n-1+1=n := by omega
  have hprod (B : MonicDegK K (n-e)) : (M.val*B.val).natDegree = n := by
    rw [M.property.1.natDegree_mul B.property.1,M.property.2,B.property.2]
    omega
  let fb (B : MonicDegK K (n-e)) (hB : B ∈ ((univ : Finset (MonicDegK K (n-e))).filter
      (fun B => D.val ∣ M.val*B.val+H ∧ (M.val*B.val).nextCoeff=H.nextCoeff+1))) :
      MonicDegK K (n-1) := ⟨M.val*B.val+H,
    (axisTwo_add_profile (M.property.1.mul B.property.1) hm
      ((hprod B).trans hN.symm) (hH.trans hN.symm)).mp (mem_filter.mp hB).2.2⟩
  apply sum_bij fb
  · intro B hB
    apply mem_compactCRTLayer.mpr
    refine ⟨(mem_filter.mp hB).2.1,?_⟩
    change M.val ∣ (M.val*B.val+H)+H
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
    exact dvd_mul_right ..
  · intro B hB C hC heq
    exact Subtype.ext (mul_left_cancel₀ M.property.1.ne_zero
      (add_right_cancel (congrArg Subtype.val heq)))
  · intro F hF
    obtain ⟨hfd,hfm⟩ := mem_compactCRTLayer.mp hF
    obtain ⟨hgm,hgd⟩ := brun_short_complement hn hm hH F
    obtain ⟨hb,hbq,hbdeg⟩ := compactBrun_quotient hgm M.property.1 hfm
    let B : MonicDegK K (n-e) := ⟨_,hb,by rw [M.property.2,hgd] at hbdeg; omega⟩
    have heq : M.val*B.val+H = F.val := by
      dsimp only [B]
      rw [hbq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have ht := (axisTwo_add_profile (M.property.1.mul B.property.1) hm
      ((hprod B).trans hN.symm) (hH.trans hN.symm)).mpr
        (show (M.val*B.val+H).Monic ∧ (M.val*B.val+H).natDegree=n-1 from heq ▸ F.property)
    exact ⟨B,mem_filter.mpr ⟨mem_univ _,heq ▸ hfd,ht⟩,Subtype.ext heq⟩
  · intro B hB
    change w _ B.val = w _ (((M.val*B.val+H)+H)/ₘ M.val)
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_divByMonic_cancel_left _ M.property.1]

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_axisTwo (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (he : e ≤ n) (α β γ κ : K[X] → ℝ) :
    ((goldbachGatedBracket n H (compactBrunRow d γ (fun A => compactBrunMu A*κ A))
      (compactBrunRow e β α)) : ℂ) =
      axisTwoSourceSum n H d e (fun B => (α B:ℂ)) (fun M => (β M:ℂ))
        (fun D A => (γ D:ℂ)*(κ A:ℂ)) := by
  rw [goldbachGatedBracket,compactBrun_bracket_CRT,axisTwoSourceSum]
  simp only [Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun M _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun D _ => ?_
  let f (A B : K[X]) : ℂ :=
    (if IsCoprime H A then
      ((γ D.val*(compactBrunMu A*κ A)*(β M.val*α B):ℝ):ℂ) else 0)
  by_cases hc : IsCoprime D.val M.val ∧ IsCoprime (D.val*M.val) H
  · have key (F : MonicDegK K (n-1)) :
        ((if IsCoprime H (F.val /ₘ D.val) then
          γ D.val*(compactBrunMu (F.val /ₘ D.val)*κ (F.val /ₘ D.val))*
            (β M.val*α ((F.val+H)/ₘ M.val)) else 0:ℝ):ℂ) =
          f (F.val /ₘ D.val) ((F.val+H)/ₘ M.val) := by
      by_cases h : IsCoprime H (F.val /ₘ D.val) <;> simp [f,h]
    rw [ite_eq_left hc,Complex.ofReal_sum]
    simp only [key]
    rw [gb_brun_axisTwo_reindex hn hm hH he D M f,mul_sum]
    refine sum_congr rfl fun B _ => ?_
    by_cases hd : D.val ∣ M.val*B.val+H
    · by_cases ht : (M.val*B.val).nextCoeff = H.nextCoeff+1
      · have hprod := M.property.1.mul B.property.1
        have hbd : (M.val*B.val).natDegree=n-1+1 := by
          rw [M.property.1.natDegree_mul B.property.1,M.property.2,B.property.2]; omega
        have hf := (axisTwo_add_profile hprod hm hbd (by omega : H.natDegree=n-1+1)).mp ht
        obtain ⟨_,hqa,_⟩ := compactBrun_quotient hf.1 D.property.1 hd
        have hab : M.val*B.val = D.val*((M.val*B.val+H)/ₘ D.val)+H := by
          rw [hqa,add_assoc,CharTwo.add_self_eq_zero,add_zero]
        have hg : IsCoprime H ((M.val*B.val+H)/ₘ D.val) ↔ IsCoprime B.val H :=
          isCoprime_comm.trans (axisTwo_gate_iff hab hc.2)
        by_cases hh : IsCoprime B.val H
        · simp only [f,hd,ht,hc.1.symm,hc.2,and_true,ite_true,hh,hg,
            Complex.ofReal_mul,compactBrunMu,Complex.ofReal_intCast]
          ring
        · simp [f,hd,ht,hh,hg]
      · simp [ht]
    · simp [hd]
  · rw [ite_eq_right hc,Complex.ofReal_zero,mul_sum]
    symm
    apply sum_eq_zero
    intro B _
    rw [ite_eq_right (fun h => hc ⟨h.1.symm,h.2.1⟩),mul_zero]

end
end SuperPolyChar2.Part64

end Part64BrunAxisTwo

