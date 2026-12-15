import Conjectures.Goldbach.FfsumGap.GapBlocks

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/


/- Source Part64AxisTwoP6 -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f Part46h1 SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}
noncomputable local instance AxisTwoP6fintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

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
      (e:ℝ) ≤ (1/2-δ)*((N:ℝ)+gapN) →
      let z := 16*N/J
      let a := N-e-d
      ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k+1=r+m ∧ e+d+a=N ∧
        r+2*m=a+1 ∧ r+a=2*k+1 ∧
      let ρ := witnessDegree J (e+r+v)
      StrictMono ρ ∧ (∑ i,ρ i)=e+r+v ∧
        (∀ i,0 < ρ i ∧ e+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r) ∧
      ∀ (s Q H : K[X]), s.Monic → Q.Monic → Squarefree Q →
        IsCoprime (s^2*Q) H → H.Monic → H.natDegree=N+gapN →
        Q.natDegree+2*s.natDegree=e → s.natDegree ≤ (Nat.clog 2 N)^2 →
        1 ≤ compactWitnessDensity ρ (s^2*Q)*(N:ℝ)^(2*J) ∧
        axisTwoWError ρ r s Q H d a/((qK K:ℝ)^a*(qK K:ℝ)^d) ≤ C/(N:ℝ)^A := by
  obtain ⟨C,c0,w⟩ := compact_axis_weight_uniform (hayesSqrtRoots_charTwo K) hJ
  let q : ℝ := qK K
  have q0 : 0 < q := qK_cast_pos
  obtain ⟨Np,HP⟩ := eventually_atTop.mp (axisTwo_auxiliary_prime_uniform (K:=K) (δ/2) (by positivity))
  refine ⟨2*C+2,by positivity,?_⟩
  intro A
  obtain ⟨Nw,HW⟩ := w A
  obtain ⟨Ng,HG⟩ := eventually_atTop.mp (axisTwo_powers_dominate (K:=K) hJ (3*J+2+A))
  obtain ⟨Ngap,hg⟩ := exists_nat_ge ((gapN:ℝ)/δ)
  refine ⟨max (max gapN Ngap) (max Np (max Nw (max Ng (max (J+3) 10)))),?_⟩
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
  have hroom : (M.natDegree:ℝ) ≤ (1/2-δ/2)*((N+1:ℕ):ℝ) := by
    have gx := (div_le_iff₀ hδ).mp (hg.trans (Nat.cast_le.mpr (show Ngap≤N by omega)))
    have gp : (1:ℝ) ≤ gapN := by exact_mod_cast (show 1≤gapN from gap_pos)
    rw [dm,Nat.cast_add,Nat.cast_one]
    nlinarith only [gx,eh,gp,hδ,mul_le_mul_of_nonneg_left gp hδ.le]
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
      (π : K[X]) (hπ : π∈monicIrredFinsetK K r) :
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
  have sh : ((H.natDegree+h.natDegree:ℕ):ℝ)≤3*(N:ℝ) := by
    exact_mod_cast (show H.natDegree+h.natDegree ≤ 3*N by omega)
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
    calc
      _ = (((H.natDegree+h.natDegree:ℕ):ℝ)*(N:ℝ)^J)*(1/(Iq K r:ℝ))*(1/p) := by ring
      _ ≤ (3*(N:ℝ)*(N:ℝ)^J)*(2*(N:ℝ)/q^r)*(N:ℝ)^(2*J) := by gcongr
      _ = 6*(N:ℝ)^(3*J+2)/q^r := by
        rw [show 3*J+2=J+2*J+2 by omega,pow_add,pow_add]
        ring
      _ ≤ 1/(N:ℝ)^A := by
        rw [div_le_div_iff₀ (pow_pos q0 _) (pow_pos N0 _),one_mul,mul_assoc,←pow_add]
        have hh := HG N hNg r hr
        exact (mul_le_mul_of_nonneg_right (by norm_num : (6:ℝ)≤8) (by positivity)).trans hh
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
end SuperPolyChar2.Gap


/- Source Part64AxisTwoFrozenRows -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J r a k m d e n : ℕ} {s Q H D π : K[X]} {ρ : Fin J → ℕ}
noncomputable local instance AxisTwoFrozenRowsfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
def axisTwoB0 (s Q H D : K[X]) (a : ℕ) : K[X] :=
  axisTwoBStar (s^2*Q) H D+D*axisTwoTop a (prof H / (prof s ^ 2 * prof Q) / prof D)

set_option maxHeartbeats 4000000 in
def axisTwoEReal (s Q H D : K[X]) (a : ℕ) : K[X] :=
  ((s^2*Q)*axisTwoB0 s Q H D a+H)/ₘ D

set_option maxHeartbeats 4000000 in
omit [Fintype K] in
theorem axisTwo_E_real_spec (hs : s.Monic) (qm : Q.Monic) (dm : D.Monic)
    (hm : H.Monic) (md : (s^2*Q).natDegree=e) (dd : D.natDegree=d) (hd : H.natDegree=n)
    (hn : e+d+a+gapN=n) (hc : IsCoprime (s^2*Q) D) (Z : K[X]) :
    let E := axisTwoEReal s Q H D a
    D*E=(s^2*Q)*axisTwoB0 s Q H D a+H ∧ E.degree < ((e+a:ℕ):WithBot ℕ) ∧
      axisTwoAReal s Q H D a Z = (s^2*Q)*(X^a+Z)+E := by
  have x := axisTwo_A_intercept (a:=a) ((hs.pow 2).mul qm) dm hm hc md dd hd hn Z
  dsimp only at x ⊢
  unfold axisTwoEReal axisTwoB0 axisTwoAReal axisTwoBReal
  rw [axisTwo_trace_mul_square hs qm] at x
  exact x

set_option maxHeartbeats 4000000 in
omit [Fintype K] in
omit [CharP K 2] in
theorem axisTwo_B0_class_const (dm : D.Monic) {Q' : K[X]}
    (hc : IsCoprime (s^2*Q) D)
    (hq : D∣Q-Q') (ht : prof Q=prof Q') :
    axisTwoB0 s Q H D a=axisTwoB0 s Q' H D a := by
  have hq' : D∣s^2*Q-s^2*Q' := by
    rw [←mul_sub]
    exact dvd_mul_of_dvd_right hq _
  obtain ⟨_,hB⟩ := compact_axis_lift_congr dm hc hq' H
  unfold axisTwoB0 axisTwoBStar
  rw [hB,ht]

set_option maxHeartbeats 4000000 in
def axisTwoFrozen (ρ : Fin J → ℕ) (β : K[X]→ℂ)
    (s Q H D π : K[X]) (a : ℕ) (U : MonicDegK K k) : ℂ :=
  let M := s^2*Q
  let E := axisTwoEReal s Q H D a
  let A₀ := M*(compactAxisSection π a U).val+E
  if Squarefree Q ∧ IsCoprime M D ∧ IsCoprime (M*D) H then
    β M * (if π∣M*A₀*H then 0 else axisDivisorCount ρ M (longConductor π s Q E U.val)) /
      (compactWitnessDensity ρ M:ℂ)
  else 0

set_option maxHeartbeats 4000000 in
theorem axisTwo_frozen_support {β : K[X]→ℂ} {U : MonicDegK K k}
    (h : axisTwoFrozen ρ β s Q H D π a U≠0) :
    Squarefree Q ∧ IsCoprime (s^2*Q) D ∧ IsCoprime ((s^2*Q)*D) H ∧
      ¬π∣s^2*Q ∧ ¬π∣s^2*Q*(compactAxisSection π a U).val+axisTwoEReal s Q H D a ∧
      axisDivisorCount ρ (s^2*Q) (longConductor π s Q (axisTwoEReal s Q H D a) U.val)≠0 := by
  unfold axisTwoFrozen at h
  dsimp only at h
  split at h
  · rename_i g
    have M : ¬π∣s^2*Q*(s^2*Q*(compactAxisSection π a U).val+axisTwoEReal s Q H D a)*H := by
      intro e
      rw [ite_eq_left e,mul_zero,zero_div] at h
      exact h rfl
    rw [ite_eq_right M] at h
    exact ⟨g.1,g.2.1,g.2.2,
      (fun he => M (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left he _) _)),
      (fun he => M (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right he _) _)),
      (fun he => h (by rw [he,mul_zero,zero_div]))⟩
  · exact False.elim (h rfl)

set_option maxHeartbeats 4000000 in
theorem axisTwo_signedQ_shared_fibre (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ)
    (hs : s.Monic) (qm : Q.Monic) (dm : D.Monic) (hm : H.Monic)
    (md : (s^2*Q).natDegree=e) (dd : D.natDegree=d) (hd : H.natDegree=n) (hn : e+d+a+gapN=n)
    (U : MonicDegK K k) (Z x : K[X])
    (box : X^a+Z=(compactAxisSection π a U).val+π*x^2)
    (deriv : axisD π (X^a+Z)=U.val) :
    let A := s^2*Q*((compactAxisSection π a U).val+π*x^2)+axisTwoEReal s Q H D a
    axisTwoSignedQ ρ β tag s Q H D a Z π =
      axisTwoFrozen ρ β s Q H D π a U*((muK A:ℂ)*tag D A) := by
  intro A
  let M := s^2*Q
  let E := axisTwoEReal s Q H D a
  let A₀ := M*(compactAxisSection π a U).val+E
  by_cases ok : Squarefree Q ∧ IsCoprime M D ∧ IsCoprime (M*D) H
  · have eA : axisTwoAReal s Q H D a Z=A := by
      have h := (axisTwo_E_real_spec hs qm dm hm md dd hd hn ok.2.1 Z).2.2
      change axisTwoAReal s Q H D a Z=M*(X^a+Z)+E at h
      simpa only [box] using h
    have cA : axisD (π*Q) A=longConductor π s Q E U.val := by
      change axisD (π*Q) (M*((compactAxisSection π a U).val+π*x^2)+E)=_
      rw [←box,←longConductor_eq_axisD,deriv]
    have mask : π∣M*A*H ↔ π∣M*A₀*H := by
      have ee : M*A*H=M*A₀*H+π*(M^2*x^2*H) := by
        unfold A A₀ M E
        ring
      rw [ee,dvd_add_left (dvd_mul_right π _)]
    unfold axisTwoSignedQ axisTwoFrozen
    dsimp only
    rw [ite_eq_left ok,ite_eq_left ok,eA,cA,mask]
    ring
  · unfold axisTwoSignedQ axisTwoFrozen
    dsimp only
    rw [ite_eq_right ok,ite_eq_right ok,zero_mul]

end
end SuperPolyChar2.Gap


/- Source Part64AxisTwoFrozenBound -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J r a k d e N : ℕ} {s Q H D π : K[X]} {ρ : Fin J → ℕ}
noncomputable local instance AxisTwoFrozenBoundfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
theorem axisTwo_frozen_norm_le (β : K[X]→ℂ) (U : MonicDegK K k)
    (hs : s.Monic) (qm : Q.Monic) (dm : D.Monic) (hm : H.Monic)
    (md : (s^2*Q).natDegree=e) (dd : D.natDegree=d) (hd : H.natDegree=N+gapN)
    (hn : e+d+a=N) (hp : IsMonicOfDegree π r) (hk : r+a=2*k+1)
    (hr : r ≤ a+1) (hN : 4 ≤ N)
    (hρ : ∀ i,0 < ρ i ∧ ρ i ≤ N ∧ 4*N ≤ qK K^ρ i) :
    ‖axisTwoFrozen ρ β s Q H D π a U‖ ≤ ‖β (s^2*Q)‖*(N:ℝ)^(3*J) := by
  have hh : s.natDegree*2+Q.natDegree=e := by
    rw [(hs.pow 2).natDegree_mul qm,natDegree_pow] at md
    omega
  have hp0 := compact_axis_density_lower ((hs.pow 2).mul qm).ne_zero hN ρ (fun i =>
    ⟨(hρ i).1,(hρ i).2.1,(Nat.mul_le_mul_left _ (show (s^2*Q).natDegree ≤ N by omega)).trans
      (hρ i).2.2⟩)
  let p := compactWitnessDensity ρ (s^2*Q)
  have hdp : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp0) (by positivity)
  have hrec : 1/p ≤ (N:ℝ)^(2*J) :=
    (div_le_iff₀ hdp).mpr (by rw [mul_comm]; exact hp0)
  let M := s^2*Q
  let E := axisTwoEReal s Q H D a
  let V := longConductor π s Q E U.val
  let X₀ := if π∣M*(M*(compactAxisSection π a U).val+E)*H then (0:ℂ)
    else axisDivisorCount ρ M V
  change ‖if Squarefree Q ∧ IsCoprime M D ∧ IsCoprime (M*D) H
    then β M*X₀/(p:ℂ) else 0‖ ≤ _
  by_cases hg : Squarefree Q ∧ IsCoprime M D ∧ IsCoprime (M*D) H
  · rw [ite_eq_left hg]
    have hE : E.degree < ((e+a:ℕ):WithBot ℕ) :=
      (axisTwo_E_real_spec hs qm dm hm md dd hd (by omega) hg.2.1 0).2.1
    have eQ : 2*s.natDegree+Q.natDegree=e := by omega
    have hE' : E.degree < ((2*s.natDegree+Q.natDegree+a:ℕ):WithBot ℕ) := by rwa [eQ]
    have hC : IsMonicOfDegree V (s.natDegree+Q.natDegree+k) :=
      compact_axis_conductor_degree hs qm hp U hk hE'
    have NN : s.natDegree+Q.natDegree+k ≤ N := by omega
    have hX₀ : ‖X₀‖ ≤ (N:ℝ)^J := by
      unfold X₀
      split
      · rw [norm_zero]
        positivity
      · exact compact_axis_divisor_mass hC (fun i => (hρ i).1)
          (fun i => (Nat.div_le_self _ (ρ i)).trans NN) M
    have n0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
    calc
      ‖β M*X₀/(p:ℂ)‖ = ‖β M‖*‖X₀‖*(1/p) := by
        rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hdp,
          div_eq_mul_one_div]
      _ ≤ ‖β M‖*(N:ℝ)^J*(N:ℝ)^(2*J) := mul_le_mul
        (mul_le_mul_of_nonneg_left hX₀ (norm_nonneg _)) hrec
        (one_div_nonneg.mpr hdp.le) (mul_nonneg (norm_nonneg _) (pow_nonneg n0 _))
      _ = ‖β M‖*(N:ℝ)^(3*J) := by
        rw [mul_assoc,←pow_add,show J+2*J=3*J by omega]
  · rw [ite_eq_right hg,norm_zero]
    exact mul_nonneg (norm_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

end
end SuperPolyChar2.Gap


/- Source Part64AxisTwoTruePair -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part32d SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J r a k m d e N : ℕ} {s H D π : K[X]} {ρ : Fin J → ℕ}
noncomputable local instance AxisTwoTruePairfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance AxisTwoTruePairfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

set_option maxHeartbeats 4000000 in
def axisTwoActualJointRow (ρ : Fin J → ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (s : K[X]) (Q : Fin 2 → K[X])
    (H D π : K[X]) (a : ℕ) (Z : K[X]) : ℝ :=
   (axisTwoSignedQ ρ β tag s (Q 0) H D a Z π *
     star (axisTwoSignedQ ρ β tag s (Q 1) H D a Z π)).re

set_option maxHeartbeats 4000000 in
theorem axisTwo_actual_pair_fibre (β : K[X]→ℂ) (L : K[X]→Finset K[X])
    (γ : K[X]→K[X]→ℂ) (Q : Fin 2 → K[X])
    (hs : s.Monic) (qm : ∀ i,(Q i).Monic) (dm : D.Monic) (hm : H.Monic)
    (md : ∀ i,(s^2*Q i).natDegree=e) (dd : D.natDegree=d) (hd : H.natDegree=N+gapN)
    (hn : e+d+a=N)
    (hp : IsMonicOfDegree π r) (hπ : Squarefree π)
    (hrm : r+2*m=a+1) (hk : r+a=2*k+1) :
    (∑ Z : degreeLT K a,axisTwoActualJointRow ρ β (compactAxisShortTag L γ) s Q H D π a Z.val) =
      ∑ U : MonicDegK K k,
        (axisTwoFrozen ρ β s (Q 0) H D π a U *
          star (axisTwoFrozen ρ β s (Q 1) H D π a U) *
          axisTwoPairJoint L γ D s Q (fun i => axisTwoEReal s (Q i) H D a) π a m U).re := by
  obtain ⟨w,hw⟩ := compact_axis_single_equiv hp hπ hrm hk
  let v : MonicDegK K k × degreeLT K m ≃ degreeLT K a :=
    w.trans (monicOfDegLT (K:=K) a).symm
  rw [← v.sum_comp (fun Z => axisTwoActualJointRow ρ β (compactAxisShortTag L γ) s Q H D π a Z.val)]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun U _ => ?_
  rw [axisTwoPairJoint,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  have pol : (X^a : K[X])+(v (U,x)).val=(w (U,x)).val := by
    change ((monicOfDegLT (K:=K) a) ((monicOfDegLT (K:=K) a).symm (w (U,x)))).val=_
    rw [Equiv.apply_symm_apply]
  have box := pol.trans (hw U x).2
  have der := (congrArg (axisD π) pol).trans (hw U x).1
  have h (i : Fin 2) := axisTwo_signedQ_shared_fibre (ρ:=ρ) β (compactAxisShortTag L γ) hs
    (qm i) dm hm (md i) dd hd (by omega : e+d+a+gapN=N+gapN) U (v (U,x)).val x.val box der
  unfold axisTwoActualJointRow axisTwoPairLeaf axisTwoPairF
  rw [h 0,h 1,star_mul]
  apply congrArg Complex.re
  ring

set_option maxHeartbeats 4000000 in
theorem axisTwo_actual_pair_zero (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ)
    (Q : Fin 2 → K[X])
    (hz : ∃ i, ¬(Squarefree (Q i) ∧ IsCoprime (s^2*Q i) D ∧ IsCoprime ((s^2*Q i)*D) H) ∨
      π∣s^2*Q i) (Z : K[X]) :
    axisTwoActualJointRow ρ β tag s Q H D π a Z=0 := by
  obtain ⟨i,hi⟩ := hz
  have h : axisTwoSignedQ ρ β tag s (Q i) H D a Z π=0 := by
    unfold axisTwoSignedQ
    dsimp only
    rcases hi with hh | hp
    · rw [ite_eq_right hh]
    · split
      · rw [ite_eq_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp _) _),mul_zero,zero_div]
      · rfl
  unfold axisTwoActualJointRow
  fin_cases i
  · rw [show axisTwoSignedQ ρ β tag s (Q 0) H D a Z π=0 from h,zero_mul,Complex.zero_re]
  · rw [show axisTwoSignedQ ρ β tag s (Q 1) H D a Z π=0 from h,star_zero,mul_zero,Complex.zero_re]

end
end SuperPolyChar2.Gap


/- Source Part64AxisTwoOuterCross -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J d e a r : ℕ}
noncomputable local instance AxisTwoOuterCrossfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance AxisTwoOuterCrossfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
private theorem axisTwo_class_scale (e d a r b : ℕ) (z : ℝ) :
    axisTwoBlockWeight K e d a r b*(z/((qK K:ℝ)^(e-2*b-d-gapN))^2) =
      z/(((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ))*(qK K:ℝ)^(e-2*b-d-gapN)) := by
  have q0 : (0:ℝ) < qK K := qK_cast_pos
  unfold axisTwoBlockWeight
  rw [div_mul_div_comm,sq,show ∀ x y : ℝ,x*(y*y)=y*(x*y) by intros;ring]
  exact mul_div_mul_left _ _ (pow_pos q0 _).ne'

set_option maxHeartbeats 4000000 in
private theorem axisTwo_pairs_budget {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (f : ι→ι→ℝ) {N B V : ℝ} (hN : 0 < N) (hc : (T.card:ℝ)=N)
    (hB : 0 ≤ B) (hV : 0 ≤ V) (hf : ∀ x∈T,∀ y∈T.erase x,f x y ≤ B) :
    (∑ x∈T,∑ y∈T.erase x,f x y/(V*N)) ≤ N/V*B := by
  have hh (x) (hx : x∈T) : (∑ y∈T.erase x,f x y) ≤ N*B := by
    refine (sum_le_sum (hf x hx)).trans ?_
    rw [sum_const,nsmul_eq_mul,←hc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset x T))) hB
  have hu : (∑ x∈T,∑ y∈T.erase x,f x y) ≤ N*(N*B) := by
    refine (sum_le_sum hh).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,hc]
  simp_rw [←sum_div]
  refine (div_le_div_of_nonneg_right hu (mul_nonneg hV hN.le)).trans_eq ?_
  rw [mul_comm V,mul_div_mul_left _ _ hN.ne',div_mul_eq_mul_div]

set_option maxHeartbeats 4000000 in
theorem axisTwo_offdiag_bound (ρ : Fin J → ℕ) (S : Finset ℕ) (e d a r : ℕ)
    (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H : K[X])
    (ht : ∀ b∈S,2*b+d+gapN ≤ e) (hr : 0 < r) {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ b∈S,∀ (s : MonicDegK K b) (D : MonicDegK K d)
      (u : degreeLT K d) (c : Profile K),∀ π∈monicIrredFinsetK K r,
      ∀ Q∈axisTwoClass D u c (e-2*b),∀ Q'∈(axisTwoClass D u c (e-2*b)).erase Q,
        (∑ Z : degreeLT K a,
          (axisTwoSignedQ ρ β tag s.val Q.val H D.val a Z.val π*
            star (axisTwoSignedQ ρ β tag s.val Q'.val H D.val a Z.val π)).re) ≤ (qK K:ℝ)^a*B) :
    axisTwoOffDiagonal ρ S e d a r β tag H ≤ 2*B := by
  have hq : 0 < (qK K:ℝ) := qK_cast_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (axisTwo_block_mass K S e d a r ht hr).2 hB)
  simp only [axisTwoOffDiagonal,axisTwoBlocks,sum_mul,sum_sigma,sum_product]
  refine sum_le_sum fun b hb => sum_le_sum fun s _ => sum_le_sum fun D _ => ?_
  have fit := ht b hb
  have reorder (f : degreeLT K a → degreeLT K d → Profile K → K[X] → ℝ) :
      (∑ Z : degreeLT K a,∑ u : degreeLT K d,∑ c : Profile K,∑ π∈monicIrredFinsetK K r,f Z u c π) =
        ∑ u : degreeLT K d,∑ c : Profile K,∑ π∈monicIrredFinsetK K r,∑ Z : degreeLT K a,f Z u c π := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
  rw [reorder,reorder]
  refine sum_le_sum fun u _ => sum_le_sum fun c _ => sum_le_sum fun π hπ => ?_
  let C := axisTwoClass D u c (e-2*b)
  let f := fun (Q Q' : MonicDegK K (e-2*b)) (Z : degreeLT K a) =>
    (axisTwoSignedQ ρ β tag s.val Q.val H D.val a Z.val π*
      star (axisTwoSignedQ ρ β tag s.val Q'.val H D.val a Z.val π)).re
  change (∑ Z : degreeLT K a,axisTwoBlockWeight K e d a r b*
      ((∑ Q∈C,∑ Q'∈C.erase Q,f Q Q' Z)/((qK K:ℝ)^(e-2*b-d-gapN))^2)) ≤ _
  rw [sum_const,card_univ,card_degreeLTK,nsmul_eq_mul,Nat.cast_pow]
  simp_rw [axisTwo_class_scale]
  simp only [sum_div]
  have swap :
      (∑ Z : degreeLT K a,∑ Q∈C,∑ Q'∈C.erase Q,
        f Q Q' Z/(((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ))*(qK K:ℝ)^(e-2*b-d-gapN))) =
      ∑ Q∈C,∑ Q'∈C.erase Q,
        (∑ Z : degreeLT K a,f Q Q' Z)/
          (((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ))*(qK K:ℝ)^(e-2*b-d-gapN)) := by
    rw [sum_comm]
    refine sum_congr rfl fun Q _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun Q' _ => (sum_div ..).symm
  rw [swap]
  have hC : (C.card:ℝ)=(qK K:ℝ)^(e-2*b-d-gapN) := by
    unfold C
    rw [axisTwo_class_card (by omega),Nat.cast_pow]
  refine (axisTwo_pairs_budget C (fun Q Q' => ∑ Z : degreeLT K a,f Q Q' Z)
    (pow_pos hq _) hC (by positivity)
    (show 0 ≤ (qK K:ℝ)^(e+d+a)*(Iq K r:ℝ) by positivity) (hp b hb s D u c π hπ)).trans_eq ?_
  unfold axisTwoBlockWeight
  ring

end
end SuperPolyChar2.Gap


/- Source Part64AxisTwoActualPair -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J r a k m d e N b V R G₀ : ℕ} {H π : K[X]} {ρ : Fin J → ℕ}
noncomputable local instance AxisTwoActualPairfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance AxisTwoActualPairfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

set_option maxHeartbeats 4000000 in
theorem axisTwo_actual_pair_bound (j₀ : Fin J) (hinj : Function.Injective ρ)
    (β : K[X]→ℂ) (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ)
    (s : MonicDegK K b) (D : MonicDegK K d) (u : degreeLT K d) (c : Profile K)
    (F : Fin 2 → MonicDegK K (e-2*b))
    (hf : ∀ i,F i ∈ axisTwoClass D u c (e-2*b)) (hneq : F 0≠F 1)
    (hm : IsMonicOfDegree H (N+gapN)) (hn : e+d+a=N) (hb : 2*b ≤ e)
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (hrm : r+2*m=a+1) (hk : r+a=2*k+1)
    (hρ : ∀ i,6*R+2 ≤ ρ i ∧ 3*ρ i < m ∧ ρ i < r)
    (hρsum : (∑ i,ρ i)=e+r+V)
    (hR : 1 ≤ R) (hV : 6*R+2 ≤ V) (hRG : b+2*G₀ ≤ R/3)
    (hG₀ : (2*G₀+1)*8^(2*J+1) ≤ R) (hpoly : 8*N ≤ qK K^G₀)
    (hN : 2 ≤ N) (hL : ∀ T∈L D.val,T.Monic ∧ 2*T.natDegree ≤ R)
    {W G : ℝ} (hG : (∑ T∈L D.val,‖γ D.val T‖) ≤ G)
    (hW : ∀ (i : Fin 2) (U : MonicDegK K k), ‖axisTwoFrozen ρ β s.val (F i).val H D.val π a U‖ ≤ W) :
    |∑ Z : degreeLT K a,
      axisTwoActualJointRow ρ β (compactAxisShortTag L γ) s.val (fun i => (F i).val) H D.val π a Z.val|
      ≤ (qK K:ℝ)^a*(W^2*G^2*((qK K:ℝ)^G₀)⁻¹) := by
  let Q : Fin 2 → K[X] := fun i => (F i).val
  let E : Fin 2 → K[X] := fun i => axisTwoEReal s.val (Q i) H D.val a
  have Qd (i : Fin 2) : IsMonicOfDegree (Q i) (e-2*b) :=
    ⟨(F i).property.2,(F i).property.1⟩
  have neq : Q 0≠Q 1 := fun h => hneq (Subtype.ext h)
  have md (i : Fin 2) : (s.val^2*Q i).natDegree=e := by
    rw [(s.property.1.pow 2).natDegree_mul (Qd i).monic,natDegree_pow,
      s.property.2,(Qd i).natDegree_eq]
    omega
  by_cases good : ∀ i, (Squarefree (Q i) ∧ IsCoprime (s.val^2*Q i) D.val ∧
      IsCoprime ((s.val^2*Q i)*D.val) H) ∧ ¬π∣s.val^2*Q i
  · have tt (i : Fin 2) : prof (Q i)=c := (mem_filter.mp (hf i)).2
    have cong (i : Fin 2) : D.val∣Q i-u.val := (mem_filter.mp (mem_filter.mp (hf i)).1).2
    have cc (i : Fin 2) : D.val∣Q i-Q 0 := by
      have ee := dvd_sub (cong i) (cong 0)
      convert ee using 1
      ring
    have bb (i : Fin 2) : axisTwoB0 s.val (Q i) H D.val a=axisTwoB0 s.val (Q 0) H D.val a :=
      axisTwo_B0_class_const D.property.1 (good i).1.2.1 (cc i) ((tt i).trans (tt 0).symm)
    have Edata (i : Fin 2) := axisTwo_E_real_spec s.property.1 (Qd i).monic D.property.1 hm.monic
      (md i) D.property.2 hm.natDegree_eq (by omega : e+d+a+gapN=N+gapN) (good i).1.2.1 0
    have lift (i : Fin 2) : D.val*E i=s.val^2*Q i*axisTwoB0 s.val (Q 0) H D.val a+H := by
      change D.val*axisTwoEReal s.val (Q i) H D.val a=_
      rw [←bb i]
      exact (Edata i).1
    have Edeg (i : Fin 2) : (E i).degree < ((2*s.val.natDegree+(e-2*b)+a:ℕ):WithBot ℕ) := by
      have sx := s.property.2
      rw [show 2*s.val.natDegree+(e-2*b)+a=e+a by omega]
      exact (Edata i).2.1
    have qπ (i : Fin 2) : IsCoprime (Q i) π :=
      (hi.coprime_iff_not_dvd.mpr (fun h => (good i).2 (dvd_mul_of_dvd_right h _))).symm
    have hM (i : Fin 2) : IsCoprime (s.val^2*Q i) H := (good i).1.2.2.of_mul_left_left
    have qH (i : Fin 2) : IsCoprime (Q i) H := (hM i).of_mul_left_right
    have co (i : Fin 2) : IsCoprime (s.val^2*Q i) (E i) := by
      have x := (hM i).add_mul_left_right (axisTwoB0 s.val (Q 0) H D.val a)
      rw [add_comm,←lift i] at x
      exact x.of_mul_right_right
    let f := fun (i : Fin 2) (U : MonicDegK K k) => axisTwoFrozen ρ β s.val (Q i) H D.val π a U
    have sup (i : Fin 2) (U : MonicDegK K k) (h : f i U≠0) :
        (¬π∣s.val^2*Q i*(compactAxisSection π a U).val+E i) ∧
          axisDivisorCount ρ (s.val^2*Q i) (axisTwoPairC s.val Q E π U i)≠0 := by
      have z := axisTwo_frozen_support h
      exact ⟨z.2.2.2.2.1,z.2.2.2.2.2⟩
    have totals : (∑ i,ρ i)=2*s.val.natDegree+(e-2*b)+r+V := by
      have sx := s.property.2
      omega
    rw [axisTwo_actual_pair_fibre β L γ Q s.property.1 (fun i => (Qd i).monic) D.property.1
      hm.monic md D.property.2 hm.natDegree_eq hn hp hi.squarefree hrm hk]
    change |∑ U : MonicDegK K k,axisTwoCross f L γ D.val s.val Q E π a m U| ≤ _
    refine (axisTwo_pair_uniform j₀ hinj s.property.1 Qd neq hp hi Edeg
      (fun i => (good i).1.1) qπ qH lift co hrm hk hρ totals (by rw [s.property.2];omega)
      hR hV L γ hL f sup hW hG).trans ?_
    have hj := hρ j₀
    have hq : 2 ≤ qK K := Fintype.one_lt_card
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (compact_axis_pair_exponential hq hN (by omega) (by omega) (by omega)
        hG₀ (by omega) (by omega) (by rwa [s.property.2]) hpoly) (by positivity)) (by positivity)
  · push Not at good
    have z : ∃ i, ¬(Squarefree (Q i) ∧ IsCoprime (s.val^2*Q i) D.val ∧
        IsCoprime ((s.val^2*Q i)*D.val) H) ∨ π∣s.val^2*Q i := by
      obtain ⟨i,h⟩ := good
      exact ⟨i,by tauto⟩
    have k0 : (∑ Z : degreeLT K a,
      axisTwoActualJointRow ρ β (compactAxisShortTag L γ) s.val Q H D.val π a Z.val)=0 :=
      sum_eq_zero fun Z _ => axisTwo_actual_pair_zero β (compactAxisShortTag L γ) Q z Z.val
    change |(∑ Z : degreeLT K a,
      axisTwoActualJointRow ρ β (compactAxisShortTag L γ) s.val Q H D.val π a Z.val)| ≤ _
    rw [k0,abs_zero]
    positivity

end
end SuperPolyChar2.Gap


/- Source Part64AxisTwoScheduled -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J r a k m d e N v C R G₀ z : ℕ} {H : K[X]} {ρ : Fin J → ℕ}
noncomputable local instance AxisTwoScheduledfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance AxisTwoScheduledfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

set_option maxHeartbeats 4000000 in
theorem axisTwo_scheduled_offdiag (j₀ : Fin J) (hinj : Function.Injective ρ)
    (S : Finset ℕ) (hS : ∀ b∈S,2*b+d+gapN ≤ e ∧ b ≤ (Nat.clog 2 N)^2)
    (hh : IsMonicOfDegree H (N+gapN)) (hN : 4 ≤ N) (hn : e+d+a=N)
    (hm : r+2*m=a+1) (hk : r+a=2*k+1) (hr : 16*N/J ≤ r)
    (hρ : ∀ i,0 < ρ i ∧ e+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r)
    (hsum : (∑ i,ρ i)=e+r+v)
    (hR : 1 ≤ R) (hv : 6*R+2 ≤ v) (hpoly : 8*N ≤ qK K^G₀)
    (hG₀ : (2*G₀+1)*8^(2*J+1) ≤ R)
    (hbase : (Nat.clog 2 N)^2+2*G₀ ≤ R/3)
    (large : ∀ r d u : ℕ,16*N/J ≤ r → d+r+v < 2*(J*u) → 6*R+2 ≤ u ∧ 4*N ≤ qK K^u)
    (β : K[X]→ℂ) (L : K[X]→Finset K[X]) (ξ : K[X]→K[X]→ℂ)
    (hβ : ∀ F : MonicDegK K e,‖β F.val‖ ≤ compactDivisorMass F.val^C)
    (hL : ∀ M T,T∈L M → T.Monic ∧ T.natDegree ≤ z)
    (hξ : ∀ M T,T∈L M → ‖ξ M T‖ ≤ compactDivisorMass M^C*compactDivisorMass T^C)
    {A t : ℝ} (hA : 0 < A) (ht : (qK K:ℝ)^(z+1) ≤ t)
    (hτ : ∀ F : K[X],F.Monic → F.natDegree ≤ N → compactDivisorMass F ≤ A)
    (hshort : 2*z ≤ R) :
    let W := A^C*(N:ℝ)^(3*J)
    let G := t*A^(2*C)
    axisTwoOffDiagonal ρ S e d a r β (compactAxisShortTag L ξ) H ≤
      2*(W^2*G^2*((qK K:ℝ)^G₀)⁻¹) := by
  intro W G
  have hρ' (i : Fin J) : 0 < ρ i ∧ ρ i ≤ N ∧ 4*N ≤ qK K^(ρ i) :=
    ⟨(hρ i).1,by have := (hρ i).2.2.2; omega,(large r e _ hr (hρ i).2.1).2⟩
  have hsize : z ≤ N := by
    have a0 := (large r e _ hr (hρ j₀).2.1).1
    have a1 := (hρ' j₀).2.1
    omega
  have rr : 0 < r := by have := (hρ j₀).2.2.2; omega
  have spec (i : Fin J) : 6*R+2 ≤ ρ i ∧ 3*ρ i < m ∧ ρ i < r := by
    have hp := hρ i
    exact ⟨(large r e _ hr hp.2.1).1,hp.2.2.1,by omega⟩
  refine axisTwo_offdiag_bound ρ S e d a r β (compactAxisShortTag L ξ) H
    (fun b hb => (hS b hb).1) rr (by positivity) ?_
  intro b hb s D u c π hπ Q₀ hq Q₁ htq
  obtain ⟨pm,pd,prime⟩ := mem_monicIrredFinsetK.mp hπ
  have hp : IsMonicOfDegree π r := ⟨pd,pm⟩
  have fit := (hS b hb).1
  let F : Fin 2 → MonicDegK K (e-2*b) := ![Q₀,Q₁]
  have Fmem (i : Fin 2) : F i∈axisTwoClass D u c (e-2*b) := by
    fin_cases i
    · exact hq
    · exact (mem_erase.mp htq).2
  have Fne : F 0≠F 1 := fun h => (mem_erase.mp htq).1 h.symm
  have hG : (∑ E∈L D.val,‖ξ D.val E‖) ≤ G := by
    have head (T) (hT : T∈L D.val) : compactDivisorMass T ≤ A :=
      hτ T (hL _ _ hT).1 ((hL _ _ hT).2.trans hsize)
    refine (compact_axis_short_tag_norm _ ξ
      (hτ D.val D.property.1 (by rw [D.property.2];omega)) head (hξ D.val)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hcard := compact_axis_label_card (L D.val) (fun T hT => (hL _ _ hT).2)
    exact (show ((L D.val).card:ℝ) ≤ (qK K:ℝ)^(z+1) by exact_mod_cast hcard).trans ht
  have hW (i : Fin 2) (U : MonicDegK K k) :
      ‖axisTwoFrozen ρ β s.val (F i).val H D.val π a U‖ ≤ W := by
    have md : (s.val^2*(F i).val).natDegree=e := by
      rw [(s.property.1.pow 2).natDegree_mul (F i).property.1,natDegree_pow,
        s.property.2,(F i).property.2]
      omega
    have mm : (s.val^2*(F i).val).Monic := (s.property.1.pow 2).mul (F i).property.1
    refine (axisTwo_frozen_norm_le β U s.property.1 (F i).property.1 D.property.1 hh.monic
      md D.property.2 hh.natDegree_eq hn hp hk (by omega) hN hρ').trans ?_
    exact mul_le_mul_of_nonneg_right ((hβ ⟨_,mm,md⟩).trans (pow_le_pow_left₀
      (compactDivisorMass_nonneg _) (hτ _ mm (by omega)) _)) (by positivity)
  have low (T) (hT : T∈L D.val) : T.Monic ∧ 2*T.natDegree ≤ R :=
    ⟨(hL _ _ hT).1,(Nat.mul_le_mul_left _ (hL _ _ hT).2).trans hshort⟩
  exact (le_abs_self _).trans (axisTwo_actual_pair_bound j₀ hinj β L ξ s D u c F Fmem Fne
    hh hn (by omega) hp prime hm hk spec hsum hR hv
    (by have := (hS b hb).2; omega) hG₀ hpoly (by omega) low hG hW)

end
end SuperPolyChar2.Gap


/- Source Part64AxisTwoOffdiagEventual -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}
noncomputable local instance AxisTwoOffdiagEventualfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance AxisTwoOffdiagEventualfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

set_option maxHeartbeats 4000000 in
theorem axisTwo_offdiag_eventually (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (hJ : 0 < J) (C B : ℕ) :
    ∃ η : ℝ,0 < η ∧ ∀ᶠ N : ℕ in atTop,∃ v : ℕ,J*v ≤ N ∧
      ∀ (S : Finset ℕ) (e d a r k m z : ℕ) (ρ : Fin J → ℕ),
        (∀ b∈S,2*b+d+gapN ≤ e ∧ b ≤ (Nat.clog 2 N)^2) →
        e+d+a=N → r+2*m=a+1 → r+a=2*k+1 → 16*N/J ≤ r →
        Function.Injective ρ → (∑ i,ρ i)=e+r+v →
        (∀ i,0 < ρ i ∧ e+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r) →
        (z:ℝ)+1 ≤ η*N →
        (∀ i,0 < ρ i ∧ ρ i ≤ N ∧ 4*N ≤ qK K^(ρ i)) ∧
        ∀ (H : K[X]) (β : K[X]→ℂ) (L : K[X]→Finset K[X]) (ξ : K[X]→K[X]→ℂ),
          IsMonicOfDegree H (N+gapN) →
          (∀ F : MonicDegK K e,‖β F.val‖ ≤ compactDivisorMass F.val^C) →
          (∀ M T,T∈L M → T.Monic ∧ T.natDegree ≤ z) →
          (∀ M T,T∈L M → ‖ξ M T‖ ≤ compactDivisorMass M^C*compactDivisorMass T^C) →
          axisTwoOffDiagonal ρ S e d a r β (compactAxisShortTag L ξ) H ≤ 1/(N:ℝ)^B := by
  obtain ⟨R₀,hr₀,N₀,hN₀⟩ := compact_axis_pair_params hJ
  have qN : 2 ≤ qK K := Fintype.one_lt_card
  have q1 : (1:ℝ) < qK K := by exact_mod_cast qN
  have q0 := zero_lt_one.trans q1
  obtain ⟨η,hη,hηR,habs⟩ := compact_axis_gain_absorb (qK K:ℝ) q1 hr₀ J C B
  obtain ⟨A,hA,hτ⟩ := compact_axis_tau_envelope K hη
  obtain ⟨N₁,hN₁⟩ := habs A hA
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop N₁,eventually_ge_atTop 4] with N n₀ n₁ n₄
  obtain ⟨v,R,G₀,hJv,hR,hv,_,hRG,hpoly,hG,hb,large⟩ := hN₀ N n₀ _ qN
  refine ⟨v,hJv,?_⟩
  intro S e d a r k m z ρ hS hn hm hk hr hinj hsum hρ hz
  have spec (i : Fin J) : 0 < ρ i ∧ ρ i ≤ N ∧ 4*N ≤ qK K^(ρ i) :=
    ⟨(hρ i).1,by have := (hρ i).2.2.2;omega,(large r e _ hr (hρ i).2.1).2⟩
  refine ⟨spec,?_⟩
  intro H β L ξ hh hβ hL hξ
  have hshort : 2*z ≤ R := by
    have hRG' : (N:ℝ) ≤ (R₀:ℝ)*G₀ := by exact_mod_cast hRG
    have hg : (2:ℝ)*z ≤ G₀ := by
      calc
        (2:ℝ)*z ≤ 2*η*N := by linarith only [hz]
        _ ≤ 2*η*((R₀:ℝ)*G₀) := mul_le_mul_of_nonneg_left hRG' (by positivity)
        _ ≤ _ := by rw [←mul_assoc];exact mul_le_of_le_one_left (by positivity) hηR
    have hh' : 2*z ≤ G₀ := by exact_mod_cast hg
    omega
  have hcard : (qK K:ℝ)^(z+1) ≤ (qK K:ℝ)^(η*(N:ℝ)) := by
    rw [←Real.rpow_natCast (qK K:ℝ) (z+1),Nat.cast_add,Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le q1.le hz
  exact (axisTwo_scheduled_offdiag ⟨0,hJ⟩ hinj S hS hh n₄ hn hm hk hr hρ hsum hR hv hpoly hG hb large
    β L ξ hβ hL hξ (mul_pos hA (Real.rpow_pos_of_pos q0 _)) hcard (hτ N) hshort).trans
      (hN₁ N n₁ G₀ hRG)

end
end SuperPolyChar2.Gap


/- Source Part64AxisTwoPay -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part32a SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}
noncomputable local instance AxisTwoPayfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance AxisTwoPayfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i

set_option maxHeartbeats 4000000 in
private theorem axisTwo_pay_sq {N B p : ℕ} {T X : ℝ} (hN : 4 ≤ N) (Z W : ℂ)
    (err : ‖Z-W‖*(N:ℝ)^(B+1) ≤ 1)
    (hW : ‖W‖^2 ≤ 2*((N:ℝ)^p)^2*(T+X))
    (hT : T ≤ 1/(N:ℝ)^(2*(B+p)+2)) (hX : X ≤ 1/(N:ℝ)^(2*(B+p)+2)) :
    ‖Z‖*(N:ℝ)^B ≤ 1 := by
  have h4 : (4:ℝ) ≤ N := by exact_mod_cast hN
  have n0 : 0 < (N:ℝ) := by linarith
  have e : ‖Z-W‖*(N:ℝ)^B ≤ 1/N := by
    apply (le_div_iff₀ n0).mpr
    rwa [mul_assoc,←pow_succ]
  have pN : (N:ℝ)^(2*(B+p)) = ((N:ℝ)^B)^2*((N:ℝ)^p)^2 := by
    rw [Nat.mul_comm 2,pow_mul,pow_add,mul_pow]
  have d : (N:ℝ)^(2*(B+p))*(T+X) ≤ 2/(N:ℝ)^2 := by
    have e' : T+X ≤ 2/(N:ℝ)^(2*(B+p)+2) := by
      rw [show (2:ℝ)=1+1 by norm_num,add_div]
      exact add_le_add hT hX
    refine (mul_le_mul_of_nonneg_left e' (by positivity)).trans_eq ?_
    rw [pow_add]
    field_simp
  have hWs : (‖W‖*(N:ℝ)^B)^2 ≤ (2/N)^2 := by
    calc
      _ = ‖W‖^2*((N:ℝ)^B)^2 := mul_pow ..
      _ ≤ (2*((N:ℝ)^p)^2*(T+X))*((N:ℝ)^B)^2 := mul_le_mul_of_nonneg_right hW (sq_nonneg _)
      _ = 2*((N:ℝ)^(2*(B+p))*(T+X)) := by rw [pN];ring
      _ ≤ 2*(2/(N:ℝ)^2) := mul_le_mul_of_nonneg_left d (by norm_num)
      _ = (2/N)^2 := by field_simp
  have w : ‖W‖*(N:ℝ)^B ≤ 2/N := le_of_sq_le_sq hWs (by positivity)
  calc
    ‖Z‖*(N:ℝ)^B ≤ (‖Z-W‖+‖W‖)*(N:ℝ)^B :=
      mul_le_mul_of_nonneg_right (by simpa using norm_add_le (Z-W) W) (by positivity)
    _ ≤ 1/N+2/N := by rw [add_mul];exact add_le_add e w
    _ ≤ 1 := by rw [←add_div];exact (div_le_one n0).mpr (by linarith)

set_option maxHeartbeats 4000000 in
theorem axisTwo_real_complete_of_bounds (ρ : Fin J → ℕ) (S : Finset ℕ) (r d e a N p B : ℕ)
    (α β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H : K[X])
    (hN : 4 ≤ N) (hS : ∀ b∈S,2*b+d+gapN ≤ e) (hr : 0 < r)
    (err : ‖axisTwoSourceSum (N+gapN) H d e α β tag/(qK K:ℂ)^N-
      axisTwoSignedW ρ S d e a r (compactAxisAlphaClip N p α) β tag H‖*(N:ℝ)^(B+1) ≤ 1)
    (dia : axisTwoDiagonal ρ S e d a r β tag H ≤ 1/(N:ℝ)^(2*(B+p)+2))
    (cross : axisTwoOffDiagonal ρ S e d a r β tag H ≤ 1/(N:ℝ)^(2*(B+p)+2)) :
    ‖axisTwoSourceSum (N+gapN) H d e α β tag/(qK K:ℂ)^N‖*(N:ℝ)^B ≤ 1 := by
  refine axisTwo_pay_sq hN _ _ err ?_ dia cross
  exact axisTwo_block_cauchy_split ρ S d e a r (compactAxisAlphaClip N p α) β tag H hS hr
    (pow_nonneg (Nat.cast_nonneg _) _) (fun P => (compact_axis_clip_norm N p α P).2)

set_option maxHeartbeats 4000000 in
theorem axisTwo_diag_power_absorb (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (C : ℝ) (J B : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      C*(N:ℝ)^J / (qK K:ℝ)^((Nat.clog 2 N)^2-1) ≤ 1/(N:ℝ)^B := by
  obtain ⟨c,hc'⟩ := exists_nat_ge C
  let U := c+J+B+2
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
  have hr : (J+B+1)*u ≤ u^2-1 := by
    have D : J+B+2 ≤ u := by unfold U at uU;omega
    have H : (J+B+2)*u ≤ u*u := Nat.mul_le_mul_right _ D
    rw [sq]
    rw [show J+B+2=J+B+1+1 by omega,add_mul,one_mul] at H
    omega
  have G : (qK K:ℝ)^u*((qK K:ℝ)^u)^(J+B) ≤ (qK K:ℝ)^(u^2-1) := by
    rw [←pow_mul,←pow_add]

    have hh : u+u*(J+B) ≤ u^2-1 := by
      rwa [show u+u*(J+B)=(J+B+1)*u by ring]
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ qK K by omega)) hh
  rw [div_le_div_iff₀ (pow_pos qf _) (pow_pos Nq _),one_mul, mul_assoc,←pow_add]
  exact (mul_le_mul (hc'.trans (by exact_mod_cast cu))
    (pow_le_pow_left₀ Nq.le (by exact_mod_cast bPow) _) (by positivity) (by positivity)).trans G

end
end SuperPolyChar2.Gap
