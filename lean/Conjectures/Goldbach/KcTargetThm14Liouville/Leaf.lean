import Mathlib
import Conjectures.Goldbach.LiouvilleReflectedMoments

section
open scoped BigOperators
open Finset
open ErdosStraus.PrimeEstimates.Mertens
namespace GoldbachRoughEuler
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
theorem primeRecip_floor_exp_le_kt {L:ℝ} (hL:1<=L) :
    (∑ p∈primesUpTo ⌊Real.exp L⌋₊,1/(p:ℝ))<=2*L:=by
  have hsub:primesUpTo ⌊Real.exp L⌋₊ ⊆Finset.Icc 1 ⌊Real.exp L⌋₊ :=by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(mem_primesUpTo.mp hp).1.one_lt.le,(mem_primesUpTo.mp hp).2⟩
  calc
    ∑ p∈primesUpTo ⌊Real.exp L⌋₊,1/(p:ℝ)<= ∑ p∈Finset.Icc 1 ⌊Real.exp L⌋₊,1/(p:ℝ):=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _=(harmonic ⌊Real.exp L⌋₊ : ℝ):=by
      rw [harmonic_eq_sum_Icc]
      simp [one_div]
    _<=1+Real.log (Real.exp L):=harmonic_floor_le_one_add_log _
      (Real.one_le_exp (zero_le_one.trans hL))
    _<=2*L:=by rw [Real.log_exp];linarith
theorem localWeight_nonneg_kt {E M p:ℕ} (hp:1<=p) : 0<=localWeight E M p:=by
  have hpR:(1:ℝ)<=(p:ℝ):=by exact_mod_cast hp
  unfold localWeight
  split_ifs
  · positivity
  · exact div_nonneg zero_le_one (by linarith)
  · exact div_nonneg (by linarith) (sq_nonneg _)
theorem localWeight_two_le_kt {E M:ℕ} : localWeight E M 2<=2:=by
  unfold localWeight
  split_ifs <;> norm_num
theorem localWeight_le_reciprocal_add_two_kt {E M p:ℕ} (hp:p.Prime) :
    localWeight E M p<=1/(p:ℝ)+4/(p:ℝ)^2+(if p=2 then (2:ℝ) else 0):=by
  by_cases h2:p=2
  · subst h2
    rw [ite_eq_left rfl]
    have h:=localWeight_two_le_kt (E:=E) (M:=M)
    have h1:(0:ℝ)<=1/((2:ℕ):ℝ)+4/((2:ℕ):ℝ)^2:=by positivity
    linarith
  · rw [ite_eq_right h2,add_zero]
    exact localWeight_le_reciprocal_add (by have:=hp.two_le;omega)
set_option maxHeartbeats 1000000 in
theorem guarded_rounded_cutoff_saving_kt {C:ℝ} (hC:0<=C) :
    ∃ K:ℝ,0< K/\ ∀ (x h d E M:ℕ),2≤ Real.log (x:ℝ)->0< x->
      0< h->0< d->0< E->0< M->((h*d:ℕ):ℝ)<=(x:ℝ)^C->
      let L:=(Real.log (x:ℝ))^(3/10:ℝ)
      let R:= ⌈10*L⌉₊+1
      let S:=(primesUpTo (GoldbachTypeI.q1n x)).filter (fun p ↦ ¬ p∣h)
      |∑ T∈(Finset.range (R+1)).biUnion (fun k ↦ S.powersetCard k),
        if (∏ p∈T,p).Coprime d then (-1:ℝ)^T.card*density E ((∏ p∈T,p)*M) else 0| <=
        density E M*(K*Real.log (Real.log (x:ℝ))/L):=by
  obtain ⟨A,hA0,hA⟩ :=mertensSecond_uniform_abs
  let Q:ℝ:=4*(∑' n:ℕ,1/(n:ℝ)^2)+2
  let W:ℝ:=2*Q
  let V:ℝ:=2*A+C/Real.log 2+1/2
  refine ⟨Real.exp V+2*Real.exp W,by positivity, ?_⟩
  intro x h d E M hx hx0 hh hd hE hM hBound
  let L:=(Real.log (x:ℝ))^(3/10:ℝ)
  let R:= ⌈10*L⌉₊+1
  let z:=Real.exp L
  let S:=(primesUpTo ⌊z⌋₊).filter (fun p ↦ ¬ p∣h)
  let S' :=S.filter (fun p ↦ p.Coprime d)
  let w:=localWeight E M
  have hL:1<=L:=Real.one_le_rpow (by linarith) (by norm_num)
  have hz:2<=z:=by
    have h:=Real.add_one_le_exp L
    linarith
  have hlogx:(0:ℝ)< Real.log (x:ℝ):=by linarith
  have hloglogx:(1:ℝ)/2<=Real.log (Real.log (x:ℝ)):=by
    have hl:=Real.one_sub_inv_le_log_of_pos hlogx
    have hi:=one_div_le_one_div_of_le (by norm_num:(0:ℝ)<2) hx
    rw [one_div,one_div] at hi
    linarith
  have hSP : ∀ p∈S,p.Prime:=fun p hp ↦ (mem_primesUpTo.mp (Finset.mem_filter.mp hp).1).1
  have hSP' : ∀ p∈S',p.Prime:=fun p hp ↦ hSP p (Finset.mem_filter.mp hp).1
  have hw : ∀ p∈S',0≤ w p:=fun p hp ↦ localWeight_nonneg_kt (hSP' p hp).one_lt.le
  have hS3 : ∀ p∈S'.erase 2,3≤ p:=by
    intro p hp
    have hne:=Finset.ne_of_mem_erase hp
    have h2:=(hSP' p (Finset.mem_of_mem_erase hp)).two_le
    omega
  have hRecip:(∑ p∈S',1/(p:ℝ))<=2*L:=
    (Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      (fun _ _ _ ↦ by positivity)).trans (primeRecip_floor_exp_le_kt hL)
  have hs:Summable (fun n:ℕ ↦ 1/(n:ℝ)^2):=Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsq:=hs.sum_le_tsum S' (fun _ _ ↦ by positivity)
  have hite:(∑ p∈S',(if p=2 then (2:ℝ) else 0))<=2:=by
    rw [Finset.sum_ite_eq']
    split_ifs <;> norm_num
  have hMass : ∑ p∈S',w p<=2*L+Q:=by
    calc
      ∑ p∈S',w p<= ∑ p∈S',(1/(p:ℝ)+4/(p:ℝ)^2+(if p=2 then (2:ℝ) else 0)):=
        Finset.sum_le_sum fun p hp ↦ localWeight_le_reciprocal_add_two_kt (hSP' p hp)
      _=(∑ p∈S',1/(p:ℝ))+4*(∑ p∈S',1/(p:ℝ)^2)+ ∑ p∈S',(if p=2 then (2:ℝ) else 0):=by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.mul_sum];congr 2
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      _<=2*L+Q:=by dsimp [Q];linarith
  have hDepth:10*L<=(R:ℝ)+1:=by
    have h:=Nat.le_ceil (10*L)
    dsimp [R]
    push_cast
    linarith
  have hTr:=signed_truncation_at_rough_depth S' w hw R (by linarith:0<=L) hMass hDepth
  have hEq:S' =(primesUpTo ⌊z⌋₊).filter (fun p ↦ p.Coprime (h*d)):=by
    ext p
    simp only [S',S,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp,hnh⟩,hpd⟩
      have hpP:=(mem_primesUpTo.mp hp).1
      exact ⟨hp,Nat.coprime_mul_iff_right.mpr ⟨hpP.coprime_iff_not_dvd.mpr hnh,hpd⟩⟩
    · rintro ⟨hp,hpd⟩
      have hpP:=(mem_primesUpTo.mp hp).1
      have hv:=Nat.coprime_mul_iff_right.mp hpd
      exact ⟨⟨hp,hpP.coprime_iff_not_dvd.mp hv.1⟩,hv.2⟩
  have hMertens:=surviving_prime_lower hA hx (by exact_mod_cast hx0) hC (Nat.mul_pos hh hd) hBound hz
  rw [<-hEq] at hMertens
  have hsplit:(∑ p∈S',1/(p:ℝ))<=1/2+ ∑ p∈S'.erase 2,1/(p:ℝ):=by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_erase_subset 2 S')
      (fun _ _ _ ↦ by positivity)).trans ?_
    rw [Finset.sum_insert (Finset.notMem_erase 2 S')]
    norm_num
  have hMertens' : Real.log (Real.log z)-(V+Real.log (Real.log (Real.log (x:ℝ))))<=
      ∑ p∈S'.erase 2,1/(p:ℝ):=by dsimp [V];linarith
  have hProd:=signed_product_le_mertens (E:=E) (M:=M) (S'.erase 2) hS3 (by linarith:1< z) hMertens'
  dsimp [z] at hProd
  rw [Real.log_exp,Real.exp_add,Real.exp_log (by linarith)] at hProd
  have hErase0:0<= ∏ p∈S'.erase 2,(1-w p):=Finset.prod_nonneg fun p hp ↦
    sub_nonneg.mpr (localWeight_bounds (E:=E) (M:=M) (hS3 p hp)).2.2.le
  have hAbsP : |∏ p∈S',(1-w p)| <= ∏ p∈S'.erase 2,(1-w p):=by
    by_cases h2:2∈S'
    · rw [<-Finset.mul_prod_erase S' (fun p ↦ 1-w p) h2,abs_mul,abs_of_nonneg hErase0]
      have h0:=hw 2 h2
      have h1:w 2<=2:=localWeight_two_le_kt
      exact mul_le_of_le_one_left hErase0 (abs_le.mpr ⟨by linarith,by linarith⟩)
    · rw [Finset.erase_eq_of_notMem h2] at hErase0 ⊢
      exact (abs_of_nonneg hErase0).le
  have hErr:Real.exp (W-L)<=2*Real.exp W* Real.log (Real.log (x:ℝ))/L:=by
    rw [Real.exp_sub]
    have hLpos:0< L:=by linarith
    apply (div_le_div_iff₀ (Real.exp_pos _) hLpos).mpr
    have hLE:L<=Real.exp L:=(le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp L)
    have hexp:0< Real.exp W:=Real.exp_pos _
    calc
      Real.exp W*L<=Real.exp W*Real.exp L:=mul_le_mul_of_nonneg_left hLE hexp.le
      _<=(2*Real.exp W*Real.log (Real.log (x:ℝ)))*Real.exp L:=by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        nlinarith [mul_nonneg hexp.le (show 0<=2*Real.log (Real.log (x:ℝ))-1 by linarith)]
  have hden:0<=density E M:=by unfold density;positivity
  have hSum:(∑ T∈(Finset.range (R+1)).biUnion (fun k ↦ S.powersetCard k),
      if (∏ p∈T,p).Coprime d then (-1:ℝ)^T.card*density E ((∏ p∈T,p)*M) else 0)=
        density E M * ∑ T∈S'.powerset with T.card<=R, ∏ p∈T, -w p:=by
    simp_rw [Nat.coprime_prod_left_iff]
    rw [<-Finset.sum_filter,powersetCard_filter_guard,Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have ht:=Finset.mem_powerset.mp ((Finset.mem_filter.mp hT).1)
    rw [density_mul_squarefree_product hE hM T (fun p hp ↦ hSP' p (ht hp))]
    have hp:(∏ p∈T, -w p)= ∏ p∈T,(-1:ℝ)*w p:=by
      exact Finset.prod_congr rfl fun p _ ↦ by ring
    rw [hp,Finset.prod_mul_distrib,Finset.prod_const]
    dsimp [w]
    ring
  change |∑ T∈(Finset.range (R+1)).biUnion (fun k ↦ S.powersetCard k),
      if (∏ p∈T,p).Coprime d then (-1:ℝ)^T.card*density E ((∏ p∈T,p)*M) else 0| <=
        density E M*((Real.exp V+2*Real.exp W)*Real.log (Real.log (x:ℝ))/L)
  rw [hSum,abs_mul,abs_of_nonneg hden]
  refine mul_le_mul_of_nonneg_left ?_ hden
  calc
    |∑ T∈S'.powerset with T.card<=R, ∏ p∈T, -w p|
        <= |(∑ T∈S'.powerset with T.card<=R, ∏ p∈T, -w p)-(∏ p∈S',(1-w p))| +
          |∏ p∈S',(1-w p)| :=by
      simpa only [sub_add_cancel] using
        abs_add_le ((∑ T∈S'.powerset with T.card<=R, ∏ p∈T, -w p)-(∏ p∈S',(1-w p)))
          (∏ p∈S',(1-w p))
    _<=Real.exp (W-L)+(Real.exp V*Real.log (Real.log (x:ℝ)))/L:=
      (add_le_add) hTr (hAbsP.trans hProd)
    _<=2*Real.exp W*Real.log (Real.log (x:ℝ))/L+(Real.exp V*Real.log (Real.log (x:ℝ)))/L:=
      (add_le_add) hErr le_rfl
    _=_:=by ring
end GoldbachRoughEuler
end

section
noncomputable section
open Finset
namespace GoldbachOffline.BlueRoughAbs
open GoldbachRoughEuler
open GoldbachOffline.BlueD2SignedBoundary (roughSubsets roughDepth)
open GoldbachOffline.PrimePowerMark (eulerFactor_mul_prod_of_dvd)
open ErdosStraus.PrimeEstimates.Mertens
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
theorem unsigned_density_kt :
    ∃ K:ℝ,0< K/\ ∀ (x h E M:ℕ),2≤ Real.log (x:ℝ)->0< E->0< M->
      (∑ R∈roughSubsets x h,density E ((∏ p∈R,p)*M))<=
        density E M*(K*(Real.log (x:ℝ))^(3/10:ℝ)):=by
  obtain ⟨A,hA0,hA⟩ :=mertensSecond_uniform_abs
  let C:=A+4*(∑' n:ℕ,1/(n:ℝ)^2)+2
  refine ⟨Real.exp C,Real.exp_pos _,?_⟩
  intro x h E M hx hE hM
  let S:=pool x h
  let L:=(Real.log (x:ℝ))^(3/10:ℝ)
  let Z:=Real.exp L
  let w:=localWeight E M
  have hL:1<=L:=Real.one_le_rpow (by linarith) (by norm_num)
  have hZ:2<=Z:=by
    have:=Real.add_one_le_exp L
    linarith
  have hP : ∀ p∈S,p.Prime:=fun _ hp=>pool_prime hp
  have hw : ∀ p∈S,0≤w p:=by
    intro p hp
    have h2:(2:ℝ)<=(p:ℝ):=by exact_mod_cast (hP p hp).two_le
    have b:0<(p:ℝ)-1:=by linarith
    change 0<=localWeight E M p
    unfold localWeight
    split_ifs
    · positivity
    · exact div_nonneg zero_le_one b.le
    · exact div_nonneg (by positivity) (by positivity)
  have hwle : ∀ p∈S,w p<=1/(p:ℝ)+4/(p:ℝ)^2+(if p=2 then (2:ℝ) else 0):=by
    intro p hp
    by_cases h2:p=2
    · subst h2
      rw [ite_eq_left rfl]
      have h0:localWeight E M 2<=2:=by
        unfold localWeight
        split_ifs <;> norm_num
      have h1:(0:ℝ)<=1/((2:ℕ):ℝ)+4/((2:ℕ):ℝ)^2:=by positivity
      change localWeight E M 2<=_
      linarith only [h0,h1]
    · rw [ite_eq_right h2,add_zero]
      have h3:3<=p:=by
        have:=(hP p hp).two_le
        omega
      exact localWeight_le_reciprocal_add h3
  have hrecip:(∑ p∈S,1/(p:ℝ))<=Real.log L+A:=by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by positivity)).trans ?_
    have h:=(abs_le.mp (hA Z hZ)).2
    change (∑ p∈primesUpTo ⌊Z⌋₊,1/(p:ℝ))-Real.log (Real.log Z)<=A at h
    rw [show Real.log Z=L from Real.log_exp L] at h
    change (∑ p∈primesUpTo ⌊Z⌋₊,1/(p:ℝ))<=_
    linarith only [h]
  have hP2:(∑ p∈S,1/(p:ℝ)^2)<=∑' n:ℕ,1/(n:ℝ)^2:=
    (Real.summable_one_div_nat_pow.mpr (by norm_num:1<(2:ℕ))).sum_le_tsum S (fun _ _=>by positivity)
  have hextra:(∑ p∈S,(if p=2 then (2:ℝ) else 0))<=2:=by
    rw [sum_ite_eq']
    split_ifs <;> norm_num
  have hmass:(∑ p∈S,w p)<=Real.log L+C:=by
    calc
      _<= ∑ p∈S,(1/(p:ℝ)+4/(p:ℝ)^2+(if p=2 then (2:ℝ) else 0)):=sum_le_sum hwle
      _=(∑ p∈S,1/(p:ℝ))+4*(∑ p∈S,1/(p:ℝ)^2)+(∑ p∈S,(if p=2 then (2:ℝ) else 0)):=by
        rw [sum_add_distrib,sum_add_distrib,mul_sum]
        congr 2
        apply sum_congr rfl
        intro p _
        ring
      _<=_:=by dsimp [C];linarith only [hrecip,hP2,hextra]
  have hprod:(∏ p∈S,(1+w p))<=Real.exp C*L:=by
    calc
      _<= ∏ p∈S,Real.exp (w p):=
        prod_le_prod₀ (fun p hp=>by have:=hw p hp;linarith)
          (fun p hp=>by simpa only [add_comm] using Real.add_one_le_exp (w p))
      _=Real.exp (∑ p∈S,w p):=(Real.exp_sum _ _).symm
      _<=Real.exp (Real.log L+C):=Real.exp_le_exp.mpr hmass
      _=_:=by rw [Real.exp_add,Real.exp_log (by linarith),mul_comm]
  have hde:0<=density E M:=by unfold density;positivity
  have hsubset:roughSubsets x h⊆S.powerset:=
    fun R hR=>mem_powerset.mpr (rough_subset_pool hR)
  calc
    _<= ∑ R∈S.powerset,density E ((∏ p∈R,p)*M):=by
      apply sum_le_sum_of_subset_of_nonneg hsubset
      intro R _ _
      unfold density
      positivity
    _=density E M*(∑ R∈S.powerset,∏ p∈R,w p):=by
      rw [mul_sum]
      exact sum_congr rfl (fun R hR=>
        density_mul_squarefree_product hE hM R (fun p hp=>hP p (mem_powerset.mp hR hp)))
    _=density E M*(∏ p∈S,(1+w p)):=by rw [<-prod_one_add]
    _<=_:=mul_le_mul_of_nonneg_left hprod hde
end GoldbachOffline.BlueRoughAbs
end
end
