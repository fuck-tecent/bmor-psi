import Conjectures.Goldbach.FareyHyperbolaRectangles
import Mathlib
import Mathlib.Tactic
import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.ExponentialSums.VanDerCorputPart1
import Conjectures.Cuts.Taskaff37cc2582121318628cf4b
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack39
import Conjectures.Cuts.Task31e1f893f221331ee19710f3
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack03

-- SwitchedDivisorRectangle
section
open Finset Real
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace YoungWu

noncomputable def hurwitzSwitchedCount (q : ℕ) (c : ℤ) (k₀ k₁ u₀ u₁ : ℕ) : ℝ :=
  ∑ k∈Icc k₀ k₁,∑ u∈Icc u₀ u₁,if k.Coprime q ∧ (k:ZMod q)*u=(c:ZMod q) then 1 else 0

private theorem indicator {q : ℕ} [NeZero q] (c : ℤ) (k u : ℕ) :
    (if k.Coprime q ∧ (k:ZMod q)*u=(c:ZMod q) then (1:ℂ) else 0) =
      (q:ℂ)⁻¹ * ∑ m : ZMod q,ZMod.stdAddChar (m*(u:ZMod q))*
        reciprocalPhase q (-(m.val*c)) (k:ZMod q) := by
  by_cases hk : k.Coprime q
  · have ku:=(ZMod.isUnit_iff_coprime k q).mpr hk
    have one:=ZMod.coe_mul_inv_eq_one k hk
    let x:ZMod q:=(u:ZMod q)-(c:ZMod q)*(k:ZMod q)⁻¹
    have hit : (k:ZMod q)*u=(c:ZMod q) ↔ x=0 := by
      dsimp only [x];rw [sub_eq_zero];constructor
      · intro e;rw [←e,mul_right_comm,one,one_mul]
      · intro e;rw [e,mul_left_comm,one,mul_one]
    have phase (m : ZMod q) : ZMod.stdAddChar (m*(u:ZMod q))*reciprocalPhase q (-(m.val*c)) (k:ZMod q)=
        ZMod.stdAddChar (x*m) := by
      simp only [reciprocalPhase,ku,ite_true,←AddChar.map_add_eq_mul];push_cast
      rw [ZMod.natCast_zmod_val];congr 1;dsimp only [x];ring
    simp_rw [phase];simp only [hit]
    by_cases z:x=0
    · rw [ite_eq_left ⟨hk,z⟩];simp [z,NeZero.ne q]
    · have e : (∑ m:ZMod q,ZMod.stdAddChar (x*m))=0 := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q z)
      rw [ite_eq_right (fun h=>z h.2),e,mul_zero]
  · have nu : ¬IsUnit (k:ZMod q) := fun h=>hk ((ZMod.isUnit_iff_coprime ..).mp h)
    simp [hk,reciprocalPhase,nu]

private theorem spectrum {q : ℕ} [NeZero q] (c : ℤ) (k₀ k₁ u₀ u₁ : ℕ) :
    (hurwitzSwitchedCount q c k₀ k₁ u₀ u₁:ℂ)=(q:ℂ)⁻¹*∑ m : ZMod q,
      intervalFourier q u₀ (Icc u₀ u₁).card m*incompleteReciprocal q (-(m.val*c)) k₀ (Icc k₀ k₁).card := by
  have cast (k u:ℕ) : ((if k.Coprime q ∧ (k:ZMod q)*u=(c:ZMod q) then (1:ℝ) else 0:ℝ):ℂ)=(if k.Coprime q ∧ (k:ZMod q)*u=(c:ZMod q) then (1:ℂ) else 0) := by split <;> simp
  unfold hurwitzSwitchedCount;simp_rw [Complex.ofReal_sum,cast,indicator,←mul_sum];congr 1
  calc
    _ = ∑ k∈Icc k₀ k₁,∑ m : ZMod q,∑ u∈Icc u₀ u₁,ZMod.stdAddChar (m*(u:ZMod q))*reciprocalPhase q (-(m.val*c)) (k:ZMod q) := by
      apply sum_congr rfl;intro k _;rw [sum_comm]
    _ = _ := by
      rw [sum_comm];apply sum_congr rfl;intro m _
      simp_rw [←sum_mul,←mul_sum]
      have u:=HD8006.sum_interval_cast u₀ u₁ (fun y:ZMod q=>ZMod.stdAddChar (m*y))
      have k:=HD8006.sum_interval_cast k₀ k₁ (fun x:ZMod q=>reciprocalPhase q (-(m.val*c)) x)
      simp only [Int.cast_natCast,intervalFourier,incompleteReciprocal,u,k]

theorem hurwitz_switched_divisor_rectangle {ε : ℝ} (et : 0<ε) : ∃ C : ℝ,0<C ∧
    ∀ (q : ℕ) [NeZero q] (c : ℤ) (k₀ k₁ u₀ u₁ : ℕ),(Icc k₀ k₁).card ≤ q →
    |hurwitzSwitchedCount q c k₀ k₁ u₀ u₁-((Icc u₀ u₁).card:ℝ)*(HD8006.unitCount q k₀ k₁:ℝ)/q| ≤
      C*(q:ℝ)^(1/2+ε:ℝ)*sqrt (q.gcd c.natAbs:ℝ) := by
  have e:0<ε/2:=by linarith
  obtain ⟨D,dp,lone⟩:=FareyHD8006.intervalFourier_sqrtGcd_lone e
  obtain ⟨A,ap,completion⟩:=divisors_completion_loss e
  refine ⟨D*A,mul_pos dp ap,fun q _ c k₀ k₁ u₀ u₁ short=>?_⟩
  let F:=intervalFourier q u₀ (Icc u₀ u₁).card
  let K (m:ZMod q):=incompleteReciprocal q (-(m.val*c)) k₀ (Icc k₀ k₁).card
  let d:=sqrt (q.gcd c.natAbs:ℝ)
  have qp:=NeZero.pos q
  have q0:=Nat.cast_pos (α:=ℝ).mpr qp
  have d0 : 0≤d := sqrt_nonneg _
  have cap (m:ZMod q) : ‖K m‖ ≤ sqrt (q.gcd m.val:ℝ)*(A*(q:ℝ)^(ε/2)*sqrt q*d) := by
    let n:=-(m.val*c)
    have comp:=incompleteReciprocal_norm_le_log (q:=q) n k₀ (Icc k₀ k₁).card short _
      (completeKloosterman_gcd_envelope n (fun a=>completeKloosterman_weil_zmod q a n))
    have gcd : q.gcd n.natAbs ≤ q.gcd m.val*q.gcd c.natAbs := by
      simp only [n,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ qp) (Nat.gcd_pos_of_pos_left _ qp)) (Nat.gcd_mul_right_dvd_mul_gcd ..)
    have g:=sqrt_le_sqrt (show (q.gcd n.natAbs:ℝ) ≤ (q.gcd m.val:ℝ)*(q.gcd c.natAbs:ℝ) by exact_mod_cast gcd)
    rw [sqrt_mul (Nat.cast_nonneg _)] at g
    apply comp.trans
    have pay:=completion q qp
    have h:=mul_le_mul pay (mul_le_mul_of_nonneg_left g (sqrt_nonneg _))
      (by positivity : 0 ≤ sqrt (q:ℝ)*sqrt (q.gcd n.natAbs:ℝ)) (by positivity)
    dsimp only [d]
    convert h using 1 <;> ring
  let I:=univ.erase (0:ZMod q)
  have sum : ‖∑ m∈I,F m*K m‖ ≤ (D*(q:ℝ)^(1+ε/2))*(A*(q:ℝ)^(ε/2)*sqrt q*d) := by
    apply (norm_sum_le ..).trans
    simp only [norm_mul]
    apply (sum_le_sum (fun m (_:m∈I)=>mul_le_mul_of_nonneg_left (cap m) (norm_nonneg (F m)))).trans
    let Z:=A*(q:ℝ)^(ε/2)*sqrt q*d
    change (∑ m∈I,‖F m‖*(sqrt (q.gcd m.val:ℝ)*Z))≤_
    simp_rw [←mul_assoc _ _ Z];rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (lone q u₀ (Icc u₀ u₁).card) (by positivity)
  have spec:=spectrum (q:=q) c k₀ k₁ u₀ u₁
  change _=(q:ℂ)⁻¹*∑ m : ZMod q,F m*K m at spec
  have zero : F 0*K 0=((Icc u₀ u₁).card:ℂ)*(HD8006.unitCount q k₀ k₁:ℂ) := by
    simpa only [F,K,ZMod.val_zero,Int.natCast_zero,zero_mul,neg_zero] using HD8006.zero_mode (q:=q) 0 k₀ k₁ u₀ u₁
  rw [←sum_erase_add _ _ (mem_univ (0:ZMod q)),zero,mul_add] at spec
  have id : ((hurwitzSwitchedCount q c k₀ k₁ u₀ u₁-(Icc u₀ u₁).card*(HD8006.unitCount q k₀ k₁:ℝ)/q:ℝ):ℂ) =
      (q:ℂ)⁻¹*∑ m∈I,F m*K m := by push_cast;linear_combination spec
  rw [←Real.norm_eq_abs,←Complex.norm_real,id,norm_mul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left sum (inv_nonneg.mpr q0.le)).trans_eq
  rw [sqrt_eq_rpow,show 1+(ε/2:ℝ)=1+ε/2 by rfl,rpow_add q0 1 (ε/2),rpow_one,rpow_add q0 (1/2) ε,
    show (q:ℝ)^ε=(q:ℝ)^(ε/2)*(q:ℝ)^(ε/2) by rw [←rpow_add q0];congr 1;ring]
  dsimp only [d];field_simp
end YoungWu
end

-- WuCommonFactor
section
open Finset Real

namespace YoungWu

private theorem common_residue_count {p : ℕ} [NeZero p] (N : ℕ) (r : ZMod p) :
    ((Icc 1 N).filter (fun n : ℕ => (n:ZMod p)=r)).card ≤ N/p+1 := by
  classical
  have bound : ((Icc 1 N).filter (fun n : ℕ => (n:ZMod p)=r)).card ≤ (range (N/p+1)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n/p)
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
    · intro n hn m hm h
      have e := congrArg ZMod.val ((mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm)
      simp only [ZMod.val_natCast] at e
      change n/p=m/p at h
      calc
        n = n % p+p*(n/p) := (Nat.mod_add_div ..).symm
        _ = m % p+p*(m/p) := by rw [h,e]
        _ = m := Nat.mod_add_div ..
  simpa using bound

end YoungWu
end

-- SwitchedAdditiveReciprocity
section
open Finset Real
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace YoungWu

noncomputable def hurwitzCirclePhase (x : ℝ) := Complex.exp (2*Real.pi*(x:ℂ)*Complex.I)

private theorem std_int (q : ℕ) [NeZero q] (n : ℤ) :
    ZMod.stdAddChar (n:ZMod q)=hurwitzCirclePhase ((n:ℝ)/q) := by
  rw [ZMod.stdAddChar_coe];unfold hurwitzCirclePhase;congr 1;push_cast;ring

end YoungWu
end

-- CriticalCurvedCount
section
open Real Finset
open scoped Classical
namespace YoungWu

noncomputable def hurwitzCriticalColumn (q:ℕ) (c:ℤ) (k u:ℕ):ℝ:=
  ∑v∈Icc 1 u,if k.Coprime q ∧ (k:ZMod q)*v=(c:ZMod q) then 1 else 0

noncomputable def hurwitzCriticalColumnMean (q k u:ℕ):ℝ:=
  if k.Coprime q then (u:ℝ)/q else 0

private theorem column_mono (q:ℕ) (c:ℤ) (k:ℕ) {a b:ℕ} (h:a≤b):
    hurwitzCriticalColumn q c k a≤hurwitzCriticalColumn q c k b:=by
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h)
  intro v _ _;split <;> norm_num

private theorem mean_mono (q k:ℕ) {a b:ℕ} (h:a≤b):
    hurwitzCriticalColumnMean q k a≤hurwitzCriticalColumnMean q k b:=by
  dsimp only [hurwitzCriticalColumnMean];split <;> gcongr

private theorem mean_eq (q a b u:ℕ):
    (∑k∈Ioc a b,hurwitzCriticalColumnMean q k u)=
      (u:ℝ)*(HD8006.unitCount q (a+1) b:ℝ)/q:=by
  simp only [hurwitzCriticalColumnMean,HD8006.unitCount,←Icc_add_one_left_eq_Ioc,←sum_filter,
    sum_const,nsmul_eq_mul];ring

private theorem count_eq (q a b u:ℕ) (c:ℤ):
    (∑k∈Ioc a b,hurwitzCriticalColumn q c k u)=hurwitzSwitchedCount q c (a+1) b 1 u:=by
  simp only [hurwitzSwitchedCount,hurwitzCriticalColumn,Icc_add_one_left_eq_Ioc]

private theorem consecutive (A:ℕ→ℕ) (m:Monotone A) (n:ℕ) (f:ℕ→ℝ):
    (∑k∈Ioc (A 0) (A n),f k)=∑j∈range n,∑k∈Ioc (A j) (A (j+1)),f k:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [sum_range_succ,←ih]
    exact (sum_Ioc_consecutive f (m (Nat.zero_le _)) (m (Nat.le_succ _))).symm

theorem hurwitz_critical_curved_count {ε:ℝ} (ee:0<ε):
    ∃C:ℝ,0<C ∧ ∀(q:ℕ) [NeZero q] (c:ℤ) (A F:ℕ→ℕ) (J L:ℕ),Monotone A→Antitone F→
    L≤q→(∀j∈range J,A (j+1)-A j≤L)→
    |∑k∈Ioc (A 0) (A J),(hurwitzCriticalColumn q c k (F k)-hurwitzCriticalColumnMean q k (F k))|≤
      J*(C*(q:ℝ)^(1/2+ε:ℝ)*sqrt (q.gcd c.natAbs:ℝ))+
      (L:ℝ)*((F (A 0):ℝ)-F (A J))/q:=by
  obtain ⟨C,cp,rect⟩:=hurwitz_switched_divisor_rectangle ee
  refine ⟨C,cp,?_⟩
  intro q _ c A F J L am fm lq lens
  let E:=C*(q:ℝ)^(1/2+ε:ℝ)*sqrt (q.gcd c.natAbs:ℝ)
  let X:=fun k v=>hurwitzCriticalColumn q c k v
  let Y:=hurwitzCriticalColumnMean q
  have qp:0<(q:ℝ):=Nat.cast_pos.mpr (NeZero.pos _)
  have each (j:ℕ) (hj:j∈range J):
      |∑k∈Ioc (A j) (A (j+1)),(X k (F k)-Y k (F k))|≤
        E+(L:ℝ)*((F (A j):ℝ)-F (A (j+1)))/q:=by
    let a:=A j;let b:=A (j+1);let I:=Ioc a b
    have ab:a≤b:=am (Nat.le_succ _)
    have len:I.card≤L:=by simpa only [I,Nat.card_Ioc] using lens j hj
    have len':(Icc (a+1) b).card≤q:=by simpa only [Icc_add_one_left_eq_Ioc] using len.trans lq
    have re (v:ℕ):|(∑k∈I,X k v)-(∑k∈I,Y k v)|≤E:=by
      rw [show (∑k∈I,X k v)=_ from count_eq q a b v c,show (∑k∈I,Y k v)=_ from mean_eq q a b v]
      simpa only [Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_id] using rect q c (a+1) b 1 v len'
    have du:(∑k∈I,Y k (F a))-(∑k∈I,Y k (F b))≤(L:ℝ)*((F a:ℝ)-F b)/q:=by
      rw [show (∑k∈I,Y k (F a))=_ from mean_eq q a b _,show (∑k∈I,Y k (F b))=_ from mean_eq q a b _]
      have unit:(HD8006.unitCount q (a+1) b:ℝ)≤L:=by
        exact_mod_cast (card_filter_le .. |>.trans (show (Icc (a+1) b).card≤L by simpa only [Icc_add_one_left_eq_Ioc] using len))
      rw [←sub_div,←sub_mul,mul_comm]
      gcongr;exact sub_nonneg.mpr (Nat.cast_le.mpr (fm ab))
    have point (k:ℕ) (hk:k∈I):F b≤F k ∧ F k≤F a:=⟨fm (mem_Ioc.mp hk).2,fm (mem_Ioc.mp hk).1.le⟩
    have xu: (∑k∈I,X k (F k))≤∑k∈I,X k (F a):=sum_le_sum (fun k hk=>column_mono _ _ _ (point k hk).2)
    have xl: (∑k∈I,X k (F b))≤∑k∈I,X k (F k):=sum_le_sum (fun k hk=>column_mono _ _ _ (point k hk).1)
    have yu: (∑k∈I,Y k (F k))≤∑k∈I,Y k (F a):=sum_le_sum (fun k hk=>mean_mono _ _ (point k hk).2)
    have yl: (∑k∈I,Y k (F b))≤∑k∈I,Y k (F k):=sum_le_sum (fun k hk=>mean_mono _ _ (point k hk).1)
    change |∑k∈I,(X k (F k)-Y k (F k))|≤E+(L:ℝ)*((F a:ℝ)-F b)/q
    rw [sum_sub_distrib,abs_le];constructor
    · linarith only [xl,yu,du,(abs_le.mp (re (F b))).1]
    · linarith only [xu,yl,du,(abs_le.mp (re (F a))).2]
  rw [consecutive A am]
  apply (Finset.abs_sum_le_sum_abs ..).trans ((sum_le_sum each).trans_eq ?_)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←Finset.sum_div,←Finset.mul_sum]
  rw [sum_range_sub',card_range]

end YoungWu
end

-- CriticalPhysicalRow
section
open Real Finset
open scoped Classical
namespace YoungWu

noncomputable def hurwitzCriticalUpper (u:ℕ) (t:ℤ) (k:ℕ):ℕ:=
  min u (t.toNat / max 1 k)

private theorem upper_anti (u:ℕ) (t:ℤ):Antitone (hurwitzCriticalUpper u t):=by
  intro a b ab;apply min_le_min_left
  exact Nat.div_le_div_left (max_le_max_left _ ab) (by omega)

private theorem upper_iff {u k v:ℕ} {t:ℤ} (kp:0<k) (vp:0<v):
    v≤hurwitzCriticalUpper u t k ↔ v≤u ∧ (k:ℤ)*v≤t:=by
  simp only [hurwitzCriticalUpper,le_min_iff,max_eq_right (show 1≤k by omega),Nat.le_div_iff_mul_le kp,Nat.mul_comm v k]
  have pos:0<k*v:=Nat.mul_pos kp vp
  rw [←Nat.cast_mul];omega

private theorem upper_column_eq {q k u:ℕ} (c t:ℤ) (kp:0<k):
    hurwitzCriticalColumn q c k (hurwitzCriticalUpper u t k)=
      ∑v∈Icc 1 u,if k.Coprime q ∧ (k:ZMod q)*v=(c:ZMod q) ∧ (k:ℤ)*v≤t then 1 else 0:=by
  let F:=hurwitzCriticalUpper u t k
  have s:Icc 1 F=(Icc 1 u).filter (fun v:ℕ=>(k:ℤ)*v≤t):=by
    ext v
    by_cases vp:0<v
    · simp only [mem_Icc,mem_filter,upper_iff (k:=k) (u:=u) (t:=t) kp vp,show 1≤v from vp,true_and,F]
    · have z:v=0:=by omega
      simp [z]
  rw [hurwitzCriticalColumn,show Icc 1 (hurwitzCriticalUpper u t k)=_ from s,sum_filter]
  apply sum_congr rfl;intro v _
  by_cases a:(k:ℤ)*v≤t <;> simp [a]

theorem hurwitz_critical_physical_prefix {ε:ℝ} (ee:0<ε):
    ∃C:ℝ,0<C ∧ ∀(q:ℕ) [NeZero q] (c t:ℤ) (a b u J L:ℕ),a≤b→b≤a+J*L→L≤q→
    |(∑k∈Ioc a b,∑v∈Icc 1 u,
        if k.Coprime q ∧ (k:ZMod q)*v=(c:ZMod q) ∧ (k:ℤ)*v≤t then (1:ℝ) else 0)-
      (∑k∈Ioc a b,hurwitzCriticalColumnMean q k (hurwitzCriticalUpper u t k))|≤
      J*(C*(q:ℝ)^(1/2+ε:ℝ)*sqrt (q.gcd c.natAbs:ℝ))+(L:ℝ)*u/q:=by
  obtain ⟨C,cp,cv⟩:=hurwitz_critical_curved_count ee
  refine ⟨C,cp,?_⟩
  intro q _ c t a b u J L ab bj lq
  let A:=fun j:ℕ=>min b (a+j*L)
  have am:Monotone A:=fun _ _ h=>min_le_min_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  have a0:A 0=a:=by simp [A,ab]
  have aj:A J=b:=min_eq_left bj
  have lens (j:ℕ) (_:j∈range J):A (j+1)-A j≤L:=by
    dsimp only [A];rw [Nat.add_mul,one_mul];omega
  have h:=cv q c A (hurwitzCriticalUpper u t) J L am (upper_anti u t) lq lens
  rw [a0,aj,sum_sub_distrib] at h
  have same:(∑k∈Ioc a b,hurwitzCriticalColumn q c k (hurwitzCriticalUpper u t k))=
    ∑k∈Ioc a b,∑v∈Icc 1 u,if k.Coprime q ∧ (k:ZMod q)*v=(c:ZMod q) ∧ (k:ℤ)*v≤t then (1:ℝ) else 0:=by
    apply sum_congr rfl;intro k hk;exact upper_column_eq c t (Nat.zero_lt_of_lt (mem_Ioc.mp hk).1)
  rw [←same]
  apply h.trans;gcongr
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (min_le_left ..))

end YoungWu
end

-- RADivisor
section
open Real Finset Filter
open scoped ContDiff Topology

namespace YoungWu.Angle.RA

noncomputable def Wreal (x : ℝ) : ℝ := smoothTransition (1/2-x)
noncomputable def W (x : ℝ) : ℂ := (Wreal x : ℂ)

theorem Wreal_smooth : ContDiff ℝ ∞ Wreal :=
  smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun t : ℝ => 1/2-t) by fun_prop)

theorem W_smooth : ContDiff ℝ ∞ W := Complex.ofRealCLM.contDiff.comp Wreal_smooth

theorem Wreal_range (x : ℝ) : 0 ≤ Wreal x ∧ Wreal x ≤ 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem Wreal_antitone : Antitone Wreal :=
  fun _ _ h => smoothTransition.monotone (sub_le_sub_left h _)

theorem W_norm (x : ℝ) : ‖W x‖ ≤ 1 := by
  rw [W, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Wreal_range x).1]
  exact (Wreal_range x).2

theorem W_one {x : ℝ} (h : x ≤ -(1/2)) : W x = 1 := by
  rw [W, Wreal, smoothTransition.one_of_one_le (by linarith : 1 ≤ 1/2-x), Complex.ofReal_one]

theorem W_zero {x : ℝ} (h : 1/2 ≤ x) : W x = 0 := by
  rw [W, Wreal, smoothTransition.zero_of_nonpos (by linarith : 1/2-x ≤ 0), Complex.ofReal_zero]

theorem half_le_log_two : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [log_inv] at h
  linarith

theorem W_zero_log {x : ℝ} (h : log 2 ≤ x) : W x = 0 :=
  W_zero (half_le_log_two.trans h)

theorem transition_pair (x : ℝ) : smoothTransition x + smoothTransition (1-x) = 1 := by
  rw [smoothTransition, smoothTransition, sub_sub_cancel, add_comm (expNegInvGlue (1-x)) (expNegInvGlue x), ← add_div,
      div_self (smoothTransition.pos_denom x).ne']

theorem W_pair (x : ℝ) : W x + W (-x) = 1 := by
  rw [W, W, Wreal, Wreal, ← Complex.ofReal_add, show 1/2 - -x = 1-(1/2-x) by ring,
    transition_pair, Complex.ofReal_one]

theorem sum_mirror (n : ℕ) (f : ℕ → ℂ) :
    (∑ d ∈ n.divisors, f d) = ∑ d ∈ n.divisors, f (n/d) :=
  (Nat.sum_divisorsAntidiagonal (n := n) (fun a _ => f a)).symm.trans
    (Nat.sum_divisorsAntidiagonal' (n := n) (fun a _ => f a))

theorem W_divisors (n : ℕ) :
    2 * (∑ d ∈ n.divisors, W (2*log d-log n)) = (n.divisors.card : ℂ) := by
  let f (d : ℕ) := W (2*log d-log n)
  calc
    _ = (∑ d ∈ n.divisors, f d) + ∑ d ∈ n.divisors, f (n/d) := by
      rw [two_mul, ← sum_mirror n f]
    _ = ∑ _ ∈ n.divisors, (1:ℂ) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro d hd
      have dv := (Nat.mem_divisors.mp hd).1
      have np := (Nat.mem_divisors.mp hd).2
      have dp := Nat.pos_of_mem_divisors hd
      have dr : ((n/d:ℕ):ℝ) = (n:ℝ)/d := by
        rw [eq_div_iff (by positivity), ← Nat.cast_mul, Nat.div_mul_cancel dv]
      dsimp only [f]
      rw [dr, log_div (by positivity) (by positivity),
        show 2*(log n-log d)-log n = -(2*log d-log n) by ring, W_pair]
    _ = _ := by simp

end YoungWu.Angle.RA

namespace YoungWu.Angle.RA

def UpperTail (F : ℝ → ℂ) (U : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ 5 → ∀ x : ℝ, ‖iteratedDeriv n F x‖ ≤ U * exp (-(17/20)*x)

def LeftTail (F : ℝ → ℂ) (V : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ 5 → ∀ x : ℝ,
    ‖iteratedDeriv n F x - (if n = 0 then 2 else 0)‖ ≤ V * exp ((17/40)*x)

theorem W_upper :
    ∃ U : ℝ, 0 < U ∧ UpperTail W U := by
  have h (n : ℕ) : ∃ C : ℝ, ∀ x ∈ Set.Icc (-(1/2):ℝ) (1/2), ‖iteratedDeriv n W x‖ ≤ C := by
    have r : ContDiff ℝ n W := W_smooth.of_le (mod_cast le_top)
    exact isCompact_Icc.exists_bound_of_continuousOn r.continuous_iteratedDeriv'.continuousOn
  choose A ha using h
  let D := 1+∑ n ∈ range 6, |A n|
  have one : 1 ≤ D := le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
  have dp : 0 < D := lt_of_lt_of_le zero_lt_one one
  refine ⟨D * exp (17/40), by positivity, ?_⟩
  intro n hn x
  rcases le_or_gt x (1/2) with le|gt
  · have e : ‖iteratedDeriv n W x‖ ≤ D := by
      rcases le_or_gt (-(1/2)) x with lo|lo
      · exact ((ha n x ⟨lo,le⟩).trans (le_abs_self _)).trans
          ((single_le_sum (f := fun j => |A j|) (fun _ _ => abs_nonneg _)
            (mem_range.mpr (by omega : n < 6))).trans (le_add_of_nonneg_left zero_le_one))
      have ev : W =ᶠ[𝓝 x] (fun _ => (1:ℂ)) := by
        filter_upwards [Iio_mem_nhds lo] with y hy
        exact W_one (le_of_lt hy)
      rw [ev.iteratedDeriv_eq n, iteratedDeriv_const]
      split
      · simpa only [norm_one] using one
      · rw [norm_zero]; exact dp.le
    rw [mul_assoc, ← exp_add]
    exact e.trans (le_mul_of_one_le_right dp.le (one_le_exp_iff.mpr (by linarith)))
  · have ev : W =ᶠ[𝓝 x] (fun _ => (0:ℂ)) := by
      filter_upwards [Ioi_mem_nhds gt] with y hy
      exact W_zero (le_of_lt hy)
    rw [ev.iteratedDeriv_eq n, iteratedDeriv_const, ite_self, norm_zero]
    positivity

end YoungWu.Angle.RA
end

-- RSScale
section
open Real
namespace YoungWu.Band.Split
noncomputable section

def ep (s : ℝ) (n : ℕ) : ℝ := exp (s*log n)
def small (n : ℕ) := ep (1/128) n
def shortSize (n : ℕ) := ep (-(191/128)) n
def baseSize (n : ℕ) := ep (-(5/8)) n
def bill (n : ℕ) := ep (-(33/32)) n
def off (n : ℕ) := ep (-(69/64)) n

theorem ep_pos (s : ℝ) (n : ℕ) : 0 < ep s n := exp_pos _
theorem bill_pos (n : ℕ) : 0 < bill n := exp_pos _
theorem off_pos (n : ℕ) : 0 < off n := exp_pos _
theorem small_pos (n : ℕ) : 0 < small n := exp_pos _
theorem baseSize_pos (n : ℕ) : 0 < baseSize n := exp_pos _
theorem shortSize_pos (n : ℕ) : 0 < shortSize n := exp_pos _

theorem ep_real (s : ℝ) {n : ℕ} (hn : 0 < n) : ep s n = (n:ℝ)^s := by
  rw [ep,rpow_def_of_pos (by positivity),mul_comm]

theorem ep_mul (s : ℝ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ep s (n*m) = ep s n * ep s m := by
  rw [ep,ep,ep,Nat.cast_mul,log_mul (by positivity) (by positivity),mul_add,Real.exp_add]

theorem ep_sum {s : ℝ} (hs : s < -1) : Summable (ep s) := by
  rw [← summable_nat_add_iff 1]
  apply ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hs)).congr
  exact fun n => (ep_real s (Nat.succ_pos n)).symm

theorem bill_sum : Summable bill := ep_sum (by norm_num)
theorem count_small :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card:ℝ) ≤ C * small n := by
  obtain ⟨C,hc,h⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow
    (show 0 < (1:ℝ)/128 by norm_num)
  refine ⟨C,hc,fun n => ?_⟩
  rcases eq_zero_or_pos n with rfl|hn
  · simpa using (mul_pos hc (small_pos 0)).le
  rw [small,ep_real _ hn]
  exact h n hn.ne'

variable {a m n k : ℕ}

theorem log_le_cost {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a ≤ c*b) : log a ≤ c - 1 + log b := by
  have g := log_le_log (by positivity : 0<(a:ℝ))
    (by exact_mod_cast h : (a:ℝ) ≤ (c:ℝ)*b)
  rw [log_mul (by positivity) (by positivity)] at g
  exact g.trans (add_le_add_left (log_le_sub_one_of_pos (by positivity)) _)

theorem near_price (ap : 0 < a) (np : 0 < n) (mp : 0 < m)
    (nh : n ≤ 2*a) (mh : m ≤ a) :
    small n * baseSize a * ((m:ℝ)/a) * shortSize m ≤ exp 4 * off a * bill m := by
  have e : (m:ℝ)/a = exp (log m - log a) := by
    rw [Real.exp_sub,exp_log (by positivity),exp_log (by positivity)]
  have h := log_le_cost np ap (by decide : 0<2) nh
  push_cast at h
  have j := log_le_log (by positivity : 0 < (m:ℝ)) (Nat.cast_le.mpr mh)
  simp only [e,small,baseSize,shortSize,off,bill,ep,← Real.exp_add,Real.exp_le_exp]
  linarith only [h,j]

theorem far_price (ap : 0 < a) (mp : 0 < m) (kp : 0 < k)
    (ah : a ≤ 2*m) (kh : k ≤ 3*m) (an : a ≤ n) :
    small k * baseSize n * shortSize m ≤ exp 4 * off a * bill m := by
  have h := log_le_cost ap mp (by decide : 0<2) ah
  have j := log_le_cost kp mp (by decide : 0<3) kh
  push_cast at h j
  have l := log_le_log (by positivity : 0 < (a:ℝ)) (Nat.cast_le.mpr an)
  simp only [small,baseSize,shortSize,off,bill,ep,← Real.exp_add,Real.exp_le_exp]
  linarith only [h,j,l]

theorem inverse_price (ap : 0 < a) (np : 0 < n) (mp : 0 < m)
    (ah : a ≤ 2*m) (nm : n ≤ m) :
    small n * baseSize n * shortSize m ≤ exp 4 * off a * bill n := by
  have h := log_le_cost ap mp (by decide : 0<2) ah
  push_cast at h
  have j := log_le_log (by positivity : 0 < (n:ℝ)) (Nat.cast_le.mpr nm)
  simp only [small,baseSize,shortSize,off,bill,ep,← Real.exp_add,Real.exp_le_exp]
  linarith only [h,j]

theorem equal_price (np : 0 < n) :
    small n * ep (3/8) n * shortSize n ≤ bill n := by
  have j := log_nonneg (by exact_mod_cast np : (1:ℝ) ≤ n)
  simp only [small,shortSize,bill,ep,← Real.exp_add,Real.exp_le_exp]
  linarith only [j]

end
end YoungWu.Band.Split
end

-- RSReindex
section
namespace YoungWu.Band.Split
noncomputable section

theorem reindex {α β : Type*} {F : α → ℂ} {G : β → ℂ} (h : Summable F)
    (j : β → α) (valid : β → Prop)
    (nz : ∀ b, G b ≠ 0 → valid b)
    (hi : ∀ b c, valid b → valid c → j b = j c → b = c)
    (cov : ∀ a, F a ≠ 0 → ∃ b, valid b ∧ j b = a)
    (eq : ∀ b, valid b → F (j b) = G b) :
    HasSum G (∑' a, F a) := by
  apply (hasSum_iff_hasSum_of_ne_zero_bij (f:=F) (g:=G)
    (fun b : Function.support G => j b.val) ?_ ?_ ?_).mp h.hasSum
  · exact fun b c e => Subtype.ext (hi _ _ (nz _ b.property) (nz _ c.property) e)
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := cov a ha
    exact ⟨⟨b,show G b ≠ 0 from (eq _ hb) ▸ (show F (j b) ≠ 0 from ha)⟩,rfl⟩
  · exact fun b => eq _ (nz _ b.property)

def above (p : ℕ) (v : ℕ × ℕ) : ℕ × ℕ := (p*(v.1+1)+v.2,v.2)
def below (p : ℕ) (v : ℕ × ℕ) : ℕ × ℕ := (v.2,v.2+p*v.1)
def opposite (p : ℕ) (v : ℕ × ℕ) : ℕ × ℕ := (p*(v.1+1)-v.2,v.2)

def greaterRow (p : ℕ) (F : ℕ × ℕ → ℂ) (v : ℕ × ℕ) : ℂ :=
  if (v.2:ZMod p) = (v.1:ZMod p) ∧ v.2 < v.1 then F v else 0

def reverseRow (p : ℕ) (F : ℕ × ℕ → ℂ) (v : ℕ × ℕ) : ℂ :=
  if (v.2:ZMod p) = (v.1:ZMod p) ∧ v.1 ≤ v.2 then F v else 0

def oppositeRow (p : ℕ) (F : ℕ × ℕ → ℂ) (v : ℕ × ℕ) : ℂ :=
  if (v.2:ZMod p) = -(v.1:ZMod p) then F v else 0

theorem sum_if {α : Type*} {F : α → ℂ} (h : Summable F) (P : α → Prop)
    [DecidablePred P] : Summable (fun v => if P v then F v else 0) := by
  apply h.norm.of_norm_bounded
  intro v
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

variable {p : ℕ} {F : ℕ × ℕ → ℂ}

theorem above_sum (hp : 0 < p) (h : Summable F) :
    HasSum (fun v => F (above p v)) (∑' v, greaterRow p F v) := by
  have hg : Summable (greaterRow p F) :=
    sum_if h (fun v => (v.2:ZMod p) = (v.1:ZMod p) ∧ v.2 < v.1)
  apply reindex hg (above p) (fun _ => True) (fun _ _ => trivial)
  · rintro ⟨r,m⟩ ⟨s,n⟩ _ _ e
    simp only [above,Prod.mk.injEq] at e
    obtain ⟨e,rfl⟩ := e
    have l := Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel e)
    simp only [Nat.add_right_cancel l]
  · rintro ⟨n,m⟩ e
    have hh : (m:ZMod p) = (n:ZMod p) ∧ m < n := by
      by_contra u
      exact e (ite_eq_right u)
    obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd' hh.2.le).mp
      ((ZMod.natCast_eq_natCast_iff m n p).mp hh.1)
    have hr' : 0 < r := by
      by_contra! l
      rw [show r=0 by omega,mul_zero] at hr
      omega
    refine ⟨(r-1,m),trivial,?_⟩
    simp only [above,Nat.sub_add_cancel hr',← hr,Nat.sub_add_cancel hh.2.le]
  · rintro ⟨r,m⟩ _
    have ha : (m:ZMod p) = ((p*(r+1)+m:ℕ):ZMod p) := by simp
    have gt : m < p*(r+1)+m := Nat.lt_add_of_pos_left (Nat.mul_pos hp (Nat.succ_pos r))
    exact ite_eq_left ⟨ha,gt⟩

theorem below_sum (hp : 0 < p) (h : Summable F) :
    HasSum (fun v => F (below p v)) (∑' v, reverseRow p F v) := by
  have hg : Summable (reverseRow p F) :=
    sum_if h (fun v => (v.2:ZMod p) = (v.1:ZMod p) ∧ v.1 ≤ v.2)
  apply reindex hg (below p) (fun _ => True) (fun _ _ => trivial)
  · rintro ⟨r,m⟩ ⟨s,n⟩ _ _ e
    simp only [below,Prod.mk.injEq] at e
    obtain ⟨rfl,e⟩ := e
    rw [Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel e)]
  · rintro ⟨n,m⟩ e
    have hh : (m:ZMod p) = (n:ZMod p) ∧ n ≤ m := by
      by_contra u
      exact e (ite_eq_right u)
    obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd' hh.2).mp
      ((ZMod.natCast_eq_natCast_iff n m p).mp hh.1.symm)
    refine ⟨(r,n),trivial,?_⟩
    simp only [below,← hr,Nat.add_sub_of_le hh.2]
  · rintro ⟨r,n⟩ _
    have ha : ((n+p*r:ℕ):ZMod p) = (n:ZMod p) := by simp
    exact ite_eq_left ⟨ha,Nat.le_add_right _ _⟩

theorem opposite_sum (hp : 0 < p) (h : Summable F) (fz : ∀ m, F (0,m) = 0) :
    HasSum (fun v => F (opposite p v)) (∑' v, oppositeRow p F v) := by
  have hg : Summable (oppositeRow p F) :=
    sum_if h (fun v => (v.2:ZMod p) = -(v.1:ZMod p))
  apply reindex hg (opposite p) (fun v => v.2 < p*(v.1+1))
  · rintro ⟨r,m⟩ e
    by_contra! l
    exact e (by simp only [opposite,Nat.sub_eq_zero_of_le l,fz])
  · rintro ⟨r,m⟩ ⟨s,n⟩ hr hs e
    simp only [opposite,Prod.mk.injEq] at e
    obtain ⟨eq,rfl⟩ := e
    dsimp only at hr hs
    have q := Nat.eq_of_mul_eq_mul_left hp (show p*(r+1) = p*(s+1) by omega)
    rw [Nat.add_right_cancel q]
  · rintro ⟨n,m⟩ e
    have hh : (m:ZMod p) = -(n:ZMod p) := by
      by_contra u
      exact e (ite_eq_right u)
    have np : 0 < n := by
      by_contra! hn
      exact e (by simp [oppositeRow,show n=0 by omega,fz])
    obtain ⟨r,hr⟩ := (ZMod.natCast_eq_zero_iff (m+n) p).mp
      (by rw [Nat.cast_add,hh,neg_add_cancel])
    have hr' : 0 < r := by
      by_contra! l
      rw [show r=0 by omega,mul_zero] at hr
      omega
    refine ⟨(r-1,m),?_,?_⟩
    · simp only [Nat.sub_add_cancel hr',← hr];omega
    · simp only [opposite,Nat.sub_add_cancel hr',← hr,Nat.add_sub_cancel_left]
  · rintro ⟨r,m⟩ hr
    have q : ((m+(p*(r+1)-m):ℕ):ZMod p) = 0 := by
      rw [Nat.add_sub_of_le hr.le,Nat.cast_mul,ZMod.natCast_self,zero_mul]
    rw [Nat.cast_add] at q
    exact ite_eq_left (eq_neg_of_add_eq_zero_left q)

end
end YoungWu.Band.Split
end

-- AngleWindow
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle

noncomputable def slide (D:ℕ) : ℕ → (ℕ → ℂ) → ℕ → ℂ
  | 0, f, n => f n
  | r+1, f, n => (D:ℂ)⁻¹ * ∑ j ∈ range D, slide D r f (n+j)

noncomputable def window (K D r:ℕ) (f:ℕ→ℂ) : ℂ :=
  ∑ n ∈ Icc K (4*K), slide D r f n

variable {K D r:ℕ}

theorem slide_eq {f g:ℕ→ℂ} (n:ℕ) (e:∀ j∈Icc n (n+r*D), f j=g j) :
    slide D r f n=slide D r g n:=by
  induction r generalizing n with
  | zero => exact e _ (by simp)
  | succ r ih =>
    rw [slide, slide]
    congr 1
    apply sum_congr rfl
    intro j hj
    have h:=mem_range.mp hj
    apply ih
    intro v hv
    rw [mem_Icc] at hv
    apply e
    rw [mem_Icc, Nat.succ_mul]; omega

theorem window_eq {f g:ℕ→ℂ} (e:∀ j∈Icc K (4*K+r*D), f j=g j) :
    window K D r f=window K D r g:=by
  apply sum_congr rfl
  intro n hn
  apply slide_eq
  intro j hj
  apply e
  rw [mem_Icc] at *
  omega

theorem slide_shift (D r:ℕ) (f:ℕ→ℂ) (m n:ℕ) :
    slide D r (fun j=> f (j+m)) n=slide D r f (n+m):=by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    rw [slide,slide]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [ih, Nat.add_right_comm]

theorem window_next (K D r:ℕ) (f:ℕ→ℂ) :
    window K D (r+1) f=(D:ℂ)⁻¹*∑ j∈range D, window K D r (fun n=> f (n+j)):=by
  simp only [window,slide,slide_shift]
  rw [←mul_sum,sum_comm]

theorem slide_mul (D r:ℕ) (f:ℕ→ℂ) (a:ℂ) (n:ℕ) :
    slide D r (fun j=> a*f j) n=a*slide D r f n:=by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    rw [slide,slide]
    simp_rw [ih]
    rw [←mul_sum,mul_left_comm]

theorem window_mul (K D r:ℕ) (f:ℕ→ℂ) (a:ℂ) :
    window K D r (fun j=> a*f j)=a*window K D r f:=by
  simp only [window,slide_mul,mul_sum]

theorem window_swap {ι:Type*} (K D r:ℕ) (S:Finset ι) (f:ℕ→ι→ℂ):
    window K D r (fun j=>∑ i ∈ S, f j i)=∑ i∈S, window K D r (fun j=> f j i):=by
  induction r generalizing f with
  | zero => exact sum_comm
  | succ r ih =>
    rw [window_next]
    simp_rw [ih, window_next K D r, ←mul_sum]
    rw [sum_comm]

theorem window_re_lower {f:ℕ→ℂ} (dd:0< D) {a b:ℕ} (ka:K+r*D≤ a) (bk:b≤4*K)
    (pos:∀ j, K≤ j→(f j).re≥0) :
    (∑ j ∈ Icc a b, (f j).re) ≤ (window K D r f).re:=by
  induction r generalizing a b f with
  | zero =>
    simp only [window,slide,Complex.re_sum]
    simp only [zero_mul,add_zero] at ka
    apply sum_le_sum_of_subset_of_nonneg
    · exact Icc_subset_Icc ka bk
    · intro j hj _
      exact pos j (mem_Icc.mp hj).1
  | succ r ih =>
    rw [Nat.succ_mul] at ka
    rw [window_next,←Complex.ofReal_natCast,←Complex.ofReal_inv,Complex.re_ofReal_mul,
      Complex.re_sum, ←div_eq_inv_mul]
    apply (le_div_iff₀ (show (0:ℝ)< D by positivity)).mpr
    rw [mul_comm,←nsmul_eq_mul,←card_range D,←sum_const, card_range]
    apply sum_le_sum
    intro j hj
    have jd:=mem_range.mp hj
    by_cases ab:a≤ b
    · have e : (∑ n∈Icc a b, (f n).re)=∑ n∈Icc (a-j) (b-j), (f (n+j)).re:=by
        symm
        exact sum_bij' (fun n _ => n+j) (fun n _ => n-j)
          (fun n hn => by rw [mem_Icc] at *;omega) (fun n hn => by rw [mem_Icc] at *;omega)
          (fun n hn => by omega) (fun n hn => by rw [mem_Icc] at hn;omega) (fun _ _ => rfl)
      rw [e]
      exact ih (by omega) (by omega) (fun n hn=> pos (n+j) (by omega))
    · have e:=ih (f:=fun n=> f (n+j)) (a:=4*K+r*D+1) (b:=0) (by omega)
        (by omega) (fun n hn=> pos (n+j) (by omega))
      simpa only [Icc_eq_empty_of_lt (not_le.mp ab),Icc_eq_empty_of_lt (Nat.zero_lt_succ _),
        sum_empty] using e

end YoungWu.Angle
end

-- AngleBand
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle

def band (K D r:ℕ) := Icc K (4*K+r*D)

noncomputable def wt (K D r n:ℕ) := window K D r (fun j=> if n=j then 1 else 0)

theorem expand (K D r:ℕ) (f:ℕ→ℂ):
    window K D r f=∑ n∈band K D r, f n*wt K D r n:=by
  unfold wt
  simp_rw [←window_mul,←window_swap]
  apply window_eq
  intro j hj
  simp [mul_ite,band,hj]

theorem slide_one {D:ℕ} (hd:0< D) (r n:ℕ):slide D r (fun _=>1) n=1:=by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    rw [slide]
    simp [ih,hd.ne']

theorem window_one (K:ℕ) {D:ℕ} (hd:0< D) (r:ℕ):
    window K D r (fun _=>1)=((3*K+1:ℕ):ℂ):=by
  simp [window,slide_one hd,show 4*K+1-K=3*K+1 by omega]

end YoungWu.Angle
end

-- AngleCircleBase
section
namespace YoungWu.Angle

noncomputable def wave (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp ((-((n : ℝ) * t) : ℝ) * Complex.I)

theorem wave_orth (n m : ℕ) :
    (∫ t : ℝ in -Real.pi..Real.pi, wave n t * starRingEnd ℂ (wave m t)) =
      if n = m then ((2 * Real.pi : ℝ) : ℂ) else (0 : ℂ) := by
  have step (t : ℝ) : wave n t * starRingEnd ℂ (wave m t) =
      Complex.exp ((((m : ℤ) - n : ℤ) : ℂ) * t * Complex.I) := by
    unfold wave
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [step]
  rw [BlueMod.FI.PLBessel.integral_cexp_intCast_mul_mul_I]
  by_cases h : n = m
  · subst m
    simp
  · have h' : (m : ℤ) - n ≠ 0 := by omega
    simp only [ite_eq_right h, ite_eq_right h']

theorem wave_bessel (n : ℕ) (X : ℝ) :
    Complex.besselJ (n : ℂ) (X : ℂ) = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t : ℝ in -Real.pi..Real.pi, wave n t * Complex.exp ((X * Real.sin t : ℝ) * Complex.I) := by
  have h := BlueMod.FI.PLBessel.besselJ_int_eq_integral (n : ℤ) (X : ℂ)
  rw [Int.cast_natCast] at h
  rw [h]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [wave]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end YoungWu.Angle
end

-- AngleGate
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle

noncomputable def ratio (t:ℝ):ℂ := -wave 2 t
noncomputable def gate (D:ℕ) (t:ℝ):ℂ := (D:ℂ)⁻¹*∑ j∈range D, ratio t ^j
noncomputable def mode (j:ℕ) (t:ℝ):ℂ := (-1:ℂ)^j * wave (2*j-1) t
noncomputable def pulse (K D r:ℕ) (t:ℝ):ℂ := window K D r (fun n=> mode n t)

theorem wave_norm (n:ℕ) (t:ℝ): ‖wave n t‖=1:=Complex.norm_exp_ofReal_mul_I _
theorem mode_norm (n:ℕ) (t:ℝ): ‖mode n t‖=1:=by simp [mode,wave_norm]
theorem ratio_norm (t:ℝ): ‖ratio t‖=1:=by simp [ratio,wave_norm]
theorem wave_cont (n:ℕ):Continuous (wave n):=by unfold wave;fun_prop
theorem mode_cont (n:ℕ):Continuous (mode n):=continuous_const.mul (wave_cont _)
theorem ratio_cont :Continuous ratio:=(wave_cont 2).neg
theorem gate_cont (D:ℕ):Continuous (gate D):=by
  have:=ratio_cont
  unfold gate
  fun_prop
theorem pulse_cont (K D r:ℕ) :Continuous (pulse K D r):=by
  unfold pulse
  simp only [expand]
  exact continuous_finsetSum _ (fun n _=>(mode_cont _).mul continuous_const)

theorem ratio_pow (n:ℕ) (t:ℝ) : ratio t ^ n = (-1:ℂ)^n*wave (2*n) t:=by
  unfold ratio wave
  rw [←neg_one_mul, mul_pow, ←Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem mode_add {n:ℕ} (hn:0< n) (j:ℕ) (t:ℝ) :
    mode (n+j) t=mode n t*ratio t^j:=by
  rw [mode,mode,ratio_pow,pow_add,mul_mul_mul_comm ((-1:ℂ)^n) (wave ..)]
  congr 1
  unfold wave
  rw [←Complex.exp_add]
  congr 1
  rw [show 2*(n+j)-1=2*n-1+2*j by omega]
  push_cast
  ring

theorem pulse_factor {K:ℕ} (hk:0< K) (D r:ℕ) (t:ℝ) :
    pulse K D r t=gate D t^r*∑ j∈Icc K (4*K), mode j t:=by
  induction r with
  | zero => simp [pulse,window,slide]
  | succ r ih =>
    unfold pulse at *
    rw [window_next]
    have e (a:ℕ) : window K D r (fun j=> mode (j+a) t)=
        ratio t ^ a * window K D r (fun j=> mode j t):=by
      rw [←window_mul]
      apply window_eq
      intro j hj
      rw [mode_add (hk.trans_le (mem_Icc.mp hj).1),mul_comm]
    simp_rw [e,ih]
    rw [←sum_mul,pow_succ]
    unfold gate
    ring

theorem gate_le_one {D:ℕ} (dd:0< D) (t:ℝ) : ‖gate D t‖≤1:=by
  rw [gate, norm_mul,norm_inv,Complex.norm_natCast,←div_eq_inv_mul,
    div_le_iff₀ (by positivity:(0:ℝ)< D)]
  exact (norm_sum_le _ _).trans (by simp [norm_pow,ratio_norm])

theorem ratio_diff (t:ℝ) : ‖ratio t-1‖=2*|cos t|:=by
  have e:ratio t-1=-((2:ℂ)*(cos t:ℂ))*wave 1 t:=by
    rw [Complex.ofReal_cos, Complex.cos, ratio, wave, wave]
    push_cast
    rw [show (2:ℂ)*((Complex.exp (t*Complex.I)+Complex.exp (-t*Complex.I))/2)=
        Complex.exp (t*Complex.I)+Complex.exp (-t*Complex.I) by ring,
      neg_mul (Complex.exp _ + _),add_mul,←Complex.exp_add,←Complex.exp_add]
    rw [show (t:ℂ)*Complex.I+-(1*t)*Complex.I=0 by ring,Complex.exp_zero,
      show -(t:ℂ)*Complex.I+-(1*t)*Complex.I=-(2*t)*Complex.I by ring]
    ring
  rw [e,norm_mul,norm_neg,norm_mul,Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    wave_norm, mul_one]

theorem gate_decay {D:ℕ} (_dd:0< D) (t:ℝ) : ‖gate D t‖ * |cos t| ≤ (D:ℝ)⁻¹:=by
  have b:‖∑ j∈range D,ratio t^j‖ * (2*|cos t|)≤2:=by
    rw [←ratio_diff,← norm_mul,geom_sum_mul]
    exact (norm_sub_le _ _).trans (by simp [ratio_norm];norm_num)
  rw [gate,norm_mul,norm_inv,Complex.norm_natCast,mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (by nlinarith only [b])

end YoungWu.Angle
end

-- AngleMass
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle

theorem ratio_orth (n m:ℕ):
    (∫ t in -π..π, ratio t^n * conj (ratio t^m)) =
    if n=m then ((2*π:ℝ):ℂ) else 0:=by
  simp_rw [ratio_pow,map_mul,mul_mul_mul_comm ((-1:ℂ)^n) (wave ..) (conj ((-1:ℂ)^m))]
  rw [intervalIntegral.integral_const_mul,wave_orth]
  split
  next e =>
    have eq:n=m:=by omega
    subst m
    simp only [ite_true, map_pow, map_neg,map_one, ←mul_pow, neg_mul_neg, one_mul, one_pow]
  next e => simp [show n≠m by omega]

theorem ratio_l2 (D:ℕ) :
    (∫ t in -π..π, ‖∑ j ∈ range D, ratio t ^ j‖^2)=D*(2*π):=by
  apply Complex.ofReal_injective
  have h:0≤π:=Real.pi_pos.le
  rw [intervalIntegral.integral_of_le (neg_le_self h),←integral_complex_ofReal,
    ← intervalIntegral.integral_of_le (neg_le_self h)]
  have e (t:ℝ) : ((‖∑ j ∈ range D, ratio t ^ j‖^2:ℝ):ℂ) =
      ∑ j ∈ range D, ∑ k ∈ range D, ratio t^j * conj (ratio t^k):=by
    rw [Complex.ofReal_pow, ←Complex.mul_conj']
    simp only [map_sum, sum_mul, mul_sum]
    rw [sum_comm]
  simp_rw [e]
  have u (j k:ℕ) : Continuous (fun t=> ratio t ^j * conj (ratio t ^k)):=
    (ratio_cont.pow j).mul (ratio_cont.pow k).star
  have w (j:ℕ) : IntervalIntegrable (fun t=>∑ k ∈ range D, ratio t ^j * conj (ratio t ^k))
      volume (-π) π := (continuous_finsetSum _ (fun k _=> u j k)).intervalIntegrable ..
  rw [intervalIntegral.integral_finsetSum (fun j _=> w j)]
  simp_rw [intervalIntegral.integral_finsetSum (fun k _=>(u _ k).intervalIntegrable ..), ratio_orth]
  rw [show (D:ℝ)*(2*π)=(∑ j∈range D,2*π) by simp]
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro j hj
  simp [hj]

theorem gate_mass {D:ℕ} (hd:0< D):
    (∫ t in -π..π, ‖gate D t‖^2)=(2*π)/D:=by
  simp only [gate,norm_mul,norm_inv,Complex.norm_natCast,mul_pow]
  rw [intervalIntegral.integral_const_mul,ratio_l2]
  field_simp

theorem pulse_simple {K:ℕ} (hk:0< K) {D:ℕ} (dd:0< D) (s:ℕ) (t:ℝ):
    ‖pulse K D (2*s+2) t‖≤(3*K+1:ℝ)*‖gate D t‖^2 ∧
    ‖pulse K D (2*s+2) t‖ * (1-(sin t)^2)^s ≤
      ((3*K+1:ℝ)*((D:ℝ)⁻¹)^(2*s))* ‖gate D t‖^2:=by
  have b : ‖∑ j ∈ Icc K (4*K), mode j t‖ ≤ (3*K+1:ℝ):=by
    exact (norm_sum_le _ _).trans (by simp [mode_norm,show 4*K+1-K=3*K+1 by omega])
  rw [pulse_factor hk,norm_mul,norm_pow,pow_add]
  constructor
  · have e:=pow_le_one₀ (norm_nonneg _) (gate_le_one dd t) (n:=2*s)
    calc
      _≤1*‖gate D t‖^2*(3*K+1:ℝ):=by gcongr
      _=_:=by ring
  · rw [←Real.cos_sq',←sq_abs (cos t),←pow_mul]
    calc
      _=‖∑ j∈Icc K (4*K), mode j t‖ * (‖gate D t‖*|cos t|)^(2*s)*‖gate D t‖^2:=by
        rw [mul_pow];ring
      _≤_:=by gcongr; exact gate_decay dd t

end YoungWu.Angle
end

-- AngleCircle
section
namespace YoungWu.Angle

theorem wave_moment {n j : ℕ} (h : j < n) :
    (∫ t : ℝ in -Real.pi..Real.pi, wave n t * (Real.sin t : ℂ) ^ j) = 0 := by
  induction j generalizing n with
  | zero =>
    have hn : n ≠ 0 := Nat.ne_of_gt h
    have base (t : ℝ) : wave 0 t = 1 := by simp [wave]
    simpa [base, hn] using wave_orth n 0
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have down : j < n := Nat.lt_of_succ_lt_succ h
      have up : j < n + 2 := by omega
      have step (t : ℝ) : wave (n + 1) t * (Real.sin t : ℂ) ^ (j + 1) =
          (wave (n + 2) t * (Real.sin t : ℂ) ^ j -
            wave n t * (Real.sin t : ℂ) ^ j) * (Complex.I / 2) := by
        have plus : wave (n + 1) t * Complex.exp (-(t : ℂ) * Complex.I) = wave (n + 2) t := by
          unfold wave
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        have minus : wave (n + 1) t * Complex.exp ((t : ℂ) * Complex.I) = wave n t := by
          unfold wave
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [pow_succ, Complex.ofReal_sin, Complex.sin, ← plus, ← minus]
        ring
      have hi (m : ℕ) : IntervalIntegrable (fun t : ℝ => wave m t * (Real.sin t : ℂ) ^ j)
          MeasureTheory.volume (-Real.pi) Real.pi := by
        apply Continuous.intervalIntegrable
        unfold wave
        fun_prop
      simp_rw [step]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (hi _) (hi _),
        ih (n := n + 2) up, ih (n := n) down, sub_zero, zero_mul]

end YoungWu.Angle
end

-- AngleTaylor
section
open Finset Polynomial

noncomputable section

namespace YoungWu.Angle

def tailConst (s : ℕ) : ℝ := Real.exp 1 + (1 + s)

theorem tailConst_pos (s : ℕ) : 0 < tailConst s := by
  unfold tailConst
  positivity

theorem phase_tail (s : ℕ) (z : ℂ) (hz : ‖Complex.exp z‖ = 1) :
    ‖Complex.exp z - ∑ m ∈ range s, z ^ m / m.factorial‖ ≤ tailConst s * ‖z‖ ^ s := by
  rcases le_total ‖z‖ 1 with h | h
  · refine (Complex.norm_exp_sub_sum_le_norm_mul_exp z s).trans ?_
    rw [mul_comm (‖z‖ ^ s)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.exp_le_exp.mpr h).trans (le_add_of_nonneg_right (by positivity))
  have hterm (m : ℕ) (hm : m ∈ range s) : ‖z ^ m / (m.factorial : ℂ)‖ ≤ ‖z‖ ^ s := by
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hfac : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
    exact (div_le_self (by positivity) hfac).trans
      (pow_le_pow_right₀ h (mem_range.mp hm).le)
  calc
    _ ≤ ‖Complex.exp z‖ + ‖∑ m ∈ range s, z ^ m / m.factorial‖ := norm_sub_le ..
    _ ≤ ‖z‖ ^ s + ∑ _m ∈ range s, ‖z‖ ^ s := add_le_add (hz.le.trans (one_le_pow₀ h)) ((norm_sum_le ..).trans (sum_le_sum hterm))
    _ = (1 + (s : ℝ)) * ‖z‖ ^ s := by rw [sum_const, card_range, nsmul_eq_mul, add_mul, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.exp_pos _).le) (by positivity)

def phaseTaylor (s : ℕ) (x a : ℝ) : Polynomial ℂ :=
  C (Complex.exp ((x * a : ℝ) * Complex.I)) *
    ∑ m ∈ range s,
      (C ((x : ℂ) * Complex.I) * (X - C (a : ℂ))) ^ m * C ((m.factorial : ℂ)⁻¹)

theorem phaseTaylor_degree (s : ℕ) (x a : ℝ) :
    (phaseTaylor s x a).natDegree ≤ s := by
  unfold phaseTaylor
  refine (natDegree_C_mul_le ..).trans (natDegree_sum_le_of_forall_le _ _ ?_)
  intro m hm
  refine (natDegree_mul_C_le ..).trans ?_
  have hd := (natDegree_C_mul_le ((x : ℂ) * Complex.I) (X - C (a : ℂ))).trans
    (natDegree_X_sub_C_le _)
  exact (natDegree_pow_le_of_le m hd).trans (by simpa using (mem_range.mp hm).le)

theorem phaseTaylor_error (s : ℕ) (x a t : ℝ) (hx : 0 ≤ x) :
    ‖Complex.exp ((x * t : ℝ) * Complex.I) - (phaseTaylor s x a).eval (t : ℂ)‖ ≤
      tailConst s * x ^ s * |t - a| ^ s := by
  let z : ℂ := (x * (t - a) : ℝ) * Complex.I
  have hz : ‖Complex.exp z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hn : ‖z‖ = x * |t - a| := by
    rw [show z = ((x * (t - a) : ℝ) : ℂ) * Complex.I from rfl, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
  have harg : (x : ℂ) * Complex.I * ((t : ℂ) - a) = z := by
    unfold z
    push_cast
    ring
  have hsplit : ((x * t : ℝ) : ℂ) * Complex.I = (x * a : ℝ) * Complex.I + z := by
    unfold z
    push_cast
    ring
  unfold phaseTaylor
  simp only [eval_mul, eval_C, eval_finsetSum, eval_pow, eval_sub, eval_X, harg, ← div_eq_mul_inv]
  rw [hsplit, Complex.exp_add, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [hn, mul_pow, mul_assoc] using phase_tail s z hz

def edge (s i : ℕ) : ℝ := if s ≤ i then 1 else -1

def blend (s i : ℕ) : Polynomial ℂ :=
  ((1 + X) * C (2 : ℂ)⁻¹) ^ i * ((1 - X) * C (2 : ℂ)⁻¹) ^ (2 * s - i) *
    C ((2 * s).choose i : ℂ)

theorem blend_degree (s i : ℕ) (hi : i ≤ 2 * s) : (blend s i).natDegree ≤ 2 * s := by
  have hp : ((1 + X) * C (2 : ℂ)⁻¹).natDegree ≤ 1 :=
    (natDegree_mul_C_le ..).trans (by simp)
  have hm : ((1 - X) * C (2 : ℂ)⁻¹).natDegree ≤ 1 :=
    (natDegree_mul_C_le ..).trans ((natDegree_sub_le ..).trans (by simp))
  unfold blend
  refine (natDegree_mul_C_le ..).trans ?_
  refine (natDegree_mul_le_of_le (natDegree_pow_le_of_le i hp)
    (natDegree_pow_le_of_le (2 * s - i) hm)).trans ?_
  simp [Nat.add_sub_of_le hi]

theorem blend_unity (s : ℕ) (z : ℂ) :
    (∑ i ∈ range (2 * s + 1), (blend s i).eval z) = 1 := by
  simp only [blend, eval_mul, eval_C, eval_pow, eval_add, eval_sub, eval_X, eval_one, ← add_pow]
  rw [show (1 + z) * 2⁻¹ + (1 - z) * 2⁻¹ = 1 by ring, one_pow]

theorem blend_error_factor (s i : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ‖(blend s i).eval (t : ℂ)‖ * |t - edge s i| ^ s ≤
      ((2 * s).choose i : ℝ) * (1 - t ^ 2) ^ s := by
  let u := (1 + t) / 2
  let v := (1 - t) / 2
  have hu : 0 ≤ u := by dsimp [u]; linarith [ht.1]
  have hv : 0 ≤ v := by dsimp [v]; linarith [ht.2]
  have hu' : u ≤ 1 := by dsimp [u]; linarith [ht.2]
  have hv' : v ≤ 1 := by dsimp [v]; linarith [ht.1]
  have he : (blend s i).eval (t : ℂ) =
      ((u ^ i * v ^ (2 * s - i) * ((2 * s).choose i : ℝ) : ℝ) : ℂ) := by
    simp only [blend, eval_mul, eval_C, eval_pow, eval_add, eval_sub, eval_X, eval_one, u, v]
    push_cast
    simp only [div_eq_mul_inv]
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [mul_comm (u ^ i * v ^ (2 * s - i)), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  by_cases h : s ≤ i
  · have hb : u ^ i * v ^ (2 * s - i) ≤ (1 + t) ^ s := by
      calc
        _ ≤ u ^ i := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hv hv')
        _ ≤ u ^ s := pow_le_pow_of_le_one hu hu' h
        _ ≤ _ := pow_le_pow_left₀ hu (by dsimp [u]; linarith [ht.1]) _
    rw [edge, ite_eq_left h, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
    exact (mul_le_mul_of_nonneg_right hb (pow_nonneg (sub_nonneg.mpr ht.2) s)).trans_eq
      (by rw [← mul_pow, show (1 + t) * (1 - t) = 1 - t ^ 2 by ring])
  · have hb : u ^ i * v ^ (2 * s - i) ≤ (1 - t) ^ s := by
      calc
        _ ≤ v ^ (2 * s - i) := mul_le_of_le_one_left (by positivity) (pow_le_one₀ hu hu')
        _ ≤ v ^ s := pow_le_pow_of_le_one hv hv' (by omega)
        _ ≤ _ := pow_le_pow_left₀ hv (by dsimp [v]; linarith [ht.2]) _
    rw [edge, ite_eq_right h, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (mul_le_mul_of_nonneg_right hb (pow_nonneg (sub_nonneg.mpr ht.1) s)).trans_eq
      (by rw [← mul_pow, show (1 - t) * (t - -1) = 1 - t ^ 2 by ring])

theorem weighted_error (s i : ℕ) (x t : ℝ) (hx : 0 ≤ x) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ‖(blend s i).eval (t : ℂ) * (Complex.exp ((x * t : ℝ) * Complex.I) -
        (phaseTaylor s x (edge s i)).eval (t : ℂ))‖ ≤
      ((2 * s).choose i : ℝ) * (tailConst s * x ^ s * (1 - t ^ 2) ^ s) := by
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (phaseTaylor_error s x (edge s i) t hx)
    (norm_nonneg _)).trans ?_
  calc
    _ = tailConst s * x ^ s * (‖(blend s i).eval (t : ℂ)‖ * |t - edge s i| ^ s) := by ac_rfl
    _ ≤ tailConst s * x ^ s * (((2 * s).choose i : ℝ) * (1 - t ^ 2) ^ s) :=
      mul_le_mul_of_nonneg_left (blend_error_factor s i t ht)
        (mul_nonneg (tailConst_pos s).le (pow_nonneg hx s))
    _ = _ := by ac_rfl

def twoTaylor (s : ℕ) (x : ℝ) : Polynomial ℂ :=
  ∑ i ∈ range (2 * s + 1), blend s i * phaseTaylor s x (edge s i)

theorem twoTaylor_degree (s : ℕ) (x : ℝ) : (twoTaylor s x).natDegree ≤ 3 * s := by
  unfold twoTaylor
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hi' : i ≤ 2 * s := Nat.lt_succ_iff.mp (mem_range.mp hi)
  exact (natDegree_mul_le_of_le (blend_degree s i hi') (phaseTaylor_degree s x _)).trans
    (by omega)

theorem twoTaylor_error (s : ℕ) (x t : ℝ) (hx : 0 ≤ x) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ‖Complex.exp ((x * t : ℝ) * Complex.I) - (twoTaylor s x).eval (t : ℂ)‖ ≤
      (2 : ℝ) ^ (2 * s) * tailConst s * x ^ s * (1 - t ^ 2) ^ s := by
  have hsum : ∑ i ∈ range (2 * s + 1), ((2 * s).choose i : ℝ) = (2 : ℝ) ^ (2 * s) := by
    simpa only [one_pow, one_mul, one_add_one_eq_two] using (add_pow (1 : ℝ) 1 (2 * s)).symm
  have hsplit (z : ℂ) : z - (twoTaylor s x).eval (t : ℂ) =
      ∑ i ∈ range (2 * s + 1), (blend s i).eval (t : ℂ) *
        (z - (phaseTaylor s x (edge s i)).eval (t : ℂ)) := by
    simp only [twoTaylor, eval_finsetSum, eval_mul, mul_sub, sum_sub_distrib, ← sum_mul,
      blend_unity, one_mul]
  rw [hsplit]
  refine (norm_sum_le ..).trans ?_
  refine (sum_le_sum (fun i _ => weighted_error s i x t hx ht)).trans_eq ?_
  rw [← sum_mul, hsum]
  ac_rfl

theorem two_end (s : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 ≤ X → ∃ b : ℕ → ℂ,
    ∀ t : ℝ, t ∈ Set.Icc (-1 : ℝ) 1 →
      ‖Complex.exp ((X * t : ℝ) * Complex.I) -
        ∑ j ∈ Finset.range (3 * s + 1), b j * (t : ℂ) ^ j‖ ≤ C * X ^ s * (1 - t ^ 2) ^ s := by
  refine ⟨(2 : ℝ) ^ (2 * s) * tailConst s, mul_pos (by positivity) (tailConst_pos s), ?_⟩
  intro X hX
  refine ⟨(twoTaylor s X).coeff, ?_⟩
  intro t ht
  rw [← eval_eq_sum_range' (Nat.lt_succ_of_le (twoTaylor_degree s X)) (t : ℂ)]
  exact twoTaylor_error s X t hX ht

end YoungWu.Angle

end
end

-- AngleIntegral
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle

noncomputable def osc (X t:ℝ) : ℂ := Complex.exp ((X*sin t:ℝ)*Complex.I)
noncomputable def signedJ (w:ℕ) (X:ℝ):ℂ :=
  (-Complex.I)^(2*w)*Complex.besselJ ((2*w-1:ℕ):ℂ) (X:ℂ)
noncomputable def avgJ (K D r:ℕ) (X:ℝ) : ℂ := window K D r (fun w=> signedJ w X)

theorem osc_cont (X:ℝ) : Continuous (osc X):=by unfold osc;fun_prop
theorem osc_norm (X t:ℝ) : ‖osc X t‖=1:=Complex.norm_exp_ofReal_mul_I _

theorem signedJ_circle (n:ℕ) (X:ℝ) :
    signedJ n X=(2*(π:ℂ))⁻¹ * ∫ t in -π..π, mode n t * osc X t:=by
  have e:(-Complex.I)^(2*n)=(-1:ℂ)^n:=by rw [pow_mul,neg_sq, Complex.I_sq]
  rw [signedJ,e,wave_bessel,mul_left_comm]
  simp only [mode, osc, mul_assoc, intervalIntegral.integral_const_mul]

theorem pulse_integral (K D r:ℕ) {f:ℝ→ℂ} (fc:Continuous f):
    (∫ t in -π..π,pulse K D r t*f t)=
      window K D r (fun n=>∫ t in -π..π, mode n t * f t):=by
  simp only [pulse,expand,sum_mul]
  have c (n:ℕ) : Continuous (fun t=>mode n t*wt K D r n*f t):=by
    have:=mode_cont n
    fun_prop
  rw [intervalIntegral.integral_finsetSum (fun n _=>(c n).intervalIntegrable ..)]
  refine sum_congr rfl fun n _=>?_
  simp_rw [mul_right_comm (mode n _) (wt ..)]
  rw [intervalIntegral.integral_mul_const]

theorem avgJ_circle (K D r:ℕ) (X:ℝ):
    avgJ K D r X=(2*(π:ℂ))⁻¹ * ∫ t in -π..π, pulse K D r t * osc X t:=by
  rw [avgJ,pulse_integral K D r (osc_cont X),←window_mul]
  exact congrArg _ (funext (fun n=> signedJ_circle n X))

theorem pulse_moment {j K:ℕ} (D r:ℕ) (h:j<2*K-1):
    (∫ t in -π..π, pulse K D r t*(sin t:ℂ)^j)=0:=by
  rw [pulse_integral K D r (show Continuous (fun t=>(sin t:ℂ)^j) by fun_prop),
    expand]
  apply sum_eq_zero
  intro n hn
  have kn:K≤ n:=(mem_Icc.mp hn).1
  simp only [mode,mul_assoc, intervalIntegral.integral_const_mul,
    wave_moment (show j<2*n-1 by omega),mul_zero,zero_mul]

theorem avgJ_drop {K s:ℕ} (D r:ℕ) (X:ℝ) (b:ℕ→ℂ) (sk:3*s<2*K-1):
    avgJ K D r X=(2*(π:ℂ))⁻¹ * ∫ t in -π..π,
      pulse K D r t * (osc X t-∑ j∈range (3*s+1), b j*(sin t:ℂ)^j):=by
  rw [avgJ_circle]
  have pc:=pulse_cont K D r
  have g (j:ℕ) : Continuous (fun t=> pulse K D r t*(b j*(sin t:ℂ)^j)):=by fun_prop
  simp only [mul_sub,mul_sum]
  have u:Continuous (fun t=>pulse K D r t * osc X t):=pc.mul (osc_cont X)
  rw [intervalIntegral.integral_sub (u.intervalIntegrable ..)
    ((continuous_finsetSum _ (fun j _=> g j)).intervalIntegrable ..),
    intervalIntegral.integral_finsetSum (fun j _=>(g j).intervalIntegrable ..)]
  have e (j:ℕ) (hj:j∈range (3*s+1)):
      (∫ t in -π..π, pulse K D r t*(b j*(sin t:ℂ)^j))=0:=by
    have:=mem_range.mp hj
    simp_rw [mul_left_comm (pulse K D r _) (b j)]
    rw [intervalIntegral.integral_const_mul,pulse_moment D r (show j<2*K-1 by omega),mul_zero]
  rw [sum_eq_zero e,sub_zero]

end YoungWu.Angle
end

-- DividedJet
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Divided

noncomputable def term (s v u:ℝ) (i j k:ℕ):ℝ:=
  (sqrt v+sqrt (v+s))⁻¹ * ((sqrt u)⁻¹)^i *
    ((sqrt u+sqrt v)⁻¹)^j * ((sqrt u+sqrt (v+s))⁻¹)^k

noncomputable def jet (s v u:ℝ) : ℕ→ℕ→ℕ→ℕ→ℝ
  | 0,i,j,k => term s v u i j k
  | n+1,i,j,k => ((i:ℝ)*jet s v u n (i+2) j k+
      (j:ℝ)*jet s v u n (i+1) (j+1) k+
      (k:ℝ)*jet s v u n (i+1) j (k+1))/2

noncomputable def kernel (n:ℕ) (s v u:ℝ):ℝ:=2*jet s v u n 0 1 1

variable {s u v:ℝ}

theorem jet_nonneg (sp:0 ≤ s) (vp:0<v) (up:0<u) (n i j k:ℕ):
    0≤jet s v u n i j k:=by
  induction n generalizing i j k with
  | zero=>rw [jet,term];positivity
  | succ n ih=>
    rw [jet]
    exact div_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity) (ih ..))
      (mul_nonneg (by positivity) (ih ..))) (mul_nonneg (by positivity) (ih ..))) (by norm_num)

theorem jet_pos (sp:0 ≤ s) (vp:0<v) (up:0<u) (n i j k:ℕ) (jp:0<j):
    0<jet s v u n i j k:=by
  induction n generalizing i j k with
  | zero=>rw [jet,term];positivity
  | succ n ih=>
    rw [jet]
    exact div_pos (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
      (mul_nonneg (by positivity) (jet_nonneg sp vp up ..))
      (mul_pos (Nat.cast_pos.mpr jp) (ih _ _ _ (Nat.succ_pos _))))
      (mul_nonneg (by positivity) (jet_nonneg sp vp up ..))) (by norm_num)

theorem kernel_pos (sp:0 ≤ s) (vp:0<v) (up:0<u) (n:ℕ):0<kernel n s v u:=
  mul_pos (by norm_num) (jet_pos sp vp up _ _ _ _ Nat.one_pos)

private theorem part (u a:ℝ) (up:0<u) (aa:0≤a) (i:ℕ):
    HasDerivAt (fun x:ℝ=>((sqrt x+a)⁻¹)^i)
      (- (i:ℝ) * ((sqrt u+a)⁻¹)^(i+1)*(sqrt u)⁻¹/2) u:=by
  have t:=(((Real.hasDerivAt_sqrt up.ne').add_const a).inv (by positivity)).pow i
  apply t.congr_deriv
  rcases i with _|i
  · simp
  rw [Nat.add_sub_cancel,pow_succ,pow_succ]
  simp only [Pi.inv_apply,div_eq_mul_inv,mul_inv,←inv_pow]
  ring

theorem term_deriv (up:0<u) (s v:ℝ) (i j k:ℕ):
    HasDerivAt (fun z=>term s v z i j k) (-jet s v u 1 i j k) u:=by
  have a:=part u 0 up le_rfl i
  simp only [add_zero] at a
  have b:=part u (sqrt v) up (sqrt_nonneg _) j
  have c:=part u (sqrt (v+s)) up (sqrt_nonneg _) k
  apply (((a.const_mul (sqrt v+sqrt (v+s))⁻¹).mul b).mul c).congr_deriv
  simp only [jet,term,pow_succ,Pi.mul_apply]
  ring

theorem jet_deriv (up:0<u) (s v:ℝ) (n i j k:ℕ):
    HasDerivAt (fun z=>jet s v z n i j k) (-jet s v u (n+1) i j k) u:=by
  induction n generalizing i j k with
  | zero=>exact term_deriv up s v i j k
  | succ n ih=>
    apply (((((ih (i+2) j k).const_mul (i:ℝ)).add ((ih (i+1) (j+1) k).const_mul (j:ℝ))).add
        ((ih (i+1) j (k+1)).const_mul (k:ℝ))).div_const 2).congr_deriv
    conv_rhs=>arg 1;rw [jet]
    ring

theorem kernel_deriv (up:0<u) (s v:ℝ) (n:ℕ):
    HasDerivAt (kernel n s v) (-kernel (n+1) s v u) u:=by
  exact ((jet_deriv up s v n 0 1 1).const_mul 2).congr_deriv (by rw [kernel];ring)

end YoungWu.Divided
end

-- DividedCompact
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Divided
open scoped ContDiff

abbrev Coord := ℝ × ℝ × ℝ

theorem jet_smooth (x:Coord) (sp:0 ≤ x.1) (vp:0 < x.2.1) (up:0 < x.2.2)
    (n i j k:ℕ): ContDiffAt ℝ ∞
      (fun z:Coord=>jet z.1 z.2.1 z.2.2 n i j k) x:=by
  induction n generalizing i j k with
  | zero=>
    simp only [jet,term]
    fun_prop (disch:=positivity)
  | succ n ih=>
    simp only [jet]
    exact ((((ih (i+2) j k).const_smul (i:ℝ)).add
      ((ih (i+1) (j+1) k).const_smul (j:ℝ))).add
      ((ih (i+1) j (k+1)).const_smul (k:ℝ))).div_const _

noncomputable def plane (n:ℕ) (x:Coord) := kernel n x.1 x.2.1 x.2.2

def chart (l r:ℝ) := Set.Icc ((0,1,l):Coord) (1,3,r)

theorem chart_mem {s v u l r:ℝ} :
    (s,v,u) ∈ chart l r ↔
      (0 ≤ s ∧ 1 ≤ v ∧ l ≤ u) ∧ (s ≤ 1 ∧ v ≤ 3 ∧ u ≤ r):=Iff.rfl

theorem chart_convex (l r:ℝ) : Convex ℝ (chart l r) := convex_Icc _ _
theorem chart_compact (l r:ℝ) : IsCompact (chart l r) := isCompact_Icc

variable {l r:ℝ}

theorem plane_good (lp:0<l) (n:ℕ) (x:Coord) (hx:x∈chart l r):
    0<plane n x ∧ ContDiffAt ℝ ∞ (plane n) x:=by
  have sv:=hx.1.1
  have vv:0 < x.2.1:=lt_of_lt_of_le zero_lt_one hx.1.2.1
  have uv:0 < x.2.2:=lt_of_lt_of_le lp hx.1.2.2
  exact ⟨kernel_pos sv vv uv n, (jet_smooth x sv vv uv n 0 1 1).const_smul (2:ℝ)⟩

theorem plane_limits (lp:0<l) (lr:l≤r) (n:ℕ):
    ∃ a b:ℝ,0<a ∧ a≤b ∧ ∀ x∈chart l r, a≤plane n x ∧ plane n x≤b:=by
  have ne:(chart l r).Nonempty:=⟨(0,1,l), chart_mem.mpr (by norm_num [lr])⟩
  have ct:ContinuousOn (plane n) (chart l r):=
    fun x hx=>(plane_good lp n x hx).2.continuousAt.continuousWithinAt
  obtain ⟨x,hx,hh⟩:=(chart_compact l r).exists_isMinOn ne ct
  obtain ⟨y,hy,hk⟩:=(chart_compact l r).exists_isMaxOn ne ct
  exact ⟨_,_,(plane_good lp n x hx).1,hh hy,fun _ hz=>⟨hh hz,hk hz⟩⟩

theorem plane_regular (lp:0<l) (r:ℝ) (n:ℕ):
    ∃ A:ℝ,0<A ∧ ∀ x∈chart l r,∀ y∈chart l r,
      |plane n x-plane n y|≤A*‖x-y‖ ∧
      |plane n y-plane n x-fderiv ℝ (plane n) x (y-x)|≤A*‖y-x‖^2:=by
  let f:=plane n
  let S:=chart l r
  have cv:=chart_convex l r
  have cp:=chart_compact l r
  have h:ContDiffOn ℝ ∞ f S:=fun x hx=>(plane_good lp n x hx).2.contDiffWithinAt
  have d:ContDiffOn ℝ ∞ (fderiv ℝ f) S:=
    fun x hx=>((plane_good lp n x hx).2.fderiv_right (by simp)).contDiffWithinAt
  obtain ⟨a,ha⟩:=h.exists_lipschitzOnWith (by simp) cv cp
  obtain ⟨b,hb⟩:=d.exists_lipschitzOnWith (by simp) cv cp
  refine ⟨a+b+1, by positivity,fun x hx y hy=>⟨?_,?_⟩⟩
  · rw [←Real.norm_eq_abs]
    exact (ha.norm_sub_le hx hy).trans (mul_le_mul_of_nonneg_right (by linarith [b.coe_nonneg]) (norm_nonneg _))
  · let U:=S ∩ Metric.closedBall x ‖y-x‖
    have uv:Convex ℝ U:=cv.inter (convex_closedBall ..)
    have xu:x∈U:=⟨hx,Metric.mem_closedBall_self (norm_nonneg _)⟩
    have yu:y∈U:=⟨hy,by rw [Metric.mem_closedBall,dist_eq_norm]⟩
    rw [←Real.norm_eq_abs,pow_two,←mul_assoc]
    apply uv.norm_image_sub_le_of_norm_fderiv_le' _ _ xu yu
    · exact fun z hz=>(plane_good lp n z hz.1).2.differentiableAt (by simp)
    · intro z hz
      exact (hb.norm_sub_le hz.1 hx).trans (mul_le_mul
        (by linarith [a.coe_nonneg]) (by rw [←dist_eq_norm];exact hz.2) (norm_nonneg _) (by positivity))

end YoungWu.Divided
end

-- DividedMid
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Divided

theorem kernel_one (s v u:ℝ):
    kernel 1 s v u = term s v u 1 2 1 + term s v u 1 1 2:=by
  norm_num [kernel,jet]
  ring

theorem kernel_anti_v {s u v w:ℝ} (sp:0 ≤ s) (up:0<u) (vp:0<v) (vw:v≤w) :
    kernel 1 s w u ≤ kernel 1 s v u:=by
  have wp:=lt_of_lt_of_le vp vw
  rw [kernel_one, kernel_one, term,term,term,term]
  gcongr

private theorem avg_sqrt {x y:ℝ} (hx:0 ≤ x) (hy:0 ≤ y):
    (sqrt x+sqrt y)/2 ≤ sqrt ((x+y)/2):=by
  have m:0 ≤ (x+y)/2:=by positivity
  nlinarith [sq_sqrt m,sq_sqrt hx,sq_sqrt hy,sq_nonneg (sqrt x-sqrt y),
    sqrt_nonneg ((x+y)/2),sqrt_nonneg x,sqrt_nonneg y]

private theorem gap_sqrt {x y:ℝ} (hx:0 ≤ x) (hy:0 ≤ y) (xu:x≤4) (yu:y≤4):
    (sqrt x+sqrt y)/2 + (y-x)^2/256 ≤ sqrt ((x+y)/2):=by
  have xx:sqrt x≤2:=by rw [sqrt_le_iff];norm_num;exact xu
  have yy:sqrt y≤2:=by rw [sqrt_le_iff];norm_num;exact yu
  have mm:sqrt ((x+y)/2)≤2:=by rw [sqrt_le_iff];constructor <;> linarith
  have xy:(y-x)^2≤16*(sqrt y-sqrt x)^2:=by
    have e:y-x=(sqrt y+sqrt x)*(sqrt y-sqrt x):=by nlinarith [sq_sqrt hx,sq_sqrt hy]
    rw [e,mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sqrt_nonneg y,sqrt_nonneg x]) (sq_nonneg _)
  have mm':=sq_sqrt (show 0≤(x+y)/2 by positivity)
  have z:=mul_nonneg (sub_nonneg.mpr (avg_sqrt hx hy))
    (show 0≤4-(sqrt ((x+y)/2)+(sqrt x+sqrt y)/2) by linarith)
  nlinarith [sq_sqrt hx,sq_sqrt hy]

private theorem arith {x y:ℝ} (hx:0≤x) (hy:0≤y):
    sqrt (x*y) ≤ (x+y)/2:=by
  rw [sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [sq_nonneg (x-y)]⟩

private theorem pair {x y a b:ℝ} (hx:0≤x) (hy:0≤y) (ha:0≤a) (hb:0≤b):
    sqrt ((sqrt x+sqrt a)*(sqrt y+sqrt b))
      ≤ sqrt ((x+y)/2)+sqrt ((a+b)/2):=by
  apply (arith (by positivity) (by positivity)).trans
  linarith [avg_sqrt hx hy,avg_sqrt ha hb]

noncomputable def boost (v w:ℝ):ℝ:=1+(w-v)^2/1024

private theorem paired_gap {v w s:ℝ} (sp:0 ≤ s) (su:s≤1)
    (vp:0<v) (wp:0<w) (vu:v≤3) (wu:w≤3):
    boost v w * sqrt ((sqrt v+sqrt (v+s))*(sqrt w+sqrt (w+s)))
      ≤ sqrt ((v+w)/2)+sqrt ((v+w)/2+s):=by
  have av:=arith (show 0 ≤ sqrt v+sqrt (v+s) by positivity)
      (show 0 ≤ sqrt w+sqrt (w+s) by positivity)
  have b (x:ℝ) (h:x≤4):sqrt x≤2:=by rw [sqrt_le_iff];constructor <;> linarith
  have g:=mul_le_mul_of_nonneg_left (show
      sqrt ((sqrt v+sqrt (v+s))*(sqrt w+sqrt (w+s))) ≤ 4 by
    linarith [b v (by linarith), b (v+s) (by linarith),b w (by linarith),b (w+s) (by linarith)])
      (sq_nonneg (w-v))
  have i:=avg_sqrt (show 0≤v+s by positivity) (show 0≤w+s by positivity)
  rw [show (v+s+(w+s))/2=(v+w)/2+s by ring] at i
  unfold boost
  linarith [gap_sqrt vp.le wp.le (by linarith) (by linarith)]

private def GM (x y m:ℝ): Prop:=0≤x ∧ 0≤y ∧ 0 ≤ m ∧ m ≤ sqrt (x*y)

private theorem GM.mul {a b c d e f:ℝ} (x:GM a b c) (y:GM d e f):GM (a*d) (b*e) (c*f):=by
  refine ⟨mul_nonneg x.1 y.1,mul_nonneg x.2.1 y.2.1,mul_nonneg x.2.2.1 y.2.2.1,?_⟩
  rw [mul_mul_mul_comm a d b e,sqrt_mul (mul_nonneg x.1 x.2.1)]
  exact mul_le_mul x.2.2.2 y.2.2.2 y.2.2.1 (sqrt_nonneg _)

private theorem GM.pow {a b c:ℝ} (x:GM a b c) (n:ℕ):GM (a^n) (b^n) (c^n):=by
  induction n with
  | zero=>simp [GM]
  | succ n ih=>simp only [pow_succ]; exact ih.mul x

private theorem reciprocal_gm {x y m t:ℝ} (xp:0<x) (yp:0<y) (mp:0 < m) (tp:0<t)
    (h:t*sqrt (x*y) ≤ m):GM x⁻¹ y⁻¹ (t*m⁻¹):=by
  refine ⟨by positivity,by positivity,by positivity,?_⟩
  rw [←mul_inv, sqrt_inv,←div_eq_mul_inv, div_le_iff₀ mp,mul_comm,←div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact h

private theorem plain_gm {x y m:ℝ} (xp:0<x) (yp:0<y) (mp:0 < m)
    (h:sqrt (x*y) ≤ m):GM x⁻¹ y⁻¹ m⁻¹:=by
  simpa only [one_mul] using reciprocal_gm xp yp mp zero_lt_one (by simpa only [one_mul] using h)

private theorem term_gap {s v w u t:ℝ} (sp:0 ≤ s) (su:s≤1)
    (vp:0<v) (wp:0<w) (vu:v≤3) (wu:w≤3) (up:0<u) (tp:0<t) (i j k:ℕ):
    boost v w * term s ((v+w)/2) ((u+t)/2) i j k ≤
      (term s v u i j k + term s w t i j k)/2:=by
  have ha:=reciprocal_gm (by positivity) (by positivity) (by positivity)
    (by unfold boost;positivity) (paired_gap sp su vp wp vu wu)
  have hb:=plain_gm (x:=sqrt u) (y:=sqrt t) (m:=sqrt ((u+t)/2))
    (by positivity) (by positivity) (by positivity)
    ((arith (by positivity) (by positivity)).trans (avg_sqrt up.le tp.le))
  have hc:=plain_gm (by positivity) (by positivity) (by positivity)
    (pair up.le tp.le vp.le wp.le)
  have pair':=pair up.le tp.le (show 0≤v+s by positivity) (show 0≤w+s by positivity)
  rw [show (v+s+(w+s))/2=(v+w)/2+s by ring] at pair'
  have hd:=plain_gm (by positivity) (by positivity) (by positivity) pair'
  have G:=((ha.mul (hb.pow i)).mul (hc.pow j)).mul (hd.pow k)
  simp only [term,←mul_assoc]
  exact G.2.2.2.trans (arith G.1 G.2.1)

theorem kernel_gap {s v w u t:ℝ} (sp:0 ≤ s) (su:s≤1)
    (vp:0<v) (wp:0<w) (vu:v≤3) (wu:w≤3) (up:0<u) (tp:0<t):
    boost v w * kernel 1 s ((v+w)/2) ((u+t)/2) ≤
      (kernel 1 s v u + kernel 1 s w t)/2:=by
  rw [kernel_one,kernel_one,kernel_one,mul_add]
  linarith [term_gap sp su vp wp vu wu up tp 1 2 1,term_gap sp su vp wp vu wu up tp 1 1 2]

end YoungWu.Divided
end

-- DividedStation
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Divided

def Base (s v:ℝ) : Prop := s∈Set.Icc (0:ℝ) 1 ∧ v∈Set.Icc (1:ℝ) 3

def Live (s v z:ℝ) : Prop :=
  Base s v ∧ z ∈ Set.Ioo (kernel 1 s v 2) (kernel 1 s v 1)

variable {s v w z t x y:ℝ}
theorem Base.mem (h:Base s v) (hx:x∈Set.Icc (1:ℝ) 2):(s,v,x)∈chart 1 2:=
  chart_mem.mpr ⟨⟨h.1.1,h.2.1,hx.1⟩,h.1.2,h.2.2,hx.2⟩

theorem Base.pos (h:Base s v):0< v:=lt_of_lt_of_le zero_lt_one h.2.1

theorem Live.between (hv:Live s v z) (hw:Live s w z) (hx:x∈Set.Icc v w):Live s x z:=by
  have xp:=lt_of_lt_of_le hv.1.pos hx.1
  exact ⟨⟨hv.1.1,hv.1.2.1.trans hx.1,hx.2.trans hw.1.2.2⟩,
    lt_of_le_of_lt (kernel_anti_v hv.1.1.1 (by norm_num) hv.1.pos hx.1) hv.2.1,
    lt_of_lt_of_le hw.2.2 (kernel_anti_v hv.1.1.1 zero_lt_one xp hx.2)⟩

theorem Live.convex (hz:Live s v z) (ht:Live s v t) (hx:x∈Set.Icc z t):Live s v x:=
  ⟨hz.1,lt_of_lt_of_le hz.2.1 hx.1,lt_of_le_of_lt hx.2 ht.2.2⟩

private theorem chord_lt (s v:ℝ) (n:ℕ) (hx:x ∈ Set.Icc (1:ℝ) 2)
    (hy:y ∈ Set.Icc (1:ℝ) 2) (xy:x< y):
    ∃ c∈Set.Icc (1:ℝ) 2,kernel n s v y-kernel n s v x=
      -kernel (n+1) s v c*(y-x):=by
  have hh:∀ a∈Set.Icc x y,HasDerivAt (kernel n s v) (-kernel (n+1) s v a) a:=
    fun a ha=> kernel_deriv (lt_of_lt_of_le zero_lt_one (hx.1.trans ha.1)) s v n
  obtain ⟨c,hc,eq⟩:=exists_hasDerivAt_eq_slope (kernel n s v)
    (fun a=> -kernel (n+1) s v a) xy (fun a ha=>(hh a ha).continuousAt.continuousWithinAt)
      (fun a ha=> hh a (Set.Ioo_subset_Icc_self ha))
  exact ⟨c,⟨hx.1.trans hc.1.le,hc.2.le.trans hy.2⟩,
    ((eq_div_iff (by linarith : y-x≠0)).mp eq).symm⟩

theorem chord (s v:ℝ) (n:ℕ) (hx:x ∈ Set.Icc (1:ℝ) 2) (hy:y ∈ Set.Icc (1:ℝ) 2):
    ∃ c∈Set.Icc (1:ℝ) 2,kernel n s v y-kernel n s v x=
      -kernel (n+1) s v c*(y-x):=by
  rcases lt_trichotomy x y with h|rfl|h
  · exact chord_lt s v n hx hy h
  · exact ⟨x,hx,by simp⟩
  obtain ⟨c,hc,eq⟩:=chord_lt s v n hy hx h
  exact ⟨c,hc,by linarith⟩

private theorem root_exists (h:Live s v z): ∃ x∈Set.Ioo (1:ℝ) 2,kernel 1 s v x=z:=by
  have ct:ContinuousOn (kernel 1 s v) (Set.Icc (1:ℝ) 2):=
    fun a ha=>(kernel_deriv (lt_of_lt_of_le zero_lt_one ha.1) s v 1).continuousAt.continuousWithinAt
  exact intermediate_value_Ioo' (by norm_num : (1:ℝ)≤2) ct h.2

noncomputable def pivot (s v z:ℝ):ℝ:=if h:Live s v z then (root_exists h).choose else 1

theorem Live.inside (h:Live s v z):pivot s v z ∈ Set.Ioo (1:ℝ) 2 ∧
    kernel 1 s v (pivot s v z)=z:=by
  simp only [pivot,dif_pos h]
  exact (root_exists h).choose_spec

theorem Live.piv (h:Live s v z):pivot s v z∈Set.Icc (1:ℝ) 2:=
  Set.Ioo_subset_Icc_self h.inside.1

theorem Live.eq (h:Live s v z):kernel 1 s v (pivot s v z)=z:=h.inside.2

end YoungWu.Divided
end

-- DividedBounds
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Divided

def Controlled (a b:ℝ) (n:ℕ):Prop:=
  ∀ x ∈ chart 1 2, a≤ plane n x ∧ plane n x≤ b ∧ ∀ y∈chart 1 2,
    |plane n x-plane n y|≤ b*‖x-y‖ ∧
    |plane n y-plane n x-fderiv ℝ (plane n) x (y-x)|≤ b*‖y-x‖^2

variable {a b c d:ℝ} {n:ℕ}

theorem Controlled.weaken (h:Controlled a b n) (ca:c≤ a) (bd:b≤ d):Controlled c d n:=by
  intro x hx
  obtain ⟨l,u,t⟩:=h x hx
  exact ⟨ca.trans l,u.trans bd,fun y hy=>⟨(t y hy).1.trans
    (mul_le_mul_of_nonneg_right bd (norm_nonneg _)),
    (t y hy).2.trans (mul_le_mul_of_nonneg_right bd (sq_nonneg _))⟩⟩

theorem control_all (N:ℕ):∃ a b:ℝ,0< a ∧ a≤1 ∧ 1≤ b ∧ ∀ n≤ N,Controlled a b n:=by
  suffices h:∀ s:Finset ℕ,∃ a b:ℝ,0< a ∧ a≤1 ∧ 1≤ b ∧ ∀ n∈s,Controlled a b n by
    obtain ⟨a,b,pa,ua,lb,H⟩:=h (range (N+1))
    exact ⟨a,b,pa,ua,lb,fun n hn=> H n (mem_range.mpr (Nat.lt_succ_of_le hn))⟩
  intro s
  induction s using Finset.induction_on with
  | empty=> exact ⟨1,1,by simp⟩
  | insert n s _ ih=>
    obtain ⟨a,b,pa,ua,lb,H⟩:=ih
    obtain ⟨c,d,pc,_,L⟩:=plane_limits zero_lt_one (by norm_num:(1:ℝ)≤2) n
    obtain ⟨e,_,A⟩:=plane_regular zero_lt_one 2 n
    refine ⟨min a c,max b (max d e),lt_min pa pc,(min_le_left ..).trans ua,
      lb.trans (le_max_left ..),?_⟩
    intro m hm
    rcases mem_insert.mp hm with rfl|h
    · have t:Controlled c (max d e) m:=by
        intro x hx
        refine ⟨(L x hx).1,(L x hx).2.trans (le_max_left ..),fun y hy=>⟨?_,?_⟩⟩
        · exact (A x hx y hy).1.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
        · exact (A x hx y hy).2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
      exact t.weaken (min_le_right ..) (le_max_right ..)
    · exact (H m h).weaken (min_le_left ..) (le_max_left ..)

structure Control (a b:ℝ):Prop where
  pa : 0< a
  ua : a≤1
  lb : 1≤ b
  good : ∀ n≤5,Controlled a b n

theorem control_exists:∃ a b,Control a b:=by
  obtain ⟨a,b,pa,ua,lb,h⟩:=control_all 5
  exact ⟨a,b,pa,ua,lb,h⟩

variable {s v w u t z:ℝ}

theorem Control.pb (H:Control a b):0< b:=lt_of_lt_of_le zero_lt_one H.lb

theorem Control.k (H:Control a b) (h:Base s v) (hu:u∈Set.Icc (1:ℝ) 2) (n:ℕ) (hn:n≤5):
    a≤ kernel n s v u ∧ kernel n s v u≤ b:=
  ⟨(H.good n hn _ (h.mem hu)).1,(H.good n hn _ (h.mem hu)).2.1⟩

theorem Control.variation (H:Control a b) (n:ℕ) (hn:n≤5)
    (hv:Base s v) (hu:u∈Set.Icc (1:ℝ) 2)
    (hw:Base s w) (ht:t∈Set.Icc (1:ℝ) 2):
    |kernel n s v u-kernel n s w t|≤ b*max |v-w| |u-t|:=by
  have l:=(H.good n hn _ (hv.mem hu)).2.2 _ (hw.mem ht)
  simpa only [Prod.mk_sub_mk,sub_self,Prod.norm_mk,norm_zero,Real.norm_eq_abs,
    max_eq_right (show 0≤ max |v-w| |u-t| from (abs_nonneg _).trans (le_max_left ..)),plane] using l.1

theorem Control.inverse (H:Control a b) (h:Base s v)
    (hu:u∈Set.Icc (1:ℝ) 2) (ht:t∈Set.Icc (1:ℝ) 2):
    a*|u-t| ≤ |kernel 1 s v u-kernel 1 s v t|:=by
  obtain ⟨x,hx,e⟩:=chord s v 1 ht hu
  rw [e,abs_mul,abs_neg,abs_of_pos (H.pa.trans_le (H.k h hx (1+1) (by norm_num)).1)]
  exact mul_le_mul_of_nonneg_right (H.k h hx _ (by norm_num)).1 (abs_nonneg _)

theorem Control.move (H:Control a b) (hv:Live s v z) (hw:Live s w z):
    |pivot s v z-pivot s w z| ≤ (b/a)*|v-w|:=by
  have i:=H.inverse hv.1 hv.piv hw.piv
  have j:=H.variation 1 (by norm_num) hw.1 hw.piv hv.1 hw.piv
  rw [hv.eq] at i
  rw [hw.eq,sub_self,abs_zero,max_eq_left (abs_nonneg _),abs_sub_comm w v] at j
  rw [div_mul_eq_mul_div,le_div_iff₀ H.pa,mul_comm]
  exact i.trans j

end YoungWu.Divided
end

-- DividedCurve
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Divided

variable {s v w z a b:ℝ}

theorem Control.ratio (H:Control a b):1 ≤ b/a:=by
  rw [le_div_iff₀ H.pa,one_mul];exact H.ua.trans H.lb

theorem Control.mid_bound (H:Control a b) (hv:Live s v z) (hw:Live s w z)
    (hm:Live s ((v+w)/2) z):
    z-kernel 1 s ((v+w)/2) ((pivot s v z+pivot s w z)/2)
      ≤ 2*b*((b/a)*|w-v|)^2:=by
  let u:=pivot s v z
  let t:=pivot s w z
  let x:Coord:=(s,v,u)
  let y:Coord:=(s,w,t)
  let m:Coord:=(s,(v+w)/2,(u+t)/2)
  have hx:x ∈ chart 1 2:=hv.1.mem hv.piv
  have hy:y ∈ chart 1 2:=hw.1.mem hw.piv
  have hq:(u+t)/2∈Set.Icc (1:ℝ) 2:=by
    unfold u t
    constructor <;> linarith [hv.piv.1,hv.piv.2,hw.piv.1,hw.piv.2]
  have hM:m ∈ chart 1 2:=hm.1.mem hq
  have e:y-x=(m-x)+(m-x):=by
    ext <;> simp only [x,y,m,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> ring
  let B:=b/a*|w-v|
  have q:|w-v|≤ B:=le_mul_of_one_le_left (abs_nonneg _) H.ratio
  have r:|t-u|≤ B:=H.move hw hv
  have L:‖y-x‖≤ B:=by
    simp only [y,x,Prod.mk_sub_mk,sub_self,Prod.norm_mk,norm_zero,Real.norm_eq_abs,max_le_iff]
    exact ⟨(abs_nonneg _).trans q,q,r⟩
  have J:‖m-x‖≤ B:=by
    have ee:m-x=(2:ℝ)⁻¹ • (y-x):=by
      rw [e,←two_smul ℝ,inv_smul_smul₀ (by norm_num)]
    rw [ee,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num:(0:ℝ)<2⁻¹)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans L
  have A (p:Coord) (hp:p∈chart 1 2) (hn:‖p-x‖≤ B):
      |plane 1 p-plane 1 x-fderiv ℝ (plane 1) x (p-x)|≤ b*B^2:=
    ((H.good 1 (by norm_num) x hx).2.2 p hp).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) H.pb.le)
  have E:=(abs_le.mp (A y hy L)).2
  have D:=(abs_le.mp (A m hM J)).1
  have kx:plane 1 x=z:=hv.eq
  have ky:plane 1 y=z:=hw.eq
  rw [kx,ky,e,map_add] at E
  rw [kx] at D
  change z-plane 1 m ≤ 2*b*B^2
  linarith [mul_nonneg H.pb.le (sq_nonneg B)]

private theorem squeeze {k D T r:ℝ} (H:Control a b)
    (ka:a≤ k) (kb:k≤ b)
    (e:D=k*T) (l:a*r^2/1024≤ D) (u:D≤2*b*((b/a)*|r|)^2):
    a/b/512*r^2 ≤ 2*T ∧ 2*T ≤ 4*(b/a)^3*r^2:=by
  have kp:=H.pa.trans_le ka
  have dp:=le_trans (by have:=H.pa; positivity) l
  have tp:0≤ T:=(mul_nonneg_iff_of_pos_left kp).mp (by rw [←e];exact dp)
  rw [mul_pow,sq_abs] at u
  constructor
  · apply le_of_mul_le_mul_left _ H.pb
    have h:=mul_le_mul_of_nonneg_right kb tp
    calc
      b*(a/b/512*r^2)=2*(a*r^2/1024):=by have:=H.pb;field_simp;ring
      _≤ b*(2*T):=by linarith
  · apply le_of_mul_le_mul_left _ H.pa
    have h:=mul_le_mul_of_nonneg_right ka tp
    calc
      a*(2*T)≤2*(2*b*((b/a)^2*r^2)):=by linarith
      _=a*(4*(b/a)^3*r^2):=by have:=H.pa;field_simp;ring

theorem Control.curvature (H:Control a b) (hv:Live s v z) (hw:Live s w z) (vw:v≤ w):
    a/b/512*(w-v)^2 ≤ pivot s w z - 2*pivot s ((v+w)/2) z + pivot s v z ∧
    pivot s w z - 2*pivot s ((v+w)/2) z + pivot s v z ≤ 4*(b/a)^3*(w-v)^2:=by
  let m:=(v+w)/2
  let t:=(pivot s v z+pivot s w z)/2
  have hm:Live s m z:=hv.between hw (by unfold m;constructor <;> linarith)
  have ht:t∈Set.Icc (1:ℝ) 2:=by
    unfold t
    constructor <;> linarith [hv.piv.1,hv.piv.2,hw.piv.1,hw.piv.2]
  obtain ⟨c,hc,eq⟩:=chord s m 1 hm.piv ht
  rw [hm.eq] at eq
  have S:=H.k hm.1 hc (1+1) (by norm_num)
  have lo:a*(w-v)^2/1024 ≤ z-kernel 1 s m t:=by
    have G:=kernel_gap hv.1.1.1 hv.1.1.2 hv.1.pos hw.1.pos hv.1.2.2 hw.1.2.2
      (lt_of_lt_of_le zero_lt_one hv.piv.1) (lt_of_lt_of_le zero_lt_one hw.piv.1)
    rw [hv.eq,hw.eq] at G
    change boost v w * kernel 1 s m t ≤ (z+z)/2 at G
    unfold boost at G
    linarith [mul_le_mul_of_nonneg_right (H.k hm.1 ht 1 (by norm_num)).1 (sq_nonneg (w-v))]
  have gap:=squeeze (T:=t-pivot s m z) H S.1 S.2 (by rw [neg_mul] at eq;linarith)
    lo (H.mid_bound hv hw hm)
  have e:pivot s w z - 2*pivot s m z + pivot s v z=2*(t-pivot s m z):=by unfold t;ring
  rw [←e] at gap
  exact gap

end YoungWu.Divided
end

-- DividedLegendre
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Divided
open Filter Topology

variable {s v w z t a b:ℝ}

theorem Live.near (hz:Live s v z):∀ᶠ x in 𝓝 z, Live s v x:=
  (eventually_mem_set.mpr (Ioo_mem_nhds hz.2.1 hz.2.2)).mono fun _ hx=>⟨hz.1,hx⟩

theorem Live.ct (hz:Live s v z):ContinuousAt (pivot s v) z:=by
  obtain ⟨a,b,H⟩:=control_exists
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  filter_upwards [hz.near,Metric.ball_mem_nhds z (mul_pos H.pa hp)] with x hx he
  have g:=H.inverse hz.1 hx.piv hz.piv
  rw [hx.eq,hz.eq] at g
  rw [Metric.mem_ball,Real.dist_eq] at he
  rw [Real.dist_eq]
  exact lt_of_mul_lt_mul_left ((g.trans_lt he)) H.pa.le

theorem Live.hasDeriv (hz:Live s v z):
    HasDerivAt (pivot s v) (-kernel 2 s v (pivot s v z))⁻¹ z:=by
  have u:=lt_of_lt_of_le zero_lt_one hz.piv.1
  exact HasDerivAt.of_local_left_inverse hz.ct (kernel_deriv u s v 1)
    (neg_ne_zero.mpr (kernel_pos hz.1.1.1 hz.1.pos u 2).ne') (hz.near.mono fun _ hx=> hx.eq)

noncomputable def dual (s v z:ℝ) := kernel 0 s v (pivot s v z)+z*pivot s v z

theorem Live.envelope (hz:Live s v z):HasDerivAt (dual s v) (pivot s v z) z:=by
  have u:=lt_of_lt_of_le zero_lt_one hz.piv.1
  have j:=(kernel_deriv u s v 0).comp z hz.hasDeriv
  apply (j.add ((hasDerivAt_id' z).mul hz.hasDeriv)).congr_deriv
  rw [show 0+1=(1:ℕ) by rfl, hz.eq]
  ring

noncomputable def diff2 (s v w z:ℝ):ℝ:=dual s w z-2*dual s ((v+w)/2) z+dual s v z

theorem dual_chord (hv:Live s v z) (hw:Live s w z) (iv:Live s v t) (iw:Live s w t)
    (vw:v≤ w) (zt:z< t):
    ∃ x,Live s v x ∧ Live s w x ∧
    diff2 s v w t-diff2 s v w z =
      (pivot s w x-2*pivot s ((v+w)/2) x+pivot s v x)*(t-z):=by
  let f:=fun x=> pivot s w x-2*pivot s ((v+w)/2) x+pivot s v x
  have d:∀ x ∈ Set.Icc z t, HasDerivAt (diff2 s v w) (f x) x:=by
    intro x hx
    have vx:=hv.convex iv hx
    have wx:=hw.convex iw hx
    have mx:=vx.between wx (show (v+w)/2∈Set.Icc v w by constructor <;> linarith)
    exact (wx.envelope.sub (mx.envelope.const_mul 2)).add vx.envelope
  obtain ⟨x,hx,e⟩:=exists_hasDerivAt_eq_slope (diff2 s v w) f zt
    (fun x hx=>(d x hx).continuousAt.continuousWithinAt) (fun x hx=> d x (Set.Ioo_subset_Icc_self hx))
  have i:=Set.Ioo_subset_Icc_self hx
  exact ⟨x,hv.convex iv i,hw.convex iw i,((eq_div_iff (sub_pos.mpr zt).ne').mp e).symm⟩

theorem Control.dual_gap (H:Control a b) (hv:Live s v z) (hw:Live s w z)
    (iv:Live s v t) (iw:Live s w t) (vw:v≤ w) (zt:z< t):
    a/b/512*(w-v)^2*(t-z) ≤ diff2 s v w t-diff2 s v w z ∧
    diff2 s v w t-diff2 s v w z ≤ 4*(b/a)^3*(w-v)^2*(t-z):=by
  obtain ⟨x,vx,wx,eq⟩:=dual_chord hv hw iv iw vw zt
  obtain ⟨p,q⟩:=H.curvature vx wx vw
  rw [eq]
  exact ⟨mul_le_mul_of_nonneg_right p (sub_nonneg.mpr zt.le),
    mul_le_mul_of_nonneg_right q (sub_nonneg.mpr zt.le)⟩

end YoungWu.Divided
end

-- DividedWeight
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Divided
open scoped ContDiff

noncomputable def amplitude (s v z:ℝ):ℝ:=(sqrt (kernel 2 s v (pivot s v z)))⁻¹

structure Weights (W:ℝ):Prop where
  pos : 0< W
  upper : ∀ {s v z},Live s v z → |amplitude s v z|≤ W
  lipschitz : ∀ {s v w z},Live s v z → Live s w z →
    |amplitude s v z-amplitude s w z|≤ W*|v-w|

noncomputable def pairWt (s z t v:ℝ):ℝ:=amplitude s v t*amplitude s v z

variable {s z t v w W:ℝ}

theorem Weights.prod (h:Weights W) (iv:Live s v z) (jv:Live s v t):|pairWt s z t v|≤ W^2:=by
  rw [pairWt,abs_mul,sq]
  exact mul_le_mul (h.upper jv) (h.upper iv) (abs_nonneg _) h.pos.le

theorem Weights.delta (h:Weights W) (iv:Live s v z) (jv:Live s v t)
    (iw:Live s w z) (jw:Live s w t):
    |pairWt s z t v-pairWt s z t w|≤2*W^2*|v-w|:=by
  have e:pairWt s z t v-pairWt s z t w=
      amplitude s v t*(amplitude s v z-amplitude s w z)+
        (amplitude s v t-amplitude s w t)*amplitude s w z:=by unfold pairWt;ring
  rw [e]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  have p:=mul_le_mul (h.upper jv) (h.lipschitz iv iw) (abs_nonneg _) h.pos.le
  have q:=mul_le_mul (h.lipschitz jv jw) (h.upper iw) (abs_nonneg _)
    (mul_nonneg h.pos.le (abs_nonneg _))
  exact (add_le_add p q).trans (by ring_nf;exact le_rfl)

end YoungWu.Divided
end

-- DividedDelta
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Divided

noncomputable def lo (a b:ℝ):ℝ:=a/b/128
noncomputable def hi (a b:ℝ):ℝ:=16*(b/a)^3
noncomputable def lam (a b F z t:ℝ) (L:ℕ):ℝ:=lo a b*(F*(t-z))/(L:ℝ)^2
noncomputable def wave (s F θ z t:ℝ) (L y:ℕ):ℝ:=
  θ*y + F*(dual s (y/L) t-dual s (y/L) z)

def Common (s z t:ℝ) (L y:ℕ):Prop:=Live s (y/L) z ∧ Live s (y/L) t

variable {a b s z t F:ℝ} {L y:ℕ}

theorem Control.lo_pos (H:Control a b):0< lo a b:=by
  have:=H.pa;have:=H.pb;unfold lo;positivity

theorem Control.rat (H:Control a b):1 ≤ hi a b/lo a b:=by
  rw [le_div_iff₀ H.lo_pos,one_mul]
  unfold lo hi
  have c:a/b≤1:=(div_le_one H.pb).mpr (H.ua.trans H.lb)
  linarith [one_le_pow₀ H.ratio (n:=3)]

theorem Control.lam_pos (H:Control a b) (fp:0< F) (zt:z< t) (lp:0< L):0< lam a b F z t L:=by
  have:=H.lo_pos;have:=sub_pos.mpr zt
  unfold lam;positivity

theorem grid (L y:ℕ):(((y:ℝ)/L+((y+1+1:ℕ):ℝ)/L)/2)=((y+1:ℕ):ℝ)/L ∧
    ((y+1+1:ℕ):ℝ)/L-(y:ℝ)/L=2/L:=by
  push_cast
  constructor <;> ring

theorem wave_identity (s F θ z t:ℝ) (L y:ℕ):
    (wave s F θ z t L (y+1+1)-wave s F θ z t L (y+1))-
      (wave s F θ z t L (y+1)-wave s F θ z t L y)=
      F*(diff2 s ((y:ℝ)/L) (((y+1+1:ℕ):ℝ)/L) t -
        diff2 s ((y:ℝ)/L) (((y+1+1:ℕ):ℝ)/L) z):=by
  simp only [wave,diff2,(grid L y).1]
  push_cast
  ring

theorem Control.discrete (H:Control a b) (fp:0< F) (zt:z< t) (lp:0< L) (θ:ℝ)
    (u:Common s z t L y) (v:Common s z t L (y+1+1)):
    let f:=wave s F θ z t L
    lam a b F z t L ≤ (f (y+1+1)-f (y+1))-(f (y+1)-f y) ∧
    (f (y+1+1)-f (y+1))-(f (y+1)-f y) ≤ hi a b/lo a b*lam a b F z t L:=by
  have e:=H.dual_gap u.1 v.1 u.2 v.2 (by gcongr;omega) zt
  rw [(grid L y).2] at e
  dsimp only
  rw [wave_identity]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left e.1 fp.le)
    unfold lam lo
    exact le_of_eq (by ring)
  · apply (mul_le_mul_of_nonneg_left e.2 fp.le).trans
    unfold lam
    conv_rhs=>rw [←mul_div_assoc,←mul_assoc,div_mul_cancel₀ _ H.lo_pos.ne']
    unfold hi
    exact le_of_eq (by ring)

end YoungWu.Divided
end

-- DividedVan
section
open Finset Real
open scoped Classical ComplexConjugate
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace YoungWu.Divided

variable {a b s z t F W:ℝ} {L i j:ℕ}

noncomputable def unitBound (a b:ℝ) := 1+8*(hi a b/lo a b*sqrt (lo a b)+(sqrt (lo a b))⁻¹)

noncomputable def pairCost (R:ℝ) (L:ℕ):ℝ:=1+sqrt R+L/sqrt R

theorem pairCost_pos (R:ℝ) (L:ℕ):0< pairCost R L:=by unfold pairCost; positivity

theorem Control.unit_pos (H:Control a b): 0< unitBound a b:=by
  have:=H.lo_pos
  have:=H.pa
  have:=H.pb
  unfold unitBound hi
  positivity

theorem Control.evaluate (H:Control a b) (fp:0< F) (zt:z< t)
    (lp:0< L) {q:ℝ} (ql:q≤ L):
    8*(hi a b/lo a b*q*sqrt (lam a b F z t L)+1/sqrt (lam a b F z t L))+1
      ≤ unitBound a b * pairCost (F*(t-z)) L:=by
  have rc:=zero_le_one.trans H.rat
  have lc:=H.lo_pos
  have fr:=mul_pos fp (sub_pos.mpr zt)
  have sl:0<(L:ℝ):=by exact_mod_cast lp
  have e:sqrt (lam a b F z t L)=sqrt (lo a b)*sqrt (F*(t-z))/L:=by
    rw [lam, Real.sqrt_div (by positivity),sqrt_sq sl.le,sqrt_mul lc.le]
  rw [e]
  apply le_trans (b:=8*(hi a b/lo a b*L*(sqrt (lo a b)*sqrt (F*(t-z))/L)+
    1/(sqrt (lo a b)*sqrt (F*(t-z))/L))+1)
  · gcongr
  let x:=hi a b/lo a b*sqrt (lo a b)
  let y:ℝ:=(sqrt (lo a b))⁻¹
  let u:=sqrt (F*(t-z))
  let v:ℝ:=L/sqrt (F*(t-z))
  have xp:0≤ x:=by unfold x;positivity
  have yp:0≤ y:=by unfold y;positivity
  have up:0≤ u:=by unfold u;positivity
  have vp:0≤ v:=by unfold v;positivity
  calc
    _=8*(x*u+y*v)+1:=by unfold x u y v;field_simp
    _≤(1+8*(x+y))*(1+u+v):=by nlinarith [mul_nonneg xp vp,mul_nonneg yp up]

theorem Control.initialSegment (H:Control a b) (fp:0< F) (zt:z< t)
    (lp:0< L) (θ:ℝ) (ij:i≤ j) (len:j≤ i+L)
    (live:∀ y∈Ioc i j, Common s z t L y):
    ‖∑ y∈Ioc i j,eK (wave s F θ z t L y)‖≤
      unitBound a b*pairCost (F*(t-z)) L:=by
  rcases eq_or_lt_of_le ij with eq|lt
  · rw [eq,Ioc_self,sum_empty,norm_zero]
    exact mul_nonneg H.unit_pos.le (pairCost_pos ..).le
  let f:=wave s F θ z t L
  have q:i≤ j-1:=by omega
  have o:∀ n,i< n→n< j-1→
      lam a b F z t L ≤ (f (n+1+1)-f (n+1))-(f (n+1)-f n) ∧
      (f (n+1+1)-f (n+1))-(f (n+1)-f n) ≤ hi a b/lo a b*lam a b F z t L:=
    fun n hn nk=> H.discrete fp zt lp θ (live n (mem_Ioc.mpr (by omega)))
      (live (n+1+1) (mem_Ioc.mpr (by omega)))
  have ev:=vdC_second_derivative (f:=f) q (H.lam_pos fp zt lp) H.rat
    (fun n hn nk=>(o n hn nk).1) (fun n hn nk=>(o n hn nk).2)
  have cut:Ioc i j=insert j (Ioc i (j-1)):=by ext y;simp only [mem_Ioc,mem_insert];omega
  rw [cut,sum_insert (by simp;omega),add_comm]
  apply (norm_add_le ..).trans
  rw [eK_norm]
  apply (add_le_add_left ev 1).trans
  apply H.evaluate fp zt lp
  rw [sub_le_iff_le_add]
  exact_mod_cast (show j-1≤ L+i by omega)

end YoungWu.Divided
end

-- DividedSpread
section
open Finset Real
open scoped Classical ComplexConjugate
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace YoungWu.Divided

variable {a b s z t F W:ℝ} {L i j:ℕ}

theorem common_range (s z t:ℝ) (L i j:ℕ):
    ∃ m n,i≤ m ∧ m≤ n ∧ n≤ max i j ∧
      {y∈Ioc i j | Common s z t L y}=Ioc m n:=by
  let S:={y∈Ioc i j | Common s z t L y}
  by_cases h:S.Nonempty
  · let r:=S.min' h
    let q:=S.max' h
    obtain ⟨ir,hr⟩:=mem_filter.mp (show r∈S from S.min'_mem h)
    obtain ⟨iq,hq⟩:=mem_filter.mp (show q∈S from S.max'_mem h)
    have rq:r≤ q:=S.le_max' r (S.min'_mem h)
    have lo:=(mem_Ioc.mp ir).1
    have hi:=(mem_Ioc.mp iq).2
    refine ⟨r-1,q,by omega,by omega,by omega,?_⟩
    ext y
    rw [mem_Ioc]
    constructor
    · intro hy
      have ry:r≤ y:=S.min'_le y hy
      exact ⟨by omega,S.le_max' y hy⟩
    · rintro ⟨my,yq⟩
      have ry:r≤ y:=by omega
      have mid:(y:ℝ)/L∈Set.Icc ((r:ℝ)/L) ((q:ℝ)/L):=by
        constructor <;> gcongr
      exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),
        hr.1.between hq.1 mid,hr.2.between hq.2 mid⟩
  · exact ⟨i,i,le_rfl,le_rfl,le_max_left ..,
      (not_nonempty_iff_eq_empty.mp h).trans (by simp)⟩

theorem Weights.ab (h:Weights W) (lp:0< L) (ij:i< j) (len:j≤ i+L)
    (live:∀ y∈Ioc i j, Common s z t L y):
    let w:=fun y:ℕ=> pairWt s z t (y/L)
    |w j|+∑ y∈Ioc i (j-1),|w (y+1)-w y|≤3*W^2:=by
  intro w
  have jp:=live j (mem_Ioc.mpr ⟨ij,le_rfl⟩)
  have p:|w j|≤ W^2:=h.prod jp.1 jp.2
  have d:∀ y∈Ioc i (j-1),|w (y+1)-w y|≤2*W^2/L:=by
    intro y hy
    obtain ⟨yi,yj⟩:=mem_Ioc.mp hy
    have u:=live y (mem_Ioc.mpr (by omega))
    have v:=live (y+1) (mem_Ioc.mpr (by omega))
    apply (h.delta v.1 v.2 u.1 u.2).trans
    rw [←sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_of_nonneg (by positivity),
      ←mul_div_assoc,mul_one]
  have count:((Ioc i (j-1)).card:ℝ)≤ L:=by
    rw [Nat.card_Ioc]
    exact_mod_cast (show j-1-i≤ L by omega)
  apply (add_le_add p (sum_le_sum d)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (add_le_add_right (mul_le_mul_of_nonneg_right count (by positivity:0≤2*W^2/L)) _).trans
  rw [mul_div_cancel₀ _ (by positivity)]
  linarith

noncomputable def spread (a b W:ℝ):ℝ:=3*W^2*unitBound a b

theorem Control.spread_pos (H:Control a b) (h:Weights W):0< spread a b W:=by
  have:=H.unit_pos;have:=h.pos;unfold spread;positivity

theorem Control.pair_sum (H:Control a b) (h:Weights W) (fp:0< F) (zt:z< t)
    (lp:0< L) (θ:ℝ) (ij:j≤ i+L):
    ‖∑ y∈Ioc i j with Common s z t L y,
      (pairWt s z t (y/L):ℂ)*eK (wave s F θ z t L y)‖ ≤
      spread a b W * pairCost (F*(t-z)) L:=by
  obtain ⟨m,n,im,mn,nj,e⟩:=common_range s z t L i j
  have len:n≤ m+L:=by omega
  have live:∀ y∈Ioc m n, Common s z t L y:=by
    intro y hy;rw [←e] at hy;exact (mem_filter.mp hy).2
  rw [e]
  rcases mn.eq_or_lt with hmn|hmn
  · rw [hmn,Ioc_self,sum_empty,norm_zero]
    exact mul_nonneg (H.spread_pos h).le (pairCost_pos ..).le
  have P:=mul_nonneg H.unit_pos.le (pairCost_pos (F*(t-z)) L).le
  apply (PSScratch.TypeI.abel_summation_Ioc mn (fun y=> pairWt s z t (y/L))
    (fun y=> eK (wave s F θ z t L y)) P
    (fun r mr rn=> H.initialSegment fp zt lp θ mr (rn.trans len) (fun y hy=>
      live y (mem_Ioc.mpr ⟨(mem_Ioc.mp hy).1,(mem_Ioc.mp hy).2.trans rn⟩)))).trans
  rw [spread,mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.ab lp hmn len live) P

end YoungWu.Divided
end

-- DividedTone
section
open Finset Real
open scoped Classical ComplexConjugate
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace YoungWu.Divided

noncomputable def pitch (F X:ℝ) (m:ℕ):ℝ:=m*X/F

noncomputable def tone (s F X v:ℝ) (m:ℕ):ℂ:=
  if Live s v (pitch F X m) then
    (amplitude s v (pitch F X m):ℂ)*eK (F*dual s v (pitch F X m)-m*X*v)
  else 0

noncomputable def dualSum (s F X v:ℝ) (Q:ℕ):ℂ:=∑m∈Ioc 0 Q,tone s F X v m

variable {a b s F X W:ℝ} {L i j m n:ℕ}

theorem Weights.tone_le (h:Weights W) (s F X v:ℝ) (m:ℕ):‖tone s F X v m‖≤ W:=by
  rw [tone]
  split
  · next hz=> rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,eK_norm,mul_one];exact h.upper hz
  · rw [norm_zero];exact h.pos.le

theorem tone_prod (s F X:ℝ) (m n y L:ℕ):
    tone s F X (y/L) n * conj (tone s F X (y/L) m)=
      if Common s (pitch F X m) (pitch F X n) L y then
        (pairWt s (pitch F X m) (pitch F X n) (y/L):ℂ)*
          eK (wave s F (-((n:ℝ)-m)*X/L) (pitch F X m) (pitch F X n) L y)
      else 0:=by
  by_cases hm:Live s (y/L) (pitch F X m)
  · by_cases hn:Live s (y/L) (pitch F X n)
    · simp only [Common,hm,hn,and_self,ite_true,tone,map_mul,Complex.conj_ofReal,pairWt,
        Complex.ofReal_mul]
      rw [mul_mul_mul_comm,←eK_sub]
      congr 2
      unfold wave
      ring
    · simp [tone,Common,hn]
  · simp [tone,Common,hm]

theorem Control.correlate (H:Control a b) (h:Weights W) (fp:0< F) (xp:0< X)
    (s:ℝ) (lp:0< L) (ij:j≤ i+L) (mn:m< n):
    ‖∑y∈Ioc i j,tone s F X (y/L) n * conj (tone s F X (y/L) m)‖ ≤
      spread a b W * pairCost (X*((n:ℝ)-m)) L:=by
  simp_rw [tone_prod]
  rw [←sum_filter]
  have zt:pitch F X m< pitch F X n:=by unfold pitch;gcongr
  have kv:F*(pitch F X n-pitch F X m)=X*((n:ℝ)-m):=by unfold pitch;field_simp
  rw [←kv]
  exact H.pair_sum h fp zt lp _ ij

end YoungWu.Divided
end

-- DividedSpacing
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Divided

private theorem single_step (n:ℕ):
    1/sqrt ((n:ℝ)+1) ≤ 2*(sqrt ((n:ℝ)+1)-sqrt n):=by
  let x:=sqrt ((n:ℝ)+1)
  let y:=sqrt n
  have hx:0< x:=by unfold x;positivity
  have hy:y≤ x:=by unfold y x;gcongr;linarith
  have e:x^2=(n:ℝ)+1:=sq_sqrt (by positivity)
  have d:y^2=(n:ℝ):=sq_sqrt (by positivity)
  change 1/x≤2*(x-y)
  rw [div_le_iff₀ hx]
  nlinarith [sq_nonneg (x-y)]

theorem inverse_sum (q:ℕ):∑m∈Ioc 0 q,1/sqrt m ≤ 2*sqrt q:=by
  induction q with
  | zero=> simp
  | succ q ih=>
    rw [sum_Ioc_succ_top (Nat.zero_le q),Nat.cast_succ]
    linarith [single_step q]

theorem reverse_pairs {α:Type} [AddCommMonoid α] (q:ℕ) (f:ℕ→α):
    (∑m∈Ioc 0 q,f (q+1-m))=∑m∈Ioc 0 q,f m:=by
  refine sum_bij' (fun m _=> q+1-m) (fun m _=> q+1-m) ?_ ?_ ?_ ?_ (fun _ _=> rfl)
  all_goals intro m hm;rw [mem_Ioc] at hm;try rw [mem_Ioc]
  all_goals omega

noncomputable def rowCost (X:ℝ) (L Q:ℕ):ℝ:=
  Q*(1+sqrt (X*Q))+(L/sqrt X)*(2*sqrt Q)

theorem rowCost_nonneg (X:ℝ) (L Q:ℕ):0≤ rowCost X L Q:=by unfold rowCost;positivity

theorem pair_sequence {X:ℝ} (xp:0< X) (L q Q:ℕ) (qq:q≤ Q):
    (∑m∈Ioc 0 q,pairCost (X*(((q+1:ℕ):ℝ)-m)) L) ≤ rowCost X L Q:=by
  calc
    _ = ∑m∈Ioc 0 q,pairCost (X*(m:ℝ)) L:=by
      rw [←reverse_pairs q (fun m=> pairCost (X*(m:ℝ)) L)]
      refine sum_congr rfl fun m hm=>?_
      rw [Nat.cast_sub (by have:=(mem_Ioc.mp hm).2;omega)]
    _ ≤ ∑m∈Ioc 0 q,(1+sqrt (X*Q)+(L/sqrt X)*(1/sqrt m)):=by
      refine sum_le_sum fun m hm=>?_
      rw [pairCost,sqrt_mul xp.le]
      have h:(m:ℝ)≤ Q:=Nat.cast_le.mpr ((mem_Ioc.mp hm).2.trans qq)
      rw [←sqrt_mul xp.le,show (L/sqrt X)*(1/sqrt m)=L/sqrt (X*(m:ℝ)) by
        rw [sqrt_mul xp.le];simp only [div_eq_mul_inv,mul_inv];ring]
      gcongr
    _ ≤ _:=by
      rw [sum_add_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,←mul_sum,rowCost]
      have g:2*sqrt q≤2*sqrt Q:=by gcongr
      exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr qq) (by positivity))
        (mul_le_mul_of_nonneg_left ((inverse_sum q).trans g) (by positivity))

private theorem norm_square_add (z w:ℂ):
    ‖z+w‖^2=‖z‖^2+‖w‖^2+2*(w*conj z).re:=by
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem second_moment {ι:Type} (S:Finset ι) (f:ℕ→ι→ℂ) (Q:ℕ) {A B:ℝ}
    (diag:∀n∈Ioc 0 Q,∑y∈S,‖f n y‖^2≤ A)
    (off:∀q< Q,∑m∈Ioc 0 q,‖∑y∈S,f (q+1) y*conj (f m y)‖≤ B):
    ∑y∈S,‖∑m∈Ioc 0 Q,f m y‖^2 ≤ Q*(A+2*B):=by
  induction Q with
  | zero=> simp
  | succ q ih=>
    have h:=ih (fun n hn=> diag n (by simp only [mem_Ioc] at *;omega))
      (fun r hr=> off r (by omega))
    simp_rw [sum_Ioc_succ_top (Nat.zero_le q),norm_square_add]
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,Nat.cast_succ]
    have v:(∑y∈S, (f (q+1) y * conj (∑m∈Ioc 0 q,f m y)).re) ≤ B:=by
      simp_rw [map_sum,mul_sum,Complex.re_sum]
      rw [sum_comm]
      apply le_trans _ (off q (Nat.lt_succ_self _))
      refine sum_le_sum fun m _=>?_
      rw [←Complex.re_sum]
      exact Complex.re_le_norm _
    linarith [diag (q+1) (by simp)]

end YoungWu.Divided
end

-- DividedSpectrum
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Divided

variable {a b s F X W:ℝ} {L i j Q:ℕ}

noncomputable def cutoff (b F X:ℝ):ℕ:=⌊b*F/X⌋₊

theorem cutoff_iff {m:ℕ} (xp:0< X):
    m≤ cutoff b F X ↔ (m:ℝ)*X≤ b*F ∨ m=0:=by
  by_cases h:m=0
  · simp [h]
  rw [or_iff_left h,cutoff,Nat.le_floor_iff' h,le_div_iff₀ xp]

theorem Control.dual_square (H:Control a b) (h:Weights W)
    (fp:0< F) (xp:0< X) (s:ℝ) (lp:0< L) (ij:j≤ i+L) (Q:ℕ):
    ∑y∈Ioc i j,‖dualSum s F X (y/L) Q‖^2 ≤
      Q*(L*W^2+2*(spread a b W*rowCost X L Q)):=by
  apply second_moment (Ioc i j) (fun m y=> tone s F X (y/L) m)
  · intro n _
    have e:((Ioc i j).card:ℝ)≤ L:=by
      rw [Nat.card_Ioc]
      exact_mod_cast (show j-i≤ L by omega)
    apply le_trans (b:=∑_y∈Ioc i j,W^2)
    · exact sum_le_sum (fun _ _=> pow_le_pow_left₀ (norm_nonneg _) (h.tone_le ..) 2)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right e (sq_nonneg _)
  · intro q hq
    apply le_trans _ (mul_le_mul_of_nonneg_left (pair_sequence xp L q Q hq.le) (H.spread_pos h).le)
    rw [mul_sum]
    exact sum_le_sum fun m hm=> H.correlate h fp xp s lp ij
      (Nat.lt_succ_of_le (mem_Ioc.mp hm).2)

theorem rowCost_mul (xp:0< X) (bc:(Q:ℝ)*X≤ b*F) (L:ℕ):
    X*rowCost X L Q ≤ b*F*(1+sqrt (b*F))+2*L*sqrt (b*F):=by
  have eq:X*rowCost X L Q=(Q:ℝ)*X*(1+sqrt (Q*X))+2*L*sqrt (Q*X):=by
    rw [rowCost,mul_comm X (Q:ℝ),sqrt_mul (Nat.cast_nonneg _)]
    have xx:=sq_sqrt xp.le
    have hx:=sqrt_pos.mpr xp
    have x: X/sqrt X=sqrt X:=by rw [div_eq_iff hx.ne',←sq,xx]
    calc
      _=(Q:ℝ)*X*(1+sqrt Q*sqrt X)+2*L*sqrt Q*(X/sqrt X):=by ring
      _=_:=by rw [x];ring
  rw [eq]
  have nn:0≤b*F:=le_trans (by positivity) bc
  gcongr

noncomputable def dualRate (F X:ℝ) (L:ℕ):ℝ:=(L:ℝ)/X+F*sqrt F/X^2+L*sqrt F/X^2

noncomputable def dualConst (a b W:ℝ):ℝ:=
  b*(W^2+2*spread a b W*(2*b*sqrt b+2*sqrt b))

theorem Control.dual_bound (H:Control a b) (h:Weights W)
    (fu:1≤ F) (xp:0< X) (s:ℝ) (lp:0< L) (ij:j≤ i+L) (bc:(Q:ℝ)*X≤ b*F):
    ∑y∈Ioc i j,‖dualSum s F X (y/L) Q‖^2 ≤ F*dualConst a b W*dualRate F X L:=by
  have fp:=zero_lt_one.trans_le fu
  have bp:=H.pb
  have sp:=H.spread_pos h
  have r:0≤ dualRate F X L:=by unfold dualRate;positivity
  let D:=dualRate F X L
  have t:((L:ℝ)/X)≤ D:=by unfold D dualRate;exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have j1:F*sqrt F/X^2≤ D:=by unfold D dualRate;exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have j2:L*sqrt F/X^2≤ D:=by unfold D dualRate;exact le_add_of_nonneg_left (by positivity)
  have rwc:rowCost X L Q/X≤(2*b*sqrt b+2*sqrt b)*D:=by
    have root:1≤ sqrt (b*F):=by
      rw [←sqrt_one];exact sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le H.lb fu)
    calc
      _ = (X*rowCost X L Q)/X^2:=by field_simp
      _ ≤ (b*F*(2*sqrt (b*F))+2*L*sqrt (b*F))/X^2:=by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact (rowCost_mul xp bc L).trans (add_le_add_left
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _)
      _ = 2*b*sqrt b*(F*sqrt F/X^2)+2*sqrt b*(L*sqrt F/X^2):=by rw [sqrt_mul bp.le];ring
      _ ≤ _:=by rw [add_mul];gcongr
  apply (H.dual_square h fp xp s lp ij Q).trans
  calc
    _≤(b*F/X)*(L*W^2+2*(spread a b W*rowCost X L Q)):=by
      have:=rowCost_nonneg X L Q
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ xp).mpr bc) (by positivity)
    _=F*b*(W^2*(L/X)+2*spread a b W*(rowCost X L Q/X)):=by ring
    _≤ F*b*(W^2*D+2*spread a b W*((2*b*sqrt b+2*sqrt b)*D)):=by gcongr
    _=F*dualConst a b W*dualRate F X L:=by unfold dualConst D;ring

end YoungWu.Divided
end

-- DividedScale
section
open Finset Real
open scoped Classical ComplexConjugate
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace YoungWu.Divided

noncomputable def residue (L h y:ℕ):Finset ℕ:={x∈Ioc L (2*L)|x≡y [MOD h]}

variable {L h y x K:ℕ} {s F:ℝ}

end YoungWu.Divided
end

-- DividedGrid
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Divided

abbrev Point:=ℕ×ℕ
variable {L h y r d:ℕ}

end YoungWu.Divided
end

-- DividedStrips
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Divided

noncomputable def scale (L h:ℕ):ℝ:=(L:ℝ)/h

variable {A:ℝ} {L h r e D:ℕ} {d:ℕ→ℂ}

end YoungWu.Divided
end

-- DividedCut
section
open Finset Real
open scoped Classical ComplexConjugate
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace YoungWu.Divided
open PSScratch.FiniteFourierCutoff

theorem window {ι:Type} (S:Finset ι) (k:ι→ℕ) (g:ι→ℂ) {N:ℕ}
    (hk:∀z∈S,k z≤ N) (i j:ℕ) {M:ℝ} (mp:0≤ M)
    (h:∀θ:ℝ,‖∑z∈S,eK (θ*(k z))*g z‖≤ M):
    ‖∑z∈S with i< k z ∧ k z≤ j,g z‖≤(2+log ((N+1:ℕ):ℝ))*M:=by
  let B:=min j N
  let F:=fun (_:Unit) (u:ℕ)=>∑z∈S with k z=u,g z
  have hit:∀z∈S,k z∈range (N+1):=fun z hz=> mem_range.mpr (Nat.lt_succ_of_le (hk z hz))
  have t:∀ θ:ℝ,∑x∈({()}:Finset Unit),‖∑u∈range (N+1),eK (θ*u)*F x u‖≤ M:=by
    intro θ
    rw [sum_singleton]
    apply le_trans _ (h θ)
    refine le_of_eq (congrArg norm ?_)
    rw [←sum_fiberwise_of_maps_to hit]
    refine sum_congr rfl fun u _=>?_
    rw [mul_sum]
    exact sum_congr rfl fun z hz=> by rw [(mem_filter.mp hz).2]
  have v:=indicator_Ioc_fourier_sum ({()}:Finset Unit) (Q:=N+1) (A:=i) (B:=B)
    (by omega) (fun _ hu=> mem_range.mp hu) (by unfold B;omega) F mp t
  rw [sum_singleton] at v
  apply le_trans _ v
  have ok:∀z∈S, (i< k z ∧ k z≤ j)↔(i< k z ∧ k z≤ B):=by
    intro z hz;have:=hk z hz;unfold B;omega
  rw [filter_congr ok]
  refine le_of_eq (congrArg norm ?_)
  let U:={u∈range (N+1)|i< u ∧ u≤ B}
  have m:∀z∈S.filter (fun z=> i< k z ∧ k z≤ B),k z∈U:=by
    intro z hz
    obtain ⟨hz,p⟩:=mem_filter.mp hz
    exact mem_filter.mpr ⟨hit z hz,p⟩
  rw [←sum_fiberwise_of_maps_to m]
  refine sum_congr rfl fun u hu=> sum_congr ?_ (fun _ _=> rfl)
  ext z
  simp only [mem_filter]
  obtain ⟨l,r⟩:=(mem_filter.mp hu).2
  constructor
  · exact fun h=>⟨h.1.1,h.2⟩
  · rintro ⟨h,e⟩;exact ⟨⟨h,e.symm ▸ And.intro l r⟩,e⟩

end YoungWu.Divided
end

-- DividedBand
section
open Finset Real
open scoped Classical ComplexConjugate
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace YoungWu.Divided

noncomputable def tax (L:ℕ):ℝ:=2+log ((2*L+1:ℕ):ℝ)

variable {L h D i j:ℕ} {R A:ℝ} {b:ℕ→ℂ}

theorem tax_one (L:ℕ):1≤ tax L:=by
  have e:=log_nonneg (show 1≤((2*L+1:ℕ):ℝ) by exact_mod_cast Nat.succ_pos (2*L))
  unfold tax;linarith

end YoungWu.Divided
end

-- DividedUniform
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Divided

noncomputable def budget (L C D:ℕ) (Y δ:ℝ):ℝ:=
  1/(D:ℝ)^2 + 1/(Y*δ^2*D) + 1/((C:ℝ)/2) +
  (4*Y*D)*sqrt (4*Y*D)/(L*((C:ℝ)/2)^2) + sqrt (4*Y*D)/((C:ℝ)/2)^2

variable {h L C D i:ℕ} {A Y δ R:ℝ} {b:ℕ→ℂ}

end YoungWu.Divided
end

-- DividedKloosterman
section
open Finset Real
open scoped Classical ComplexConjugate
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace YoungWu.Divided
open Erdos287.MaassPoincare

noncomputable def inverseW (r:ℕ→ℂ) (t:ℕ→ℤ) (c u:ℕ):ℂ:=
  if hc:c=0 then 0 else
    letI : NeZero c:=⟨hc⟩
    if IsUnit (u:ZMod c) then r c * ZMod.stdAddChar ((t c:ZMod c)*(u:ZMod c)⁻¹) else 0

noncomputable def kl (c m:ℕ) (t:ℤ):ℂ:=
  if hc:c=0 then 0 else
    letI : NeZero c:=⟨hc⟩
    kloostermanSum c m t

variable {c L i C:ℕ} {r b:ℕ→ℂ}

private theorem e_nat (m u c:ℕ) [NeZero c]:
    ZMod.stdAddChar ((m:ZMod c)*(u:ZMod c))=eK ((u:ℝ)*m/c):=by
  have d:=ZMod.stdAddChar_coe (N:=c) ((m:ℤ)*(u:ℤ))
  push_cast at d
  rw [d,eK]
  congr 1
  push_cast
  ring

theorem open_kl (r:ℕ→ℂ) (t:ℕ→ℤ) (cp:0< c) (m:ℕ):
    (∑u∈range c,inverseW r t c u * eK ((u:ℝ)*m/c))=r c*kl c m (t c):=by
  letI : NeZero c:=⟨cp.ne'⟩
  simp only [inverseW,dite_eq_right cp.ne',kl,kloostermanSum,ite_mul,zero_mul]
  rw [←sum_filter,mul_sum]
  symm
  refine sum_bij (fun (u:(ZMod c)ˣ) _=>(u:ZMod c).val) ?_ ?_ ?_ ?_
  · intro u _
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),by rw [ZMod.natCast_zmod_val];exact u.isUnit⟩
  · intro u _ v _ eq
    exact Units.ext (ZMod.val_injective c eq)
  · intro u hu
    obtain ⟨i,h⟩:=mem_filter.mp hu
    exact ⟨h.unit,mem_univ _,by rw [IsUnit.unit_spec,ZMod.val_natCast_of_lt (mem_range.mp i)]⟩
  · intro u _
    rw [←e_nat,ZMod.natCast_zmod_val,ZMod.inv_coe_unit,AddChar.map_add_eq_mul]
    simp only [Int.cast_natCast]
    ring

end YoungWu.Divided
end

-- AngleTrace
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided

noncomputable def term (w a b c:ℕ):ℂ :=
  kl c a b * ((2*π/(c:ℝ):ℝ):ℂ) * signedJ w (4*π*sqrt ((a:ℝ)*b)/c)

noncomputable def pet (w a b:ℕ):ℂ :=
  (if a=b then (1:ℂ) else 0) + ∑' c:ℕ, term w a b c

theorem kl_le (c a b:ℕ) : ‖kl c a b‖≤(c:ℝ):=by
  by_cases z:c=0
  · simp [kl,z]
  let _ : NeZero c:=⟨z⟩
  rw [kl,dite_eq_right z, Erdos287.MaassPoincare.kloostermanSum]
  refine (norm_sum_le _ _).trans ?_
  have one (x:ZMod c):‖ZMod.stdAddChar x‖=1:=Circle.norm_coe _
  simp only [one, sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact_mod_cast (Fintype.card_le_of_injective (fun u:(ZMod c)ˣ=>(u:ZMod c))
    (fun _ _ e=> Units.ext e)).trans_eq (ZMod.card c)

theorem signedJ_quad {w:ℕ} (hw:2≤ w) {X:ℝ} (xp:0≤ X):
    ‖signedJ w X‖≤ tailConst 2*X^2:=by
  have hn:1<2*w-1:=by omega
  let n:=2*w-1
  let q (t:ℝ):ℂ:=1+((X:ℂ)*Complex.I)*(sin t:ℂ)
  have qc:Continuous q:=by unfold q;fun_prop
  have e:(∫ t in -π..π,wave n t*q t)=0:=by
    have c:=wave_cont n
    simp only [q,mul_add,mul_one]
    rw [intervalIntegral.integral_add (c.intervalIntegrable ..)
      ((show Continuous (fun t=> wave n t*((X:ℂ)*Complex.I*(sin t:ℂ))) by fun_prop).intervalIntegrable ..)]
    simp_rw [mul_left_comm (wave n _) ((X:ℂ)*Complex.I)]
    rw [intervalIntegral.integral_const_mul]
    have a:=wave_moment (show 0< n by dsimp [n];omega)
    have b:=wave_moment (show 1< n from hn)
    simp only [pow_zero,pow_one,mul_one] at a b
    rw [a,b,mul_zero,add_zero]
  have u:Continuous (fun t=> wave n t*osc X t):=(wave_cont _).mul (osc_cont _)
  have v:Continuous (fun t=> wave n t*q t):=(wave_cont _).mul qc
  have cut: (∫ t in -π..π,wave n t*osc X t) =
      ∫ t in -π..π,wave n t*(osc X t-q t):=by
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (u.intervalIntegrable ..) (v.intervalIntegrable ..),e,sub_zero]
  have b(t:ℝ):‖wave n t*(osc X t-q t)‖ ≤ tailConst 2*X^2:=by
    rw [norm_mul,wave_norm,one_mul]
    have h:=phase_tail 2 (((X*sin t:ℝ):ℂ)*Complex.I) (osc_norm X t)
    have k:‖((X*sin t:ℝ):ℂ)*Complex.I‖≤ X:=by
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_mul,abs_of_nonneg xp]
      exact mul_le_of_le_one_right xp (abs_sin_le_one _)
    have h':=h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k 2) (tailConst_pos 2).le)
    unfold osc q
    simpa only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,Nat.factorial_zero,
      Nat.factorial_one,Nat.cast_one,div_one,Complex.ofReal_mul,mul_right_comm (X:ℂ) (sin t:ℂ)] using h'
  rw [signedJ,wave_bessel,norm_mul,norm_pow,norm_neg,Complex.norm_I,one_pow,one_mul]
  change ‖(2*(π:ℂ))⁻¹*(∫ t in -π..π,wave n t*osc X t)‖ ≤ _
  rw [cut,norm_mul,norm_inv,norm_mul,Complex.norm_ofNat,Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos pi_pos,←div_eq_inv_mul,div_le_iff₀ (by positivity)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _=> b t)).trans_eq
  rw [sub_neg_eq_add,←two_mul,abs_of_pos (by positivity : 0<2*π)]

theorem term_summable {w:ℕ} (hw:2≤ w) (a b:ℕ): Summable (term w a b):=by
  let X:=4*π*sqrt ((a:ℝ)*b)
  have xp:0≤ X:=by dsimp [X];positivity
  have h:Summable (fun c:ℕ=> (2*π*(tailConst 2*X^2)) * (1/(c:ℝ)^2)):=
    (Real.summable_one_div_nat_pow.mpr (by norm_num:1<(2:ℕ))).mul_left _
  apply Summable.of_norm_bounded h
  intro c
  by_cases z:c=0
  · simp [term,z]
  have cp:0<(c:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero z
  rw [term,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  calc
    _ ≤ (c:ℝ)*(2*π/c)*(tailConst 2*(X/c)^2):=
      mul_le_mul (mul_le_mul_of_nonneg_right (kl_le c a b) (by positivity))
        (signedJ_quad hw (div_nonneg xp cp.le)) (by positivity) (by positivity)
    _ = _:=by field_simp

end YoungWu.Angle
end

-- AngleGcd
section
open Finset

namespace YoungWu.Angle

theorem divisor_uniform {ε : ℝ} (ep : 0 < ε) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ p m : ℕ, 0 < m → m ≤ p →
      (m.divisors.card : ℝ) ≤ V * (p : ℝ) ^ ε := by
  obtain ⟨V, hv, h⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow ep
  refine ⟨V, hv.le, fun p m hm hmp => ?_⟩
  exact (h m hm.ne').trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hmp) ep.le) hv.le)

end YoungWu.Angle
end

-- AngleFarCurve
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
namespace Far

noncomputable def depth (A D V:ℝ):ℝ:=A*D/(4096*V^4)

variable {V D x A:ℝ}

end Far
end YoungWu.Angle
end
