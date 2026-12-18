import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof004
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof005
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.InverseSquare
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof001

/- PairScale05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

structure Scale (η : ℝ) (n q J Y H r k l u K : ℕ) : Prop where
  hn : 1 ≤ n
  hr : 100 ≤ r
  hη : 1000*(r:ℝ) ≤ η*n
  hrn : 1000*r ≤ n
  pos : 1 ≤ u
  small : 10000*u ≤ r
  reserve : 100000*u ≤ r
  hk : 4*n ≤ k*(r/2)
  hl : 0 < l
  hm : 2*n ≤ l*(r/10)
  gain : 6*(520*u*Sparse.fixedDen l (k+1)) ≤ n
  hdiv : Sparse.DivCap (12*n) K
  hK : K ≤ 3^u
  bounds : ((n:ℝ)+1)^q * (K:ℝ)^q ≤ 3^u
  hq : q ≤ H
  hcost : (Single.cost n r:ℝ) ≤ ((n:ℝ)+1)^H
  hprice : Single.cost n r ≤ 3^u
  big : 10*((n:ℝ)+1) ≤ 3^u
  base : Sparse.fixedConstant l (k+1)+(2*k+8*l:ℝ) ≤ 3^u
  index : Y = Moment.threshold q H J
  threshold : ((n:ℝ)+1)^Y ≤ 3^u
  prime : ((n:ℝ)+1)^Y ≤ 3^(n/8)

namespace Scale
variable {n a b q H J Y r k l u K : ℕ} {η : ℝ}

theorem poly (a j : ℕ) (ha : 0 < a) :
    ∃ n₀, ∀ n : ℕ, n₀ ≤ n → 10*(n+1)^j ≤ 3^(n/a) :=
  ⟨_,fun n hn => divPoly 10 j a n ha hn⟩

theorem select_axis (η : ℝ) (he : 0 < η) :
    ∃ a : ℕ, 1000 ≤ a ∧ 1000 ≤ η*a := by
  obtain ⟨a,ha⟩ := exists_nat_gt (1000/η)
  refine ⟨a+1000,by omega,?_⟩
  rw [Nat.cast_add]
  linarith [(div_lt_iff₀ he).mp ha, mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) 1000)]

theorem axis (ha : 1000 ≤ a) (he : 1000 ≤ η*a) (he' : 0 < η)
    (hn : 100*a ≤ n) (hr : r=n/a) :
    100 ≤ r ∧ 1000*(r:ℝ) ≤ η*n ∧ 1000*r ≤ n ∧ n ≤ 2*a*r ∧
      4*n ≤ (32*a)*(r/2) ∧ 2*n ≤ (80*a)*(r/10) := by
  have ha' : 0 < a := by omega
  have h : 100 ≤ r := by rw [hr]; exact (Nat.le_div_iff_mul_le ha').mpr hn
  have h₁ : r*a ≤ n := by rw [hr]; exact Nat.div_mul_le_self _ _
  have h₂ : n ≤ 2*a*r := by
    have ht : n < (r+1)*a := (Nat.div_lt_iff_lt_mul ha').mp (by omega)
    refine ht.le.trans ?_
    rw [mul_right_comm 2 a r]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨h,?_,?_,h₂,?_,?_⟩
  · calc
      _ ≤ η*a*(r:ℝ) := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)
      _ = η*(r*a:ℕ) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast h₁) he'.le
  · exact (Nat.mul_le_mul_right _ ha).trans (by rwa [mul_comm])
  · calc
      _ ≤ 4*(2*a*r) := Nat.mul_le_mul_left _ h₂
      _ = 8*a*r := by ring
      _ ≤ 8*a*(4*(r/2)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  · calc
      _ ≤ 2*(2*a*r) := Nat.mul_le_mul_left _ h₂
      _ = 4*a*r := by ring
      _ ≤ 4*a*(20*(r/10)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

theorem pool (hn : 1 ≤ n) (hr : 1 ≤ r) (ha : n ≤ 2*a*r)
    (hh : 5*(200*a+20) ≤ H) : Single.cost n r ≤ (n+1)^H := by
  have he : 100*n/r ≤ 200*a := by
    have ht : 100*n ≤ 200*a*r :=
      (Nat.mul_le_mul_left _ ha).trans_eq (by ring)
    exact (Nat.div_le_div_right (c := r) ht).trans_eq (Nat.mul_div_cancel _ hr)
  have hbase : poolPrice n ≤ (n+1)^5 := by
    have h : 8 ≤ (n+1)^3 := (by decide : 8 ≤ 2^3).trans (Nat.pow_le_pow_left (by omega) _)
    unfold poolPrice
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)).trans_eq (by ring)
  unfold Single.cost
  refine (Nat.pow_le_pow_left hbase _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)


theorem coeff (he : (n+1)^q ≤ 3^(n/(b*(q+1)))) :
    ((n:ℝ)+1)^q * (↑(3^(n/(b*(q+1))):ℕ):ℝ)^q ≤ 3^(n/b) := by
  set w := n/(b*(q+1))
  have hw : w*(q+1) ≤ n/b := by
    unfold w
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  have hc : (n+1)^q*(3^w)^q ≤ 3^(n/b) := by
    refine (Nat.mul_le_mul_right _ he).trans ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_succ] at hw; omega)
  exact_mod_cast hc

theorem exists_scale (η : ℝ) (he : 0 < η) (q J : ℕ) :
    ∃ n₀ Y H : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ r k l u K : ℕ, Scale η n q J Y H r k l u K := by
  obtain ⟨a,ha,hea⟩ := select_axis η he
  let k := 32*a
  let l := 80*a
  let H := q+5*(200*a+20)
  let Y := Moment.threshold q H J
  let b := 100000*a+4000*Sparse.fixedDen l (k+1)
  have hb₀ : 100000*a ≤ b := Nat.le_add_right _ _
  have hb₁ : 4000*Sparse.fixedDen l (k+1) ≤ b := Nat.le_add_left _ _
  have hb : 0 < b := by omega
  have hb' : 0 < b*(q+1) := by positivity
  obtain ⟨n₁,h₁⟩ := poly b 1 hb
  obtain ⟨n₂,h₂⟩ := poly b H hb
  obtain ⟨n₃,h₃⟩ := poly b Y hb
  obtain ⟨n₄,h₄⟩ := poly (b*(q+1)) q hb'
  obtain ⟨d,hd⟩ := exists_nat_gt (Sparse.fixedConstant l (k+1)+(2*k+8*l:ℝ))
  let n₅ := divThreshold 12 (b*(q+1))
  refine ⟨100*a+n₁+n₂+n₃+n₄+n₅+(d+1)*b,Y,H,?_⟩
  intro n hn
  let r := n/a
  let u := n/b
  let K := 3^(n/(b*(q+1)))
  obtain ⟨hr,hrη,hrn,hno,hk,hm⟩ := axis ha hea (by exact he) (by omega : 100*a ≤ n)
    (rfl : r=n/a)
  have hu : d+1 ≤ u := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have hsmall : 100000*u ≤ r := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr ?_
    rw [mul_right_comm 100000 u a]
    exact (Nat.mul_le_mul_right _ hb₀).trans (by rw [mul_comm]; exact Nat.div_mul_le_self _ _)
  have hgain : 6*(520*u*Sparse.fixedDen l (k+1)) ≤ n := by
    calc
      _ ≤ (4000*Sparse.fixedDen l (k+1))*u := by
        rw [mul_right_comm 520 u,← mul_assoc,← mul_assoc]
        gcongr
        norm_num
      _ ≤ b*u := Nat.mul_le_mul_right _ hb₁
      _ ≤ n := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have hK : K ≤ 3^u := Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_left (Nat.le_mul_of_pos_right b (by omega : 0 < q+1)) hb)
  have hca := pool (by omega : 1 ≤ n) (by omega : 1 ≤ r) hno
    (by unfold H; omega : 5*(200*a+20) ≤ H)
  have hdy : (n+1)^Y ≤ 3^u := le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 10))
    (h₃ n (by omega))
  have hcnt : (n+1)^q ≤ K := le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 10))
    (h₄ n (by omega))
  refine ⟨r,k,l,u,K,by omega,hr,hrη,hrn,by omega,by omega,hsmall,hk,by unfold l; omega,hm,hgain,
    Sparse.divCap_of_threshold (by decide : 0 < 12) hb' (by omega : n₅ ≤ n),hK,
    coeff hcnt,by unfold H; omega,by exact_mod_cast hca,?_,?_,?_,rfl,by exact_mod_cast hdy,?_⟩
  · exact hca.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 10)).trans (h₂ n (by omega)))
  · have h := h₁ n (by omega)
    rw [pow_one] at h
    exact_mod_cast h
  · have hd' : d ≤ 3^u := le_trans (by omega : d ≤ u) (Nat.lt_pow_self (by decide : 1 < 3)).le
    exact hd.le.trans (by exact_mod_cast hd')
  · exact_mod_cast hdy.trans (Nat.pow_le_pow_right (by decide : 0 < 3)
      (Nat.div_le_div_left (by omega : 8 ≤ b) (by decide : 0 < 8)))

end Scale
end Chowla05

/- PairParams05 -/
namespace Chowla05
open Chowla02 Polynomial Finset

namespace Price
variable {K n x z N u g r k l : ℕ} {C : ℝ}

theorem price_nonneg (u : ℕ) : 0 ≤ ((3:ℝ)^(20*u))⁻¹ := by positivity

theorem loss (hu : 1 ≤ u) (hK : (K:ℝ) ≤ 3^u) (hC : 0 ≤ C) (hc : C ≤ 3^u) :
    ((3:ℝ)^(20*u))⁻¹ + 4*((3:ℝ)^(20*u))⁻¹ *
      ((3^u*C)^2*(K*3^u)^2) ≤ ((3:ℝ)^u)⁻¹ := by
  have he : (3^u*C)^2*(K*3^u)^2 ≤ (3:ℝ)^(8*u) := by
    refine le_trans (b := ((3:ℝ)^u*3^u)^2*(3^u*3^u)^2) (by gcongr) ?_
    rw [show 8*u = u*8 by omega,pow_mul]
    exact le_of_eq (by ring)
  field_simp
  have ha : (1:ℝ) ≤ 3^(8*u) := one_le_pow₀ (by norm_num)
  have hb : (5:ℝ)*3^(8*u)*3^u ≤ 3^(20*u) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (5:ℝ) ≤ 3^2 by norm_num) (by positivity)) (by positivity)).trans ?_
    rw [← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (3:ℝ)^u),
    mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (3:ℝ)^u),hb]

theorem price (hK : (K:ℝ) ≤ 3^u)
    (hn : ((z+z+1:ℕ):ℝ) ≤ 3^u)
    (hb : Sparse.fixedConstant l (k+1) + (2*k+8*l:ℝ) ≤ 3^u) :
    pairCost z z k l K (3^u) ≤ (3:ℝ)^(9*u) := by
  have ht := Sparse.fixedConstant_pos l (k+1)
  have h₁ : Sparse.fixedConstant l (k+1)+(2*k+8*l:ℝ)*(K:ℝ)^2 ≤
      3^u*((3:ℝ)^u)^2 := by
    refine le_trans (b := (Sparse.fixedConstant l (k+1)+(2*k+8*l:ℝ))*((3:ℝ)^u)^2) ?_
      (mul_le_mul_of_nonneg_right hb (by positivity))
    rw [add_mul (Sparse.fixedConstant l (k+1))]
    have h₃ : (1:ℝ) ≤ ((3:ℝ)^u)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))
    have h₄ : 0 ≤ (2*k+8*l:ℝ) := by positivity
    exact add_le_add (le_mul_of_one_le_right ht.le h₃)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hK 2) h₄)
  have hp : (0:ℝ) ≤ 3^u := by positivity
  unfold pairCost
  refine le_trans (b := (3:ℝ)^u*((3^u*3^u)^2*(3^u*(3^u*(3^u)^2)))) ?_ ?_
  · gcongr
  · rw [show 9*u = u*9 by omega,pow_mul]
    exact le_of_eq (by ring)

theorem clean (hK : (K:ℝ) ≤ 3^u)
    (hn : ((z+z+1:ℕ):ℝ) ≤ 3^u)
    (hb : Sparse.fixedConstant l (k+1) + (2*k+8*l:ℝ) ≤ 3^u)
    (hC : 0 ≤ C) (hc : C ≤ 3^u) (hg : 520*u ≤ g) :
    3^(12*(40*u))*(3^u*C)^2 * pairCost z z k l K (3^u) ≤
      ((3:ℝ)^(20*u))⁻¹*3^g := by
  have h := price hK hn hb
  rw [le_inv_mul_iff₀ (by positivity : 0 < (3:ℝ)^(20*u))]
  have h₁ := pairCost_nonneg z z k l K (3^u)
  refine le_trans (b := 3^(20*u)*(3^(12*(40*u))*(3^u*3^u)^2*3^(9*u):ℝ)) ?_ ?_
  · gcongr
  · rw [← pow_add (3:ℝ) u u,← pow_mul,← pow_add,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)


theorem exceptions (hs : 10000*u ≤ r) (hr : r ≤ n) (hn : (10:ℝ)*(n+1) ≤ 3^u) :
    ((2*(r/2+1)+4*n:ℕ):ℝ) ≤ ((3:ℝ)^(20*u))⁻¹*3^(r/10-1) ∧
      (4:ℝ)*n ≤ 3^r*((3:ℝ)^(20*u))⁻¹ := by
  have h₁ : ((2*(r/2+1)+4*n:ℕ):ℝ) ≤ 3^u := by
    apply le_trans _ hn
    exact_mod_cast (by omega : 2*(r/2+1)+4*n ≤ 10*(n+1))
  have h₂ : (4:ℝ)*n ≤ 3^u := by linarith [Nat.cast_nonneg (α := ℝ) n]
  constructor
  · rw [le_inv_mul_iff₀ (by positivity : 0 < (3:ℝ)^(20*u))]
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · rw [mul_comm ((3:ℝ)^r),le_inv_mul_iff₀ (by positivity : 0 < (3:ℝ)^(20*u))]
    refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem tail (hK : (K:ℝ) ≤ 3^u) (hn : (10:ℝ)*(n+1) ≤ 3^u)
    (hs : 10000*u ≤ n) (ht : N+x=n) :
    (K:ℝ)*(n+1)*3^(n-40*u) ≤ 3^x*3^N*((3:ℝ)^(20*u))⁻¹ := by
  have hn' : (n:ℝ)+1 ≤ 3^u := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [mul_comm _ (((3:ℝ)^(20*u))⁻¹),le_inv_mul_iff₀ (by positivity : 0 < (3:ℝ)^(20*u))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul hK hn' (by positivity) (by positivity)) (by positivity))
      (by positivity)).trans ?_
  simp only [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Price
end Chowla05



namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

variable {n x z r N t m k l u K H q J Y : ℕ} {η : ℝ}

def caseWindow (n x z r m t : ℕ) : Prop :=
    (7*x+6*z+1000*r ≤ n ∧ t = 2*m-50*r) ∨
      (n ≤ 8*x ∧ 1000*z ≤ n ∧ 6*x+4*z+1000*r ≤ n ∧ t = 2*m+(2*x+2*z-m)+10*r)

def localM (N r : ℕ) := (N-r+2)/3

theorem Scale.window (A : Scale η n q J Y H r k l u K) (ht : N+x=n)
    (hw : caseWindow n x z r m t)
    (hm : N ≤ 3*m+r) (hm' : 3*m+r ≤ N+2) :
    PairBudget n x z z r t (m-r/100) k l ∧
    6*x ≤ n ∧ 4*r ≤ N ∧ 6*(40*u) ≤ r/10 ∧ r+3*(6*(40*u)+(m-r/100)) ≤ N := by
  have hr := A.hr
  have hs := A.reserve
  have hn := A.hrn
  unfold caseWindow at hw
  refine ⟨pair_budget (by omega) hr hn (by omega) (by omega) (by omega) le_rfl
    (by omega) A.hk A.hl A.hm,?_⟩
  omega

theorem Scale.cap (A : Scale η n q J Y H r k l u K) :
    Sparse.DivCap (12*n) (3^u) :=
  fun f hf hn j => (A.hdiv f hf hn j).trans A.hK

theorem Scale.prices (A : Scale η n q J Y H r k l u K) :
    ((3:ℝ)^(20*u))⁻¹ + 4*((3:ℝ)^(20*u))⁻¹*pairLoss K (Single.cost n r) (3^u) ≤
      ((3:ℝ)^u)⁻¹ :=
  Price.loss A.pos (by exact_mod_cast A.hK) (Nat.cast_nonneg _) (by exact_mod_cast A.hprice)

theorem Scale.make_rate (A : Scale η n q J Y H r k l u K) (ht : N+x=n)
    (hw : caseWindow n x z r m t)
    (hm : N ≤ 3*m+r) (hm' : 3*m+r ≤ N+2) :
    PairRate n x z r t N (m-r/100) k l K (40*u) (Single.cost n r) (3^u)
      (((3:ℝ)^(20*u))⁻¹) := by
  obtain ⟨R,hx,hN,hj,hlen⟩ := A.window ht hw hm hm'
  have hr := R.hrn
  have hg : 520*u ≤ (m-r/100)/Sparse.fixedDen l (k+1) := by
    apply (Nat.le_div_iff_mul_le (Sparse.fixedDen_pos A.hl (k+1))).mpr
    have := A.gain
    have := R.hlen
    omega
  have hz : ((z+z+1:ℕ):ℝ) ≤ 3^u := by
    apply le_trans _ A.big
    unfold caseWindow at hw
    exact_mod_cast (by omega : z+z+1 ≤ 10*(n+1))
  have hK : (K:ℝ) ≤ 3^u := by exact_mod_cast A.hK
  have hp := Price.exceptions A.small hr A.big
  exact ⟨R,A.hdiv,hx,ht,hN,hj,hlen,Nat.cast_nonneg _,by positivity,Price.price_nonneg _,
    Price.clean hK hz A.base (Nat.cast_nonneg _) (by exact_mod_cast A.hprice) hg,
    hp.1,hp.2,Price.tail hK A.big (A.small.trans hr) ht⟩

theorem Scale.short (A : Scale η n q J Y H r k l u K)
    (h : 7*(x:ℝ)+6*z ≤ (1-η)*n) :
    Single.Params n x (n-x) r (localM (n-x) r) (2*localM (n-x) r-50*r) u ∧
      caseWindow n x z r (localM (n-x) r) (2*localM (n-x) r-50*r) := by
  have hn : 7*x+6*z+1000*r ≤ n := by
    exact_mod_cast (by linarith [A.hη] : 7*(x:ℝ)+6*z+1000*r ≤ n)
  unfold localM
  exact ⟨⟨by omega,by omega,by omega,by omega,rfl,A.pos,A.small,A.hprice,A.cap⟩,Or.inl ⟨hn,rfl⟩⟩

theorem Scale.long (A : Scale η n q J Y H r k l u K)
    (hx : n ≤ 8*x) (hz : 1000*z ≤ n) (h : 6*(x:ℝ)+4*z ≤ (1-η)*n) :
    ∃ m t : ℕ, Single.PrimeParams n x z (n-x) r m t u ∧ caseWindow n x z r m t := by
  have hn : 6*x+4*z+1000*r ≤ n := by
    exact_mod_cast (by linarith [A.hη] : 6*(x:ℝ)+4*z+1000*r ≤ n)
  let m := (n-x-r+2)/3
  refine ⟨m,2*m+(2*x+2*z-m)+10*r,⟨by omega,hx,hz,hn,?_,?_,rfl,A.pos,A.small,
    A.hprice,A.cap⟩,Or.inr ⟨hx,hz,hn,rfl⟩⟩ <;> unfold m <;> omega

end Chowla05

/- SingleGoal05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

def singleSum (n x z : ℕ) (lam : ZMod 3) (h : R3)
    (mu : R3 → ℤ) (a b c ψ : R3 → ℂ) : ℂ :=
  ((3:ℂ)^n)⁻¹ * ∑ D ∈ countMonicBox x, ∑ v ∈ countMonicBox (n-x),
    b v * (a D * ψ (D*v) * gamma mu z c (C lam*(D*v)+h))

def SingleBound (n x z k J : ℕ) : Prop :=
  ∀ (lam : ZMod 3) (h : R3) (mu : R3 → ℤ) (a b c ψ : R3 → ℂ),
    (lam = 1 ∨ lam = -1) → h ≠ 0 →
    (∀ f ∈ countMonicBox n, C lam*f+h ∈ countMonicBox n) →
    IsMobius3 mu → Character ψ →
    (∀ D ∈ countMonicBox x, a D ≠ 0 → IsCoprime D h) →
    (∀ D ∈ countMonicBox x, ‖a D‖ ≤ ((n:ℝ)+1)^k*tau D^k) →
    (∀ v ∈ countMonicBox (n-x), ‖b v‖ ≤ ((n:ℝ)+1)^k*tau v^k) →
    (∀ M ∈ countMonicBox z, ‖c M‖ ≤ ((n:ℝ)+1)^k*tau M^k) →
    ‖singleSum n x z lam h mu a b c ψ‖ ≤ (((n:ℝ)+1)^J)⁻¹

def ShortRow : Prop :=
  ∀ (η : ℝ), 0 < η → η < 1 → ∀ k J : ℕ, ∃ n₀ Y : ℕ,
    ∀ n x z : ℕ, n₀ ≤ n → (n+1)^Y ≤ 3^x →
    7*(x:ℝ) + 6*z ≤ (1-η)*n → SingleBound n x z k J

end
end Chowla05

/- LongGoal05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

def PrimeBound (n x z k J : ℕ) : Prop :=
  ∀ (lam : ZMod 3) (h : R3) (mu : R3 → ℤ) (a b c ψ : R3 → ℂ),
    (lam = 1 ∨ lam = -1) → h ≠ 0 →
    (∀ f ∈ countMonicBox n, C lam*f+h ∈ countMonicBox n) →
    IsMobius3 mu → Character ψ →
    (∀ D ∈ countMonicBox x, a D ≠ 0 → IsCoprime D h ∧ Irreducible D) →
    (∀ D ∈ countMonicBox x, ‖a D‖ ≤ ((n:ℝ)+1)^k*tau D^k) →
    (∀ v ∈ countMonicBox (n-x), ‖b v‖ ≤ ((n:ℝ)+1)^k*tau v^k) →
    (∀ M ∈ countMonicBox z, ‖c M‖ ≤ ((n:ℝ)+1)^k*tau M^k) →
    ‖singleSum n x z lam h mu a b c ψ‖ ≤ (((n:ℝ)+1)^J)⁻¹

def LongRow : Prop :=
  ∀ (η : ℝ), 0 < η → η < 1 → ∀ k J : ℕ, ∃ n₀ : ℕ,
    ∀ n x z : ℕ, n₀ ≤ n → n ≤ 8*x → 1000*z ≤ n →
    6*(x:ℝ) + 4*z ≤ (1-η)*n → PrimeBound n x z k J

end
end Chowla05

/- PairMain05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {n x z r t u N k l m K H Y q J : ℕ} {p h D a : R3} {S V : Finset R3}
  {lam : ZMod 3} {η : ℝ} {mu : R3 → ℤ}
theorem axis_of_cert {lam : ZMod 3} (hl : lam = 1 ∨ lam = -1)
    {w : R3 → R3 → ℂ} (h : Single.Cert n r t D (C lam*a) V w)
    (hp : p ∈ primePool3 r) (hd : D.natDegree = x) (hc : IsCoprime D a)
    (hs : ∀ v ∈ V, (C lam*D*v+a).Monic ∧ (C lam*D*v+a).natDegree = n) :
    AxisRow V (C lam*D) a p (w p) n x r t ((Single.cost n r:ℝ)/3^r) := by
  have hz : lam ≠ 0 := by rcases hl with rfl|rfl <;> decide
  have hu : IsUnit (C lam : R3) := (isUnit_iff_ne_zero.mpr hz).map C
  refine ⟨by rw [natDegree_C_mul hz,hd],hs,?_,
    (isCoprime_mul_unit_left_left hu D a).mpr hc,?_⟩
  · intro v hv
    rw [Single.sign lam hl,le_div_iff₀ (by positivity : (0:ℝ) < 3^r)]
    exact h.amp v hv p hp
  intro v hv
  rw [Single.sign lam hl]
  intro hne
  obtain ⟨h₁,h₂,h₃,S,hS,h₄⟩ := h.support v hv p hp hne
  refine ⟨by rwa [mul_assoc,mul_left_comm],h₂,h₃,S,hS,?_⟩
  intro P hP
  obtain ⟨hm,hi,hlo,hhi,hn,hdiv⟩ := h₄ P hP
  exact ⟨hm,hi,hlo,hhi,fun hpd => hn
    ((hi.prime.dvd_or_dvd hpd).resolve_left (fun hpc => hi.not_isUnit (isUnit_of_dvd_unit hpc hu))),
    hdiv⟩



def CommonCover (n r t u : ℕ) (S V : Finset R3) (a : R3) :=
  ∃ w : R3 → R3 → R3 → ℂ, (∀ D ∈ S, Single.Cert n r t D a V (w D)) ∧
      (∑ D ∈ S, ∑ v ∈ V, ‖1 - ∑ p ∈ primePool3 r,
        w D p (W (D*p) (D*v+a))‖^2) ≤ (3:ℝ)^n * (((3:ℝ)^u)⁻¹)^2

theorem short_common (B : Single.Params n x N r m t u) (hS : S ⊆ countMonicBox x)
    (hV : Box V N) (ha : a ≠ 0) (hd : a.natDegree ≤ n) :
    CommonCover n r t u S V a := by
  obtain ⟨w,hw,he⟩ := Single.average (J := S) B hV
    (fun D hD => (countMonicBox_mem _ _).mp (hS hD)) ha hd
  refine ⟨w,fun D hd => (hw D hd).cert,he.trans ?_⟩
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hc : S.card * V.card ≤ 3^n := by
    rw [monicBoxCard hV,← B.total,pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ ((card_le_card hS).trans_eq (countMonicBox_card _))
  exact_mod_cast hc

theorem shift_size (hs : ∀ f ∈ countMonicBox n, C lam*f+h ∈ countMonicBox n) :
    h.natDegree ≤ n := by
  have ht := (countMonicBox_mem _ _).mp
    (hs (X^n) ((countMonicBox_mem _ _).mpr ⟨monic_X_pow _,natDegree_X_pow _⟩))
  have hb := natDegree_sub_le (C lam * X^n + h) (C lam * X^n)
  rw [add_sub_cancel_left,ht.2] at hb
  exact hb.trans (max_le le_rfl ((natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le))

theorem Scale.uniform (A : Scale η n q J Y H r k l u K) {i : ℕ}
    (hi : i ≤ n) {c : R3 → ℂ}
    (hc : ∀ f ∈ countMonicBox i, ‖c f‖ ≤ ((n:ℝ)+1)^q*tau f^q) :
    ∀ f : R3, f.Monic → f.natDegree = i → ‖c f‖ ≤ 3^u := by
  intro f hm hd
  have ht := divCap_tau A.hdiv hm (by omega)
  exact (hc f ((countMonicBox_mem i f).mpr ⟨hm,hd⟩)).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tau_nonneg _) ht q) (by positivity : 0 ≤ ((n:ℝ)+1)^q))
      |>.trans A.bounds)

def activeD (α : R3 → ℂ) (x : ℕ) := (countMonicBox x).filter (fun D => α D ≠ 0)

theorem active_eq (n x z : ℕ) (lam : ZMod 3) (h : R3)
    (mu : R3 → ℤ) (α b c ψ : R3 → ℂ) :
    ‖singleSum n x z lam h mu α b c ψ‖ =
    ‖∑ D ∈ activeD α x, ∑ v ∈ countMonicBox (n-x),
      b v*multiplier lam h α ψ mu z c D v‖ / 3^n := by
  have he : (∑ D ∈ activeD α x, ∑ v ∈ countMonicBox (n-x),
      b v*multiplier lam h α ψ mu z c D v) =
      ∑ D ∈ countMonicBox x, ∑ v ∈ countMonicBox (n-x),
      b v*multiplier lam h α ψ mu z c D v := by
    refine sum_subset (filter_subset _ _) fun D hD hn => ?_
    have hz : α D = 0 := Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hD,h⟩)
    simp [multiplier,hz]
  rw [he,singleSum,norm_mul,norm_inv,norm_pow,Complex.norm_ofNat,div_eq_inv_mul]
  rfl


set_option maxHeartbeats 1100000 in
theorem Scale.single (A : Scale η n q J Y H r k l u K) (ht : n-x+x=n)
    (hw : caseWindow n x z r m t)
    (hm : n-x ≤ 3*m+r) (hm' : 3*m+r ≤ n-x+2)
    (hx : ((n:ℝ)+1)^Y ≤ 3^x)
    {α b c ψ : R3 → ℂ}
    (hl : lam = 1 ∨ lam = -1) (hh : h ≠ 0)
    (hs : ∀ f ∈ countMonicBox n, C lam*f+h ∈ countMonicBox n)
    (hmu : IsMobius3 mu) (hψ : Character ψ)
    (hcop : ∀ D ∈ countMonicBox x, α D ≠ 0 → IsCoprime D h)
    (hα : ∀ D ∈ countMonicBox x, ‖α D‖ ≤ ((n:ℝ)+1)^q*tau D^q)
    (hb : ∀ v ∈ countMonicBox (n-x), ‖b v‖ ≤ ((n:ℝ)+1)^q*tau v^q)
    (hc : ∀ M ∈ countMonicBox z, ‖c M‖ ≤ ((n:ℝ)+1)^q*tau M^q)
    (witness : CommonCover n r t u (activeD α x) (countMonicBox (n-x)) (C lam*h)) :
    ‖singleSum n x z lam h mu α b c ψ‖ ≤ (((n:ℝ)+1)^J)⁻¹ := by
  let S := activeD α x
  let V := countMonicBox (n-x)
  have hS : S ⊆ countMonicBox x := filter_subset _ _
  have hV : Box V (n-x) := countMonicBox_mem _
  have hl' : lam ≠ 0 := by rcases hl with rfl|rfl <;> decide
  have s : Moment.Setup n x (n-x) S V (shift lam h) :=
    Moment.Setup.affine ht hS (fun _ h => h) hl' hs
  obtain ⟨w,hwcert,hE⟩ := witness
  have hρ : ∀ D ∈ S, ∀ p ∈ primePool3 r,
      AxisRow V (slope lam D) h p (w D p) n x r t ((Single.cost n r:ℝ)/3^r) := by
    intro D hD p hp
    have hd := (countMonicBox_mem _ _).mp (hS hD)
    refine axis_of_cert hl (hwcert D hD) hp hd.2 (hcop D (hS hD) (mem_filter.mp hD).2) ?_
    intro v hv
    rw [mul_assoc]
    exact (countMonicBox_mem _ _).mp (s.mem hD hv).2.2.2
  have hamp : ∀ D ∈ S, ∀ p ∈ primePool3 r, ∀ v ∈ V,
      ‖axisFactor lam h w D p v‖*(3:ℝ)^r ≤ Single.cost n r :=
    fun D hd p hp v hv => (le_div_iff₀ (by positivity : (0:ℝ) < 3^r)).mp
      ((hρ D hd p hp).amp v hv)
  have hO := off_diagonal (a := α) (c := c) (ψ := ψ) (w := w) (A.make_rate ht hw hm hm') s hV hl' hh (shift_size hs)
    (fun D hd => (A.uniform (by omega : x ≤ n) hα) D
      ((countMonicBox_mem _ _).mp (hS hd)).1 ((countMonicBox_mem _ _).mp (hS hd)).2)
    (A.uniform (by unfold caseWindow at hw; omega : z ≤ n) hc) hψ hmu hρ A.prices
  have h₀ : 0 ≤ ((n:ℝ)+1)^q := by positivity
  have hF := Moment.F_bound (a := α) (c := c) (ψ := ψ) (z := z) (k := q) s hmu h₀ (fun D hd => hα D (hS hd))
    (fun M hm hd => hc M ((countMonicBox_mem _ _).mpr ⟨hm,hd⟩)) (fun f => (hψ.2.2 f).le)
  rw [active_eq]
  refine Moment.power_bound (F := multiplier lam h α ψ mu z c) s h₀ hb hF hamp
    (pool_upper r) le_rfl le_rfl
    (pow_le_pow_right₀ (by simp) A.hq) A.hcost ?_ hO ?_ ?_
  · simp only [axisFactor,slope,Single.sign lam hl]
    exact hE
  · rwa [← A.index]
  · rw [← A.index]
    exact A.threshold


theorem short_row : ShortRow := by
  intro η hη _ q J
  obtain ⟨n₀,Y,H,hchoose⟩ := Scale.exists_scale η hη q J
  refine ⟨n₀,Y,?_⟩
  intro n x z hn hx hwin lam h mu α b c ψ hl hh hs hmu hψ hcop hα hb hc
  obtain ⟨r,k,l,u,K,A⟩ := hchoose n hn
  obtain ⟨B,hw⟩ := A.short hwin
  refine A.single B.total hw B.shift B.round (by exact_mod_cast hx)
    hl hh hs hmu hψ hcop hα hb hc ?_
  have hnz : lam ≠ 0 := by rcases hl with rfl|rfl <;> decide
  exact short_common (S := activeD α x) B (filter_subset _ _) (countMonicBox_mem _)
    (mul_ne_zero (C_ne_zero.mpr hnz) hh) ((natDegree_C_mul_le _ _).trans (shift_size hs))

theorem long_row_of_cover (hcover : Single.LongCover) : LongRow := by
  intro η hη _ q J
  obtain ⟨n₀,Y,H,hchoose⟩ := Scale.exists_scale η hη q J
  refine ⟨n₀,?_⟩
  intro n x z hn hx hz hwin lam h mu α b c ψ hl hh hs hmu hψ hcop hα hb hc
  obtain ⟨r,k,l,u,K,A⟩ := hchoose n hn
  obtain ⟨m,t,B,hw⟩ := A.long hx hz hwin
  have hX := A.prime.trans (pow_le_pow_right₀ (by norm_num) (by omega : n/8 ≤ x))
  refine A.single B.total hw B.shift B.round hX hl hh hs hmu hψ
    (fun D hd hn => (hcop D hd hn).1) hα hb hc ?_
  have hnz : lam ≠ 0 := by rcases hl with rfl|rfl <;> decide
  have hu : IsUnit (C lam : R3) := (isUnit_iff_ne_zero.mpr hnz).map C
  refine hcover B (J := activeD α x) (S := countMonicBox (n-x)) ?_ (mul_ne_zero (C_ne_zero.mpr hnz) hh)
    ((natDegree_C_mul_le _ _).trans (shift_size hs)) (countMonicBox_mem _)
  intro D hd
  obtain ⟨hd',hne⟩ := mem_filter.mp hd
  obtain ⟨hm,hdeg⟩ := (countMonicBox_mem _ _).mp hd'
  obtain ⟨hc',hi⟩ := hcop D hd' hne
  exact ⟨hm,hdeg,hi,((isCoprime_mul_unit_left_left hu h D).mpr hc'.symm).symm⟩

end
end Chowla05

/- SingleComplete -/
namespace Chowla05.Inverse
open Chowla02 Finset Polynomial
open scoped Classical ComplexConjugate

theorem poisson {G H : Type} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (A : G →+ H) (f : H → ℂ)
    (R : ℝ) (hb : ∀ χ : AddChar H ℂ, ‖∑ y, χ y*f y‖ ≤ R) :
    ‖∑ z, f (A z)‖ ≤ ((univ.filter (fun z => A z = 0)).card:ℝ) * R := by
  let s (χ : AddChar H ℂ) := ∑ z, χ (A z)
  have sp (χ : AddChar H ℂ) : (‖s χ‖:ℂ) = s χ := by
    change (‖∑ z, χ.compAddMonoidHom A z‖:ℂ) = ∑ z, χ.compAddMonoidHom A z
    rw [AddChar.sum_eq_ite]
    split <;> simp
  have mass : (∑ χ : AddChar H ℂ, ‖s χ‖) =
      (Fintype.card H:ℝ) * (univ.filter (fun z => A z = 0)).card := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
    simp_rw [sp]
    unfold s
    rw [sum_comm]
    simp_rw [AddChar.sum_apply_eq_ite]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have he : (Fintype.card H:ℂ)*(∑ z, f (A z)) =
      ∑ χ : AddChar H ℂ, s χ * ∑ y, (-χ) y*f y := by
    have id (x : H) : (Fintype.card H:ℂ)*f x =
        ∑ χ : AddChar H ℂ, χ x * ∑ y, (-χ) y*f y := by
      rw [coeffHat_inverse f x,mul_sum]
      refine sum_congr rfl fun χ _ => ?_
      rw [coeffHat,← mul_assoc,mul_comm (Fintype.card H:ℂ),mul_assoc,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    rw [mul_sum]
    simp_rw [id]
    rw [sum_comm]
    exact sum_congr rfl fun χ _ => (sum_mul _ _ _).symm
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < Fintype.card H)).mp
  rw [← mul_assoc,← mass,← Complex.norm_natCast,← norm_mul,he,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb (-χ)) (norm_nonneg _)

noncomputable def invPhase {K : Type} [Field K] (ψ : AddChar K ℂ) (a x : K) : ℂ :=
  if x = 0 then 0 else ψ (a/x^2)

theorem invPhase_bound {K : Type} [Field K] [Fintype K] [CharP K 3]
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) {a : K} (ha : a ≠ 0) (χ : AddChar K ℂ) :
    ‖∑ x, χ x * invPhase ψ a x‖ ≤ 301*Real.sqrt (Fintype.card K) := by
  refine (le_of_eq (congrArg norm ?_)).trans (inverse_square ψ χ hψ a ha)
  rw [← add_sum_erase _ _ (mem_univ (0:K)),invPhase,ite_eq_left rfl,mul_zero,zero_add]
  refine sum_congr rfl fun x hx => ?_
  rw [invPhase,ite_eq_right (mem_erase.mp hx).1,mul_comm]

theorem pair_phase {K F : Type} [Field K] [Fintype K] [CharP K 3]
    [Field F] [Fintype F] [CharP F 3]
    (ψ : AddChar K ℂ) (φ : AddChar F ℂ) (hψ : ψ ≠ 1) (hφ : φ ≠ 1)
    {a : K} {b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : Fintype.card K = Fintype.card F) (χ : AddChar (K × F) ℂ) :
    ‖∑ z : K × F, χ z * (invPhase ψ a z.1 * invPhase φ b z.2)‖ ≤
      301^2 * (Fintype.card K : ℝ) := by
  let α := χ.compAddMonoidHom (AddMonoidHom.inl K F)
  let β := χ.compAddMonoidHom (AddMonoidHom.inr K F)
  have heq : (∑ z : K × F, χ z * (invPhase ψ a z.1 * invPhase φ b z.2)) =
      (∑ x : K, α x * invPhase ψ a x) * ∑ y : F, β y * invPhase φ b y := by
    rw [Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have hh : χ (x,y) = α x * β y := by
      change χ (x,y) = χ (x,0) * χ (0,y)
      rw [← χ.map_add_eq_mul]
      simp
    rw [hh]
    ring
  rw [heq,norm_mul]
  refine (mul_le_mul (invPhase_bound ψ hψ ha α) (invPhase_bound φ hφ hb β)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [← he,← sq,mul_pow,Real.sq_sqrt (by positivity)]

end Chowla05.Inverse

namespace Chowla05.Inverse
open Chowla02 Finset Polynomial
open scoped Classical ComplexConjugate

variable {D E q a U Z : R3} {x : ℕ}

/-- A residue phase extended by zero to the excluded residue Z=0. -/
noncomputable def localValue (D a q Z : R3) : ℂ :=
  if hd : D.Monic ∧ Irreducible D then
    let _ : Fact (Irreducible D) := ⟨hd.2⟩
    invPhase (jetResidueChar hd.1) (AdjoinRoot.mk D a/(AdjoinRoot.mk D q)^3)
      (AdjoinRoot.mk D Z)
  else 0

theorem localValue_eq (hD : D.Monic) [hi : Fact (Irreducible D)] (a q Z : R3) :
    localValue D a q Z = invPhase (jetResidueChar hD)
      (AdjoinRoot.mk D a/(AdjoinRoot.mk D q)^3) (AdjoinRoot.mk D Z) := by
  rw [localValue,dite_eq_left (show D.Monic ∧ Irreducible D from ⟨hD,hi.out⟩)]

theorem localValue_res (hD : D.Monic) (hi : Irreducible D) (hq : ¬D ∣ q) (hz : ¬D ∣ Z)
    (h : D ∣ q^3*Z^2*U - a) :
    localValue D a q Z = ZMod.stdAddChar (res3 D U) := by
  let _ : Fact (Irreducible D) := ⟨hi⟩
  have hq' : AdjoinRoot.mk D q ≠ 0 := fun h => hq (AdjoinRoot.mk_eq_zero.mp h)
  have hz' : AdjoinRoot.mk D Z ≠ 0 := fun h => hz (AdjoinRoot.mk_eq_zero.mp h)
  rw [localValue_eq hD,invPhase,ite_eq_right hz',← jetResidueChar_mk hD]
  have he := AdjoinRoot.mk_eq_mk.mpr h
  rw [map_mul,map_mul,map_pow,map_pow] at he
  rw [← he]
  congr 1
  field_simp

theorem localValue_conj (hD : D.Monic) (hi : Irreducible D) (a q Z : R3) :
    conj (localValue D a q Z) = localValue D (-a) q Z := by
  let _ : Fact (Irreducible D) := ⟨hi⟩
  let _ := crtField hD
  rw [localValue_eq hD,localValue_eq hD,invPhase,invPhase]
  split
  · exact map_zero _
  rw [map_neg,neg_div,neg_div,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]

theorem localValue_norm (D a q Z : R3) : ‖localValue D a q Z‖ ≤ 1 := by
  by_cases h : D.Monic ∧ Irreducible D
  · let _ : Fact (Irreducible D) := ⟨h.2⟩
    let _ := crtField h.1
    rw [localValue_eq h.1,invPhase]
    split
    · simp
    exact (AddChar.norm_apply _ _).le
  simp [localValue,h]

theorem localValue_pair {G : Type} [AddCommGroup G] [Fintype G] (A : G →+ R3)
    (hD : D.Monic) (hE : E.Monic) (hi : Irreducible D) (hj : Irreducible E)
    (hd : D.natDegree = x) (he : E.natDegree = x)
    (h₁ : ¬D ∣ a) (h₂ : ¬E ∣ a) (h₃ : ¬D ∣ q) (h₄ : ¬E ∣ q) :
    ‖∑ z, localValue D a q (A z) * conj (localValue E a q (A z))‖ ≤
      ((univ.filter (fun z => D ∣ A z ∧ E ∣ A z)).card:ℝ) * (301^2 * 3^x) := by
  let _ : Fact (Irreducible D) := ⟨hi⟩
  let _ : Fact (Irreducible E) := ⟨hj⟩
  let _ := crtField hD
  let _ := crtField hE
  let _ : CharP (AdjoinRoot D) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (AdjoinRoot D)).injective 3
  let _ : CharP (AdjoinRoot E) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (AdjoinRoot E)).injective 3
  let d := AdjoinRoot.mk D a/(AdjoinRoot.mk D q)^3
  let e := AdjoinRoot.mk E (-a)/(AdjoinRoot.mk E q)^3
  let f (z : AdjoinRoot D × AdjoinRoot E) :=
    invPhase (jetResidueChar hD) d z.1 * invPhase (jetResidueChar hE) e z.2
  let R := (((AdjoinRoot.mk D).toAddMonoidHom).prod
    (AdjoinRoot.mk E).toAddMonoidHom).comp A
  have hr (z : G) : R z = 0 ↔ D ∣ A z ∧ E ∣ A z :=
    Prod.ext_iff.trans (and_congr AdjoinRoot.mk_eq_zero AdjoinRoot.mk_eq_zero)
  have hdc : Fintype.card (AdjoinRoot D) = 3^x := by rw [crtField_card hD,hd]
  have hde : Fintype.card (AdjoinRoot D) = Fintype.card (AdjoinRoot E) := by
    rw [hdc,crtField_card hE,he]
  have hd' : d ≠ 0 := div_ne_zero (mt AdjoinRoot.mk_eq_zero.mp h₁)
    (pow_ne_zero _ (mt AdjoinRoot.mk_eq_zero.mp h₃))
  have he' : e ≠ 0 := by
    unfold e
    rw [map_neg]
    exact div_ne_zero (neg_ne_zero.mpr (mt AdjoinRoot.mk_eq_zero.mp h₂))
      (pow_ne_zero _ (mt AdjoinRoot.mk_eq_zero.mp h₄))
  have hp (χ : AddChar (AdjoinRoot D × AdjoinRoot E) ℂ) :
      ‖∑ y, χ y * f y‖ ≤ 301^2 * (3:ℝ)^x := by
    have h := pair_phase _ _ (jetResidueChar_ne_one hD hi.natDegree_pos)
      (jetResidueChar_ne_one hE hj.natDegree_pos) hd' he' hde χ
    rw [hdc,Nat.cast_pow,Nat.cast_ofNat] at h
    exact h
  have hh := poisson R f _ hp
  simp_rw [hr] at hh
  simp_rw [localValue_conj hE hj,localValue_eq hD,localValue_eq hE]
  exact hh

noncomputable def line (t : ℕ) (p B : R3) : Finset R3 :=
  (basisBox (t+1)).filter fun Z => hasseDeriv 2 (p*Z*B) = 0

theorem line_mem (t : ℕ) (p B Z : R3) :
    Z ∈ line t p B ↔ Z.degree < ↑(t+1) ∧ hasseDeriv 2 (p*Z*B) = 0 := by
  rw [line,mem_filter,basisBox_mem]

noncomputable def subspace (t : ℕ) (p B : R3) : AddSubgroup R3 :=
  { carrier := ↑(line t p B), zero_mem' := (line_mem _ _ _ _).mpr (by simp), add_mem' := by
      intro Y Z hy hz
      obtain ⟨hy₁,hy₂⟩ := (line_mem _ _ _ _).mp hy
      obtain ⟨hz₁,hz₂⟩ := (line_mem _ _ _ _).mp hz
      refine (line_mem _ _ _ _).mpr ⟨(degree_add_le _ _).trans_lt (max_lt hy₁ hz₁),?_⟩
      rw [mul_add,add_mul,map_add,hy₂,hz₂,add_zero],
    neg_mem' := by
      intro Z hz
      obtain ⟨hz₁,hz₂⟩ := (line_mem _ _ _ _).mp hz
      refine (line_mem _ _ _ _).mpr ⟨by rw [degree_neg];exact hz₁,?_⟩
      rw [mul_neg,neg_mul,map_neg,hz₂,neg_zero] }

theorem complete (t : ℕ) (p B : R3)
    (hD : D.Monic) (hE : E.Monic) (hi : Irreducible D) (hj : Irreducible E)
    (hd : D.natDegree = x) (he : E.natDegree = x)
    (h₁ : ¬D ∣ a) (h₂ : ¬E ∣ a) (h₃ : ¬D ∣ q) (h₄ : ¬E ∣ q) :
    ‖∑ Z ∈ line t p B, localValue D a q Z * conj (localValue E a q Z)‖ ≤
      (((line t p B).filter (fun Z => D ∣ Z ∧ E ∣ Z)).card:ℝ) * (301^2 * 3^x) := by
  let W := subspace t p B
  let _ : Fintype W := Fintype.ofFinset (line t p B) (fun _ => Iff.rfl)
  have h := localValue_pair W.subtype hD hE hi hj hd he h₁ h₂ h₃ h₄
  have hc : (univ.filter (fun z : W => D ∣ z.val ∧ E ∣ z.val)).card =
      ((line t p B).filter (fun Z => D ∣ Z ∧ E ∣ Z)).card := by
    apply card_bij (fun z _ => z.val)
    · intro z hz
      exact mem_filter.mpr ⟨z.property,(mem_filter.mp hz).2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    intro Z hz
    exact ⟨⟨Z,(mem_filter.mp hz).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩,rfl⟩
  rw [← hc,← sum_coe_sort]
  exact h

end Chowla05.Inverse

namespace Chowla05.Inverse
open Chowla02 Finset Polynomial
open scoped Classical ComplexConjugate

variable {D E U V Z q a B : R3} {x N t r j : ℕ}

/- Pairing two slopes with the same high coefficients and residue modulo q³
removes the infinite-place and q-primary phases at once. -/
set_option maxHeartbeats 900000 in
theorem reciprocal (hD : D.Monic) (hi : Irreducible D)
    (hE : E.Monic) (hj : Irreducible E) (hZ : Z.Monic)
    (hzD : IsCoprime Z D) (hzE : IsCoprime Z E)
    (hqd : ¬D ∣ q) (hqe : ¬E ∣ q) (hzq : IsCoprime Z q)
    (hd : D.natDegree = x) (he : E.natDegree = x)
    (hz : Z.natDegree = t) (ha : a.natDegree ≤ N+x)
    (hb : B.natDegree+j < 2*t)
    (hl : (D-E).natDegree + N + 1 < j+x) (hc : q^3 ∣ D-E)
    (hu : Z^2 ∣ D*q^3*U - (D*X^N+a)) (hv : Z^2 ∣ E*q^3*V - (E*X^N+a)) :
    Single.phase Z U B * conj (Single.phase Z V B) =
      localValue D (B*a) q Z * conj (localValue E (B*a) q Z) := by
  have h₁ := hi.coprime_iff_not_dvd.mpr hqd
  have h₂ := hj.coprime_iff_not_dvd.mpr hqe
  obtain ⟨K,hK⟩ := boundRecip_exists (h₁.pow_right.mul_right hzD.symm.pow_right :
    IsCoprime D (q^3*Z^2)) a
  obtain ⟨J,hJ⟩ := boundRecip_exists (h₂.pow_right.mul_right hzE.symm.pow_right :
    IsCoprime E (q^3*Z^2)) a
  obtain ⟨H,hH⟩ := hc
  have h₃ : q ≠ 0 := fun h => hqd (h ▸ dvd_zero _)
  have hdeg : H.natDegree ≤ (D-E).natDegree := by
    by_cases hh : H = 0
    · simp [hh]
    rw [hH,natDegree_mul (pow_ne_zero _ h₃) hh]
    omega
  have hA : Z^2 ∣ D*E*(U-V) - (-(H*a)) := by
    apply (hzq.pow_left.pow_right : IsCoprime (Z^2) (q^3)).dvd_of_dvd_mul_left
    have hs := dvd_sub (hu.mul_left E) (hv.mul_left D)
    rw [show q^3*(D*E*(U-V) - (-(H*a))) =
      E*(D*q^3*U - (D*X^N+a)) - D*(E*q^3*V - (E*X^N+a)) by
        linear_combination -a*hH]
    exact hs
  have hB : D*E ∣ Z^2*(E*K-D*J) - (-(H*a)) := by
    apply ((h₁.mul_left h₂).pow_right : IsCoprime (D*E) (q^3)).dvd_of_dvd_mul_left
    have hs := dvd_sub (mul_dvd_mul hK (dvd_refl E)) (mul_dvd_mul (dvd_refl D) hJ)
    rw [show q^3*(Z^2*(E*K-D*J) - (-(H*a))) =
      (q^3*Z^2*K-a)*E - D*(q^3*Z^2*J-a) by linear_combination -a*hH]
    exact hs
  have hsize : B.natDegree + (-(H*a)).natDegree + 1 < (Z^2*(D*E)).natDegree := by
    rw [natDegree_neg,natDegree_mul (pow_ne_zero _ hZ.ne_zero) (mul_ne_zero hD.ne_zero hE.ne_zero),
      natDegree_mul hD.ne_zero hE.ne_zero,natDegree_pow,hz,hd,he]
    have := natDegree_mul_le_of_le hdeg ha
    omega
  have hR := res3_reciprocity_low (hZ.pow 2) (hD.mul hE) B _ _ _ hA hB
    (hzD.mul_right hzE).pow_left hsize
  rw [mul_sub,res3_sub,show B*(E*K-D*J) = E*(B*K)+D*(-(B*J)) by ring,
    res3_split hD hE,show -(B*J) = 0-B*J by ring,res3_sub,res3_zero] at hR
  have lift {P W : R3} (h : P ∣ q^3*Z^2*W-a) : P ∣ q^3*Z^2*(B*W)-B*a := by
    rw [show q^3*Z^2*(B*W)-B*a = B*(q^3*Z^2*W-a) by ring]
    exact h.mul_left B
  rw [localValue_res hD hi hqd (hi.coprime_iff_not_dvd.mp hzD.symm) (lift hK),
    localValue_res hE hj hqe (hj.coprime_iff_not_dvd.mp hzE.symm) (lift hJ),
    Single.phase,Single.phase,← AddChar.inv_apply_eq_conj,← AddChar.inv_apply_eq_conj,
    ← AddChar.map_neg_eq_inv,← AddChar.map_neg_eq_inv,
    ← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
  apply congrArg ZMod.stdAddChar
  linear_combination -hR

noncomputable def label (x r : ℕ) (q D : R3) : R3 × R3 :=
  (D /ₘ X^(x-r), D %ₘ q^3)

theorem label_eq (he : label x r q D = label x r q E) :
    (D-E).natDegree ≤ x-r ∧ q^3 ∣ D-E := by
  obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp he
  change D /ₘ X^(x-r) = E /ₘ X^(x-r) at h₁
  change D %ₘ q^3 = E %ₘ q^3 at h₂
  constructor
  · have hz : D-E = D %ₘ X^(x-r)-E %ₘ X^(x-r) := by
      rw [modByMonic_eq_sub_mul_div,modByMonic_eq_sub_mul_div,h₁]
      ring
    rw [hz]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simpa using natDegree_modByMonic_le D (monic_X_pow (x-r))
    · simpa using natDegree_modByMonic_le E (monic_X_pow (x-r))
  · rw [modByMonic_eq_sub_mul_div,modByMonic_eq_sub_mul_div] at h₂
    exact ⟨D /ₘ q^3 - E /ₘ q^3,by linear_combination h₂⟩

theorem label_count (T : Finset R3) (hd : ∀ D ∈ T, D.natDegree = x)
    (hq : q.Monic) (hqd : q.natDegree ≤ 6*(r/1000)) (hr : 100 ≤ r) :
    (T.image (label x r q)).card ≤ 3^(2*r) := by
  have hs : T.image (label x r q) ⊆ basisBox (r+1) ×ˢ basisBox (3*q.natDegree) := by
    intro z hz
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hz
    rw [mem_product,basisBox_mem,basisBox_mem,label]
    constructor
    · refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ?_)
      change (D /ₘ X^(x-r)).natDegree < r+1
      rw [natDegree_divByMonic D (monic_X_pow _),natDegree_X_pow,hd D hD]
      omega
    have hh := degree_modByMonic_lt D (hq.pow 3)
    rwa [degree_eq_natDegree (hq.pow 3).ne_zero,natDegree_pow] at hh
  refine (card_le_card hs).trans ?_
  rw [card_product,basisBox_card,basisBox_card,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Chowla05.Inverse

namespace Chowla05.Inverse
open Chowla02 Finset Polynomial
open scoped Classical ComplexConjugate

variable {n x r t u : ℕ} {D E q a p B : R3} {J : Finset R3}

def Eligible (x : ℕ) (a : R3) (D : R3) : Prop :=
  D.Monic ∧ Irreducible D ∧ D.natDegree = x ∧ ¬D ∣ a

theorem eligible_card (hJ : ∀ D ∈ J, Eligible x a D) : J.card ≤ 3^x := by
  exact monic_axis_fiber_card J (fun D hd => ⟨(hJ D hd).1,(hJ D hd).2.2.1⟩)
    (0 : V3 x →ₗ[ZMod 3] ZMod 3) 0 (Nat.zero_le _) (fun _ _ => rfl)

theorem divisor_card (hdiv : Sparse.DivCap (12*n) (3^u))
    (hB : B ≠ 0) (hb : B.natDegree ≤ 12*n) (J : Finset R3) :
    (J.filter fun D => D ∣ B).card ≤ 3^u :=
  (card_le_card (fun _ hd => Sparse.shortDivs_mem hB hb (mem_filter.mp hd).2)).trans
    (hdiv B hB hb _)

theorem kernel_count (hJ : ∀ D ∈ J, Eligible x a D)
    (hdiv : Sparse.DivCap (12*n) (3^u)) (ht : t ≤ 12*n) (p B : R3) :
    ∑ D ∈ J, ∑ E ∈ J, ((line t p B).filter (fun Z => D ∣ Z ∧ E ∣ Z)).card ≤
      (3^x)^2 + (line t p B).card*(3^u)^2 := by
  let U := line t p B
  let c (Z : R3) := (J.filter fun D => D ∣ Z).card
  have he (Z : R3) :
      (∑ D ∈ J, ∑ E ∈ J, if D ∣ Z ∧ E ∣ Z then 1 else 0) = c Z ^ 2 := by
    rw [sq,show c Z = ∑ D ∈ J, if D ∣ Z then 1 else 0 by simp [c]]
    rw [sum_mul]
    refine sum_congr rfl fun D _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun E _ => by by_cases h : D ∣ Z <;> simp [h]
  have h₀ : (0:R3) ∈ U := (line_mem _ _ _ _).mpr (by simp)
  calc
    _ = ∑ Z ∈ U, c Z ^ 2 := by
      simp_rw [← he]
      rw [sum_comm (s := U) (t := J)]
      refine sum_congr rfl fun D _ => ?_
      rw [sum_comm (s := U) (t := J)]
      exact sum_congr rfl fun E _ => by simp [U]
    _ ≤ _ := by
      rw [← add_sum_erase _ _ h₀]
      refine Nat.add_le_add (Nat.pow_le_pow_left
        ((card_filter_le _ _).trans (eligible_card hJ)) _) ?_
      refine (sum_le_card_nsmul _ _ ((3^u)^2) ?_).trans ?_
      · intro Z hz
        obtain ⟨hz₀,hz⟩ := mem_erase.mp hz
        have hd := (natDegree_lt_iff_degree_lt hz₀).mpr ((line_mem _ _ _ _).mp hz).1
        exact Nat.pow_le_pow_left (divisor_card hdiv hz₀ (by omega) J) _
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))

theorem energy {α β : Type} (S : Finset α) (T : Finset β)
    (w : α → ℂ) (f : α → β → ℂ) (hw : ∀ i ∈ S, ‖w i‖ ≤ 1) :
    (∑ z ∈ T, ‖∑ i ∈ S, w i * f i z‖^2) ≤
      ∑ i ∈ S, ∑ j ∈ S, ‖∑ z ∈ T, f i z * conj (f j z)‖ := by
  have he : ((∑ z ∈ T, ‖∑ i ∈ S, w i * f i z‖^2:ℝ):ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, w i * conj (w j) * ∑ z ∈ T, f i z * conj (f j z) := by
    rw [Complex.ofReal_sum,sum_comm (s := S) (t := S)]
    simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul,mul_sum]
    rw [sum_comm (s := T) (t := S)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s := T) (t := S)]
    refine sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
    rw [map_mul]
    ring
  rw [← Real.norm_of_nonneg (sum_nonneg fun z (_ : z ∈ T) =>
    sq_nonneg ‖∑ i ∈ S, w i * f i z‖),← Complex.norm_real,he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi =>
    (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_))
  rw [norm_mul,norm_mul,RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left
    (norm_nonneg _) (hw i hi)).trans (hw j hj))

theorem good_moment (hJ : ∀ D ∈ J, Eligible x a D)
    (hdiv : Sparse.DivCap (12*n) (3^u)) (ht : t ≤ 12*n)
    (hq : q ≠ 0) (hqd : q.natDegree < x) (p B : R3)
    (hB : ∀ D ∈ J, ¬D ∣ B)
    (w : R3 → ℂ) (hw : ∀ D ∈ J, ‖w D‖ ≤ 1) :
    (∑ Z ∈ line t p B, ‖∑ D ∈ J, w D * localValue D (B*a) q Z‖^2) ≤
      ((3^x)^2 + ((line t p B).card:ℝ)*(3^u)^2) * (301^2 * 3^x) := by
  have hqa (D : R3) (hd : D ∈ J) : ¬D ∣ B*a ∧ ¬D ∣ q := by
    obtain ⟨_,hi,hd',ha⟩ := hJ D hd
    exact ⟨fun h => (hi.prime.dvd_or_dvd h).elim (hB D hd) ha,
      fun h => hqd.not_ge (hd' ▸ natDegree_le_of_dvd h hq)⟩
  refine (energy J (line t p B) w (fun D Z => localValue D (B*a) q Z) hw).trans ?_
  have hp (D : R3) (hd : D ∈ J) (E : R3) (he : E ∈ J) :=
    complete t p B (hJ D hd).1 (hJ E he).1 (hJ D hd).2.1 (hJ E he).2.1
      (hJ D hd).2.2.1 (hJ E he).2.2.1 (hqa D hd).1 (hqa E he).1
      (hqa D hd).2 (hqa E he).2
  refine (sum_le_sum (s := J) fun D hd => sum_le_sum (s := J) (hp D hd)).trans ?_
  simp only [← sum_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast kernel_count hJ hdiv ht p B) (by positivity)

set_option maxHeartbeats 800000 in
theorem moment (hJ : ∀ D ∈ J, Eligible x a D)
    (hdiv : Sparse.DivCap (12*n) (3^u)) (ht : t ≤ 12*n)
    (hq : q ≠ 0) (hqd : q.natDegree < x) (p : R3)
    (hB : B ≠ 0) (hb : B.natDegree ≤ 12*n)
    (w : R3 → ℂ) (hw : ∀ D ∈ J, ‖w D‖ ≤ 1) :
    (∑ Z ∈ line t p B, ‖∑ D ∈ J, w D * localValue D (B*a) q Z‖^2) ≤
      (3:ℝ)^(3*x+12) + ((line t p B).card:ℝ)*3^(x+2*u+12) := by
  let G := J.filter (fun D => ¬D ∣ B)
  let R := J.filter (fun D => D ∣ B)
  let f (T : Finset R3) (Z : R3) := ∑ D ∈ T, w D * localValue D (B*a) q Z
  have hb' (Z : R3) : ‖f R Z‖ ≤ (3:ℝ)^u := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (1:ℝ) ?_).trans ?_)
    · intro D hd
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw _ (mem_filter.mp hd).1)).trans
        (localValue_norm _ _ _ _)
    rw [nsmul_eq_mul,mul_one]
    exact_mod_cast divisor_card hdiv hB hb J
  have he (Z : R3) (_ : Z ∈ line t p B) : ‖f J Z‖^2 ≤ 2*‖f G Z‖^2+2*((3:ℝ)^u)^2 := by
    have hs : f R Z + f G Z = f J Z := sum_filter_add_sum_filter_not _ _ _
    rw [← hs]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith [sq_nonneg (‖f R Z‖-‖f G Z‖),pow_le_pow_left₀ (norm_nonneg _) (hb' Z) 2]
  have hg : (∑ Z ∈ line t p B, ‖f G Z‖^2) ≤ _ :=
    good_moment (J := G) (fun D hd => hJ D (mem_filter.mp hd).1) hdiv ht hq hqd p B
      (fun _ hd => (mem_filter.mp hd).2) w (fun D hd => hw D (mem_filter.mp hd).1)
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity)) le_rfl).trans ?_
  rw [pow_add (3:ℝ) (3*x) 12,mul_comm 3 x,pow_mul,pow_add (3:ℝ) (x+2*u) 12,pow_add,
    mul_comm 2 u,pow_mul]
  have h₀ : 1 ≤ (3:ℝ)^x := one_le_pow₀ (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_left h₀
    (show (0:ℝ) ≤ ((line t p B).card:ℝ)*((3:ℝ)^u)^2 by positivity)
  nlinarith only [h₁,show (0:ℝ) ≤ ((line t p B).card:ℝ)*((3:ℝ)^u)^2 by positivity,
    show (0:ℝ) ≤ (((3:ℝ)^x))^3 by positivity]

end Chowla05.Inverse

namespace Chowla05.Inverse
open Chowla02 Finset Polynomial
open scoped Classical ComplexConjugate

variable {n x N r m t u l j : ℕ} {D E p B Z q a : R3} {J T : Finset R3}

def width (r t l u : ℕ) := (r+t+1+l+2)/3 + (r+t+1+l+1)/3 + u + 1

structure Budget (n x N r t u j : ℕ) : Prop where
  total : N+x=n
  hr : 10000 ≤ r
  hx : 2*r ≤ x
  head : N+2 ≤ j+r
  ht : 3*r ≤ t
  bound : t ≤ n
  small : 10000*u ≤ r
  div : Sparse.DivCap (12*n) (3^u)
  main : width r t (2*t-j) u + (2*t-j) + x + 20*r ≤ 2*t
  diag : 2*width r t (2*t-j) u + 20*r ≤ 2*t+x

noncomputable def modes (l : ℕ) := (basisBox l).erase (0:R3)

noncomputable def lines (t l : ℕ) (p : R3) : Finset (Σ _ : R3, R3) :=
  (modes l).sigma (line t p)

theorem Budget.modes_degree (H : Budget n x N r t u j) (hB : B ∈ modes (2*t-j)) :
    B ≠ 0 ∧ B.natDegree ≤ 12*n := by
  obtain ⟨h₀,hb⟩ := mem_erase.mp hB
  have := (natDegree_lt_iff_degree_lt h₀).mpr ((basisBox_mem _ _).mp hb)
  have := H.bound
  exact ⟨h₀,by omega⟩

theorem lines_card (hdiv : Sparse.DivCap (12*n) (3^u)) (hn : r+t+1+l ≤ 12*n)
    (hl : l ≤ 2*t) (hp : p ≠ 0) (hpr : p.natDegree = r) :
    (lines t l p).card ≤ 3^width r t l u := by
  let L := r+t+1+l
  let A := (modes l).sigma (fun B => (line t p B).erase 0)
  have hd : Sparse.DivCap L (3^u) :=
    fun F hf hf' k => hdiv F hf (hf'.trans hn) k
  have hc : A.card ≤ 3^((L+2)/3+(L+1)/3)*3^u := by
    refine Single.pair_count A (fun y => y.2) Sigma.fst hp ?_ ?_ hd
    · rintro ⟨B,Z⟩ _ ⟨B',Z'⟩ _ (he : Z = Z') (hf : B = B')
      rw [he,hf]
    rintro ⟨B,Z⟩ hy
    obtain ⟨hB,hZ⟩ := mem_sigma.mp hy
    obtain ⟨h₀,hb⟩ := mem_erase.mp hB
    obtain ⟨hnz,hz⟩ := mem_erase.mp hZ
    obtain ⟨hdeg,hs⟩ := (line_mem t p B Z).mp hz
    refine ⟨hnz,h₀,?_,hs⟩
    have hz' : Z.natDegree < t+1 := (natDegree_lt_iff_degree_lt hnz).mpr hdeg
    have hb' : B.natDegree < l :=
      (natDegree_lt_iff_degree_lt h₀).mpr ((basisBox_mem _ _).mp hb)
    change (p*Z*B).degree < L
    rw [← natDegree_lt_iff_degree_lt (mul_ne_zero (mul_ne_zero hp hnz) h₀),
      natDegree_mul (mul_ne_zero hp hnz) h₀,natDegree_mul hp hnz,hpr]
    change r+Z.natDegree+B.natDegree < L
    unfold L
    omega
  let e := (L+2)/3+(L+1)/3+u
  have h₁ : A.card ≤ 3^e := by rwa [← pow_add] at hc
  have h₂ : (modes l).card ≤ 3^e := by
    refine (card_le_card (erase_subset _ _)).trans ?_
    rw [basisBox_card]
    apply Nat.pow_le_pow_right (by decide)
    unfold e L
    omega
  have h₃ : (lines t l p).card = A.card + (modes l).card := by
    unfold lines A
    rw [card_sigma,card_sigma]
    calc
      _ = ∑ B ∈ modes l, (((line t p B).erase 0).card + 1) := by
        refine sum_congr rfl fun B _ => ?_
        have hz : (0:R3) ∈ line t p B := (line_mem _ _ _ _).mpr (by simp)
        exact (card_erase_add_one hz).symm
      _ = _ := by rw [sum_add_distrib]; simp
  change _ ≤ 3^(e+1)
  rw [pow_succ]
  omega

set_option maxHeartbeats 800000 in
theorem Budget.energy (H : Budget n x N r t u j)
    (hp : p ≠ 0) (hpr : p.natDegree = r) (hq : q ≠ 0) (hqd : q.natDegree < x)
    (hJ : ∀ D ∈ J, Eligible x a D) (w : R3 → ℂ) (hw : ∀ D ∈ J, ‖w D‖ ≤ 1) :
    ((lines t (2*t-j) p).card:ℝ) *
      (∑ z ∈ lines t (2*t-j) p, ‖∑ D ∈ J, w D * localValue D (z.1*a) q z.2‖^2) ≤
      ((3:ℝ)^(x+t-8*r))^2 := by
  let l := 2*t-j
  let d := width r t l u
  have hr := H.hr
  have ht := H.ht
  have hn := H.bound
  have hi := H.small
  have ha : d+l+x+20*r ≤ 2*t := H.main
  have hb : 2*d+20*r ≤ 2*t+x := H.diag
  have hc : ((lines t l p).card:ℝ) ≤ 3^d := by
    exact_mod_cast lines_card H.div (by unfold l;omega) (by unfold l;omega) hp hpr
  have hm : ((modes l).card:ℝ) ≤ 3^l := by
    exact_mod_cast (card_le_card (erase_subset (0:R3) (basisBox l))).trans_eq (basisBox_card l)
  have hs : (∑ z ∈ lines t l p, ‖∑ D ∈ J, w D * localValue D (z.1*a) q z.2‖^2) ≤
      (3:ℝ)^l*3^(3*x+12) + 3^d*3^(x+2*u+12) := by
    unfold lines
    rw [sum_sigma]
    refine (sum_le_sum fun B hB =>
      moment hJ H.div (by omega) hq hqd p (H.modes_degree hB).1
        (H.modes_degree hB).2 w hw).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,← Nat.cast_sum,← card_sigma]
    exact add_le_add (mul_le_mul_of_nonneg_right hm (by positivity))
      (mul_le_mul_of_nonneg_right hc (by positivity))
  refine (mul_le_mul hc hs (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  rw [mul_add,← pow_add,← pow_add,← pow_add,← pow_add,← pow_mul]
  let b := (x+t-8*r)*2-1
  have h₁ : (3:ℝ)^(d+(l+(3*x+12))) ≤ 3^b :=
    pow_le_pow_right₀ (by norm_num) (by unfold b;omega)
  have h₂ : (3:ℝ)^(d+(d+(x+2*u+12))) ≤ 3^b :=
    pow_le_pow_right₀ (by norm_num) (by unfold b;omega)
  refine (add_le_add h₁ h₂).trans ?_
  rw [show (x+t-8*r)*2 = b+1 by unfold b;omega,pow_succ]
  linarith only [show (0:ℝ) ≤ 3^b by positivity]

noncomputable def pairs (T : Finset R3) (p q : R3) (j : ℕ) (χ : AddChar (V3 N) ℂ) :=
  T.sigma (fun Z => resBox Z 1 p q j χ)

def flip (z : Σ _ : R3, R3) : Σ _ : R3, R3 := ⟨z.2,z.1⟩

theorem flip_inj : Function.Injective flip := by
  have h : Function.LeftInverse flip flip := by rintro ⟨Z,B⟩;rfl
  exact h.injective

theorem pairs_mem {χ : AddChar (V3 N) ℂ} {v : Σ _ : R3, R3}
    (hT : ∀ Z ∈ T, Z.Monic ∧ Z.natDegree = t)
    (hv : v ∈ pairs T p q j χ) :
    v.1 ∈ T ∧ v.2.natDegree + j < 2*t ∧ flip v ∈ lines t (2*t-j) p := by
  obtain ⟨hz,hb⟩ := mem_sigma.mp hv
  obtain ⟨hm,hd⟩ := hT v.1 hz
  obtain ⟨h₀,hb',hk,_⟩ := (resBox_mem _ _ _ _ _ _ _).mp hb
  rw [mul_one,hd] at hb'
  refine ⟨hz,hb',mem_sigma.mpr ⟨mem_erase.mpr ⟨h₀,(basisBox_mem _ _).mpr
    ((natDegree_lt_iff_degree_lt h₀).mp (Nat.lt_sub_of_add_lt hb'))⟩,?_⟩⟩
  apply (line_mem t p v.2 v.1).mpr
  refine ⟨(natDegree_lt_iff_degree_lt hm.ne_zero).mp (hd.trans_lt (Nat.lt_succ_self t)),?_⟩
  simpa only [mul_one,← mul_assoc,mul_comm v.1 p] using hk

end Chowla05.Inverse

namespace Chowla05.Inverse
open Chowla02 Finset Polynomial
open scoped Classical ComplexConjugate

variable {n x N r m t u j : ℕ} {D E p B Z q a : R3} {J T : Finset R3}

theorem phase_norm_eq {ι : Type} (S : Finset ι) (w f g : ι → ℂ)
    (he : ∀ i ∈ S, ∀ k ∈ S, f i*conj (f k) = g i*conj (g k)) :
    ‖∑ i ∈ S, w i*f i‖^2 = ‖∑ i ∈ S, w i*g i‖^2 := by
  apply Complex.ofReal_injective
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj,map_sum,map_sum,sum_mul,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [map_mul,map_mul,mul_mul_mul_comm,(he i hi k hk),mul_mul_mul_comm]

set_option maxHeartbeats 800000 in
theorem Budget.class_bound (H : Budget n x N r t u j)
    (hp : p ≠ 0) (hpr : p.natDegree = r) (hq : q ≠ 0) (hqd : q.natDegree < x)
    (ha : a.natDegree ≤ N+x) (hJ : ∀ D ∈ J, Eligible x a D)
    (hlabel : ∀ D ∈ J, ∀ E ∈ J, label x r q D = label x r q E)
    (hT : ∀ Z ∈ T, Z.Monic ∧ Z.natDegree = t)
    (hzq : ∀ Z ∈ T, IsCoprime Z q)
    (hc : ∀ D ∈ J, ∀ Z ∈ T, IsCoprime Z D)
    (U : R3 → R3 → R3) (hu : ∀ D ∈ J, ∀ Z ∈ T, Z^2 ∣ D*q^3*U D Z - (D*X^N+a))
    (w : R3 → ℂ) (hw : ∀ D ∈ J, ‖w D‖ ≤ 1) (χ : AddChar (V3 N) ℂ) :
    ‖∑ D ∈ J, w D * ∑ Z ∈ T, ∑ B ∈ resBox Z 1 p q j χ, Single.phase Z (U D Z) B‖ ≤
      (3:ℝ)^(x+t-8*r) := by
  let P := pairs T p q j χ
  let g (v : Σ _ : R3, R3) := ∑ D ∈ J, w D * Single.phase v.1 (U D v.1) v.2
  let f (v : Σ _ : R3, R3) := ‖∑ D ∈ J, w D * localValue D (v.1*a) q v.2‖^2
  let W := lines t (2*t-j) p
  have sub : P.image flip ⊆ W := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact (pairs_mem (χ := χ) (q := q) (p := p) (j := j) hT hv).2.2
  have hsum : (∑ D ∈ J, w D * ∑ Z ∈ T, ∑ B ∈ resBox Z 1 p q j χ, Single.phase Z (U D Z) B) =
      ∑ v ∈ P, g v := by
    unfold g
    rw [sum_comm (s := P) (t := J)]
    refine sum_congr rfl fun D _ => ?_
    unfold P pairs
    rw [← mul_sum,sum_sigma]
  have hv (v : Σ _ : R3, R3) (h : v ∈ P) : ‖g v‖^2 = f (flip v) := by
    obtain ⟨hz,hb,_⟩ := pairs_mem (χ := χ) (q := q) (p := p) (j := j) hT h
    obtain ⟨hZ,hd⟩ := hT _ hz
    refine phase_norm_eq J w (fun D => Single.phase v.1 (U D v.1) v.2)
      (fun D => localValue D (v.2*a) q v.1) ?_
    intro D hD E hE
    obtain ⟨hm,hi,hd',_⟩ := hJ D hD
    obtain ⟨hm',hi',he',_⟩ := hJ E hE
    obtain ⟨ht,hq'⟩ := label_eq (hlabel D hD E hE)
    have hx := H.hx
    have hh := H.head
    exact reciprocal hm hi hm' hi' hZ (hc D hD _ hz) (hc E hE _ hz)
      (fun hh => hqd.not_ge (hd' ▸ natDegree_le_of_dvd hh hq))
      (fun hh => hqd.not_ge (he' ▸ natDegree_le_of_dvd hh hq))
      (hzq _ hz) hd' he' hd ha hb (by omega) hq' (hu D hD _ hz) (hu E hE _ hz)
  rw [hsum]
  have h₁ : (P.card:ℝ) ≤ W.card := by
    exact_mod_cast (card_image_of_injective P flip_inj).symm.le.trans (card_le_card sub)
  have h₂ : (∑ v ∈ P, ‖g v‖^2) ≤ ∑ y ∈ W, f y := by
    rw [sum_congr rfl hv,← sum_image flip_inj.injOn]
    exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ g) 2).trans
    (sq_sum_le_card_mul_sum_sq.trans ((mul_le_mul h₁ h₂
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
      (H.energy hp hpr hq hqd hJ w hw)))

theorem sum_norm_phase (J : Finset R3) (f : R3 → ℂ) :
    ∃ w : R3 → ℂ, (∀ D ∈ J, ‖w D‖ ≤ 1) ∧
    (∑ D ∈ J, ‖f D‖) = ‖∑ D ∈ J, w D*f D‖ := by
  let w (D : R3) := (‖f D‖:ℂ)/f D
  have he (D : R3) : w D*f D = (‖f D‖:ℂ) := by
    by_cases h : f D = 0
    · simp [h]
    exact div_mul_cancel₀ _ h
  refine ⟨w,?_,?_⟩
  · intro D _
    unfold w
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    by_cases h : f D = 0
    · simp [h]
    rw [div_self (norm_ne_zero_iff.mpr h)]
  simp_rw [he]
  rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]

end Chowla05.Inverse

namespace Chowla05.Inverse
open Chowla02 Finset Polynomial
open scoped Classical

variable {n x N r m t u j : ℕ} {D E p B Z q a : R3} {J T : Finset R3}

set_option maxHeartbeats 1000000 in
theorem Budget.dual (H : Budget n x N r t u j)
    (hfee : Single.fee n r ≤ 3^u)
    (hp : Irreducible p) (hpr : p.natDegree = r)
    (hq : q.Monic) (hqd : q.natDegree ≤ 6*(r/1000))
    (ha : a.natDegree ≤ N+x) (hJ : ∀ D ∈ J, Eligible x a D)
    (hT : ∀ D ∈ J, Single.Band n r t D T)
    (hrj : r ≤ j) (hjn : j+3*q.natDegree ≤ N) (χ : AddChar (V3 N) ℂ)
    (hχ : ∀ x : V3 N, (∃ v : R3, v.degree < ↑j ∧ x.val = q^3*v) → χ x = 1) :
    (∑ D ∈ J, ‖∑ z ∈ poolPairs T {1}, dualRemainder p D 1 a 0 z χ‖) * 3^(4*r) ≤
      (3:ℝ)^x * T.card := by
  rcases J.eq_empty_or_nonempty with hj|⟨D₀,h₀⟩
  · rw [hj,sum_empty,zero_mul]; positivity
  have hr := H.hr
  have hr' : 100 ≤ r := by omega
  have hx := H.hx
  have ht := H.ht
  have hbudget := H.main
  have hu := H.small
  let R (D : R3) := ∑ z ∈ poolPairs T {1}, dualRemainder p D 1 a 0 z χ
  have hrep (D : R3) (hd : D ∈ J) :=
    (hT D hd).dual_sum hr' hp hpr hq.ne_zero hqd hrj hjn a χ hχ
  choose! U hU he using hrep
  let L := label x r q
  let I := J.image L
  have hi (i : R3 × R3) (_ : i ∈ I) :
      (∑ D ∈ J with L D = i, ‖R D‖) ≤ (3:ℝ)^(x+t-8*r) := by
    let M := J.filter (fun D => L D = i)
    have hm (D : R3) (hd : D ∈ M) : D ∈ J := (mem_filter.mp hd).1
    obtain ⟨w,hw,heq⟩ := sum_norm_phase M R
    rw [heq]
    have hv : (∑ D ∈ M, w D * R D) =
        ∑ D ∈ M, w D * ∑ Z ∈ T, ∑ B ∈ resBox Z 1 p q j χ, Single.phase Z (U D Z) B :=
      sum_congr rfl fun D hd => congrArg (w D * ·) (he D (hm D hd))
    rw [hv]
    exact H.class_bound hp.ne_zero hpr hq.ne_zero (by omega) ha
      (fun D hd => hJ D (hm D hd))
      (fun _ hd _ hd' => (mem_filter.mp hd).2.trans (mem_filter.mp hd').2.symm)
      (hT D₀ h₀).monic
      (fun _ hz => ((hT D₀ h₀).unit hz hp hpr hq.ne_zero hqd hr').of_mul_right_right)
      (fun D hd _ hz => ((hT D (hm D hd)).sep _ hz).2)
      U (fun D hd => hU D (hm D hd)) w hw χ
  have hc : (I.card:ℝ) ≤ 3^(2*r) := by
    exact_mod_cast label_count J (fun D hd => (hJ D hd).2.2.1) hq hqd hr'
  have hs : (∑ D ∈ J, ‖R D‖) ≤ (3:ℝ)^(2*r) * 3^(x+t-8*r) := by
    have hL : ∀ D ∈ J, L D ∈ I := fun D hd => mem_image_of_mem _ hd
    rw [← sum_fiberwise_of_maps_to hL (fun D => ‖R D‖)]
    exact (sum_le_card_nsmul _ _ _ hi).trans
      (by rw [nsmul_eq_mul];exact mul_le_mul_of_nonneg_right hc (by positivity))
  have ht' : (3:ℝ)^t ≤ (3:ℝ)^u * T.card := by
    exact_mod_cast (hT D₀ h₀).supply.trans (Nat.mul_le_mul_right _ hfee)
  refine (mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ 3^(4*r))).trans ?_
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 3^u)).mp
  rw [mul_left_comm ((3:ℝ)^u) ((3:ℝ)^x)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht' (by positivity))
  simp only [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Chowla05.Inverse

namespace Chowla05.Inverse
open Chowla02 Finset Polynomial Single
open scoped Classical

variable {n x N r m t u j : ℕ} {D a p V : R3} {I J T S : Finset R3}

structure LongParams (n x N r m t u : ℕ) : Prop where
  base : Single.Params n x N r m (2*m-50*r) u
  room : Budget n x N r t u (resLength r m (r/1000))

theorem Eligible.nozero (hD : Eligible x a D) (hp : Irreducible p)
    (hpr : p.natDegree < x) (V : R3) :
    W (D*p) (D*V+a) ≠ 0 := by
  intro he
  obtain ⟨_,hi,hd,ha⟩ := hD
  have h : D ∣ W (p*D) (D*V+a) := by rw [mul_comm p D,he];exact dvd_zero _
  rcases hi.prime.dvd_or_dvd ((axis_dvd_W_iff_mul hi).mp h) with h'|h'
  · exact hpr.not_ge (hd ▸ natDegree_le_of_dvd h' hp.ne_zero)
  exact ha ((dvd_add_right (dvd_mul_right D V)).mp h')

theorem LongParams.axes (H : LongParams n x N r m t u) (ha : a ≠ 0)
    (had : a.natDegree ≤ n) :
    ∃ I, ∀ D, Eligible x a D → Axes n r D a I := by
  have base : Params n 0 n r ((n-r+2)/3) (2*((n-r+2)/3)-50*r) u := by
    have hl := H.base.length
    have hn := H.base.total
    exact ⟨by omega,by omega,by omega,by omega,rfl,H.base.pos,H.base.small,H.base.price,H.base.div⟩
  obtain ⟨I,hI⟩ := axes_exists base monic_one natDegree_one ha had
  refine ⟨I,fun D hd => ⟨hI.sub,?_,hI.upper,hI.lower⟩⟩
  intro p hp hu
  obtain ⟨_,hi,hpr⟩ := hI.mem hp
  rcases hi.prime.dvd_or_dvd hu with h|h
  · have he := hi.associated_of_dvd hd.2.1 h
    have he' := eq_of_monic_of_associated (hI.mem hp).1 hd.1 he
    rw [he',hd.2.2.1] at hpr
    have := H.room.hx
    have := H.room.hr
    omega
  exact hI.good p hp (h.mul_left 1)

theorem LongParams.band (H : LongParams n x N r m t u) :
    ∃ T, ∀ D, Eligible x a D → Band n r t D T := by
  have hr := H.room.hr
  have hn := H.room.bound
  obtain ⟨j,k,q,hj,hjq,hq,_,he,hk⟩ := exists_degree_split (by omega : 100 ≤ r) H.room.ht
  have hj' : 0 < j := by omega
  have hq' : q ≤ n := by have := H.base.rn; omega
  have hk' : k ≤ n := by have := Nat.mul_le_mul_left k hj'; omega
  refine ⟨poolBand j q k 1,fun D hd => ?_⟩
  constructor
  · rw [he]
    have h₁ := poolBand_lower hj' hjq hq' hk' (one_ne_zero : (1:R3) ≠ 0)
      (by simp) (H.base.supply.trans (Nat.pow_le_pow_right (by decide) (by omega : r/10 ≤ j)))
    refine h₁.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (poolPrice_pos n)
      ((Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (hk.trans ?_))))
    omega
  · intro Z hz
    obtain ⟨hm,hd',_⟩ := poolBand_spec (H := 1) (t := k) hjq hz
    exact ⟨hm,hd'.trans he.symm⟩
  · intro Z hz
    obtain ⟨_,_,hs,_,_,U,hu,hU⟩ := poolBand_spec (H := 1) (t := k) hjq hz
    refine ⟨PerfectField.separable_iff_squarefree.mpr hs,?_⟩
    rw [hu]
    refine IsCoprime.prod_left fun P hP => ?_
    obtain ⟨_,hi,hdeg⟩ := hU P hP
    have := H.room.hx
    exact (resSmall_irreducible hi.ne_zero hd.2.1 (by rw [hd.2.2.1];omega)).symm
  · intro Z hz
    obtain ⟨_,_,_,_,_,U,hu,hU⟩ := poolBand_spec (H := 1) (t := k) hjq hz
    refine ⟨U,hu,fun P hp => ?_⟩
    obtain ⟨hm,hi,hp'⟩ := hU P hp
    exact ⟨hm,hi,by omega,by omega⟩

theorem LongParams.control (H : LongParams n x N r m t u) (hD : Eligible x a D)
    (ha : a.natDegree ≤ n) (hS : Box S N) (A : Axes n r D a I) (B : Band n r t D T) :
    BoxControl n r S I D D a a (fun _ F _ => Single.raw I T t F) (amp n r) := by
  have hr := H.room.hr
  have hx := H.room.hx
  refine ⟨amp_nonneg _ _,?_,?_⟩
  · intro V hv p hp
    obtain ⟨_,hi,hpr⟩ := A.mem hp
    exact B.amp A (by omega) (hD.nozero hi (by omega) V)
      (H.base.wdeg hD.2.2.1 ha ((hS V).mp hv).2 hpr)
  intro V hv
  rw [union_idempotent]
  have hf : D*V+a ≠ 0 := by
    intro h
    exact hD.2.2.2 ((dvd_add_right (dvd_mul_right D V)).mp (h ▸ dvd_zero _))
  refine (badAxes_card (M := D) (I := I) (by omega : 0 < r) hf (fun _ hp => A.mem hp)
    ?_).trans (Nat.div_le_div_right ((H.base.deg hD.2.2.1 ha ((hS V).mp hv).2).trans (by omega)))
  intro p hp
  have hi := (A.mem hp).2.1
  exact (hi.coprime_iff_not_dvd.mpr (fun h => A.good p hp (h.mul_right a))).mul_right
    (PerfectField.separable_of_irreducible hi)

end Chowla05.Inverse

/- SingleLong -/
namespace Chowla05.Inverse
open Chowla02 Finset Polynomial Single
open scoped Classical

variable {n x z N r m t u j : ℕ} {D a p V : R3} {I J T S : Finset R3}

set_option maxHeartbeats 1000000 in
theorem of_prime (H : PrimeParams n x z N r m t u) : LongParams n x N r m t u := by
  obtain ⟨hn,hx,hz,he,hl,hh,ht,hu,hs,hc,hd⟩ := H
  refine ⟨⟨hn,by omega,hl,hh,rfl,hu,hs,hc,hd⟩,
    hn,by omega,by omega,by unfold resLength;omega,by omega,by omega,hs,hd,?_,?_⟩
  · unfold width resLength
    omega
  · unfold width resLength
    omega

theorem cut_good (hp : p ∈ I) (T : Finset R3) (t : ℕ) (F : R3) :
    cut I T t p F = goodWeight (fun _ G _ => Single.raw I T t G) p F F := by
  by_cases h : p ∣ F <;> simp [hp,cut,goodWeight,h]

noncomputable def response (I T : Finset R3) (a D : R3) (χ : AddChar (V3 N) ℂ) : ℂ :=
  ∑ p ∈ I, ∑ z ∈ poolPairs T {1}, Single.coeff I T * dualRemainder p D 1 a 0 z χ

noncomputable def localHat [Fintype (V3 N)] (I T : Finset R3) (t : ℕ) (a D : R3)
    (χ : AddChar (V3 N) ℂ) : ℂ :=
  coeffHat (fun v : V3 N => 1 - ∑ p ∈ I, cut I T t p (wr N p D a v)) χ

theorem LongParams.hat_le (H : LongParams n x N r m t u)
    [Fintype (V3 N)] (hD : Eligible x a D) (ha : a.natDegree ≤ n) (hS : Box S N)
    (A : Axes n r D a I) (B : Band n r t D T) (χ : AddChar (V3 N) ℂ) :
    ‖localHat I T t a D χ‖ ≤ ‖response I T a D χ‖ + ((2*n/r:ℕ):ℝ)*amp n r := by
  have hc := H.control hD ha hS A B
  refine mixture_truncate I (poolPairs T {1}) (fun _ _ => Single.coeff I T)
    (B.coeff_sum A.pos) D 1 a 0 (fun p F _ => cut I T t p F) χ
    (le_refl _) (le_trans (le_of_eq ?_) (hc.loss hS))
  refine congrArg ((Fintype.card (V3 N):ℝ)⁻¹ * ·) (sum_congr rfl fun v _ =>
    congrArg norm ?_)
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  simp only [boxWeight,weight,B.raw_eq,cut_good hp]

theorem LongParams.hat_max (H : LongParams n x N r m t u)
    [Fintype (V3 N)] (hD : Eligible x a D) (ha : a.natDegree ≤ n) (hS : Box S N)
    (A : Axes n r D a I) (B : Band n r t D T) (χ : AddChar (V3 N) ℂ) :
    ‖localHat I T t a D χ‖ ≤ 2*3^u := by
  have hc := H.control hD ha hS A B
  let f (V : R3) := ‖1 - ∑ p ∈ I, cut I T t p (W (D*p) (D*V+a))‖
  refine (coeffHat_l1_bound _ _).trans ((energy_monic S hS f).ge.trans ?_)
  have hpos : (0:ℝ) < S.card := by rw [monicBoxCard hS]; positivity
  rw [inv_mul_le_iff₀ hpos,← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun V hv =>
    (norm_sub_le _ _).trans ((add_le_add le_rfl (norm_sum_le _ _)).trans ?_)
  rw [norm_one]
  have hle : (∑ p ∈ I, ‖cut I T t p (W (D*p) (D*V+a))‖) ≤ (3:ℝ)^u := by
    refine (sum_le_card_nsmul _ _ (amp n r) ?_).trans ?_
    · intro p hp
      rw [cut_good hp]
      exact (goodWeight_le _ _ _ _).trans (hc.amp V hv p hp)
    rw [nsmul_eq_mul]
    have hi : (I.card:ℝ) ≤ 3^r := by exact_mod_cast A.upper
    refine (mul_le_mul_of_nonneg_right hi hc.nonneg).trans ?_
    rw [amp,mul_comm,div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast H.base.price
  have h₁ : (1:ℝ) ≤ 3^u := one_le_pow₀ (by norm_num)
  linarith only [hle,h₁]

theorem LongParams.response_sum (H : LongParams n x N r m t u)
    (ha : a.natDegree ≤ n) (hJ : ∀ D ∈ J, Eligible x a D)
    (A : ∀ D ∈ J, Axes n r D a I) (B : ∀ D ∈ J, Band n r t D T)
    [Fintype (V3 N)] (χ : AddChar (V3 N) ℂ)
    (hχ : χ ∈ lowFrequencies N r m (r/1000)) :
    (∑ D ∈ J, ‖response I T a D χ‖) ≤ (3:ℝ)^x / 3^(4*r) := by
  rcases J.eq_empty_or_nonempty with hj|⟨D₀,h₀⟩
  · rw [hj,sum_empty];positivity
  have hr := H.room.hr
  have hl := H.base.length
  have hs := H.base.shift
  have hf := H.base.round
  obtain ⟨q,hq,hd,he⟩ := low_member (by omega) (by omega) χ hχ
  obtain ⟨q',hm,hdeg,hx⟩ := resSmall_monic hq χ he
  rw [← hdeg] at hd
  let R (D p : R3) := ∑ z ∈ poolPairs T {1}, dualRemainder p D 1 a 0 z χ
  have hd₀ (p : R3) (hp : p ∈ I) :
      (∑ D ∈ J, ‖R D p‖) * 3^(4*r) ≤ (3:ℝ)^x * T.card :=
    H.room.dual ((fee_le_cost n r).trans H.base.price)
      ((A D₀ h₀).mem hp).2.1 ((A D₀ h₀).mem hp).2.2 hm hd
      (ha.trans_eq H.room.total.symm) hJ B (by unfold resLength;omega)
      (by unfold resLength;omega) χ (resLength_annihilator (by omega) rfl hd χ hx)
  have he₀ (D : R3) (_ : D ∈ J) :
      ‖response I T a D χ‖ ≤ ((I.card:ℝ)*T.card)⁻¹ * ∑ p ∈ I, ‖R D p‖ := by
    unfold response
    simp_rw [← mul_sum]
    rw [norm_mul,coeff_norm]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  refine (sum_le_sum he₀).trans ?_
  have hi := (A D₀ h₀).pos
  have ht := (B D₀ h₀).pos
  rw [← mul_sum,sum_comm,inv_mul_le_iff₀ (by positivity),← mul_div_assoc,
    le_div_iff₀ (by positivity),sum_mul]
  refine (sum_le_card_nsmul _ _ _ hd₀).trans ?_
  rw [nsmul_eq_mul]
  exact le_of_eq (by ring)

end Chowla05.Inverse

namespace Chowla05.Inverse
open Chowla02 Finset Polynomial Single
open scoped Classical

variable {n x N r m t u : ℕ} {D a : R3} {I J T S : Finset R3}

theorem LongParams.loss (H : LongParams n x N r m t u) : 2*n/r ≤ 3^u := by
  refine (Nat.div_le_self _ _).trans ((show 2*n ≤ poolPrice n by
    unfold poolPrice; nlinarith).trans (le_trans ?_ H.base.price))
  exact Nat.le_self_pow (by simp : 100*n/r+20 ≠ 0) _

theorem LongParams.high (H : LongParams n x N r m t u)
    (hi : I.card ≤ 3^r) :
    (3:ℝ)^(r-r/1000) * ((I.card:ℝ)*(amp n r)^2) ≤ ((3:ℝ)^(4*u))⁻¹ := by
  have hr := H.room.hr
  have hu := H.room.small
  have h₁ : amp n r * 3^r ≤ (3:ℝ)^u := by
    rw [amp,div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast H.base.price
  have he := axisEnergy (t := r/1000) (u := 2*u) (α := 0) (by omega : 0 < r)
    (by omega) (by omega) hi H.loss (amp_nonneg n r) (by norm_num)
    h₁ (by rw [zero_mul]; positivity)
  rw [inv_pow,← pow_mul,show 2*u*2 = 4*u by omega] at he
  exact (le_add_of_nonneg_left (by positivity)).trans he

theorem LongParams.low_mass (H : LongParams n x N r m t u)
    (ha : a.natDegree ≤ n) (hS : Box S N) (hJ : ∀ D ∈ J, Eligible x a D)
    (A : ∀ D ∈ J, Axes n r D a I) (B : ∀ D ∈ J, Band n r t D T)
    [Fintype (V3 N)] (χ : AddChar (V3 N) ℂ)
    (hχ : χ ∈ lowFrequencies N r m (r/1000)) :
    (∑ D ∈ J, ‖localHat I T t a D χ‖) ≤ (3:ℝ)^x * 3^(2*u+1) / 3^r := by
  have h₀ : ((2*n/r:ℕ):ℝ) ≤ 3^u := by exact_mod_cast H.loss
  have h₁ : amp n r * 3^r ≤ (3:ℝ)^u := by
    rw [amp,div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast H.base.price
  have h₂ : (J.card:ℝ) ≤ 3^x := by exact_mod_cast eligible_card hJ
  refine (sum_le_sum (s := J) fun D hd => H.hat_le (hJ D hd) ha hS (A D hd) (B D hd) χ).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,le_div_iff₀ (by positivity),add_mul]
  have h₃ : (∑ D ∈ J, ‖response I T a D χ‖) * 3^r ≤ (3:ℝ)^x := by
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : r ≤ 4*r))
      (sum_nonneg (fun _ _ => norm_nonneg _))).trans ?_
    exact (le_div_iff₀ (by positivity)).mp (H.response_sum ha hJ A B χ hχ)
  rw [mul_assoc (J.card:ℝ),mul_assoc ((2*n/r:ℕ):ℝ)]
  refine (add_le_add h₃ (mul_le_mul h₂
    (mul_le_mul h₀ h₁ (mul_nonneg (amp_nonneg _ _) (by positivity)) (by positivity))
    (mul_nonneg (by positivity) (mul_nonneg (amp_nonneg _ _) (by positivity)))
    (by positivity))).trans ?_
  rw [pow_succ,show 2*u = u+u by omega,pow_add,← mul_one_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₄ : (1:ℝ) ≤ 3^u := one_le_pow₀ (by norm_num)
  nlinarith

theorem LongParams.low (H : LongParams n x N r m t u)
    (ha : a.natDegree ≤ n) (hS : Box S N) (hJ : ∀ D ∈ J, Eligible x a D)
    (A : ∀ D ∈ J, Axes n r D a I) (B : ∀ D ∈ J, Band n r t D T)
    [Fintype (V3 N)] :
    (∑ D ∈ J, ∑ χ ∈ lowFrequencies N r m (r/1000), ‖localHat I T t a D χ‖^2) ≤
      (3:ℝ)^x * ((3:ℝ)^(4*u))⁻¹ := by
  have hr := H.room.hr
  have hu := H.room.small
  have hs := H.base.shift
  have hl := H.base.length
  have hc := low_card (k := r/1000) (by omega) (by omega) hs H.base.round
  let L := lowFrequencies N r m (r/1000)
  have hp (χ : AddChar (V3 N) ℂ) (hχ : χ ∈ L) :
      (∑ D ∈ J, ‖localHat I T t a D χ‖^2) ≤
        (3:ℝ)^(u+1) * ((3:ℝ)^x * 3^(2*u+1) / 3^r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (H.low_mass ha hS hJ A B χ hχ) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun D hd => ?_
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (H.hat_max (hJ D hd) ha hS (A D hd) (B D hd) χ).trans ?_
    rw [pow_succ]
    linarith only [show (0:ℝ) ≤ 3^u by positivity]
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ _ hp).trans ?_
  rw [nsmul_eq_mul]
  have hc' : (L.card:ℝ) ≤ 3^(12*(r/1000)+4) := by exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_right hc' (by positivity)).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  simp only [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Chowla05.Inverse

namespace Chowla05.Inverse
open Chowla02 Finset Polynomial Single
open scoped Classical

variable {n x N r m t u : ℕ} {D a : R3} {I J T S : Finset R3}

theorem LongParams.spectrum (H : LongParams n x N r m t u)
    [Fintype (V3 N)] (hD : Eligible x a D) (ha : a.natDegree ≤ n) (hS : Box S N)
    (A : Axes n r D a I) (B : Band n r t D T) :
    ∑ V ∈ S, ‖1-∑ p ∈ primePool3 r, cut I T t p (W (D*p) (D*V+a))‖^2 ≤
      (S.card:ℝ) * ((∑ χ ∈ lowFrequencies N r m (r/1000), ‖localHat I T t a D χ‖^2) +
        ((3:ℝ)^(4*u))⁻¹) := by
  have he (V : R3) :
      (∑ p ∈ I, cut I T t p (W (D*p) (D*V+a))) =
      ∑ p ∈ primePool3 r, cut I T t p (W (D*p) (D*V+a)) := by
    exact sum_subset A.sub fun p _ hp => by simp [cut,hp]
  simp_rw [← he]
  let E := (∑ χ ∈ lowFrequencies N r m (r/1000), ‖localHat I T t a D χ‖^2) +
    ((3:ℝ)^(4*u))⁻¹
  have hE : 0 ≤ E := add_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  refine le_trans ?_ (le_of_eq (congrArg ((S.card:ℝ)*·) (Real.sq_sqrt hE)))
  refine spectrum_to_cover hS I (fun p hp => ⟨(A.mem hp).1,(A.mem hp).2.2⟩)
    (fun p hp => H.base.shift_degree (A.mem hp).2.2)
    D 1 a 0 (fun p F _ => cut I T t p F) (r/1000) ?_
  rw [Real.sq_sqrt hE]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (H.high A.upper))
  refine le_trans (le_of_eq ?_) ((H.control hD ha hS A B).energy)
  refine sum_congr rfl fun p hp => ?_
  simp only [weight,cut_good hp]

theorem LongParams.error (H : LongParams n x N r m t u)
    (ha : a.natDegree ≤ n) (hS : Box S N) (hJ : ∀ D ∈ J, Eligible x a D)
    (A : ∀ D ∈ J, Axes n r D a I) (B : ∀ D ∈ J, Band n r t D T) :
    (∑ D ∈ J, ∑ V ∈ S, ‖1-∑ p ∈ primePool3 r,
        cut I T t p (W (D*p) (D*V+a))‖^2) ≤ (3:ℝ)^n * (((3:ℝ)^u)⁻¹)^2 := by
  let _ := boxFintype N
  have h₂ : (J.card:ℝ) ≤ 3^x := by exact_mod_cast eligible_card hJ
  refine (sum_le_sum (s := J) fun D hd => H.spectrum (hJ D hd) ha hS (A D hd) (B D hd)).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,monicBoxCard hS,Nat.cast_pow,
    Nat.cast_ofNat,← H.room.total,pow_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (add_le_add (H.low ha hS hJ A B)
    (mul_le_mul_of_nonneg_right h₂ (by positivity))).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← two_mul,← div_eq_mul_inv,inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← pow_mul]
  have hu := H.base.pos
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : u*2+1 ≤ 4*u))
  rw [pow_succ]
  linarith only [show (0:ℝ) ≤ 3^(u*2) by positivity]

theorem LongParams.cut_cap (H : LongParams n x N r m t u) (hD : Eligible x a D)
    (ha : a.natDegree ≤ n) (hS : Box S N) (A : Axes n r D a I) (B : Band n r t D T)
    (V : R3) (hv : V ∈ S) (p : R3) :
    ‖cut I T t p (W (D*p) (D*V+a))‖ ≤ amp n r := by
  by_cases hp : p ∈ I
  · rw [cut_good hp]
    exact (goodWeight_le _ _ _ _).trans ((H.control hD ha hS A B).amp V hv p hp)
  rw [cut,ite_eq_right (fun h => hp h.1),norm_zero]
  exact amp_nonneg _ _

theorem LongParams.cert (H : LongParams n x N r m t u) (hD : Eligible x a D)
    (ha : a.natDegree ≤ n) (hS : Box S N) (A : Axes n r D a I) (B : Band n r t D T) :
    Cert n r t D a S (cut I T t) := by
  refine ⟨?_,fun _ _ _ _ h => B.support A h⟩
  intro V hv p _
  exact (le_div_iff₀ (by positivity : (0:ℝ) < 3^r)).mp (H.cut_cap hD ha hS A B V hv p)

end Chowla05.Inverse

namespace Chowla05.Single
open Chowla02 Inverse
open scoped Classical

set_option maxHeartbeats 600000 in
theorem long_cover : LongCover := by
  intro n x z N r m t u G a J S hJ ha had hS
  have H := Inverse.of_prime G
  have hj (D : R3) (hd : D ∈ J) : Eligible x a D :=
    ⟨(hJ D hd).1,(hJ D hd).2.2.1,(hJ D hd).2.1,
      (hJ D hd).2.2.1.coprime_iff_not_dvd.mp (hJ D hd).2.2.2⟩
  obtain ⟨I,hI⟩ := H.axes ha had
  obtain ⟨T,hT⟩ := H.band (a := a)
  have A (D : R3) (hd : D ∈ J) := hI D (hj D hd)
  have B (D : R3) (hd : D ∈ J) := hT D (hj D hd)
  exact ⟨fun _ => cut I T t,fun D hd => H.cert (hj D hd) had hS (A D hd) (B D hd),
    H.error had hS hj A B⟩

end Chowla05.Single

/- Selberg05 -/
namespace Chowla05.Selberg
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

structure Sieve (h : R3) (Y j : ℕ) where
  mods : Finset R3
  c : R3 → ℝ
  one_mem : 1 ∈ mods
  c_one : c 1 = 1
  coeff : ∀ E ∈ mods, |c E| ≤ 4 * tau E ^ 2
  support : ∀ E ∈ mods, E.Monic ∧ Squarefree E ∧ IsCoprime E h ∧ E.natDegree ≤ 2*j ∧
    ∀ P : R3, Irreducible P → P ∣ E → Y ≤ P.natDegree
  positive : ∀ V : R3, 0 ≤ ∑ E ∈ mods.filter (· ∣ V), c E

namespace Sieve
variable {h : R3} {Y j : ℕ} (S : Sieve h Y j)

def B (V : R3) : ℝ := ∑ E ∈ S.mods.filter (· ∣ V), S.c E

theorem nonneg (V : R3) : 0 ≤ S.B V := S.positive V

theorem bound {V : R3} (hv : V.Monic) : S.B V ≤ 4 * tau V^3 := by
  have ht : S.mods.filter (· ∣ V) ⊆ monicDivisors05 V := by
    intro E hE
    obtain ⟨he,hd⟩ := mem_filter.mp hE
    exact (mem_monicDivisors05 hv.ne_zero).mpr ⟨(S.support E he).1,hd⟩
  calc
    S.B V ≤ ∑ E ∈ S.mods.filter (· ∣ V), (4 * tau V ^ 2) := by
      apply sum_le_sum
      intro E hE
      obtain ⟨he,hd⟩ := mem_filter.mp hE
      refine (le_abs_self _).trans ((S.coeff _ he).trans ?_)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (tau_nonneg E) (tau_dvd (S.support E he).1 hv hd) 2) (by norm_num)
    _ ≤ ∑ _E ∈ monicDivisors05 V, (4 * tau V ^ 2) :=
      sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; unfold tau; ring

def main (n d e : ℕ) (lam : ZMod 3) : ℝ :=
  ((3:ℝ)^n)⁻¹ * ∑ D ∈ countMonicBox d,
    ∑ M ∈ (countMonicBox e).filter (fun M => IsCoprime D M ∧ IsCoprime (D*M) h),
      ∑ f ∈ (countMonicBox n).filter (fun f => D ∣ f ∧ M ∣ C lam * f + h),
        S.B D * S.B (f /ₘ D) * S.B M * S.B ((C lam * f + h) /ₘ M)

end Sieve
end
end Chowla05.Selberg

/- SelbergPrime05 -/
/- The prime-pool argument refines Chowla02.primePool3_card by restricting the
   exceptional degrees to actual proper divisors of r. -/
namespace Chowla05.Selberg
open Chowla02 Finset Polynomial UniqueFactorizationMonoid
open scoped Classical
noncomputable section

theorem sharp_primes {r : ℕ} (hr : 0 < r) :
    3^r ≤ 3^(r/2+1) + (primePool3 r).card * r := by
  let K := GaloisField 3 r
  let _ : Fintype K := Fintype.ofFinite K
  let rootsOf := fun p : R3 => (p.aroots K).toFinset
  let g := fun k : ℕ => (X^(3^k) - X : R3)
  have hroot (p : R3) : (rootsOf p).card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
  let bad := (range (r/2+1)).biUnion (fun k => rootsOf (g k))
  let good := (primePool3 r).biUnion rootsOf
  have hb : bad.card ≤ ∑ k ∈ range (r/2+1), (3 : ℕ)^k := by
    refine card_biUnion_le.trans (sum_le_sum fun k _ => (hroot (g k)).trans ?_)
    by_cases h : k = 0
    · simp [g, h]
    · exact (natDegree_X_pow_sub_X (Nat.one_lt_pow h (by omega : 1 < 3))).le
  have hg : good.card ≤ (primePool3 r).card * r := by
    apply card_biUnion_le_card_mul
    intro p hp
    exact (hroot p).trans (primePool3_spec r p hp).2.2.le
  have hall : (univ : Finset K) ⊆ bad ∪ good := by
    intro x _
    let p : R3 := minpoly (ZMod 3) x
    have hx : IsIntegral (ZMod 3) x := Algebra.IsIntegral.isIntegral _
    have hpi : Irreducible p := minpoly.irreducible hx
    have hpx : aeval x p = 0 := minpoly.aeval _ _
    by_cases he : p.natDegree = r
    · have hp : p ∈ primePool3 r := by
        unfold primePool3
        exact mem_filter.mpr ⟨mem_image.mpr ⟨x, mem_univ _, rfl⟩, he⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨p, hp,
        Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hpi.ne_zero, hpx⟩)⟩)
    have hdiv : p.natDegree ∣ r := by
      refine hpi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr (minpoly.dvd _ _ ?_)
      have hc : Fintype.card K = 3^r := by
        rw [Fintype.card_eq_nat_card]; exact GaloisField.card 3 r hr.ne'
      rw [map_sub,map_pow,aeval_X,Nat.card_zmod,← hc, FiniteField.pow_card,sub_self]
    have hhalf : p.natDegree ≤ r/2 := by
      obtain ⟨k,hk⟩ := hdiv
      have h2 : 2 ≤ k := by
        by_contra! h
        interval_cases k <;> simp_all only [mul_zero,mul_one,lt_self_iff_false,not_true_eq_false]
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
        ((Nat.mul_le_mul_left _ h2).trans_eq hk.symm)
    have hd : p ∣ g p.natDegree := by
      simpa only [Nat.card_zmod, g] using
        hpi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl p.natDegree)
    have hn : g p.natDegree ≠ 0 :=
      X_pow_sub_X_ne_zero (Nat.one_lt_pow hpi.natDegree_pos.ne' (by decide : 1 < 3))
    exact mem_union_left _ (mem_biUnion.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le hhalf),
      Multiset.mem_toFinset.mpr
        (mem_aroots.mpr ⟨hn, aeval_eq_zero_of_dvd_aeval_eq_zero hd hpx⟩)⟩)
  have hc := (card_le_card hall).trans (card_union_le bad good)
  rw [card_univ, Fintype.card_eq_nat_card, show Nat.card K = 3^r from GaloisField.card 3 r hr.ne'] at hc
  have hs := geom_sum_mul_add (2:ℕ) (r/2+1)
  change (∑ i ∈ range (r/2+1), (3:ℕ)^i)*2+1 = 3^(r/2+1) at hs
  omega

def fresh (r : ℕ) (h : R3) := (primePool3 r).filter fun P => ¬ P ∣ h

theorem fresh_lower {n r Y : ℕ} (_hn : 0 < n) (hY : 0 < Y) (hyr : Y ≤ r) (hr : r ≤ n)
    (hsize : 8*(n+1)^3 ≤ 3^(Y/2)) {h : R3} (hh : h ≠ 0) (hh' : h.natDegree ≤ 2*n) :
    n*3^r ≤ (n+1)*(fresh r h).card*r := by
  let F := (primePool3 r).filter fun P => P ∣ h
  have hf : F ⊆ (normalizedFactors h).toFinset := by
    intro P hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    obtain ⟨h1,h2,_⟩ := primePool3_spec r P hm
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hh).mpr ⟨h2,h1,hd⟩)
  have hc : F.card ≤ 2*n :=
    (card_le_card hf).trans ((Multiset.toFinset_card_le _).trans (((divDegree hh 1 (by decide)).1).trans hh'))
  have hd : (primePool3 r).card = F.card + (fresh r h).card :=
    (card_filter_add_card_filter_not (s := primePool3 r) (fun P => P ∣ h)).symm
  have hs : 3^r ≤ 3^(r/2)*3 + 2*n*n + (fresh r h).card*r := by
    refine (sharp_primes (show 0 < r by omega)).trans ?_
    rw [hd,add_mul,pow_succ,add_assoc]
    exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul hc hr) _) _
  have he : (n+1)*(3^(r/2)*3+2*n*n) ≤ 3^r := by
    have ht := hsize.trans (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.div_le_div_right hyr))
    calc
      _ ≤ 3^(r/2)*(8*(n+1)^3) := by
        have hp : (1:ℕ) ≤ 3^(r/2) := Nat.one_le_pow _ _ (by decide)
        have hx := Nat.mul_le_mul_left ((n+1)*(2*n*n)) hp
        nlinarith [Nat.zero_le ((3:ℕ)^(r/2)*n^2), Nat.zero_le ((3:ℕ)^(r/2)*n^3)]
      _ ≤ 3^(r/2)*3^(r/2) := Nat.mul_le_mul_left _ ht
      _ ≤ 3^r := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hu := Nat.mul_le_mul_left (n+1) hs
  rw [Nat.mul_add,← Nat.mul_assoc] at hu
  nlinarith

end
end Chowla05.Selberg

/- SelbergSupply05 -/
namespace Chowla05.Selberg
open Chowla02 Finset Polynomial UniqueFactorizationMonoid
open scoped Classical
noncomputable section

variable {h : R3} {Y n j k : ℕ}

def Good (h : R3) (Y : ℕ) (a : R3) :=
  a.Monic ∧ Squarefree a ∧ IsCoprime a h ∧
  ∀ P : R3, Irreducible P → P ∣ a → Y ≤ P.natDegree

def level (h : R3) (Y k : ℕ) := (countMonicBox k).filter (Good h Y)

theorem level_mem {a : R3} : a ∈ level h Y k ↔ Good h Y a ∧ a.natDegree = k := by
  rw [level,mem_filter,countMonicBox_mem]
  exact ⟨fun z => ⟨z.2,z.1.2⟩,fun z => ⟨⟨z.1.1,z.2⟩,z.1⟩⟩

theorem Good.one (h : R3) (Y : ℕ) : Good h Y 1 :=
  ⟨monic_one,squarefree_one,isCoprime_one_left,fun _ hi hp =>
    False.elim (hi.not_isUnit (isUnit_of_dvd_one hp))⟩

theorem Good.step {a P : R3} {r : ℕ} (ha : Good h Y a) (hr : Y ≤ r)
    (hp : P ∈ fresh r (a*h)) : Good h Y (P*a) := by
  obtain ⟨hP, hn⟩ := mem_filter.mp hp
  obtain ⟨hp,hi,hd⟩ := primePool3_spec _ _ hP
  have hc := hi.coprime_iff_not_dvd.mpr hn
  refine ⟨hp.mul ha.1,squarefree_mul_iff.mpr
    ⟨hc.of_mul_right_left.isRelPrime,hi.squarefree,ha.2.1⟩,
    hc.of_mul_right_right.mul_left ha.2.2.1, ?_⟩
  intro Q hq hqa
  rcases hq.prime.dvd_or_dvd hqa with h1|h2
  · obtain hu|hu := hi.dvd_iff.mp h1
    · exact False.elim (hq.not_isUnit hu)
    exact hr.trans (hd.ge.trans (natDegree_le_of_dvd hu.dvd hq.ne_zero))
  exact ha.2.2.2 Q hq h2

private theorem prime_degree {a : R3} (ha : Good h Y a) :
    (∑ P ∈ (normalizedFactors a).toFinset, P.natDegree) = a.natDegree := by
  have hh := (squarefree_iff_nodup_normalizedFactors ha.1.ne_zero).mp ha.2.1
  change (Multiset.map natDegree (normalizedFactors a).toFinset.val).sum = _
  rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hh,divDegree_sum]

theorem level_step (hy : Y ≤ k) :
    (∑ t ∈ range (k-Y+1), ∑ a ∈ level h Y t,
      (fresh (k-t) (a*h)).card * (k-t)) ≤ (level h Y k).card * k := by
  let s := (range (k-Y+1)).sigma fun t =>
    (level h Y t).sigma fun a => fresh (k-t) (a*h)
  let u := (level h Y k).sigma fun a => (normalizedFactors a).toFinset
  let f := fun z : Σ _ : ℕ, Σ _ : R3, R3 => (⟨z.2.2 * z.2.1, z.2.2⟩ : Σ _ : R3, R3)
  have mem (z : Σ _ : ℕ, Σ _ : R3, R3) (hz : z ∈ s) : f z ∈ u := by
    rcases z with ⟨t,a,P⟩
    obtain ⟨ht,hz⟩ := mem_sigma.mp hz
    obtain ⟨ha,hp⟩ := mem_sigma.mp hz
    obtain ⟨h1,h2⟩ := level_mem.mp ha
    have hd : t < k-Y+1 := mem_range.mp ht
    obtain ⟨hm,hi,he⟩ := primePool3_spec _ _ (mem_filter.mp hp).1
    change a.natDegree = t at h2
    change P.natDegree = k-t at he
    have hg := h1.step (by omega : Y ≤ k-t) hp
    exact mem_sigma.mpr ⟨level_mem.mpr ⟨hg, by
      change (P*a).natDegree = k
      rw [hm.natDegree_mul h1.1,he,h2]; omega⟩, Multiset.mem_toFinset.mpr
        ((Polynomial.mem_normalizedFactors_iff hg.1.ne_zero).mpr ⟨hi,hm,dvd_mul_right _ _⟩)⟩
  have inj : Set.InjOn f s := by
    rintro ⟨t,a,P⟩ hz ⟨t',b,Q⟩ hw he
    obtain ⟨ha,hp⟩ := mem_sigma.mp (mem_sigma.mp hz).2
    obtain ⟨hb,_⟩ := mem_sigma.mp (mem_sigma.mp hw).2
    have hne := (primePool3_spec _ _ (mem_filter.mp hp).1).1.ne_zero
    have e₁ := congrArg Sigma.fst he
    have e₂ := congrArg (fun z : Σ _ : R3, R3 => z.2) he
    change P*a = Q*b at e₁
    change P = Q at e₂
    subst Q
    have e := mul_left_cancel₀ hne e₁
    subst b
    have et : t = t' := (level_mem.mp ha).2.symm.trans (level_mem.mp hb).2
    subst t'
    rfl
  calc
    _ = ∑ z ∈ s.image f, z.2.natDegree := by
      rw [sum_image inj]
      unfold s
      rw [sum_sigma]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_sigma]
      refine sum_congr rfl fun a _ => ?_
      rw [← Nat.nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun P hp =>
        (primePool3_spec _ _ (mem_filter.mp hp).1).2.2.symm
    _ ≤ ∑ z ∈ u, z.2.natDegree := by
      refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr mem) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      unfold u
      rw [sum_sigma,← Nat.nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun a ha => (prime_degree (level_mem.mp ha).1).trans (level_mem.mp ha).2

theorem level_many (hn : 0 < n) (hY : 0 < Y) (hsize : 8*(n+1)^3 ≤ 3^(Y/2))
    (hh : h ≠ 0) (hd : h.natDegree ≤ n) {k : ℕ} (hyk : Y ≤ k) (hk : k ≤ n) :
    3^k ≤ 4*Y*(level h Y k).card := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let T := Icc Y (k-Y)
    let F := fun t => 4*Y*((n+1)*(∑ a ∈ level h Y t,
      (fresh (k-t) (a*h)).card * (k-t)))
    have hF (t : ℕ) (ht : t ≤ k-Y) :
        4*Y*((level h Y t).card*(n*3^(k-t))) ≤ F t := by
      unfold F
      refine Nat.mul_le_mul_left _ ?_
      rw [mul_sum, ← Nat.nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun a ha => ?_
      obtain ⟨hu,he⟩ := level_mem.mp ha
      rw [← Nat.mul_assoc]
      exact fresh_lower hn hY (by omega) (by omega) hsize (mul_ne_zero hu.1.ne_zero hh)
        (by rw [natDegree_mul hu.1.ne_zero hh,he]; omega)
    have hz : 4*Y*(n*3^k) ≤ F 0 := by
      have h0 : (1:R3) ∈ level h Y 0 := level_mem.mpr ⟨Good.one _ _,natDegree_one⟩
      have h1 : 1 ≤ (level h Y 0).card := card_pos.mpr ⟨1,h0⟩
      exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h1)).trans (hF 0 (Nat.zero_le _))
    have hp (t : ℕ) (ht : t ∈ T) : n*3^k ≤ F t := by
      obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp ht
      calc
        _ = 3^t*(n*3^(k-t)) := by
          rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (by omega : t ≤ k)]
        _ ≤ _ := (Nat.mul_le_mul_right _ (ih t (by omega) ht₁ (by omega))).trans
          (by rw [Nat.mul_assoc]; exact hF t ht₂)
    have ht : 0 ∉ T := fun h0 => (Nat.not_le_of_gt hY) (mem_Icc.mp h0).1
    have hs : insert 0 T ⊆ range (k-Y+1) := by
      intro t h
      rcases mem_insert.mp h with rfl|h
      · exact mem_range.mpr (by omega)
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp h).2)
    have hc : (n+1)*k ≤ (4*Y+T.card)*n := by
      have hu : k+1 ≤ 4*Y+T.card := by
        unfold T
        rw [Nat.card_Icc]
        omega
      refine le_trans (b := (k+1)*n) (by nlinarith) (Nat.mul_le_mul_right _ hu)
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (n+1)*k by exact Nat.mul_pos (by omega) (by omega))
    calc
      _ ≤ (4*Y+T.card)*n*3^k := Nat.mul_le_mul_right _ hc
      _ = 4*Y*(n*3^k) + ∑ _t ∈ T, n*3^k := by rw [sum_const,smul_eq_mul]; ring
      _ ≤ ∑ t ∈ insert 0 T, F t := by
        rw [sum_insert ht]; exact Nat.add_le_add hz (sum_le_sum hp)
      _ ≤ ∑ t ∈ range (k-Y+1), F t := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
      _ ≤ 4*Y*((n+1)*((level h Y k).card * k)) := by
        unfold F
        rw [← mul_sum, ← mul_sum]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (level_step hyk))
      _ = _ := by ring

end
end Chowla05.Selberg
