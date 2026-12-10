import Mathlib
open Finset
namespace LiuChen
noncomputable def marked (z : ℝ) (v : ℕ → ℝ) (m : ℕ) :=
  ∑ q ∈ m.primeFactors.filter (fun q : ℕ => z ≤ (q:ℝ)),(1-v q)*(1+(if q^2∣m then 1 else 0))
theorem mark0 {z : ℝ} {v : ℕ→ℝ} (hv : ∀ p,0 ≤ v p ∧ v p ≤ 1) (m) : 0 ≤ marked z v m := by
  apply sum_nonneg; intro p _
  exact mul_nonneg (sub_nonneg.mpr (hv p).2) (by split_ifs <;> norm_num)
theorem factorsCase {z y : ℝ} {v : ℕ→ℝ} {m : ℕ} (hm:0 < m) (hy:0 < y) (small:(m:ℝ) < y^3)
    (hv : ∀ p,0 ≤ v p ∧ v p ≤ 1) (hv0 : ∀ p:ℕ,(p:ℝ) < y → v p=0)
    (sift : ∀ p∈m.primeFactorsList,z ≤ (p:ℝ)) (long : 2 < m.primeFactorsList.length) :
    2 ≤ marked z v m ∨ (∃ r:ℕ,r.Prime ∧ y ≤ (r:ℝ) ∧ r^2∣m) ∨
      ∃ q r s : ℕ,q.Prime ∧ r.Prime ∧ s.Prime ∧ z ≤ (q:ℝ) ∧ y ≤ (r:ℝ) ∧ y ≤ (s:ℝ) ∧ r≠s ∧
        q*r*s=m ∧ 1-marked z v m/2 ≤ v r*v s/2 := by
  classical
  obtain ⟨q,r,s,t,rep⟩ : ∃ q r s t, m.primeFactorsList=q::r::s::t := by
    generalize h : m.primeFactorsList=l at long ⊢
    cases l with
    | nil => simp at long
    | cons q l => cases l with
      | nil => simp at long
      | cons r l => cases l with
        | nil => simp at long
        | cons s t => exact ⟨q,r,s,t,rfl⟩
  have qmem : q∈m.primeFactorsList := by simp [rep]
  have rmem : r∈m.primeFactorsList := by simp [rep]
  have smem : s∈m.primeFactorsList := by simp [rep]
  have qp := Nat.prime_of_mem_primeFactorsList qmem
  have rp := Nat.prime_of_mem_primeFactorsList rmem
  have sp := Nat.prime_of_mem_primeFactorsList smem
  have sorted := (Nat.primeFactorsList_sorted m).pairwise
  rw [rep] at sorted
  have qr : q ≤ r := (List.pairwise_cons.mp sorted).1 r (by simp)
  have rs : r ≤ s := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 s (by simp)
  let J := m.primeFactors.filter fun q:ℕ => z ≤ (q:ℝ)
  let w : ℕ → ℝ := fun p => (1-v p)*(1+(if p^2∣m then 1 else 0))
  have inside {p : ℕ} (h : p∈m.primeFactorsList) : p∈J :=
    mem_filter.mpr ⟨Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr h,sift p h⟩
  have wlo (p) : 1-v p ≤ w p := by
    dsimp only [w]; split_ifs <;> nlinarith [(hv p).2]
  have wpos (p) : 0 ≤ w p := (sub_nonneg.mpr (hv p).2).trans (wlo p)
  have prod := Nat.prod_primeFactorsList hm.ne'
  rw [rep] at prod
  simp only [List.prod_cons] at prod
  have addset (S : Finset ℕ) (hS : S⊆J) : ∑ p ∈ S,w p ≤ marked z v m :=
    sum_le_sum_of_subset_of_nonneg hS (fun p _ _ => wpos p)
  by_cases ry : (r:ℝ) < y
  · left
    have zr := hv0 r ry
    have zq := hv0 q ((show (q:ℝ) ≤ r by exact_mod_cast qr).trans_lt ry)
    by_cases eq : q=r
    · subst r
      have sq : q^2∣m := ⟨s*t.prod,by rw [←prod]; ring⟩
      have bound := single_le_sum (s:=J) (f:=w) (fun p _ => wpos p) (inside qmem)
      change _≤∑ p ∈ J,w p
      norm_num [w,zq,sq] at bound ⊢
      exact bound
    · have bound := addset {q,r} (by intro p hp; simp only [mem_insert,mem_singleton] at hp; rcases hp with rfl|rfl; exact inside qmem; exact inside rmem)
      simp only [sum_insert (show q∉({r}:Finset ℕ) by simpa using eq),sum_singleton] at bound
      linarith [wlo q,wlo r]
  · have ry' := le_of_not_gt ry
    have sy : y ≤ (s:ℝ) := ry'.trans (by exact_mod_cast rs)
    have cubic {a b c : ℕ} (ha : y ≤ (a:ℝ)) (hb : y ≤ (b:ℝ)) (hc : y ≤ (c:ℝ)) (dvd : a*b*c∣m) : False := by
      have lb := mul_le_mul (mul_le_mul ha hb hy.le (Nat.cast_nonneg _)) hc hy.le (by positivity : 0 ≤ (a:ℝ)*(b:ℝ))
      have ub : ((a:ℝ)*b*c) ≤ m := by exact_mod_cast Nat.le_of_dvd hm dvd
      nlinarith only [lb,ub,small]
    have emp : t=[] := by
      cases t with
      | nil => rfl
      | cons u tl =>
        exfalso
        have su : s ≤ u := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).2).1 u (by simp)
        apply cubic ry' sy (sy.trans (show (s:ℝ) ≤ u by exact_mod_cast su))
        refine ⟨q*tl.prod,?_⟩
        rw [←prod,List.prod_cons]; ring
    subst t
    simp only [List.prod_nil,mul_one] at prod
    have mrep : q*r*s=m := by rw [←prod]; ring
    have qy : (q:ℝ) < y := lt_of_not_ge (fun h => cubic h ry' sy (mrep ▸ dvd_refl _))
    by_cases eq : r=s
    · right; left; subst s
      exact ⟨r,rp,ry',q,by rw [←mrep]; ring⟩
    · right; right
      refine ⟨q,r,s,qp,rp,sp,sift _ qmem,ry',sy,eq,mrep,?_⟩
      have qnr : q≠r := by rintro rfl; linarith
      have qns : q≠s := by rintro rfl; linarith
      have bound := addset {q,r,s} (by
        intro p hp
        simp only [mem_insert,mem_singleton] at hp
        rcases hp with rfl|rfl|rfl; exact inside qmem; exact inside rmem; exact inside smem)
      simp [eq,qnr,qns] at bound
      have zq := hv0 q qy
      nlinarith only [bound,wlo q,wlo r,wlo s,zq,mul_nonneg (sub_nonneg.mpr (hv r).2) (sub_nonneg.mpr (hv s).2)]
end LiuChen
open Finset
namespace LiuChen
noncomputable def prob (t : ℝ) : ℝ := if t∈Set.Icc (0:ℝ) 1 then (3/5)*t^2*(1-t) else 0
noncomputable def peak : ℝ := 4/45
theorem probBd (t) : 0 ≤ prob t ∧ prob t ≤ peak := by
  unfold prob peak
  split_ifs with h
  · obtain ⟨lo,hi⟩ := h
    constructor
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr hi)
    · nlinarith only [mul_nonneg (sq_nonneg (t-2/3)) (show 0 ≤ t+1/3 by linarith)]
  · norm_num
def I (N : ℕ) := Ico 1 N
def primes (N : ℕ) := (Icc 2 N).filter Nat.Prime
def counted (N : ℕ) := (primes N).filter fun p => 2 ≤ N-p ∧ (N-p).primeFactorsList.length ≤ 2
noncomputable def good (N b : ℕ) : ℝ := if b∈counted N then 1 else 0
def unitErr (N b : ℕ) : ℝ := if b=N-1 then 1 else 0
noncomputable def roots (N : ℕ) := (Ioc 0 ⌊Real.sqrt (N:ℝ)⌋₊).filter Nat.Prime
noncomputable def squareErr (N b : ℕ) : ℝ := ∑ p∈roots N,if p^2=b then Real.log p else 0
noncomputable def repeatErr (N : ℕ) (y : ℝ) (b : ℕ) : ℝ :=
  ∑ r ∈ Icc ⌈y⌉₊ N,if r^2∣N-b then (1:ℝ) else 0
theorem good0 (N b) : 0 ≤ good N b := by unfold good; split_ifs <;> norm_num
theorem unit0 (N b) : 0 ≤ unitErr N b := by unfold unitErr; split_ifs <;> norm_num
theorem repeat0 (N y b) : 0 ≤ repeatErr N y b := sum_nonneg fun _ _ => by split_ifs <;> norm_num
theorem rootLog {p N : ℕ} (h:p∈roots N) : 0 ≤ Real.log p :=
  Real.log_nonneg (by exact_mod_cast (mem_filter.mp h).2.one_lt.le)
theorem square0 (N b) : 0 ≤ squareErr N b := sum_nonneg fun p hp => by split_ifs; exact rootLog hp; rfl
theorem goodSum (N : ℕ) : ∑ b∈I N,good N b ≤ ((counted N).card:ℝ) := by
  unfold good
  rw [←sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast card_le_card (show ((I N).filter (·∈counted N))⊆counted N from fun b hb => (mem_filter.mp hb).2)
theorem unitSum (N : ℕ) : ∑ b∈I N,unitErr N b ≤ 1 := by
  simp only [unitErr,sum_ite_eq',ite_true]
  split_ifs <;> norm_num
theorem squareSum (N : ℕ) : ∑ b∈I N,squareErr N b ≤ Real.log 4*Real.sqrt (N:ℝ) := by
  unfold squareErr
  rw [sum_comm]
  apply le_trans ?_ (Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg _))
  change _≤∑ p∈roots N,Real.log p
  apply sum_le_sum; intro p hp
  rw [sum_ite_eq]
  split_ifs; exact le_rfl; exact rootLog hp
theorem squarePay {p b N : ℕ} (hp:p.Prime) (hs:p^2=b) (hb:b ≤ N) :
    Real.log p ≤ squareErr N b := by
  have bound : (p:ℝ) ≤ Real.sqrt (N:ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hs.le.trans hb)
  have mem : p∈roots N := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,Nat.le_floor bound⟩,hp⟩
  have h := single_le_sum (s:=roots N) (f:=fun r:ℕ => if r^2=b then Real.log (r:ℝ) else 0)
    (fun r hr => by split_ifs; exact rootLog hr; rfl) mem
  simpa only [squareErr,hs,ite_true] using h
theorem repeatPay {N b r : ℕ} {y : ℝ} (hry:y ≤ (r:ℝ)) (hrN:r ≤ N) (hd:r^2∣N-b) :
    1 ≤ repeatErr N y b := by
  have mem : r∈Icc ⌈y⌉₊ N := mem_Icc.mpr ⟨Nat.ceil_le.mpr hry,hrN⟩
  have h := single_le_sum (s:=Icc ⌈y⌉₊ N) (f:=fun u : ℕ => if u^2∣N-b then (1:ℝ) else 0)
    (fun _ _ => by split_ifs <;> norm_num) mem
  simpa only [repeatErr,hd,ite_true] using h
theorem sqTail (K N : ℕ) (hk : 2 ≤ K) : (∑ p ∈ Icc K N,1/(p:ℝ)^2) ≤ 1/((K:ℝ)-1) := by
  have lo : (2:ℝ) ≤ K := by exact_mod_cast hk
  have step (p : ℕ) (hp : 2 ≤ p) : 1/(p:ℝ)^2 ≤ 1/((p:ℝ)-1)-1/(p:ℝ) := by
    have h : (2:ℝ) ≤ p := by exact_mod_cast hp
    have h' : 0 < (p:ℝ)-1 := by linarith
    have h0 : 0 < (p:ℝ) := by linarith
    field_simp; nlinarith
  by_cases h : K ≤ N
  · suffices (∑ p ∈ Icc K N,1/(p:ℝ)^2) ≤ 1/((K:ℝ)-1)-1/(N:ℝ) by linarith [one_div_nonneg.mpr (Nat.cast_nonneg N : (0:ℝ) ≤ _)]
    induction N,h using Nat.le_induction with
    | base => simpa using step K hk
    | succ n hn ih =>
      have st := step (n+1) (by omega)
      rw [sum_Icc_succ_top (by omega)]
      push_cast at st ⊢
      rw [add_sub_cancel_right] at st
      linarith
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge h),sum_empty]; exact one_div_nonneg.mpr (by linarith)
theorem repeatSum (N : ℕ) (y : ℝ) (hy : 2 < y) : ∑ b∈I N,repeatErr N y b ≤ (N:ℝ)/(y-1) := by
  let K := ⌈y⌉₊
  have yK : y ≤ (K:ℝ) := Nat.le_ceil y
  have hK : 2 ≤ K := by exact_mod_cast (show (2:ℝ) ≤ K by linarith)
  have oneR (r : ℕ) (hr:r∈Icc K N) :
      (∑ b∈I N,if r^2∣N-b then (1:ℝ) else 0) ≤ (N:ℝ)*(1/(r:ℝ)^2) := by
    rw [←sum_filter]; simp only [sum_const,nsmul_eq_mul,mul_one]
    have count : ((I N).filter (fun b => r^2∣N-b)).card ≤ N/r^2 := by
      rw [←Nat.Ioc_filter_dvd_card_eq_div]
      apply card_le_card_of_injOn (fun b => N-b)
      · intro b hb
        obtain ⟨hi,hd⟩ := mem_filter.mp hb
        have ⟨_,hlt⟩ := mem_Ico.mp hi
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨show 0 < N-b by omega,Nat.sub_le N b⟩,hd⟩
      · intro a ha b hb eq
        have ha' := (mem_Ico.mp (mem_filter.mp ha).1).2
        have hb' := (mem_Ico.mp (mem_filter.mp hb).1).2
        dsimp only at eq; omega
    have rp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by have := (mem_Icc.mp hr).1; omega)
    have divbd := Nat.div_mul_le_self N (r^2)
    apply (show (((I N).filter (fun b => r^2∣N-b)).card:ℝ) ≤ (N/r^2:ℕ) by exact_mod_cast count).trans
    rw [←div_eq_mul_one_div,(le_div_iff₀ (sq_pos_of_pos rp))]
    exact_mod_cast divbd
  unfold repeatErr
  rw [sum_comm]
  calc
    _ ≤ ∑ r∈Icc K N,(N:ℝ)*(1/(r:ℝ)^2) := sum_le_sum oneR
    _ ≤ (N:ℝ)*(1/((K:ℝ)-1)) := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (sqTail _ _ hK) (Nat.cast_nonneg N)
    _ ≤ _ := by
      rw [←div_eq_mul_one_div]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by linarith) (by linarith)
end LiuChen
open Finset
namespace LiuChen
abbrev Triple := ℕ × ℕ × ℕ
def product (t : Triple) := t.1*t.2.1*t.2.2
noncomputable def bucket (N : ℕ) (z : ℝ) := (primes N).filter fun (p:ℕ) => z ≤ (p:ℝ)
noncomputable def triples (N : ℕ) (z y : ℝ) := bucket N z ×ˢ (bucket N y ×ˢ bucket N y)
noncomputable def weight (N : ℕ) (v U : ℕ→ℝ) (t : Triple) :=
  prob (1-(product t:ℝ)/(N:ℝ))*v t.2.1*v t.2.2*U (N-product t)
noncomputable def mass (N : ℕ) (z y : ℝ) (v U : ℕ→ℝ) :=
  ∑ t∈triples N z y,if product t < N then weight N v U t else 0
noncomputable def row (N b : ℕ) (z y : ℝ) (v U : ℕ→ℝ) :=
  ∑ t∈triples N z y,if product t < N ∧ b=N-product t then weight N v U t else 0
theorem w0 {N} {v U:ℕ→ℝ} (hv:∀ n,0 ≤ v n) (hU:∀ n,0 ≤ U n) (t) : 0 ≤ weight N v U t :=
  mul_nonneg (mul_nonneg (mul_nonneg (probBd _).1 (hv _)) (hv _)) (hU _)
theorem row0 {N b z y} {v U:ℕ→ℝ} (hv:∀ n,0 ≤ v n) (hU:∀ n,0 ≤ U n) : 0 ≤ row N b z y v U :=
  sum_nonneg fun t _ => by split_ifs; exact w0 hv hU t; rfl
theorem sumRow (N : ℕ) (z y : ℝ) {v U : ℕ→ℝ} (hv:∀ n,0 ≤ v n) (hU:∀ n,0 ≤ U n) :
    ∑ b∈I N,row N b z y v U ≤ mass N z y v U := by
  unfold row mass
  rw [sum_comm]
  apply sum_le_sum; intro t _
  by_cases ht : product t < N
  · simp only [ht,true_and,ite_true,sum_ite_eq']
    split_ifs; rfl; exact w0 hv hU _
  · simp [ht]
theorem massNested (N : ℕ) (z y : ℝ) (v U : ℕ→ℝ) :
    mass N z y v U = ∑ q∈bucket N z,∑ r∈bucket N y,∑ s∈bucket N y,
      if q*r*s < N then prob (1-((q*r*s:ℕ):ℝ)/(N:ℝ))*v r*v s*U (N-q*r*s) else 0 := by
  classical
  simp only [mass,triples,sum_product,product,weight]
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro s _
  by_cases h : q*r*s < N <;> simp [h]
theorem rowPay {N b q r s : ℕ} {z y : ℝ} {v U : ℕ→ℝ}
    (hb:b∈I N) (hq:q∈bucket N z) (hr:r∈bucket N y) (hs:s∈bucket N y)
    (ne:r≠s) (he:q*r*s=N-b) (hv:∀ n,0 ≤ v n) (hU:∀ n,0 ≤ U n) (Ub:1 ≤ U b) :
    2*(prob ((b:ℝ)/(N:ℝ))*v r*v s) ≤ row N b z y v U := by
  let t : Triple := (q,r,s)
  let u : Triple := (q,s,r)
  have tne : t≠u := fun h => ne (congrArg (fun x:Triple => x.2.1) h)
  have et : product t=N-b := he
  have eu : product u=N-b := by change q*s*r=N-b; rw [←he]; ring
  obtain ⟨hb1,hbN⟩ := mem_Ico.mp hb
  have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have angle : 1-((N-b:ℕ):ℝ)/(N:ℝ)=(b:ℝ)/(N:ℝ) := by
    rw [Nat.cast_sub hbN.le]; field_simp; ring
  let v0 := fun x:Triple => if product x < N ∧ b=N-product x then weight N v U x else 0
  let a := prob ((b:ℝ)/(N:ℝ))*v r*v s
  have pos : 0 ≤ a := mul_nonneg (mul_nonneg (probBd _).1 (hv _)) (hv _)
  have nt : N-(N-b)=b := by omega
  have nlt : N-b < N := by omega
  have e1 : v0 t=a*U b := by
    dsimp only [v0]; rw [et,if_pos ⟨nlt,nt.symm⟩]; simp only [weight,et,angle,nt,t,a]
  have e2 : v0 u=a*U b := by
    dsimp only [v0]; rw [eu,if_pos ⟨nlt,nt.symm⟩]; simp only [weight,eu,angle,nt,u,a]; ring
  have sub : ({t,u}:Finset Triple)⊆triples N z y := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact mem_product.mpr ⟨hq,mem_product.mpr ⟨hr,hs⟩⟩
    · exact mem_product.mpr ⟨hq,mem_product.mpr ⟨hs,hr⟩⟩
  have pay := sum_le_sum_of_subset_of_nonneg (f:=v0) sub (fun x _ _ => by dsimp only [v0]; split_ifs; exact w0 hv hU x; rfl)
  rw [sum_insert (by simpa using tne : t∉({u}:Finset Triple)),sum_singleton,e1,e2] at pay
  change 2*a ≤ ∑ x∈triples N z y,v0 x
  nlinarith only [pay,le_mul_of_one_le_right pos Ub]
end LiuChen
open Finset
namespace LiuChen
noncomputable def source (N : ℕ) (Y : ℝ) (b : ℕ) :=
  let p := b.minFac
  if p.Prime ∧ Y < (p:ℝ) ∧ ¬p∣N ∧ b=p^(b.factorization p) then Real.log (p:ℝ) else 0
def Sift (N b : ℕ) (z : ℝ) := ∀ p∈primes N,2 < p → (p:ℝ) < z → ¬p∣N → ¬p∣N-b
noncomputable def direct (N b : ℕ) (z Y : ℝ) (v : ℕ→ℝ) : ℝ := by
  classical
  exact source N Y b*prob ((b:ℝ)/N)*(if Sift N b z then 1-marked z v (N-b)/2 else 0)
noncomputable def cost (N b : ℕ) (z y : ℝ) (v U : ℕ→ℝ) : ℝ :=
  let L := Real.log N
  peak*L*good N b + peak*L*unitErr N b + peak*L*repeatErr N y b +
    peak*squareErr N b + L/4*row N b z y v U
theorem directBound {N b : ℕ} {z y Y : ℝ} {v U : ℕ→ℝ}
    (hN:4 ≤ N) (even:Even N) (hz:2 < z) (hzy:z < y) (hyY:y < Y) (cube:(N:ℝ) < y^3)
    (hv:∀ p,0 ≤ v p ∧ v p ≤ 1) (hv0:∀ p:ℕ,(p:ℝ) < y → v p=0) (hU:∀ n,0 ≤ U n)
    (hU1:∀ p:ℕ,p.Prime → Y < (p:ℝ) → 1 ≤ U p) (hb:b∈I N) :
    direct N b z Y v ≤ cost N b z y v U := by
  classical
  let L := Real.log (N:ℝ)
  let W := prob ((b:ℝ)/N)
  have Wbd := probBd ((b:ℝ)/N)
  change 0 ≤ W ∧ W ≤ peak at Wbd
  have L0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have P0 : 0 ≤ peak := by norm_num [peak]
  have PL := mul_nonneg P0 L0
  have g0 := mul_nonneg PL (good0 N b)
  have u0 := mul_nonneg PL (unit0 N b)
  have r0 := mul_nonneg PL (repeat0 N y b)
  have s0 := mul_nonneg P0 (square0 N b)
  have t0 := mul_nonneg (div_nonneg L0 (by norm_num : (0:ℝ) ≤ 4)) (row0 (N:=N) (b:=b) (z:=z) (y:=y) (fun p => (hv p).1) hU)
  have nonneg : 0 ≤ cost N b z y v U := by unfold cost; change 0 ≤ peak*L*_+peak*L*_+peak*L*_+peak*_+L/4*_; linarith only [g0,u0,r0,s0,t0]
  by_cases ns : ¬Sift N b z
  · simpa only [direct,if_neg ns,mul_zero] using nonneg
  have sieve := not_not.mp ns
  rw [direct,if_pos sieve]
  let p := b.minFac
  by_cases no : ¬(p.Prime ∧ Y < (p:ℝ) ∧ ¬p∣N ∧ b=p^(b.factorization p))
  · simpa only [show source N Y b=0 from if_neg no,zero_mul] using nonneg
  have hs := not_not.mp no
  rw [show source N Y b=Real.log (p:ℝ) from if_pos hs]
  have ⟨hp,py,pN,power⟩ := hs
  have ⟨bpos,bN⟩ := mem_Ico.mp hb
  have mp : 0 < N-b := by omega
  have log0 := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.one_lt.le)
  have logL : Real.log p ≤ L := Real.log_le_log (by exact_mod_cast hp.pos)
    (by exact_mod_cast (Nat.minFac_le bpos).trans bN.le)
  have coeff : 1-marked z v (N-b)/2 ≤ 1 := by linarith [mark0 hv (N-b) (z:=z)]
  have simple : Real.log p*W*(1-marked z v (N-b)/2) ≤ peak*L := by
    apply (mul_le_of_le_one_right (mul_nonneg log0 Wbd.1) coeff).trans
    exact (mul_le_mul logL Wbd.2 Wbd.1 L0).trans_eq (mul_comm _ _)
  change Real.log p*W*(1-marked z v (N-b)/2) ≤ peak*L*good N b +peak*L*unitErr N b+
    peak*L*repeatErr N y b+peak*squareErr N b+L/4*row N b z y v U
  have e2 : b.factorization p ≤ 2 := by
    by_contra! e3
    have hn := calc
      p^3 ≤ p^(b.factorization p) := Nat.pow_le_pow_right hp.pos e3
      _ = b := power.symm
    have hl : y^3 ≤ (p:ℝ)^3 := pow_le_pow_left₀ (by linarith) (by linarith) _
    have hu : (p:ℝ)^3 ≤ N := by exact_mod_cast hn.trans bN.le
    linarith
  rcases (show b.factorization p=0 ∨ b.factorization p=1 ∨ b.factorization p=2 by omega) with e|e|e
  · rw [e,pow_zero] at power
    have bad : p=1 := by change b.minFac=1; simp [power]
    exact False.elim (hp.ne_one bad)
  · rw [e,pow_one] at power
    have bp : b.Prime := power ▸ hp
    have nbd : ¬b∣N := power ▸ pN
    have Ub := hU1 b bp (power ▸ py)
    by_cases unit : N-b=1
    · have eu : unitErr N b=1 := if_pos (by omega)
      rw [eu,mul_one]; linarith only [simple,g0,r0,s0,t0]
    have m2 : 2 ≤ N-b := by omega
    by_cases len : (N-b).primeFactorsList.length ≤ 2
    · have gb : good N b=1 := if_pos (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨bp.two_le,bN.le⟩,bp⟩,m2,len⟩)
      rw [gb,mul_one]; linarith only [simple,u0,r0,s0,t0]
    have sift : ∀ q∈(N-b).primeFactorsList,z ≤ (q:ℝ) := by
      intro q hq
      have qp := Nat.prime_of_mem_primeFactorsList hq
      have qd := Nat.dvd_of_mem_primeFactorsList hq
      have qN : ¬q∣N := by
        intro qN
        have dd := Nat.dvd_sub qN qd
        rw [show N-(N-b)=b by omega] at dd
        have eq : q=b := (Nat.dvd_prime bp).mp dd |>.resolve_left qp.ne_one
        exact nbd (eq ▸ qN)
      have q2 : q≠2 := by rintro rfl; exact qN (even_iff_two_dvd.mp even)
      have qlt : 2 < q := lt_of_le_of_ne qp.two_le (Ne.symm q2)
      have qmem : q∈primes N := mem_filter.mpr ⟨mem_Icc.mpr ⟨qp.two_le,(Nat.le_of_mem_primeFactorsList hq).trans (Nat.sub_le ..)⟩,qp⟩
      exact le_of_not_gt (fun h => sieve q qmem qlt h qN qd)
    have th := factorsCase mp (show 0 < y by linarith) (lt_of_le_of_lt (by exact_mod_cast Nat.sub_le N b) cube) hv hv0 sift (lt_of_not_ge len)
    rcases th with hm|⟨r,rp,ry,rd⟩|⟨q,r,s,qp,rp,sp,qz,ry,sy,rne,prod,vc⟩
    · have negative := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg log0 Wbd.1) (show 1-marked z v (N-b)/2 ≤ 0 by linarith)
      linarith only [negative,g0,u0,r0,s0,t0]
    · have divr : r∣N-b := (dvd_pow_self r (by decide : 2≠0)).trans rd
      have charge := repeatPay ry ((Nat.le_of_dvd mp divr).trans (Nat.sub_le ..)) rd
      have extra := le_mul_of_one_le_right PL charge
      linarith only [simple,extra,g0,u0,s0,t0]
    · have bucketMem {p:ℕ} {a:ℝ} (hp:p.Prime) (h:a ≤ (p:ℝ)) (d:p∣N-b) : p∈bucket N a :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,(Nat.le_of_dvd mp d).trans (Nat.sub_le ..)⟩,hp⟩,h⟩
      have qd : q∣N-b := prod ▸ (dvd_mul_right q r).trans (dvd_mul_right (q*r) s)
      have rd : r∣N-b := prod ▸ (dvd_mul_left r q).trans (dvd_mul_right (q*r) s)
      have sd : s∣N-b := prod ▸ dvd_mul_left s (q*r)
      have charge := rowPay hb (bucketMem qp qz qd) (bucketMem rp ry rd) (bucketMem sp sy sd)
        rne prod (fun n => (hv n).1) hU Ub
      change 2*(W*v r*v s) ≤ row N b z y v U at charge
      have term := mul_le_mul_of_nonneg_left vc (mul_nonneg log0 Wbd.1)
      have cap := mul_le_mul_of_nonneg_right logL (mul_nonneg (mul_nonneg Wbd.1 (hv r).1) (hv s).1)
      have budget := mul_le_mul_of_nonneg_left charge L0
      nlinarith only [term,cap,budget,g0,u0,r0,s0]
  · rw [e] at power
    have pay := mul_le_mul_of_nonneg_left (squarePay hp power.symm bN.le) P0
    have bound := (mul_le_of_le_one_right (mul_nonneg log0 Wbd.1) coeff).trans
      (mul_le_mul_of_nonneg_left Wbd.2 log0)
    linarith only [pay,bound,g0,u0,r0,t0]
end LiuChen
open LiuChen Finset
theorem Conjectures.Goldbach.AlpogeLiuChenPositiveSwitching : (by
  classical
  exact
    let WA := fun t : ℝ => if t ∈ Set.Icc (0 : ℝ) 1 then (3/5)*t^2*(1-t) else 0
    let WB := fun t : ℝ => WA (1-t)
    let P : ℝ := 4/45
    let primes := fun N : ℕ => (Finset.Icc 2 N).filter Nat.Prime
    let R2 := fun (N : ℕ) => (((primes N).filter (fun p =>
      2 ≤ N-p ∧ (N-p).primeFactorsList.length ≤ 2)).card : ℝ)
    let source := fun (N : ℕ) (Y : ℝ) (b : ℕ) =>
      let p := b.minFac
      if p.Prime ∧ Y < (p : ℝ) ∧ ¬p ∣ N ∧ b = p^(b.factorization p)
      then Real.log (p : ℝ) else 0
    let marks := fun (z : ℝ) (v : ℕ → ℝ) (m : ℕ) =>
      ∑ q ∈ m.primeFactors.filter (fun (q : ℕ) => z ≤ (q : ℝ)),
        (1-v q)*(1+(if q^2 ∣ m then 1 else 0))
    ∀ (N : ℕ) (z y Y : ℝ) (v U : ℕ → ℝ),
      4 ≤ N → Even N → 2 < z → z < y → y < Y → (N : ℝ) < y^3 →
      (∀ p, 0 ≤ v p ∧ v p ≤ 1) →
      (∀ p : ℕ, (p : ℝ) < y → v p=0) →
      (∀ n, 0 ≤ U n) →
      (∀ p : ℕ, p.Prime → Y < (p : ℝ) → 1 ≤ U p) →
      let L := Real.log (N : ℝ)
      let A := ∑ b ∈ Finset.Ico 1 N, source N Y b * WA ((b : ℝ)/(N : ℝ)) *
        (if ∀ p ∈ (primes N), (2 : ℕ) < p → (p : ℝ) < z → ¬p ∣ N → ¬p ∣ (N-b)
         then (1-marks z v (N-b)/2) else 0)
      let B := (1/2 : ℝ)* ∑ q ∈ (primes N).filter (fun (p : ℕ) => z ≤ (p : ℝ)),
        ∑ r ∈ (primes N).filter (fun (p : ℕ) => y ≤ (p : ℝ)),
        ∑ s ∈ (primes N).filter (fun (p : ℕ) => y ≤ (p : ℝ)),
          if q*r*s < N then
            WB ((q*r*s : ℕ) / (N : ℝ))*v r*v s*U (N-q*r*s)
          else 0
      A - L*B/2 - P*(L*(N : ℝ)/(y-1)+L+Real.log 4*Real.sqrt (N : ℝ))
        ≤ P*L*R2 N) := by
  classical
  intro WA WB P pr R2 src marks N z y Y v U hN even hz hzy hyY cube hv hv0 hU hU1 L A B
  have ep : P=peak := rfl
  have eL : L=Real.log N := rfl
  have ea : A=∑ b∈I N,direct N b z Y v := by
    dsimp only [A,direct]
    apply sum_congr rfl; intro b _
    have eqsrc : src N Y b=source N Y b := by dsimp only [src,source]
    have eqW : WA ((b:ℝ)/N)=prob ((b:ℝ)/N) := by dsimp only [WA,prob]
    have eqM : marks z v (N-b)=marked z v (N-b) := by
      apply sum_congr rfl; intro q _
      by_cases h:q^2∣N-b <;> simp [h]
    rw [eqsrc,eqW,eqM]
    apply congrArg (fun x : ℝ => source N Y b * prob ((b:ℝ)/N) * x)
    refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
    apply propext
    simp [Sift,pr,primes]
  have eb : B=(1/2:ℝ)*mass N z y v U := by rw [massNested]; rfl
  have er : R2 N=((counted N).card:ℝ) := rfl
  rw [ea,eb,er,ep,eL]
  have L0 : 0≤Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1≤N))
  have P0 : 0≤peak := by norm_num [peak]
  have PL := mul_nonneg P0 L0
  have bd := sum_le_sum (s:=I N) (fun b hb => directBound hN even hz hzy hyY cube hv hv0 hU hU1 hb)
  simp only [cost,sum_add_distrib,←mul_sum] at bd
  have a1 := mul_le_mul_of_nonneg_left (goodSum N) PL
  have a2 := mul_le_mul_of_nonneg_left (unitSum N) PL
  have a3 := mul_le_mul_of_nonneg_left (repeatSum N y (by linarith)) PL
  have a4 := mul_le_mul_of_nonneg_left (squareSum N) P0
  have a5 := mul_le_mul_of_nonneg_left (sumRow N z y (fun p => (hv p).1) hU) (div_nonneg L0 (by norm_num : (0:ℝ)≤4))
  have eq : peak*Real.log N*((N:ℝ)/(y-1))=peak*(Real.log N*(N:ℝ)/(y-1)) := by ring
  rw [eq] at a3
  linarith only [bd,a1,a2,a3,a4,a5]