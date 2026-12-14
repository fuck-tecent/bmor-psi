import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part001
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part002
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part003
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part005
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part028

/- NineSelbergBox.  -/
section
open Finset GreenTao
open private blk7_box blk7_box_crt from Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms

namespace PrimeHalfGap.Dispersion.NineSieve

def box (H:ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ => range H

def nineValue (M H:ℕ) (y:Fin 4→ℕ) : ℕ :=
  let m:=M+1+y 0;let d:=H+1+y 1;let e:=H+1+y 2;let f:=H+1+y 3
  (d*(m-d)*(m+d))*(e*(m-e)*(m+e))*(f*(m-f)*(m+f))

def shiftedCount (M H t:ℕ) : ℕ := ((box H).filter fun y=>t∣nineValue M H y).card

theorem box_crt (H : ℕ) (hH : 1≤H) (P : Finset ℕ) (hP:∀p∈P,p.Prime)
    (F : (p:ℕ) → (Fin 4 → ZMod p) → ℝ) (hF:∀p z,0≤F p z ∧ F p z≤1)
    (c:ℕ→ℝ) (hc:∀p∈P,∀ [NeZero p], (∑ z:Fin 4 → ZMod p,F p z)=c p) :
    |(∑ y∈box H,∏p∈P,F p (fun i=>(y i:ZMod p)))/(H:ℝ)^4-
      ∏p∈P,c p/(p:ℝ)^4| ≤ 16*(∏p∈P,(p:ℝ))/H := by
  simpa only [box,blk7_box,Fintype.card_fin,show (2:ℝ)^4=16 by norm_num] using
    (blk7_box_crt H hH P hP F hF c hc)

theorem box_predicate (H : ℕ) (hH : 1≤H) (P : Finset ℕ) (hP:∀p∈P,p.Prime)
    (pred : (p:ℕ) → (Fin 4 → ZMod p) → Prop) [∀ p, DecidablePred (pred p)]
    (c:ℕ→ℝ) (hc:∀p∈P,∀ [NeZero p], (((univ:Finset (Fin 4 → ZMod p)).filter (pred p)).card:ℝ)=c p) :
    let count:=((box H).filter (fun y=>∀p∈P,pred p (fun i=>(y i:ZMod p)))).card
    |(count:ℝ)/(H:ℝ)^4-∏p∈P,c p/(p:ℝ)^4|≤16*(∏p∈P,(p:ℝ))/H := by
  classical
  intro count
  let F (p:ℕ) (z:Fin 4 → ZMod p) : ℝ := if pred p z then 1 else 0
  have hF (p:ℕ) (z:Fin 4 → ZMod p) : 0≤F p z ∧ F p z≤1 := by dsimp [F];split <;> norm_num
  have hcs (p:ℕ) (hp:p∈P) [NeZero p] : (∑ z,F p z)=c p := by
    simpa only [F,Finset.sum_boole] using hc p hp
  have eq : (∑ y∈box H, ∏p∈P,F p (fun i=>(y i:ZMod p)))=(count:ℝ) := by
    simp [F,count,prod_boole,Finset.sum_boole]
  simpa only [eq] using box_crt H hH P hP F hF c hcs

end PrimeHalfGap.Dispersion.NineSieve
end

/- NineSieveTrueCount.  -/
section
open Finset Filter
namespace PrimeHalfGap.Dispersion.NineSieve

def survived (M H z:ℕ) : Finset (Fin 4→ℕ) :=
  (box H).filter (fun y=>∀p∈rowPrimes z, ¬p∣nineValue M H y)

theorem actual_box_sum (M H:ℕ) (F:ℕ→ℕ→ℕ→ℕ→ℝ) :
    (∑ m∈Ioc M (M+H),∑ d∈Ioc H (2*H),∑ e∈Ioc H (2*H),∑ f∈Ioc H (2*H),F m d e f)=
      ∑ y∈box H,F (M+1+y 0) (H+1+y 1) (H+1+y 2) (H+1+y 3) := by
  let I:=Ioc M (M+H)
  let J:=Ioc H (2*H)
  let s (y:Fin 4→ℕ):ℕ×ℕ×ℕ×ℕ:=(M+1+y 0,H+1+y 1,H+1+y 2,H+1+y 3)
  let t (x:ℕ×ℕ×ℕ×ℕ): Fin 4→ℕ:=![x.1-(M+1),x.2.1-(H+1),x.2.2.1-(H+1),x.2.2.2-(H+1)]
  have bij : (∑ y∈box H,F (M+1+y 0) (H+1+y 1) (H+1+y 2) (H+1+y 3))=
      ∑ x∈I×ˢ(J×ˢ(J×ˢJ)),F x.1 x.2.1 x.2.2.1 x.2.2.2 := by
    apply sum_nbij' s t
    · intro y hy
      have h i:y i<H:=mem_range.mp <| Fintype.mem_piFinset.mp hy i
      simp only [s,I,J,mem_product,mem_Ioc]; have h0:=h 0;have h1:=h 1;have h2:=h 2;have h3:=h 3;omega
    · rintro ⟨m,d,e,f⟩ hx
      simp only [I,J,mem_product,mem_Ioc] at hx
      apply Fintype.mem_piFinset.mpr;intro i
      fin_cases i <;> simp [t] <;> omega
    · intro y _;funext i;fin_cases i <;> simp [t,s]
    · rintro ⟨m,d,e,f⟩ hx;simp only [I,J,mem_product,mem_Ioc] at hx
      simp only [s,t,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
      ext <;> simp <;> omega
    · intro _ _;rfl
  rw [bij,sum_product];simp only [sum_product,I,J]

theorem weight_ne_zero_prime {n:ℕ} (h:weight n≠0) : n.Prime := by
  by_contra nh;simp [weight,nh] at h

theorem prime_support_survives {H M z:ℕ} (hz:z≤H) (hfit:2*H+z≤M)
    (y:Fin 4→ℕ) (hy:y∈box H) (h:term (M+1+y 0) (H+1+y 1)*term (M+1+y 0) (H+1+y 2)*
      term (M+1+y 0) (H+1+y 3)≠0) : y∈survived M H z := by
  have hY i:y i<H:=mem_range.mp <| Fintype.mem_piFinset.mp hy i
  let m:=M+1+y 0
  refine mem_filter.mpr ⟨hy,?_⟩;intro p hp
  obtain ⟨hpz,hpr⟩:=mem_filter.mp hp
  have hpz':p≤z:=(mem_Icc.mp hpz).2
  have good (n:ℕ) (hn:z<n) (hw:weight n≠0): ¬p∣n :=
    fun hd=> (by omega : p≠n) ((Nat.prime_dvd_prime_iff_eq hpr (weight_ne_zero_prime hw)).mp hd)
  have block (i:Fin 4) (ht:term m (H+1+y i)≠0) :
      ¬p∣(H+1+y i)*(m-(H+1+y i))*(m+(H+1+y i)) := by
    have hi:=hY i
    have hb:z < m-(H+1+y i) := by dsimp [m];omega
    simp only [term,mul_ne_zero_iff] at ht
    simp only [hpr.dvd_mul,not_or]
    exact ⟨⟨good _ (by omega) ht.1.1,good _ hb ht.1.2⟩,good _ (by omega) ht.2⟩
  simp only [mul_ne_zero_iff] at h
  change ¬ p∣((H+1+y 1)*(m-(H+1+y 1))*(m+(H+1+y 1)))*
      ((H+1+y 2)*(m-(H+1+y 2))*(m+(H+1+y 2)))*((H+1+y 3)*(m-(H+1+y 3))*(m+(H+1+y 3)))
  rw [hpr.dvd_mul,not_or,hpr.dvd_mul,not_or]
  exact ⟨⟨block 1 h.1.1,block 2 h.1.2⟩,block 3 h.2⟩

theorem count_cube_le_survived {X H M z:ℕ} (hX:5≤X) (hM:M≤2*X) (hH:H≤X)
    (hz:z≤H) (hfit:2*H+z≤M) :
    (∑ m∈Ioc M (M+H),(count H m)^3) ≤ (survived M H z).card*(2*Real.log X)^9 := by
  let w (y:Fin 4→ℕ):=term (M+1+y 0) (H+1+y 1)*term (M+1+y 0) (H+1+y 2)*
    term (M+1+y 0) (H+1+y 3)
  have tot : (∑ m∈Ioc M (M+H),(count H m)^3)=∑ y∈box H,w y := by
    calc
      _ = ∑ m∈Ioc M (M+H),∑ d∈Ioc H (2*H),∑ e∈Ioc H (2*H),∑ f∈Ioc H (2*H),term m d*term m e*term m f := by
        apply sum_congr rfl;intro m _
        rw [count,pow_succ,pow_two]
        simp only [sum_mul,mul_sum]
        iterate 3 (apply sum_congr rfl; intro _ _)
        ring
      _ = _ := actual_box_sum M H (fun m d e f=>term m d*term m e*term m f)
  rw [tot]
  have hs : (∑ y∈box H,w y)=(∑ y∈survived M H z,w y) :=
    (sum_subset (filter_subset _ _) (fun y hy hn => by by_contra h;exact hn (prime_support_survives hz hfit y hy h))).symm
  rw [hs]
  have hb (y) (hy:y∈survived M H z) : w y ≤ (2*Real.log X)^9 := by
    have hy':y∈box H:=(mem_filter.mp hy).1
    have hyV i:y i<H:=mem_range.mp <| Fintype.mem_piFinset.mp hy' i
    let m:=M+1+y 0
    have hm:m≤M+H:=by dsimp [m];have:=hyV 0;omega
    let L:=2*Real.log X
    have hL:0≤L:=by dsimp [L];positivity
    have bound (n:ℕ) (hn:n≤5*X) : 0≤weight n ∧ weight n≤L:=weight_bounds hX hn
    have block (i:Fin 4) : 0≤term m (H+1+y i) ∧ term m (H+1+y i)≤L^3 := by
      let b:=H+1+y i
      have hb : b≤2*H:=by dsimp [b];have:=hyV i;omega
      have t:=bound b (by omega);have u:=bound (m-b) (by omega);have v:=bound (m+b) (by omega)
      change 0≤weight b*weight (m-b)*weight (m+b) ∧ weight b*weight (m-b)*weight (m+b)≤_
      refine ⟨mul_nonneg (mul_nonneg t.1 u.1) v.1,?_⟩
      exact (mul_le_mul (mul_le_mul t.2 u.2 u.1 hL) v.2 v.1 (mul_nonneg hL hL)).trans_eq (by ring)
    have h1:=block 1;have h2:=block 2;have h3:=block 3
    have hc:0≤L^3:=pow_nonneg hL 3
    exact (mul_le_mul (mul_le_mul h1.2 h2.2 h2.1 hc) h3.2 h3.1 (mul_nonneg hc hc)).trans_eq (by dsimp [L];ring)
  refine (sum_le_sum hb).trans_eq ?_
  simp

end PrimeHalfGap.Dispersion.NineSieve
end

/- NineSieveLocal.  -/
section
open Finset
namespace PrimeHalfGap.Dispersion.NineSieve

noncomputable def goodClasses (p:ℕ) [NeZero p] : Finset (ZMod p × ZMod p × ZMod p × ZMod p) := by
  classical
  exact univ.filter (fun t=>t.2∈(HalfGapEuler.forbidden p t.1.val)ᶜ ×ˢ HalfGapEuler.localPairs p t.1.val)

theorem mem_goodClasses {p:ℕ} [NeZero p] (t:ZMod p × ZMod p × ZMod p × ZMod p) :
    t∈goodClasses p ↔ t.2.1≠0 ∧ t.1-t.2.1≠0 ∧ t.1+t.2.1≠0 ∧
      t.2.2.1≠0 ∧ t.1-t.2.2.1≠0 ∧ t.1+t.2.2.1≠0 ∧
      t.2.2.2≠0 ∧ t.1-t.2.2.2≠0 ∧ t.1+t.2.2.2≠0 := by
  classical
  simp [goodClasses,HalfGapEuler.localPairs,HalfGapEuler.admissible,HalfGapEuler.forbidden,not_or,and_assoc]

private theorem good_fiber {p:ℕ} [NeZero p] (m:ZMod p) :
    ((goodClasses p).filter (fun t => t.1=m)) =
      {m} ×ˢ ((HalfGapEuler.forbidden p m.val)ᶜ ×ˢ HalfGapEuler.localPairs p m.val) := by
  classical
  ext ⟨u,x⟩
  simp only [goodClasses,mem_filter,mem_product,mem_singleton,mem_univ,true_and]
  by_cases h:u=m <;> simp [h]

theorem nine_good_count {p:ℕ} [Fact p.Prime] (hp:5≤p) :
    (goodClasses p).card=(p-1)^3+(p-1)*(p-3)^3 := by
  classical
  rw [card_eq_sum_card_fiberwise (t:=univ) (f:=Prod.fst) (fun _ _ => mem_univ _)]
  simp_rw [good_fiber,card_product,card_singleton,one_mul,card_compl,ZMod.card,
    HalfGapEuler.forbidden_count _ _ (by omega : 3<p),HalfGapEuler.localPairs_count _ _ (by omega : 3<p)]
  have hz (m:ZMod p) : p∣m.val ↔ m=0 := by rw [←ZMod.natCast_eq_zero_iff,ZMod.natCast_zmod_val]
  simp_rw [hz]
  rw [←sum_erase_add _ _ (mem_univ (0:ZMod p))]
  simp only [ite_true]
  have hsum : (∑ m∈(univ:Finset (ZMod p)).erase 0,(p-(if m=0 then 1 else 3))*(p-(if m=0 then 1 else 3))^2) =
      (p-1)*(p-3)^3 := by
    calc
      _ = ∑ _ ∈ (univ:Finset (ZMod p)).erase 0, (p-3)^3 := by
        apply sum_congr rfl; intro m hm; simp [(mem_erase.mp hm).1];ring
      _ = _ := by simp [ZMod.card]
  rw [hsum];ring

theorem nine_bad_count {p:ℕ} [Fact p.Prime] (hp:5≤p) :
    (goodClasses p)ᶜ.card=p^4-((p-1)^3+(p-1)*(p-3)^3) := by
  rw [card_compl,nine_good_count hp];simp [ZMod.card];ring_nf

noncomputable def badDensity (p:ℕ) : ℝ :=
  1-(((p:ℝ)-1)^3+((p:ℝ)-1)*((p:ℝ)-3)^3)/(p:ℝ)^4

theorem badDensity_actual {p:ℕ} [Fact p.Prime] (hp:5≤p) :
    ((goodClasses p)ᶜ.card:ℝ)/(p:ℝ)^4 = badDensity p := by
  have hcard : (p-1)^3+(p-1)*(p-3)^3 ≤ p^4 := by
    rw [←nine_good_count hp]
    simpa only [Fintype.card_prod,ZMod.card,show p*(p*(p*p))=p^4 by ring] using (card_le_univ (goodClasses p))
  rw [nine_bad_count hp,Nat.cast_sub hcard]
  push_cast [Nat.cast_sub (by omega : 1≤p),Nat.cast_sub (by omega : 3≤p)]
  unfold badDensity
  have hn:(p:ℝ)≠0:=by exact_mod_cast (show p≠0 by omega)
  field_simp

theorem badDensity_formula {p:ℕ} (hp:5≤p) :
    badDensity p=9/(p:ℝ)-33/(p:ℝ)^2+51/(p:ℝ)^3-26/(p:ℝ)^4 := by
  have hn:(p:ℝ)≠0:=by exact_mod_cast (show p≠0 by omega)
  unfold badDensity;field_simp;ring

theorem badDensity_le_nine_div {p:ℕ} (hp:5≤p) : badDensity p≤9/(p:ℝ) := by
  have hn:(5:ℝ)≤p:=by exact_mod_cast hp
  have ht:0≤(p:ℝ)-5:=sub_nonneg.mpr hn
  have hp0:(0:ℝ)<p:=by linarith
  rw [badDensity_formula hp];field_simp
  nlinarith only [show 0≤33*((p:ℝ)-5)^2+279*((p:ℝ)-5)+596 by positivity]

theorem badDensity_mem_Ioo {p:ℕ} (hp:5≤p) : badDensity p∈Set.Ioo (0:ℝ) 1 := by
  have hn:(5:ℝ)≤p:=by exact_mod_cast hp
  have ht:0≤(p:ℝ)-5:=sub_nonneg.mpr hn
  have h1:0<(p:ℝ)-1:=by linarith
  have h3:0<(p:ℝ)-3:=by linarith
  have hp0:(0:ℝ)<p:=by linarith
  constructor
  · rw [badDensity_formula hp];field_simp
    nlinarith only [show 0<9*((p:ℝ)-5)^3+102*((p:ℝ)-5)^2+396*((p:ℝ)-5)+529 by positivity]
  · unfold badDensity
    have hb : 0<((p:ℝ)-1)^3+((p:ℝ)-1)*((p:ℝ)-3)^3 := by positivity
    linarith [div_pos hb (pow_pos hp0 4)]

theorem goodDensity_le_one {p:ℕ} (hp:5≤p) : 1-badDensity p≤1 :=
  sub_le_self _ (badDensity_mem_Ioo hp).1.le

theorem goodDensity_le_ninth {p:ℕ} (hp:11≤p) :
    1-badDensity p ≤ (1-1/(p:ℝ))^9 := by
  have hn:(11:ℝ)≤p:=by exact_mod_cast hp
  have hp0:(0:ℝ)<p:=by linarith
  unfold badDensity;field_simp
  let t:ℝ:=(p:ℝ)-11
  have ht:0≤t:=sub_nonneg.mpr hn
  have hc : 0≤3*t^7+198*t^6+5545*t^5+85234*t^4+774385*t^3+4141178*t^2+11994068*t+14367880 := by positivity
  dsimp only [t] at hc
  nlinarith only [hc]

theorem two_small_prime_exceptions :
    (1-1/(5:ℝ))^9 < 1-badDensity 5 ∧ (1-1/(7:ℝ))^9 < 1-badDensity 7 := by norm_num [badDensity]

end PrimeHalfGap.Dispersion.NineSieve
end

/- NineSieveBoxCount.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.Dispersion.NineSieve

def shiftedCoords {R:Type*} [AddCommGroup R] (b c:R) : (Fin 4 → R) ≃ R×R×R×R where
  toFun z:=(b+z 0,c+z 1,c+z 2,c+z 3)
  invFun q:=![q.1-b,q.2.1-c,q.2.2.1-c,q.2.2.2-c]
  left_inv := by intro z;funext i;fin_cases i <;> simp
  right_inv := by rintro ⟨u,v,w,g⟩;simp

def realBad (p M H:ℕ) (y:Fin 4→ZMod p) : Prop :=
  let t:=shiftedCoords ((M+1:ℕ):ZMod p) ((H+1:ℕ):ZMod p) y
  (t.2.1*(t.1-t.2.1)*(t.1+t.2.1))*(t.2.2.1*(t.1-t.2.2.1)*(t.1+t.2.2.1))*
    (t.2.2.2*(t.1-t.2.2.2)*(t.1+t.2.2.2))=0

theorem realBad_density {p:ℕ} [Fact p.Prime] (hp:5≤p) (M H:ℕ) :
    (∑ y:Fin 4→ZMod p,if realBad p M H y then (1:ℝ) else 0) =
      (p:ℝ)^4*badDensity p := by
  classical
  let T:=shiftedCoords ((M+1:ℕ):ZMod p) ((H+1:ℕ):ZMod p)
  let F (t:ZMod p×ZMod p×ZMod p×ZMod p) : ℝ := if t∈(goodClasses p)ᶜ then 1 else 0
  have h (y:Fin 4→ZMod p) : (if realBad p M H y then (1:ℝ) else 0)=F (T y) := by
    dsimp only [F,T,realBad]
    congr 1
    rw [mem_compl,mem_goodClasses]
    simp only [mul_eq_zero,not_and_or,not_not]
    simp only [or_assoc]
  simp_rw [h]
  rw [T.sum_comp]
  have sumF : (∑ t,F t)=((goodClasses p)ᶜ.card:ℝ) := by
    simp only [F,sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [sumF,←badDensity_actual hp]
  have hpr : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  field_simp

theorem prime_dvd_nine_iff {M H:ℕ} (hM:2*H≤M) {y:Fin 4→ℕ} (hy:y∈box H) (p:ℕ) :
    p∣nineValue M H y ↔ realBad p M H (fun i=>(y i:ZMod p)) := by
  have h1 : y 1 < H := mem_range.mp <| Fintype.mem_piFinset.mp hy 1
  have h2 : y 2 < H := mem_range.mp <| Fintype.mem_piFinset.mp hy 2
  have h3 : y 3 < H := mem_range.mp <| Fintype.mem_piFinset.mp hy 3
  have hf : H+1+y 3≤M+1+y 0 := by omega
  have hd : H+1+y 1≤M+1+y 0 := by omega
  have he : H+1+y 2≤M+1+y 0 := by omega
  rw [←ZMod.natCast_eq_zero_iff]
  simp only [nineValue,realBad,shiftedCoords,Equiv.coe_fn_mk,Nat.cast_mul,Nat.cast_sub hd,Nat.cast_sub he,Nat.cast_sub hf,Nat.cast_add,Nat.cast_one]

theorem shiftedCount_remainder {M H t:ℕ} (hH:1≤H) (hM:2*H≤M) (ht:Squarefree t)
    (hfac:∀p∈t.primeFactors,5≤p) :
    |(shiftedCount M H t:ℝ) - (H:ℝ)^4*(∏p∈t.primeFactors,badDensity p)| ≤
      16*(H:ℝ)^3*t := by
  classical
  let c (p:ℕ):=(p:ℝ)^4*badDensity p
  have hc (p:ℕ) (hp:p∈t.primeFactors) [NeZero p] :
      (((univ:Finset (Fin 4→ZMod p)).filter (realBad p M H)).card:ℝ)=c p := by
    letI : Fact p.Prime:=⟨Nat.prime_of_mem_primeFactors hp⟩
    simpa only [sum_boole,c] using realBad_density (hfac p hp) M H
  have b:=box_predicate H hH t.primeFactors (fun _ hp=>Nat.prime_of_mem_primeFactors hp) (fun p=>realBad p M H) c hc
  have sets : ((box H).filter fun y=>∀p∈t.primeFactors,realBad p M H (fun i=>(y i:ZMod p))) =
      (box H).filter (fun y=>t∣nineValue M H y) := by
    apply filter_congr
    intro y hy
    simp_rw [←prime_dvd_nine_iff hM hy]
    constructor
    · intro h
      rw [←Nat.prod_primeFactors_of_squarefree ht]
      exact prod_primes_dvd _ (fun p hp=>(Nat.prime_of_mem_primeFactors hp).prime) h
    · exact fun hv p hp=>dvd_trans (Nat.dvd_of_mem_primeFactors hp) hv
  have rho (p:ℕ) (hp:p∈t.primeFactors) : c p/(p:ℝ)^4=badDensity p := by
    have hp0 : (p:ℝ)≠0:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    dsimp [c];field_simp
  dsimp only at b
  rw [sets,prod_congr rfl rho,←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree ht] at b
  have hHr : 0<(H:ℝ):=by exact_mod_cast hH
  have scaled:=mul_le_mul_of_nonneg_right b (pow_nonneg hHr.le 4)
  let D:=∏p∈t.primeFactors,badDensity p
  change |(shiftedCount M H t:ℝ)/(H:ℝ)^4-D| * (H:ℝ)^4≤_ at scaled
  change |(shiftedCount M H t:ℝ)-(H:ℝ)^4*D| ≤ _
  calc
    _ = |((shiftedCount M H t:ℝ)/(H:ℝ)^4-D)*(H:ℝ)^4| := by congr 1;field_simp
    _ = _ := abs_mul ..
    _ ≤ (16*(t:ℝ)/(H:ℝ))*(H:ℝ)^4 := by rw [abs_of_pos (pow_pos hHr 4)];exact scaled
    _ = _ := by field_simp

end PrimeHalfGap.Dispersion.NineSieve
end

/- NineSieveInstance.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.Dispersion.NineSieve

theorem density_at_prime {p:ℕ} (hp:p.Prime) : ArithmeticFunction.prodPrimeFactors badDensity p = badDensity p := by
  simp [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero,hp.primeFactors]

noncomputable def tupleSieve (M H z:ℕ) : BoundingSieve where
  support:=(box H).image (nineValue M H)
  prodPrimes:=SixSieve.rowModulus z
  prodPrimes_squarefree:=SixSieve.row_modulus_squarefree z
  weights:=fun n=>(((box H).filter (fun y=>nineValue M H y=n)).card:ℝ)
  weights_nonneg:=fun _=>Nat.cast_nonneg _
  totalMass:=(H:ℝ)^4
  nu:=ArithmeticFunction.prodPrimeFactors badDensity
  nu_mult:=ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime:=by
    intro p hp hd;rw [density_at_prime hp]
    exact (badDensity_mem_Ioo (mem_Icc.mp (mem_filter.mp ((SixSieve.row_dvd_iff (z:=z) hp).mp hd)).1).1).1
  nu_lt_one_of_prime:=by
    intro p hp hd;rw [density_at_prime hp]
    exact (badDensity_mem_Ioo (mem_Icc.mp (mem_filter.mp ((SixSieve.row_dvd_iff (z:=z) hp).mp hd)).1).1).2

theorem tuple_multSum (M H z d:ℕ) : (tupleSieve M H z).multSum d = (shiftedCount M H d:ℝ) :=
  SixSieve.pushforward_count (box H) (nineValue M H) (fun n=>d∣n)

theorem tuple_siftedSum (M H z:ℕ) :
    (tupleSieve M H z).siftedSum =
    (((box H).filter (fun a=>∀p∈rowPrimes z,¬p∣nineValue M H a)).card:ℝ) := by
  rw [BoundingSieve.siftedSum]
  change (∑ n∈(box H).image (nineValue M H),if (SixSieve.rowModulus z).Coprime n then (((box H).filter (fun a=>nineValue M H a=n)).card:ℝ) else 0)=_
  rw [SixSieve.pushforward_count]
  congr 2
  apply filter_congr;intro a _
  constructor
  · intro h p hp hd
    have hprime: p.Prime:=(mem_filter.mp hp).2
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hprime,(SixSieve.row_dvd_iff hprime).mpr hp,hd⟩) h
  · intro h
    by_contra hn
    obtain ⟨p,hp,hd,hd'⟩:=Nat.Prime.not_coprime_iff_dvd.mp hn
    exact h p ((SixSieve.row_dvd_iff hp).mp hd) hd'

theorem tuple_prime_factors (M H z:ℕ) : (tupleSieve M H z).prodPrimes.primeFactors=rowPrimes z :=
  SixSieve.row_modulus_primeFactors z

theorem tuple_density_at_prime {M H z p:ℕ} (hp:p.Prime) :
    (tupleSieve M H z).nu p=badDensity p := density_at_prime hp

theorem tuple_remainder {M H z d:ℕ} (hH:1≤H) (hM:2*H≤M) (hd:d∣(tupleSieve M H z).prodPrimes) :
    |(tupleSieve M H z).rem d| ≤ 16*(H:ℝ)^3*d := by
  have hs : Squarefree d:=BoundingSieve.squarefree_of_dvd_prodPrimes (s:=tupleSieve M H z) hd
  have hfac (p:ℕ) (hp:p∈d.primeFactors) : 5≤p := by
    have prime:=Nat.prime_of_mem_primeFactors hp
    have hz:= (SixSieve.row_dvd_iff (z:=z) prime).mp ((Nat.dvd_of_mem_primeFactors hp).trans hd)
    exact (mem_Icc.mp (mem_filter.mp hz).1).1
  rw [BoundingSieve.rem,tuple_multSum]
  change |(shiftedCount M H d:ℝ) - ArithmeticFunction.prodPrimeFactors badDensity d * (H:ℝ)^4| ≤ _
  rw [ArithmeticFunction.prodPrimeFactors_apply hs.ne_zero,mul_comm]
  exact shiftedCount_remainder hH hM hs hfac

end PrimeHalfGap.Dispersion.NineSieve
end

/- NineSieveBudget.  -/
section
open Real Finset Filter
namespace PrimeHalfGap.Dispersion.NineSieve

theorem prime_log_budget (z:ℕ) (hz:5≤z) (v:ℕ→ℝ) (hv:∀p∈rowPrimes z,v p ≤ 9/(p:ℝ)) :
    ∑ p ∈ rowPrimes z,v p*Real.log p ≤ 9*(Real.log z+Real.log 4+4) := by
  have hh := SixSieve.prime_log_budget z hz (fun p => (2/3:ℝ)*v p) (fun p hp => by
    apply (mul_le_mul_of_nonneg_left (hv p hp) (by norm_num : 0≤ (2/3:ℝ))).trans_eq;ring)
  simp_rw [mul_assoc] at hh
  rw [←mul_sum] at hh
  linarith

theorem local_product_budget : ∃ C:ℝ,0<C ∧ ∀ z:ℕ,5≤z → ∀ v:ℕ→ℝ,
    (∀ p∈rowPrimes z, 0≤1-v p ∧ 1-v p≤1 ∧
      (11≤p → 1-v p≤(1-1/(p:ℝ))^9)) →
    (Real.log z)^9*(∏p∈rowPrimes z,(1-v p)) ≤ C := by
  obtain ⟨K,hK,hb⟩ := SixSieve.local_product_budget
  refine ⟨(2^9:ℝ)^11*(1+K)^9,by positivity,?_⟩
  intro z hz v hv
  let P := rowPrimes z
  let f (p:ℕ) := 1-1/(p:ℝ)
  let a (p:ℕ) := if p<11 then (2:ℝ)^9 else 1
  have hval {p:ℕ} (hp:p∈P) : 1/2≤f p := by
    have h : (5:ℝ)≤p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    dsimp [f]
    have : 1/(p:ℝ)≤1/2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have hf {p} (hp:p∈P) : 0≤f p := (by norm_num : (0:ℝ)≤1/2).trans (hval hp)
  have hprod : (∏ p∈P,(1-v p)) ≤ ∏ p∈P,a p*f p^9 := by
    refine Finset.prod_le_prod₀ (s := P) (g := fun p => a p*f p^9) (fun p hp => (hv p hp).1) ?_
    intro p hp
    by_cases hs : p<11
    · rw [show a p=(2:ℝ)^9 by simp [a,hs],←mul_pow]
      apply (hv p hp).2.1.trans
      exact one_le_pow₀ (by linarith only [hval hp]) 
    · simpa only [a,ite_eq_right hs,one_mul] using (hv p hp).2.2 (by omega)
  have hsmall : (∏ p∈P,a p) ≤ ((2:ℝ)^9)^11 := by
    change (∏ p∈P,if p<11 then (2:ℝ)^9 else 1) ≤ _
    rw [← Finset.prod_filter]
    rw [prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    exact (card_le_card (show P.filter (·<11) ⊆ range 11 from
      fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans_eq (card_range 11)
  let V := ∏p∈P,f p
  have hV : 0≤V := prod_nonneg fun _ hp => hf hp
  have hval6 := hb z hz (fun p => 1-f p^6) fun p hp => by
    simp only [sub_sub_cancel];exact ⟨pow_nonneg (hf hp) _,le_rfl⟩
  simp only [sub_sub_cancel,prod_pow,←mul_pow] at hval6
  have hl := Real.log_natCast_nonneg z
  have hLV : Real.log z *V ≤ 1+K := by
    by_cases h:Real.log z*V≤1
    · linarith
    · have h₁ : Real.log z*V ≤ (Real.log z*V)^6 := le_self_pow₀ (le_of_not_ge h) (by decide)
      linarith only [hK,h₁,hval6]
  rw [prod_mul_distrib,prod_pow] at hprod
  calc
    _ ≤ (Real.log z)^9*((2^9)^11*V^9) := mul_le_mul_of_nonneg_left
      (hprod.trans (mul_le_mul_of_nonneg_right hsmall (pow_nonneg hV _))) (pow_nonneg hl _)
    _ = ((2:ℝ)^9)^11*(Real.log z*V)^9 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hl hV) hLV _) (by positivity)

end PrimeHalfGap.Dispersion.NineSieve
end

/- NineSelbergMajorant.  -/
section
open Finset Real Filter BoundingSieve
open AnalyticNumberTheory.SieveMethods
namespace PrimeHalfGap.Dispersion.NineSieve

theorem box_selberg_upper :
    ∃ C:ℝ, 0<C ∧ ∀ (z H : ℕ) (s : BoundingSieve), 5≤z →
    Real.log 4+4 ≤ Real.log z → s.totalMass=(H:ℝ)^4 →
    s.prodPrimes.primeFactors=rowPrimes z →
    (∀ p ∈ rowPrimes z,s.nu p=badDensity p) →
    (∀ d:ℕ,d∣s.prodPrimes → |s.rem d| ≤ 16*(H:ℝ)^3*d) →
    s.siftedSum ≤ C*(H:ℝ)^4/(Real.log z)^9 + 16*(H:ℝ)^3*(z:ℝ)^160 := by
  obtain ⟨K,hK,prodB⟩ := local_product_budget
  refine ⟨2*K,by positivity,?_⟩
  intro z H s hz hbig hmass hP hν hrem
  let R := z^40
  have hRnat : 1<R := one_lt_pow₀ (by omega : 1<z) (by decide : (40:ℕ)≠0)
  have hR : (1:ℝ)<R := by exact_mod_cast hRnat
  have hL : 0<Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1<z by omega))
  have logR : Real.log (R:ℝ) = 40*Real.log z := by simp [R,Real.log_pow]
  let A := ∑ p ∈ s.prodPrimes.primeFactors, s.nu p*Real.log p
  have hA : A ≤ Real.log R/2 := by
    dsimp [A]
    rw [hP,logR]
    apply (prime_log_budget z hz s.nu fun p hp => (hν p hp).le.trans
      (badDensity_le_nine_div (mem_Icc.mp (mem_filter.mp hp).1).1)).trans
    linarith
  have hLR : 0<Real.log R := Real.log_pos hR
  have hG := inv_selbergG_le_eulerProd_of_sum_log (s:=s) hR (show A<Real.log R by linarith)
  have hfac : (1-A/Real.log R)⁻¹ ≤ 2 := by
    have : A/Real.log R ≤ 1/2 := (div_le_iff₀ hLR).mpr (by linarith)
    rw [←one_div,div_le_iff₀ (by linarith)];linarith
  let V := selbergEulerProd s
  have hV : 0<V := selbergEulerProd_pos s
  have hGG : (selbergG s R)⁻¹ ≤ 2*V := hG.trans (mul_le_mul_of_nonneg_right hfac hV.le)
  have hVB : (Real.log z)^9*V≤K := by
    dsimp [V,selbergEulerProd];rw [hP]
    apply prodB z hz s.nu
    intro p hp
    have hp5 := (mem_Icc.mp (mem_filter.mp hp).1).1
    rw [hν p hp]
    exact ⟨(sub_pos.mpr (badDensity_mem_Ioo hp5).2).le,goodDensity_le_one hp5,fun hp11 => goodDensity_le_ninth hp11⟩
  have main : s.totalMass / selbergG s R ≤ 2*K*(H:ℝ)^4/(Real.log z)^9 := by
    rw [hmass,div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hL 9)).mpr
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGG (by positivity : 0≤(H:ℝ)^4)) (pow_nonneg hL.le 9)
    nlinarith only [this,mul_le_mul_of_nonneg_left hVB (by positivity : 0≤2*(H:ℝ)^4)]
  let D := s.prodPrimes.divisors.filter (fun d:ℕ => (d:ℝ)≤R)
  have hcard : D.card ≤ R := by
    have hsub : D ⊆ Icc 1 R := by
      intro d hd
      obtain ⟨hd₁,hd₂⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd₁) (Nat.pos_of_ne_zero s.prodPrimes_ne_zero), by exact_mod_cast hd₂⟩
    exact (card_le_card hsub).trans_eq (by simp)
  have hb (d:ℕ) (hd:d∈D) (e:ℕ) (he:e∈D) : |s.rem (d.lcm e)| ≤ 16*(H:ℝ)^3*R^2 := by
    have h₁ := mem_filter.mp hd
    have h₂ := mem_filter.mp he
    have hp := Nat.lcm_dvd (Nat.dvd_of_mem_divisors h₁.1) (Nat.dvd_of_mem_divisors h₂.1)
    apply (hrem _ hp).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ (d:ℝ)*e := by exact_mod_cast Nat.lcm_le_mul (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors h₁.1) (Nat.pos_of_ne_zero s.prodPrimes_ne_zero)) (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors h₂.1) (Nat.pos_of_ne_zero s.prodPrimes_ne_zero))
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul h₁.2 h₂.2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  apply (selberg_upper_bound_simple s hR.le).trans
  apply add_le_add main
  change (∑ d∈D,∑ e∈D,_)≤_
  apply (sum_le_sum (fun d hd => sum_le_sum (fun e he => hb d hd e he))).trans
  simp only [sum_const,nsmul_eq_mul]
  have ha : (D.card:ℝ)≤R := by exact_mod_cast hcard
  calc
    _ ≤ (R:ℝ)*(R*(16*(H:ℝ)^3*R^2)) := by gcongr
    _ = _ := by dsimp [R];push_cast; ring

end PrimeHalfGap.Dispersion.NineSieve
end

/- NineSieveScales.  -/
section
open Real Filter
namespace PrimeHalfGap.Dispersion.NineSieve

noncomputable def zCut (X : ℕ) := ⌊(X:ℝ) ^ (1/1000:ℝ)⌋₊

theorem scales : ∀ᶠ X:ℕ in atTop, let z := zCut X; let H:=width X
    5≤z ∧ Real.log 4+4≤Real.log z ∧ z≤H ∧ 4*H<X ∧
    Real.log X≤2000*Real.log z ∧ (2*Real.log X)^9*(z:ℝ)^160≤H := by
  have hu := PrimeCube.level_bounds (a:=1/1000) (by norm_num) (by norm_num)
  have hH := PrimeCube.level_bounds (a:=11/20) (by norm_num) (by norm_num)
  have hzt : Tendsto zCut atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : 0<(1/1000:ℝ))).comp tendsto_natCast_atTop_atTop)
  have hlzt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hzt)
  let a : ℝ := 11/20-160/1000
  have ha : 0<a := by dsimp [a];norm_num
  have herr := (isLittleO_log_rpow_rpow_atTop (9:ℝ) ha).bound (by norm_num : (0:ℝ)<1/1024)
  filter_upwards [hu,hH,hzt.eventually_ge_atTop 5,hlzt.eventually_ge_atTop (Real.log 4+4),
    tendsto_natCast_atTop_atTop.eventually herr,eventually_ge_atTop (1:ℕ)] with X hc hd h5 hlog hsmall hX
  intro z H
  have hR : (1:ℝ)≤X := by exact_mod_cast hX
  have hx : 0<(X:ℝ) := zero_lt_one.trans_le hR
  have hz : (z:ℝ) ≤ (X:ℝ)^(1/1000:ℝ) := Nat.floor_le (by positivity)
  have hl := Real.log_natCast_nonneg X
  have hl₂ : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) (by exact_mod_cast (show 2≤z by omega))
  obtain ⟨_,_,hclog⟩ := hc
  change (1/1000:ℝ)*Real.log X ≤ Real.log 2+Real.log z at hclog
  have hwidth := Nat.lt_floor_add_one ((X:ℝ)^(11/20:ℝ))
  change (X:ℝ)^(11/20:ℝ) < (H:ℝ)+1 at hwidth
  have hHp : 1≤H := hd.1
  refine ⟨h5,hlog,Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (1/1000:ℝ)≤11/20)),hd.2.1,by linarith,?_⟩
  change ‖(Real.log X)^(9:ℝ)‖ ≤ (1/1024:ℝ)*‖(X:ℝ)^a‖ at hsmall
  rw [show (9:ℝ)=((9:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg hl _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at hsmall
  have hz160 : (z:ℝ)^160 ≤ (X:ℝ)^(160/1000:ℝ) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg z) hz 160).trans_eq
    rw [←Real.rpow_natCast,←Real.rpow_mul hx.le];norm_num
  calc
    _ ≤ 512*((1/1024:ℝ)*(X:ℝ)^a)*(X:ℝ)^(160/1000:ℝ) := by
      rw [mul_pow,show (2:ℝ)^9=512 by norm_num]; exact mul_le_mul (mul_le_mul_of_nonneg_left hsmall (by norm_num)) hz160 (by positivity) (by positivity)
    _ = (1/2:ℝ)*(X:ℝ)^(11/20:ℝ) := by
      rw [show (11/20:ℝ)=a+160/1000 by dsimp [a];ring,Real.rpow_add hx];ring
    _ ≤ _ := by have : (1:ℝ)≤H := by exact_mod_cast hHp
                linarith

end PrimeHalfGap.Dispersion.NineSieve
end

/- NineSieveAssembly.  -/
section
open Finset Real Filter
namespace PrimeHalfGap.Dispersion.NineSieve

theorem scale_normalized_upper :
    ∃ C:ℝ, 0<C ∧ ∀ᶠ X:ℕ in atTop, let H:=width X; let z:=zCut X
      ∀ s:BoundingSieve, s.totalMass=(H:ℝ)^4 →
        s.prodPrimes.primeFactors=rowPrimes z →
        (∀ p ∈ rowPrimes z,s.nu p=badDensity p) →
        (∀ d:ℕ,d∣s.prodPrimes → |s.rem d| ≤ 16*(H:ℝ)^3*d) →
        (2*Real.log X)^9*s.siftedSum ≤ C*(H:ℝ)^4 := by
  obtain ⟨K,hK,upper⟩ := box_selberg_upper
  refine ⟨K*(4000:ℝ)^9+16,by positivity,?_⟩
  filter_upwards [scales] with X hs
  intro H z s hm hp hv hr
  obtain ⟨hz,hbig,_,_,hlog,hscale⟩ := hs
  have hL : 0<Real.log z := Real.log_pos (by exact_mod_cast (show 1<z by omega))
  let A := (2*Real.log X)^9
  have hA : 0≤A := by dsimp only [A]; positivity
  have hAL : A ≤ 4000^9*(Real.log z)^9 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hlog] : 2*Real.log X≤4000*Real.log z) _
  have hmain : A*(K*(H:ℝ)^4/(Real.log z)^9) ≤ K*4000^9*(H:ℝ)^4 := by
    apply (mul_le_mul_of_nonneg_right hAL (by positivity : 0≤K*(H:ℝ)^4/(Real.log z)^9)).trans_eq
    field_simp [hL.ne']
  have herr : A*(16*(H:ℝ)^3*(z:ℝ)^160)≤16*(H:ℝ)^4 := by
    calc
      _ = 16*(H:ℝ)^3*(A*(z:ℝ)^160) := by ring
      _ ≤ 16*(H:ℝ)^3*H := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_left (upper z H s hz hbig hm hp hv hr) hA).trans
  rw [mul_add]
  exact (add_le_add hmain herr).trans_eq (by ring)

end PrimeHalfGap.Dispersion.NineSieve
end

/- NinePrimeUniformBound.  -/
section
open Finset Filter
namespace PrimeHalfGap.Dispersion.NineSieve

theorem actual_third_moment_uniform :
    ∃ C:ℝ,0<C ∧ ∀ᶠ X:ℕ in atTop,∀ M:ℕ,X≤M → M≤2*X →
      ∑ m ∈ Ioc M (M+width X), (count (width X) m)^3 ≤ C*(width X:ℝ)^4 := by
  obtain ⟨C,hC,ub⟩ := scale_normalized_upper
  refine ⟨C,hC,?_⟩
  filter_upwards [ub,scales,eventually_ge_atTop (5:ℕ)] with X hu hs hX
  intro M hXM hMX
  let H := width X
  let z := zCut X
  have hH : 1≤H := by have h₁ : 5≤z := hs.1;have h₂ : z≤H := hs.2.2.1;omega
  have hgeo : 4*H<X := hs.2.2.2.1
  have hzH : z≤H := hs.2.2.1
  have hfit : 2*H+z≤M := by omega
  let s := tupleSieve M H z
  have hbound := hu s rfl (tuple_prime_factors M H z) (fun p hp => tuple_density_at_prime (mem_filter.mp hp).2)
      (fun d hd => tuple_remainder hH (by omega) hd)
  apply (count_cube_le_survived hX hMX (width_le (by omega)) hzH hfit).trans
  simpa only [s,tuple_siftedSum,survived,mul_comm ((2*Real.log X)^9)] using hbound

theorem actual_center_third_moment_uniform :
    ∃ C:ℝ,0<C ∧ ∀ᶠ X:ℕ in atTop,∀ M:ℕ,X≤M → M≤2*X →
      ∑ m ∈ centers M (width X), (count (width X) m)^3 ≤ C*(width X:ℝ)^4 := by
  obtain ⟨C,hC,h⟩ := actual_third_moment_uniform
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with X hh
  intro M hM hM'
  apply le_trans _ (hh M hM hM')
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro m _ _
  have hweight (n:ℕ):0≤weight n := by unfold weight;split_ifs <;> simp [Real.log_natCast_nonneg]
  exact pow_nonneg (sum_nonneg fun d _ => mul_nonneg (mul_nonneg (hweight d) (hweight (m-d))) (hweight (m+d))) 3

end PrimeHalfGap.Dispersion.NineSieve
end

/- CenterProbabilityExact.  -/
section
open Finset Filter
namespace PrimeHalfGap.Dispersion.Geometry

theorem true_count_third_bound : CountThirdBound :=
  NineSieve.actual_center_third_moment_uniform

theorem frozen_iff_center_excess : FrozenHalfGapStatement ↔ SparseUpperExcess :=
  frozen_iff_sparse_upper_given_third true_count_third_bound

theorem sparse_deficit_of_frozen (h:FrozenHalfGapStatement) : SparseCenterDeficit := by
  change ∀ ε:ℝ, 0<ε → ∃ X₀:ℕ,10≤X₀ ∧ ∀ X≥X₀,∀ M:ℕ,X≤M → M≤2*X →
    variance X M (width X)≤ ε*(width X:ℝ)^3 at h
  intro t ht δ hδ
  obtain ⟨N,_,hN⟩:=h (δ*t^2) (by positivity)
  filter_upwards [eventually_ge_atTop N,Wheel.width_tendsto_atTop.eventually_ge_atTop 1] with X hX hpos
  intro H M hlo hhi
  let B:=(centers M H).filter (fun m=> count H m < (H:ℝ)*(localModel X m-t))
  have hH:0<(H:ℝ) := by exact_mod_cast (show 0<H from hpos)
  have markov : (B.card:ℝ)*(t*H)^2 ≤ variance X M H := calc
    _ = ∑ _m∈B,(t*H)^2 := by simp
    _ ≤ ∑ m∈B,(count H m - (H:ℝ)*localModel X m)^2 := by
      apply sum_le_sum; intro m hm
      have hx: count H m < (H:ℝ)*(localModel X m-t) := (mem_filter.mp hm).2
      rw [←sub_sq_comm]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hx]) 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>sq_nonneg _)
  apply (le_of_mul_le_mul_right (a:=(t*H)^2) _ (by positivity))
  have hh:=hN X hX M hlo hhi
  change variance X M H≤δ*t^2*(H:ℝ)^3 at hh
  exact markov.trans (hh.trans_eq (by ring))

theorem frozen_iff_center_deficit : FrozenHalfGapStatement ↔ SparseCenterDeficit :=
  ⟨sparse_deficit_of_frozen,frozen_of_sparse_deficit_given_third true_count_third_bound⟩

theorem frozen_iff_absolute_first : FrozenHalfGapStatement ↔ CenterAbsoluteFirst :=
  ⟨fun h=>absolute_first_of_sparse_deficit (sparse_deficit_of_frozen h),
   fun h=>frozen_iff_center_excess.mpr (sparse_upper_of_absolute_first h)⟩

end PrimeHalfGap.Dispersion.Geometry
end
