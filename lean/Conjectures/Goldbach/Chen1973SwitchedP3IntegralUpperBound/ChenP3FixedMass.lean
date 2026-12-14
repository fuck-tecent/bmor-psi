import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3Remainder
open Finset
open scoped Classical
namespace ChenP3Remainder

noncomputable def Y (X:ℕ) := ⌈(X:ℝ)^(1/3:ℝ)⌉₊
noncomputable def Z (X:ℕ) := ⌈(X:ℝ)^(1/10:ℝ)⌉₊
noncomputable def pool (X:ℕ) := pairs X (Y X)
def val (t : Pair) := t.1*t.2
private theorem shape {X : ℕ} {t : Pair} (h : t∈pool X) :
    t.1.Prime ∧ Z X≤t.1 ∧ t.1<Y X ∧ 1≤t.2 ∧ val t≤X-1 ∧
    ∃ p q, p.Prime ∧ q.Prime ∧ Y X ≤ p ∧ p≤q ∧ t.2=p*q := by
  obtain ⟨hp,hm⟩ := mem_sigma.mp h
  obtain ⟨hi,pr,_⟩ := mem_filter.mp hp
  obtain ⟨hm,_,hs⟩:=mem_filter.mp hm
  exact ⟨pr,(mem_Ico.mp hi).1,(mem_Ico.mp hi).2,(mem_Icc.mp hm).1,by
    have he := (Nat.le_div_iff_mul_le pr.pos).mp (mem_Icc.mp hm).2
    simpa only [val,Nat.mul_comm] using he,hs⟩

theorem val_injective {X : ℕ} : Set.InjOn val (pool X : Set Pair) := by
  rintro ⟨a,m⟩ ha ⟨b,n⟩ hb he
  obtain ⟨pa,_,lab,_,_,_⟩ := shape ha
  obtain ⟨pb,_,_,_,_,p,q,hp,hq,hyp,hpq,hn⟩ := shape hb
  change a.Prime at pa
  change b.Prime at pb
  change a*m=b*n at he
  change n=p*q at hn
  have hd : a∣b*n := he ▸ dvd_mul_right a m
  have hab : a=b := by
    rcases pa.dvd_mul.mp hd with h|h
    · exact (Nat.prime_dvd_prime_iff_eq pa pb).mp h
    · rw [hn] at h
      rcases pa.dvd_mul.mp h with h|h
      · have e := (Nat.prime_dvd_prime_iff_eq pa hp).mp h
        change a<Y X at lab;omega
      · have e := (Nat.prime_dvd_prime_iff_eq pa hq).mp h
        change a<Y X at lab;omega
  subst b
  have hmn := Nat.eq_of_mul_eq_mul_left pa.pos he
  rw [hmn]

theorem pool_card_le (X : ℕ) (hX : 0<X) : (pool X).card≤X := by
  apply le_trans (b:=(range X).card) _ (card_range X).le
  apply card_le_card_of_injOn val _ val_injective
  intro t ht
  apply mem_range.mpr
  have h := (shape ht).2.2.2.2.1
  omega

noncomputable def pairRem (X d : ℕ) : ℝ :=
  count (pool X) (fun t => d∣X-val t) - iv d*((pool X).card : ℝ)

theorem fixed_mass_bound (X D : ℕ) (hz : 2≤Z X) :
    ∑ d ∈ moduli X D, |pairRem X d| ≤
      (∑ d ∈ moduli X D, |count (pool X) (fun t => d∣X-val t) -
        iv d * count (pool X) (fun t => (val t).Coprime d)|) +
      ((pool X).card:ℝ)*(3*(Real.exp 1*(1+Real.log D)/((Z X:ℝ)-1))) := by
  let S := pool X
  let cost d t := if (val t).Coprime d then 0 else iv d
  have split (d : ℕ) : iv d * (S.card:ℝ) - iv d * count S (fun t => (val t).Coprime d) =
      ∑ t ∈ S, cost d t := by
    unfold count
    simp only [←sum_boole, mul_sum]
    have hc : iv d * (S.card:ℝ) = ∑ t ∈ S, iv d := by simp [mul_comm]
    rw [hc,←sum_sub_distrib]
    apply sum_congr rfl; intro t _
    dsimp only [cost]; split_ifs <;> simp
  have hcost (d : ℕ) (t : Pair) : 0 ≤ cost d t := by dsimp [cost,iv];split_ifs <;> positivity
  have hterm (d : ℕ) : |pairRem X d| ≤ |count S (fun t => d∣X-val t) -
      iv d*count S (fun t => (val t).Coprime d)| + ∑ t ∈ S,cost d t := by
    rw [←split]
    let A := count S (fun t => d∣X-val t)
    let B := iv d*count S (fun t => (val t).Coprime d)
    let C := iv d*(S.card:ℝ)
    have hBC : 0≤C-B := (split d).trans_ge (sum_nonneg (fun t _=>hcost d t))
    change |A-C|≤|A-B|+(C-B)
    rw [show A-C=(A-B)-(C-B) by ring]
    simpa only [abs_of_nonneg hBC] using abs_sub (A-B) (C-B)
  refine (sum_le_sum (fun d _ => hterm d)).trans ?_
  rw [sum_add_distrib]
  apply add_le_add le_rfl
  rw [sum_comm]
  calc
    _ ≤ ∑ _t ∈ S, 3*(Real.exp 1*(1+Real.log D)/((Z X:ℝ)-1)) := by
      apply sum_le_sum; intro t ht
      obtain ⟨ha,hza,hay,_,_,p,q,hp,hq,hyp,hpq,he⟩ := shape ht
      simpa only [cost,val,he] using one_product (X:=X) (D:=D) hz ha hp hq hza
        (show Z X ≤ p by omega) (show Z X ≤ q by omega)
    _ = _ := by simp [S]

end ChenP3Remainder
