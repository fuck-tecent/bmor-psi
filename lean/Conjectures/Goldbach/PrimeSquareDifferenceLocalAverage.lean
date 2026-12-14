import Mathlib
import Conjectures.Goldbach.CentralSecondMoment

open Finset
namespace DyadicPairs
noncomputable section

def window (x : ℕ) := (Icc x (2*x)).filter Even
def pairs (A B : Finset ℕ) (n : ℕ) :=
  (A ×ˢ B).filter fun z => z.1 + z.2 = n
def mass (A B : Finset ℕ) (Y n : ℕ) : ℝ :=
  ((pairs A B n).card : ℝ) * Real.log Y ^ 2

def good (x Y : ℕ) (A : Finset ℕ) :=
  ∀ p ∈ A, p.Prime ∧ 2 < p ∧ x ≤ 2*p ∧ p ≤ x ∧ Y ≤ p^2

lemma lands {x Y : ℕ} {A B : Finset ℕ} (ha : good x Y A) (hb : good x Y B)
    (z : ℕ × ℕ) (hz : z ∈ A ×ˢ B) : z.1 + z.2 ∈ window x := by
  obtain ⟨h1,h2⟩ := mem_product.mp hz
  obtain ⟨hp,ht,hp1,hp2,_⟩ := ha _ h1
  obtain ⟨hq,hu,hq1,hq2,_⟩ := hb _ h2
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
    (hp.odd_of_ne_two (by omega)).add_odd (hq.odd_of_ne_two (by omega))⟩

lemma halfLog {Y p : ℕ} (hy : 1 ≤ Y) (hp : Y ≤ p^2) :
    Real.log Y ≤ 2 * Real.log p := by
  have h := Real.log_le_log (show (0:ℝ) < Y by exact_mod_cast hy)
    (show (Y:ℝ) ≤ (p:ℝ)^2 by exact_mod_cast hp)
  simpa [Real.log_pow] using h

lemma pair_bound {x Y : ℕ} {A B : Finset ℕ} (hy : 1 ≤ Y)
    (ha : good x Y A) (hb : good x Y B) (n : ℕ) :
    mass A B Y n ≤ 4 * GoldbachFiniteSieve.centralMass n := by
  let w := fun k : ℕ => if k.Prime then Real.log (k : ℝ) else 0
  let T := (range (n+1)).filter (fun k => n ≤ 3*k ∧ 3*k ≤ 2*n)
  have hw (p : ℕ) : 0 ≤ w p := by
    unfold w
    split
    · rename_i hp
      exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    · exact le_rfl
  have hi : Set.InjOn Prod.fst (pairs A B n : Set (ℕ × ℕ)) := by
    rintro ⟨p,q⟩ h ⟨r,s⟩ k e
    obtain ⟨_,hp⟩ := mem_filter.mp h
    obtain ⟨_,hr⟩ := mem_filter.mp k
    dsimp only at hp hr e
    exact Prod.ext e (show q = s by omega)
  have hs : (pairs A B n).image Prod.fst ⊆ T := by
    intro p h
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
    obtain ⟨hz,he⟩ := mem_filter.mp hab
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    obtain ⟨_,_,h3,h4,_⟩ := ha _ h1
    obtain ⟨_,_,h5,h6,_⟩ := hb _ h2
    simp only [T, mem_filter, mem_range]
    dsimp only at *
    omega
  calc
    _ = ∑ _z ∈ pairs A B n, Real.log Y ^ 2 := by simp [mass]
    _ ≤ ∑ z ∈ pairs A B n, 4 * (w z.1 * w (n-z.1)) := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨hm,he⟩ := mem_filter.mp hz
      obtain ⟨h1,h2⟩ := mem_product.mp hm
      obtain ⟨hp,_,_,_,hp'⟩ := ha _ h1
      obtain ⟨hq,_,_,_,hq'⟩ := hb _ h2
      have hl := Real.log_nonneg (show (1:ℝ) ≤ Y by exact_mod_cast hy)
      simp only [show n-z.1 = z.2 by omega,w,ite_eq_left hp,ite_eq_left hq]
      have h := halfLog hy hp'
      linarith only [mul_le_mul h (halfLog hy hq') hl (hl.trans h)]
    _ = 4 * ∑ p ∈ (pairs A B n).image Prod.fst, w p * w (n-p) := by
      rw [sum_image hi, mul_sum]
    _ ≤ 4 * ∑ p ∈ T, w p * w (n-p) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
        (fun p _ _ => mul_nonneg (hw p) (hw _))) (by norm_num)
    _ = _ := rfl

theorem energy :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ x ≥ N, ∀ Y : ℕ, 1 ≤ Y →
      ∀ A B : Finset ℕ, good x Y A → good x Y B →
      (∑ n ∈ window x, mass A B Y n ^ 2) ≤ K * (x:ℝ)^3 := by
  obtain ⟨K,hK,N,hN⟩ := Conjectures.Goldbach.CentralSecondMoment
  refine ⟨16*K,by positivity,N,fun x hx Y hy A B ha hb => ?_⟩
  have he : (∑ n ∈ window x, GoldbachFiniteSieve.centralMass n ^ 2) ≤ K*(x:ℝ)^3 := hN x hx
  calc
    _ ≤ ∑ n ∈ window x, 16 * GoldbachFiniteSieve.centralMass n ^ 2 := by
      refine sum_le_sum fun n _ => ?_
      have h := pow_le_pow_left₀ (show 0 ≤ mass A B Y n by unfold mass; positivity)
        (pair_bound hy ha hb n) 2
      linarith only [h]
    _ ≤ _ := by rw [← mul_sum, mul_assoc]; exact mul_le_mul_of_nonneg_left he (by norm_num)
end
end DyadicPairs

open Finset
namespace DyadicPairs
noncomputable section

def oddFactors (n : ℕ) := n.primeFactors.filter (2 < ·)
def factor (p : ℕ) : ℝ := 1 + 1 / ((p:ℝ)-2)
def W (n : ℕ) : ℝ := ∏ p ∈ oddFactors n, factor p

lemma factor_ge {p : ℕ} (hp : 2 < p) : 1 ≤ factor p := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  exact le_add_of_nonneg_right (div_nonneg zero_le_one (by linarith))

lemma Wmul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : W (a*b) ≤ W a * W b := by
  have h : oddFactors (a*b) = oddFactors a ∪ oddFactors b := by
    simp only [oddFactors, Nat.primeFactors_mul ha.ne' hb.ne', filter_union]
  have hg (n : ℕ) (p : ℕ) (hp : p ∈ oddFactors n) : 1 ≤ factor p :=
    factor_ge (mem_filter.mp hp).2
  have h1 : 1 ≤ ∏ p ∈ oddFactors a ∩ oddFactors b, factor p :=
    one_le_prod₀ fun p hp => hg a p (mem_inter.mp hp).1
  have h2 : 0 ≤ W (a*b) := zero_le_one.trans (one_le_prod₀ (hg _))
  calc
    _ ≤ W (a*b) * (∏ p ∈ oddFactors a ∩ oddFactors b, factor p) := le_mul_of_one_le_right h2 h1
    _ = _ := by unfold W; rw [h,prod_union_inter]

lemma localFourth (p : ℕ) (hp : 2 < p) : factor p ^ 4 ≤ 1 + 45/(p:ℝ) := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  let t := 1 / ((p:ℝ)-2)
  have hp0 : (0:ℝ) < p := by linarith
  have hd : (0:ℝ) < p-2 := by linarith
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hv : t ≤ 3/(p:ℝ) := (div_le_div_iff₀ hd hp0).mpr (by linarith)
  have hs : t^2 ≤ t := by nlinarith
  have hh : (1+t)^2 ≤ 1+3*t := by linarith
  calc
    _ = ((1+t)^2)^2 := by rw [← pow_mul]; rfl
    _ ≤ (1+3*t)^2 := pow_le_pow_left₀ (by positivity) hh 2
    _ ≤ 1+15*t := by linarith
    _ ≤ _ := by rw [show 45/(p:ℝ) = 15*(3/p) by ring]; linarith

def U : ℝ := Real.exp (45 * ∑' p : ℕ, 1/(p:ℝ)^2)
lemma Upos : 0 < U := Real.exp_pos _

lemma euler (s : Finset ℕ) : (∏ p ∈ s, (1 + (45/(p:ℝ))/p)) ≤ U := by
  calc
    _ ≤ ∏ p ∈ s, Real.exp (45 * (1/(p:ℝ)^2)) := by
      refine prod_le_prod₀ (fun p _ => by positivity) (fun p _ => ?_)
      rw [show 1+45/(p:ℝ)/p = 45 * (1/(p:ℝ)^2)+1 by ring]
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_sum,← mul_sum,U]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum s
          (fun _ _ => by positivity)) (by norm_num))

-- Adapt the divisor expansion in Conjectures.Goldbach.CentralFactorSquare to the fourth power.
def wt (t : Finset ℕ) : ℝ := ∏ p ∈ t, 45/(p:ℝ)
def den (t : Finset ℕ) : ℕ := ∏ p ∈ t, p
lemma wt_nonneg (t : Finset ℕ) : 0 ≤ wt t := prod_nonneg fun _ _ => by positivity

lemma expand {n M : ℕ} (hn : n ≤ M) :
    W n ^ 4 ≤ ∑ t ∈ (Icc 1 M).powerset, if den t ∣ n then wt t else 0 := by
  have hd (t : Finset ℕ) (ht : t ∈ (oddFactors n).powerset) : den t ∣ n := by
    have hs : t ⊆ n.primeFactors := (mem_powerset.mp ht).trans (filter_subset _ _)
    exact (prod_dvd_prod_of_subset t n.primeFactors id hs).trans n.prod_primeFactors_dvd
  have sub : oddFactors n ⊆ Icc 1 M := by
    intro p hp
    obtain ⟨h,ho⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨by omega,(Nat.le_of_mem_primeFactors h).trans hn⟩
  calc
    _ ≤ ∏ p ∈ oddFactors n, (1 + 45/(p:ℝ)) := by
      rw [W,← prod_pow]
      exact prod_le_prod₀ (fun p _ => by positivity) (fun p hp => localFourth p (mem_filter.mp hp).2)
    _ = ∑ t ∈ (oddFactors n).powerset, wt t := prod_one_add _
    _ = ∑ t ∈ (oddFactors n).powerset, if den t ∣ n then wt t else 0 :=
      sum_congr rfl fun t ht => (ite_eq_left (hd t ht)).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun t ht => mem_powerset.mpr ((mem_powerset.mp ht).trans sub)
      · intro t _ _
        split
        · exact wt_nonneg t
        · exact le_rfl

lemma fourth (M : ℕ) : (∑ n ∈ Icc 1 M, W n ^ 4) ≤ M * U := by
  have count (d : ℕ) : ((Icc 1 M).filter (fun n => d ∣ n)).card = M/d := by
    have eq : (Icc 1 M).filter (fun n => d ∣ n) = (range M.succ).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
      ext n
      simp only [mem_filter,mem_Icc,mem_range]
      omega
    rw [eq,Nat.card_multiples']
  calc
    _ ≤ ∑ n ∈ Icc 1 M, ∑ t ∈ (Icc 1 M).powerset, if den t ∣ n then wt t else 0 :=
      sum_le_sum fun n hn => expand (mem_Icc.mp hn).2
    _ = ∑ t ∈ (Icc 1 M).powerset, ∑ n ∈ Icc 1 M, if den t ∣ n then wt t else 0 := sum_comm
    _ ≤ ∑ t ∈ (Icc 1 M).powerset, (M:ℝ) * ∏ p ∈ t, 45/(p:ℝ)/p := by
      refine sum_le_sum fun t _ => ?_
      rw [← sum_filter,sum_const,count,nsmul_eq_mul]
      calc
        _ ≤ (M:ℝ) / (den t:ℝ) * wt t := mul_le_mul_of_nonneg_right Nat.cast_div_le (wt_nonneg _)
        _ = _ := by rw [prod_div_distrib]; simp only [wt,den,Nat.cast_prod]; ring
    _ = (M:ℝ) * ∏ p ∈ Icc 1 M, (1 + 45/(p:ℝ)/p) := by rw [← mul_sum,prod_one_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (euler _) (Nat.cast_nonneg _)



def plus (z : ℕ × ℕ) := z.1 + z.2
def gap (z : ℕ × ℕ) := z.1 - z.2
def tri (P : Finset ℕ) := (P ×ˢ P).filter fun z => z.2 < z.1
def hits (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) :=
  (s ×ˢ s).filter fun z => f z.1 = f z.2

-- Count ordered collisions by their common value.
lemma collision (s : Finset (ℕ × ℕ)) (t : Finset ℕ) (f : ℕ × ℕ → ℕ)
    (h : ∀ z ∈ s, f z ∈ t) :
    ∑ n ∈ t, ((s.filter fun z => f z = n).card : ℝ)^2 = ((hits s f).card:ℝ) := by
  have hmap : Set.MapsTo (fun q => f q.1) (hits s f : Set ((ℕ × ℕ) × ℕ × ℕ)) t :=
    fun q hq => h _ (mem_product.mp (mem_filter.mp hq).1).1
  rw [card_eq_sum_card_fiberwise hmap,Nat.cast_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← Nat.cast_pow,sq,← card_product]
  congr 2
  ext q
  simp only [hits,mem_filter,mem_product]
  grind

lemma gap_le_sum (P : Finset ℕ) :
    (hits (tri P) gap).card ≤ (hits (P ×ˢ P) plus).card := by
  refine card_le_card_of_injOn (fun q => ((q.1.1,q.2.2),(q.2.1,q.1.2))) ?_ ?_
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ h
    change ((a,b),(c,d)) ∈ hits (tri P) gap at h
    change ((a,d),(c,b)) ∈ hits (P ×ˢ P) plus
    obtain ⟨hm,he⟩ := mem_filter.mp h
    obtain ⟨h1,h2⟩ := mem_product.mp hm
    obtain ⟨hu,hab⟩ := mem_filter.mp h1
    obtain ⟨hv,hcd⟩ := mem_filter.mp h2
    obtain ⟨ha,hb⟩ := mem_product.mp hu
    obtain ⟨hc,hd⟩ := mem_product.mp hv
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha,hd⟩,mem_product.mpr ⟨hc,hb⟩⟩,?_⟩
    simp only [gap,plus] at he hab hcd ⊢
    omega
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ _ ⟨⟨e,f⟩,⟨g,h⟩⟩ _ he
    simp only [Prod.mk.injEq] at he ⊢
    tauto

lemma scale {x Y : ℕ} {P : Finset ℕ} (hp : good x Y P) {K : ℝ}
    (he : (∑ n ∈ window x, mass P P Y n ^ 2) ≤ K*(x:ℝ)^3) :
    ((hits (P ×ˢ P) plus).card:ℝ) * (Real.log Y ^ 2)^2 ≤ K*(x:ℝ)^3 := by
  rw [← collision _ (window x) plus (lands hp hp),sum_mul]
  simp only [mass,pairs,mul_pow] at he
  exact he

lemma weighted {Y : ℕ} (hy : 0 < Y) (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ)
    (h : ∀ z ∈ s, f z ∈ Icc 1 Y) {K : ℝ}
    (he : ((hits s f).card:ℝ) * (Real.log Y ^ 2)^2 ≤ K*(Y:ℝ)^3) :
    (∑ z ∈ s, W (f z)^2) * Real.log Y ^ 2 ≤ (K+U)*(Y:ℝ)^2 := by
  let r := fun n => ((s.filter fun z => f z = n).card:ℝ) * Real.log Y ^ 2
  have h1 : (∑ n ∈ Icc 1 Y, r n ^ 2) ≤ K * (Y:ℝ)^3 := by
    simp only [r,mul_pow,← sum_mul,collision s _ f h]
    exact he
  have h2 : (∑ z ∈ s, W (f z)^2) * Real.log Y ^ 2 =
      ∑ n ∈ Icc 1 Y, r n * W n ^ 2 := by
    rw [← sum_fiberwise_of_maps_to h (fun z => W (f z)^2),sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_congr (s₂ := s.filter fun z => f z = n) (g := fun _ => W n ^ 2)
      rfl (fun z hz => by rw [(mem_filter.mp hz).2]),sum_const,nsmul_eq_mul]
    unfold r
    ring
  rw [h2]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Y by exact_mod_cast hy)
  calc
    _ ≤ ∑ n ∈ Icc 1 Y, (r n ^ 2 + W n ^ 4 * Y^2) := by
      rw [sum_mul]
      refine sum_le_sum fun n _ => ?_
      nlinarith only [sq_nonneg (r n - W n^2 * Y),sq_nonneg (r n),sq_nonneg (W n^2 * Y)]
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul]
      linarith only [h1,mul_le_mul_of_nonneg_right (fourth Y) (sq_nonneg (Y:ℝ))]

def term (p q : ℕ) : ℝ := if q < p then W (p-q)^2 else 0

lemma ordered {p q : ℕ} (h : q < p) :
    W (Nat.dist (p^2) (q^2)) ≤ W (p+q)^2 + term p q + term q p := by
  rw [Nat.dist_eq_sub_of_le_right (Nat.pow_le_pow_left h.le 2),Nat.sq_sub_sq]
  refine (Wmul (by omega) (by omega)).trans ?_
  simp only [term,ite_eq_left h,ite_eq_right (not_lt.mpr h.le)]
  nlinarith [sq_nonneg (W (p+q) - W (p-q))]

lemma split_pairs (P : Finset ℕ) :
    (∑ p ∈ P, ∑ q ∈ P.erase p, W (Nat.dist (p^2) (q^2))) ≤
      (∑ z ∈ P ×ˢ P, W (plus z)^2) + 2 * ∑ z ∈ tri P, W (gap z)^2 := by
  calc
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, (W (p+q)^2 + term p q + term q p) := by
      refine sum_le_sum fun p hp => ?_
      refine le_trans (b := ∑ q ∈ P.erase p, (W (p+q)^2 + term p q + term q p)) ?_ ?_
      · refine sum_le_sum fun q hq => ?_
        rcases lt_or_gt_of_ne (mem_erase.mp hq).1 with h | h
        · exact ordered h
        · rw [Nat.dist_comm, Nat.add_comm p q,add_right_comm]
          exact ordered h
      · apply sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        intro q _ _
        unfold term
        split_ifs <;> positivity
    _ = _ := by
      rw [tri,sum_filter,sum_product,sum_product]
      simp only [plus,gap,sum_add_distrib,term]
      rw [sum_comm (s := P) (t := P) (f := fun p q => if p < q then W (q-p)^2 else 0)]
      ring

end
end DyadicPairs

open DyadicPairs

theorem Conjectures.Goldbach.PrimeSquareDifferenceLocalAverage : (by
  classical
  exact
    let W := fun d : ℕ =>
      ∏ l ∈ d.primeFactors.filter (fun l => 2 < l), (1+1/((l : ℝ)-2))
    ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,
      let P := (Finset.Icc 2 Y).filter fun p => Nat.Prime p ∧ Y ≤ 4*p ∧ 2*p ≤ Y
      (∑ p ∈ P, ∑ q ∈ P.erase p, W (Nat.dist (p^2) (q^2))) *
        Real.log Y ^ 2 ≤ C * (Y : ℝ)^2) := by
  intro weight
  obtain ⟨K,hK,N,hN⟩ := energy
  have hu := Upos
  refine ⟨3*(K+U),by positivity,max (2*N) 16,?_⟩
  intro Y hY P
  have hn : 2*N ≤ Y := (le_max_left ..).trans hY
  have hy : 16 ≤ Y := (le_max_right ..).trans hY
  have hy1 : 0 < Y := by omega
  let x := Y/2
  have hx : x ≤ Y := by unfold x; omega
  have hp : good x Y P := by
    intro p h
    obtain ⟨_,pr,hl,hh⟩ := mem_filter.mp h
    unfold x
    exact ⟨pr,by omega,by omega,by omega,by nlinarith [show 4 ≤ p by omega]⟩
  have he : ((hits (P ×ˢ P) plus).card:ℝ) * (Real.log Y ^ 2)^2 ≤ K*(Y:ℝ)^3 :=
    (scale hp (hN x (by unfold x; omega) Y hy1 P P hp hp)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast hx) 3) hK.le)
  have hd : ((hits (tri P) gap).card:ℝ) * (Real.log Y ^ 2)^2 ≤ K*(Y:ℝ)^3 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (gap_le_sum P)) (sq_nonneg _)).trans he
  have ha : ∀ z ∈ P ×ˢ P, plus z ∈ Icc 1 Y := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp (lands hp hp z hz)).1
    unfold x at h1 h2
    unfold plus
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hb : ∀ z ∈ tri P, gap z ∈ Icc 1 Y := by
    intro z hz
    obtain ⟨hm,hl⟩ := mem_filter.mp hz
    have h := (mem_Icc.mp (ha z hm)).2
    unfold plus at h
    unfold gap
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  refine (mul_le_mul_of_nonneg_right (split_pairs P) (sq_nonneg (Real.log Y))).trans ?_
  linarith only [weighted hy1 _ _ ha he,weighted hy1 _ _ hb hd]
