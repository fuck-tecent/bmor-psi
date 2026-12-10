import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicPrimePowerGeometricBudget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicMangoldtWeightEnvelope


open Finset

namespace SqrtPrincipalEndpoint

private def small : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}

private theorem small_primes : ∀ p : Fin 53, p.val.Prime → p.val ∈ small := by decide

private noncomputable def ratio (p : ℕ) : ℝ := p / ((p : ℝ) - 1)

private theorem ratio_pos {p : ℕ} (h : 2 ≤ p) : 0 < ratio p := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast h
  unfold ratio
  exact div_pos (by linarith) (by linarith)

private theorem small_prod : ∏ p ∈ small, ratio p ≤ 8 := by
  norm_num [small, ratio, Finset.prod_insert]

private theorem large {p : ℕ} (h : 53 ≤ p) : ratio p ≤ (p : ℝ)^(1/160 : ℝ) := by
  have hp : (53 : ℝ) ≤ p := by exact_mod_cast h
  have hratio : ratio p ≤ 53/52 := by
    unfold ratio
    apply (div_le_iff₀ (by linarith)).2
    linarith
  refine hratio.trans ?_
  rw [one_div,Real.le_rpow_inv_iff_of_pos (by norm_num) (by positivity) (by norm_num)]
  exact (by norm_num : (53/52 : ℝ)^(160 : ℝ) ≤ 53).trans hp

theorem totient_bound {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / n.totient ≤ 8*(n : ℝ)^(1/160 : ℝ) := by
  classical
  let a := n.primeFactors.filter (· < 53)
  let b := n.primeFactors.filter (fun p => ¬ p < 53)
  have prime {p} (hp : p ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors hp
  have ha : a ⊆ small := by
    intro p hp
    obtain ⟨hmem,hlt⟩ := Finset.mem_filter.mp hp
    exact small_primes ⟨p,hlt⟩ (prime hmem)
  have ha' : ∏ p ∈ a, ratio p ≤ 8 := by
    refine le_trans (Finset.prod_le_prod_of_subset_of_one_le₀ ha ?_ ?_) small_prod
    · exact fun p h => (ratio_pos (prime (Finset.mem_filter.mp h).1).two_le).le
    · intro p hp _
      have h2 : 2 ≤ p := by
        simp [small] at hp
        omega
      have h : (2 : ℝ) ≤ p := by exact_mod_cast h2
      exact (le_div_iff₀ (by linarith : 0 < (p:ℝ)-1)).2 (by linarith)
  have hb' : (∏ p ∈ b, ratio p) ≤ (n:ℝ)^(1/160 : ℝ) := by
    calc
      _ ≤ ∏ p ∈ b, (p:ℝ)^(1/160 : ℝ) := Finset.prod_le_prod₀
        (fun p hp => (ratio_pos (prime (Finset.mem_filter.mp hp).1).two_le).le)
        (fun p hp => large (Nat.le_of_not_gt (Finset.mem_filter.mp hp).2))
      _ = (↑(∏ p ∈ b, p) : ℝ)^(1/160 : ℝ) := by
        rw [Nat.cast_prod,Real.finsetProd_rpow]; intro i hi; positivity
      _ ≤ _ := by
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        exact_mod_cast Nat.le_of_dvd hn (dvd_trans
          (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)) (Nat.prod_primeFactors_dvd n))
  have hd : 0 < ∏ p ∈ n.primeFactors, ((p:ℝ)-1) := by
    apply Finset.prod_pos
    intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (prime hp).two_le
    linarith
  have hφ : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have h := Nat.totient_mul_prod_primeFactors n
  have h' : (n.totient:ℝ)*(∏ p ∈ n.primeFactors, (p:ℝ)) =
      (n:ℝ)*(∏ p ∈ n.primeFactors, ((p:ℝ)-1)) := by
    have hh := congrArg (fun t : ℕ => (t : ℝ)) h
    simp only [Nat.cast_mul,Nat.cast_prod] at hh
    rw [hh]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    exact Nat.cast_sub (prime hp).one_le
  calc
    (n:ℝ)/n.totient = ∏ p ∈ n.primeFactors, ratio p := by
      simp only [ratio,Finset.prod_div_distrib]
      exact (div_eq_div_iff hφ.ne' hd.ne').mpr (by linarith only [h'])
    _ = (∏ p ∈ a, ratio p)*(∏ p ∈ b, ratio p) := (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    _ ≤ _ := mul_le_mul ha' hb' (Finset.prod_nonneg (fun p hp =>
      (ratio_pos (prime (Finset.mem_filter.mp hp).1).two_le).le)) (by norm_num)
end SqrtPrincipalEndpoint


namespace NoncoprimeBudget
open Finset

def part (M p q : ℕ) := ∏ t ∈ M.primeFactors.filter (fun t => t ≠ p ∧ t ≠ q), t^M.factorization t

theorem part_dvd (M p q : ℕ) (hm : M ≠ 0) : part M p q ∣ M := by
  nth_rw 2 [Nat.prod_primeFactors_pow_factorization hm]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

theorem power_parts (M p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (∏ t ∈ M.primeFactors.filter (fun t => ¬ t ∣ p^(a+1)*q^(b+1)), t^M.factorization t) =
      part M p (if q ∈ M.primeFactors then q else 0) := by
  unfold part
  congr 1
  ext t
  simp only [mem_filter]
  by_cases ht : t ∈ M.primeFactors
  · have h := Nat.prime_of_mem_primeFactors ht
    have iffP (r k : ℕ) (hr : r.Prime) : t ∣ r^(k+1) ↔ t = r := by
      constructor
      · exact fun e => (Nat.prime_dvd_prime_iff_eq h hr).mp (h.dvd_of_dvd_pow e)
      · rintro rfl; exact dvd_pow_self _ (by omega)
    simp only [ht,true_and,h.dvd_mul,iffP p a hp,iffP q b hq,not_or]
    split_ifs with hh
    · rfl
    · have hn : t ≠ q := fun eq => hh (eq ▸ ht)
      simp [hn,h.ne_zero]
  · simp [ht]

theorem bad_base (M hi p q a b : ℕ) (hm : M ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (ho : Odd (p^(a+1)*q^(b+1))) (hb : ¬ (2^hi*M).Coprime (p^(a+1)*q^(b+1))) :
    p ∈ M.primeFactors ∨ q ∈ M.primeFactors := by
  obtain ⟨t,ht,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp hb
  have htM : t ∣ M := (ht.dvd_mul.mp hd).resolve_left (by
    intro h
    have e := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp (ht.dvd_of_dvd_pow h)
    subst t
    exact ho.not_two_dvd_nat he)
  have hc := Nat.mem_primeFactors.mpr ⟨ht,htM,hm⟩
  rcases ht.dvd_mul.mp he with h|h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq ht hp).mp (ht.dvd_of_dvd_pow h) ▸ hc)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq ht hq).mp (ht.dvd_of_dvd_pow h) ▸ hc)

theorem count (M N : ℕ) (hm : 0 < M) (h : M ≤ N) :
    (M.primeFactors.card:ℝ) ≤ 2*Real.log N := by
  have hd := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd M)
  have hpow : (2:ℕ)^M.primeFactors.card ≤ N := calc
    _ = ∏ _ ∈ M.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ M.primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ N := hd.trans h
  have hh := Real.log_le_log (by positivity : (0:ℝ)<2^M.primeFactors.card)
    (show (2:ℝ)^M.primeFactors.card ≤ N by exact_mod_cast hpow)
  rw [Real.log_pow] at hh
  nlinarith [mul_nonneg (Nat.cast_nonneg M.primeFactors.card : (0:ℝ)≤_)
    (sub_nonneg.mpr (show (1/2:ℝ)≤Real.log 2 by linarith [Real.log_two_gt_d9]))]
end NoncoprimeBudget


namespace NoncoprimeBudget
open Real

theorem scale (n : ℝ) (hn : 4000000000000000000 ≤ n) :
    65536 * (12288 * (1 + log n)^5) * (8*n^(1/160:ℝ)) ≤ n := by
  have hn' : 0 < n := by linarith
  let t := (log n - 61 * log 2)/8
  have hbase : (2:ℝ)^61 ≤ n := by norm_num; linarith
  have ht : 0 ≤ t := by
    have h := log_le_log (by norm_num : (0:ℝ)<2^61) hbase
    rw [log_pow] at h
    dsimp [t]; norm_num at h; linarith
  let v := exp t
  have hv : 1 ≤ v := one_le_exp ht
  have he : t + 1 ≤ v := add_one_le_exp t
  have hlog : log n = 61*log 2 + 8*t := by dsimp [t]; ring
  have hl : 1 + log n ≤ 44*v := by linarith [log_two_lt_d9]
  have hp : n^(1/160:ℝ) ≤ 2*v := by
    rw [rpow_def_of_pos hn',show 2*v=exp (log 2+t) by rw [exp_add,exp_log (by norm_num)]]
    apply exp_le_exp.mpr
    linarith [log_two_gt_d9]
  have hv8 : (2:ℝ)^61 * v^8 = n := by
    have h := congrArg exp hlog
    rw [exp_log hn',exp_add,show (61:ℝ)*log 2 = (61:ℕ)*log 2 by norm_num,
      exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),
      show (8:ℝ)*t=(8:ℕ)*t by norm_num,exp_nat_mul] at h
    exact h.symm
  have h6 : v^6 ≤ v^8 := pow_le_pow_right₀ hv (by decide)
  calc
    _ ≤ 65536 * (12288 * (44*v)^5) * (8*(2*v)) := by
      have hnon : 0 ≤ 1 + log n := by linarith [log_nonneg (show 1 ≤ n by linarith)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hnon hl 5) (by norm_num)) (by norm_num))
        (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity) (by positivity)
    _ = 2124929365979430912*v^6 := by ring
    _ ≤ (2:ℝ)^61*v^8 := by exact mul_le_mul (by norm_num) h6 (by positivity) (by norm_num)
    _ = n := hv8
end NoncoprimeBudget


open Finset Real
namespace NoncoprimeBudget
noncomputable def decay (N n : ℕ) := exp (-(n:ℝ)/N)
noncomputable def projection (d k : ℕ) : ℝ := if d ∣ k then d.totient else 0
noncomputable def kernel (N d n m : ℕ) := decay N n * (projection d (n+m) * decay N m)
noncomputable def tile (N p d K n m : ℕ) : ℝ :=
  ∑ a ∈ range K, if n = p^(a+1) then kernel N d n m else 0
noncomputable def box (T : Finset ℕ) (f : ℕ → ℕ → ℝ) := ∑ n ∈ T, ∑ m ∈ T, f n m

lemma kernel_nonneg (N d n m : ℕ) : 0 ≤ kernel N d n m := by
  unfold kernel decay projection; split_ifs <;> positivity
lemma tile_nonneg (N p d K n m : ℕ) : 0 ≤ tile N p d K n m := by
  apply sum_nonneg; intro a _; split_ifs <;> first | exact kernel_nonneg .. | rfl
lemma tile_hit (N p d K a m : ℕ) (h : a<K) :
    kernel N d (p^(a+1)) m ≤ tile N p d K (p^(a+1)) m := by
  unfold tile
  have hh := single_le_sum (f:=fun b => if p^(a+1)=p^(b+1) then kernel N d (p^(a+1)) m else 0)
    (fun b _ => by split_ifs <;> first | exact kernel_nonneg .. | rfl) (mem_range.mpr h)
  rw [ite_eq_left (rfl : p^(a+1) = p^(a+1))] at hh
  exact hh

lemma box_sum {α : Type*} (T : Finset ℕ) (S : Finset α) (f : α → ℕ → ℕ → ℝ) :
    box T (fun n m => ∑ i ∈ S, f i n m) = ∑ i ∈ S, box T (f i) := by
  unfold box
  simp_rw [sum_comm (s:=T) (t:=S)]
lemma box_add (T : Finset ℕ) (f g : ℕ → ℕ → ℝ) :
    box T (fun n m => f n m + g n m) = box T f + box T g := by simp [box,sum_add_distrib]
lemma box_swap (T : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    box T (fun n m => f m n) = box T f := sum_comm
lemma tile_bound (T : Finset ℕ) (N p d K : ℕ) (hN : 2 ≤ N) (hp : 2 ≤ p)
    (hd : 0 < d) (hdN : d ≤ N) :
    box T (tile N p d K) ≤ 4*(N:ℝ)*(1+log N) := by
  obtain ⟨hpow,hprog⟩ := Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicPrimePowerGeometricBudget N hN
  obtain ⟨hpa,hpt⟩ := hpow p hp
  have row (n : ℕ) : ∑ m ∈ T, kernel N d n m ≤ decay N n * (2*(N:ℝ)) := by
    obtain ⟨hs,ht⟩ := hprog d n hd hdN
    let f := fun m : ℕ => if d ∣ n+m then decay N m else 0
    have hf (m : ℕ) : 0 ≤ f m := by dsimp [f,decay]; split_ifs <;> positivity
    have eq (m : ℕ) : kernel N d n m = decay N n * ((d.totient:ℝ)*f m) := by
      simp only [kernel,projection,f]; split_ifs <;> simp
    rw [sum_congr rfl (fun m _ => eq m), ← mul_sum, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact (mul_le_mul_of_nonneg_left (hs.sum_le_tsum T (fun m _ => hf m)) (by positivity)).trans ht
  unfold tile
  rw [box_sum]
  calc
    _ ≤ ∑ a ∈ range K, decay N (p^(a+1))*(2*(N:ℝ)) := by
      apply sum_le_sum; intro a _
      unfold box
      simp_rw [sum_ite_irrel, sum_const_zero]
      rw [sum_ite_eq']
      split_ifs
      · exact row _
      · unfold decay; positivity
    _ = (∑ a ∈ range K, decay N (p^(a+1)))*(2*(N:ℝ)) := (sum_mul ..).symm
    _ ≤ (2*(1+log N))*(2*(N:ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (hpa.sum_le_tsum _ (fun a _ => (exp_pos _).le)).trans hpt
    _ = _ := by ring
end NoncoprimeBudget

open Finset Real
namespace NoncoprimeBudget

noncomputable def cover (M lo hi K n m : ℕ) : ℝ :=
  ∑ p ∈ M.primeFactors, ∑ q ∈ insert 0 M.primeFactors,
    (tile (2^hi*M) p (2^hi*part M p q) K n m +
      tile (2^hi*M) p (2^(lo-1)*part M p q) K n m)

theorem cover_nonneg (M lo hi K n m : ℕ) : 0 ≤ cover M lo hi K n m :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (tile_nonneg ..) (tile_nonneg ..)

theorem cover_hit (M lo hi K p q a m : ℕ) (hp : p ∈ M.primeFactors)
    (hq : q ∈ insert 0 M.primeFactors) (ha : a < K) :
    let N := 2^hi*M
    let c := part M p q
    let n := p^(a+1)
    kernel N (2^hi*c) n m + kernel N (2^(lo-1)*c) n m ≤ cover M lo hi K n m := by
  intro N c n
  unfold cover
  refine (add_le_add (tile_hit N p (2^hi*c) K a m ha) (tile_hit N p (2^(lo-1)*c) K a m ha)).trans ?_
  refine (single_le_sum (fun i _ => add_nonneg (tile_nonneg N p (2^hi*part M p i) K n m)
    (tile_nonneg N p (2^(lo-1)*part M p i) K n m)) hq).trans ?_
  exact single_le_sum (fun i _ => sum_nonneg (fun j _ => add_nonneg
    (tile_nonneg N i (2^hi*part M i j) K n m) (tile_nonneg N i (2^(lo-1)*part M i j) K n m))) hp

theorem cover_bound (T : Finset ℕ) (M lo hi K : ℕ) (hm : 0<M) (hl : lo ≤ hi)
    (hN : 2 ≤ 2^hi*M) :
    let N := 2^hi*M
    let L := 1+log (N:ℝ)
    box T (cover M lo hi K) ≤ 48*(N:ℝ)*L^3 := by
  intro N L
  have hM : M ≤ N := Nat.le_mul_of_pos_left _ (by positivity)
  have hL : 1 ≤ L := by dsimp [L]; linarith [log_nonneg (show (1:ℝ)≤N by exact_mod_cast (show 1≤N by omega))]
  have hc := count M N hm hM
  have hc1 : (M.primeFactors.card:ℝ) ≤ 2*L := by dsimp only [L]; linarith
  have hc2 : ((insert 0 M.primeFactors).card:ℝ) ≤ 3*L := by
    rw [card_insert_of_notMem (by simp),Nat.cast_add,Nat.cast_one]; linarith
  have hpart (p q : ℕ) : 0 < part M p q ∧ part M p q ≤ M :=
    ⟨Nat.pos_of_dvd_of_pos (part_dvd M p q hm.ne') hm, Nat.le_of_dvd hm (part_dvd M p q hm.ne')⟩
  have ht (p q j : ℕ) (hp : p ∈ M.primeFactors) (hj : j ≤ hi) :
      box T (tile N p (2^j*part M p q) K) ≤ 4*(N:ℝ)*L :=
    tile_bound T N p _ K hN (Nat.prime_of_mem_primeFactors hp).two_le
      (Nat.mul_pos (by positivity) (hpart p q).1)
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hj) (hpart p q).2)
  unfold cover
  rw [box_sum]
  calc
    _ ≤ ∑ _p ∈ M.primeFactors, ∑ _q ∈ insert 0 M.primeFactors, 8*(N:ℝ)*L := by
      apply sum_le_sum; intro p hp; rw [box_sum]
      apply sum_le_sum; intro q _; rw [box_add]
      linarith only [ht p q hi hp le_rfl, ht p q (lo-1) hp (by omega)]
    _ = (M.primeFactors.card:ℝ)*((insert 0 M.primeFactors).card:ℝ)*(8*(N:ℝ)*L) := by simp; ring
    _ ≤ (2*L)*(3*L)*(8*(N:ℝ)*L) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul hc1 hc2 (by positivity) (by positivity)
    _ = _ := by ring
end NoncoprimeBudget


open Finset Real ArithmeticFunction
namespace NoncoprimeBudget
noncomputable def weight (N n m : ℕ) :=
  let x := (n:ℝ)/N
  let y := (m:ℝ)/N
  let r := x+y
  sqrt (x*y)*r^64*exp (84*(1-r))*sinc (Real.pi*(r-1))^2*vonMangoldt n*vonMangoldt m

def cp (M n m : ℕ) := ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ n*m), p^M.factorization p
noncomputable def projections (M lo hi n m : ℕ) :=
  projection (2^hi*cp M n m) (n+m) + projection (2^(lo-1)*cp M n m) (n+m)
noncomputable def pay (M lo hi n m : ℕ) :=
  decay (2^hi*M) n * decay (2^hi*M) m * projections M lo hi n m
noncomputable def defect (M lo hi n m : ℕ) : ℝ :=
  if Odd n ∧ Odd m ∧ ¬ (2^hi*M).Coprime (n*m) then
    weight (2^hi*M) n m * projections M lo hi n m else 0
lemma proj_pos (M lo hi n m : ℕ) : 0 ≤ projections M lo hi n m := by
  unfold projections projection
  split_ifs <;> positivity
lemma def_pos (M lo hi n m : ℕ) (hN : 2 ≤ 2^hi*M) : 0 ≤ defect M lo hi n m := by
  unfold defect
  split_ifs
  · exact mul_nonneg (Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicMangoldtWeightEnvelope _ n m hN).1
      (proj_pos ..)
  · rfl
lemma pay_swap (M lo hi n m : ℕ) : pay M lo hi n m = pay M lo hi m n := by
  simp only [pay,projections,cp,Nat.mul_comm n m,Nat.add_comm n m,mul_comm (decay _ n) (decay _ m)]
lemma pay_le (M lo hi K p q a b : ℕ) (hp : p ∈ M.primeFactors) (hq : q.Prime) (ha : a<K) :
    pay M lo hi (p^(a+1)) (q^(b+1)) ≤ cover M lo hi K (p^(a+1)) (q^(b+1)) := by
  let s := if q ∈ M.primeFactors then q else 0
  have hs : s ∈ insert 0 M.primeFactors := by dsimp [s]; split_ifs <;> simp_all
  have h := cover_hit M lo hi K p s a (q^(b+1)) hp hs ha
  dsimp only at h
  refine le_trans (le_of_eq ?_) h
  simp only [pay,projections,cp,power_parts M p q a b (Nat.prime_of_mem_primeFactors hp) hq,kernel,s]
  ring
lemma majorant (M lo hi K n m : ℕ) (hm : M≠0) (hN : 2≤2^hi*M) (hn : n<K) (hm' : m<K) :
    let N := 2^hi*M
    let L := 1+log (N:ℝ)
    defect M lo hi n m ≤ 128*L^2*(cover M lo hi K n m + cover M lo hi K m n) := by
  intro N L
  have hnz : 0≤128*L^2*(cover M lo hi K n m + cover M lo hi K m n) :=
    mul_nonneg (by positivity) (add_nonneg (cover_nonneg ..) (cover_nonneg ..))
  unfold defect
  split_ifs with H
  · by_cases h1 : vonMangoldt n = 0
    · simpa [weight,h1] using hnz
    by_cases h2 : vonMangoldt m = 0
    · simpa [weight,h2] using hnz
    have he := (Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicMangoldtWeightEnvelope N n m hN).2
    have he' : exp (-((n:ℝ)+m)/N) = decay N n*decay N m := by
      unfold decay; rw [← exp_add]; congr 1; ring
    have hw : weight N n m ≤ 128*L^2*(decay N n*decay N m) := he.trans_eq (by rw [he'])
    calc
      _ ≤ 128*L^2*pay M lo hi n m := by
        unfold pay; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hw (proj_pos ..)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        obtain ⟨p,a,hp,rfl⟩ := (isPrimePow_iff_pow_succ _).mp (vonMangoldt_ne_zero_iff.mp h1)
        obtain ⟨q,b,hq,rfl⟩ := (isPrimePow_iff_pow_succ _).mp (vonMangoldt_ne_zero_iff.mp h2)
        have hp' := Nat.prime_iff.mpr hp
        have hq' := Nat.prime_iff.mpr hq
        rcases bad_base M hi p q a b hm hp' hq' (H.1.mul H.2.1) H.2.2 with h|h
        · exact (pay_le M lo hi K p q a b h hq' (by have := Nat.lt_pow_self (n:=a+1) hp'.one_lt; omega)).trans
            (le_add_of_nonneg_right (cover_nonneg ..))
        · rw [pay_swap]
          exact (pay_le M lo hi K q p b a h hp' (by have := Nat.lt_pow_self (n:=b+1) hq'.one_lt; omega)).trans
            (le_add_of_nonneg_left (cover_nonneg ..))
  · exact hnz
end NoncoprimeBudget


open Finset Real
namespace NoncoprimeBudget

theorem total (M lo hi : ℕ) (hm : 0 < M) (hl : lo ≤ hi) (hN : 4000000000000000000 ≤ 2^hi*M) :
    let N := 2^hi*M
    let f := fun z : ℕ × ℕ => defect M lo hi z.1 z.2
    Summable f ∧ (∑' z, f z)/((N:ℝ)*(N.totient:ℝ)) ≤ 1/65536 := by
  intro N f
  let L := 1+log (N:ℝ)
  have hN₂ : 2 ≤ N := by dsimp [N]; omega
  have hpos : 0 < N := by omega
  have hNr : (0:ℝ) < N := by exact_mod_cast hpos
  have hφ : (0:ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr hpos
  have hf : 0 ≤ f := fun z => def_pos M lo hi z.1 z.2 hN₂
  have finite_bound (S : Finset (ℕ × ℕ)) : ∑ z ∈ S, f z ≤ 12288*L^5*(N:ℝ) := by
    let T := S.image Prod.fst ∪ S.image Prod.snd
    let K := T.sup id + 1
    have hT {t} (ht : t ∈ T) : t<K := Nat.lt_succ_of_le (Finset.le_sup (f:=id) ht)
    have hsub : S ⊆ T ×ˢ T := fun z hz => mem_product.mpr
      ⟨mem_union_left _ (mem_image_of_mem _ hz),mem_union_right _ (mem_image_of_mem _ hz)⟩
    have hb := cover_bound T M lo hi K hm hl hN₂
    change box T (cover M lo hi K) ≤ 48*(N:ℝ)*L^3 at hb
    calc
      _ ≤ ∑ z ∈ T ×ˢ T, f z := sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hf z)
      _ = box T (defect M lo hi) := by rw [sum_product]; rfl
      _ ≤ box T (fun n m => 128*L^2*(cover M lo hi K n m+cover M lo hi K m n)) := by
        apply sum_le_sum; intro n hn; apply sum_le_sum; intro m hm'
        exact majorant M lo hi K n m hm.ne' hN₂ (hT hn) (hT hm')
      _ = 128*L^2*(box T (cover M lo hi K)+box T (cover M lo hi K)) := by
        simp only [box,← mul_sum,sum_add_distrib]
        rw [sum_comm (s:=T) (t:=T) (f:=fun i j => cover M lo hi K j i)]
      _ ≤ 128*L^2*(48*(N:ℝ)*L^3+48*(N:ℝ)*L^3) :=
        mul_le_mul_of_nonneg_left (add_le_add hb hb) (by positivity)
      _ = _ := by ring
  refine ⟨summable_of_sum_le hf finite_bound, (div_le_iff₀ (mul_pos hNr hφ)).mpr ?_⟩
  have hs := Real.tsum_le_of_sum_le hf finite_bound
  have ht := (div_le_iff₀ hφ).mp (SqrtPrincipalEndpoint.totient_bound hpos)
  have hn : 4000000000000000000 ≤ (N:ℝ) := by exact_mod_cast hN
  have hc := scale (N:ℝ) hn
  change 65536*(12288*L^5)*(8*(N:ℝ)^(1/160:ℝ)) ≤ N at hc
  have hL : 0 ≤ L := by dsimp [L]; linarith [log_nonneg (show (1:ℝ)≤N by linarith [hn])]
  have ha : 65536*(12288*L^5)*(N:ℝ) ≤ (N:ℝ)*(N.totient:ℝ) := calc
    _ ≤ 65536*(12288*L^5)*(8*(N:ℝ)^(1/160:ℝ)*(N.totient:ℝ)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = (65536*(12288*L^5)*(8*(N:ℝ)^(1/160:ℝ)))*(N.totient:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hφ.le
  linarith only [hs,ha]
end NoncoprimeBudget

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicNoncoprimeSpectrumBudget : (by
  classical
  exact
    let L := fun (N : ℕ) => 1+Real.log (N : ℝ)
    let weight := fun (N n m : ℕ) =>
      let x := (n : ℝ)/(N : ℝ)
      let y := (m : ℝ)/(N : ℝ)
      let r := x+y
      Real.sqrt (x*y)*r^64*Real.exp (84*(1-r))*Real.sinc (Real.pi*(r-1))^2*
        ArithmeticFunction.vonMangoldt n*ArithmeticFunction.vonMangoldt m
    let coprimePart := fun (M n m : ℕ) =>
      ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ n*m), p^(M.factorization p)
    let proj := fun (d k : ℕ) => if d ∣ k then (d.totient : ℝ) else 0
    ∀ (M lo hi : ℕ), Odd M → 1 ≤ lo → lo ≤ hi →
      let N := 2^hi*M
      4000000000000000000 ≤ N →
      let defect := fun z : ℕ × ℕ =>
        if Odd z.1 ∧ Odd z.2 ∧ ¬ N.Coprime (z.1*z.2) then
          let c := coprimePart M z.1 z.2
          weight N z.1 z.2 *
            (proj (2^hi*c) (z.1+z.2)+proj (2^(lo-1)*c) (z.1+z.2))
        else 0
      Summable defect ∧
      (∑' z : ℕ × ℕ, defect z)/((N : ℝ)*(N.totient : ℝ)) ≤ 1/65536) := by
  intro _L weight cp proj M lo hi hodd hlo hhi N hN defect
  have hm : 0 < M := by obtain ⟨k,hk⟩ := hodd; omega
  exact NoncoprimeBudget.total M lo hi hm hhi hN
