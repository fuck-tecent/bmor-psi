import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.BaseDirect

-- Adapted from the Goldbach community proof Greaves1982WeightedSieveRoughP2Goldbach.
namespace OriginSieve
open Finset Filter MeasureTheory intervalIntegral
open BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect
open scoped BigOperators Classical Topology
noncomputable section

lemma chen_cases (m z y : ℕ) (hm : 0 < m) (hy : m < y ^ 3)
    (hrough : ∀ q : ℕ, q.Prime → q < z → ¬ q ∣ m) (hlen : 2 < m.primeFactorsList.length) :
    (∃ a, a.Prime ∧ z ≤ a ∧ a < y ∧ a ^ 2 ∣ m) ∨
    (∃ a b, a.Prime ∧ b.Prime ∧ z ≤ a ∧ z ≤ b ∧ a < y ∧ b < y ∧ a ≠ b ∧ a ∣ m ∧ b ∣ m) ∨
    (∃ a b c, a.Prime ∧ b.Prime ∧ c.Prime ∧ z ≤ a ∧ a < y ∧ y ≤ b ∧ b ≤ c ∧ a * b * c = m) := by
  have hp := Nat.prod_primeFactorsList hm.ne'
  have hs := (Nat.primeFactorsList_sorted m).pairwise
  have hall : ∀ q ∈ m.primeFactorsList, q.Prime := fun _ h => Nat.prime_of_mem_primeFactorsList h
  obtain ⟨a, b, c, l, he⟩ : ∃ a b c l, m.primeFactorsList = a :: b :: c :: l := by
    cases h : m.primeFactorsList with
    | nil => simp [h] at hlen
    | cons a l =>
      cases l with
      | nil => simp [h] at hlen
      | cons b l =>
        cases l with
        | nil => simp [h] at hlen
        | cons c l => exact ⟨_, _, _, _, rfl⟩
  rw [he] at hp hs hall
  simp only [List.prod_cons] at hp
  have ap := hall a (by simp)
  have bp := hall b (by simp)
  have cp := hall c (by simp)
  have ab : a ≤ b := (List.pairwise_cons.mp hs).1 b (by simp)
  have hs' := (List.pairwise_cons.mp hs).2
  have bc : b ≤ c := (List.pairwise_cons.mp hs').1 c (by simp)
  have hd (q : ℕ) (hq : q ∈ a :: b :: c :: l) : q ∣ m := by
    rw [← Nat.prod_primeFactorsList hm.ne', he]
    exact List.dvd_prod hq
  have ad := hd a (by simp)
  have bd := hd b (by simp)
  have az : z ≤ a := by by_contra! h; exact hrough a ap h ad
  have posprod (t : List ℕ) (ht : ∀ d ∈ t, d.Prime) : 1 ≤ t.prod := by
    induction t with
    | nil => simp
    | cons d t ih =>
      rw [List.prod_cons]
      exact Nat.mul_pos (ht d (by simp)).pos (ih (fun e he => ht e (by simp [he])))
  have hl := posprod l (fun e he => hall e (by simp [he]))
  have ay : a < y := by
    by_contra! hh
    have hbound : y * y * (y * 1) ≤ a * b * (c * l.prod) := by gcongr <;> omega
    nlinarith only [hbound, hp, hy]
  by_cases by' : b < y
  · by_cases eq : a = b
    · left
      refine ⟨a, ap, az, ay, c * l.prod, ?_⟩
      rw [← hp, ← eq]; ring
    · exact Or.inr (Or.inl ⟨a, b, ap, bp, az, az.trans ab, ay, by', eq, ad, bd⟩)
  · right; right
    refine ⟨a, b, c, ap, bp, cp, az, ay, by omega, bc, ?_⟩
    cases l with
    | nil => simpa [mul_assoc] using hp
    | cons d t =>
      have cd : c ≤ d := (List.pairwise_cons.mp (List.pairwise_cons.mp hs').2).1 d (by simp)
      have ht := posprod t (fun e he => hall e (by simp [he]))
      simp only [List.prod_cons] at hp
      have hbound : 1 * (y * (y * (y * 1))) ≤ a * (b * (c * (d * t.prod))) := by
        gcongr <;> first | exact ap.pos | omega
      nlinarith only [hbound, hp, hy]

lemma chen_swap (P Q : Finset ℕ) (h : ℕ → ℕ → Prop) [DecidableRel h] :
    (∑ q ∈ Q, ((P.filter (h q)).card : ℝ)) =
    ∑ p ∈ P, ((Q.filter (fun q => h q p)).card : ℝ) := by
  simp only [Finset.natCast_card_filter]
  rw [Finset.sum_comm]

def z (N : ℕ) := ⌈(N : ℝ) ^ αg⌉₊
def y (N : ℕ) := ⌈(N : ℝ) ^ (1/3 : ℝ)⌉₊

def triples (N n : ℕ) : Prop :=
  ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ z N ≤ a ∧ a < y N ∧
    y N ≤ b ∧ b ≤ c ∧ a*b*c = n

def squares (N n : ℕ) : Prop :=
  ∃ a : ℕ, z N ≤ a ∧ a < y N ∧ a^2 ∣ n

def count (I : Finset ℕ) (P : ℕ → Prop) : ℝ :=
  ((I.filter P).card : ℝ)

def good (n : ℕ) := 1 < n ∧ ArithmeticFunction.cardFactors n ≤ 2

def losses (I : Finset ℕ) (N : ℕ) :=
  count I (fun n => ¬ Nat.Coprime N n) + count I (squares N) + 1/2 * count I (triples N)

lemma cube {N : ℕ} (hN : 0 < N) : N ≤ (y N)^3 := by
  have h : (N : ℝ) ≤ (y N : ℝ)^3 := calc
    _ = ((N : ℝ) ^ (1/3 : ℝ)) ^ (3 : ℕ) := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  exact_mod_cast h

lemma count_sum (I : Finset ℕ) (P : ℕ → Prop) :
    count I P = ∑ n ∈ I, if P n then (1 : ℝ) else 0 := by
  simp only [count, Finset.natCast_card_filter]

set_option maxHeartbeats 500000 in
lemma switching (N : ℕ) (he : Even N) (I : Finset ℕ)
    (hi : ∀ n ∈ I, 1 < n ∧ n < N) :
    score I N ≤ count I good + losses I N := by
  let rough := fun n : ℕ => ∀ q ∈ sift N, ¬ q ∣ n
  let hit := fun q n : ℕ => q ∣ n ∧ rough n
  have hs (q : ℕ) : sieveCount (I.filter (fun m => q ∣ m)) (fun _ => 1) (sift N) =
      ((I.filter (hit q)).card : ℝ) := by
    rw [sieveCount_const_one, filter_filter]
  unfold score losses
  simp_rw [hs, sieveCount_const_one, chen_swap I (marks N) hit, count_sum]
  rw [Finset.natCast_card_filter, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hl,hu⟩ := hi n hn
  have hn3 := hu.trans_le (cube (by omega))
  have hc₀ : (0 : ℝ) ≤ ((marks N).filter (fun q => hit q n)).card := Nat.cast_nonneg _
  change (if rough n then (1 : ℝ) else 0) - _ ≤ _
  by_cases hr : rough n
  case neg =>
    rw [ite_eq_right hr]
    split_ifs <;> linarith
  rw [if_pos hr]
  by_cases hg : good n
  · rw [ite_eq_left hg]
    split_ifs <;> linarith
  rw [ite_eq_right hg]
  by_cases hnN : ¬ N.Coprime n
  · rw [ite_eq_left hnN]
    split_ifs <;> linarith
  rw [ite_eq_right hnN]
  have hcop := not_not.mp hnN
  have hnd (a : ℕ) (pa : a.Prime) (ha : a ∣ n) : ¬ a ∣ N :=
    fun h => pa.ne_one (Nat.eq_one_of_dvd_coprimes hcop h ha)
  have hr' (q : ℕ) (pq : q.Prime) (hq : q < z N) (hd : q ∣ n) : False := by
    have hq2 : 2 < q := lt_of_le_of_ne pq.two_le (by
      intro h
      exact hnd q pq hd (h ▸ even_iff_two_dvd.mp he))
    exact hr q (mem_filter.mpr ⟨mem_range.mpr hq, pq, hq2, by simpa using hnd q pq hd⟩) hd
  have hmark (a : ℕ) (pa : a.Prime) (za : z N ≤ a) (ay : a < y N) (ad : a ∣ n) :
      a ∈ (marks N).filter (fun q => hit q n) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨za,ay⟩,pa⟩,
      by simpa using hnd a pa ad⟩, ad,hr⟩
  have hlen : 2 < n.primeFactorsList.length := by
    by_contra! h
    exact hg ⟨hl,by simpa [ArithmeticFunction.cardFactors_apply] using h⟩
  rcases chen_cases n (z N) (y N) (by omega) hn3 hr' hlen with
    ⟨a,pa,za,ay,ad⟩ | ⟨a,b,pa,pb,za,zb,ay,by',hab,ad,bd⟩ | ht
  · rw [ite_eq_left (show squares N n from ⟨a,za,ay,ad⟩)]
    split_ifs <;> linarith
  · have h2 : (2 : ℝ) ≤ ((marks N).filter (fun q => hit q n)).card := by
      exact_mod_cast (show 2 ≤ ((marks N).filter (fun q => hit q n)).card from
        one_lt_card.mpr ⟨a,hmark a pa za ay ad,b,hmark b pb zb by' bd,hab⟩)
    split_ifs <;> linarith
  · rw [ite_eq_left (show triples N n from ht)]
    obtain ⟨a,b,c,pa,_,_,za,ay,_,_,heq⟩ := ht
    have h1 : (1 : ℝ) ≤ ((marks N).filter (fun q => hit q n)).card := by
      exact_mod_cast (show 1 ≤ ((marks N).filter (fun q => hit q n)).card from
        card_pos.mpr ⟨a,hmark a pa za ay ⟨b*c,by rw [← heq, mul_assoc]⟩⟩)
    split_ifs <;> linarith

end
end OriginSieve
