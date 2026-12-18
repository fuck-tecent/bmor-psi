import Mathlib

/- OEIS A251758. Reverse the divisors by taking their complements.
After division by n² each edge of the list has weight 1/(a*b).
The part with composite divisors is controlled via unordered pairs of primes. -/

open Finset
namespace DivisorPath

def ds (n : ℕ) := (List.range (n+1)).filter (· ∣ n)
def raw (l : List ℕ) := ((l.zip l.tail).map (fun p => p.1 * p.2)).sum
def val (n : ℕ) := if raw (ds n) = 0 then 0 else n^2 / raw (ds n)
def r (d : ℕ) : ℚ := (d : ℚ)⁻¹
def w (d : ℕ) := r d ^ 2
def sc : ℕ → List ℕ → ℚ
  | _, [] => 0
  | a, b :: l => r a * r b + sc b l

variable {n d a b : ℕ} {l : List ℕ}

lemma mem_ds (hn : 0 < n) : d ∈ ds n ↔ d ∣ n := by
  simp only [ds, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.lt_succ_iff]
  exact ⟨And.right, fun h => ⟨Nat.le_of_dvd hn h, h⟩⟩

lemma sorted (n : ℕ) : (ds n).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

lemma anti (hn : 0 < n) : (ds n).map (n / ·) = (ds n).reverse := by
  have hs : ((ds n).map (n / ·)).Pairwise (· > ·) := by
    apply List.pairwise_map.mpr
    refine (sorted n).imp_of_mem fun {i j} hi hj hij => ?_
    have h₁ := (mem_ds hn).mp hi
    have h₂ := (mem_ds hn).mp hj
    have hp := Nat.pos_of_dvd_of_pos h₁ hn
    change n / j < n / i
    refine lt_of_le_of_ne (Nat.div_le_div_left hij.le hp) ?_
    intro h
    have := congrArg (n / ·) h
    rw [Nat.div_div_self h₂ hn.ne', Nat.div_div_self h₁ hn.ne'] at this
    exact hij.ne this.symm
  have ht : (ds n).reverse.Pairwise (· > ·) := List.pairwise_reverse.mpr (sorted n)
  apply List.Perm.eq_of_pairwise' hs ht
  rw [List.perm_ext_iff_of_nodup hs.nodup ht.nodup]
  intro x
  simp only [List.mem_map, List.mem_reverse, mem_ds hn]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact Nat.div_dvd_of_dvd hd
  · exact fun h => ⟨n / x, Nat.div_dvd_of_dvd h, Nat.div_div_self h hn.ne'⟩

lemma raw_cons (a b : ℕ) (l : List ℕ) :
    raw (a :: b :: l) = a*b + raw (b :: l) := by simp [raw]

lemma raw_snoc (l : List ℕ) (a b : ℕ) :
    raw ((a :: l).reverse ++ [b]) = raw (a :: l).reverse + a*b := by
  rw [List.reverse_cons, List.append_assoc, List.singleton_append]
  have aux (t : List ℕ) : raw (t ++ [a,b]) = raw (t ++ [a]) + a*b := by
      induction t with
      | nil => simp [raw]
      | cons x t h =>
        cases t with
        | nil => simp [raw]
        | cons y ys =>
          simp only [List.cons_append, raw_cons] at h ⊢
          omega
  exact aux _

lemma raw_reverse (l : List ℕ) : raw l.reverse = raw l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [List.reverse_cons, raw_snoc, ih, raw_cons, add_comm, mul_comm b]

lemma complement (hn : 0 < n) (hd : d ∣ n) : ((n / d : ℕ) : ℚ) = n * r d := by
  have hp := Nat.pos_of_dvd_of_pos hd hn
  rw [r, ← div_eq_mul_inv, eq_div_iff (by positivity)]
  exact_mod_cast Nat.div_mul_cancel hd

lemma norm_raw (hn : 0 < n) (a : ℕ) (l : List ℕ) (hl : ds n = a :: l) :
    (raw (ds n) : ℚ) = (n:ℚ)^2 * sc a l := by
  rw [← raw_reverse, ← anti hn, hl]
  have h : ∀ d ∈ a :: l, d ∣ n := by rw [← hl]; exact fun _ => (mem_ds hn).mp
  clear hl
  induction l generalizing a with
  | nil => simp [raw, sc]
  | cons b l ih =>
    rw [List.map_cons, List.map_cons, raw_cons, Nat.cast_add, Nat.cast_mul,
      complement hn (h a (by simp)), complement hn (h b (by simp)), sc]
    have ht := ih b (fun d hd => h d (List.mem_cons_of_mem _ hd))
    rw [List.map_cons] at ht
    rw [ht]
    ring

lemma rpos (a : ℕ) : 0 ≤ r a := by unfold r; positivity
lemma rmono (ha : 0 < a) (h : a ≤ b) : r b ≤ r a := by
  unfold r
  exact inv_anti₀ (by positivity) (by exact_mod_cast h)

lemma snonneg (a : ℕ) (l : List ℕ) : 0 ≤ sc a l := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b l ih => exact add_nonneg (mul_nonneg (rpos _) (rpos _)) (ih b)

def ref : Finset ℕ := {11,13,17,19,23,29,31,37}
def target : ℕ := 35336848261
def rough (n : ℕ) := ∀ d : ℕ, d ∣ n → 1 < d → 11 ≤ d

lemma refsize : ref.card = 8 := by decide
lemma refprod : ∏ d ∈ ref, d = target := by
  norm_num [ref, target, Finset.prod_insert]

lemma refmem (p : ℕ) (hp : p.Prime) (hl : 11 ≤ p) (hu : p ≤ 37) : p ∈ ref := by
  interval_cases p <;> (revert hp; decide)

lemma missing (p : ℕ) (h : p ∈ ref) : 0 < p ∧ p ≤ 37 := by
  simp [ref] at h
  rcases h with h|h|h|h|h|h|h|h <;> omega

lemma outside (hr : rough n) (p : ℕ) (h : p ∈ n.primeFactors) (h' : p ∉ ref) :
    37 < p := by
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp h
  exact lt_of_not_ge fun hu => h' (refmem p hp (hr _ hd hp.one_lt) hu)

lemma card_limit (hn : 0 < n) (ht : n ≤ target) (hr : rough n) :
    n.primeFactors.card ≤ 8 ∧ (n < target → n.primeFactors.card ≤ 7) := by
  let P := n.primeFactors
  let I := P ∩ ref
  have hi : I ⊆ P := inter_subset_left
  have hj : I ⊆ ref := inter_subset_right
  have hb : (∏ p ∈ ref \ I, p) ≤ 37 ^ (ref \ I).card := by
    refine (prod_le_prod (s := ref \ I) (g := fun _ => 37)
      (f := fun p => p) (fun i h => (missing i (mem_sdiff.mp h).1).2)).trans_eq ?_
    rw [prod_const]
  have hc : 37 ^ (P \ I).card ≤ ∏ p ∈ P \ I, p := by
    rw [← prod_const]
    apply prod_le_prod
    intro i h
    obtain ⟨hi, hn⟩ := mem_sdiff.mp h
    exact (outside hr _ hi fun hm => hn (mem_inter.mpr ⟨hi, hm⟩)).le
  have hx : target ≤ 37 ^ (ref \ I).card * ∏ i ∈ I, i := by
    rw [← refprod, ← prod_sdiff hj]
    exact Nat.mul_le_mul_right _ hb
  have hy : 37 ^ (P \ I).card * ∏ i ∈ I, i ≤ n := by
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [prod_sdiff hi]
    exact Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _)
  have hz : 0 < ∏ i ∈ I, i := prod_pos (fun p hp => (missing _ (hj hp)).1)
  have h₁ := card_sdiff_add_card_eq_card hi
  have h₂ := card_sdiff_add_card_eq_card hj
  rw [refsize] at h₂
  change P.card ≤ 8 ∧ (n < target → P.card ≤ 7)
  constructor
  · by_contra! h
    have he : (ref \ I).card < (P \ I).card := by omega
    exact (not_lt.mpr ht) (hx.trans_lt ((Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide : 1 < 37) he) hz).trans_le hy))
  · intro h
    by_contra! he
    have he' : (ref \ I).card ≤ (P \ I).card := by omega
    exact h.not_ge (hx.trans ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < 37) he')).trans hy))

lemma wmono (ha : 0 < a) (h : a ≤ b) : w b ≤ w a :=
  pow_le_pow_left₀ (rpos _) (rmono ha h) 2

lemma prime_sum_bound (hr : rough n) (hcard : n.primeFactors.card ≤ 8)
    (f : ℕ → ℚ) (hf : 0 ≤ f 37) (hm : ∀ {a b}, 0 < a → a ≤ b → f b ≤ f a) :
    ∑ i ∈ n.primeFactors, f i ≤ ∑ i ∈ ref, f i := by
  let P := n.primeFactors
  let I := P ∩ ref
  have hi : I ⊆ P := inter_subset_left
  have hj : I ⊆ ref := inter_subset_right
  have h : (P \ I).card ≤ (ref \ I).card := by
    rw [card_sdiff_of_subset hi, card_sdiff_of_subset hj, refsize]
    exact Nat.sub_le_sub_right hcard _
  change ∑ i ∈ P, f i ≤ _
  rw [← sum_sdiff hi, ← sum_sdiff hj]
  apply add_le_add_left
  calc
    _ ≤ ∑ _ ∈ P \ I, f 37 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
      exact hm (by decide) (outside hr i hi fun h => hn (mem_inter.mpr ⟨hi,h⟩)).le
    _ ≤ ∑ _ ∈ ref \ I, f 37 := by
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hf
    _ ≤ _ := sum_le_sum fun i hi =>
      (show f 37 ≤ f i from hm (missing i (mem_sdiff.mp hi).1).1 (missing i (mem_sdiff.mp hi).1).2)

def comps (n : ℕ) := n.divisors.filter (fun d => d ≠ 1 ∧ ¬d.Prime)
def pairSet (P : Finset ℕ) := (P ×ˢ P).filter (fun z => z.1 ≤ z.2)
lemma wn (a : ℕ) : 0 ≤ w a := sq_nonneg _
lemma wm (a b : ℕ) : w (a*b) = w a * w b := by simp [w,r,mul_pow,mul_comm]

lemma double_count (P : Finset ℕ) :
    2 * ∑ z ∈ pairSet P, w z.1 * w z.2 =
    (∑ p ∈ P, w p)^2 + ∑ p ∈ P, w p ^ 2 := by
  let A (i j : ℕ) : ℚ := if i ≤ j then w i * w j else 0
  have h (i j : ℕ) : A i j + A j i =
      w i * w j + if i = j then w i ^ 2 else 0 := by
    rcases lt_trichotomy i j with h|h|h
    · simp [A,h.le,not_le.mpr h,h.ne]
    · subst i; simp [A,pow_two]
    · simp [A,h.le,not_le.mpr h,h.ne',mul_comm]
  rw [pairSet, sum_filter, sum_product, two_mul]
  change (∑ i ∈ P, ∑ j ∈ P, A i j) + (∑ i ∈ P, ∑ j ∈ P, A i j) = _
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib, h]
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_ite_eq, sq]
  congr 1
  exact sum_congr rfl fun i hi => by simp [hi]

lemma cover_sum {α : Type} (s : Finset α) (f : α → ℕ) :
    ∑ i ∈ s.image f, w i ≤ ∑ i ∈ s, w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [image_insert, sum_insert hx]
    by_cases h : f x ∈ s.image f
    · rw [insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left (wn _))
    · rw [sum_insert h]
      exact add_le_add le_rfl ih

lemma pair_cover (hd : d ∈ comps n) :
    ∃ p ∈ pairSet n.primeFactors, ∃ e ∈ n.divisors, p.1 * p.2 * e = d := by
  obtain ⟨hd, h₁, h₂⟩ := mem_filter.mp hd
  obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hd
  obtain ⟨p, hp, hp'⟩ := Nat.exists_prime_and_dvd h₁
  have hx : d / p ≠ 1 := by
    intro h
    have he := Nat.mul_div_cancel' hp'
    rw [h,mul_one] at he
    exact h₂ (he ▸ hp)
  obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd hx
  have hpq := (Nat.dvd_div_iff_mul_dvd hp').mp hq'
  have hq'' : q ∣ d := dvd_trans (dvd_mul_left _ _) hpq
  have mp := Nat.mem_primeFactors.mpr ⟨hp,dvd_trans hp' hd,hn⟩
  have mq := Nat.mem_primeFactors.mpr ⟨hq,dvd_trans hq'' hd,hn⟩
  have he := Nat.mem_divisors.mpr ⟨dvd_trans (Nat.div_dvd_of_dvd hpq) hd, hn⟩
  rcases le_total p q with h|h
  · exact ⟨(p,q), mem_filter.mpr ⟨mem_product.mpr ⟨mp,mq⟩,h⟩, _, he, Nat.mul_div_cancel' hpq⟩
  · refine ⟨(q,p), mem_filter.mpr ⟨mem_product.mpr ⟨mq,mp⟩,h⟩, _, he, ?_⟩
    change q * p * _ = d
    rw [mul_comm q, Nat.mul_div_cancel' hpq]

lemma comp_bound (n : ℕ) :
    (∑ d ∈ comps n, w d) ≤ (∑ p ∈ pairSet n.primeFactors, w p.1 * w p.2) *
      ∑ d ∈ n.divisors, w d := by
  let B := pairSet n.primeFactors ×ˢ n.divisors
  let f := fun z : (ℕ × ℕ) × ℕ => z.1.1 * z.1.2 * z.2
  have h : comps n ⊆ B.image f := by
    intro d hd
    obtain ⟨p,hp,e,he,eq⟩ := pair_cover hd
    exact mem_image.mpr ⟨(p,e),mem_product.mpr ⟨hp,he⟩,eq⟩
  refine (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => wn _)).trans ((cover_sum B f).trans_eq ?_)
  simp only [B, f, sum_product, wm, ← mul_sum, ← sum_mul]

lemma sum_union_w (s t : Finset ℕ) :
    (∑ d ∈ s ∪ t, w d) ≤ (∑ d ∈ s, w d) + ∑ d ∈ t, w d := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => wn _)

lemma total_w (n : ℕ) :
    (∑ d ∈ n.divisors, w d) ≤ 1 + (∑ d ∈ n.primeFactors, w d) + ∑ d ∈ comps n, w d := by
  have hs : n.divisors ⊆ ({1} : Finset ℕ) ∪ n.primeFactors ∪ comps n := by
    intro d hd
    by_cases h : d = 1
    · subst d; simp
    by_cases hp : d.Prime
    · exact mem_union_left _ (mem_union_right _ (Nat.mem_primeFactors.mpr
        ⟨hp, Nat.mem_divisors.mp hd⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hd,h,hp⟩)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => wn _)).trans
    ((sum_union_w _ _).trans (add_le_add ((sum_union_w _ _).trans_eq ?_) le_rfl))
  simp [w,r]

set_option maxHeartbeats 800000 in
lemma weights (hr : rough n) (hcard : n.primeFactors.card ≤ 8) :
    (∑ p ∈ n.primeFactors, w p) ≤ 253/10000 ∧ (∑ d ∈ comps n, w d) ≤ 1/2500 := by
  have hP : (∑ p ∈ n.primeFactors, w p) ≤ 253/10000 := by
    refine (prime_sum_bound hr hcard w (wn _) (fun ha h => wmono ha h)).trans ?_
    norm_num [ref, sum_insert, w, r]
  have hQ : (∑ p ∈ n.primeFactors, w p ^ 2) ≤ 13/100000 := by
    refine (prime_sum_bound hr hcard (fun p => w p ^ 2) (sq_nonneg _)
      (fun ha h => pow_le_pow_left₀ (wn _) (wmono ha h) 2)).trans ?_
    norm_num [ref, sum_insert, w, r]
  have hp : 0 ≤ ∑ p ∈ n.primeFactors, w p := sum_nonneg fun _ _ => wn _
  have hb : (∑ p ∈ pairSet n.primeFactors, w p.1 * w p.2) ≤ 386/1000000 := by
    linarith [double_count n.primeFactors, pow_le_pow_left₀ hp hP 2]
  have hn : 0 ≤ ∑ d ∈ n.divisors, w d := sum_nonneg fun _ _ => wn _
  have hc := (comp_bound n).trans (mul_le_mul_of_nonneg_right hb hn)
  exact ⟨hP, by linarith [total_w n]⟩

lemma crude (hs : (a :: l).Pairwise (· < ·)) (hb : 0 < b) (hl : ∀ i ∈ l, b ≤ i) :
    sc a l ≤ r a * r b + ∑ i ∈ l.toFinset, w i := by
  induction l generalizing a b with
  | nil => simpa [sc] using mul_nonneg (rpos a) (rpos b)
  | cons d l ih =>
    have hd := hl d (by simp)
    have hs' := (List.pairwise_cons.mp hs).2
    have hnd := (List.nodup_cons.mp hs'.nodup).1
    have ht := ih hs' (hb.trans_le hd) (fun i h => ((List.pairwise_cons.mp hs').1 i h).le)
    rw [sc, List.toFinset_cons, sum_insert (by simpa using hnd), w, pow_two]
    exact add_le_add (mul_le_mul_of_nonneg_left (rmono hb hd) (rpos _)) ht

def good (n : ℕ) (l : List ℕ) := ∀ i ∈ l, 11 ≤ i ∧ i ∣ n ∧ (¬ i.Prime → 121 ≤ i)

lemma good_of (hr : rough n) (hl : ∀ i ∈ l, 1 < i ∧ i ∣ n) : good n l := by
  intro i hi
  obtain ⟨hpos,hd⟩ := hl i hi
  refine ⟨hr i hd hpos, hd, fun h => ?_⟩
  have hx := hr i.minFac (dvd_trans (Nat.minFac_dvd i) hd)
    (Nat.minFac_prime hpos.ne').one_lt
  exact (Nat.pow_le_pow_left hx 2).trans (Nat.minFac_sq_le_self (by omega) h)

lemma separate (hn : 0 < n) (hg : good n l) :
    (∑ i ∈ l.toFinset, w i) ≤
      (∑ i ∈ l.toFinset.filter Nat.Prime, w i) + ∑ i ∈ comps n, w i := by
  rw [← sum_filter_add_sum_filter_not l.toFinset Nat.Prime]
  apply add_le_add le_rfl
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => wn _)
  intro i h
  obtain ⟨hi,hp⟩ := mem_filter.mp h
  obtain ⟨hb,hd,_⟩ := hg i (List.mem_toFinset.mp hi)
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩,by omega,hp⟩

def stage (A k : ℕ) (cost : ℚ) := ∀ {n a : ℕ} {l : List ℕ}, 0 < n →
  good n l → (a :: l).Pairwise (· < ·) → A ≤ a →
  (l.toFinset.filter Nat.Prime).card ≤ k →
  sc a l ≤ cost + ∑ d ∈ comps n, w d

lemma tail_price {A k : ℕ} {cost : ℚ} (hA : 0 < A)
    (hc : r A * r 121 + k * w 121 ≤ cost)
    (hn : 0 < n) (hg : good n l) (hs : (a :: l).Pairwise (· < ·))
    (ha : A ≤ a) (hk : (l.toFinset.filter Nat.Prime).card ≤ k)
    (hl : ∀ i ∈ l, 121 ≤ i) :
    sc a l ≤ cost + ∑ d ∈ comps n, w d := by
  have hp : (∑ i ∈ l.toFinset.filter Nat.Prime, w i) ≤ k * w 121 := by
    refine (sum_le_card_nsmul _ _ _ (fun i hi =>
      wmono (by decide : 0 < 121) (hl i (List.mem_toFinset.mp (mem_filter.mp hi).1)))).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (wn _)
  refine (crude hs (by decide : 0 < 121) hl).trans ?_
  linarith [mul_le_mul_of_nonneg_right (rmono hA ha) (rpos 121), separate hn hg]

lemma stage_zero {A : ℕ} {z : ℚ} (hA : 0 < A) (hz : r A * r 121 ≤ z) : stage A 0 z := by
  intro n a l hn hg hs ha hk
  refine tail_price hA (by simpa using hz) hn hg hs ha hk ?_
  intro i hi
  apply (hg i hi).2.2
  intro hp
  have hmem : i ∈ l.toFinset.filter Nat.Prime := mem_filter.mpr ⟨List.mem_toFinset.mpr hi,hp⟩
  have := card_pos.mpr (show (l.toFinset.filter Nat.Prime).Nonempty from ⟨i,hmem⟩)
  omega

lemma stage_step {A B k : ℕ} {z t : ℚ} (ht : stage B k t) (hA : 0 < A) (hB : 0 < B)
    (next : ∀ i : ℕ, 11 ≤ i → A < i → i.Prime → B ≤ i)
    (hc : r A * r 121 + ((k+1 : ℕ):ℚ) * w 121 ≤ z)
    (he : r A * r B + t ≤ z) : stage A (k+1) z := by
  intro n a l hn hg hs ha hk
  by_cases hl : ∀ i ∈ l, 121 ≤ i
  · exact tail_price hA hc hn hg hs ha hk hl
  push Not at hl
  obtain ⟨i,hi,hi'⟩ := hl
  cases l with
  | nil => simp at hi
  | cons p l =>
    obtain ⟨hpa,hs'⟩ := List.pairwise_cons.mp hs
    have hp : p ≤ i := by
      rcases List.mem_cons.mp hi with rfl|h
      · exact le_rfl
      exact ((List.pairwise_cons.mp hs').1 _ h).le
    obtain ⟨hlo,_,hcomp⟩ := hg p (by simp)
    have hpr : p.Prime := Classical.byContradiction fun h => (hp.trans_lt hi').not_ge (hcomp h)
    have hpb := next p hlo (ha.trans_lt (hpa p (by simp))) hpr
    have hnot : p ∉ l.toFinset.filter Nat.Prime := fun h =>
      (List.nodup_cons.mp hs'.nodup).1 (List.mem_toFinset.mp (mem_filter.mp h).1)
    rw [List.toFinset_cons, filter_insert, ite_eq_left hpr, card_insert_of_notMem hnot] at hk
    have hg' : good n l := fun j hj => hg j (List.mem_cons_of_mem _ hj)
    have h' := ht hn hg' hs' hpb (by omega)
    rw [sc]
    have hmul := mul_le_mul (rmono hA ha) (rmono hB hpb) (rpos _) (rpos _)
    linarith

-- The successive prices round upwards in units of 10⁻⁸.
lemma seven : stage 1 7 (11068952/100000000) := by
  have h7 : stage 31 0 (26660/100000000) :=
    stage_zero (by decide) (by norm_num [r])
  have h6 : stage 29 1 (137895/100000000) := by
    refine stage_step h7 (by decide) (by decide) ?_ (by norm_num [r,w]) (by norm_num [r])
    intro p h₁ h₂ hp
    by_contra! h
    interval_cases p
    revert hp
    decide
  have h5 : stage 23 2 (287821/100000000) := by
    refine stage_step h6 (by decide) (by decide) ?_ (by norm_num [r,w]) (by norm_num [r])
    intro p h₁ h₂ hp
    by_contra! h
    interval_cases p <;> (revert hp; decide)
  have h4 : stage 19 3 (516654/100000000) := by
    refine stage_step h5 (by decide) (by decide) ?_ (by norm_num [r,w]) (by norm_num [r])
    intro p h₁ h₂ hp
    by_contra! h
    interval_cases p <;> (revert hp; decide)
  have h3 : stage 17 4 (826252/100000000) := by
    refine stage_step h4 (by decide) (by decide) ?_ (by norm_num [r,w]) (by norm_num [r])
    intro p h₁ h₂ hp
    by_contra! h
    interval_cases p
    revert hp
    decide
  have h2 : stage 13 5 (1278741/100000000) := by
    refine stage_step h3 (by decide) (by decide) ?_ (by norm_num [r,w]) (by norm_num [r])
    intro p h₁ h₂ hp
    by_contra! h
    interval_cases p <;> (revert hp; decide)
  have h1 : stage 11 6 (1978042/100000000) := by
    refine stage_step h2 (by decide) (by decide) ?_ (by norm_num [r,w]) (by norm_num [r])
    intro p h₁ h₂ hp
    by_contra! h
    interval_cases p
    revert hp
    decide
  have h0 : stage 1 7 (11068952/100000000) := by
    refine stage_step h1 (by decide) (by decide) ?_ (by norm_num [r,w]) (by norm_num [r])
    intro p h₁ h₂ hp
    exact h₁
  exact @h0

lemma head_one (hn : 0 < n) : ∃ l, ds n = 1 :: l := by
  have h := (mem_ds (d := 1) hn).mpr (one_dvd _)
  have hs := sorted n
  cases he : ds n with
  | nil => rw [he] at h; simp at h
  | cons a l =>
    rw [he] at h hs
    have hp := Nat.pos_of_dvd_of_pos ((mem_ds hn).mp (show a ∈ ds n by rw [he]; simp)) hn
    rcases List.mem_cons.mp h with h|h
    · exact ⟨l, by rw [h]⟩
    · have := (List.pairwise_cons.mp hs).1 1 h
      omega

lemma listed (hn : 0 < n) (hl : ds n = 1 :: l) : d ∈ l ↔ 1 < d ∧ d ∣ n := by
  have hs := sorted n
  rw [hl,List.pairwise_cons] at hs
  have ht := mem_ds (d := d) hn
  rw [hl,List.mem_cons] at ht
  exact ⟨fun h => ⟨hs.1 _ h, ht.mp (.inr h)⟩,
    fun ⟨h,h'⟩ => (ht.mpr h').resolve_left h.ne'⟩

lemma prime_list (hn : 0 < n) (hl : ds n = 1 :: l) :
    l.toFinset.filter Nat.Prime = n.primeFactors := by
  ext p
  rw [mem_filter, List.mem_toFinset, listed hn hl, Nat.mem_primeFactors]
  exact ⟨fun ⟨⟨_,h⟩, hp⟩ => ⟨hp,h,hn.ne'⟩, fun ⟨hp,h,_⟩ => ⟨⟨hp.one_lt,h⟩,hp⟩⟩

lemma lower_list (q : List ℕ) (hq : q.Pairwise (· < ·)) (hsub : ∀ i ∈ q, i ∈ l)
    (ha : 0 < a) (hab : a ≤ b) (hs : (a :: l).Pairwise (· < ·)) :
    sc b q ≤ sc a l := by
  induction q generalizing a b l with
  | nil => exact snonneg _ _
  | cons p q ih =>
    have hp := hsub p (by simp)
    cases l with
    | nil => simp at hp
    | cons c l =>
      obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hs
      have hcp : c ≤ p := by
        rcases List.mem_cons.mp hp with rfl|hp
        · exact le_rfl
        exact ((List.pairwise_cons.mp h₂).1 _ hp).le
      obtain ⟨h₃,h₄⟩ := List.pairwise_cons.mp hq
      have hc := ha.trans (h₁ c (by simp))
      have hsub' : ∀ i ∈ q, i ∈ l := by
        intro i hi
        exact (List.mem_cons.mp (hsub i (List.mem_cons_of_mem _ hi))).resolve_left
          (hcp.trans_lt (h₃ i hi)).ne'
      rw [sc,sc]
      exact add_le_add (mul_le_mul (rmono ha hab) (rmono hc hcp) (rpos _) (rpos _))
        (ih h₄ hsub' hc hcp h₂)

lemma sandwich (hn : 0 < n) (hl : ds n = 1 :: l) :
    val n = 8 ↔ 1/9 < sc 1 l ∧ sc 1 l ≤ 1/8 := by
  have ht := norm_raw hn 1 l hl
  have hp : 0 < (n:ℚ)^2 := by positivity
  have he : val n = 8 ↔ 8 * raw (ds n) ≤ n^2 ∧ n^2 < 9 * raw (ds n) := by
    unfold val
    by_cases hz : raw (ds n) = 0
    · simp [hz]
    rw [ite_eq_right hz]
    have h := Nat.pos_of_ne_zero hz
    rw [show n ^ 2 / raw (ds n) = 8 ↔ 8 ≤ n ^ 2 / raw (ds n) ∧ n ^ 2 / raw (ds n) < 9 by omega,
      Nat.le_div_iff_mul_le h, Nat.div_lt_iff_lt_mul h]
  rw [he]
  have hq : 8 * raw (ds n) ≤ n^2 ∧ n^2 < 9 * raw (ds n) ↔
      8 * (raw (ds n):ℚ) ≤ (n:ℚ)^2 ∧ (n:ℚ)^2 < 9 * (raw (ds n):ℚ) := by
    norm_cast
  rw [hq, ht]
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · apply lt_of_mul_lt_mul_left _ hp.le
      linarith
    · apply le_of_mul_le_mul_left _ hp
      linarith
  · rintro ⟨h₁,h₂⟩
    have := mul_lt_mul_of_pos_left h₁ hp
    have := mul_le_mul_of_nonneg_left h₂ hp.le
    constructor <;> linarith

lemma must_be_rough (hn : 0 < n) (hv : val n = 8) : rough n := by
  obtain ⟨l,hl⟩ := head_one hn
  have hs := sorted n
  rw [hl] at hs
  have h := ((sandwich hn hl).mp hv).2
  have aux (d : ℕ) (hd : d ∣ n) (h₁ : 1 < d) : 8 ≤ d := by
    have ht : sc 1 [d] ≤ sc 1 l :=
      lower_list [d] (by simp) (by simpa using (listed hn hl).mpr ⟨h₁,hd⟩) (by decide) le_rfl hs
    by_contra! he
    have hlow := rmono (show 0 < d by omega) (show d ≤ 7 by omega)
    norm_num [sc,r] at ht hlow
    linarith
  intro d hd h₁
  have hx := aux _ hd h₁
  by_contra! he
  interval_cases d
  · have := aux 2 (dvd_trans (by decide : 2 ∣ 8) hd) (by decide)
    omega
  · have := aux 3 (dvd_trans (by decide : 3 ∣ 9) hd) (by decide)
    omega
  · have := aux 2 (dvd_trans (by decide : 2 ∣ 10) hd) (by decide)
    omega

lemma necessary (hn : 2 ≤ n) (hv : val n = 8) : target ≤ n := by
  by_contra! ht
  have hp : 0 < n := by omega
  obtain ⟨l,hl⟩ := head_one hp
  have hs := sorted n
  rw [hl] at hs
  have hr := must_be_rough hp hv
  have hg := good_of hr (l := l) (fun _ => (listed hp hl).mp)
  obtain ⟨hc,hk⟩ := card_limit hp ht.le hr
  have h' := seven hp hg hs le_rfl (by rw [prime_list hp hl]; exact hk ht)
  linarith [((sandwich hp hl).mp hv).1, (weights hr hc).2]

lemma attained : val target = 8 := by
  have hp : 0 < target := by decide
  have hr : rough target := by
    intro i hi hi'
    by_contra! h
    interval_cases i <;> (revert hi; decide)
  obtain ⟨l,hl⟩ := head_one hp
  have hs := sorted target
  rw [hl] at hs
  rw [sandwich hp hl]
  constructor
  · let q := [11,13,17,19,23,29,31,37]
    have hd : ∀ i ∈ q, 1 < i ∧ i ∣ target := by
      simp only [q,List.forall_mem_cons]
      norm_num [target]
    have hmin : 1/9 < sc 1 q := by norm_num [q,sc,r]
    exact hmin.trans_le (lower_list q (by decide) (fun _ hi => (listed hp hl).mpr (hd _ hi))
      (by decide) le_rfl hs)
  · have hg := good_of hr (l := l) (fun _ => (listed hp hl).mp)
    have hmax := crude hs (by decide : 0 < 11) (fun d hd => (hg d hd).1)
    have hadd := separate hp hg
    rw [prime_list hp hl] at hadd
    have hw := weights hr (card_limit hp le_rfl hr).1
    norm_num [r] at hmax
    linarith [hw.1,hw.2]

set_option maxHeartbeats 800000 in
lemma target_eq :
    (∏ j ∈ range 12, Nat.nth Nat.Prime j) /
      (∏ j ∈ range (Nat.count Nat.Prime 8), Nat.nth Nat.Prime j) = target := by
  have hc : Nat.count Nat.Prime 8 = 4 := by decide
  have h0 : Nat.nth Nat.Prime 0 = 2 := by
    rw [show 0 = Nat.count Nat.Prime 2 by decide]
    exact Nat.nth_count (by decide)
  have h1 : Nat.nth Nat.Prime 1 = 3 := by
    rw [show 1 = Nat.count Nat.Prime 3 by decide]
    exact Nat.nth_count (by decide)
  have h2 : Nat.nth Nat.Prime 2 = 5 := by
    rw [show 2 = Nat.count Nat.Prime 5 by decide]
    exact Nat.nth_count (by decide)
  have h3 : Nat.nth Nat.Prime 3 = 7 := by
    rw [show 3 = Nat.count Nat.Prime 7 by decide]
    exact Nat.nth_count (by decide)
  have h4 : Nat.nth Nat.Prime 4 = 11 := by
    rw [show 4 = Nat.count Nat.Prime 11 by decide]
    exact Nat.nth_count (by decide)
  have h5 : Nat.nth Nat.Prime 5 = 13 := by
    rw [show 5 = Nat.count Nat.Prime 13 by decide]
    exact Nat.nth_count (by decide)
  have h6 : Nat.nth Nat.Prime 6 = 17 := by
    rw [show 6 = Nat.count Nat.Prime 17 by decide]
    exact Nat.nth_count (by decide)
  have h7 : Nat.nth Nat.Prime 7 = 19 := by
    rw [show 7 = Nat.count Nat.Prime 19 by decide]
    exact Nat.nth_count (by decide)
  have h8 : Nat.nth Nat.Prime 8 = 23 := by
    rw [show 8 = Nat.count Nat.Prime 23 by decide]
    exact Nat.nth_count (by decide)
  have h9 : Nat.nth Nat.Prime 9 = 29 := by
    rw [show 9 = Nat.count Nat.Prime 29 by decide]
    exact Nat.nth_count (by decide)
  have h10 : Nat.nth Nat.Prime 10 = 31 := by
    rw [show 10 = Nat.count Nat.Prime 31 by decide]
    exact Nat.nth_count (by decide)
  have h11 : Nat.nth Nat.Prime 11 = 37 := by
    rw [show 11 = Nat.count Nat.Prime 37 by decide]
    exact Nat.nth_count (by decide)
  rw [hc]
  norm_num [prod_range_succ, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,target]

end DivisorPath

open DivisorPath

theorem Conjectures.Oeis.A251758Problem : (by
  classical
  exact
    let kp := fun n : ℕ => ∏ j ∈ Finset.range n, Nat.nth Nat.Prime j
    let a (n : ℕ) : ℕ :=
      let divisorsList : List ℕ := (List.range (n + 1)).filter (· ∣ n)
      let sList : List ℕ :=
        (divisorsList.zip divisorsList.tail).map (fun p : ℕ × ℕ => p.fst * p.snd)
      let s : ℕ := sList.sum
      if s = 0 then 0 else n ^ 2 / s
    IsLeast {x : ℕ | 2 ≤ x ∧ a x = 8}
          (kp 12 / kp (Nat.count Nat.Prime 8))) := by
  change IsLeast {x : ℕ | 2 ≤ x ∧ val x = 8}
    ((∏ j ∈ Finset.range 12, Nat.nth Nat.Prime j) /
      (∏ j ∈ Finset.range (Nat.count Nat.Prime 8), Nat.nth Nat.Prime j))
  rw [target_eq]
  exact ⟨⟨by decide, attained⟩, fun _ h => necessary h.1 h.2⟩
