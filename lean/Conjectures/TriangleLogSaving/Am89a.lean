import Mathlib

section
open Finset
namespace PrimeRows
def P (q : ℕ) := (range (q+1)).filter Nat.Prime
def smooth (q n : ℕ) := ∏ p ∈ P q, p ^ n.factorization p
def rough (q n : ℕ) := n / smooth q n
def delta (n j : ℕ) : ℤ := if j=n then 1 else 0
def row (q n j : ℕ) : ℤ := if j ∈ P q then n.factorization j else if j = rough q n ∧ 1 < rough q n then 1 else 0
def I (K : ℕ) := Icc 1 K
def col (K q : ℕ) (k : ℕ → ℤ) (j : ℕ) := ∑ n ∈ I K, k n * row q n j
def rel (K q : ℕ) (k : ℕ → ℤ) := ∀ j ∈ I K, col K q k j = 0
def free (q n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → q < p

variable {n q p j K Q R : ℕ}
lemma mem : p ∈ P q ↔ p.Prime ∧ p ≤ q := by
  simp [P,and_comm]
lemma memI : n ∈ I K ↔ 1 ≤ n ∧ n ≤ K := mem_Icc
lemma s_ne (q n : ℕ) : smooth q n ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hp => pow_ne_zero _ (mem.mp hp).1.ne_zero
lemma s_fact (q n j : ℕ) : (smooth q n).factorization j =
    if j ∈ P q then n.factorization j else 0 := by
  unfold smooth
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (mem.mp hp).1.ne_zero),Finsupp.finsetSum_apply]
  have h : ∀ p ∈ P q, (p^n.factorization p).factorization j = if j=p then n.factorization j else 0 := by
    intro p hp
    rw [Nat.factorization_pow,(mem.mp hp).1.factorization]
    by_cases he : j=p <;> simp [he]
  exact (sum_congr rfl h).trans (by simp)
lemma s_dvd (q : ℕ) (hn : 0 < n) : smooth q n ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (s_ne q n) hn.ne']
  intro j
  rw [s_fact]
  split <;> simp
lemma r_le (q n : ℕ) : rough q n ≤ n := Nat.div_le_self _ _
lemma r_pos (q : ℕ) (hn : 0 < n) : 0 < rough q n :=
  Nat.div_pos (Nat.le_of_dvd hn (s_dvd q hn)) (Nat.pos_of_ne_zero (s_ne q n))
lemma r_fact (q : ℕ) (hn : 0 < n) (j : ℕ) : (rough q n).factorization j =
    if j ∈ P q then 0 else n.factorization j := by
  rw [rough,Nat.factorization_div (s_dvd q hn),Finsupp.tsub_apply,s_fact]
  split <;> simp
lemma r_free (q : ℕ) (hn : 0 < n) : free q (rough q n) := by
  intro p hp hpn
  by_contra! h
  have h₁ := Nat.mem_primeFactors.mpr ⟨hp,hpn,(r_pos q hn).ne'⟩
  have h₂ : (rough q n).factorization p ≠ 0 := Finsupp.mem_support_iff.mp h₁
  rw [r_fact q hn,ite_eq_left (mem.mpr ⟨hp,h⟩)] at h₂
  contradiction
lemma r_fixed (hf : free q n) : rough q n = n := by
  have h : smooth q n = 1 := by
    refine prod_eq_one ?_
    intro p hp
    obtain ⟨hpp,hpq⟩ := mem.mp hp
    rw [Nat.factorization_eq_zero_of_not_dvd (show ¬ p ∣ n from fun h => (hf p hpp h).not_ge hpq),pow_zero]
  rw [rough,h,Nat.div_one]
lemma rr (h : Q ≤ R) (hn : 0 < n) : rough R (rough Q n) = rough R n := by
  apply Nat.dvd_antisymm
  · rw [← Nat.factorization_le_iff_dvd (r_pos R (r_pos Q hn)).ne' (r_pos R hn).ne']
    intro p
    rw [r_fact R (r_pos Q hn),r_fact Q hn,r_fact R hn]
    split_ifs <;> simp
  · rw [← Nat.factorization_le_iff_dvd (r_pos R hn).ne' (r_pos R (r_pos Q hn)).ne']
    intro p
    rw [r_fact R (r_pos Q hn),r_fact Q hn,r_fact R hn]
    by_cases hp : p ∈ P Q
    · simp [show p ∈ P R from mem.mpr ⟨(mem.mp hp).1,(mem.mp hp).2.trans h⟩]
    · simp [hp]
end PrimeRows
end

section
open Finset
namespace PrimeRows
variable {n q p j K Q R : ℕ}
lemma r_dvd (q : ℕ) (hn : 0 < n) : rough q n ∣ n := Nat.div_dvd_of_dvd (s_dvd q hn)
lemma r_out (hf : free q n) (_hn : 1 < n) : n ∉ P q := by
  intro h
  exact (hf n (mem.mp h).1 dvd_rfl).not_ge (mem.mp h).2
lemma row_fixed (hf : free q n) (hn : 1 < n) (j : ℕ) : row q n j = delta n j := by
  rw [row,r_fixed hf,delta]
  by_cases hj : j ∈ P q
  · have he : j ≠ n := by rintro rfl;exact r_out hf hn hj
    obtain ⟨hp,hq⟩ := mem.mp hj
    have hd : ¬j ∣ n := fun h => (hf j hp h).not_ge hq
    simp [he,Nat.factorization_eq_zero_of_not_dvd hd,hj]
  · simp [hj,hn]
lemma row_prime (hp : p.Prime) (q j : ℕ) : row q p j = delta p j := by
  by_cases h : p ∈ P q
  · have hr : rough q p = 1 := by
      rcases (Nat.dvd_prime hp).mp (r_dvd q hp.pos) with h1|h1
      · exact h1
      have hf := r_free q hp.pos
      rw [h1] at hf
      exact (r_out hf hp.one_lt h).elim
    rw [row,hr,delta,hp.factorization]
    by_cases he : j=p
    · subst j; simp [h]
    · simp [he]
  · apply row_fixed _ hp.one_lt
    intro r hr hd
    rw [((Nat.dvd_prime hp).mp hd).resolve_left hr.ne_one]
    exact lt_of_not_ge fun l => h (mem.mpr ⟨hp,l⟩)
lemma row_one (q j : ℕ) : row q 1 j = 0 := by
  have hh := r_le q 1
  simp [row,not_lt.mpr hh]
lemma row_decomp (q : ℕ) (hn : 0 < n) (j : ℕ) :
    row q n j = (if j ∈ P q then (n.factorization j:ℤ) else 0) +
      (if 1 < rough q n then delta (rough q n) j else 0) := by
  by_cases hr : 1 < rough q n
  · by_cases he : j=rough q n
    · subst j; simp [row,delta,hr,r_out (r_free q hn) hr]
    · simp [row,delta,hr,he]
  · simp [row,hr]
lemma action (h : Q ≤ R) (hn : n ∈ I K) (hj : j ∈ I K) :
    col K R (row Q n) j = row R n j := by
  have hn' : 0 < n := (memI.mp hn).1
  have hr : rough Q n ∈ I K := memI.mpr ⟨r_pos Q hn',(r_le Q n).trans (memI.mp hn).2⟩
  have aux (i : ℕ) : (if i ∈ P Q then (n.factorization i:ℤ) else 0) * row R i j =
    (if i ∈ P Q then (n.factorization i:ℤ) else 0) * delta i j := by
    by_cases hi : i ∈ P Q
    · rw [row_prime (mem.mp hi).1]
    · simp [hi]
  unfold col
  simp_rw [row_decomp Q hn',add_mul,aux,sum_add_distrib]
  have e₁ : ∑ i ∈ I K, (if i ∈ P Q then (n.factorization i:ℤ) else 0) * delta i j =
      (if j ∈ P Q then (n.factorization j:ℤ) else 0) := by simp [delta,hj]
  have e₂ : ∑ i ∈ I K, (if 1 < rough Q n then delta (rough Q n) i else 0) * row R i j =
      row R (rough Q n) j := by
    by_cases hh : 1 < rough Q n
    · simp [hh,delta,hr]
    · have he : rough Q n = 1 := by have := r_pos Q hn';omega
      simp [he,row_one]
  rw [e₁,e₂]
  unfold row
  rw [r_fact Q hn',rr h hn']
  by_cases hp : j ∈ P Q
  · have := mem.mpr ⟨(mem.mp hp).1,(mem.mp hp).2.trans h⟩
    simp [hp,this]
  · simp [hp]
lemma project (h : Q ≤ R) (k : ℕ → ℤ) (hj : j ∈ I K) :
    col K R (col K Q k) j = col K R k j := by
  unfold col
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [← mul_sum,← action h hn hj]
  rfl
lemma lift_rel (h : Q ≤ R) {k : ℕ → ℤ} (hk : rel K Q k) : rel K R k := by
  intro j hj
  rw [← project h k hj]
  exact sum_eq_zero fun n hn => by rw [hk n hn,zero_mul]
def g (q n j : ℕ) := delta n j - row q n j
lemma rel_g (q : ℕ) (hn : n ∈ I K) : rel K q (g q n) := by
  intro j hj
  unfold col g
  simp_rw [sub_mul,sum_sub_distrib]
  have e : ∑ i ∈ I K, row q n i * row q i j = row q n j := action le_rfl hn hj
  simp [e,delta,hn]
end PrimeRows
end

section
open Finset
namespace PrimeRows
variable {n q p j K Q R : ℕ}
def pivot (q n : ℕ) := n.Prime ∨ (1 < n ∧ free q n)
lemma row_support (hn : n ∈ I K) (hj : ¬pivot q j) : row q n j = 0 := by
  have hp : j ∉ P q := fun h => hj (Or.inl (mem.mp h).1)
  have hx : ¬(j = rough q n ∧ 1 < rough q n) := by
    rintro ⟨rfl,hr⟩
    exact hj (Or.inr ⟨hr,r_free q (memI.mp hn).1⟩)
  simp [row,hp,hx]
lemma support (K : ℕ) (k : ℕ → ℤ) (hj : ¬pivot q j) : col K q k j = 0 :=
  sum_eq_zero fun _ hn => by rw [row_support hn hj,mul_zero]
lemma pivot_fixed (h : pivot q n) (j : ℕ) : row q n j = delta n j := by
  rcases h with h|⟨hn,hf⟩
  · exact row_prime h q j
  · exact row_fixed hf hn j
lemma pivot_mono (h : Q ≤ R) (hn : pivot R n) : pivot Q n := by
  rcases hn with h'|⟨hn,hf⟩
  · exact Or.inl h'
  · exact Or.inr ⟨hn,fun p hp hd => lt_of_le_of_lt h (hf p hp hd)⟩
lemma reverse (h : Q ≤ R) (k : ℕ → ℤ) (hj : j ∈ I K) :
    col K Q (col K R k) j = col K R k j := by
  calc
    _ = ∑ i ∈ I K, col K R k i * delta i j := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : pivot R i
      · rw [pivot_fixed (pivot_mono h hi)]
      · rw [support K k hi,zero_mul,zero_mul]
    _ = _ := by simp [delta,hj]
lemma row_rev (h : Q ≤ R) (hn : n ∈ I K) (hj : j ∈ I K) :
    col K Q (row R n) j = row R n j := by
  calc
    _ = ∑ i ∈ I K, row R n i * delta i j := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : pivot R i
      · rw [pivot_fixed (pivot_mono h hi)]
      · rw [row_support hn hi,zero_mul,zero_mul]
    _ = _ := by simp [delta,hj]
lemma reduced (h : Q ≤ R) (hn : n ∈ I K) (hp : pivot Q n) (hj : j ∈ I K) :
    col K Q (g R n) j = g R n j := by
  have he := row_rev h hn hj
  unfold col at he
  unfold col g
  simp_rw [sub_mul,sum_sub_distrib]
  rw [he]
  simp [delta,hn,pivot_fixed hp]
end PrimeRows
end

section
open Finset
namespace PrimeRows
variable {n q p j K Q R : ℕ}
lemma witness (hj : j ∈ I K) (ha : pivot Q j) (hb : ¬pivot R j) :
    ∃ p : ℕ, p.Prime ∧ Q < p ∧ p ≤ R ∧ p^2 ≤ K := by
  rcases ha with hp|⟨hj1,hf⟩
  · exact (hb (.inl hp)).elim
  have hnf : ¬free R j := fun h => hb (.inr ⟨hj1,h⟩)
  unfold free at hnf
  push Not at hnf
  obtain ⟨p,hp,hd,hr⟩ := hnf
  have he := Nat.mul_div_cancel' hd
  have hne : j/p ≠ 1 := by
    intro h
    rw [h,mul_one] at he
    exact hb (.inl (he ▸ hp))
  obtain ⟨r,hrp,hrd⟩ := Nat.exists_prime_and_dvd hne
  have hpos : 0 < j / p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
  have hrle := Nat.le_of_dvd hpos hrd
  have hpr : p*r ≤ K :=
    (Nat.mul_le_mul_left p hrle).trans (he.le.trans (memI.mp hj).2)
  rcases le_total p r with h|h
  · exact ⟨p,hp,hf p hp hd,hr,by rw [sq];exact (Nat.mul_le_mul_left p h).trans hpr⟩
  · exact ⟨r,hrp,hf r hrp (hrd.trans (Nat.div_dvd_of_dvd hd)),h.trans hr,
      by rw [sq];exact (Nat.mul_le_mul_right r h).trans hpr⟩

lemma strict (h : Q ≤ R) :
    ((∃ k, rel K R k ∧ ¬ rel K Q k) ↔ ∃ p : ℕ, p.Prime ∧ Q < p ∧ p ≤ R ∧ p^2 ≤ K) := by
  constructor
  · rintro ⟨k,hk,hk'⟩
    by_contra hw
    apply hk'
    intro j hj
    rw [← hk j hj,← project h k hj]
    symm
    calc
      _ = ∑ n ∈ I K, col K Q k n * delta n j := by
        refine sum_congr rfl fun n hn => ?_
        by_cases hq : pivot Q n
        · have hr : pivot R n := by_contradiction fun h' => hw (witness hn hq h')
          rw [pivot_fixed hr]
        · rw [support K k hq,zero_mul,zero_mul]
      _ = _ := by simp [delta,hj]
  · rintro ⟨p,hp,hq,hr,hk⟩
    have hlt : p < p^2 := by nlinarith [hp.one_lt]
    have hn : p^2 ∈ I K := memI.mpr ⟨by omega,hk⟩
    have hd : p ∣ p^2 := dvd_pow_self _ (by decide)
    have ha : pivot Q (p^2) := by
      refine .inr ⟨by have := hp.one_lt;omega,?_⟩
      intro r hrd hdiv
      rwa [((Nat.dvd_prime hp).mp (hrd.dvd_of_dvd_pow hdiv)).resolve_left hrd.ne_one]
    have hb : ¬pivot R (p^2) := by
      rintro (h'|⟨_,hf⟩)
      · exact hlt.ne (((Nat.dvd_prime h').mp hd).resolve_left hp.ne_one)
      · exact (hf p hp hd).not_ge hr
    refine ⟨g R (p^2),rel_g R hn,?_⟩
    intro h'
    have hc := h' _ hn
    rw [reduced h hn ha hn,g,row_support hn hb] at hc
    simp [delta] at hc
end PrimeRows
end

theorem Conjectures.TriangleLogSaving.Am89a : (
open MeasureTheory in
open scoped Classical in
∀ K Q R : ℕ, Q ≤ R → R ≤ K →
let I := Finset.Icc 1 K
let row := fun q n j : ℕ =>
 let P := (Finset.range (q+1)).filter Nat.Prime
 let r := n / (∏ p ∈ P, p ^ n.factorization p)
 if j ∈ P then (n.factorization j:ℤ) else if j = r ∧ 1 < r then 1 else 0
let rel := fun (q : ℕ) (k : ℕ → ℤ) => ∀ j ∈ I, (∑ n ∈ I, k n * row q n j) = 0

(∀ k, rel Q k → rel R k) ∧
((∃ k, rel R k ∧ ¬ rel Q k) ↔ ∃ p : ℕ, p.Prime ∧ Q < p ∧ p ≤ R ∧ p^2 ≤ K)
) := by
  intro K Q R h _
  exact ⟨fun _ hk => PrimeRows.lift_rel h hk,PrimeRows.strict h⟩
