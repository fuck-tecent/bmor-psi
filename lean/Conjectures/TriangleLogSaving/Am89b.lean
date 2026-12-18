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
open scoped Classical
namespace PrimeRows
variable {n q p j K : ℕ}
noncomputable def D (K q : ℕ) := (I K).filter fun n => q ∣ n ∧ q < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → q ≤ p
lemma dataD (hp : q.Prime) (hn : n ∈ D K q) : n ∈ I K ∧ pivot (q-1) n ∧ ¬pivot q n := by
  obtain ⟨hi,hd,hl,hf⟩ := mem_filter.mp hn
  have hq := hp.one_lt
  refine ⟨hi, Or.inr ⟨by omega, fun p hpp hd' => by have := hf p hpp hd';omega⟩,?_⟩
  rintro (h | ⟨_,h⟩)
  · exact hl.ne (((Nat.dvd_prime h).mp hd).resolve_left hp.ne_one)
  · exact (lt_irrefl _ (h q hp hd))
lemma old (hn : n ∈ I K) (h : pivot (q-1) n) (hd : n ∉ D K q) (hp : q.Prime) : pivot q n := by
  rcases h with hn'|⟨hn',hf⟩
  · exact Or.inl hn'
  by_cases he : q=n
  · exact .inl (he ▸ hp)
  refine .inr ⟨hn',?_⟩
  intro p hpp hpn
  have hv := hf p hpp hpn
  by_contra! hh
  have hpe : p=q := by omega
  subst p
  apply hd
  refine mem_filter.mpr ⟨hn,hpn,lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpn) he,?_⟩
  intro i hi hi'
  have := hf i hi hi'
  omega

lemma reduced_sum (hp : q.Prime) (c : ℕ → ℤ) (hj : j ∈ I K) :
    col K (q-1) (fun i => ∑ n ∈ D K q, c n*g q n i) j = ∑ n ∈ D K q, c n*g q n j := by
  unfold col
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hi,hp',_⟩ := dataD hp hn
  rw [← mul_sum]
  exact congrArg (c n * ·) (reduced (Nat.sub_le q 1) hi hp' hj)
lemma coordinates (hp : q.Prime) (k c : ℕ → ℤ)
    (h : rel K (q-1) (fun j => k j - ∑ n ∈ D K q, c n*g q n j))
    (hj : j ∈ D K q) : c j = col K (q-1) k j := by
  obtain ⟨hi,_,hp'⟩ := dataD hp hj
  have h₁ := h j hi
  have h₂ := reduced_sum hp c hi
  unfold col at *
  simp_rw [sub_mul,sum_sub_distrib,h₂] at h₁
  rw [sub_eq_zero] at h₁
  rw [h₁]
  have h₃ : ∀ n ∈ D K q, g q n j = delta n j := fun n hn => by rw [g,row_support (dataD hp hn).1 hp',sub_zero]
  rw [sum_congr rfl (fun n hn => congrArg (c n * ·) (h₃ n hn))]
  simp [delta,hj]
theorem basis (K : ℕ) (hp : q.Prime) :
    (∀ n ∈ D K q, rel K q (g q n)) ∧
    ∀ k, rel K q k → ∃! c : ℕ → ℤ, (∀ j, j ∉ D K q → c j = 0) ∧
      rel K (q-1) (fun j => k j - ∑ n ∈ D K q, c n*g q n j) := by
  refine ⟨fun _ hn => rel_g q (dataD hp hn).1,?_⟩
  intro k hk
  let c := fun j => if j ∈ D K q then col K (q-1) k j else 0
  refine ⟨c,⟨fun j hj => by simp [c,hj],?_⟩,?_⟩
  · intro j hj
    have h₀ := reduced_sum hp c hj
    have h₁ : ∑ n ∈ D K q, c n*g q n j = col K (q-1) k j := by
      calc
        _ = ∑ n ∈ I K, col K (q-1) k n * g q n j := by
          refine sum_congr rfl (g:=fun n => col K (q-1) k n * g q n j)
            (fun n hn => by rw [show c n = col K (q-1) k n by simp [c,hn]]) |>.trans ?_
          refine sum_subset (filter_subset _ _) ?_
          intro n hn hd
          by_cases ha : pivot (q-1) n
          · rw [g,pivot_fixed (old hn ha hd hp),sub_self,mul_zero]
          · rw [support K k ha,zero_mul]
        _ = _ := by
          simp_rw [g,mul_sub,sum_sub_distrib]
          have h₂ := (project (Nat.sub_le q 1) k hj).trans (hk j hj)
          rw [show ∑ n ∈ I K, col K (q-1) k n * row q n j = 0 from h₂,sub_zero]
          simp [delta,hj]
    unfold col at h₀ ⊢
    simp_rw [sub_mul,sum_sub_distrib,h₀,h₁]
    exact sub_self _
  · rintro x ⟨hx,h⟩
    funext j
    by_cases hj : j ∈ D K q
    · simpa [c,hj] using coordinates hp k x h hj
    · simp [c,hj,hx j hj]
end PrimeRows
end

theorem Conjectures.TriangleLogSaving.Am89b : (
open MeasureTheory in
open scoped Classical in
∀ K q : ℕ, q.Prime → q ≤ K →
let I := Finset.Icc 1 K
let row := fun q n j : ℕ =>
 let P := (Finset.range (q+1)).filter Nat.Prime
 let r := n / (∏ p ∈ P, p ^ n.factorization p)
 if j ∈ P then (n.factorization j:ℤ) else if j = r ∧ 1 < r then 1 else 0
let rel := fun (q : ℕ) (k : ℕ → ℤ) => ∀ j ∈ I, (∑ n ∈ I, k n * row q n j) = 0

let D := I.filter fun n => q ∣ n ∧ q < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → q ≤ p
let g := fun n j : ℕ => (if j = n then (1:ℤ) else 0) - row q n j
(∀ n ∈ D, rel q (g n)) ∧
∀ k, rel q k →
 ∃! c : ℕ → ℤ, (∀ j, j ∉ D → c j = 0) ∧
   rel (q-1) (fun j => k j - ∑ n ∈ D, c n*g n j)
) := by
  intro K q h _
  exact PrimeRows.basis K h
