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
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace PrimeRows
abbrev X (K : ℕ) := Fin (K+1) → ℝ
def μ (K : ℕ) : Measure (X K) := volume.restrict (Set.Icc 0 (fun _ => 1))
def e (u : ℝ) := Complex.exp (Complex.I * u)
def coord {K : ℕ} (x : X K) (n : ℕ) := x (Fin.ofNat (K+1) n)
def angle {K : ℕ} (q : ℕ) (x : X K) (n : ℕ) :=
  2*Real.pi*((∑ p ∈ P q, (n.factorization p:ℝ)*coord x p) +
    if rough q n = 1 then 0 else coord x (rough q n))
def dot (K : ℕ) (k : ℕ → ℤ) (a : ℕ → ℝ) := ∑ n ∈ I K, (k n:ℝ)*a n
def freq (K q : ℕ) (k : ℕ → ℤ) (i : Fin (K+1)) := if i.val ∈ I K then col K q k i.val else 0
variable {K n q : ℕ}
lemma ortho (m : ℤ) : (∫ t in Set.Icc (0:ℝ) 1, e (2*Real.pi*(m:ℝ)*t)) = if m=0 then 1 else 0 := by
  by_cases hm : m=0
  · simp [hm,e]
  let z : ℂ := (m:ℂ)*(2*(Real.pi:ℂ)*Complex.I)
  have hz : z ≠ 0 := by unfold z;exact mul_ne_zero (by exact_mod_cast hm) (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero)
  have hs : (fun t : ℝ => e (2*Real.pi*(m:ℝ)*t)) = (fun t : ℝ => Complex.exp (z*t)) := by
    funext t
    unfold e z
    congr 1
    push_cast
    ring
  rw [hs,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,integral_exp_mul_complex hz]
  simp [z,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,hm]

lemma all_coord {f : ℕ → ℝ} (x : X K) :
    (∑ i : Fin (K+1), ((if i.val ∈ I K then f i.val else 0) * x i)) =
      ∑ j ∈ I K, f j * coord x j := by
  let F := fun j => (if j ∈ I K then f j else 0)*coord x j
  have hf : ∀ i : Fin (K+1), coord x i.val = x i := by
    intro i
    unfold coord
    congr 1
    ext
    exact Nat.mod_eq_of_lt i.isLt
  calc
    _ = ∑ i : Fin (K+1), F i.val := sum_congr rfl fun i _ => by simp only [F,hf]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range,←sum_subset (s₁:=I K) (s₂:=range (K+1)) (f:=F)
        (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (memI.mp hj).2))
        (fun j _ hj => by simp [F,hj])]
      exact sum_congr rfl fun j hj => by simp [F,hj]

lemma angle_row (hq : q ≤ K) (x : X K) (hn : n ∈ I K) :
    angle q x n = 2*Real.pi*(∑ j ∈ I K, (row q n j:ℝ)*coord x j) := by
  have hn' : 0 < n := (memI.mp hn).1
  have hr : rough q n ∈ I K := memI.mpr ⟨r_pos q hn',(r_le q n).trans (memI.mp hn).2⟩
  have hs : (I K).filter (fun j => j ∈ P q) = P q := by
    ext j
    rw [mem_filter]
    apply and_iff_right_of_imp
    intro hj
    exact memI.mpr ⟨(mem.mp hj).1.pos,(mem.mp hj).2.trans hq⟩
  have he : (∑ j ∈ I K, (if j ∈ P q then (n.factorization j:ℝ) else 0)*coord x j) =
      ∑ j ∈ P q, (n.factorization j:ℝ)*coord x j := by
    simp only [ite_mul,zero_mul,←sum_filter,hs]
  unfold angle
  simp_rw [row_decomp q hn',Int.cast_add,Int.cast_ite,Int.cast_natCast,Int.cast_zero,add_mul,sum_add_distrib,he]
  by_cases ht : 1 < rough q n
  · simp [ht,delta,hr,ht.ne']
  · have h : rough q n = 1 := by have := r_pos q hn';omega
    simp [h]

lemma fourier_dot (hq : q ≤ K) (x : X K) (k : ℕ → ℤ) :
    dot K k (angle q x) = 2*Real.pi*∑ i : Fin (K+1), (freq K q k i:ℝ)*x i := by
  unfold freq dot
  simp only [Int.cast_ite,Int.cast_zero]
  rw [all_coord (f:=fun i => (col K q k i:ℝ))]
  unfold col
  simp only [Int.cast_sum,Int.cast_mul,sum_mul]
  rw [sum_comm (s:=I K) (t:=I K) (f:=fun j n => (k n:ℝ)*(row q n j:ℝ)*coord x j),mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [angle_row hq x hn]
  simp only [mul_assoc,←mul_sum]
  ring
end PrimeRows
end

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace PrimeRows
variable {K n q : ℕ}
lemma integral_wave (hq : q ≤ K) (k : ℕ → ℤ) :
    (∫ x : X K, e (dot K k (angle q x)) ∂μ K) = if rel K q k then 1 else 0 := by
  let h := fun i : Fin (K+1) => fun t : ℝ => e (2*Real.pi*(freq K q k i:ℝ)*t)
  have eq : (fun x : X K => e (dot K k (angle q x))) = fun x => ∏ i, h i (x i) := by
    funext x
    rw [fourier_dot hq x k]
    unfold h e
    simp only [mul_sum,Complex.ofReal_sum,Complex.ofReal_mul,Complex.exp_sum,mul_assoc]
  rw [eq,μ,volume_pi,←Set.pi_univ_Icc,Measure.restrict_pi_pi,integral_fintype_prod_eq_prod h]
  change (∏ i : Fin (K+1), ∫ t in Set.Icc (0:ℝ) 1, e (2*Real.pi*(freq K q k i:ℝ)*t)) = _
  simp_rw [ortho]
  by_cases hr : rel K q k
  · rw [ite_eq_left hr]
    exact prod_eq_one fun i _ => by
      by_cases hi : i.val ∈ I K
      · simp [freq,hi,hr i.val hi]
      · simp [freq,hi]
  · rw [ite_eq_right hr]
    unfold rel at hr
    push Not at hr
    obtain ⟨i,hi,hne⟩ := hr
    let j : Fin (K+1) := ⟨i,Nat.lt_succ_of_le (memI.mp hi).2⟩
    exact prod_eq_zero (mem_univ j) (by simp [freq,j,hi,hne])

lemma osc (_hq : q ≤ K) (k : ℕ → ℤ) (d : ℕ → ℝ) (x : X K) :
    e (dot K k (angle q x + d)) = e (dot K k (angle q x)) * e (dot K k d) := by
  have h : dot K k (angle q x + d) = dot K k (angle q x) + dot K k d := by
    simp [dot,mul_add,sum_add_distrib]
  simp only [h,e,Complex.ofReal_add,mul_add,Complex.exp_add]
def avg (K q : ℕ) (B : Finset (ℕ → ℤ)) (c : (ℕ → ℤ) → ℂ) (d : ℕ → ℝ) :=
  ∫ x : X K, (∑ k ∈ B, c k * e (dot K k (angle q x + d))) ∂μ K
lemma averaged (hq : q ≤ K) (B : Finset (ℕ → ℤ)) (c : (ℕ → ℤ) → ℂ) (d : ℕ → ℝ) :
    avg K q B c d = ∑ k ∈ B, c k * ((if rel K q k then 1 else 0) * e (dot K k d)) := by
  unfold avg
  simp_rw [osc hq]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun k _ => by rw [integral_const_mul,integral_mul_const,integral_wave hq]
  · intro k _
    apply Continuous.integrableOn_Icc
    simp_rw [fourier_dot hq]
    unfold e
    fun_prop

theorem result {Q R : ℕ} (hq : Q ≤ R) (hr : R ≤ K) (B : Finset (ℕ → ℤ))
    (c : (ℕ → ℤ) → ℂ) (g : ℕ → ℝ) :
    (avg K R B c 0 - avg K Q B c 0) - (avg K R B c g - avg K Q B c g) =
      ∑ k ∈ B.filter (fun k => rel K R k ∧ ¬ rel K Q k), c k * (1-e (dot K k g)) := by
  simp only [averaged hr,averaged (hq.trans hr),←sum_sub_distrib,sum_filter]
  refine sum_congr rfl fun k _ => ?_
  have h0 : e (dot K k 0) = 1 := by simp [dot,e]
  by_cases hQ : rel K Q k
  · simp [hQ,lift_rel hq hQ]
  · by_cases hR : rel K R k
    · simp [hQ,hR,h0,mul_sub]
    · simp [hQ,hR]
end PrimeRows
end
end

theorem Conjectures.TriangleLogSaving.Am90a : (
open MeasureTheory in
open scoped Classical in
∀ K Q R : ℕ, Q ≤ R → R ≤ K →
let e := fun u : ℝ => Complex.exp (Complex.I*u)
let X := Fin (K+1) → ℝ
let μ : Measure X := volume.restrict (Set.Icc (0:X) (fun _ => 1))
let v := fun n p : ℕ => n.factorization p
let angle := fun (q : ℕ) (x : X) (n : ℕ) =>
  let P := (Finset.range (q+1)).filter Nat.Prime
  let r := n / (∏ p ∈ P, p ^ v n p)
  let b := fun j : ℕ => x (Fin.ofNat (K+1) j)
  2 * Real.pi * ((∑ p ∈ P, (v n p : ℝ) * b p) +
    if r = 1 then 0 else b r)
let I := Finset.Icc 1 K
let row := fun q n j : ℕ =>
 let P := (Finset.range (q+1)).filter Nat.Prime
 let r := n / (∏ p ∈ P, p ^ n.factorization p)
 if j ∈ P then (n.factorization j:ℤ) else if j = r ∧ 1 < r then 1 else 0
let rel := fun (q : ℕ) (k : ℕ → ℤ) => ∀ j ∈ I, (∑ n ∈ I, k n * row q n j) = 0

∀ (B : Finset (ℕ → ℤ)) (c : (ℕ → ℤ) → ℂ) (g : ℕ → ℝ),
 let dot := fun (k : ℕ → ℤ) (a : ℕ → ℝ) => ∑ n ∈ I, (k n:ℝ)*a n
 let A := fun q (d : ℕ → ℝ) => ∫ x, (∑ k ∈ B, c k * e (dot k (angle q x + d))) ∂μ
 let β := fun d => A R d - A Q d
 β 0 - β g = ∑ k ∈ B.filter (fun k => rel R k ∧ ¬ rel Q k), c k * (1-e (dot k g))
) := by
  classical
  intro K Q R h l
  dsimp only
  intro B c g
  refine (PrimeRows.result h l B c g).trans ?_
  apply Finset.sum_congr
  swap
  · intro k _;rfl
  ext k
  simp only [PrimeRows.rel,PrimeRows.row,PrimeRows.col,PrimeRows.I,PrimeRows.P,PrimeRows.smooth,PrimeRows.rough,Finset.mem_filter]
  rfl
