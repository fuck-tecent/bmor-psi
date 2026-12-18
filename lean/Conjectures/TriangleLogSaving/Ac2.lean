import Mathlib
import Conjectures.TwinPrimes.RhSquareDiagonal

namespace ACM
open Finset Filter
open scoped Topology
noncomputable section

def z (a : ℕ) : ℝ := ArithmeticFunction.vonMangoldt a - 1
def D (h x : ℕ) := ∑ a ∈ Finset.Ioc (x-h) x, z a
def w (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
def sv (C : ℝ) (k : ℕ) : ℝ :=
  2*C*(∏ p ∈ k.primeFactors.erase 2, ((p:ℝ)-1)/((p:ℝ)-2))
def cor (n k : ℕ) := ∑ j ∈ Finset.Icc 1 (n-k), z j * z (j+k)
def err (C : ℝ) (n k : ℕ) :=
  (∑ j ∈ Finset.Icc 1 n, z j * z (j+k)) - n*(sv C k-1)
def wt (h k : ℕ) : ℝ := 1-(k:ℝ)/(h:ℝ)
def inds (n : ℕ) := (Finset.range n).filter (fun i =>
  2 * 2^i ≤ n ∧ Real.log n < (2 : ℝ)^i ∧ (2 : ℝ)^i ≤ Real.sqrt n)
def tall (n : ℕ) := Real.sqrt n * (Real.log n)^2

/- Adapted under Apache License 2.0 from the finite convolution identities
   in Conjectures.TriangleLogSaving.Q01 by serp1936, based on W10 by skygazer42.
   License in the repository LICENSE file. Only the local difference and
   reflection argument is retained for the short scale calculation here. -/
private def E (x : ℕ) := ∑ a ∈ Finset.Icc 1 x, z a
private def M (h n : ℕ) := ∑ x ∈ Finset.Ico 1 n, D h x * D h (n-x)
private def prefixPair (n : ℕ) := ∑ x ∈ Finset.Ico 1 n, E x * E (n-x)
private def S (n : ℕ) := ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a), z a*z b
private def avg (n h : ℕ) := (∑ j ∈ Finset.range h, S (n-j))/(h:ℝ)
private def layer (n h : ℕ) := avg n h - avg n (2*h)
private lemma dPrefix (h x : ℕ) : D h x = E x - E (x-h) := by
  have ep (j : ℕ) : E j = ∑ a ∈ Ioc 0 j, z a := by
    unfold E
    rw [← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  rw [ep, ep, ← sum_Ioc_consecutive z (Nat.zero_le (x-h)) (Nat.sub_le x h)]
  unfold D
  ring

private lemma cShift (n a b : ℕ) :
    (∑ x ∈ Ico 1 n, E (x-a) * E (n-x-b)) = prefixPair (n-(a+b)) := by
  have ez : E 0 = 0 := by simp [E]
  calc
    _ = ∑ x ∈ Ico (1+a) (n-b), E (x-a) * E (n-x-b) := by
      symm
      apply sum_subset
      · intro x hx
        simp only [mem_Ico] at hx ⊢
        omega
      · intro x _ hx
        simp only [mem_Ico] at hx
        by_cases ha : x ≤ a
        · rw [Nat.sub_eq_zero_of_le ha, ez, zero_mul]
        · rw [show n-x-b = 0 by omega, ez, mul_zero]
    _ = prefixPair (n-(a+b)) := by
      unfold prefixPair
      refine sum_bij' (fun x _ => x-a) (fun y _ => y+a) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [mem_Ico] at hx ⊢
        omega
      · intro y hy
        simp only [mem_Ico] at hy ⊢
        omega
      · intro x hx
        simp only [mem_Ico] at hx
        omega
      · intro y _
        exact Nat.add_sub_cancel y a
      · intro x hx
        simp only [mem_Ico] at hx
        rw [show n-x-b = n-(a+b)-(x-a) by omega]

private lemma sDiff (n : ℕ) : S n = prefixPair n - prefixPair (n-1) := by
  have hs := cShift n 1 0
  simp only [Nat.sub_zero, Nat.add_zero] at hs
  rw [← hs]
  unfold prefixPair S
  rw [← sum_sub_distrib]
  calc
    _ = ∑ a ∈ Icc 1 n, z a * E (n-a) := by
      simp only [E, mul_sum]
    _ = ∑ a ∈ Ico 1 n, z a * E (n-a) := by
      symm
      apply sum_subset
      · intro a ha
        simp only [mem_Ico, mem_Icc] at ha ⊢
        omega
      · intro a ha hna
        simp only [mem_Ico, mem_Icc] at ha hna
        simp [show a = n by omega, E]
    _ = _ := by
      refine sum_congr rfl ?_
      intro a ha
      have h1 := (mem_Ico.mp ha).1
      have hD : D 1 a = z a := by
        unfold D
        have hi : Ioc (a-1) a = {a} := by
          ext i
          simp only [mem_Ioc, mem_singleton]
          omega
        rw [hi, sum_singleton]
      rw [← sub_mul, ← dPrefix, hD]

private lemma avg_eq (n h : ℕ) (_hh : 0<h) (_hn : h ≤ n) :
    avg n h = (prefixPair n - prefixPair (n-h))/(h:ℝ) := by
  have hsum (k : ℕ) : (∑ j ∈ range k, S (n-j)) = prefixPair n - prefixPair (n-k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, sDiff, Nat.sub_sub]
      ring
  unfold avg
  rw [hsum]

private lemma layer_eq (n h : ℕ) (hh : 0<h) (hn : 2*h ≤ n) :
    layer n h = M h n / (2*(h:ℝ)) := by
  have h₁ := cShift n h 0
  have h₂ := cShift n 0 h
  have h₃ := cShift n h h
  simp only [Nat.sub_zero, Nat.add_zero, Nat.zero_add] at h₁ h₂
  have hm : M h n = prefixPair n - prefixPair (n-h) - (prefixPair (n-h) - prefixPair (n-2*h)) := by
    unfold M
    simp only [dPrefix, sub_mul, mul_sub, sum_sub_distrib]
    rw [h₁, h₂, h₃, ← two_mul]; rfl
  rw [layer, avg_eq n h hh (by omega), avg_eq n (2*h) (by omega) hn, hm]
  push_cast
  have hp : (h:ℝ) ≠ 0 := by positivity
  field_simp; ring
private lemma mirrorBound (N h : ℕ) :
    |M h N| ≤ ∑ x ∈ Ico 1 N, (D h x)^2 := by
  have href : (∑ x ∈ Ico 1 N, D h (N-x)^2) = ∑ x ∈ Ico 1 N, D h x^2 := by
    refine sum_bij' (fun x _ => N-x) (fun y _ => N-y) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals intro i hi; simp only [mem_Ico] at hi ⊢; omega
  unfold M
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hp : (∑ x ∈ Ico 1 N, |D h x * D h (N-x)|) ≤
      ∑ x ∈ Ico 1 N, (D h x^2 + D h (N-x)^2) / 2 := by
    apply sum_le_sum
    intro x _
    rw [abs_mul]
    have q := sq_nonneg (|D h x| - |D h (N-x)|)
    rw [sub_sq, sq_abs, sq_abs] at q
    linarith
  rw [← sum_div, sum_add_distrib, href] at hp
  linarith

private def ovU (h i x : ℕ) := if i ≤ x ∧ x < i+h then z i else 0
private def ovA (n h i j : ℕ) :=
  ∑ x ∈ Finset.Icc 0 (n+h), ovU h i x * ovU h j x
private def ovB (n h i j : ℕ) := if i < j then ovA n h i j else 0

private lemma ovPair (n h i j : ℕ) (hi : i ≤ n) (hij : i ≤ j) :
    ovA n h i j = ((h-(j-i):ℕ):ℝ) * (z i * z j) := by
  have he : ((Finset.Icc 0 (n+h)).filter fun x => j ≤ x ∧ x < i+h) =
      Finset.Ico j (i+h) := by
    ext x
    simp only [mem_filter,mem_Icc,mem_Ico]
    omega
  calc
    _ = ∑ x ∈ Finset.Icc 0 (n+h), if j ≤ x ∧ x < i+h then z i * z j else 0 := by
      apply sum_congr rfl
      intro x _
      simp only [ovU,ite_mul,zero_mul,mul_ite,mul_zero]
      split_ifs <;> first | rfl | omega
    _ = _ := by
      rw [← sum_filter,he,sum_const,nsmul_eq_mul,Nat.card_Ico,
        show i+h-j = h-(j-i) by omega]

private lemma ovRow (n h i : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) (hi : i ∈ Finset.Icc 1 n) :
    (∑ j ∈ Finset.Icc 1 n, ovB n h i j) =
      ∑ k ∈ Finset.Ico 1 h, if i ≤ n-k then
        (h:ℝ) * (wt h k * (z i * z (i+k))) else 0 := by
  obtain ⟨hi1,hin⟩ := mem_Icc.mp hi
  calc
    _ = ∑ j ∈ Finset.Icc 1 n, if i < j ∧ j < i+h then ovA n h i j else 0 := by
      apply sum_congr rfl
      intro j _
      by_cases e : i < j
      · by_cases e' : j < i+h
        · simp only [ovB,ite_eq_left e,ite_eq_left (And.intro e e')]
        · rw [ovB,ite_eq_left e,ite_eq_right (show ¬(i < j ∧ j < i+h) by omega),
            ovPair n h i j hin e.le,show h-(j-i) = 0 by omega,Nat.cast_zero,zero_mul]
      · simp [ovB,e]
    _ = _ := by
      rw [← sum_filter,← sum_filter]
      apply sum_bij (fun j _ => j-i)
      · intro j hj
        simp only [mem_filter,mem_Icc,mem_Ico] at hj ⊢
        omega
      · intro j hj l hl he
        simp only [mem_filter,mem_Icc] at hj hl
        omega
      · intro k hk
        simp only [mem_filter,mem_Ico] at hk
        refine ⟨i+k,?_,by omega⟩
        simp only [mem_filter,mem_Icc]
        omega
      · intro j hj
        simp only [mem_filter,mem_Icc] at hj
        have hp : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h from hh)
        have eq : (h:ℝ) * wt h (j-i) = (h:ℝ) - ((j-i:ℕ):ℝ) := by
          rw [wt,mul_sub,mul_one,mul_div_cancel₀ _ hp.ne']
        rw [ovPair n h i j hin (by omega),Nat.cast_sub (show j-i ≤ h by omega),
          show i+(j-i) = j by omega,← mul_assoc (h:ℝ) (wt h (j-i)),eq]

private lemma ovOff (n h : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) :
    (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ovB n h i j) =
      (h:ℝ)*(∑ k ∈ Finset.Ico 1 h, wt h k * cor n k) := by
  calc
    _ = ∑ i ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ico 1 h, if i ≤ n-k then
        (h:ℝ) * (wt h k * (z i * z (i+k))) else 0 := by
      exact sum_congr rfl fun i hi => ovRow n h i hh hn hi
    _ = _ := by
      rw [sum_comm,mul_sum]
      apply sum_congr rfl
      intro k _
      have he : ((Finset.Icc 1 n).filter fun i => i ≤ n-k) = Finset.Icc 1 (n-k) := by
        ext i
        simp only [mem_filter,mem_Icc]
        omega
      rw [← sum_filter,he]
      simp only [cor,mul_sum]

private lemma ovSplit (n h i j : ℕ) (hi : i ∈ Finset.Icc 1 n) :
    ovA n h i j = (if i = j then (h:ℝ)*(z i)^2 else 0) +
      ovB n h i j + ovB n h j i := by
  rcases lt_trichotomy i j with e|e|e
  · simp [ovB,e,e.ne,not_lt_of_ge e.le]
  · subst j
    simp [ovB,ovPair n h i i (mem_Icc.mp hi).2 le_rfl,sq]
  · have sym : ovA n h j i = ovA n h i j := by
      unfold ovA
      exact sum_congr rfl fun x _ => mul_comm _ _
    simp [ovB,e,e.ne',not_lt_of_ge e.le,sym]

lemma overlap {n h : ℕ} (hh : 1 ≤ h) (hn : h ≤ n) :
    (∑ x ∈ Finset.Ico 1 n, (D h x)^2) ≤
      (h:ℝ) * (∑ j ∈ Finset.Icc 1 n, (z j)^2) +
        2*(h:ℝ)*(∑ k ∈ Finset.Ico 1 h, wt h k * cor n k) := by
  let I := Finset.Icc 1 n
  let X := Finset.Icc 0 (n+h)
  have eq (x : ℕ) (hx : x ∈ Finset.Ico 1 n) : D h x = ∑ i ∈ I, ovU h i x := by
    have he : (I.filter fun i => i ≤ x ∧ x < i+h) = Finset.Ioc (x-h) x := by
      ext i
      simp only [I,mem_filter,mem_Icc,mem_Ioc]
      have hx' := mem_Ico.mp hx
      omega
    unfold ovU
    rw [← sum_filter,he,D]
  have sub : Finset.Ico 1 n ⊆ X := by
    intro x hx
    have hx' := mem_Ico.mp hx
    exact mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩
  have diag : (∑ i ∈ I, ∑ j ∈ I, if i = j then (h:ℝ)*(z i)^2 else 0) =
      (h:ℝ) * (∑ i ∈ I, (z i)^2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    exact sum_ite_eq_of_mem I i (fun _ => (h:ℝ)*(z i)^2) hi
  have off : (∑ i ∈ I, ∑ j ∈ I, ovB n h j i) =
      (∑ i ∈ I, ∑ j ∈ I, ovB n h i j) := sum_comm
  calc
    _ = ∑ x ∈ Finset.Ico 1 n, (∑ i ∈ I, ovU h i x)^2 := by
      exact sum_congr rfl fun x hx => congrArg (fun a : ℝ => a^2) (eq x hx)
    _ ≤ ∑ x ∈ X, (∑ i ∈ I, ovU h i x)^2 :=
      sum_le_sum_of_subset_of_nonneg sub fun x _ _ => sq_nonneg _
    _ = ∑ x ∈ X, ∑ i ∈ I, ∑ j ∈ I, ovU h i x * ovU h j x := by
      apply sum_congr rfl
      intro x _
      rw [sq,sum_mul_sum]
    _ = ∑ i ∈ I, ∑ j ∈ I, ovA n h i j := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    _ = ∑ i ∈ I, ∑ j ∈ I, ((if i = j then (h:ℝ)*(z i)^2 else 0) +
        ovB n h i j + ovB n h j i) := by
      exact sum_congr rfl fun i hi => sum_congr rfl fun j _ => ovSplit n h i j hi
    _ = _ := by
      simp only [sum_add_distrib]
      rw [diag,off]
      unfold I
      rw [ovOff n h hh hn]
      ring


private lemma sgUnit (p : ℕ) : 0 < w p ∧ w p ≤ 1 := by
  unfold w
  split
  · rename_i hp
    have hp2 : (2:ℝ) < p := by exact_mod_cast hp.2
    have hu : 1 < ((p:ℝ)-1)^2 := by nlinarith
    constructor
    · apply sub_pos.mpr
      exact (div_lt_one (by linarith : 0 < ((p:ℝ)-1)^2)).mpr hu
    · exact sub_le_self _ (by positivity)
  · exact ⟨one_pos, le_rfl⟩

private lemma sgCap {C : ℝ} (hp : HasProd w C) (s : Finset ℕ) :
    C ≤ ∏ p ∈ s, w p := by
  have ht : Tendsto (fun t : Finset ℕ => ∏ p ∈ t, w p) atTop (𝓝 C) := hp
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop s] with t hst
  exact prod_le_prod_of_subset_of_le_one₀ hst (fun p _ => (sgUnit p).1.le)
    (fun p _ _ => (sgUnit p).2)

private lemma sgInv {p : ℕ} (hp : p.Prime ∧ 2 < p) :
    (w p)⁻¹ = 1 + 1 / ((p:ℝ)*((p:ℝ)-2)) := by
  have hp2 : (2:ℝ) < p := by exact_mod_cast hp.2
  have hp0 : (0:ℝ) < p := by linarith
  have hu : 0 < (p:ℝ)-1 := by linarith
  have hv : 0 < (p:ℝ)-2 := by linarith
  apply inv_eq_of_mul_eq_one_right
  rw [w, ite_eq_left hp]
  field_simp
  ring

private lemma sgProg (h q n : ℕ) :
    (∑ i ∈ range n, wt h ((i+1)*q)) =
      (n:ℝ) - (q:ℝ)/h * n * ((n:ℝ)+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, wt]
    push_cast
    ring

private lemma sgBase (h q : ℕ) (hh : 1 ≤ h) (hq : 0 < q) :
    (∑ k ∈ (Ico 1 h).filter (fun k => q ∣ k), wt h k) ≤ (h:ℝ)/(2*q) := by
  let n := (h-1)/q
  have hi (i : ℕ) : i < n ↔ (i+1)*q < h := by
    change i+1 ≤ (h-1)/q ↔ _
    rw [Nat.le_div_iff_mul_le hq]
    omega
  have he : (∑ i ∈ range n, wt h ((i+1)*q)) =
      ∑ k ∈ (Ico 1 h).filter (fun k => q ∣ k), wt h k := by
    refine sum_bij (fun i _ => (i+1)*q) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi'
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos (Nat.succ_pos i) hq,
        (hi i).mp (mem_range.mp hi')⟩, dvd_mul_left _ _⟩
    · intro i _ j _ hij
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hq hij)
    · intro k hk
      obtain ⟨hk, ⟨j, rfl⟩⟩ := mem_filter.mp hk
      obtain ⟨hpos, hlt⟩ := mem_Ico.mp hk
      cases j with
      | zero => simp at hpos
      | succ i =>
        rw [Nat.mul_comm] at hlt
        exact ⟨i, mem_range.mpr ((hi i).mpr hlt), Nat.mul_comm _ _⟩
  rw [← he, sgProg, ← sub_nonneg]
  have hh0 : (0:ℝ) < h := by exact_mod_cast (show 0 < h from hh)
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hid : (h:ℝ)/(2*q) - ((n:ℝ) - (q:ℝ)/h * n * ((n:ℝ)+1)/2) =
      (((h:ℝ) - (q:ℝ)*(n:ℝ))^2 + (q:ℝ)^2*n)/(2*q*h) := by
    field_simp
    ring
  rw [hid]
  positivity

private def sgLocal (p k : ℕ) : ℝ :=
  if p ∣ k then ((p:ℝ)-1)/((p:ℝ)-2) else 1

private def sgSum (h q : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ k ∈ (Ico 1 h).filter (fun k => q ∣ k), wt h k * ∏ p ∈ s, sgLocal p k

private lemma sgInsert (h q p : ℕ) (s : Finset ℕ) (hn : p ∉ s)
    (hp : 2 < p) (hcop : Nat.Coprime q p) :
    sgSum h q (insert p s) =
      sgSum h q s + (1/((p:ℝ)-2))*sgSum h (q*p) s := by
  have hf : ((Ico 1 h).filter (fun k => q ∣ k)).filter (fun k => p ∣ k) =
      (Ico 1 h).filter (fun k => q*p ∣ k) := by
    ext k
    simp only [mem_filter]
    exact ⟨fun hk => ⟨hk.1.1, hcop.mul_dvd_of_dvd_of_dvd hk.1.2 hk.2⟩,
      fun hk => ⟨⟨hk.1, (dvd_mul_right q p).trans hk.2⟩,
        (dvd_mul_left p q).trans hk.2⟩⟩
  unfold sgSum
  rw [← hf, sum_filter (fun k : ℕ => p ∣ k), mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [prod_insert hn]
  by_cases hd : p ∣ k
  · have hp2 : (2:ℝ) < p := by exact_mod_cast hp
    have he : sgLocal p k = 1 + 1/((p:ℝ)-2) := by
      rw [sgLocal, ite_eq_left hd]
      have hv : 0 < (p:ℝ)-2 := by linarith
      field_simp
      ring
    rw [he, ite_eq_left hd]
    ring
  · rw [show sgLocal p k = 1 by simp [sgLocal, hd], ite_eq_right hd]
    ring

private lemma sgBound (h : ℕ) (hh : 1 ≤ h) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 2 < p)
    (q : ℕ) (hq : 0 < q) (hcop : ∀ p ∈ s, Nat.Coprime q p) :
    sgSum h q s ≤ (h:ℝ)/(2*q) * ∏ p ∈ s, (w p)⁻¹ := by
  induction s using Finset.induction_on generalizing q with
  | empty => simpa [sgSum] using sgBase h q hh hq
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' : ∀ r ∈ s, Nat.Prime r ∧ 2 < r :=
      fun r hr => hs r (mem_insert_of_mem hr)
    have hcop' : ∀ r ∈ s, Nat.Coprime q r := fun r hr => hcop r (mem_insert_of_mem hr)
    have hcop'' : ∀ r ∈ s, Nat.Coprime (q*p) r := by
      intro r hr
      refine Nat.coprime_mul_iff_left.mpr ⟨hcop' r hr,
        (Nat.coprime_primes hp.1 (hs' r hr).1).mpr ?_⟩
      intro he
      exact hn (he.symm ▸ hr)
    have hp2 : (2:ℝ) < p := by exact_mod_cast hp.2
    have hp0 : (0:ℝ) < p := by linarith
    have hq0 : (0:ℝ) < q := by exact_mod_cast hq
    have hv : 0 < (p:ℝ)-2 := by linarith
    rw [sgInsert h q p s hn hp.2 (hcop p (mem_insert_self _ _))]
    refine (add_le_add (ih hs' q hq hcop') (mul_le_mul_of_nonneg_left
      (ih hs' (q*p) (Nat.mul_pos hq hp.1.pos) hcop'') (by positivity))).trans_eq ?_
    rw [prod_insert hn, sgInv hp, Nat.cast_mul]
    field_simp


lemma singBound {C : ℝ} (hc : 0 < C) (hp : HasProd w C) {h : ℕ} (hh : 1 ≤ h) :
    (∑ k ∈ (Finset.Ico 1 h).filter Even, wt h k * sv C k) ≤ (h:ℝ)/2 := by
  let s := (Icc 1 h).filter (fun p => Nat.Prime p ∧ 2 < p)
  have hs : ∀ p ∈ s, Nat.Prime p ∧ 2 < p := fun p h => (mem_filter.mp h).2
  have hc2 : ∀ p ∈ s, Nat.Coprime 2 p := by
    intro p hp'
    exact (Nat.coprime_primes Nat.prime_two (hs p hp').1).mpr (hs p hp').2.ne
  have hb := sgBound h hh s hs 2 (by norm_num) hc2
  have hW := sgCap hp s
  have hWp := hc.trans_le hW
  have he (k : ℕ) (hk : k ∈ Ico 1 h) :
      (∏ p ∈ k.primeFactors.erase 2, ((p:ℝ)-1)/((p:ℝ)-2)) =
        ∏ p ∈ s, sgLocal p k := by
    obtain ⟨hk1, hkh⟩ := mem_Ico.mp hk
    have hset : k.primeFactors.erase 2 = s.filter (fun p => p ∣ k) := by
      ext p
      simp only [mem_erase, Nat.mem_primeFactors, mem_filter, s, mem_Icc]
      constructor
      · rintro ⟨hn, hp', hd, _⟩
        have h2 := hp'.two_le
        have hle := Nat.le_of_dvd hk1 hd
        exact ⟨⟨⟨by omega, by omega⟩, hp', by omega⟩, hd⟩
      · rintro ⟨⟨_, hp', h2⟩, hd⟩
        exact ⟨h2.ne', hp', hd, by omega⟩
    simp only [hset, prod_filter, sgLocal]
  have ht : (∑ k ∈ (Ico 1 h).filter Even, wt h k * sv C k) = 2*C*sgSum h 2 s := by
    have hset : (Ico 1 h).filter Even = (Ico 1 h).filter (fun k => 2 ∣ k) := by
      ext k
      simp only [mem_filter, even_iff_two_dvd]
    rw [hset, sgSum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [sv, he k (mem_filter.mp hk).1]
    ring
  rw [ht]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*C)).trans ?_
  rw [prod_inv_distrib, Nat.cast_ofNat]
  calc
    _ ≤ 2*(∏ p ∈ s, w p) * ((h:ℝ)/(2*2) * (∏ p ∈ s, w p)⁻¹) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by norm_num)) (by positivity)
    _ = (h:ℝ)/2 := by
      field_simp




open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)

private lemma acLog {n : ℕ} (hn : 16 ≤ n) : 1 ≤ Real.log n := by
  have h : (16:ℝ) ≤ n := by exact_mod_cast hn
  exact (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9]))

private lemma acTwo {n : ℕ} (hn : 16 ≤ n) : Real.log (2*n) ≤ 2 * Real.log n := by
  have h : (16:ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by linarith : (n:ℝ) ≠ 0)]
  linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ n by linarith)]

private lemma acLam {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    vonMangoldt j ≤ Real.log n :=
  vonMangoldt_le_log.trans (Real.log_le_log
    (by exact_mod_cast (show 0 < j from hj)) (by exact_mod_cast hjn))

private lemma acPsi (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, vonMangoldt j) = Chebyshev.psi n := by
  rw [Chebyshev.psi, Nat.floor_natCast]
  have he : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext j
    simp only [mem_Icc,mem_Ioc]
    omega
  rw [he]

lemma diag {n : ℕ} (hn : 16 ≤ n) :
    (∑ j ∈ Finset.Icc 1 n, (z j)^2) ≤ 16*(n:ℝ)*Real.log n := by
  have hl := acLog hn
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hp : Chebyshev.psi n ≤ 7 * (n:ℝ) := by
    apply (Chebyshev.psi_le_const_mul_self hn0).trans
    apply mul_le_mul_of_nonneg_right _ hn0
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 n, (vonMangoldt j * Real.log n + 1) := by
      refine Finset.sum_le_sum ?_
      intro j hj
      obtain ⟨hj1,hjn⟩ := mem_Icc.mp hj
      have h0 : 0 ≤ vonMangoldt j := vonMangoldt_nonneg
      unfold z
      nlinarith only [h0, mul_le_mul_of_nonneg_left (acLam hj1 hjn) h0]
    _ = Chebyshev.psi n * Real.log n + n := by
      rw [sum_add_distrib, ← Finset.sum_mul, acPsi, sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      have hl0 : 0 ≤ Real.log n := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right hp hl0, mul_le_mul_of_nonneg_left hl hn0, hn0]

private lemma acCut {n k t : ℕ} (hkn : k ≤ n) (ht : t ≤ k)
    (f : ℕ → ℝ) (B : ℝ) (hb : ∀ j ∈ Finset.Icc 1 n, -B ≤ f j) :
    (∑ j ∈ Finset.Icc 1 (n-k), f (j+t)) ≤
      (∑ j ∈ Finset.Icc 1 n, f j) + (k:ℝ)*B := by
  let s := Finset.Icc 1 (n-k)
  let u := s.image (fun j => j+t)
  let v := Finset.Icc 1 n
  have hi : Set.InjOn (fun j => j+t) (↑s : Set ℕ) :=
    fun _ _ _ _ h => Nat.add_right_cancel h
  have hs : u ⊆ v := by
    intro j hj
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hj
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi'
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard : (v \ u).card = k := by
    rw [card_sdiff_of_subset hs]
    unfold u v s
    rw [card_image_of_injOn hi, Nat.card_Icc, Nat.card_Icc]
    omega
  have hdiff : (∑ _j ∈ v \ u, -B) ≤ ∑ j ∈ v \ u, f j :=
    Finset.sum_le_sum fun j hj => hb j (mem_sdiff.mp hj).1
  rw [sum_const,hcard,nsmul_eq_mul] at hdiff
  have he : (∑ j ∈ u, f j) = ∑ j ∈ Finset.Icc 1 (n-k), f (j+t) := sum_image hi
  rw [← he, ← Finset.sum_sdiff (f := f) hs]
  linarith only [hdiff]

private def acEp (n j : ℕ) : ℝ :=
  if j ∈ ((2:ℕ) ^ Nat.log 2 n).divisors then vonMangoldt j else 0

private lemma acEpNN (n j : ℕ) : 0 ≤ acEp n j := by
  unfold acEp
  split
  · exact vonMangoldt_nonneg
  · exact le_rfl

private lemma acEpEven {n j : ℕ} (hj : Even j) (hjn : j ≤ n) :
    acEp n j = vonMangoldt j := by
  by_cases h : vonMangoldt j = 0
  · simp [acEp, h]
  obtain ⟨p, a, hp, _, rfl⟩ :=
    (isPrimePow_nat_iff j).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h)
  have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow hj.two_dvd)
  subst p
  have ha := Nat.le_log_of_pow_le (by decide : 1 < 2) hjn
  unfold acEp
  apply ite_eq_left
  exact Nat.mem_divisors.mpr ⟨pow_dvd_pow 2 ha, pow_ne_zero _ (by decide)⟩

private lemma acEpSum {n : ℕ} (hn : 16 ≤ n) :
    (∑ j ∈ Finset.Icc 1 n, acEp n j) ≤ Real.log n := by
  unfold acEp
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ j ∈ ((2:ℕ)^Nat.log 2 n).divisors, vonMangoldt j :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun _ hj => (mem_filter.mp hj).2)
        (fun _ _ _ => vonMangoldt_nonneg)
    _ = Real.log (((2:ℕ)^Nat.log 2 n : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ _ := Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0))

private def acLin (n j : ℕ) : ℝ := Real.log n * acEp n j - vonMangoldt j

private lemma acPoint {n k j : ℕ} (hk : ¬Even k) (hj : 1 ≤ j) (hjn : j+k ≤ n) :
    z j * z (j+k) ≤ 1 + acLin n j + acLin n (j+k) := by
  have hjn' : j ≤ n := by omega
  have h1 := acLam hj hjn'
  have h2 := acLam (show 1 ≤ j+k by omega) hjn
  have h0 : 0 ≤ Real.log n := vonMangoldt_nonneg.trans h1
  unfold z acLin
  by_cases ha : Even j
  · rw [acEpEven ha hjn']
    nlinarith only [mul_le_mul_of_nonneg_left h2 (vonMangoldt_nonneg (n := j)),
      mul_nonneg h0 (acEpNN n (j+k))]
  · have hb : Even (j+k) := Nat.even_add.mpr (iff_of_false ha hk)
    rw [acEpEven hb hjn]
    nlinarith only [mul_le_mul_of_nonneg_right h1 (vonMangoldt_nonneg (n := j+k)),
      mul_nonneg h0 (acEpNN n j)]

private lemma acOdd {n k : ℕ} (hn : 16 ≤ n) (hkn : k ≤ n) (hk : ¬Even k) :
    cor n k ≤ (n:ℝ) + 2 * (Real.log n ^ 2 - Chebyshev.psi n + k * Real.log n) := by
  have hl : 0 ≤ Real.log n := by linarith only [acLog hn]
  have hu : (∑ j ∈ Finset.Icc 1 n, acLin n j) ≤ Real.log n ^ 2 - Chebyshev.psi n := by
    unfold acLin
    rw [sum_sub_distrib, ← Finset.mul_sum, acPsi, sq]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (acEpSum hn) hl) le_rfl
  have hc (t : ℕ) (ht : t ≤ k) :
      (∑ j ∈ Finset.Icc 1 (n-k), acLin n (j+t)) ≤
        Real.log n ^ 2 - Chebyshev.psi n + k * Real.log n := by
    refine (acCut hkn ht (acLin n) (Real.log n) ?_).trans (add_le_add hu le_rfl)
    intro j hj
    unfold acLin
    linarith only [acLam (mem_Icc.mp hj).1 (mem_Icc.mp hj).2, mul_nonneg hl (acEpNN n j)]
  unfold cor
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 (n-k), (1 + acLin n j + acLin n (j+k)) := by
      refine Finset.sum_le_sum ?_
      intro j hj
      obtain ⟨h1,h2⟩ := mem_Icc.mp hj
      exact acPoint hk h1 (by omega)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      have h0 := hc 0 (Nat.zero_le _)
      simp only [Nat.add_zero] at h0
      have ht : ((n-k:ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
      linarith only [ht, h0, hc k le_rfl]

private lemma acZ {n j : ℕ} (hn : 16 ≤ n) (hj : 1 ≤ j) (hb : j ≤ 2*n) :
    |z j| ≤ 2 * Real.log n := by
  have h0 : 0 ≤ vonMangoldt j := vonMangoldt_nonneg
  have h1 := acLam hj hb
  rw [Nat.cast_mul, Nat.cast_ofNat] at h1
  rw [z, abs_le]
  constructor <;> linarith only [acLog hn, h0, h1, acTwo hn]

private lemma acEven (C : ℝ) {n k : ℕ} (hn : 16 ≤ n) (hkn : k ≤ n) :
    cor n k ≤ n * sv C k + max 0 (err C n k) - n + (k:ℝ) * (4 * Real.log n ^ 2) := by
  have hb (j : ℕ) (hj : j ∈ Finset.Icc 1 n) :
      -(4 * Real.log n ^ 2) ≤ z j * z (j+k) := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    have hz := acZ hn h1 (by omega)
    have hy := acZ hn (show 1 ≤ j+k by omega) (by omega)
    have hp : |z j * z (j+k)| ≤ 4 * Real.log n ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul hz hy (abs_nonneg _) ((abs_nonneg _).trans hz)).trans_eq (by ring)
    exact (abs_le.mp hp).1
  have hc := acCut hkn (Nat.zero_le k) (fun j => z j * z (j+k)) (4 * Real.log n ^ 2) hb
  simp only [Nat.add_zero] at hc
  have hm := le_max_right (0:ℝ) (err C n k)
  unfold err at hm
  unfold cor err
  linarith only [hm,hc]

private lemma acPsiLower (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 16 ≤ n → (n:ℝ) - B*tall n ≤ Chebyshev.psi n := by
  obtain ⟨b,hb,h⟩ := RHSquare.rh_psi_bound' rh
  refine ⟨4*b, by positivity, ?_⟩
  intro n hn
  have he : Chebyshev.psi n = ∑ j ∈ Finset.range (n+1), vonMangoldt j := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]
  have hpos : (1:ℝ) ≤ 2*n := by
    have : (16:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hle := pow_le_pow_left₀ (Real.log_nonneg hpos) (acTwo hn) 2
  have hbound := mul_le_mul_of_nonneg_left hle
    (show 0 ≤ b * Real.sqrt n by positivity)
  have hlow := (abs_le.mp (h n (by omega))).1
  rw [he,tall]
  linarith only [hbound,hlow]

lemma corBd (rh : RiemannHypothesis) (C : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ n k : ℕ, 16 ≤ n → 1 ≤ k → k ≤ Nat.sqrt n →
    cor n k ≤ (if Even k then (n:ℝ)*sv C k + max 0 (err C n k) else 0) -
      (n:ℝ) + A*tall n := by
  obtain ⟨B,hB,hpsi⟩ := acPsiLower rh
  refine ⟨4 + 2*B, by positivity, ?_⟩
  intro n k hn hk hks
  have hkn := hks.trans (Nat.sqrt_le_self n)
  have hkr : (k:ℝ) ≤ Real.sqrt n := (Nat.cast_le.mpr hks).trans Real.nat_sqrt_le_real_sqrt
  have hksq : (k:ℝ) * Real.log n ^ 2 ≤ tall n :=
    mul_le_mul_of_nonneg_right hkr (sq_nonneg _)
  have h1 : Real.log n ^ 2 ≤ tall n :=
    (le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hk : (1:ℝ) ≤ k)).trans hksq
  have h2 : (k:ℝ)*Real.log n ≤ tall n :=
    (mul_le_mul_of_nonneg_left (show Real.log n ≤ Real.log n ^ 2 by
      nlinarith only [acLog hn]) (Nat.cast_nonneg k)).trans hksq
  by_cases ha : Even k
  · rw [ite_eq_left ha]
    have ht : 0 ≤ tall n := by unfold tall; positivity
    linarith only [acEven C hn hkn, hksq, mul_nonneg hB.le ht]
  · rw [ite_eq_right ha]
    linarith only [acOdd hn hkn ha, hpsi n hn, h1, h2]

private lemma rootMem {n i : ℕ} (hi : i ∈ inds n) :
    2*2^i ≤ n ∧ 2^i ≤ Nat.sqrt n := by
  obtain ⟨a,_,b⟩ := (mem_filter.mp hi).2
  refine ⟨a,Nat.le_sqrt.mpr ?_⟩
  have hb := (Real.le_sqrt (by positivity) (by positivity)).mp b
  rw [sq] at hb
  exact_mod_cast hb

private lemma logBig {n : ℕ} (hn : 16 ≤ n) : 1 ≤ Real.log n := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<2^2)
    (by exact_mod_cast (show 2^2 ≤ n by omega) : (2:ℝ)^2 ≤ n)
  rw [Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_gt_d9]

private lemma spanBound (s : Finset ℕ) {k H : ℕ} (hk : 1 ≤ k) (hkh : k ≤ H)
    (hs : ∀ i ∈ s, k ≤ 2^i ∧ 2^i ≤ H) :
    (s.card:ℝ) ≤ 2*(1 + Real.log ((H:ℝ)/k)) := by
  have hk0 : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hh : (k:ℝ) ≤ H := Nat.cast_le.mpr hkh
  have hlog := Real.log_nonneg ((one_le_div hk0).mpr hh)
  rcases s.eq_empty_or_nonempty with he | he
  · rw [he,card_empty,Nat.cast_zero]
    linarith
  let l := s.min' he
  let u := s.max' he
  have hlo : k ≤ 2^l := (hs l (min'_mem s he)).1
  have hup : 2^u ≤ H := (hs u (max'_mem s he)).2
  have hlu : l ≤ u := min'_le _ _ (max'_mem s he)
  have hsub : s ⊆ Finset.Icc l u := fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hc' : (s.card:ℝ) + l ≤ (u:ℝ)+1 := by exact_mod_cast (show s.card+l ≤ u+1 by omega)
  have h1 := Real.log_le_log hk0 (show (k:ℝ) ≤ 2^l by exact_mod_cast hlo)
  have h2 := Real.log_le_log (by positivity : (0:ℝ)<2^u)
    (show (2:ℝ)^u ≤ H by exact_mod_cast hup)
  rw [Real.log_pow] at h1 h2
  rw [Real.log_div (hk0.trans_le hh).ne' hk0.ne']
  linarith [mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9] : 1/2 ≤ Real.log 2)
    (sub_nonneg.mpr (Nat.cast_le.mpr hlu : (l:ℝ) ≤ u))]

private lemma numScales (n : ℕ) (hn : 16 ≤ n) :
    ((inds n).card:ℝ) ≤ 4*Real.log n := by
  have hb := spanBound (inds n) (k:=1) (H:=n) le_rfl (by omega) (by
    intro i hi
    have h := (rootMem hi).1
    exact ⟨show 0 < (2:ℕ)^i by positivity,by omega⟩)
  rw [Nat.cast_one,div_one] at hb
  linarith [logBig hn]

private lemma scales (n : ℕ) :
    (∑ i ∈ inds n, (2:ℝ)^i) ≤ 2*Real.sqrt n := by
  rcases (inds n).eq_empty_or_nonempty with he | he
  · rw [he,sum_empty]
    positivity
  let m := (inds n).max' he
  have hm := (mem_filter.mp (max'_mem (inds n) he)).2.2.2
  change (2:ℝ)^m ≤ Real.sqrt n at hm
  have hsub : inds n ⊆ range (m+1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hi))
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  have hgeo := geom_sum_mul (2:ℝ) (m+1)
  rw [pow_succ] at hgeo
  linarith

private def budget (C : ℝ) (n h : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Ico 1 h).filter Even, max 0 (err C n k)

private lemma spent (C : ℝ) (n : ℕ) :
    (∑ i ∈ inds n, budget C n (2^i)) ≤
      2 * ∑ k ∈ (Finset.Icc 1 (Nat.sqrt n)).filter Even,
        (1 + Real.log ((Nat.sqrt n:ℝ)/k)) * max 0 (err C n k) := by
  let U := (Finset.Icc 1 (Nat.sqrt n)).filter Even
  let e := fun k => max 0 (err C n k)
  have hf (i) (hi : i ∈ inds n) :
      budget C n (2^i) = ∑ k ∈ U, if k < 2^i then e k else 0 := by
    rw [← sum_filter]
    have ht : (Finset.Ico 1 (2^i)).filter Even = U.filter (fun k => k < 2^i) := by
      ext k
      simp only [U,mem_filter,mem_Icc,mem_Ico]
      have hu := (rootMem hi).2
      constructor
      · rintro ⟨⟨ha,hb⟩,he⟩
        exact ⟨⟨⟨ha,hb.le.trans hu⟩,he⟩,hb⟩
      · rintro ⟨⟨⟨ha,_⟩,he⟩,hb⟩
        exact ⟨⟨ha,hb⟩,he⟩
    unfold budget
    rw [ht]
  rw [sum_congr rfl hf,sum_comm,mul_sum]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hk).1
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (spanBound _ h1 h2 ?_) (le_max_left _ _)
  intro i hi
  obtain ⟨hi,hki⟩ := mem_filter.mp hi
  exact ⟨hki.le,(rootMem hi).2⟩

private lemma weightSum {h : ℕ} (hh : 1 ≤ h) :
    (∑ k ∈ Finset.Ico 1 h, wt h k) = ((h:ℝ)-1)/2 := by
  have hr : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have he : (∑ k ∈ range h, (k:ℝ))*2 = (h:ℝ)*(h-1:ℝ) := by
    have hu := congrArg (Nat.cast : ℕ → ℝ) (Finset.sum_range_id_mul_two h)
    simpa only [Nat.cast_mul,Nat.cast_sum,Nat.cast_sub hh,Nat.cast_one,Nat.cast_ofNat] using hu
  have hs : (∑ k ∈ Finset.Ico 1 h, (k:ℝ)) = ∑ k ∈ range h, (k:ℝ) := by
    rw [sum_Ico_eq_sub _ hh]
    simp
  unfold wt
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico, Nat.cast_sub hh, Nat.cast_one,
    ← sum_div,hs]
  field_simp
  linarith

private lemma wpos {h k : ℕ} (hk : k ∈ Finset.Ico 1 h) : 0 ≤ wt h k := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hk
  exact sub_nonneg.mpr (div_le_one_of_le₀ (Nat.cast_le.mpr hb.le) (Nat.cast_nonneg _))

private lemma signSum {C A : ℝ} {n h : ℕ} (hc : 0 < C) (hp : HasProd w C)
    (ha : 0 < A) (hh : 1 ≤ h) (hsmall : h ≤ Nat.sqrt n)
    (he : ∀ k : ℕ, 1 ≤ k → k ≤ Nat.sqrt n →
      cor n k ≤ (if Even k then (n:ℝ)*sv C k + max 0 (err C n k) else 0) -
        (n:ℝ) + A*tall n) :
    (∑ k ∈ Finset.Ico 1 h, wt h k * cor n k) ≤
      (n:ℝ)/2 + budget C n h + (h:ℝ)*(A*tall n) := by
  let s := Finset.Ico 1 h
  let ev := s.filter Even
  have ht : 0 ≤ tall n := by unfold tall; positivity
  have h1 : (∑ k ∈ ev, wt h k * max 0 (err C n k)) ≤ budget C n h := by
    refine sum_le_sum fun k _ => mul_le_of_le_one_left (le_max_left _ _) ?_
    unfold wt
    exact sub_le_self _ (by positivity)
  have hf : (∑ k ∈ s, wt h k * (if Even k then (n:ℝ)*sv C k + max 0 (err C n k) else 0))
      ≤ (n:ℝ)*(h/2:ℝ) + budget C n h := by
    calc
      _ = (n:ℝ)*(∑ k ∈ ev, wt h k * sv C k) +
          (∑ k ∈ ev, wt h k * max 0 (err C n k)) := by
        rw [mul_sum,← sum_add_distrib]
        unfold ev
        rw [sum_filter]
        refine sum_congr rfl fun k _ => ?_
        split <;> ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (singBound hc hp hh) (Nat.cast_nonneg _)) h1
  calc
    _ ≤ ∑ k ∈ s, wt h k * ((if Even k then (n:ℝ)*sv C k + max 0 (err C n k) else 0) -
        n + A*tall n) := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨ha,hb⟩ := mem_Ico.mp hk
      exact mul_le_mul_of_nonneg_left (he k ha (hb.le.trans hsmall)) (wpos hk)
    _ ≤ _ := by
      simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
      rw [← sum_mul, ← sum_mul]
      have hs : (∑ k ∈ s, wt h k) = ((h:ℝ)-1)/2 := weightSum hh
      have ht' : (∑ k ∈ s, wt h k) * (A*tall n) ≤ (h:ℝ)*(A*tall n) :=
        mul_le_mul_of_nonneg_right (by linarith only [hs,Nat.cast_nonneg (α:=ℝ) h]) (by positivity)
      rw [hs] at ht' ⊢
      linarith only [hf,ht']

private lemma oneScale {C A : ℝ} {n : ℕ} (hc : 0 < C) (hp : HasProd w C)
    (ha : 0 < A) (hn : 16 ≤ n)
    (he : ∀ k : ℕ, 1 ≤ k → k ≤ Nat.sqrt n →
      cor n k ≤ (if Even k then (n:ℝ)*sv C k + max 0 (err C n k) else 0) -
        (n:ℝ) + A*tall n) {i : ℕ} (hi : i ∈ inds n) :
    |layer n (2^i)| ≤ 9*(n:ℝ)*Real.log n + budget C n (2^i) +
      (2:ℝ)^i * (A*tall n) := by
  let h : ℕ := 2^i
  have hh : 1 ≤ h := by change 0 < (2:ℕ)^i; positivity
  have hh' : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
  obtain ⟨hn1,hn2⟩ := rootMem hi
  change |layer n h| ≤ _
  rw [layer_eq n h hh hn1, abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*h)]
  rw [div_le_iff₀ (by positivity)]
  have hs := (mirrorBound n h).trans (overlap (n := n) hh (by unfold h; omega))
  have hT := signSum hc hp ha hh hn2 he
  have hd := diag hn
  rw [show (2:ℝ)^i = h by simp [h]]
  linarith only [hs, mul_le_mul_of_nonneg_left hT hh'.le, mul_le_mul_of_nonneg_left hd hh'.le,
    mul_le_mul_of_nonneg_left (logBig hn) (mul_nonneg hh'.le (Nat.cast_nonneg (α:=ℝ) n)),
    mul_nonneg hh'.le (Nat.cast_nonneg (α:=ℝ) n)]

private def lhs (n : ℕ) := ∑ i ∈ inds n, |layer n (2^i)|

private lemma extend (B : ℝ) (hb : 0 < B)
    (hbnd : ∀ n : ℕ, 16 ≤ n → lhs n ≤ B * n * (Real.log n)^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → lhs n ≤ C*n*(Real.log n)^2 := by
  let f := fun n : ℕ => lhs n / ((n:ℝ)*(Real.log n)^2)
  let W := ∑ n ∈ range 16, |f n|
  have hw : 0 ≤ W := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B+W,by positivity,?_⟩
  intro n hn
  by_cases hn16 : 16 ≤ n
  · exact (hbnd n hn16).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hw) (by positivity)) (sq_nonneg _))
  · have hn1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hlog := Real.log_pos hn1
    have hfl : f n ≤ W := (le_abs_self _).trans
      (single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega)))
    rw [mul_assoc]
    exact (div_le_iff₀ (by positivity)).mp (hfl.trans (le_add_of_nonneg_left hb.le))

private lemma finish (rh : RiemannHypothesis) {C B : ℝ}
    (hc : 0 < C) (hp : HasProd w C) (hb : 0 < B)
    (hg : ∀ n : ℕ, 3 ≤ n →
      (∑ k ∈ (Finset.Icc 1 (Nat.sqrt n)).filter Even,
        (1 + Real.log ((Nat.sqrt n:ℝ)/k)) * max 0 (err C n k)) ≤ B*n*(Real.log n)^2) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 3 ≤ n → lhs n ≤ K*n*(Real.log n)^2 := by
  obtain ⟨A,ha,he⟩ := corBd rh C
  refine extend (36+2*B+2*A) (by positivity) ?_
  intro n hn
  have hl := logBig hn
  have hn0 : 0 < (n:ℝ) := by positivity
  have h1 := sum_le_sum (fun i hi => oneScale hc hp ha hn (fun k => he n k hn) hi)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul] at h1
  refine h1.trans ?_
  have ht : 0 ≤ tall n := by unfold tall; positivity
  have h2 := (spent C n).trans (mul_le_mul_of_nonneg_left (hg n (by omega)) (by norm_num : (0:ℝ)≤2))
  have h3 := mul_le_mul_of_nonneg_right (numScales n hn)
    (show 0 ≤ 9 * (n:ℝ)*Real.log n from mul_nonneg (by positivity) (by linarith))
  have h4 := mul_le_mul_of_nonneg_right (scales n) (mul_nonneg ha.le ht)
  have h5 : 2*Real.sqrt n * (A*tall n) = 2*A*n*(Real.log n)^2 := by
    unfold tall
    linear_combination 2*A*(Real.log n)^2 * Real.sq_sqrt hn0.le
  linarith only [h2,h3,h4,h5]

end
end ACM

open ACM


theorem Conjectures.TriangleLogSaving.Ac2 : (RiemannHypothesis →
(
  let w := fun p : ℕ => if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
  ∃ C : ℝ, 0 < C ∧ HasProd w C ∧
   let S := fun k : ℕ => 2*C*(∏ p ∈ k.primeFactors.erase 2, ((p:ℝ)-1)/((p:ℝ)-2))
   let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - 1
   let E := fun X k : ℕ =>
     (∑ n ∈ Finset.Icc 1 X, z n*z (n+k)) - X*(S k-1)
   ∃ B : ℝ, 0 < B ∧ ∀ X : ℕ, 3 ≤ X →
   let H := Nat.sqrt X
   let W := fun k : ℕ => 1 + Real.log ((H:ℝ)/k)
   (∑ k ∈ (Finset.Icc 1 H).filter Even, W k * max 0 (E X k)) ≤ B*X*(Real.log X)^2
) →
let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - (1 : ℝ)
let S := fun n : ℕ => ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a), z a * z b
let A := fun n h : ℕ => (∑ j ∈ Finset.range h, S (n-j)) / (h : ℝ)
let L := fun n h : ℕ => A n h - A n (2*h)
∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
 (∑ i ∈ (Finset.range n).filter (fun i => 2 * 2^i ≤ n ∧ Real.log n < (2 : ℝ)^i ∧ (2 : ℝ)^i ≤ Real.sqrt n), |L n (2^i)|) ≤ C * n * (Real.log n)^2) := by
  intro hRH hac
  obtain ⟨C,hc,hp,B,hb,hg⟩ := hac
  exact finish hRH (C := C) hc hp hb hg
