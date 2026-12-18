import Mathlib

/- IS6. The generator discrepancy is summed by parts at every exponent.
The k-th layer costs O(C log² N / k²). Symmetry then moves the sum
estimate onto the inner factor of each of the two convolution errors. -/

open Finset Real
open ArithmeticFunction hiding log id
namespace IntegerGenerator
noncomputable section

def L (P : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0
    then Real.log p else 0

def indicator (P : ℕ → Bool) (p : ℕ) : ℝ := if P p then 1 else 0

def bases (P : ℕ → Bool) (p : ℕ) : ℝ :=
  indicator P p - (if p.Prime then 1 else 0)

def cnt (P : ℕ → Bool) (n : ℕ) : ℝ := ∑ p ∈ Icc 2 n, bases P p

def weighted (P : ℕ → Bool) (n : ℕ) : ℝ := ∑ p ∈ Icc 2 n, bases P p * log p

lemma log_mono_nat {n m : ℕ} (h : n ≤ m) : log (n:ℝ) ≤ log m := by
  by_cases hn : n = 0
  · simp [hn, Real.log_natCast_nonneg]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

lemma partialBound {P : ℕ → Bool} {C : ℝ} (hc : 0 < C)
    (h : ∀ n, |cnt P n| ≤ C * log n) (n : ℕ) :
    |weighted P n - cnt P n * log n| ≤ C * (log n)^2 := by
  induction n with
  | zero => simp [weighted,cnt]
  | succ n ih =>
    by_cases hn : n = 0
    · simp [hn, weighted, cnt]
    have h2 : 2 ≤ n+1 := by omega
    have he : weighted P (n+1) - cnt P (n+1) * log (n+1:ℕ) =
        (weighted P n - cnt P n * log n) - cnt P n * (log (n+1:ℕ) - log n) := by
      unfold weighted cnt
      rw [sum_Icc_succ_top h2, sum_Icc_succ_top h2]
      ring
    rw [he]
    have hd := sub_nonneg.mpr (log_mono_nat (Nat.le_succ n))
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hd]
    apply (add_le_add ih (mul_le_mul_of_nonneg_right (h n) hd)).trans
    nlinarith [mul_nonneg (mul_nonneg hc.le (Real.log_natCast_nonneg (n+1))) hd]

lemma weighted_le {P : ℕ → Bool} {C : ℝ} (hc : 0 < C)
    (h : ∀ n, |cnt P n| ≤ C * log n) (n : ℕ) :
    |weighted P n| ≤ 2*C*(log n)^2 := by
  have hd := partialBound hc h n
  have he := abs_add_le (weighted P n - cnt P n * log n) (cnt P n * log n)
  rw [sub_add_cancel,abs_mul,abs_of_nonneg (Real.log_natCast_nonneg n)] at he
  linarith [mul_le_mul_of_nonneg_right (h n) (Real.log_natCast_nonneg n)]

def layer (n k : ℕ) := (Icc 2 n).filter fun p => p^k ≤ n

lemma layer_le {P : ℕ → Bool} {C : ℝ} (hc : 0 < C)
    (h : ∀ n, |cnt P n| ≤ C * log n) (n k : ℕ) (hk : 1 ≤ k) :
    |∑ p ∈ layer n k, bases P p * log p| ≤ 2*C*(log n)^2 * (1/(k:ℝ)^2) := by
  rcases (layer n k).eq_empty_or_nonempty with he|he
  · rw [he,sum_empty,abs_zero]; positivity
  let m := (layer n k).max' he
  have hm : m ∈ layer n k := max'_mem _ he
  obtain ⟨hi,hl⟩ := mem_filter.mp hm
  obtain ⟨hm2,hmn⟩ := mem_Icc.mp hi
  have eq : layer n k = Icc 2 m := by
    ext p
    constructor
    · intro hp
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hp).1).1, le_max' _ _ hp⟩
    · intro hp
      obtain ⟨h2,h3⟩ := mem_Icc.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h2,h3.trans hmn⟩,(Nat.pow_le_pow_left h3 k).trans hl⟩
  rw [eq]
  have hx := log_mono_nat hl
  rw [Nat.cast_pow,Real.log_pow] at hx
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  apply (weighted_le hc h m).trans
  have he' := pow_le_pow_left₀ (mul_nonneg hkp.le (Real.log_natCast_nonneg m)) hx 2
  rw [mul_pow] at he'
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity : (0:ℝ) < (k:ℝ)^2)]
  linarith [mul_le_mul_of_nonneg_left he' (show (0:ℝ) ≤ 2*C by positivity)]

lemma inverse_sum (n : ℕ) :
    (∑ k ∈ Icc 1 n, (1/(k:ℝ)^2)) ≤ 2-2/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), Nat.cast_add, Nat.cast_one]
    apply (add_le_add ih le_rfl).trans
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

def entry (P : ℕ → Bool) (p n : ℕ) : ℝ :=
  if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0
    then log p else 0

lemma column {n p : ℕ} (P : ℕ → Bool) (hp : p ∈ Icc 2 n) :
    (∑ m ∈ Icc 1 n, entry P p m) = (Nat.log p n:ℝ) * (indicator P p * log p) := by
  obtain ⟨h2,hpn⟩ := mem_Icc.mp hp
  have hn : n ≠ 0 := by omega
  let A := (Icc 1 (Nat.log p n)).image (fun k => p^k)
  have hA : A ⊆ Icc 1 n := by
    intro m hm
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    obtain ⟨ha,hb⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨Nat.one_le_pow k p (by omega),Nat.pow_le_of_le_log hn hb⟩
  have he (m : ℕ) (hm : m ∈ Icc 1 n) :
      ((Icc 1 m).filter (fun k => p^k = m)).card > 0 ↔ m ∈ A := by
    rw [gt_iff_lt, Finset.card_pos,mem_image]
    constructor
    · rintro ⟨k,hk⟩
      obtain ⟨hk,rfl⟩ := mem_filter.mp hk
      exact ⟨k,mem_Icc.mpr ⟨(mem_Icc.mp hk).1,
        Nat.le_log_of_pow_le h2 (mem_Icc.mp hm).2⟩,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      have hk' : k ≤ Nat.log p (p^k) := Nat.le_log_of_pow_le h2 le_rfl
      exact ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hk).1,
        hk'.trans (Nat.log_le_self _ _)⟩,rfl⟩⟩
  calc
    _ = ∑ m ∈ A, entry P p m := by
      symm
      apply Finset.sum_subset hA
      intro m hm hma
      simp [entry,he m hm,hma]
    _ = ∑ _ ∈ A, indicator P p * log p := by
      apply sum_congr rfl
      intro m hm
      simp [entry,(he m (hA hm)).mpr hm,indicator,ite_mul]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      unfold A
      rw [card_image_of_injective _ (Nat.pow_right_injective h2)]
      simp

lemma Lsum (P : ℕ → Bool) (n : ℕ) :
    (∑ m ∈ Icc 1 n, L P m) =
      ∑ p ∈ Icc 2 n, (Nat.log p n:ℝ) * (indicator P p * log p) := by
  calc
    _ = ∑ m ∈ Icc 1 n, ∑ p ∈ Icc 2 n, entry P p m := by
      apply sum_congr rfl
      intro m hm
      apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (mem_Icc.mp hm).2)
      intro p hp hn
      have hpm : m < p := by
        have h2 := (mem_Icc.mp hp).1
        exact lt_of_not_ge (fun h => hn (mem_Icc.mpr ⟨h2,h⟩))
      apply if_neg
      rintro ⟨_,h⟩
      obtain ⟨k,hk⟩ := Finset.card_pos.mp h
      obtain ⟨hk,rfl⟩ := mem_filter.mp hk
      exact (hpm.not_ge (Nat.le_self_pow (by have := (mem_Icc.mp hk).1; omega : k ≠ 0) p)).elim
    _ = _ := by rw [Finset.sum_comm]; exact sum_congr rfl (fun p hp => column P hp)

lemma standard_sum (n : ℕ) :
    (∑ m ∈ Icc 1 n, vonMangoldt m) = Chebyshev.psi n := by
  simp [Chebyshev.psi,← Icc_add_one_left_eq_Ioc]

lemma discrepancies (P : ℕ → Bool) (n : ℕ) :
    (∑ m ∈ Icc 1 n, L P m) - (∑ m ∈ Icc 1 n, vonMangoldt m) =
      ∑ k ∈ Icc 1 n, ∑ p ∈ layer n k, bases P p * log p := by
  rw [Lsum,standard_sum,Chebyshev.psi_eq_sum_mul_log_prime,
    Nat.primesLE_eq_filter_Icc_two,Finset.sum_filter,← Finset.sum_sub_distrib]
  unfold layer
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨h2,hpn⟩ := mem_Icc.mp hp
  have hn : n ≠ 0 := by omega
  have he : (Icc 1 n).filter (fun k => p^k ≤ n) = Icc 1 (Nat.log p n) := by
    ext k
    simp only [mem_filter,mem_Icc,← Nat.le_log_iff_pow_le h2 hn]
    have := Nat.log_le_self p n
    omega
  rw [← sum_filter,he,sum_const,nsmul_eq_mul]
  unfold bases
  simp only [Nat.card_Icc, Nat.add_sub_cancel]
  split_ifs <;> ring

lemma discrepancy_bound {P : ℕ → Bool} {C : ℝ} (hc : 0 < C)
    (h : ∀ n, |cnt P n| ≤ C * log n) (n : ℕ) :
    |(∑ m ∈ Icc 1 n, L P m) - (∑ m ∈ Icc 1 n, vonMangoldt m)| ≤ 4*C*(log n)^2 := by
  rw [discrepancies]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun k hk => layer_le hc h n k (mem_Icc.mp hk).1)).trans
  rw [← Finset.mul_sum]
  have hle : (∑ k ∈ Icc 1 n, (1/(k:ℝ)^2)) ≤ 2 :=
    (inverse_sum n).trans (sub_le_self _ (by positivity))
  linarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2*C*(log n)^2)]



def triangle (f g : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 N, (f a-1) * ∑ b ∈ Icc 1 (N-a), (g b-1)

lemma square (f g : ℕ → ℝ) (N : ℕ) :
    triangle f g N = ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
      if a+b ≤ N then (f a-1)*(g b-1) else 0 := by
  unfold triangle
  apply sum_congr rfl
  intro a ha
  have he : Icc 1 (N-a) = (Icc 1 N).filter (fun b => a+b ≤ N) := by
    ext b
    simp only [mem_filter,mem_Icc]
    omega
  rw [Finset.mul_sum,he,Finset.sum_filter]

lemma symmetry (f g : ℕ → ℝ) (N : ℕ) : triangle f g N = triangle g f N := by
  rw [square,square,Finset.sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [Nat.add_comm b a,mul_comm]

lemma error {N : ℕ} {D : ℝ} (f g r : ℕ → ℝ) (hr : ∀ a, 0 ≤ r a)
    (h : ∀ n ≤ N, |(∑ m ∈ Icc 1 n, f m) - (∑ m ∈ Icc 1 n, g m)| ≤ D) :
    |triangle r f N - triangle r g N| ≤ ((∑ m ∈ Icc 1 N, r m) + N) * D := by
  have he : ((∑ m ∈ Icc 1 N, r m) + N) * D = ∑ a ∈ Icc 1 N, (r a + 1)*D := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib]
    simp
  rw [he,triangle,triangle,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [← mul_sub,Finset.sum_sub_distrib,Finset.sum_sub_distrib,sub_sub_sub_cancel_right,abs_mul]
  apply mul_le_mul _ (h (N-a) (Nat.sub_le _ _)) (abs_nonneg _) (by have := hr a; positivity)
  rw [abs_le]
  constructor <;> linarith [hr a]

lemma total_err {N : ℕ} {D : ℝ} (hD : 0 ≤ D) (f g : ℕ → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (h : ∀ n ≤ N, |(∑ m ∈ Icc 1 n, f m) - (∑ m ∈ Icc 1 n, g m)| ≤ D) :
    |triangle f f N - triangle g g N| ≤ (2*((∑ m ∈ Icc 1 N, g m) + N)+D)*D := by
  have h1 := error f g f hf h
  have h2 := error f g g hg h
  rw [symmetry g f] at h2
  have h3 := (abs_sub_le (triangle f f N) (triangle f g N) (triangle g g N)).trans
    (add_le_add h1 h2)
  have h4 := mul_le_mul_of_nonneg_right (abs_le.mp (h N le_rfl)).2 hD
  linarith only [h3,h4]

lemma small_log {N : ℕ} (hN : 3 ≤ N) : (log N)^2 ≤ 4 * N := by
  have hp : 0 < (N:ℝ) := by positivity
  have he := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at he
  have hl : log N ≤ 2 * Real.sqrt N := by linarith
  have h := pow_le_pow_left₀ (Real.log_natCast_nonneg N) hl 2
  rw [mul_pow,Real.sq_sqrt hp.le] at h
  linarith

lemma std (N : ℕ) : (∑ m ∈ Icc 1 N, vonMangoldt m) ≤ 7*N := by
  rw [standard_sum]
  apply (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]

lemma positive (P : ℕ → Bool) (a : ℕ) : 0 ≤ L P a := by
  apply Finset.sum_nonneg
  intro p _
  split
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

lemma to_cnt (P : ℕ → Bool) {C : ℝ} (hc : 0 < C)
    (h : ∀ n : ℕ, 2 ≤ n →
      let I := Finset.Icc 2 n
      |(((I.filter (fun i => P i = true)).card:ℝ) - ((I.filter Nat.Prime).card:ℝ))|
        ≤ C * Real.log n) (n : ℕ) : |cnt P n| ≤ C * log n := by
  by_cases hn : 2 ≤ n
  · have he := h n hn
    unfold cnt bases indicator
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    simpa only [sum_const,nsmul_eq_mul,mul_one] using he
  · have he : Icc 2 n = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simp [cnt,he,mul_nonneg hc.le (Real.log_natCast_nonneg n)]

end
end IntegerGenerator

open IntegerGenerator in
theorem Conjectures.TriangleLogSaving.Is6 :
let L : (ℕ → Bool) → ℕ → ℝ := fun P n =>
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
let S : (ℕ → ℝ) → ℕ → ℝ := fun f N =>
  ∑ a ∈ Finset.Icc 1 N, (f a-1) * ∑ b ∈ Finset.Icc 1 (N-a), (f b-1)
let R : (ℕ → Bool) → ℕ → ℝ := fun P N =>
  |S (L P) N - S (fun n => ArithmeticFunction.vonMangoldt n) N| / ((N:ℝ)*Real.log N^2)
∀ C : ℝ, 0 < C → ∃ B : ℝ, 0 < B ∧ ∀ P : ℕ → Bool,
 (∀ n : ℕ, 2 ≤ n →
  let I := Finset.Icc 2 n
  |(((I.filter (fun i => P i = true)).card:ℝ) - ((I.filter Nat.Prime).card:ℝ))|
    ≤ C * Real.log n) →
 ∀ N : ℕ, 3 ≤ N → R P N ≤ B := by
  refine fun C hc => ⟨(16+16*C)*(4*C),by positivity,?_⟩
  intro P hP N hN
  have h := discrepancy_bound hc (to_cnt P hc hP)
  have hd : 0 ≤ 4*C*(log N)^2 := by positivity
  have hs := total_err (N:=N) hd (L P) (fun n => vonMangoldt n)
    (positive P) (fun _ => vonMangoldt_nonneg) (by
      intro n hn
      exact (h n).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_natCast_nonneg n) (log_mono_nat hn) 2) (by positivity)))
  have hp : (0:ℝ) < N * (log N)^2 := by
    have h' : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
    have := Real.log_pos h'
    positivity
  apply (div_le_iff₀ hp).mpr
  apply hs.trans
  have hu : 2*((∑ m ∈ Icc 1 N, vonMangoldt m) + N) + 4*C*(log N)^2 ≤
      (16+16*C)*N := by
    linarith [std N,mul_le_mul_of_nonneg_left (small_log hN) (show 0 ≤ 4*C by positivity)]
  apply (mul_le_mul_of_nonneg_right hu hd).trans
  exact le_of_eq (by ring)
