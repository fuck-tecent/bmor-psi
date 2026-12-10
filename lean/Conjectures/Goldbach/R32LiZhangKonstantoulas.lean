import Mathlib

open Finset MeasureTheory
open scoped BigOperators Classical

namespace R32LiZhangKonstantoulasProof

noncomputable section

def rA (A : Set ℕ) (n : ℕ) : ℕ :=
  ((Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter (fun x : ℕ × ℕ =>
    x.1 ∈ A ∧ x.2 ∈ A ∧ x.1 + x.2 = n)).card

def aInd (A : Set ℕ) (n : ℕ) : ℝ :=
  if n ∈ A then 1 else 0

def diagInd (A : Set ℕ) (n : ℕ) : ℕ :=
  if Even n ∧ n / 2 ∈ A then 1 else 0

lemma aInd_nonneg (A : Set ℕ) (n : ℕ) : 0 ≤ aInd A n := by
  unfold aInd; split_ifs <;> norm_num

lemma aInd_le_one (A : Set ℕ) (n : ℕ) : aInd A n ≤ 1 := by
  unfold aInd; split_ifs <;> norm_num

lemma aInd_sq (A : Set ℕ) (n : ℕ) : (aInd A n) ^ 2 = aInd A n := by
  unfold aInd; split_ifs <;> norm_num

lemma rA_eq_sum_antidiagonal (A : Set ℕ) (n : ℕ) :
    (rA A n : ℝ) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, aInd A x.1 * aInd A x.2 := by
  unfold rA
  have hfilter :
      (Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter (fun x : ℕ × ℕ =>
        x.1 ∈ A ∧ x.2 ∈ A ∧ x.1 + x.2 = n) =
      (Finset.HasAntidiagonal.antidiagonal n).filter (fun x : ℕ × ℕ => x.1 ∈ A ∧ x.2 ∈ A) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.HasAntidiagonal.mem_antidiagonal]
    constructor
    · rintro ⟨_, h1, h2, hsum⟩
      exact ⟨hsum, h1, h2⟩
    · rintro ⟨hsum, h1, h2⟩
      exact ⟨⟨⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩⟩, h1, h2, hsum⟩
  rw [hfilter, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold aInd
  split_ifs <;> simp_all

lemma rA_le_succ (A : Set ℕ) (n : ℕ) : rA A n ≤ n + 1 := by
  have h1 : (rA A n : ℝ) ≤ (n : ℝ) + 1 := by
    rw [rA_eq_sum_antidiagonal]
    calc
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, aInd A x.1 * aInd A x.2
        ≤ ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h1 := aInd_nonneg A x.1
          have h2 := aInd_le_one A x.1
          have h3 := aInd_nonneg A x.2
          have h4 := aInd_le_one A x.2
          nlinarith
      _ = ((Finset.HasAntidiagonal.antidiagonal n).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (n : ℝ) + 1 := by rw [Finset.Nat.card_antidiagonal]; push_cast; rfl
  exact_mod_cast h1

lemma rA_parity_decomp (A : Set ℕ) (n : ℕ) :
    ∃ s : ℕ, rA A n = 2 * s + diagInd A n := by
  let S := (Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter (fun x : ℕ × ℕ =>
    x.1 ∈ A ∧ x.2 ∈ A ∧ x.1 + x.2 = n)
  let S_eq := S.filter (fun x => x.1 = x.2)
  let S_lt := S.filter (fun x => x.1 < x.2)
  let S_gt := S.filter (fun x => x.2 < x.1)
  have hS_split : S.card = S_lt.card + S_gt.card + S_eq.card := by
    have h1 : S = (S_lt ∪ S_gt) ∪ S_eq := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, S_lt, S_gt, S_eq]
      constructor
      · intro hx
        rcases lt_trichotomy x.1 x.2 with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨hx, hlt⟩)
        · exact Or.inr ⟨hx, heq⟩
        · exact Or.inl (Or.inr ⟨hx, hgt⟩)
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    have hd1 : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hd2 : Disjoint (S_lt ∪ S_gt) S_eq := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have heq := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h
      · have := (Finset.mem_filter.mp h).2; omega
      · have := (Finset.mem_filter.mp h).2; omega
    rw [h1, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hswap : S_lt.card = S_gt.card := by
    refine Finset.card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hlt⟩
      rcases Finset.mem_filter.mp hxS with ⟨hxP, h1, h2, hsum⟩
      rcases Finset.mem_product.mp hxP with ⟨hp1, hp2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩,
        h2, h1, by omega⟩, hlt⟩
    · intro x _ y _ hxy
      exact Prod.ext (congrArg Prod.snd hxy) (congrArg Prod.fst hxy)
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyS, hgt⟩
      rcases Finset.mem_filter.mp hyS with ⟨hyP, h1, h2, hsum⟩
      rcases Finset.mem_product.mp hyP with ⟨hp1, hp2⟩
      refine ⟨(y.2, y.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, h2, h1, by omega⟩, hgt⟩, rfl⟩
  have hdiag : S_eq.card = diagInd A n := by
    unfold diagInd
    split_ifs with h
    · rcases h with ⟨⟨k, hk⟩, hmem⟩
      have hhalf : n / 2 = k := by omega
      have hset : S_eq = {(k, k)} := by
        ext x
        simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          S_eq, S]
        constructor
        · rintro ⟨⟨_, _, _, hsum⟩, heq⟩
          exact Prod.ext (by omega) (by omega)
        · rintro rfl
          refine ⟨⟨⟨⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩⟩, ?_, ?_, by omega⟩, rfl⟩
          · rwa [← hhalf]
          · rwa [← hhalf]
      rw [hset, Finset.card_singleton]
    · have hset : S_eq = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false, Finset.mem_filter, S_eq, S]
        rintro ⟨⟨_, h1, _, hsum⟩, heq⟩
        apply h
        refine ⟨⟨x.1, by omega⟩, ?_⟩
        have hx : n / 2 = x.1 := by omega
        rwa [hx]
      rw [hset, Finset.card_empty]
  refine ⟨S_lt.card, ?_⟩
  change S.card = 2 * S_lt.card + diagInd A n
  omega

lemma pointwise_bound_five (A : Set ℕ) (n : ℕ) (h : rA A n ≤ 5) :
    ((rA A n : ℝ) - 5 / 2) ^ 2 - (rA A n : ℝ) ≤
      -(7 / 4 : ℝ) + 8 * (if rA A n = 0 then (1 : ℝ) else 0) + 3 * (diagInd A n : ℝ) := by
  obtain ⟨s, hs⟩ := rA_parity_decomp A n
  have hd : diagInd A n = 0 ∨ diagInd A n = 1 := by
    unfold diagInd; split_ifs <;> simp
  rcases hd with hd0 | hd1
  · have hcases : rA A n = 0 ∨ rA A n = 2 ∨ rA A n = 4 := by omega
    rcases hcases with h' | h' | h' <;> simp [h', hd0] <;> norm_num
  · have hcases : rA A n = 1 ∨ rA A n = 3 ∨ rA A n = 5 := by omega
    rcases hcases with h' | h' | h' <;> simp [h', hd1] <;> norm_num

lemma pointwise_bound_three (A : Set ℕ) (n : ℕ) (h : rA A n ≤ 3) :
    ((rA A n : ℝ) - 1) ^ 2 - (rA A n : ℝ) ≤
      -(1 : ℝ) + 2 * (if rA A n = 0 then (1 : ℝ) else 0) + 2 * (diagInd A n : ℝ) := by
  obtain ⟨s, hs⟩ := rA_parity_decomp A n
  have hd : diagInd A n = 0 ∨ diagInd A n = 1 := by
    unfold diagInd; split_ifs <;> simp
  rcases hd with hd0 | hd1
  · have hcases : rA A n = 0 ∨ rA A n = 2 := by omega
    rcases hcases with h' | h'
    · simp [h', hd0]; norm_num
    · simp [h', hd0]; norm_num
  · have hcases : rA A n = 1 ∨ rA A n = 3 := by omega
    rcases hcases with h' | h'
    · simp [h', hd1]
    · simp [h', hd1]; norm_num

/-! ### Part 2: Power series and Parseval on the circle -/

lemma summable_linear_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_of_nonneg hr0]; exact hr1)).summable
  have h2 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  simpa [add_mul] using h1.add h2

lemma summable_quad_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * r ^ n) := by
  have hC : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 * r ^ n ≤ C * (Real.sqrt r) ^ n := by
    have ht : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * (Real.sqrt r) ^ n)
        Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (Real.sqrt (Real.sqrt r)) ^ n)
          Filter.atTop (nhds 0) := by
        have hsr0 : 0 ≤ Real.sqrt (Real.sqrt r) := Real.sqrt_nonneg _
        have hsr1 : Real.sqrt (Real.sqrt r) < 1 := by
          rw [Real.sqrt_lt' (by norm_num)]
          have : Real.sqrt r < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
          linarith
        exact (summable_linear_geom hsr0 hsr1).tendsto_atTop_zero
      have hmul := hsq.mul hsq
      simp only [mul_zero] at hmul
      refine hmul.congr fun n => ?_
      have hpow : (Real.sqrt (Real.sqrt r)) ^ n * (Real.sqrt (Real.sqrt r)) ^ n =
          (Real.sqrt r) ^ n := by
        rw [← mul_pow, Real.mul_self_sqrt (Real.sqrt_nonneg r)]
      calc
        ((n : ℝ) + 1) * (Real.sqrt (Real.sqrt r)) ^ n *
            (((n : ℝ) + 1) * (Real.sqrt (Real.sqrt r)) ^ n)
          = ((n : ℝ) + 1) ^ 2 * ((Real.sqrt (Real.sqrt r)) ^ n * (Real.sqrt (Real.sqrt r)) ^ n) := by ring
        _ = ((n : ℝ) + 1) ^ 2 * (Real.sqrt r) ^ n := by rw [hpow]
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) 1 zero_lt_one
    let C0 : ℝ := 1 + ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * (Real.sqrt r) ^ k
    refine ⟨C0, by positivity, fun n => ?_⟩
    have hreq : r ^ n = (Real.sqrt r) ^ n * (Real.sqrt r) ^ n := by
      rw [← mul_pow, Real.mul_self_sqrt hr0]
    rw [hreq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Real.sqrt_nonneg r) n)
    by_cases hn : n < N
    · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
      have hle : ((n : ℝ) + 1) ^ 2 * (Real.sqrt r) ^ n ≤
          ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * (Real.sqrt r) ^ k :=
        Finset.single_le_sum (f := fun k : ℕ => ((k : ℝ) + 1) ^ 2 * (Real.sqrt r) ^ k)
          (fun k _ => mul_nonneg (sq_nonneg _) (pow_nonneg (Real.sqrt_nonneg r) k)) hmem
      dsimp [C0]; linarith
    · have h1' := hN n (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1'
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * (Real.sqrt r) ^ k :=
        Finset.sum_nonneg fun k _ => by positivity
      dsimp [C0]; linarith
  obtain ⟨C, _, hC⟩ := hC
  refine Summable.of_nonneg_of_le (fun n => by positivity) hC ?_
  exact (summable_geometric_of_lt_one (Real.sqrt_nonneg r)
    (by rw [Real.sqrt_lt' (by norm_num)]; linarith)).mul_left C

lemma summable_of_linear_bound {u : ℕ → ℝ} {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu : ∀ n : ℕ, |u n| ≤ C * ((n : ℝ) + 1)) :
    Summable (fun n : ℕ => |u n| * r ^ n) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => mul_le_mul_of_nonneg_right (hu n) (pow_nonneg hr0 n)) ?_
  have := (summable_linear_geom hr0 hr1).mul_left C
  exact this.congr fun n => by ring

lemma summable_sq_of_linear_bound {u : ℕ → ℝ} {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu : ∀ n : ℕ, |u n| ≤ C * ((n : ℝ) + 1)) :
    Summable (fun n : ℕ => (u n) ^ 2 * (r ^ 2) ^ n) := by
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 < 1 := by nlinarith
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_quad_geom hr2_0 hr2_1).mul_left (C ^ 2))
  have hsq : (u n) ^ 2 ≤ C ^ 2 * ((n : ℝ) + 1) ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg (u n)) (hu n) 2
    rw [sq_abs, mul_pow] at h1
    exact h1
  calc
    (u n) ^ 2 * (r ^ 2) ^ n ≤ (C ^ 2 * ((n : ℝ) + 1) ^ 2) * (r ^ 2) ^ n :=
      mul_le_mul_of_nonneg_right hsq (pow_nonneg hr2_0 n)
    _ = C ^ 2 * (((n : ℝ) + 1) ^ 2 * (r ^ 2) ^ n) := by ring

lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α] {E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_cons_self a s)
    have h2 : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    simp_rw [Finset.sum_cons]
    exact h1.add h2

lemma intervalIntegrable_sum_finset {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons c s hc ih =>
    have h1 : IntervalIntegrable (f c) volume a b := hf c (Finset.mem_cons_self c s)
    have h2 : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b :=
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    simp_rw [Finset.sum_cons]
    exact h1.add h2

lemma intervalIntegral_sum_finset {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons c s hc ih =>
    have h1 : IntervalIntegrable (f c) volume a b := hf c (Finset.mem_cons_self c s)
    have h2 : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b :=
      intervalIntegrable_sum_finset s f a b fun i hi => hf i (Finset.mem_cons_of_mem hi)
    simp_rw [Finset.sum_cons]
    rw [intervalIntegral.integral_add h1 h2, ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

lemma ortho_exp (m n : ℕ) :
    ∫ θ in (-(Real.pi))..Real.pi,
      Complex.exp (((m : ℤ) - (n : ℤ) : ℤ) * (θ : ℂ) * Complex.I) =
      if m = n then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hmn
  · subst hmn
    simp [two_mul]
  · have hne_int : (m : ℤ) - (n : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
    have hne : (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hne_int) Complex.I_ne_zero
    have hrew : ∀ θ : ℝ,
        Complex.exp (((m : ℤ) - (n : ℤ) : ℤ) * (θ : ℂ) * Complex.I) =
        Complex.exp (((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ)) := fun θ => by
      congr 1; ring
    simp_rw [hrew]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ : ℝ => Complex.exp (((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ)) /
        ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I))
      (f' := fun θ : ℝ => Complex.exp (((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ)))
      (a := -(Real.pi)) (b := Real.pi)
      (fun θ _ => by
        have h1 : HasDerivAt (fun t : ℝ => ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I) * (t : ℂ))
            ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I) θ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul
            ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I)
        have h2 := (h1.cexp).div_const ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I)
        rw [mul_div_cancel_right₀ _ hne] at h2
        exact h2)
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)
    rw [hftc]
    have hper : Complex.exp (((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I) * (Real.pi : ℂ)) =
        Complex.exp (((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I) * ((-(Real.pi) : ℝ) : ℂ)) := by
      have hdiff : ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I) * (Real.pi : ℂ) =
          ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I) * ((-(Real.pi) : ℝ) : ℂ) +
            (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

lemma finite_parseval (u : ℕ → ℝ) (r : ℝ) (M : ℕ) :
    (1 / (2 * Real.pi)) * ∫ θ in (-(Real.pi))..Real.pi,
      ‖∑ n ∈ Finset.range M, (u n : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n‖ ^ 2 =
      ∑ n ∈ Finset.range M, (u n) ^ 2 * r ^ (2 * n) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hrew : ∀ θ : ℝ,
      (‖∑ n ∈ Finset.range M, (u n : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n‖ ^ 2 : ℂ) =
      ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
        ((u m * u n * r ^ (m + n) : ℝ) : ℂ) *
          Complex.exp (((m : ℤ) - (n : ℤ) : ℤ) * (θ : ℂ) * Complex.I) := by
    intro θ
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, Complex.conj_ofReal, map_pow, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hpow1 : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m =
        (r : ℂ) ^ m * Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; ring
    have hpow2 : ((r : ℂ) * Complex.exp ((θ : ℂ) * -Complex.I)) ^ n =
        (r : ℂ) ^ n * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; ring
    rw [hpow1, hpow2]
    have hexp : Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) *
        Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) =
        Complex.exp (((m : ℤ) - (n : ℤ) : ℤ) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp]; push_cast [pow_add]; ring
  have hintC :
      ∫ θ in (-(Real.pi))..Real.pi,
        (‖∑ n ∈ Finset.range M, (u n : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n‖ ^ 2 : ℂ) =
      (2 * Real.pi : ℂ) * ∑ n ∈ Finset.range M, ((u n) ^ 2 * r ^ (2 * n) : ℂ) := by
    simp_rw [hrew]
    rw [intervalIntegral_sum_finset]
    · have hinner : ∀ m ∈ Finset.range M,
          ∫ θ in (-(Real.pi))..Real.pi,
            (∑ n ∈ Finset.range M,
              ((u m * u n * r ^ (m + n) : ℝ) : ℂ) *
                Complex.exp (((m : ℤ) - (n : ℤ) : ℤ) * (θ : ℂ) * Complex.I)) =
          (2 * Real.pi : ℂ) * ((u m) ^ 2 * r ^ (2 * m) : ℂ) := by
        intro m hm
        rw [intervalIntegral_sum_finset]
        · have hterm : ∀ n ∈ Finset.range M,
              ∫ θ in (-(Real.pi))..Real.pi,
                ((u m * u n * r ^ (m + n) : ℝ) : ℂ) *
                  Complex.exp (((m : ℤ) - (n : ℤ) : ℤ) * (θ : ℂ) * Complex.I) =
              if m = n then (2 * Real.pi : ℂ) * ((u m) ^ 2 * r ^ (2 * m) : ℂ) else 0 := by
            intro n _
            rw [intervalIntegral.integral_const_mul, ortho_exp]
            split_ifs with hmn
            · subst hmn; push_cast; rw [sq, two_mul]; ring
            · simp
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq (Finset.range M) m]
          simp [hm]
        · intro n _
          exact (continuous_const.mul (Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    · intro m _
      exact (continuous_sum_finset _ _ fun n _ => continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _
  have hreal :
      ((∫ θ in (-(Real.pi))..Real.pi,
        ‖∑ n ∈ Finset.range M, (u n : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n‖ ^ 2 : ℝ) : ℂ) =
      ((2 * Real.pi * ∑ n ∈ Finset.range M, (u n) ^ 2 * r ^ (2 * n) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hcast_rhs : ((2 * Real.pi * ∑ n ∈ Finset.range M, (u n) ^ 2 * r ^ (2 * n) : ℝ) : ℂ) =
        (2 * Real.pi : ℂ) * ∑ n ∈ Finset.range M, ((u n) ^ 2 * r ^ (2 * n) : ℂ) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_pow]
    rw [hcast_rhs]
    simpa only [Complex.ofReal_pow] using hintC
  have hreal' := Complex.ofReal_injective hreal
  rw [hreal']
  field_simp [hpi.ne']

lemma tsum_parseval (u : ℕ → ℝ) {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu : ∀ n : ℕ, |u n| ≤ C * ((n : ℝ) + 1)) :
    (1 / (2 * Real.pi)) * ∫ θ in (-(Real.pi))..Real.pi,
      ‖∑' n : ℕ, (u n : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n‖ ^ 2 =
      ∑' n : ℕ, (u n) ^ 2 * r ^ (2 * n) := by
  let S : ℝ → ℂ := fun θ =>
    ∑' n : ℕ, (u n : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n
  let Sp : ℕ → ℝ → ℂ := fun M θ =>
    ∑ n ∈ Finset.range M, (u n : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n
  have hsum_abs : Summable (fun n : ℕ => |u n| * r ^ n) := summable_of_linear_bound hr0 hr1 hu
  have hnorm_term : ∀ n : ℕ, ∀ θ : ℝ,
      ‖(u n : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n‖ = |u n| * r ^ n := by
    intro n θ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsumC : ∀ θ : ℝ, Summable (fun n : ℕ => (u n : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n) := by
    intro θ
    exact Summable.of_norm (by simpa only [hnorm_term] using hsum_abs)
  have hcontS : Continuous S := by
    refine continuous_tsum (fun n => continuous_const.mul
      ((continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))).pow n)) hsum_abs fun n θ => ?_
    rw [hnorm_term]
  have hB : ∀ M : ℕ, ∀ θ : ℝ, ‖Sp M θ‖ ≤ ∑' n : ℕ, |u n| * r ^ n := by
    intro M θ
    calc
      ‖Sp M θ‖ ≤ ∑ n ∈ Finset.range M, ‖(u n : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n‖ :=
        norm_sum_le _ _
      _ = ∑ n ∈ Finset.range M, |u n| * r ^ n := Finset.sum_congr rfl fun n _ => hnorm_term n θ
      _ ≤ ∑' n : ℕ, |u n| * r ^ n := hsum_abs.sum_le_tsum _ (fun n _ => by positivity)
  have hBS : ∀ θ : ℝ, ‖S θ‖ ≤ ∑' n : ℕ, |u n| * r ^ n := by
    intro θ
    calc
      ‖S θ‖ ≤ ∑' n : ℕ, ‖(u n : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n‖ :=
        norm_tsum_le_tsum_norm (by simpa only [hnorm_term] using hsum_abs)
      _ = ∑' n : ℕ, |u n| * r ^ n := tsum_congr fun n => hnorm_term n θ
  let Bsum : ℝ := ∑' n : ℕ, |u n| * r ^ n
  have hBsum0 : 0 ≤ Bsum := tsum_nonneg fun n => by positivity
  have htend_rhs : Filter.Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, (u n) ^ 2 * r ^ (2 * n))
      Filter.atTop (nhds (∑' n : ℕ, (u n) ^ 2 * r ^ (2 * n))) := by
    have hsq : Summable (fun n : ℕ => (u n) ^ 2 * r ^ (2 * n)) := by
      have := summable_sq_of_linear_bound hr0 hr1 hu
      exact this.congr fun n => by rw [← pow_mul]
    exact hsq.hasSum.tendsto_sum_nat
  have htend_lhs : Filter.Tendsto
      (fun M : ℕ => (1 / (2 * Real.pi)) * ∫ θ in (-(Real.pi))..Real.pi, ‖Sp M θ‖ ^ 2)
      Filter.atTop (nhds ((1 / (2 * Real.pi)) * ∫ θ in (-(Real.pi))..Real.pi, ‖S θ‖ ^ 2)) := by
    have htail : Filter.Tendsto
        (fun M : ℕ => (∑' n : ℕ, |u n| * r ^ n) - ∑ n ∈ Finset.range M, |u n| * r ^ n)
        Filter.atTop (nhds 0) := by
      have h1 := hsum_abs.hasSum.tendsto_sum_nat
      simpa using (tendsto_const_nhds (x := ∑' n : ℕ, |u n| * r ^ n)).sub h1
    rw [Metric.tendsto_atTop] at htail ⊢
    intro ε hε
    have hscale : 0 < 2 * Bsum + 1 := by linarith
    obtain ⟨M0, hM0⟩ := htail (ε / (2 * Bsum + 1)) (div_pos hε hscale)
    refine ⟨M0, fun M hM => ?_⟩
    have hdiff_pt : ∀ θ : ℝ, |‖Sp M θ‖ ^ 2 - ‖S θ‖ ^ 2| ≤
        (2 * Bsum) * ((∑' n : ℕ, |u n| * r ^ n) - ∑ n ∈ Finset.range M, |u n| * r ^ n) := by
      intro θ
      have hsub_eq : S θ - Sp M θ =
          ∑' k : ℕ, (u (k + M) : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (k + M) := by
        have h1 := (hsumC θ).sum_add_tsum_nat_add M
        exact (eq_sub_of_add_eq' h1).symm
      have hsub_norm : ‖Sp M θ - S θ‖ ≤
          (∑' n : ℕ, |u n| * r ^ n) - ∑ n ∈ Finset.range M, |u n| * r ^ n := by
        rw [norm_sub_rev, hsub_eq]
        have hshift : Summable (fun k : ℕ => |u (k + M)| * r ^ (k + M)) :=
          hsum_abs.comp_injective (add_left_injective M)
        have h1 : ‖∑' k : ℕ, (u (k + M) : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (k + M)‖ ≤
            ∑' k : ℕ, |u (k + M)| * r ^ (k + M) := by
          calc
            _ ≤ ∑' k : ℕ, ‖(u (k + M) : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (k + M)‖ :=
              norm_tsum_le_tsum_norm (by simpa only [hnorm_term] using hshift)
            _ = ∑' k : ℕ, |u (k + M)| * r ^ (k + M) := tsum_congr fun k => hnorm_term (k + M) θ
        have h2 := hsum_abs.sum_add_tsum_nat_add M
        linarith
      have hsum_norm : ‖Sp M θ‖ + ‖S θ‖ ≤ 2 * Bsum := by linarith [hB M θ, hBS θ]
      have hfac : |‖Sp M θ‖ ^ 2 - ‖S θ‖ ^ 2| = |‖Sp M θ‖ - ‖S θ‖| * (‖Sp M θ‖ + ‖S θ‖) := by
        rw [show ‖Sp M θ‖ ^ 2 - ‖S θ‖ ^ 2 = (‖Sp M θ‖ - ‖S θ‖) * (‖Sp M θ‖ + ‖S θ‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      rw [hfac]
      have htri : |‖Sp M θ‖ - ‖S θ‖| ≤ ‖Sp M θ - S θ‖ := abs_norm_sub_norm_le _ _
      calc
        |‖Sp M θ‖ - ‖S θ‖| * (‖Sp M θ‖ + ‖S θ‖)
          ≤ ‖Sp M θ - S θ‖ * (2 * Bsum) := mul_le_mul htri hsum_norm (by positivity) (norm_nonneg _)
        _ ≤ ((∑' n : ℕ, |u n| * r ^ n) - ∑ n ∈ Finset.range M, |u n| * r ^ n) * (2 * Bsum) :=
          mul_le_mul_of_nonneg_right hsub_norm (by positivity)
        _ = (2 * Bsum) * ((∑' n : ℕ, |u n| * r ^ n) - ∑ n ∈ Finset.range M, |u n| * r ^ n) := by ring
    have hcontM : Continuous (fun θ : ℝ => ‖Sp M θ‖ ^ 2) :=
      ((continuous_sum_finset _ _ fun n _ => continuous_const.mul
        ((continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))).pow n)).norm).pow 2
    have hcontS2 : Continuous (fun θ : ℝ => ‖S θ‖ ^ 2) := (hcontS.norm).pow 2
    have hle_pi : -(Real.pi) ≤ Real.pi := by linarith [Real.pi_pos]
    have hint_diff :
        |∫ θ in (-(Real.pi))..Real.pi, (‖Sp M θ‖ ^ 2 - ‖S θ‖ ^ 2)| ≤
        (2 * Bsum) * ((∑' n : ℕ, |u n| * r ^ n) - ∑ n ∈ Finset.range M, |u n| * r ^ n) *
          (2 * Real.pi) := by
      have h1 : |∫ θ in (-(Real.pi))..Real.pi, (‖Sp M θ‖ ^ 2 - ‖S θ‖ ^ 2)| ≤
          ∫ θ in (-(Real.pi))..Real.pi, |‖Sp M θ‖ ^ 2 - ‖S θ‖ ^ 2| :=
        intervalIntegral.abs_integral_le_integral_abs (μ := volume) hle_pi
      have h2 : ∫ θ in (-(Real.pi))..Real.pi, |‖Sp M θ‖ ^ 2 - ‖S θ‖ ^ 2| ≤
          ∫ _θ in (-(Real.pi))..Real.pi,
            (2 * Bsum) * ((∑' n : ℕ, |u n| * r ^ n) - ∑ n ∈ Finset.range M, |u n| * r ^ n) :=
        intervalIntegral.integral_mono_on (μ := volume) hle_pi
          ((hcontM.sub hcontS2).abs.intervalIntegrable _ _)
          intervalIntegrable_const (fun θ _ => hdiff_pt θ)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      have hlen : Real.pi - -(Real.pi) = 2 * Real.pi := by ring
      rw [hlen, mul_comm (2 * Real.pi)] at h2
      linarith
    rw [intervalIntegral.integral_sub (hcontM.intervalIntegrable _ _) (hcontS2.intervalIntegrable _ _)]
      at hint_diff
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity
    have htail_lt := hM0 M hM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      have := hsum_abs.sum_le_tsum (Finset.range M) (fun n _ => by positivity); linarith)] at htail_lt
    calc
      (1 / (2 * Real.pi)) * |(∫ θ in (-(Real.pi))..Real.pi, ‖Sp M θ‖ ^ 2) -
          (∫ θ in (-(Real.pi))..Real.pi, ‖S θ‖ ^ 2)|
        ≤ (1 / (2 * Real.pi)) *
            ((2 * Bsum) * ((∑' n : ℕ, |u n| * r ^ n) - ∑ n ∈ Finset.range M, |u n| * r ^ n) *
              (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint_diff (by positivity)
      _ = (2 * Bsum) * ((∑' n : ℕ, |u n| * r ^ n) - ∑ n ∈ Finset.range M, |u n| * r ^ n) := by
          field_simp [hpi_ne]
      _ ≤ (2 * Bsum + 1) * ((∑' n : ℕ, |u n| * r ^ n) - ∑ n ∈ Finset.range M, |u n| * r ^ n) := by
          have hnn : 0 ≤ (∑' n : ℕ, |u n| * r ^ n) - ∑ n ∈ Finset.range M, |u n| * r ^ n := by
            have := hsum_abs.sum_le_tsum (Finset.range M) (fun n _ => by positivity); linarith
          nlinarith
      _ < (2 * Bsum + 1) * (ε / (2 * Bsum + 1)) :=
          mul_lt_mul_of_pos_left htail_lt hscale
      _ = ε := mul_div_cancel₀ ε hscale.ne'
  have hEq : (fun M : ℕ => (1 / (2 * Real.pi)) * ∫ θ in (-(Real.pi))..Real.pi, ‖Sp M θ‖ ^ 2) =
      (fun M : ℕ => ∑ n ∈ Finset.range M, (u n) ^ 2 * r ^ (2 * n)) := by
    funext M; exact finite_parseval u r M
  rw [hEq] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-! ### Part 3: Cauchy-Schwarz on [-π, π] and L1 bound for 1 / (1 - r e^{iθ}) -/

lemma circle_L1_le_L2 {g : ℝ → ℂ} (hg : Continuous g) :
    ((1 / (2 * Real.pi)) * ∫ θ in (-(Real.pi))..Real.pi, ‖g θ‖) ^ 2 ≤
      (1 / (2 * Real.pi)) * ∫ θ in (-(Real.pi))..Real.pi, ‖g θ‖ ^ 2 := by
  let m : ℝ := (1 / (2 * Real.pi)) * ∫ θ in (-(Real.pi))..Real.pi, ‖g θ‖
  have hle_pi : -(Real.pi) ≤ Real.pi := by linarith [Real.pi_pos]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnn : 0 ≤ ∫ θ in (-(Real.pi))..Real.pi, (‖g θ‖ - m) ^ 2 :=
    intervalIntegral.integral_nonneg hle_pi fun θ _ => sq_nonneg _
  have hcont1 : Continuous (fun θ : ℝ => ‖g θ‖) := hg.norm
  have hcont2 : Continuous (fun θ : ℝ => ‖g θ‖ ^ 2) := hcont1.pow 2
  have hexp : ∀ θ : ℝ, (‖g θ‖ - m) ^ 2 = ‖g θ‖ ^ 2 - (2 * m) * ‖g θ‖ + m ^ 2 := fun θ => by ring
  simp_rw [hexp] at hnn
  have hi2 : IntervalIntegrable (fun θ : ℝ => ‖g θ‖ ^ 2) volume (-(Real.pi)) Real.pi :=
    hcont2.intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun θ : ℝ => (2 * m) * ‖g θ‖) volume (-(Real.pi)) Real.pi :=
    (continuous_const.mul hcont1).intervalIntegrable _ _
  have hi_sub : IntervalIntegrable (fun θ : ℝ => ‖g θ‖ ^ 2 - (2 * m) * ‖g θ‖) volume (-(Real.pi)) Real.pi :=
    hi2.sub hi1
  rw [intervalIntegral.integral_add hi_sub intervalIntegrable_const,
    intervalIntegral.integral_sub hi2 hi1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
  have hlen : Real.pi - -(Real.pi) = 2 * Real.pi := by ring
  rw [hlen] at hnn
  have hint_m : ∫ θ in (-(Real.pi))..Real.pi, ‖g θ‖ = 2 * Real.pi * m := by
    dsimp [m]; field_simp [hpi.ne']
  rw [hint_m] at hnn
  have h1 : 2 * Real.pi * m ^ 2 ≤ ∫ θ in (-(Real.pi))..Real.pi, ‖g θ‖ ^ 2 := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (2 * Real.pi))
  have h3 : (1 / (2 * Real.pi)) * (2 * Real.pi * m ^ 2) = m ^ 2 := by field_simp [hpi.ne']
  linarith

lemma norm_one_sub_r_exp_ge_sub {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) :
    1 - r ≤ ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
  have h1 := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    Complex.norm_exp_ofReal_mul_I, mul_one] at h1
  exact h1

lemma norm_one_sub_r_exp_ge_sin {r : ℝ} (hr : 1 / 2 ≤ r) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    θ / Real.pi ≤ ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
  have hsq : ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * (Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.sub_im, Complex.one_im, Complex.mul_im, zero_mul, sub_zero, add_zero, zero_sub]
    have hcos : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hsin_lb : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have h1 := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
    linarith [show 2 / Real.pi * (θ / 2) = θ / Real.pi by ring]
  have hsin_nn : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hth_nn : 0 ≤ θ / Real.pi := div_nonneg hθ0 Real.pi_pos.le
  have hsq_le : (θ / Real.pi) ^ 2 ≤ ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 := by
    rw [hsq]
    have h1 : (θ / Real.pi) ^ 2 ≤ (Real.sin (θ / 2)) ^ 2 := pow_le_pow_left₀ hth_nn hsin_lb 2
    have h2 : (Real.sin (θ / 2)) ^ 2 ≤ 4 * r * (Real.sin (θ / 2)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (1 - r)]
  nlinarith [norm_nonneg ((1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))]

lemma inv_one_sub_r_exp_L1_le {r : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r < 1) :
    (1 / (2 * Real.pi)) * ∫ θ in (-(Real.pi))..Real.pi,
      ‖((1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹‖ ≤
      1 + Real.log (Real.pi / (1 - r)) := by
  let δ : ℝ := 1 - r
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ_le_half : δ ≤ 1 / 2 := by dsimp [δ]; linarith
  have hδ_lt_pi : δ < Real.pi := by linarith [Real.pi_gt_three]
  let h : ℝ → ℝ := fun θ => ‖((1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹‖
  have hne : ∀ θ : ℝ, (1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
    intro θ h0
    have := norm_one_sub_r_exp_ge_sub (by linarith : 0 ≤ r) θ
    rw [h0, norm_zero] at this
    linarith
  have hcont : Continuous h := by
    refine Continuous.norm ?_
    refine Continuous.inv₀ ?_ hne
    exact continuous_const.sub (continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
  have heven : ∀ θ : ℝ, h (-θ) = h θ := by
    intro θ
    have hconj : (1 : ℂ) - (r : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
        starRingEnd ℂ ((1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring_nf
    have hnorm : ‖(1 : ℂ) - (r : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)‖ =
        ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
      rw [hconj, Complex.norm_conj]
    dsimp [h]
    rw [norm_inv, norm_inv, hnorm]
  have hsym : ∫ θ in (-(Real.pi))..Real.pi, h θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, h θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hneg : ∫ θ in (-(Real.pi))..0, h θ = ∫ θ in (0 : ℝ)..Real.pi, h θ := by
      have := intervalIntegral.integral_comp_neg (f := h) (a := -(Real.pi)) (b := 0)
      simp only [neg_neg, neg_zero] at this
      rw [← this]
      exact intervalIntegral.integral_congr fun θ _ => (heven θ).symm
    linarith
  have hsplit : ∫ θ in (0 : ℝ)..Real.pi, h θ =
      (∫ θ in (0 : ℝ)..δ, h θ) + ∫ θ in δ..Real.pi, h θ :=
    (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)).symm
  have hpart1 : ∫ θ in (0 : ℝ)..δ, h θ ≤ 1 := by
    have hle := intervalIntegral.integral_mono_on (μ := volume) hδ0.le
      (hcont.intervalIntegrable _ _) intervalIntegrable_const (fun θ _ => by
        dsimp [h]; rw [norm_inv]
        exact inv_anti₀ hδ0 (norm_one_sub_r_exp_ge_sub (by linarith) θ))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_inv_cancel₀ hδ0.ne'] at hle
    exact hle
  have hpart2 : ∫ θ in δ..Real.pi, h θ ≤ Real.pi * Real.log (Real.pi / δ) := by
    have hcont_inv : ContinuousOn (fun θ : ℝ => Real.pi * θ⁻¹) (Set.Icc δ Real.pi) :=
      continuousOn_const.mul (continuousOn_inv₀.mono fun θ hθ => ne_of_gt (lt_of_lt_of_le hδ0 hθ.1))
    have hle := intervalIntegral.integral_mono_on (μ := volume) hδ_lt_pi.le
      (hcont.intervalIntegrable _ _)
      (hcont_inv.intervalIntegrable_of_Icc hδ_lt_pi.le) (fun θ hθ => by
        dsimp [h]; rw [norm_inv]
        have hpos : 0 < θ / Real.pi := div_pos (lt_of_lt_of_le hδ0 hθ.1) Real.pi_pos
        have h1 := inv_anti₀ hpos (norm_one_sub_r_exp_ge_sin hr (le_trans hδ0.le hθ.1) hθ.2)
        rw [inv_div, div_eq_mul_inv] at h1
        exact h1)
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hδ0 Real.pi_pos] at hle
    exact hle
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have h1 : (1 / (2 * Real.pi)) * ∫ θ in (-(Real.pi))..Real.pi, h θ ≤
      (1 / Real.pi) + Real.log (Real.pi / δ) := by
    rw [hsym, hsplit]
    have hsum : (∫ θ in (0 : ℝ)..δ, h θ) + ∫ θ in δ..Real.pi, h θ ≤
        1 + Real.pi * Real.log (Real.pi / δ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / Real.pi)
    have hrew1 : (1 / (2 * Real.pi)) * (2 * ((∫ θ in (0 : ℝ)..δ, h θ) + ∫ θ in δ..Real.pi, h θ)) =
        (1 / Real.pi) * ((∫ θ in (0 : ℝ)..δ, h θ) + ∫ θ in δ..Real.pi, h θ) := by
      field_simp [hpi0.ne']
    have hrew2 : (1 / Real.pi) * (1 + Real.pi * Real.log (Real.pi / δ)) =
        1 / Real.pi + Real.log (Real.pi / δ) := by field_simp [hpi0.ne']
    linarith
  have hpi1 : 1 / Real.pi ≤ 1 := by rw [div_le_one hpi0]; linarith [Real.pi_gt_three]
  linarith

/-! ### Part 4: Power-series identities, Abel density, and diagonal sum -/

def fAReal (A : Set ℕ) (r : ℝ) : ℝ := ∑' n : ℕ, aInd A n * r ^ n

lemma fAReal_nonneg (A : Set ℕ) {r : ℝ} (hr0 : 0 ≤ r) : 0 ≤ fAReal A r :=
  tsum_nonneg fun n => mul_nonneg (aInd_nonneg A n) (pow_nonneg hr0 n)

lemma fAReal_sq_eq (A : Set ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (fAReal A r) ^ 2 = ∑' n : ℕ, (rA A n : ℝ) * r ^ n := by
  have hs : Summable (fun n : ℕ => ‖aInd A n * r ^ n‖) := by
    have := summable_geometric_of_lt_one hr0 hr1
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) this
    rw [Real.norm_of_nonneg (mul_nonneg (aInd_nonneg A n) (pow_nonneg hr0 n))]
    exact mul_le_of_le_one_left (pow_nonneg hr0 n) (aInd_le_one A n)
  rw [sq, fAReal, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs]
  refine tsum_congr fun n => ?_
  rw [rA_eq_sum_antidiagonal, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsum : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [← hsum, pow_add]
  ring

lemma fAComplex_sq_eq (A : Set ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' n : ℕ, (aInd A n : ℂ) * z ^ n) ^ 2 = ∑' n : ℕ, (rA A n : ℂ) * z ^ n := by
  have hs : Summable (fun n : ℕ => ‖(aInd A n : ℂ) * z ^ n‖) := by
    have := summable_geometric_of_lt_one (norm_nonneg z) hz
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) this
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (aInd_nonneg A n), norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n) (aInd_le_one A n)
  rw [sq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs]
  refine tsum_congr fun n => ?_
  have hcast : (rA A n : ℂ) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, (aInd A x.1 : ℂ) * (aInd A x.2 : ℂ) := by
    have h := congrArg (fun t : ℝ => (t : ℂ)) (rA_eq_sum_antidiagonal A n)
    simpa only [Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_mul] using h
  rw [hcast, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsum : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [← hsum, pow_add]
  ring

lemma abel_density_tsum_le {e : ℕ → ℝ} {c q : ℝ} {N : ℕ}
    (he0 : ∀ n, 0 ≤ e n) (he1 : ∀ n, e n ≤ 1)
    (hc : 0 ≤ c) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hdens : ∀ n : ℕ, N ≤ n → 1 ≤ n → (∑ m ∈ Finset.Icc 1 n, e m) ≤ c * (n : ℝ)) :
    ∑' n : ℕ, e n * q ^ n ≤ c / (1 - q) + ((N : ℝ) ^ 2 + 1) := by
  have hsum : Summable (fun n : ℕ => e n * q ^ n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (he0 n) (pow_nonneg hq0 n))
      (fun n => mul_le_of_le_one_left (pow_nonneg hq0 n) (he1 n))
      (summable_geometric_of_lt_one hq0 hq1)
  have hsum_ng : Summable (fun n : ℕ => (n : ℝ) * q ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_of_nonneg hq0]; exact hq1)).summable
  have hpartial : ∀ M : ℕ, 1 ≤ M →
      ∑ n ∈ Finset.range (M + 1), e n * q ^ n ≤
        1 + (M : ℝ) * q ^ M + (N : ℝ) ^ 2 +
          c * (1 - q) * ∑ n ∈ Finset.range M, (n : ℝ) * q ^ n := by
    intro M hM
    let E : ℕ → ℝ := fun n => ∑ m ∈ Finset.Icc 1 n, e m
    have hE0 : E 0 = 0 := by simp [E]
    have hE_step : ∀ n : ℕ, 1 ≤ n → e n = E n - E (n - 1) := by
      intro n hn
      have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
      dsimp [E]; rw [hsplit, Finset.sum_insert hnot]; ring
    have hE_le : ∀ n : ℕ, E n ≤ (n : ℝ) := by
      intro n
      calc
        E n ≤ ∑ _m ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun m _ => he1 m
        _ = (n : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; simp
    have hsum_id : ∀ m : ℕ,
        ∑ n ∈ Finset.Icc 1 m, e n * q ^ n =
          E m * q ^ m + (1 - q) * ∑ n ∈ Finset.range m, E n * q ^ n := by
      intro m
      induction m with
      | zero => simp [E]
      | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hIcc, Finset.sum_insert hnot, ih, Finset.sum_range_succ,
          hE_step (k + 1) (by omega), Nat.add_sub_cancel, pow_succ]
        ring
    have hr0 : ∑ n ∈ Finset.range (M + 1), e n * q ^ n =
        e 0 + ∑ n ∈ Finset.Icc 1 M, e n * q ^ n := by
      have hU : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot : 0 ∉ Finset.Icc 1 M := by simp
      rw [hU, Finset.sum_insert hnot, pow_zero, mul_one]
    rw [hr0, hsum_id M]
    have hEM : E M * q ^ M ≤ (M : ℝ) * q ^ M :=
      mul_le_mul_of_nonneg_right (hE_le M) (pow_nonneg hq0 M)
    have htail_le : (1 - q) * ∑ n ∈ Finset.range M, E n * q ^ n ≤
        (N : ℝ) ^ 2 + c * (1 - q) * ∑ n ∈ Finset.range M, (n : ℝ) * q ^ n := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun n => n < N)]
      rw [mul_add]
      have hsmall : (1 - q) * ∑ n ∈ (Finset.range M).filter (fun n => n < N), E n * q ^ n ≤
          (N : ℝ) ^ 2 := by
        have h1 : ∑ n ∈ (Finset.range M).filter (fun n => n < N), E n * q ^ n ≤
            ∑ _n ∈ Finset.range N, (N : ℝ) := by
          have hsub : (Finset.range M).filter (fun n => n < N) ⊆ Finset.range N := fun n hn =>
            Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
          calc
            ∑ n ∈ (Finset.range M).filter (fun n => n < N), E n * q ^ n
              ≤ ∑ n ∈ (Finset.range M).filter (fun n => n < N), (N : ℝ) := by
                refine Finset.sum_le_sum fun n hn => ?_
                have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hn).2.le
                have hqle1 : q ^ n ≤ 1 := pow_le_one₀ hq0 hq1.le
                have hEnn : 0 ≤ E n := Finset.sum_nonneg fun m _ => he0 m
                calc
                  E n * q ^ n ≤ E n * 1 := mul_le_mul_of_nonneg_left hqle1 hEnn
                  _ = E n := mul_one _
                  _ ≤ (n : ℝ) := hE_le n
                  _ ≤ (N : ℝ) := hnN
            _ ≤ ∑ _n ∈ Finset.range N, (N : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg N)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
        have hnn : 0 ≤ ∑ n ∈ (Finset.range M).filter (fun n => n < N), E n * q ^ n :=
          Finset.sum_nonneg fun n _ => mul_nonneg (Finset.sum_nonneg fun _ _ => he0 _) (pow_nonneg hq0 _)
        have h1q : 1 - q ≤ 1 := by linarith
        nlinarith [sq (N : ℝ)]
      have hlarge : (1 - q) * ∑ n ∈ (Finset.range M).filter (fun n => ¬ n < N), E n * q ^ n ≤
          c * (1 - q) * ∑ n ∈ Finset.range M, (n : ℝ) * q ^ n := by
        have h1 : ∑ n ∈ (Finset.range M).filter (fun n => ¬ n < N), E n * q ^ n ≤
            ∑ n ∈ Finset.range M, c * (n : ℝ) * q ^ n := by
          calc
            ∑ n ∈ (Finset.range M).filter (fun n => ¬ n < N), E n * q ^ n
              ≤ ∑ n ∈ (Finset.range M).filter (fun n => ¬ n < N), c * (n : ℝ) * q ^ n := by
                refine Finset.sum_le_sum fun n hn => ?_
                have hgeN : N ≤ n := by have := (Finset.mem_filter.mp hn).2; omega
                by_cases hn0 : n = 0
                · subst hn0; simp [hE0]
                · exact mul_le_mul_of_nonneg_right (hdens n hgeN (by omega)) (pow_nonneg hq0 n)
            _ ≤ ∑ n ∈ Finset.range M, c * (n : ℝ) * q ^ n :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun n _ _ => by positivity)
        have hrew : ∑ n ∈ Finset.range M, c * (n : ℝ) * q ^ n =
            c * ∑ n ∈ Finset.range M, (n : ℝ) * q ^ n := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
        rw [hrew] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - q)
        linarith [show (1 - q) * (c * ∑ n ∈ Finset.range M, (n : ℝ) * q ^ n) =
          c * (1 - q) * ∑ n ∈ Finset.range M, (n : ℝ) * q ^ n by ring]
      linarith
    linarith [he1 0]
  have htsum_ng : ∑' n : ℕ, (n : ℝ) * q ^ n = q / (1 - q) ^ 2 := by
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_of_nonneg hq0]; exact hq1)
    exact h1.tsum_eq
  have ht1 : Filter.Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (M + 1), e n * q ^ n)
      Filter.atTop (nhds (∑' n : ℕ, e n * q ^ n)) :=
    (hsum.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  have ht2 : Filter.Tendsto
      (fun M : ℕ => 1 + (M : ℝ) * q ^ M + (N : ℝ) ^ 2 +
        c * (1 - q) * ∑ n ∈ Finset.range M, (n : ℝ) * q ^ n)
      Filter.atTop
      (nhds (1 + 0 + (N : ℝ) ^ 2 + c * (1 - q) * (q / (1 - q) ^ 2))) := by
    have hzero : Filter.Tendsto (fun M : ℕ => (M : ℝ) * q ^ M) Filter.atTop (nhds 0) :=
      hsum_ng.tendsto_atTop_zero
    have hng := hsum_ng.hasSum.tendsto_sum_nat
    rw [htsum_ng] at hng
    exact (((tendsto_const_nhds.add hzero).add tendsto_const_nhds).add (hng.const_mul (c * (1 - q))))
  have hlim : ∑' n : ℕ, e n * q ^ n ≤ 1 + 0 + (N : ℝ) ^ 2 + c * (1 - q) * (q / (1 - q) ^ 2) :=
    le_of_tendsto_of_tendsto ht1 ht2 (Filter.eventually_atTop.mpr ⟨1, hpartial⟩)
  have h1q : 0 < 1 - q := by linarith
  have hsimp : c * (1 - q) * (q / (1 - q) ^ 2) ≤ c / (1 - q) := by
    have heq : c * (1 - q) * (q / (1 - q) ^ 2) = c * q / (1 - q) := by field_simp [h1q.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right (by nlinarith) h1q.le
  linarith

lemma diagInd_tsum_le (A : Set ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' n : ℕ, (diagInd A n : ℝ) * q ^ n ≤ fAReal A q := by
  have hsum_d : Summable (fun n : ℕ => (diagInd A n : ℝ) * q ^ n) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (summable_geometric_of_lt_one hq0 hq1)
    have hle1 : (diagInd A n : ℝ) ≤ 1 := by unfold diagInd; split_ifs <;> norm_num
    exact mul_le_of_le_one_left (pow_nonneg hq0 n) hle1
  have hsum_a : Summable (fun n : ℕ => aInd A n * q ^ n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (aInd_nonneg A n) (pow_nonneg hq0 n))
      (fun n => mul_le_of_le_one_left (pow_nonneg hq0 n) (aInd_le_one A n))
      (summable_geometric_of_lt_one hq0 hq1)
  have hpart : ∀ M : ℕ, ∑ n ∈ Finset.range (2 * M), (diagInd A n : ℝ) * q ^ n ≤ fAReal A q := by
    intro M
    have hsub : ∑ n ∈ Finset.range (2 * M), (diagInd A n : ℝ) * q ^ n =
        ∑ k ∈ Finset.range M, aInd A k * q ^ (2 * k) := by
      have hfil : ∑ n ∈ Finset.range (2 * M), (diagInd A n : ℝ) * q ^ n =
          ∑ n ∈ (Finset.range (2 * M)).filter Even, (diagInd A n : ℝ) * q ^ n := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs with he
        · rfl
        · unfold diagInd; simp [he]
      rw [hfil]
      refine Finset.sum_bij (fun n _ => n / 2) ?_ ?_ ?_ ?_
      · intro n hn
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
        exact Finset.mem_range.mpr (by omega)
      · intro n1 hn1 n2 hn2 heq
        rcases (Finset.mem_filter.mp hn1).2 with ⟨k1, hk1⟩
        rcases (Finset.mem_filter.mp hn2).2 with ⟨k2, hk2⟩
        omega
      · intro k hk
        have hlt := Finset.mem_range.mp hk
        exact ⟨2 * k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨k, by omega⟩⟩, by omega⟩
      · intro n hn
        have he := (Finset.mem_filter.mp hn).2
        rcases he with ⟨k, hk⟩
        have hdiv : n / 2 = k := by omega
        have h2k : 2 * (n / 2) = n := by omega
        rw [h2k]
        unfold diagInd aInd
        simp [show Even n from ⟨k, hk⟩]
    rw [hsub]
    calc
      ∑ k ∈ Finset.range M, aInd A k * q ^ (2 * k)
        ≤ ∑ k ∈ Finset.range M, aInd A k * q ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1.le (by omega))
            (aInd_nonneg A k)
      _ ≤ fAReal A q := hsum_a.sum_le_tsum (Finset.range M)
          (fun k _ => mul_nonneg (aInd_nonneg A k) (pow_nonneg hq0 k))
  have h2m : Filter.Tendsto (fun M : ℕ => 2 * M) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have ht : Filter.Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (2 * M), (diagInd A n : ℝ) * q ^ n)
      Filter.atTop (nhds (∑' n : ℕ, (diagInd A n : ℝ) * q ^ n)) :=
    (hsum_d.hasSum.tendsto_sum_nat).comp h2m
  exact le_of_tendsto ht (Filter.Eventually.of_forall hpart)

/-! ### Part 5: Unified contradiction theorem -/

lemma master_contradiction (A : Set ℕ) (c α β c₀ M_diag : ℝ) (B_r K N : ℕ)
    (hc0 : 0 ≤ c) (hα : 0 < α) (hβ : 0 < β) (hc_lt : c < α / β) (hMd : 0 ≤ M_diag)
    (hBr : ∀ n : ℕ, K ≤ n → rA A n ≤ B_r)
    (hpt : ∀ n : ℕ, K ≤ n →
      ((rA A n : ℝ) - c₀) ^ 2 - (rA A n : ℝ) ≤
        -α + β * (if rA A n = 0 then (1 : ℝ) else 0) + M_diag * (diagInd A n : ℝ))
    (hdens : ∀ n : ℕ, N ≤ n → 1 ≤ n →
      (((Finset.Icc 1 n).filter (fun m : ℕ => rA A m = 0)).card : ℝ) ≤ c * (n : ℝ)) :
    False := by
  have hgap : 0 < α - β * c := by
    have := (lt_div_iff₀ hβ).mp hc_lt
    linarith
  have hdens' : ∀ n : ℕ, N ≤ n → 1 ≤ n →
      (∑ m ∈ Finset.Icc 1 n, (if rA A m = 0 then (1 : ℝ) else 0)) ≤ c * (n : ℝ) := by
    intro n hN h1
    have hrew : ∑ m ∈ Finset.Icc 1 n, (if rA A m = 0 then (1 : ℝ) else 0) =
        (((Finset.Icc 1 n).filter (fun m : ℕ => rA A m = 0)).card : ℝ) := by
      rw [Finset.sum_boole]
    rw [hrew]; exact hdens n hN h1
  let C_head : ℝ := ∑ n ∈ Finset.range K, (((rA A n : ℝ) - c₀) ^ 2 + α)
  let C_fhead : ℝ := ∑ n ∈ Finset.range K, (rA A n : ℝ)
  have hChead_nn : 0 ≤ C_head := Finset.sum_nonneg fun n _ => by positivity
  have hCfhead_nn : 0 ≤ C_fhead := Finset.sum_nonneg fun n _ => Nat.cast_nonneg _
  have hmain_r : ∀ r : ℝ, 1 / 2 ≤ r → r < 1 →
      let q := r ^ 2
      (α - β * c) / (1 - q) ≤
        C_head + β * ((N : ℝ) ^ 2 + 1) +
          (M_diag + 2 * |c₀| * (1 + Real.log (Real.pi / (1 - r)))) * fAReal A q := by
    intro r hr hr1 q
    have hr0 : 0 ≤ r := by linarith
    have hq0 : 0 ≤ q := sq_nonneg r
    have hq1 : q < 1 := by dsimp [q]; nlinarith
    have h1q : 0 < 1 - q := by linarith
    let u : ℕ → ℝ := fun n => (rA A n : ℝ) - c₀
    have hu_bd : ∀ n : ℕ, |u n| ≤ (1 + |c₀|) * ((n : ℝ) + 1) := by
      intro n
      have h1 : (rA A n : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast rA_le_succ A n
      have h2 : |u n| ≤ (rA A n : ℝ) + |c₀| := by
        dsimp [u]
        calc
          |(rA A n : ℝ) - c₀| ≤ |(rA A n : ℝ)| + |c₀| := abs_sub _ _
          _ = (rA A n : ℝ) + |c₀| := by rw [abs_of_nonneg (Nat.cast_nonneg _)]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [abs_nonneg c₀]
    let z : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hz_norm : ∀ θ : ℝ, ‖z θ‖ = r := fun θ => by
      dsimp [z]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz_lt1 : ∀ θ : ℝ, ‖z θ‖ < 1 := fun θ => by rw [hz_norm]; exact hr1
    let g : ℝ → ℂ := fun θ => ∑' n : ℕ, (u n : ℂ) * (z θ) ^ n
    let fz : ℝ → ℂ := fun θ => ∑' n : ℕ, (aInd A n : ℂ) * (z θ) ^ n
    have hg_eq : ∀ θ : ℝ, g θ = (fz θ) ^ 2 - (c₀ : ℂ) * ((1 : ℂ) - z θ)⁻¹ := by
      intro θ
      have hsum_r : Summable (fun n : ℕ => (rA A n : ℂ) * (z θ) ^ n) := by
        refine Summable.of_norm ?_
        have := summable_linear_geom hr0 hr1
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) this
        rw [norm_mul, Complex.norm_natCast, norm_pow, hz_norm]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast rA_le_succ A n) (pow_nonneg hr0 n)
      have hsum_c : Summable (fun n : ℕ => (c₀ : ℂ) * (z θ) ^ n) :=
        (summable_geometric_of_norm_lt_one (hz_lt1 θ)).mul_left (c₀ : ℂ)
      have hsub : g θ = (∑' n : ℕ, (rA A n : ℂ) * (z θ) ^ n) - ∑' n : ℕ, (c₀ : ℂ) * (z θ) ^ n := by
        dsimp [g, u]
        rw [← hsum_r.tsum_sub hsum_c]
        refine tsum_congr fun n => by push_cast; ring
      rw [hsub, fAComplex_sq_eq A (hz_lt1 θ), tsum_mul_left,
        tsum_geometric_of_norm_lt_one (hz_lt1 θ)]
    have hg_cont : Continuous g := by
      refine continuous_tsum (fun n => continuous_const.mul
        ((continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))).pow n))
        (summable_of_linear_bound hr0 hr1 hu_bd) fun n θ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hz_norm]
    have hf_cont : Continuous fz := by
      refine continuous_tsum (fun n => continuous_const.mul
        ((continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))).pow n))
        (summable_of_linear_bound hr0 hr1 (C := 1) fun n => by
          rw [abs_of_nonneg (aInd_nonneg A n)]; linarith [aInd_le_one A n, Nat.cast_nonneg (α := ℝ) n])
        fun n θ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hz_norm]
    have hL2_g : (1 / (2 * Real.pi)) * ∫ θ in (-(Real.pi))..Real.pi, ‖g θ‖ ^ 2 =
        ∑' n : ℕ, (u n) ^ 2 * q ^ n := by
      have h := tsum_parseval u hr0 hr1 hu_bd
      simpa only [g, z, q, pow_mul] using h
    have hL2_f : (1 / (2 * Real.pi)) * ∫ θ in (-(Real.pi))..Real.pi, ‖fz θ‖ ^ 2 =
        fAReal A q := by
      have h := tsum_parseval (aInd A) hr0 hr1 (C := 1) fun n => by
        rw [abs_of_nonneg (aInd_nonneg A n)]
        linarith [aInd_le_one A n, Nat.cast_nonneg (α := ℝ) n]
      have hrew : (∑' n : ℕ, (aInd A n) ^ 2 * r ^ (2 * n)) = fAReal A q := by
        unfold fAReal; refine tsum_congr fun n => by rw [aInd_sq, pow_mul]
      simpa only [fz, z, hrew] using h
    let L1c : ℝ := |c₀| * (1 + Real.log (Real.pi / (1 - r)))
    have hL1_inv : (1 / (2 * Real.pi)) * ∫ θ in (-(Real.pi))..Real.pi,
        ‖(c₀ : ℂ) * ((1 : ℂ) - z θ)⁻¹‖ ≤ L1c := by
      have hrew : ∀ θ : ℝ, ‖(c₀ : ℂ) * ((1 : ℂ) - z θ)⁻¹‖ = |c₀| * ‖((1 : ℂ) - z θ)⁻¹‖ :=
        fun θ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simp_rw [hrew, intervalIntegral.integral_const_mul]
      have h1 := inv_one_sub_r_exp_L1_le hr hr1
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg c₀)
      linarith [show (1 / (2 * Real.pi)) * (|c₀| * ∫ θ in (-(Real.pi))..Real.pi, ‖((1 : ℂ) - z θ)⁻¹‖) =
        |c₀| * ((1 / (2 * Real.pi)) * ∫ θ in (-(Real.pi))..Real.pi, ‖((1 : ℂ) - z θ)⁻¹‖) by ring]
    have hL1_lb : fAReal A q - L1c ≤
        (1 / (2 * Real.pi)) * ∫ θ in (-(Real.pi))..Real.pi, ‖g θ‖ := by
      have hpt_tri : ∀ θ : ℝ, ‖fz θ‖ ^ 2 ≤ ‖g θ‖ + ‖(c₀ : ℂ) * ((1 : ℂ) - z θ)⁻¹‖ := by
        intro θ
        have h1 : (fz θ) ^ 2 = g θ + (c₀ : ℂ) * ((1 : ℂ) - z θ)⁻¹ := by rw [hg_eq θ]; ring
        calc
          ‖fz θ‖ ^ 2 = ‖(fz θ) ^ 2‖ := (norm_pow _ 2).symm
          _ = ‖g θ + (c₀ : ℂ) * ((1 : ℂ) - z θ)⁻¹‖ := by rw [h1]
          _ ≤ ‖g θ‖ + ‖(c₀ : ℂ) * ((1 : ℂ) - z θ)⁻¹‖ := norm_add_le _ _
      have hne_z : ∀ θ : ℝ, (1 : ℂ) - z θ ≠ 0 := by
        intro θ h0
        have := norm_one_sub_r_exp_ge_sub hr0 θ
        rw [show (1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = 0 from h0, norm_zero] at this
        linarith
      have hcont_c : Continuous (fun θ : ℝ => ‖(c₀ : ℂ) * ((1 : ℂ) - z θ)⁻¹‖) :=
        (continuous_const.mul ((continuous_const.sub
          (continuous_const.mul (Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const)))).inv₀ hne_z)).norm
      have hint : ∫ θ in (-(Real.pi))..Real.pi, ‖fz θ‖ ^ 2 ≤
          ∫ θ in (-(Real.pi))..Real.pi, (‖g θ‖ + ‖(c₀ : ℂ) * ((1 : ℂ) - z θ)⁻¹‖) :=
        intervalIntegral.integral_mono_on (μ := volume)
          (by linarith [Real.pi_pos] : -(Real.pi) ≤ Real.pi)
          ((hf_cont.norm.pow 2).intervalIntegrable _ _)
          ((hg_cont.norm.add hcont_c).intervalIntegrable _ _) (fun θ _ => hpt_tri θ)
      rw [intervalIntegral.integral_add (hg_cont.norm.intervalIntegrable _ _)
        (hcont_c.intervalIntegrable _ _)] at hint
      have hmul := mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ 1 / (2 * Real.pi))
      rw [mul_add, hL2_f] at hmul
      linarith
    have hCS := circle_L1_le_L2 hg_cont
    rw [hL2_g] at hCS
    have hlow : (fAReal A q) ^ 2 - 2 * L1c * fAReal A q ≤ ∑' n : ℕ, (u n) ^ 2 * q ^ n := by
      let m := (1 / (2 * Real.pi)) * ∫ θ in (-(Real.pi))..Real.pi, ‖g θ‖
      have hm0 : 0 ≤ m := mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ => norm_nonneg _)
      have hL1c0 : 0 ≤ L1c := by
        dsimp [L1c]
        have hlog0 : 0 ≤ Real.log (Real.pi / (1 - r)) :=
          Real.log_nonneg (by rw [one_le_div (by linarith)]; linarith [Real.pi_gt_three])
        positivity
      have hf0 : 0 ≤ fAReal A q := fAReal_nonneg A hq0
      by_cases hsign : L1c ≤ fAReal A q
      · have hsq1 : (fAReal A q - L1c) ^ 2 ≤ m ^ 2 :=
          pow_le_pow_left₀ (by linarith) hL1_lb 2
        have hsq2 : (fAReal A q) ^ 2 - 2 * L1c * fAReal A q ≤ (fAReal A q - L1c) ^ 2 := by
          nlinarith [sq_nonneg L1c]
        linarith
      · have hneg : (fAReal A q) ^ 2 - 2 * L1c * fAReal A q ≤ 0 := by nlinarith
        have h0 : 0 ≤ m ^ 2 := sq_nonneg m
        linarith
    -- Upper bound on ∑' ((rA n - c₀)^2 - rA n) * q^n
    have hsum_u2 : Summable (fun n : ℕ => (u n) ^ 2 * q ^ n) :=
      summable_sq_of_linear_bound hr0 hr1 hu_bd
    have hsum_rA : Summable (fun n : ℕ => (rA A n : ℝ) * q ^ n) :=
      Summable.of_nonneg_of_le (fun n => by positivity)
        (fun n => mul_le_mul_of_nonneg_right (by exact_mod_cast rA_le_succ A n) (pow_nonneg hq0 n))
        (summable_linear_geom hq0 hq1)
    have hsum_geom : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one hq0 hq1
    have hsum_e : Summable (fun n : ℕ => (if rA A n = 0 then (1 : ℝ) else 0) * q ^ n) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => by split_ifs <;> simp [pow_nonneg hq0 n]) hsum_geom
    have hsum_d : Summable (fun n : ℕ => (diagInd A n : ℝ) * q ^ n) :=
      Summable.of_nonneg_of_le (fun n => by positivity)
        (fun n => mul_le_of_le_one_left (pow_nonneg hq0 n) (by unfold diagInd; split_ifs <;> norm_num))
        hsum_geom
    have hsum_rhs : Summable (fun n : ℕ =>
        (if n < K then ((u n) ^ 2 + α) else 0) * q ^ n +
        (-α * q ^ n + β * ((if rA A n = 0 then (1 : ℝ) else 0) * q ^ n) +
          M_diag * ((diagInd A n : ℝ) * q ^ n))) := by
      refine Summable.add ?_ (((hsum_geom.mul_left (-α)).add (hsum_e.mul_left β)).add (hsum_d.mul_left M_diag))
      exact summable_of_ne_finset_zero (s := Finset.range K) fun n hn => by
        simp [Finset.mem_range.not.mp hn]
    have hdiff_le :
        (∑' n : ℕ, (u n) ^ 2 * q ^ n) - (fAReal A q) ^ 2 ≤
        C_head + (-α / (1 - q) + β * (c / (1 - q) + ((N : ℝ) ^ 2 + 1)) + M_diag * fAReal A q) := by
      rw [fAReal_sq_eq A hq0 hq1, ← hsum_u2.tsum_sub hsum_rA]
      have hterm_le : ∀ n : ℕ, (u n) ^ 2 * q ^ n - (rA A n : ℝ) * q ^ n ≤
          (if n < K then ((u n) ^ 2 + α) else 0) * q ^ n +
          (-α * q ^ n + β * ((if rA A n = 0 then (1 : ℝ) else 0) * q ^ n) +
            M_diag * ((diagInd A n : ℝ) * q ^ n)) := by
        intro n
        by_cases hnK : n < K
        · simp only [hnK, ↓reduceIte]
          have h1 : 0 ≤ (rA A n : ℝ) * q ^ n := by positivity
          have h2 : 0 ≤ β * ((if rA A n = 0 then (1 : ℝ) else 0) * q ^ n) := by
            split_ifs <;> positivity
          have h3 : 0 ≤ M_diag * ((diagInd A n : ℝ) * q ^ n) := by positivity
          linarith
        · simp only [hnK, ↓reduceIte, zero_mul, zero_add]
          have hle := mul_le_mul_of_nonneg_right (hpt n (by omega)) (pow_nonneg hq0 n)
          dsimp [u]
          linarith
      have htsum_le := (hsum_u2.sub hsum_rA).tsum_le_tsum hterm_le hsum_rhs
      have hsum_fin : Summable (fun n : ℕ => (if n < K then ((u n) ^ 2 + α) else 0) * q ^ n) :=
        summable_of_ne_finset_zero (s := Finset.range K) fun n hn => by
          simp [Finset.mem_range.not.mp hn]
      rw [hsum_fin.tsum_add (((hsum_geom.mul_left (-α)).add (hsum_e.mul_left β)).add (hsum_d.mul_left M_diag)),
        ((hsum_geom.mul_left (-α)).add (hsum_e.mul_left β)).tsum_add (hsum_d.mul_left M_diag),
        (hsum_geom.mul_left (-α)).tsum_add (hsum_e.mul_left β),
        tsum_mul_left, tsum_mul_left, tsum_mul_left,
        tsum_geometric_of_lt_one hq0 hq1] at htsum_le
      have hfin_le : (∑' n : ℕ, (if n < K then ((u n) ^ 2 + α) else 0) * q ^ n) ≤ C_head := by
        rw [tsum_eq_sum (s := Finset.range K) fun n hn => by simp [Finset.mem_range.not.mp hn]]
        refine Finset.sum_le_sum fun n hn => ?_
        simp only [Finset.mem_range.mp hn, ↓reduceIte]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq0 hq1.le)
      have habel := abel_density_tsum_le (e := fun n => if rA A n = 0 then (1 : ℝ) else 0)
        (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
        hc0 hq0 hq1 hdens'
      have hdiag := diagInd_tsum_le A hq0 hq1
      have hmul_b := mul_le_mul_of_nonneg_left habel hβ.le
      have hmul_d := mul_le_mul_of_nonneg_left hdiag hMd
      have hneg_rew : -α * (1 - q)⁻¹ = -α / (1 - q) := by ring
      linarith
    have heq1 : (α - β * c) / (1 - q) = α / (1 - q) - β * (c / (1 - q)) := by ring
    have heq2 : (M_diag + 2 * |c₀| * (1 + Real.log (Real.pi / (1 - r)))) * fAReal A q =
        M_diag * fAReal A q + 2 * L1c * fAReal A q := by dsimp [L1c]; ring
    have heq3 : β * (c / (1 - q) + ((N : ℝ) ^ 2 + 1)) =
        β * (c / (1 - q)) + β * ((N : ℝ) ^ 2 + 1) := by ring
    have heq4 : -α / (1 - q) = -(α / (1 - q)) := neg_div (1 - q) α
    linarith
  -- Bound fAReal A (r^2) <= sqrt(C_fhead + B_r / (1 - r^2))
  have hf_upper : ∀ r : ℝ, 1 / 2 ≤ r → r < 1 →
      fAReal A (r ^ 2) ≤ Real.sqrt (C_fhead + (B_r : ℝ) / (1 - r ^ 2)) := by
    intro r hr hr1
    have hq0 : 0 ≤ r ^ 2 := sq_nonneg r
    have hq1 : r ^ 2 < 1 := by nlinarith
    have hsum_rA : Summable (fun n : ℕ => (rA A n : ℝ) * (r ^ 2) ^ n) :=
      Summable.of_nonneg_of_le (fun n => by positivity)
        (fun n => mul_le_mul_of_nonneg_right (by exact_mod_cast rA_le_succ A n) (pow_nonneg hq0 n))
        (summable_linear_geom hq0 hq1)
    have hsum_fin : Summable (fun n : ℕ => (if n < K then (rA A n : ℝ) else 0) * (r ^ 2) ^ n) :=
      summable_of_ne_finset_zero (s := Finset.range K) fun n hn => by
        simp [Finset.mem_range.not.mp hn]
    have hsum_B : Summable (fun n : ℕ => (B_r : ℝ) * (r ^ 2) ^ n) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left (B_r : ℝ)
    have hsq : (fAReal A (r ^ 2)) ^ 2 ≤ C_fhead + (B_r : ℝ) / (1 - r ^ 2) := by
      rw [fAReal_sq_eq A hq0 hq1]
      have h1 := hsum_rA.tsum_le_tsum (fun n => by
        by_cases hn : n < K
        · simp only [hn, ↓reduceIte]
          exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 n))
        · simp only [hn, ↓reduceIte, zero_mul, zero_add]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hBr n (by omega)) (pow_nonneg hq0 n))
        (hsum_fin.add hsum_B)
      rw [hsum_fin.tsum_add hsum_B, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1] at h1
      have hfin : (∑' n : ℕ, (if n < K then (rA A n : ℝ) else 0) * (r ^ 2) ^ n) ≤ C_fhead := by
        rw [tsum_eq_sum (s := Finset.range K) fun n hn => by simp [Finset.mem_range.not.mp hn]]
        refine Finset.sum_le_sum fun n hn => ?_
        simp only [Finset.mem_range.mp hn, ↓reduceIte]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hq0 hq1.le)
      have hdiv : (B_r : ℝ) * (1 - r ^ 2)⁻¹ = (B_r : ℝ) / (1 - r ^ 2) := by ring
      linarith
    exact (Real.le_sqrt (fAReal_nonneg A hq0) (add_nonneg hCfhead_nn (div_nonneg (Nat.cast_nonneg _) (by linarith)))).mpr hsq
  -- Choose δ = 1 - r small enough to force contradiction!
  let A0 : ℝ := C_head + β * ((N : ℝ) ^ 2 + 1)
  let A1 : ℝ := M_diag + 2 * |c₀| + 8 * |c₀| * Real.pi ^ (1 / 4 : ℝ)
  let A2 : ℝ := Real.sqrt (C_fhead + (B_r : ℝ)) + 1
  let Kbig : ℝ := 2 * A0 + 2 * A1 * A2 + 1
  have hA0 : 0 ≤ A0 := add_nonneg hChead_nn (mul_nonneg hβ.le (add_nonneg (sq_nonneg _) zero_le_one))
  have hA1 : 0 ≤ A1 := add_nonneg (add_nonneg hMd (mul_nonneg (by norm_num) (abs_nonneg _)))
    (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (Real.rpow_nonneg Real.pi_pos.le _))
  have hA2 : 0 < A2 := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  have hKbig : 0 < Kbig := by
    have h1 : 0 ≤ 2 * A0 + 2 * A1 * A2 := by nlinarith
    dsimp [Kbig]; linarith
  let δ : ℝ := min (1 / 2) (((α - β * c) / (2 * Kbig)) ^ 4)
  have h2K : 0 < 2 * Kbig := mul_pos two_pos hKbig
  have hδ0 : 0 < δ := lt_min (by norm_num) (pow_pos (div_pos hgap h2K) 4)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_pow : δ ^ (1 / 4 : ℝ) ≤ (α - β * c) / (2 * Kbig) := by
    have h1 : δ ≤ ((α - β * c) / (2 * Kbig)) ^ 4 := min_le_right _ _
    have h2 := Real.rpow_le_rpow hδ0.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hbase : 0 ≤ (α - β * c) / (2 * Kbig) := (div_pos hgap h2K).le
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hbase] at h2
    norm_num at h2
    exact h2
  let r : ℝ := 1 - δ
  have hr : 1 / 2 ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have h1r : 1 - r = δ := by dsimp [r]; ring
  have h1q_pos : 0 < 1 - r ^ 2 := by nlinarith
  have h1q_le : 1 - r ^ 2 ≤ 2 * δ := by
    have : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
    rw [this, h1r]; nlinarith
  have h1q_ge : δ ≤ 1 - r ^ 2 := by
    have : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
    rw [this, h1r]; nlinarith
  have hmain := hmain_r r hr hr1
  dsimp only at hmain
  rw [h1r] at hmain
  have hmul := mul_le_mul_of_nonneg_right hmain h1q_pos.le
  rw [div_mul_cancel₀ _ h1q_pos.ne'] at hmul
  -- Bound each piece after multiplying by (1 - r^2)
  have hδ_le1 : δ ≤ 1 := by linarith
  have hδ14_ge : δ ≤ δ ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_ge hδ0 hδ_le1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at h
  have hlog_bd : Real.log (Real.pi / δ) ≤ 4 * Real.pi ^ (1 / 4 : ℝ) * δ ^ (-(1 / 4 : ℝ)) := by
    have h1 := Real.log_le_rpow_div (div_pos Real.pi_pos hδ0).le (by norm_num : (0 : ℝ) < 1 / 4)
    rw [Real.div_rpow Real.pi_pos.le hδ0.le] at h1
    rw [Real.rpow_neg hδ0.le]
    have heq : Real.pi ^ (1 / 4 : ℝ) / δ ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) =
        4 * Real.pi ^ (1 / 4 : ℝ) * (δ ^ (1 / 4 : ℝ))⁻¹ := by ring
    linarith
  have hcoef_bd : M_diag + 2 * |c₀| * (1 + Real.log (Real.pi / δ)) ≤ A1 * δ ^ (-(1 / 4 : ℝ)) := by
    have h1 : 1 ≤ δ ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hδ0.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ0 _)]
      exact Real.rpow_le_one hδ0.le hδ_le1 (by norm_num)
    have hlog_m := mul_le_mul_of_nonneg_left hlog_bd (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg c₀))
    have hnn1 : 0 ≤ M_diag + 2 * |c₀| := add_nonneg hMd (mul_nonneg (by norm_num) (abs_nonneg c₀))
    have h2 : (M_diag + 2 * |c₀|) * 1 ≤ (M_diag + 2 * |c₀|) * δ ^ (-(1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hnn1
    have h3 : (M_diag + 2 * |c₀|) * δ ^ (-(1 / 4 : ℝ)) +
        2 * |c₀| * (4 * Real.pi ^ (1 / 4 : ℝ) * δ ^ (-(1 / 4 : ℝ))) =
        A1 * δ ^ (-(1 / 4 : ℝ)) := by dsimp [A1]; ring
    linarith
  have hf_bd : fAReal A (r ^ 2) ≤ A2 * δ ^ (-(1 / 2 : ℝ)) := by
    have h1 := hf_upper r hr hr1
    have h2 : C_fhead + (B_r : ℝ) / (1 - r ^ 2) ≤ (C_fhead + (B_r : ℝ)) / δ := by
      have hB : (B_r : ℝ) / (1 - r ^ 2) ≤ (B_r : ℝ) / δ :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hδ0 h1q_ge
      have hC : C_fhead ≤ C_fhead / δ := le_div_self hCfhead_nn hδ0 hδ_le1
      rw [add_div]; linarith
    have h3 : Real.sqrt (C_fhead + (B_r : ℝ) / (1 - r ^ 2)) ≤
        Real.sqrt (C_fhead + (B_r : ℝ)) * δ ^ (-(1 / 2 : ℝ)) := by
      calc
        Real.sqrt (C_fhead + (B_r : ℝ) / (1 - r ^ 2))
          ≤ Real.sqrt ((C_fhead + (B_r : ℝ)) / δ) := Real.sqrt_le_sqrt h2
        _ = Real.sqrt (C_fhead + (B_r : ℝ)) / Real.sqrt δ :=
            Real.sqrt_div (add_nonneg hCfhead_nn (Nat.cast_nonneg _)) δ
        _ = Real.sqrt (C_fhead + (B_r : ℝ)) * δ ^ (-(1 / 2 : ℝ)) := by
            rw [div_eq_mul_inv, Real.rpow_neg hδ0.le, ← Real.sqrt_eq_rpow]
    have h4 : Real.sqrt (C_fhead + (B_r : ℝ)) ≤ A2 := by dsimp [A2]; linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hδ0.le (-(1 / 2 : ℝ)))
    linarith
  have hprod_bd :
      (M_diag + 2 * |c₀| * (1 + Real.log (Real.pi / δ))) * fAReal A (r ^ 2) * (1 - r ^ 2) ≤
        2 * A1 * A2 * δ ^ (1 / 4 : ℝ) := by
    have hA1δ : 0 ≤ A1 * δ ^ (-(1 / 4 : ℝ)) := mul_nonneg hA1 (Real.rpow_nonneg hδ0.le _)
    have hA2δ : 0 ≤ A2 * δ ^ (-(1 / 2 : ℝ)) := mul_nonneg hA2.le (Real.rpow_nonneg hδ0.le _)
    have h1 : (M_diag + 2 * |c₀| * (1 + Real.log (Real.pi / δ))) * fAReal A (r ^ 2) ≤
        (A1 * δ ^ (-(1 / 4 : ℝ))) * (A2 * δ ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul hcoef_bd hf_bd (fAReal_nonneg A (sq_nonneg r)) hA1δ
    have h2 : (A1 * δ ^ (-(1 / 4 : ℝ))) * (A2 * δ ^ (-(1 / 2 : ℝ))) * (2 * δ) =
        2 * A1 * A2 * δ ^ (1 / 4 : ℝ) := by
      have hpow : δ ^ (-(1 / 4 : ℝ)) * δ ^ (-(1 / 2 : ℝ)) * δ = δ ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hδ0, ← Real.rpow_add_one hδ0.ne']
        congr 1; norm_num
      calc
        (A1 * δ ^ (-(1 / 4 : ℝ))) * (A2 * δ ^ (-(1 / 2 : ℝ))) * (2 * δ)
          = 2 * A1 * A2 * (δ ^ (-(1 / 4 : ℝ)) * δ ^ (-(1 / 2 : ℝ)) * δ) := by ring
        _ = 2 * A1 * A2 * δ ^ (1 / 4 : ℝ) := by rw [hpow]
    have h3 : (M_diag + 2 * |c₀| * (1 + Real.log (Real.pi / δ))) * fAReal A (r ^ 2) * (1 - r ^ 2) ≤
        (A1 * δ ^ (-(1 / 4 : ℝ))) * (A2 * δ ^ (-(1 / 2 : ℝ))) * (2 * δ) :=
      mul_le_mul h1 h1q_le h1q_pos.le (mul_nonneg hA1δ hA2δ)
    linarith
  have hA0_bd : A0 * (1 - r ^ 2) ≤ 2 * A0 * δ ^ (1 / 4 : ℝ) := by
    have h1 : A0 * (1 - r ^ 2) ≤ A0 * (2 * δ) := mul_le_mul_of_nonneg_left h1q_le hA0
    have h2 : 2 * A0 * δ ≤ 2 * A0 * δ ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hδ14_ge (mul_nonneg (by norm_num) hA0)
    linarith
  have hfinal : α - β * c ≤ Kbig * δ ^ (1 / 4 : ℝ) := by
    have hrew : (C_head + β * ((N : ℝ) ^ 2 + 1) +
        (M_diag + 2 * |c₀| * (1 + Real.log (Real.pi / δ))) * fAReal A (r ^ 2)) * (1 - r ^ 2) =
        A0 * (1 - r ^ 2) +
          (M_diag + 2 * |c₀| * (1 + Real.log (Real.pi / δ))) * fAReal A (r ^ 2) * (1 - r ^ 2) := by
      dsimp [A0]; ring
    rw [hrew] at hmul
    have h1 : α - β * c ≤ (2 * A0 + 2 * A1 * A2) * δ ^ (1 / 4 : ℝ) := by linarith
    have h2 : (2 * A0 + 2 * A1 * A2) * δ ^ (1 / 4 : ℝ) ≤ Kbig * δ ^ (1 / 4 : ℝ) := by
      dsimp [Kbig]
      have : 0 ≤ δ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hδ0.le _
      linarith
    linarith
  have hcontra : Kbig * δ ^ (1 / 4 : ℝ) ≤ (α - β * c) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hδ_pow hKbig.le
    have h2 : Kbig * ((α - β * c) / (2 * Kbig)) = (α - β * c) / 2 := by field_simp [hKbig.ne']
    linarith
  linarith

end

end R32LiZhangKonstantoulasProof

theorem Conjectures.Goldbach.R32LiZhangKonstantoulas : (by
    classical
    have rA : Set ℕ → ℕ → ℕ := fun A n =>
      ((Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter (fun x : ℕ × ℕ =>
        x.1 ∈ A ∧ x.2 ∈ A ∧ x.1 + x.2 = n)).card
    exact ∀ (A : Set ℕ),
      (∀ (c : ℝ), 0 ≤ c → c < 7 / 32 →
        (∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n →
          (((Finset.Icc 1 n).filter (fun m : ℕ => rA A m = 0)).card : ℝ) ≤ c * (n : ℝ)) →
        ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ 5 < rA A n) ∧
      (∀ (c : ℝ), 0 ≤ c → c < 1 / 2 →
        (∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n →
          (((Finset.Icc 1 n).filter (fun m : ℕ => rA A m = 0)).card : ℝ) ≤ c * (n : ℝ)) →
        ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ 3 < rA A n)) := by
  classical
  dsimp only
  intro A
  constructor
  · intro c hc0 hc ⟨N, hN⟩ K
    by_contra h
    push Not at h
    exact R32LiZhangKonstantoulasProof.master_contradiction A c (7 / 4) 8 (5 / 2) 3 5 K N
      hc0 (by norm_num) (by norm_num) (by norm_num; exact hc) (by norm_num) h
      (fun n hn => R32LiZhangKonstantoulasProof.pointwise_bound_five A n (h n hn)) hN
  · intro c hc0 hc ⟨N, hN⟩ K
    by_contra h
    push Not at h
    exact R32LiZhangKonstantoulasProof.master_contradiction A c 1 2 1 2 3 K N
      hc0 (by norm_num) (by norm_num) (by norm_num; exact hc) (by norm_num) h
      (fun n hn => R32LiZhangKonstantoulasProof.pointwise_bound_three A n (h n hn)) hN
