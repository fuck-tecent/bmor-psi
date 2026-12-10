import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog

namespace Conjectures.Goldbach.Siegel1935L1ChiLowerBoundAux

open Filter Topology Complex Finset

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have hfa : 0 ≤ f a := hf a (Finset.mem_cons_self a t)
      have hga : f a ≤ g a := hfg a (Finset.mem_cons_self a t)
      have hft : 0 ≤ ∏ i ∈ t, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi)
      have hgt : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
        ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
          (fun i hi => hfg i (Finset.mem_cons_of_mem hi))
      exact mul_le_mul hga hgt hft (hfa.trans hga)

private lemma real_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (y : ℝ) :
    ∏ i ∈ s, (f i) ^ y = (∏ i ∈ s, f i) ^ y := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons,
        ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)),
        ← Real.mul_rpow (hf a (Finset.mem_cons_self a t))
          (Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi))]

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a t ha ih =>
      have hfa : Continuous (f a) := hf a (Finset.mem_cons_self a t)
      have hft : Continuous (fun x : ℝ => ∑ i ∈ t, f i x) :=
        ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
      have hadd : Continuous (fun x : ℝ => f a x + ∑ i ∈ t, f i x) :=
        Continuous.add hfa hft
      convert hadd using 1
      ext x
      exact Finset.sum_cons ha

private lemma telescope_inv_Ioc (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioc 1 N, ((((n - 1 : ℕ) : ℝ))⁻¹ - ((n : ℝ))⁻¹) = 1 - ((N : ℝ))⁻¹ := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k _hk ih =>
      have hsp : Finset.Ioc 1 (k + 1) = insert (k + 1) (Finset.Ioc 1 k) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnm : k + 1 ∉ Finset.Ioc 1 k := by simp
      rw [hsp, Finset.sum_insert hnm, ih]
      simp only [Nat.add_sub_cancel]
      ring

private lemma chi_add_mul_period {q : ℕ} {χ : ℕ → ℝ}
    (hper : ∀ n : ℕ, χ (n + q) = χ n) :
    ∀ k r : ℕ, χ (r + q * k) = χ r := by
  intro k
  induction k with
  | zero => intro r; simp
  | succ k ih =>
      intro r
      have h1 : r + q * (k + 1) = (r + q * k) + q := by ring
      rw [h1, hper, ih]

private lemma chi_mod_eq {q : ℕ} {χ : ℕ → ℝ}
    (hper : ∀ n : ℕ, χ (n + q) = χ n) (n : ℕ) :
    χ (n % q) = χ n := by
  have hdiv : n % q + q * (n / q) = n := Nat.mod_add_div n q
  rw [← chi_add_mul_period hper (n / q) (n % q), hdiv]

private lemma chi_abs_le_one {q : ℕ} {χ : ℕ → ℝ}
    (hpm : ∀ n : ℕ, Nat.Coprime n q → χ n = 1 ∨ χ n = -1)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) (n : ℕ) :
    |χ n| ≤ 1 := by
  by_cases h : Nat.Coprime n q
  · rcases hpm n h with hval | hval <;> simp [hval]
  · simp [hzero n h]

private noncomputable def toDirichletChar {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) :
    DirichletCharacter ℂ q where
  toFun x := (χ x.val : ℂ)
  map_one' := by
    have : Fact (1 < q) := ⟨by omega⟩
    rw [ZMod.val_one, h1, Complex.ofReal_one]
  map_mul' x y := by
    have : NeZero q := ⟨by omega⟩
    rw [ZMod.val_mul, chi_mod_eq hper, hmul, Complex.ofReal_mul]
  map_nonunit' x hx := by
    have : NeZero q := ⟨by omega⟩
    have hnc : ¬Nat.Coprime x.val q := by
      intro hc
      apply hx
      have hiu : IsUnit ((x.val : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime x.val q).mpr hc
      simpa [ZMod.natCast_zmod_val] using hiu
    rw [hzero x.val hnc, Complex.ofReal_zero]

private lemma toDirichletChar_natCast {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) (n : ℕ) :
    toDirichletChar hq h1 hmul hper hzero (n : ZMod q) = (χ n : ℂ) := by
  have : NeZero q := ⟨by omega⟩
  change (χ ((n : ZMod q).val) : ℂ) = (χ n : ℂ)
  rw [ZMod.val_natCast, chi_mod_eq hper]

private lemma toDirichletChar_ne_one {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    (hneg : ∃ n : ℕ, Nat.Coprime n q ∧ χ n = -1) :
    toDirichletChar hq h1 hmul hper hzero ≠ 1 := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨n, hnc, hn⟩ := hneg
  intro heq
  have hval := congrArg (fun f : DirichletCharacter ℂ q => f (n : ZMod q)) heq
  rw [toDirichletChar_natCast hq h1 hmul hper hzero n, hn] at hval
  have hiu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hnc
  have hone : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 1 := MulChar.one_apply hiu
  rw [hone] at hval
  norm_num at hval

private lemma toDirichletChar_sq_eq_one {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hpm : ∀ n : ℕ, Nat.Coprime n q → χ n = 1 ∨ χ n = -1)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) :
    (toDirichletChar hq h1 hmul hper hzero) ^ 2 = 1 := by
  have : NeZero q := ⟨by omega⟩
  ext x
  rw [sq, MulChar.mul_apply, MulChar.one_apply x.isUnit]
  have hc : Nat.Coprime (x : ZMod q).val q := by
    have hiu : IsUnit ((((x : ZMod q).val : ℕ) : ZMod q)) := by
      simp
    exact (ZMod.isUnit_iff_coprime _ q).mp hiu
  change (χ (x : ZMod q).val : ℂ) * (χ (x : ZMod q).val : ℂ) = 1
  rcases hpm (x : ZMod q).val hc with h | h <;> simp [h]

private lemma sum_chi_range_eq_zero {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    (hneg : ∃ n : ℕ, Nat.Coprime n q ∧ χ n = -1) :
    ∑ r ∈ Finset.range q, χ r = 0 := by
  have : NeZero q := ⟨by omega⟩
  set ψ := toDirichletChar hq h1 hmul hper hzero
  have hψ : ψ ≠ 1 := toDirichletChar_ne_one hq h1 hmul hper hzero hneg
  have hsumC : ∑ x : ZMod q, ψ x = 0 := MulChar.sum_eq_zero_of_ne_one hψ
  have hsumN : ∑ r ∈ Finset.range q, ψ (r : ZMod q) = 0 := by
    have hbij : ∑ r ∈ Finset.range q, ψ (r : ZMod q) = ∑ x : ZMod q, ψ x := by
      refine Finset.sum_nbij (fun r => (r : ZMod q)) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have ha' : a < q := Finset.mem_range.mp ha
        have hb' : b < q := Finset.mem_range.mp hb
        have := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at this
      · intro x _
        exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), by simp⟩
      · intro _ _; rfl
    rw [hbij, hsumC]
  have hcast : ((∑ r ∈ Finset.range q, χ r : ℝ) : ℂ) = 0 := by
    push_cast
    simpa [ψ, toDirichletChar_natCast hq h1 hmul hper hzero] using hsumN
  exact Complex.ofReal_eq_zero.mp hcast

private lemma sum_chi_block_eq_zero {q : ℕ} {χ : ℕ → ℝ}
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hsum0 : ∑ r ∈ Finset.range q, χ r = 0) (a : ℕ) :
    ∑ r ∈ Finset.range q, χ (a + r) = 0 := by
  have hshift : ∀ m : ℕ, ∑ r ∈ Finset.range q, χ (m + r) = ∑ r ∈ Finset.range q, χ r := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [← ih]
        have h1 : ∑ r ∈ Finset.range q, χ (m + 1 + r) = ∑ r ∈ Finset.range q, χ (m + (r + 1)) := by
          refine Finset.sum_congr rfl fun r _ => ?_; ring_nf
        rw [h1]
        have hsum_add := Finset.sum_range_succ (fun r => χ (m + r)) q
        have hsum_succ := Finset.sum_range_succ' (fun r => χ (m + r)) q
        simp only [add_zero] at hsum_succ
        have hper_m : χ (m + q) = χ m := hper m
        linarith
  rw [hshift a, hsum0]

private lemma partial_sum_chi_bound {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hpm : ∀ n : ℕ, Nat.Coprime n q → χ n = 1 ∨ χ n = -1)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    (hsum0 : ∑ r ∈ Finset.range q, χ r = 0) (N : ℕ) :
    |∑ n ∈ Finset.Icc 1 N, χ n| ≤ (q : ℝ) := by
  have hstep : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 (M + q), χ n = ∑ n ∈ Finset.Icc 1 M, χ n := by
    intro M
    have hsplit : Finset.Icc 1 (M + q) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (M + q) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (M + q)) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : ∑ n ∈ Finset.Icc (M + 1) (M + q), χ n = ∑ r ∈ Finset.range q, χ (M + 1 + r) := by
      refine Finset.sum_nbij' (fun n => n - (M + 1)) (fun r => M + 1 + r) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        exact Finset.mem_range.mpr (by omega)
      · intro r hr
        have hr' : r < q := Finset.mem_range.mp hr
        simp only [Finset.mem_Icc]
        omega
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        omega
      · intro r _
        omega
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        congr 1
        omega
    rw [hblock, sum_chi_block_eq_zero hper hsum0 (M + 1), add_zero]
  have hmod : ∀ k r : ℕ, ∑ n ∈ Finset.Icc 1 (r + q * k), χ n = ∑ n ∈ Finset.Icc 1 r, χ n := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih =>
        intro r
        have h1 : r + q * (k + 1) = (r + q * k) + q := by ring
        rw [h1, hstep, ih]
  have hEq : ∑ n ∈ Finset.Icc 1 N, χ n = ∑ n ∈ Finset.Icc 1 (N % q), χ n := by
    have hdiv : N % q + q * (N / q) = N := Nat.mod_add_div N q
    rw [← hmod (N / q) (N % q), hdiv]
  rw [hEq]
  calc |∑ n ∈ Finset.Icc 1 (N % q), χ n|
      ≤ ∑ n ∈ Finset.Icc 1 (N % q), |χ n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 (N % q), (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => chi_abs_le_one hpm hzero n
    _ = ((Finset.Icc 1 (N % q)).card : ℝ) := by simp
    _ ≤ (q : ℝ) := by
        have hcard : (Finset.Icc 1 (N % q)).card = N % q := by simp
        rw [hcard]
        exact_mod_cast (Nat.mod_lt N (by omega : 0 < q)).le

private lemma abel_sum_Ioc (A b : ℕ → ℝ) (M N : ℕ) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ioc M N, (A n - A (n - 1)) * b n =
      A N * b (N + 1) - A M * b (M + 1) +
        ∑ n ∈ Finset.Ioc M N, A n * (b n - b (n + 1)) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ k _hMk ih =>
      have hsplit : Finset.Ioc M (k + 1) = insert (k + 1) (Finset.Ioc M k) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Ioc M k := by simp
      rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, ih]
      simp only [Nat.add_sub_cancel]
      ring

private lemma telescope_Ioc (b : ℕ → ℝ) (M N : ℕ) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ioc M N, (b n - b (n + 1)) = b (M + 1) - b (N + 1) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ k _hMk ih =>
      have hsplit : Finset.Ioc M (k + 1) = insert (k + 1) (Finset.Ioc M k) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Ioc M k := by simp
      rw [hsplit, Finset.sum_insert hnotmem, ih]
      ring

private lemma tail_bound_rpow {χ : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ N : ℕ, |∑ n ∈ Finset.Icc 1 N, χ n| ≤ B)
    {s : ℝ} (hs : 1 ≤ s) (M N : ℕ) (hMN : M ≤ N) :
    |∑ n ∈ Finset.Ioc M N, χ n / (n : ℝ) ^ s| ≤ 2 * B / ((M + 1 : ℕ) : ℝ) := by
  let A : ℕ → ℝ := fun k => ∑ n ∈ Finset.Icc 1 k, χ n
  let b : ℕ → ℝ := fun n => ((n : ℝ) ^ s)⁻¹
  have hdiff : ∀ n ∈ Finset.Ioc M N, χ n / (n : ℝ) ^ s = (A n - A (n - 1)) * b n := by
    intro n hn
    have hn1 : 1 ≤ n := by
      have := (Finset.mem_Ioc.mp hn).1; omega
    have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n ∉ Finset.Icc 1 (n - 1) := by
      simp only [Finset.mem_Icc]; omega
    have hAn : A n - A (n - 1) = χ n := by
      dsimp only [A]
      rw [hsplit, Finset.sum_insert hnotmem]
      ring
    rw [hAn, div_eq_mul_inv]
  rw [Finset.sum_congr rfl hdiff, abel_sum_Ioc A b M N hMN]
  have hb_nonneg : ∀ n : ℕ, 0 ≤ b n := fun n => inv_nonneg.mpr (Real.rpow_nonneg n.cast_nonneg s)
  have hb_anti : ∀ n : ℕ, 1 ≤ n → b (n + 1) ≤ b n := by
    intro n hn
    dsimp only [b]
    have hn0 : (0 : ℝ) < (n : ℝ) ^ s :=
      Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) s
    have hle : (n : ℝ) ^ s ≤ ((n + 1 : ℕ) : ℝ) ^ s := by
      apply Real.rpow_le_rpow n.cast_nonneg _ (by linarith)
      exact_mod_cast Nat.le_succ n
    exact inv_anti₀ hn0 hle
  have h1 : |A N * b (N + 1) - A M * b (M + 1) +
      ∑ n ∈ Finset.Ioc M N, A n * (b n - b (n + 1))|
      ≤ |A N * b (N + 1)| + |A M * b (M + 1)| +
        ∑ n ∈ Finset.Ioc M N, |A n * (b n - b (n + 1))| := by
    calc |A N * b (N + 1) - A M * b (M + 1) +
            ∑ n ∈ Finset.Ioc M N, A n * (b n - b (n + 1))|
        ≤ |A N * b (N + 1) - A M * b (M + 1)| +
            |∑ n ∈ Finset.Ioc M N, A n * (b n - b (n + 1))| := abs_add_le _ _
      _ ≤ (|A N * b (N + 1)| + |A M * b (M + 1)|) +
            ∑ n ∈ Finset.Ioc M N, |A n * (b n - b (n + 1))| := by
          exact add_le_add (abs_sub _ _) (Finset.abs_sum_le_sum_abs _ _)
  have h2 : |A N * b (N + 1)| ≤ B * b (N + 1) := by
    rw [abs_mul, abs_of_nonneg (hb_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hA N) (hb_nonneg _)
  have h3 : |A M * b (M + 1)| ≤ B * b (M + 1) := by
    rw [abs_mul, abs_of_nonneg (hb_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hA M) (hb_nonneg _)
  have h4 : ∑ n ∈ Finset.Ioc M N, |A n * (b n - b (n + 1))| ≤
      B * (b (M + 1) - b (N + 1)) := by
    calc ∑ n ∈ Finset.Ioc M N, |A n * (b n - b (n + 1))|
        ≤ ∑ n ∈ Finset.Ioc M N, B * (b n - b (n + 1)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
          have hsub : 0 ≤ b n - b (n + 1) := sub_nonneg.mpr (hb_anti n hn1)
          rw [abs_mul, abs_of_nonneg hsub]
          exact mul_le_mul_of_nonneg_right (hA n) hsub
      _ = B * ∑ n ∈ Finset.Ioc M N, (b n - b (n + 1)) := by rw [← Finset.mul_sum]
      _ = B * (b (M + 1) - b (N + 1)) := by rw [telescope_Ioc b M N hMN]
  have h5 : B * b (N + 1) + B * b (M + 1) + B * (b (M + 1) - b (N + 1)) = 2 * B * b (M + 1) := by
    ring
  have h6 : b (M + 1) ≤ (((M + 1 : ℕ) : ℝ))⁻¹ := by
    dsimp only [b]
    have hM1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + 1)
    have hM0 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by linarith
    have hrpow : ((M + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ s := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM1 hs
    exact inv_anti₀ hM0 hrpow
  calc |A N * b (N + 1) - A M * b (M + 1) +
          ∑ n ∈ Finset.Ioc M N, A n * (b n - b (n + 1))|
      ≤ B * b (N + 1) + B * b (M + 1) + B * (b (M + 1) - b (N + 1)) := by linarith
    _ = 2 * B * b (M + 1) := h5
    _ ≤ 2 * B * (((M + 1 : ℕ) : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left h6 (by linarith)
    _ = 2 * B / ((M + 1 : ℕ) : ℝ) := by rw [div_eq_mul_inv]

private lemma LFunction_real_eq_tsum {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    {s : ℝ} (hs : 1 < s) :
    haveI : NeZero q := ⟨by omega⟩
    let ψ := toDirichletChar hq h1 hmul hper hzero
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, χ n / (n : ℝ) ^ s)
      Filter.atTop (nhds (ψ.LFunction (s : ℂ)).re) ∧
    (ψ.LFunction (s : ℂ)).im = 0 := by
  have : NeZero q := ⟨by omega⟩
  set ψ := toDirichletChar hq h1 hmul hper hzero
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  have hL : ψ.LFunction (s : ℂ) = LSeries (fun n => ψ (n : ZMod q)) (s : ℂ) :=
    DirichletCharacter.LFunction_eq_LSeries ψ hsC
  have hsum : LSeriesSummable (fun n => ψ (n : ZMod q)) (s : ℂ) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re ψ hsC
  have hterm : ∀ n : ℕ, LSeries.term (fun k => ψ (k : ZMod q)) (s : ℂ) n =
      ((if n = 0 then (0 : ℝ) else χ n / (n : ℝ) ^ s : ℝ) : ℂ) := by
    intro n
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, hn, ite_false]
      rw [show ψ (n : ZMod q) = (χ n : ℂ) from toDirichletChar_natCast hq h1 hmul hper hzero n]
      rw [Complex.ofReal_div, Complex.ofReal_cpow n.cast_nonneg, Complex.ofReal_natCast]
  have hhasSum : HasSum (fun n : ℕ => ((if n = 0 then (0 : ℝ) else χ n / (n : ℝ) ^ s : ℝ) : ℂ))
      (ψ.LFunction (s : ℂ)) := by
    rw [hL]
    have hhs : HasSum (LSeries.term (fun k => ψ (k : ZMod q)) (s : ℂ))
        (LSeries (fun k => ψ (k : ZMod q)) (s : ℂ)) := hsum.hasSum
    convert hhs using 1
    ext n
    exact (hterm n).symm
  have htendC := hhasSum.tendsto_sum_nat
  have hre : Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), if n = 0 then (0 : ℝ) else χ n / (n : ℝ) ^ s)
      Filter.atTop (nhds (ψ.LFunction (s : ℂ)).re) := by
    have hcomp := (Complex.continuous_re.tendsto _).comp (htendC.comp (Filter.tendsto_add_atTop_nat 1))
    refine hcomp.congr fun N => ?_
    simp only [Function.comp_apply, Complex.re_sum, Complex.ofReal_re]
  have him : (ψ.LFunction (s : ℂ)).im = 0 := by
    have hcomp := (Complex.continuous_im.tendsto _).comp htendC
    have h0 : Filter.Tendsto (Complex.im ∘ fun N : ℕ =>
        ∑ n ∈ Finset.range N, ((if n = 0 then (0 : ℝ) else χ n / (n : ℝ) ^ s : ℝ) : ℂ))
        Filter.atTop (nhds (0 : ℝ)) := by
      refine tendsto_const_nhds.congr fun N => ?_
      simp [Complex.im_sum]
    exact tendsto_nhds_unique hcomp h0
  refine ⟨?_, him⟩
  refine hre.congr fun N => ?_
  rw [Finset.sum_range_succ']
  simp only [ite_true, add_zero]
  refine Finset.sum_nbij' (fun k => k + 1) (fun n => n - 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hk' : k < N := Finset.mem_range.mp hk
    simp only [Finset.mem_Icc]; omega
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    exact Finset.mem_range.mpr (by omega)
  · intro k _
    omega
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    omega
  · intro k _
    simp

private lemma LFunction_one_eq_ofReal {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hpm : ∀ n : ℕ, Nat.Coprime n q → χ n = 1 ∨ χ n = -1)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    (hneg : ∃ n : ℕ, Nat.Coprime n q ∧ χ n = -1)
    {L : ℝ}
    (hL : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, χ n / (n : ℝ))
      Filter.atTop (nhds L)) :
    haveI : NeZero q := ⟨by omega⟩
    (toDirichletChar hq h1 hmul hper hzero).LFunction 1 = (L : ℂ) := by
  have : NeZero q := ⟨by omega⟩
  set ψ := toDirichletChar hq h1 hmul hper hzero
  have hψ : ψ ≠ 1 := toDirichletChar_ne_one hq h1 hmul hper hzero hneg
  have hsum0 : ∑ r ∈ Finset.range q, χ r = 0 :=
    sum_chi_range_eq_zero hq h1 hmul hper hzero hneg
  have hA : ∀ N : ℕ, |∑ n ∈ Finset.Icc 1 N, χ n| ≤ (q : ℝ) :=
    partial_sum_chi_bound hq hper hpm hzero hsum0
  have hcont : Continuous (fun s : ℝ => ψ.LFunction (s : ℂ)) :=
    (DirichletCharacter.differentiable_LFunction hψ).continuous.comp Complex.continuous_ofReal
  have him_cont : Continuous (fun s : ℝ => (ψ.LFunction (s : ℂ)).im) :=
    Complex.continuous_im.comp hcont
  have hre_cont : Continuous (fun s : ℝ => (ψ.LFunction (s : ℂ)).re) :=
    Complex.continuous_re.comp hcont
  have him_one : (ψ.LFunction 1).im = 0 := by
    have ht : Filter.Tendsto (fun s : ℝ => (ψ.LFunction (s : ℂ)).im)
        (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (ψ.LFunction 1).im) := by
      simpa using (him_cont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Filter.Tendsto (fun s : ℝ => (ψ.LFunction (s : ℂ)).im)
        (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (0 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (LFunction_real_eq_tsum hq h1 hmul hper hzero hs).2.symm
    exact tendsto_nhds_unique ht h0
  have hbound_s : ∀ M : ℕ, ∀ s : ℝ, 1 < s →
      |(ψ.LFunction (s : ℂ)).re - ∑ n ∈ Finset.Icc 1 M, χ n / (n : ℝ) ^ s| ≤
        2 * (q : ℝ) / ((M + 1 : ℕ) : ℝ) := by
    intro M s hs
    have htsum := (LFunction_real_eq_tsum hq h1 hmul hper hzero hs).1
    have hlim : Filter.Tendsto
        (fun N : ℕ => |(∑ n ∈ Finset.Icc 1 N, χ n / (n : ℝ) ^ s) -
          ∑ n ∈ Finset.Icc 1 M, χ n / (n : ℝ) ^ s|)
        Filter.atTop (nhds |(ψ.LFunction (s : ℂ)).re - ∑ n ∈ Finset.Icc 1 M, χ n / (n : ℝ) ^ s|) :=
      (htsum.sub tendsto_const_nhds).abs
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop M] with N hMN
    have hsplit : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Ioc M N := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M N) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    exact tail_bound_rpow (Nat.cast_nonneg q) hA hs.le M N hMN
  have hbound_one : ∀ M : ℕ,
      |(ψ.LFunction 1).re - ∑ n ∈ Finset.Icc 1 M, χ n / (n : ℝ)| ≤
        2 * (q : ℝ) / ((M + 1 : ℕ) : ℝ) := by
    intro M
    have hcont_fin : Continuous (fun s : ℝ => ∑ n ∈ Finset.Icc 1 M, χ n / (n : ℝ) ^ s) := by
      refine continuous_sum_finset (Finset.Icc 1 M) (fun n s => χ n / (n : ℝ) ^ s) fun n hn => ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      refine continuous_const.div ?_ (fun s => (Real.rpow_pos_of_pos hn_pos s).ne')
      exact continuous_const.rpow continuous_id (fun _ => Or.inl hn_pos.ne')
    have hcont_diff : Continuous (fun s : ℝ =>
        |(ψ.LFunction (s : ℂ)).re - ∑ n ∈ Finset.Icc 1 M, χ n / (n : ℝ) ^ s|) :=
      (hre_cont.sub hcont_fin).abs
    have ht : Filter.Tendsto (fun s : ℝ =>
        |(ψ.LFunction (s : ℂ)).re - ∑ n ∈ Finset.Icc 1 M, χ n / (n : ℝ) ^ s|)
        (nhdsWithin (1 : ℝ) (Set.Ioi 1))
        (nhds |(ψ.LFunction 1).re - ∑ n ∈ Finset.Icc 1 M, χ n / (n : ℝ)|) := by
      simpa [Real.rpow_one] using
        (hcont_diff.continuousAt (x := (1 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hbound_s M s hs
  have hre_one : (ψ.LFunction 1).re = L := by
    have hlhs : Filter.Tendsto
        (fun M : ℕ => |(ψ.LFunction 1).re - ∑ n ∈ Finset.Icc 1 M, χ n / (n : ℝ)|)
        Filter.atTop (nhds |(ψ.LFunction 1).re - L|) :=
      (tendsto_const_nhds.sub hL).abs
    have hrhs : Filter.Tendsto (fun M : ℕ => 2 * (q : ℝ) / ((M + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun M : ℕ => (((M + 1 : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
      simpa [div_eq_mul_inv] using hinv.const_mul (2 * (q : ℝ))
    have hle0 : |(ψ.LFunction 1).re - L| ≤ 0 :=
      le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hbound_one)
    have hsub0 : (ψ.LFunction 1).re - L = 0 := abs_nonpos_iff.mp hle0
    linarith
  exact Complex.ext hre_one (by simpa using him_one)

private lemma LFunction_one_re_nonneg {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hpm : ∀ n : ℕ, Nat.Coprime n q → χ n = 1 ∨ χ n = -1)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    (hneg : ∃ n : ℕ, Nat.Coprime n q ∧ χ n = -1) :
    haveI : NeZero q := ⟨by omega⟩
    0 ≤ ((toDirichletChar hq h1 hmul hper hzero).LFunction 1).re := by
  have : NeZero q := ⟨by omega⟩
  set ψ := toDirichletChar hq h1 hmul hper hzero
  have hψ : ψ ≠ 1 := toDirichletChar_ne_one hq h1 hmul hper hzero hneg
  let f : ℝ → ℝ := fun s => (ψ.LFunction (s : ℂ)).re
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hψ).continuous.comp
      Complex.continuous_ofReal)
  have hf_ne_zero : ∀ s : ℝ, 1 < s → f s ≠ 0 := by
    intro s hs hzero_re
    have him := (LFunction_real_eq_tsum hq h1 hmul hper hzero hs).2
    have hL0 : ψ.LFunction (s : ℂ) = 0 := Complex.ext hzero_re him
    have hsC : 1 < (s : ℂ).re := by simpa using hs
    rw [DirichletCharacter.LFunction_eq_LSeries ψ hsC] at hL0
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re ψ hsC hL0
  have hf3_pos : 0 < f 3 := by
    have h3 : (1 : ℝ) < 3 := by norm_num
    have htsum := (LFunction_real_eq_tsum hq h1 hmul hper hzero h3).1
    have hge : ∀ N : ℕ, 1 ≤ N → (1 / 2 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, χ n / (n : ℝ) ^ (3 : ℝ) := by
      intro N hN
      have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
      rw [hsplit, Finset.sum_insert hnotmem, h1]
      simp only [Nat.cast_one, Real.one_rpow, div_one]
      have htail : ∑ n ∈ Finset.Icc 2 N, |χ n / (n : ℝ) ^ (3 : ℝ)| ≤ 1 / 2 := by
        calc ∑ n ∈ Finset.Icc 2 N, |χ n / (n : ℝ) ^ (3 : ℝ)|
            ≤ ∑ n ∈ Finset.Icc 2 N, (1 / 2 : ℝ) * ((((n - 1 : ℕ) : ℝ))⁻¹ - ((n : ℝ))⁻¹) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
              have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
              rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hn_pos 3)]
              have hchi : |χ n| ≤ 1 := chi_abs_le_one hpm hzero n
              have hrpow3 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) * (n : ℝ) * (n : ℝ) := by
                have : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
                rw [this, Real.rpow_natCast]; ring
              rw [hrpow3]
              have hdiff_inv : (((n - 1 : ℕ) : ℝ))⁻¹ - ((n : ℝ))⁻¹ =
                  1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
                have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
                field_simp [hn1_pos.ne', hn_pos.ne']
                linarith
              rw [hdiff_inv]
              have hpoly : 2 * ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
                have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
                rw [hcast]
                nlinarith
              calc |χ n| / ((n : ℝ) * (n : ℝ) * (n : ℝ))
                  ≤ 1 / ((n : ℝ) * (n : ℝ) * (n : ℝ)) :=
                    div_le_div_of_nonneg_right hchi (by positivity)
                _ ≤ 1 / (2 * ((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
                    apply one_div_le_one_div_of_le (by positivity)
                    nlinarith
                _ = 1 / 2 * (1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ))) := by ring
          _ = (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 2 N, ((((n - 1 : ℕ) : ℝ))⁻¹ - ((n : ℝ))⁻¹) := by
              rw [← Finset.mul_sum]
          _ ≤ (1 / 2 : ℝ) * 1 := by
              have hIcc_eq : Finset.Icc 2 N = Finset.Ioc 1 N := by
                ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
              rw [hIcc_eq, telescope_inv_Ioc N hN]
              have : (0 : ℝ) ≤ ((N : ℝ))⁻¹ := inv_nonneg.mpr N.cast_nonneg
              linarith
          _ = 1 / 2 := by ring
      have hneg_tail : -(1 / 2 : ℝ) ≤ ∑ n ∈ Finset.Icc 2 N, χ n / (n : ℝ) ^ (3 : ℝ) := by
        have habs :=
          (Finset.abs_sum_le_sum_abs (fun n => χ n / (n : ℝ) ^ (3 : ℝ)) (Finset.Icc 2 N)).trans htail
        linarith [(abs_le.mp habs).1]
      linarith
    have hge_lim : (1 / 2 : ℝ) ≤ f 3 :=
      ge_of_tendsto htsum (by filter_upwards [Filter.eventually_ge_atTop 1] with N hN; exact hge N hN)
    linarith
  by_contra hlt
  push Not at hlt
  have hf1_neg : f 1 < 0 := by
    dsimp only [f]
    simpa [Complex.ofReal_one] using hlt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f 1) (f 3) := ⟨hf1_neg.le, hf3_pos.le⟩
  have h13 : (1 : ℝ) ≤ 3 := by norm_num
  obtain ⟨s, hsIcc, hfs⟩ := intermediate_value_Icc h13 hf_cont.continuousOn h0_mem
  have hs1 : 1 < s := by
    rcases lt_or_eq_of_le hsIcc.1 with h | h
    · exact h
    · subst h; linarith
  exact hf_ne_zero s hs1 hfs

private lemma prod_prime_euler_lower {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 1 ≤ q →
      c * (q : ℝ) ^ (-δ) ≤ ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
  let P : ℕ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 2
  let S0 : Finset ℕ := (Finset.range P).filter Nat.Prime
  let c : ℝ := ∏ p ∈ S0, (1 - 1 / (p : ℝ))
  have hfac_pos : ∀ p : ℕ, p.Prime → 0 < 1 - 1 / (p : ℝ) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have h1 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hfac_le_one : ∀ p : ℕ, p.Prime → 1 - 1 / (p : ℝ) ≤ 1 := by
    intro p _hp
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith
  have hc_pos : 0 < c := Finset.prod_pos fun p hp => hfac_pos p (Finset.mem_filter.mp hp).2
  refine ⟨c, hc_pos, fun q hq => ?_⟩
  let S1 : Finset ℕ := q.primeFactors.filter (· < P)
  let S2 : Finset ℕ := q.primeFactors.filter (fun p => ¬ p < P)
  have hsplit : ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) =
      (∏ p ∈ S1, (1 - 1 / (p : ℝ))) * (∏ p ∈ S2, (1 - 1 / (p : ℝ))) :=
    (Finset.prod_filter_mul_prod_filter_not q.primeFactors (· < P)
      (fun p => 1 - 1 / (p : ℝ))).symm
  rw [hsplit]
  have hS1_sub : S1 ⊆ S0 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpq, hpP⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpP, Nat.prime_of_mem_primeFactors hpq⟩
  have hS1_ge : c ≤ ∏ p ∈ S1, (1 - 1 / (p : ℝ)) := by
    dsimp only [c]
    rw [← Finset.prod_sdiff hS1_sub]
    have hcompl_le : ∏ p ∈ S0 \ S1, (1 - 1 / (p : ℝ)) ≤ 1 := by
      have haux : ∀ s : Finset ℕ, (∀ p ∈ s, 0 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1) →
          ∏ p ∈ s, (1 - 1 / (p : ℝ)) ≤ 1 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => intro _; simp
        | cons a s ha ih =>
            intro h
            rw [Finset.prod_cons]
            have ha' := h a (Finset.mem_cons_self a s)
            have hs' := ih (fun p hp => h p (Finset.mem_cons_of_mem hp))
            nlinarith
      refine haux (S0 \ S1) fun p hp => ?_
      have hprime : p.Prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      exact ⟨(hfac_pos p hprime).le, hfac_le_one p hprime⟩
    have hS1_nonneg : 0 ≤ ∏ p ∈ S1, (1 - 1 / (p : ℝ)) :=
      Finset.prod_nonneg fun p hp =>
        (hfac_pos p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)).le
    exact mul_le_of_le_one_left hS1_nonneg hcompl_le
  have hS2_ge : (q : ℝ) ^ (-δ) ≤ ∏ p ∈ S2, (1 - 1 / (p : ℝ)) := by
    have hterm : ∀ p ∈ S2, (p : ℝ) ^ (-δ) ≤ 1 - 1 / (p : ℝ) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpq, hpP⟩
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpq
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
      have hp_ge_P : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
        have h1 : P ≤ p := Nat.le_of_not_lt hpP
        have h2 : (2 : ℝ) ^ (1 / δ) ≤ (⌈(2 : ℝ) ^ (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
        have h3 : (⌈(2 : ℝ) ^ (1 / δ)⌉₊ : ℝ) ≤ (P : ℝ) := by
          dsimp only [P]; exact_mod_cast Nat.le_add_right _ 2
        have h4 : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1
        linarith
      have hp_rpow : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        have h1 :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hp_ge_P hδ.le
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hδ.ne',
          Real.rpow_one] at h1
        exact h1
      have hinv : (p : ℝ) ^ (-δ) ≤ 1 / 2 := by
        rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ p)]
        have : (((p : ℝ) ^ δ))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp_rpow
        simpa [one_div] using this
      have h1p : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hprod_ge : ∏ p ∈ S2, (p : ℝ) ^ (-δ) ≤ ∏ p ∈ S2, (1 - 1 / (p : ℝ)) :=
      real_prod_le_prod S2 (fun p => (p : ℝ) ^ (-δ)) (fun p => 1 - 1 / (p : ℝ))
        (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _) hterm
    have hprod_eq : ∏ p ∈ S2, (p : ℝ) ^ (-δ) = (∏ p ∈ S2, (p : ℝ)) ^ (-δ) :=
      real_prod_rpow S2 (fun p => (p : ℝ)) (fun p _ => Nat.cast_nonneg p) (-δ)
    have hprod_dvd : (∏ p ∈ S2, p) ∣ q := by
      have h1 : (∏ p ∈ S2, p) ∣ (∏ p ∈ q.primeFactors, p) :=
        Finset.prod_dvd_prod_of_subset S2 q.primeFactors id (Finset.filter_subset _ _)
      exact h1.trans (Nat.prod_primeFactors_dvd q)
    have hprod_le_q : ∏ p ∈ S2, (p : ℝ) ≤ (q : ℝ) := by
      have hnat : ∏ p ∈ S2, p ≤ q := Nat.le_of_dvd (by omega) hprod_dvd
      rw [← Nat.cast_prod]
      exact_mod_cast hnat
    have hprod_pos : (0 : ℝ) < ∏ p ∈ S2, (p : ℝ) :=
      Finset.prod_pos fun p hp => by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    have hq_rpow : (q : ℝ) ^ (-δ) ≤ (∏ p ∈ S2, (p : ℝ)) ^ (-δ) :=
      Real.rpow_le_rpow_of_nonpos hprod_pos hprod_le_q (by linarith)
    linarith
  exact mul_le_mul hS1_ge hS2_ge (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    (Finset.prod_nonneg fun p hp =>
      (hfac_pos p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)).le)

end Conjectures.Goldbach.Siegel1935L1ChiLowerBoundAux

theorem Conjectures.Goldbach.Siegel1935L1ChiLowerBound : (letI := Classical.propDecidable;
∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 < C ∧
    ∀ q : ℕ, 3 ≤ q →
      ∀ χ : ℕ → ℝ,
        χ 1 = 1 →
        (∀ m n : ℕ, χ (m * n) = χ m * χ n) →
        (∀ n : ℕ, χ (n + q) = χ n) →
        (∀ n : ℕ, Nat.Coprime n q → χ n = 1 ∨ χ n = -1) →
        (∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) →
        (∃ n : ℕ, Nat.Coprime n q ∧ χ n = -1) →
        ∀ L : ℝ,
          Filter.Tendsto
            (fun N : ℕ => Finset.sum (Finset.Icc 1 N) (fun n => χ n / (n : ℝ)))
            Filter.atTop (nhds L) →
          C * (q : ℝ) ^ (-ε) ≤ L) := by
  intro ε hε
  let ε' : ℝ := min (ε / 2) 1
  have hε'_pos : 0 < ε' := lt_min (by linarith) zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le_half : ε' ≤ ε / 2 := min_le_left _ _
  obtain ⟨c₁, hc₁, hsiegel⟩ :=
    Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.LargePrimeGaps.quadratic_siegel
      hε'_pos hε'_le1
  obtain ⟨c₂, hc₂, heuler⟩ :=
    Conjectures.Goldbach.Siegel1935L1ChiLowerBoundAux.prod_prime_euler_lower
      (show 0 < ε / 2 by linarith)
  refine ⟨c₁ * (2 : ℝ) ^ (-ε') * c₂, by positivity, ?_⟩
  intro q hq χ h1 hmul hper hpm hzero hneg L hL
  have : NeZero q := ⟨by omega⟩
  set ψ := Conjectures.Goldbach.Siegel1935L1ChiLowerBoundAux.toDirichletChar hq h1 hmul hper hzero
  have hψ_ne : ψ ≠ 1 :=
    Conjectures.Goldbach.Siegel1935L1ChiLowerBoundAux.toDirichletChar_ne_one
      hq h1 hmul hper hzero hneg
  have hψ_sq : ψ ^ 2 = 1 :=
    Conjectures.Goldbach.Siegel1935L1ChiLowerBoundAux.toDirichletChar_sq_eq_one
      hq h1 hmul hper hpm hzero
  have hL_eq : ψ.LFunction 1 = (L : ℂ) :=
    Conjectures.Goldbach.Siegel1935L1ChiLowerBoundAux.LFunction_one_eq_ofReal
      hq h1 hmul hper hpm hzero hneg hL
  have hL_nonneg : 0 ≤ L := by
    have hre :=
      Conjectures.Goldbach.Siegel1935L1ChiLowerBoundAux.LFunction_one_re_nonneg
        hq h1 hmul hper hpm hzero hneg
    simpa [ψ, hL_eq] using hre
  have hnorm_L : ‖ψ.LFunction 1‖ = L := by
    rw [hL_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL_nonneg]
  set q₀ := ψ.conductor
  set ψ₀ := ψ.primitiveCharacter
  have : NeZero q₀ := ⟨ψ.conductor_ne_zero⟩
  have hψ₀_prim : ψ₀.IsPrimitive := ψ.primitiveCharacter_isPrimitive
  have hψ₀_ne : ψ₀ ≠ 1 := by
    intro h
    apply hψ_ne
    have h' : ψ.primitiveCharacter = 1 := h
    rw [← DirichletCharacter.changeLevel_primitiveCharacter ψ, h',
      DirichletCharacter.changeLevel_one]
  have hψ₀_sq : ψ₀ ^ 2 = 1 :=
    DirichletCharacter.changeLevel_injective ψ.conductor_dvd_level (by
      rw [map_pow, map_one, DirichletCharacter.changeLevel_primitiveCharacter, hψ_sq])
  have hchange : ψ.LFunction 1 =
      ψ₀.LFunction 1 *
        ∏ p ∈ q.primeFactors, (1 - ψ₀ (p : ZMod q₀) * (p : ℂ) ^ (-(1 : ℂ))) := by
    have h := DirichletCharacter.LFunction_changeLevel ψ.conductor_dvd_level ψ₀ (s := 1)
      (Or.inl hψ₀_ne)
    rwa [DirichletCharacter.changeLevel_primitiveCharacter] at h
  have hnorm_prod : ‖ψ.LFunction 1‖ =
      ‖ψ₀.LFunction 1‖ *
        ∏ p ∈ q.primeFactors, ‖1 - ψ₀ (p : ZMod q₀) * (p : ℂ) ^ (-(1 : ℂ))‖ := by
    rw [hchange, norm_mul, norm_prod]
  have hprod_ge : ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) ≤
      ∏ p ∈ q.primeFactors, ‖1 - ψ₀ (p : ZMod q₀) * (p : ℂ) ^ (-(1 : ℂ))‖ := by
    refine Conjectures.Goldbach.Siegel1935L1ChiLowerBoundAux.real_prod_le_prod
      q.primeFactors
      (fun p => 1 - 1 / (p : ℝ))
      (fun p => ‖1 - ψ₀ (p : ZMod q₀) * (p : ℂ) ^ (-(1 : ℂ))‖) ?_ ?_
    · intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    · intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      have hterm_norm : ‖ψ₀ (p : ZMod q₀) * (p : ℂ) ^ (-(1 : ℂ))‖ ≤ 1 / (p : ℝ) := by
        rw [norm_mul, Complex.cpow_neg_one, norm_inv, Complex.norm_natCast]
        have h1' : ‖ψ₀ (p : ZMod q₀)‖ ≤ 1 := ψ₀.norm_le_one _
        calc ‖ψ₀ (p : ZMod q₀)‖ * ((p : ℝ))⁻¹
            ≤ 1 * ((p : ℝ))⁻¹ := mul_le_mul_of_nonneg_right h1' (inv_nonneg.mpr hp_pos.le)
          _ = 1 / (p : ℝ) := by rw [one_mul, one_div]
      have hrev := norm_sub_norm_le (1 : ℂ) (ψ₀ (p : ZMod q₀) * (p : ℂ) ^ (-(1 : ℂ)))
      rw [norm_one] at hrev
      linarith
  have hprim_lb : c₁ * ((q₀ : ℝ) + 1) ^ (-ε') ≤ ‖ψ₀.LFunction 1‖ :=
    hsiegel q₀ ψ₀ hψ₀_prim hψ₀_ne hψ₀_sq
  have hq₀_le_q : q₀ ≤ q := Nat.le_of_dvd (by omega) ψ.conductor_dvd_level
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0_pos : (0 : ℝ) < (q₀ : ℝ) + 1 := by positivity
  have hq_rpow1 : (2 : ℝ) ^ (-ε') * (q : ℝ) ^ (-(ε / 2)) ≤ ((q₀ : ℝ) + 1) ^ (-ε') := by
    have hsum_le : (q₀ : ℝ) + 1 ≤ 2 * (q : ℝ) := by
      have : (q₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq₀_le_q
      linarith
    calc (2 : ℝ) ^ (-ε') * (q : ℝ) ^ (-(ε / 2))
        ≤ (2 : ℝ) ^ (-ε') * (q : ℝ) ^ (-ε') := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
          exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
      _ = (2 * (q : ℝ)) ^ (-ε') :=
          (Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ q)).symm
      _ ≤ ((q₀ : ℝ) + 1) ^ (-ε') :=
          Real.rpow_le_rpow_of_nonpos hq0_pos hsum_le (by linarith)
  have hprim_lb' : c₁ * (2 : ℝ) ^ (-ε') * (q : ℝ) ^ (-(ε / 2)) ≤ ‖ψ₀.LFunction 1‖ := by
    calc c₁ * (2 : ℝ) ^ (-ε') * (q : ℝ) ^ (-(ε / 2))
        = c₁ * ((2 : ℝ) ^ (-ε') * (q : ℝ) ^ (-(ε / 2))) := by ring
      _ ≤ c₁ * ((q₀ : ℝ) + 1) ^ (-ε') := mul_le_mul_of_nonneg_left hq_rpow1 hc₁.le
      _ ≤ ‖ψ₀.LFunction 1‖ := hprim_lb
  have heuler_lb : c₂ * (q : ℝ) ^ (-(ε / 2)) ≤
      ∏ p ∈ q.primeFactors, ‖1 - ψ₀ (p : ZMod q₀) * (p : ℂ) ^ (-(1 : ℂ))‖ :=
    (heuler q (by omega)).trans hprod_ge
  have hrpow_mul : (q : ℝ) ^ (-(ε / 2)) * (q : ℝ) ^ (-(ε / 2)) = (q : ℝ) ^ (-ε) := by
    rw [← Real.rpow_add (by linarith : (0 : ℝ) < (q : ℝ))]
    congr 1; ring
  calc c₁ * (2 : ℝ) ^ (-ε') * c₂ * (q : ℝ) ^ (-ε)
      = (c₁ * (2 : ℝ) ^ (-ε') * (q : ℝ) ^ (-(ε / 2))) * (c₂ * (q : ℝ) ^ (-(ε / 2))) := by
        rw [← hrpow_mul]; ring
    _ ≤ ‖ψ₀.LFunction 1‖ *
          ∏ p ∈ q.primeFactors, ‖1 - ψ₀ (p : ZMod q₀) * (p : ℂ) ^ (-(1 : ℂ))‖ :=
        mul_le_mul hprim_lb' heuler_lb (by positivity) (norm_nonneg _)
    _ = ‖ψ.LFunction 1‖ := hnorm_prod.symm
    _ = L := hnorm_L
