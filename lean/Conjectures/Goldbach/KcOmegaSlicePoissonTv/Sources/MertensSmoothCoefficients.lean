import Mathlib

-- Source: KcOmegaSieveMoment by vege114514.
section
namespace KcOmegaSieveMomentAux

open scoped BigOperators
open Polynomial

private def coeffNonneg (P : Polynomial ℝ) : Prop :=
  ∀ k : ℕ, 0 ≤ P.coeff k

private def coeffLeUpto (N : ℕ) (P Q : Polynomial ℝ) : Prop :=
  ∀ k : ℕ, k ≤ N → P.coeff k ≤ Q.coeff k

private lemma coeffNonneg_one : coeffNonneg (1 : Polynomial ℝ) := by
  intro k
  by_cases hk : k = 0
  · subst hk; simp
  · simp [Polynomial.coeff_one, hk]

private lemma coeffNonneg_mul {P Q : Polynomial ℝ} (hP : coeffNonneg P) (hQ : coeffNonneg Q) :
    coeffNonneg (P * Q) := by
  intro k
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * Q.coeff b) k]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hP i) (hQ (k - i))

private lemma coeffLeUpto_mul {N : ℕ} {P₁ P₂ Q₁ Q₂ : Polynomial ℝ}
    (_hP₁ : coeffNonneg P₁) (hP₂ : coeffNonneg P₂) (hQ₁ : coeffNonneg Q₁)
    (h₁ : coeffLeUpto N P₁ Q₁) (h₂ : coeffLeUpto N P₂ Q₂) :
    coeffLeUpto N (P₁ * P₂) (Q₁ * Q₂) := by
  intro k hk
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P₁.coeff a * P₂.coeff b) k,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Q₁.coeff a * Q₂.coeff b) k]
  apply Finset.sum_le_sum
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact mul_le_mul (h₁ i (by omega)) (h₂ (k - i) (by omega)) (hP₂ (k - i)) (hQ₁ i)

private lemma coeffNonneg_prod {ι : Type*} (S : Finset ι) (f : ι → Polynomial ℝ)
    (hf : ∀ i ∈ S, coeffNonneg (f i)) : coeffNonneg (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using coeffNonneg_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeffNonneg_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma coeffLeUpto_prod {ι : Type*} (N : ℕ) (S : Finset ι) (f g : ι → Polynomial ℝ)
    (hf : ∀ i ∈ S, coeffNonneg (f i)) (hg : ∀ i ∈ S, coeffNonneg (g i))
    (hle : ∀ i ∈ S, coeffLeUpto N (f i) (g i)) :
    coeffLeUpto N (∏ i ∈ S, f i) (∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k _
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact coeffLeUpto_mul
      (hf a (Finset.mem_insert_self a s))
      (coeffNonneg_prod s f fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (hg a (Finset.mem_insert_self a s))
      (hle a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hg i (Finset.mem_insert_of_mem hi))
          (fun i hi => hle i (Finset.mem_insert_of_mem hi)))

private lemma coeff_finset_sum {ι : Type*} (S : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ S, f i).coeff k = ∑ i ∈ S, (f i).coeff k := by
  simp

private noncomputable def truncExp (x : ℝ) (N : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.C (x ^ k / (k.factorial : ℝ)) * Polynomial.X ^ k

private lemma truncExp_coeff (x : ℝ) (N k : ℕ) :
    (truncExp x N).coeff k = if k ≤ N then x ^ k / (k.factorial : ℝ) else 0 := by
  unfold truncExp
  rw [coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ N
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk.symm]
    · intro hkmem; exfalso; exact hkmem (Finset.mem_range.mpr (by omega))
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro b hb
    have hbN : b ≤ N := by
      have := Finset.mem_range.mp hb
      omega
    have hbk : k ≠ b := by omega
    simp [hbk]

private lemma coeffNonneg_truncExp {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    coeffNonneg (truncExp x N) := by
  intro k
  rw [truncExp_coeff]
  split_ifs
  · positivity
  · exact le_rfl

private lemma truncExp_mul_coeff (x y : ℝ) (N k : ℕ) (hk : k ≤ N) :
    ((truncExp x N) * (truncExp y N)).coeff k = (x + y) ^ k / (k.factorial : ℝ) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    (truncExp x N).coeff a * (truncExp y N).coeff b) k]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (truncExp x N).coeff i * (truncExp y N).coeff (k - i) =
        ((k.choose i : ℝ) * x ^ i * y ^ (k - i)) / (k.factorial : ℝ) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [truncExp_coeff, truncExp_coeff, ite_eq_left (by omega), ite_eq_left (by omega)]
    have hch : (k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have hif : (i.factorial : ℝ) ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    have hkjf : ((k - i).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    calc
      x ^ i * y ^ (k - i) * (k.factorial : ℝ)
          = x ^ i * y ^ (k - i) * ((k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ)) := by
            rw [hch]
      _ = x ^ i * (i.factorial : ℝ) * y ^ (k - i) * ((k - i).factorial : ℝ) * (k.choose i : ℝ) := by
            ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, add_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma prod_truncExp_coeff {ι : Type*} (S : Finset ι) (x : ι → ℝ) (N : ℕ) :
    ∀ k : ℕ, k ≤ N →
      (∏ i ∈ S, truncExp (x i) N).coeff k = (∑ i ∈ S, x i) ^ k / (k.factorial : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k _
    by_cases hk : k = 0
    · subst hk; simp
    · simp [Polynomial.coeff_one, hk]
  | insert a s ha ih =>
    intro k hk
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (truncExp (x a) N).coeff i * (∏ m ∈ s, truncExp (x m) N).coeff j) k]
    have hcongr : ∀ i ∈ Finset.range (k + 1),
        (truncExp (x a) N).coeff i * (∏ m ∈ s, truncExp (x m) N).coeff (k - i) =
          (truncExp (x a) N).coeff i * (truncExp (∑ m ∈ s, x m) N).coeff (k - i) := by
      intro i _
      have hj : k - i ≤ N := by omega
      rw [ih (k - i) hj, truncExp_coeff (∑ m ∈ s, x m) N (k - i), ite_eq_left hj]
    rw [Finset.sum_congr rfl hcongr,
      ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (truncExp (x a) N).coeff i * (truncExp (∑ m ∈ s, x m) N).coeff j) k,
      ← Polynomial.coeff_mul, truncExp_mul_coeff _ _ N k hk]

private lemma coeff_prod_eq_sum_pi {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (P : ι → Polynomial ℝ) (r : ℕ) :
    (∏ i ∈ S, P i).coeff r =
      ∑ e ∈ (Fintype.piFinset fun _ : S => Finset.range (r + 1)).filter
          (fun e => ∑ i : S, e i = r),
        ∏ i : S, (P i.1).coeff (e i) := by
  induction S using Finset.induction_on generalizing r with
  | empty =>
    by_cases hr : r = 0
    · subst hr
      simp
    · rw [Finset.prod_empty, Polynomial.coeff_one, ite_eq_right hr]
      symm
      apply Finset.sum_eq_zero
      intro e he
      exfalso
      have hsum := (Finset.mem_filter.mp he).2
      simp at hsum
      exact hr hsum.symm
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k m => (P a).coeff k * (∏ i ∈ s, P i).coeff m) r]
    have hstep : ∑ k ∈ Finset.range (r + 1), (P a).coeff k * (∏ i ∈ s, P i).coeff (r - k) =
        ∑ k ∈ Finset.range (r + 1),
          ∑ e ∈ (Fintype.piFinset fun _ : s => Finset.range (r - k + 1)).filter
              (fun e => ∑ i : s, e i = r - k),
            (P a).coeff k * ∏ i : s, (P i.1).coeff (e i) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [ih (r - k), Finset.mul_sum]
    rw [hstep, Finset.sum_sigma']
    symm
    refine Finset.sum_nbij'
      (fun e => (⟨e ⟨a, Finset.mem_insert_self a s⟩,
        fun i : s => e ⟨i.1, Finset.mem_insert_of_mem i.2⟩⟩ : Σ _ : ℕ, s → ℕ))
      (fun p => fun i : ↥(insert a s) =>
        if h : i.1 = a then p.1 else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro e he
      have hsum : ∑ i : ↥(insert a s), e i = r := (Finset.mem_filter.mp he).2
      have hsplit : e ⟨a, Finset.mem_insert_self a s⟩ +
          ∑ i : s, e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ = r := by
        rw [← hsum]
        have hL : ∑ i : ↥(insert a s), e i =
            ∑ x ∈ insert a s, (if hx : x ∈ insert a s then e ⟨x, hx⟩ else 0) := by
          rw [← Finset.sum_coe_sort (insert a s)]
          apply Finset.sum_congr rfl
          intro i _
          simp
        have hR : ∑ i : s, e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ =
            ∑ x ∈ s, (if hx : x ∈ insert a s then e ⟨x, hx⟩ else 0) := by
          rw [← Finset.sum_coe_sort s]
          apply Finset.sum_congr rfl
          intro i _
          rw [dite_eq_left (Finset.mem_insert_of_mem i.2)]
        rw [hL, hR, Finset.sum_insert ha, dite_eq_left (Finset.mem_insert_self a s)]
      have hfst_le : e ⟨a, Finset.mem_insert_self a s⟩ ≤ r := by omega
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), ?_⟩
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, ?_⟩
      · have hi_le : e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ ≤
            ∑ j : s, e ⟨j.1, Finset.mem_insert_of_mem j.2⟩ :=
          Finset.single_le_sum (f := fun j : s => e ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        dsimp only
        omega
      · dsimp only
        omega
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
      have hp1_le : p.1 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp1)
      have hp2_sum : ∑ i : s, p.2 i = r - p.1 := (Finset.mem_filter.mp hp2).2
      have htot : ∑ i : ↥(insert a s),
          (if h : i.1 = a then p.1 else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩) = r := by
        have hL : ∑ i : ↥(insert a s),
            (if h : i.1 = a then p.1 else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩) =
            ∑ x ∈ insert a s,
              (if hx : x ∈ insert a s then
                if h : x = a then p.1 else p.2 ⟨x, (Finset.mem_insert.mp hx).resolve_left h⟩
               else 0) := by
          rw [← Finset.sum_coe_sort (insert a s)]
          apply Finset.sum_congr rfl
          intro i _
          simp
        rw [hL, Finset.sum_insert ha, dite_eq_left (Finset.mem_insert_self a s), dite_eq_left rfl]
        have hR : ∑ x ∈ s,
            (if hx : x ∈ insert a s then
              if h : x = a then p.1 else p.2 ⟨x, (Finset.mem_insert.mp hx).resolve_left h⟩
             else 0) = ∑ i : s, p.2 i := by
          rw [← Finset.sum_coe_sort s]
          apply Finset.sum_congr rfl
          intro i _
          have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
          rw [dite_eq_left (Finset.mem_insert_of_mem i.2), dite_eq_right hne]
        rw [hR, hp2_sum]
        omega
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, htot⟩
      by_cases h : i.1 = a
      · rw [dite_eq_left h]; omega
      · rw [dite_eq_right h]
        have hi := Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp2).1
          ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩)
        omega
    · intro e _
      funext i
      by_cases h : i.1 = a
      · rw [dite_eq_left h]
        have hsub : i = ⟨a, Finset.mem_insert_self a s⟩ := Subtype.ext h
        rw [hsub]
      · rw [dite_eq_right h]
    · intro p _
      rcases p with ⟨k, f⟩
      refine Sigma.ext ?_ (heq_of_eq ?_)
      · simp
      · funext i
        have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
        simp [hne]
    · intro e _
      have hL : ∏ i : ↥(insert a s), (P i.1).coeff (e i) =
          ∏ x ∈ insert a s, (if hx : x ∈ insert a s then (P x).coeff (e ⟨x, hx⟩) else 1) := by
        rw [← Finset.prod_coe_sort (insert a s)]
        apply Finset.prod_congr rfl
        intro i _
        simp
      rw [hL, Finset.prod_insert ha, dite_eq_left (Finset.mem_insert_self a s)]
      congr 1
      rw [← Finset.prod_coe_sort s]
      apply Finset.prod_congr rfl
      intro i _
      rw [dite_eq_left (Finset.mem_insert_of_mem i.2)]

private lemma nat_factorial_div_le_pow (r m : ℕ) (hm : m ≤ r) :
    (r.factorial : ℝ) / ((r - m).factorial : ℝ) ≤ (r : ℝ) ^ m := by
  induction m with
  | zero =>
    have hpos : (r.factorial : ℝ) ≠ 0 := by positivity
    simp [hpos]
  | succ m ih =>
    have hm' : m ≤ r := by omega
    have hfac : ((r - m).factorial : ℝ) = ((r - m : ℕ) : ℝ) * (((r - (m + 1)).factorial : ℝ)) := by
      have hsub : r - m = (r - (m + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
      push_cast
      ring
    have hpos1 : (0 : ℝ) < ((r - (m + 1)).factorial : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((r - m : ℕ) : ℝ) := by
      have : 0 < r - m := by omega
      exact_mod_cast this
    have hstep : (r.factorial : ℝ) / (((r - (m + 1)).factorial : ℝ)) =
        ((r.factorial : ℝ) / ((r - m).factorial : ℝ)) * ((r - m : ℕ) : ℝ) := by
      rw [hfac]
      field_simp
    rw [hstep, pow_succ]
    have hle_r : ((r - m : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r m
    exact mul_le_mul (ih hm') hle_r hpos2.le (by positivity)

private lemma geom_tail_le_exp {x θ : ℝ} (hx0 : 0 ≤ x) (hxθ : x ≤ θ) (hθ1 : θ < 1) (N : ℕ) :
    1 + ∑ k ∈ Finset.Icc 2 N, x ^ k ≤ Real.exp (x ^ 2 / (1 - θ)) := by
  have h1θ : 0 < 1 - θ := by linarith
  have h1x : 0 < 1 - x := by linarith
  have hsum : ∑ k ∈ Finset.Icc 2 N, x ^ k ≤ x ^ 2 / (1 - x) := by
    by_cases hN : N < 2
    · have : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty]
      positivity
    · have hrew : ∑ k ∈ Finset.Icc 2 N, x ^ k = x ^ 2 * ∑ j ∈ Finset.range (N - 1), x ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun k => k - 2) (fun j => j + 2) ?_ ?_ ?_ ?_ ?_
        · intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨hk2, hkN⟩
          exact Finset.mem_range.mpr (by omega)
        · intro j hj
          have hjN := Finset.mem_range.mp hj
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k hk
          have := (Finset.mem_Icc.mp hk).1
          omega
        · intro j _
          omega
        · intro k hk
          have hk2 := (Finset.mem_Icc.mp hk).1
          rw [← pow_add]
          congr 1
          omega
      rw [hrew, geom_sum_eq (by linarith : x ≠ 1)]
      have hnum : (x ^ (N - 1) - 1) / (x - 1) = (1 - x ^ (N - 1)) / (1 - x) := by
        have hx1 : x - 1 ≠ 0 := by linarith
        have h1x' : 1 - x ≠ 0 := by linarith
        field_simp [hx1, h1x']
        ring
      rw [hnum]
      have hpow0 : 0 ≤ x ^ (N - 1) := pow_nonneg hx0 _
      have hdiv : (1 - x ^ (N - 1)) / (1 - x) ≤ 1 / (1 - x) :=
        div_le_div_of_nonneg_right (by linarith) h1x.le
      calc
        x ^ 2 * ((1 - x ^ (N - 1)) / (1 - x)) ≤ x ^ 2 * (1 / (1 - x)) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = x ^ 2 / (1 - x) := by ring
  have hden : x ^ 2 / (1 - x) ≤ x ^ 2 / (1 - θ) :=
    div_le_div_of_nonneg_left (by positivity) h1θ (by linarith)
  calc
    1 + ∑ k ∈ Finset.Icc 2 N, x ^ k ≤ 1 + x ^ 2 / (1 - θ) := by linarith
    _ = x ^ 2 / (1 - θ) + 1 := by ring
    _ ≤ Real.exp (x ^ 2 / (1 - θ)) := Real.add_one_le_exp _

private lemma cardFactors_prod {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ S, f i ≠ 0) :
    ArithmeticFunction.cardFactors (∏ i ∈ S, f i) = ∑ i ∈ S, ArithmeticFunction.cardFactors (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)
    rw [ArithmeticFunction.cardFactors_mul ha0 hs0,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma cardFactors_eq_sum_factorization {d : ℕ} (hd : d ≠ 0) :
    ArithmeticFunction.cardFactors d = ∑ p ∈ d.primeFactors, d.factorization p := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd]
  rw [Finsupp.prod, Nat.support_factorization, cardFactors_prod]
  · apply Finset.sum_congr rfl
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [ArithmeticFunction.cardFactors_apply_prime_pow hpp]
  · intro p hp
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

private lemma single_prime_sqfree_le (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    coeffLeUpto N (1 + Polynomial.C x * Polynomial.X) (truncExp x N) := by
  intro k hk
  rw [truncExp_coeff, ite_eq_left hk]
  rcases k with _ | _ | k
  · simp
  · simp [Polynomial.coeff_one]
  · have hzero : (1 + Polynomial.C x * Polynomial.X).coeff (k + 2) = 0 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
      simp
    rw [hzero]
    positivity

private noncomputable def genOdd (x q : ℝ) (N : ℕ) : Polynomial ℝ :=
  1 + ∑ k ∈ Finset.Icc 1 N, Polynomial.C (x * q ^ (k - 1)) * Polynomial.X ^ k

private noncomputable def genTwo (q : ℝ) (N : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.C (q ^ k) * Polynomial.X ^ k

private noncomputable def tailPoly (q : ℝ) (N : ℕ) : Polynomial ℝ :=
  1 + ∑ k ∈ Finset.Icc 2 N, Polynomial.C (q ^ k) * Polynomial.X ^ k

private lemma genOdd_coeff (x q : ℝ) (N k : ℕ) :
    (genOdd x q N).coeff k =
      if k = 0 then 1 else if k ≤ N then x * q ^ (k - 1) else 0 := by
  unfold genOdd
  rw [Polynomial.coeff_add, Polynomial.coeff_one, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte]
    have hz : ∑ i ∈ Finset.Icc 1 N, (if (0 : ℕ) = i then x * q ^ (i - 1) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have := (Finset.mem_Icc.mp hi).1
      have : (0 : ℕ) ≠ i := by omega
      simp [this]
    linarith
  · simp only [hk0, ↓reduceIte, zero_add]
    by_cases hkN : k ≤ N
    · rw [ite_eq_left hkN, Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [hbk.symm]
      · intro hkm; exfalso; exact hkm (Finset.mem_Icc.mpr ⟨by omega, hkN⟩)
    · rw [ite_eq_right hkN]
      apply Finset.sum_eq_zero
      intro b hb
      have := (Finset.mem_Icc.mp hb).2
      have : k ≠ b := by omega
      simp [this]

private lemma genTwo_coeff (q : ℝ) (N k : ℕ) :
    (genTwo q N).coeff k = if k ≤ N then q ^ k else 0 := by
  unfold genTwo
  rw [coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hkN : k ≤ N
  · rw [ite_eq_left hkN, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk.symm]
    · intro hkm; exfalso; exact hkm (Finset.mem_range.mpr (by omega))
  · rw [ite_eq_right hkN]
    apply Finset.sum_eq_zero
    intro b hb
    have := Finset.mem_range.mp hb
    have : k ≠ b := by omega
    simp [this]

private lemma tailPoly_coeff (q : ℝ) (N k : ℕ) :
    (tailPoly q N).coeff k =
      if k = 0 then 1 else if 2 ≤ k ∧ k ≤ N then q ^ k else 0 := by
  unfold tailPoly
  rw [Polynomial.coeff_add, Polynomial.coeff_one, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte]
    have hz : ∑ i ∈ Finset.Icc 2 N, (if (0 : ℕ) = i then q ^ i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have := (Finset.mem_Icc.mp hi).1
      have : (0 : ℕ) ≠ i := by omega
      simp [this]
    linarith
  · simp only [hk0, ↓reduceIte, zero_add]
    by_cases hk : 2 ≤ k ∧ k ≤ N
    · rw [ite_eq_left hk, Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [hbk.symm]
      · intro hkm; exfalso; exact hkm (Finset.mem_Icc.mpr hk)
    · rw [ite_eq_right hk]
      apply Finset.sum_eq_zero
      intro b hb
      have hbi := Finset.mem_Icc.mp hb
      have : k ≠ b := by
        intro heq; subst heq; exact hk hbi
      simp [this]

private lemma coeffNonneg_genOdd {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (N : ℕ) :
    coeffNonneg (genOdd x q N) := by
  intro k
  rw [genOdd_coeff]
  split_ifs <;> positivity

private lemma coeffNonneg_genTwo {q : ℝ} (hq : 0 ≤ q) (N : ℕ) :
    coeffNonneg (genTwo q N) := by
  intro k
  rw [genTwo_coeff]
  split_ifs <;> positivity

private lemma coeffNonneg_tailPoly {q : ℝ} (hq : 0 ≤ q) (N : ℕ) :
    coeffNonneg (tailPoly q N) := by
  intro k
  rw [tailPoly_coeff]
  split_ifs <;> positivity

private lemma genOdd_le_truncExp_mul_tail {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (N : ℕ) :
    coeffLeUpto N (genOdd x q N) (truncExp x N * tailPoly q N) := by
  intro k hk
  rw [genOdd_coeff, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (truncExp x N).coeff a * (tailPoly q N).coeff b) k]
  rcases k with _ | _ | _ | k
  · simp [truncExp_coeff, tailPoly_coeff]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hk, Nat.sub_self, pow_zero,
      mul_one]
    have hle := Finset.single_le_sum
      (f := fun a => (truncExp x N).coeff a * (tailPoly q N).coeff (1 - a))
      (fun a _ => mul_nonneg (coeffNonneg_truncExp hx N a) (coeffNonneg_tailPoly hq N (1 - a)))
      (Finset.mem_range.mpr (by omega : 1 < 1 + 1))
    have hval : (truncExp x N).coeff 1 * (tailPoly q N).coeff (1 - 1) = x := by
      rw [Nat.sub_self, truncExp_coeff, tailPoly_coeff, ite_eq_left hk]
      simp
    linarith
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hk]
    norm_num
    have hsub : ({2, 0} : Finset ℕ) ⊆ Finset.range 3 := by decide
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun a _ _ => mul_nonneg (coeffNonneg_truncExp hx N a) (coeffNonneg_tailPoly hq N (2 - a)))
    rw [Finset.sum_pair (by decide : (2 : ℕ) ≠ 0)] at hle
    have hv1 : (truncExp x N).coeff 2 * (tailPoly q N).coeff (2 - 2) = x ^ 2 / 2 := by
      rw [Nat.sub_self, truncExp_coeff, tailPoly_coeff, ite_eq_left hk]
      simp [Nat.factorial]
    have hv2 : (truncExp x N).coeff 0 * (tailPoly q N).coeff (2 - 0) = q ^ 2 := by
      rw [Nat.sub_zero, truncExp_coeff, tailPoly_coeff, ite_eq_left (Nat.zero_le N)]
      simp [hk]
    rw [hv1, hv2] at hle
    nlinarith [sq_nonneg (x - q)]
  · have hk0 : k + 3 ≠ 0 := by omega
    rw [ite_eq_right hk0, ite_eq_left hk]
    have hle := Finset.single_le_sum
      (f := fun a => (truncExp x N).coeff a * (tailPoly q N).coeff (k + 3 - a))
      (fun a _ => mul_nonneg (coeffNonneg_truncExp hx N a) (coeffNonneg_tailPoly hq N (k + 3 - a)))
      (Finset.mem_range.mpr (by omega : 1 < k + 3 + 1))
    have hsub : k + 3 - 1 = k + 2 := by omega
    have hval : (truncExp x N).coeff 1 * (tailPoly q N).coeff (k + 3 - 1) = x * q ^ (k + 2) := by
      rw [hsub, truncExp_coeff, tailPoly_coeff, ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_left ⟨by omega, by omega⟩]
      simp
    rw [hsub]
    linarith

private lemma genTwo_le_truncExp_mul_tail {q : ℝ} (hq : 0 ≤ q) (N : ℕ) :
    coeffLeUpto N (genTwo q N) (truncExp q N * tailPoly q N) := by
  intro k hk
  rw [genTwo_coeff, ite_eq_left hk, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (truncExp q N).coeff a * (tailPoly q N).coeff b) k]
  rcases k with _ | _ | k
  · rw [Finset.sum_range_one, Nat.sub_self, truncExp_coeff, tailPoly_coeff,
      ite_eq_left (Nat.zero_le N), ite_eq_left rfl]
    norm_num
  · have hle := Finset.single_le_sum
      (f := fun a => (truncExp q N).coeff a * (tailPoly q N).coeff (1 - a))
      (fun a _ => mul_nonneg (coeffNonneg_truncExp hq N a) (coeffNonneg_tailPoly hq N (1 - a)))
      (Finset.mem_range.mpr (by omega : 1 < 1 + 1))
    have hval : (truncExp q N).coeff 1 * (tailPoly q N).coeff (1 - 1) = q := by
      rw [Nat.sub_self, truncExp_coeff, tailPoly_coeff, ite_eq_left hk]
      simp
    have hpow1 : q ^ (0 + 1) = q := by norm_num
    linarith
  · have hle := Finset.single_le_sum
      (f := fun a => (truncExp q N).coeff a * (tailPoly q N).coeff (k + 2 - a))
      (fun a _ => mul_nonneg (coeffNonneg_truncExp hq N a) (coeffNonneg_tailPoly hq N (k + 2 - a)))
      (Finset.mem_range.mpr (by omega : 0 < k + 2 + 1))
    have hval : (truncExp q N).coeff 0 * (tailPoly q N).coeff (k + 2 - 0) = q ^ (k + 2) := by
      rw [Nat.sub_zero, truncExp_coeff, tailPoly_coeff, ite_eq_left (Nat.zero_le N),
        ite_eq_right (by omega), ite_eq_left ⟨by omega, hk⟩]
      simp
    linarith

private lemma tailPoly_eval {q υ : ℝ} (N : ℕ) :
    (tailPoly q N).eval υ = 1 + ∑ k ∈ Finset.Icc 2 N, (q * υ) ^ k := by
  unfold tailPoly
  rw [Polynomial.eval_add, Polynomial.eval_one]
  congr 1
  rw [← Polynomial.coe_evalRingHom, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

private lemma coeff_mul_eval_le {Q : Polynomial ℝ} (hQ : coeffNonneg Q)
    {n υ : ℝ} (hn : 0 < n) (hυ : 0 < υ) (r' : ℕ) (hr' : (r' : ℝ) ≤ υ * n) :
    (truncExp n r' * Q).coeff r' ≤ n ^ r' / (r'.factorial : ℝ) * Q.eval υ := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (truncExp n r').coeff a * Q.coeff b) r']
  have hrew : ∑ k ∈ Finset.range (r' + 1), (truncExp n r').coeff (r' - k) * Q.coeff k =
      (n ^ r' / (r'.factorial : ℝ)) *
        ∑ k ∈ Finset.range (r' + 1),
          ((r'.factorial : ℝ) / ((r' - k).factorial : ℝ) / n ^ k) * Q.coeff k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkr : k ≤ r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [truncExp_coeff, ite_eq_left (by omega)]
    have hpow : n ^ r' = n ^ (r' - k) * n ^ k := by
      rw [← pow_add]
      congr 1
      omega
    have hrf : (r'.factorial : ℝ) ≠ 0 := by positivity
    have hnk : n ^ k ≠ 0 := by positivity
    have hsubf : ((r' - k).factorial : ℝ) ≠ 0 := by positivity
    rw [hpow]
    field_simp
  have hswap : ∑ x ∈ Finset.range (r' + 1), (truncExp n r').coeff x * Q.coeff (r' - x) =
      ∑ k ∈ Finset.range (r' + 1), (truncExp n r').coeff (r' - k) * Q.coeff k := by
    refine Finset.sum_nbij' (fun x => r' - x) (fun k => r' - k) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      exact Finset.mem_range.mpr (by omega)
    · intro k hk
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact Finset.mem_range.mpr (by omega)
    · intro x hx
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      omega
    · intro k hk
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      omega
    · intro x hx
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have h1 : r' - (r' - x) = x := by omega
      rw [h1]
  rw [hswap, hrew]
  have hsum_le : ∑ k ∈ Finset.range (r' + 1),
      ((r'.factorial : ℝ) / ((r' - k).factorial : ℝ) / n ^ k) * Q.coeff k ≤
      ∑ k ∈ Finset.range (r' + 1), Q.coeff k * υ ^ k := by
    apply Finset.sum_le_sum
    intro k hk
    have hkr : k ≤ r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfac := nat_factorial_div_le_pow r' k hkr
    have hratio : (r'.factorial : ℝ) / ((r' - k).factorial : ℝ) / n ^ k ≤ υ ^ k := by
      calc
        (r'.factorial : ℝ) / ((r' - k).factorial : ℝ) / n ^ k
            ≤ (r' : ℝ) ^ k / n ^ k := div_le_div_of_nonneg_right hfac (by positivity)
        _ = ((r' : ℝ) / n) ^ k := (div_pow _ _ _).symm
        _ ≤ υ ^ k := by
          apply pow_le_pow_left₀ (by positivity)
          exact (div_le_iff₀ hn).mpr hr'
    calc
      ((r'.factorial : ℝ) / ((r' - k).factorial : ℝ) / n ^ k) * Q.coeff k
          ≤ υ ^ k * Q.coeff k := mul_le_mul_of_nonneg_right hratio (hQ k)
      _ = Q.coeff k * υ ^ k := mul_comm _ _
  have heval_ge : ∑ k ∈ Finset.range (r' + 1), Q.coeff k * υ ^ k ≤ Q.eval υ := by
    rw [Polynomial.eval_eq_sum_range' (n := max (r' + 1) (Q.natDegree + 1)) (by omega)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (le_max_left _ _)
    · intro k _ _
      exact mul_nonneg (hQ k) (pow_nonneg hυ.le k)
  exact mul_le_mul_of_nonneg_left (hsum_le.trans heval_ge) (by positivity)

end KcOmegaSieveMomentAux

open KcOmegaSieveMomentAux in
theorem Conjectures.Goldbach.KcOmegaSieveMoment : (by
  classical
  exact
    ∀ (b : ℤ) (E : Finset ℕ) (κ : ℕ → ℝ) (n υ Θ' : ℝ) (r' : ℕ),
      let tp : ℕ → ℝ := fun p => if p = 2 then (if Odd b then 1/2 else 0) else if 2 < p ∧ ¬ ((p:ℤ) ∣ b) then ((p:ℝ)-1)/((p:ℝ)*((p:ℝ)-2)) else 0
      b ≠ 0 →
      (∀ p ∈ E, Nat.Prime p) →
      (Odd b → 2 ∈ E) →
      (∀ p ∈ E, 1 ≤ κ p) →
      0 < n →
      (∑ p ∈ E, tp p * κ p) ≤ n →
      let varpi : ℕ := if Even b then 0 else 1
      let r : ℕ := r' + varpi
      let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
      let rfun : ℕ → ℝ := fun d => if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d:ℤ)) then rho d else 0
      let D : (ℕ → ℝ) → ℝ := fun w => ∑ d ∈ Finset.range ((∏ p ∈ E, p^r) + 1), if ArithmeticFunction.cardFactors d = r ∧ (∀ p ∈ d.primeFactors, p ∈ E) then w d / (d:ℝ) * ∏ p ∈ d.primeFactors, κ p ^ (d.factorization p) else 0
      (D (fun d => (if Squarefree d then 1 else 0) * rfun d) ≤ (if Even b then 1 else κ 2 / 2) * n^r' / (Nat.factorial r' : ℝ)) ∧
      (0 < υ → 0 < Θ' → Θ' < 1 → (r' : ℝ) ≤ υ * n → (∀ p ∈ E, tp p ≠ 0 → κ p * υ ≤ Θ' * (p:ℝ)) →
        D rfun ≤ (if Even b then 1 else κ 2 / 2) * n^r' / (Nat.factorial r' : ℝ) * Real.exp (υ^2 / (1 - Θ') * ∑ p ∈ E, κ p ^ 2 / (p:ℝ)^2))) := by
  classical
  intro b E κ n υ Θ' r' tp hb hEprime h2E hκ1 hn0 hsum_le varpi r rho rfun D
  let Eodd : Finset ℕ := E.filter (fun p => 2 < p ∧ ¬ ((p : ℤ) ∣ b))
  let S : Finset ℕ := if Even b then Eodd else insert 2 Eodd
  have hS_sub : S ⊆ E := by
    intro p hp
    dsimp [S] at hp
    split_ifs at hp with hbe
    · exact (Finset.mem_filter.mp hp).1
    · rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact h2E (Int.not_even_iff_odd.mp hbe)
      · exact (Finset.mem_filter.mp hp').1
  have htp_nonneg : ∀ p ∈ E, 0 ≤ tp p := by
    intro p hp
    dsimp [tp]
    split_ifs with h2 hodd hgt
    · positivity
    · exact le_rfl
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      have hnum : 0 ≤ (p : ℝ) - 1 := by linarith
      have hden : 0 < (p : ℝ) * ((p : ℝ) - 2) := by nlinarith
      exact div_nonneg hnum hden.le
    · exact le_rfl
  have hx_nonneg : ∀ p ∈ E, 0 ≤ tp p * κ p := fun p hp =>
    mul_nonneg (htp_nonneg p hp) (by linarith [hκ1 p hp])
  have hsum_S_le : ∑ p ∈ S, tp p * κ p ≤ n :=
    (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun p hp _ => hx_nonneg p hp).trans hsum_le
  have hpref_nonneg : 0 ≤ (if Even b then (1 : ℝ) else κ 2 / 2) := by
    split_ifs with hbe
    · norm_num
    · have h2 := h2E (Int.not_even_iff_odd.mp hbe)
      linarith [hκ1 2 h2]
  have hterm_factor : ∀ d : ℕ, d ≠ 0 →
      (∀ p ∈ d.primeFactors, p ∈ E) →
      Nat.Coprime d (Int.natAbs b) →
      Even (b * (d : ℤ)) →
      (d.primeFactors ⊆ S) ∧
      (¬ Even b → 2 ∈ d.primeFactors) ∧
      (rho d / (d : ℝ) * ∏ p ∈ d.primeFactors, κ p ^ (d.factorization p) =
        (if Even b then (1 : ℝ) else κ 2 / 2) *
          ∏ p ∈ S,
            (if p = 2 then (κ 2 / 2) ^ (d.factorization 2 - 1)
             else if d.factorization p = 0 then 1
             else (tp p * κ p) * (κ p / (p : ℝ)) ^ (d.factorization p - 1))) := by
    intro d hd0 hdE hcop heven
    have hd_ndvd : ∀ p ∈ d.primeFactors, ¬ ((p : ℤ) ∣ b) := by
      intro p hp hdvd
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hpb : p ∣ Int.natAbs b := Int.natCast_dvd.mp hdvd
      have h1 : p ∣ Nat.gcd d (Int.natAbs b) := Nat.dvd_gcd hpd hpb
      rw [hcop.gcd_eq_one] at h1
      exact hpp.ne_one (Nat.dvd_one.mp h1)
    have h2_mem : ¬ Even b → 2 ∈ d.primeFactors := by
      intro hodd
      have hd_even : Even d := by
        have hbd : Even (b * (d : ℤ)) := heven
        rw [Int.even_mul] at hbd
        rcases hbd with hbe | hde
        · exact absurd hbe hodd
        · rcases hde with ⟨k, hk⟩
          exact ⟨Int.natAbs k, by omega⟩
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp hd_even, hd0⟩
    have hpf_sub : d.primeFactors ⊆ S := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpE : p ∈ E := hdE p hp
      have hpnd : ¬ ((p : ℤ) ∣ b) := hd_ndvd p hp
      dsimp [S]
      split_ifs with hbe
      · have hp2 : p ≠ 2 := by
          intro h2; subst h2
          rcases hbe with ⟨k, hk⟩
          exact hpnd ⟨k, by omega⟩
        exact Finset.mem_filter.mpr ⟨hpE, by have := hpp.two_le; omega, hpnd⟩
      · by_cases hp2 : p = 2
        · subst hp2; exact Finset.mem_insert_self 2 Eodd
        · exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨hpE, by have := hpp.two_le; omega, hpnd⟩)
    refine ⟨hpf_sub, h2_mem, ?_⟩
    have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ (d.factorization p) := by
      have hnat : d = ∏ p ∈ d.primeFactors, p ^ (d.factorization p) := by
        simpa [Finsupp.prod, Nat.support_factorization] using
          (Nat.prod_factorization_pow_eq_self hd0).symm
      conv_lhs => rw [hnat]
      push_cast
      rfl
    have hrho_eq : rho d = ∏ p ∈ d.primeFactors,
        (if p = 2 then (1 : ℝ) else ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      dsimp [rho]
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      by_cases hp2 : p = 2
      · subst hp2; simp
      · have hgt : 2 < p := by have := hpp.two_le; omega
        simp [hp2, hgt]
    have hlhs : rho d / (d : ℝ) * ∏ p ∈ d.primeFactors, κ p ^ (d.factorization p) =
        ∏ p ∈ d.primeFactors,
          ((if p = 2 then (1 : ℝ) else ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
            (κ p / (p : ℝ)) ^ (d.factorization p)) := by
      rw [hrho_eq, hd_prod, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p _
      rw [div_pow]
      ring
    rw [hlhs]
    have hS_prod : ∏ p ∈ d.primeFactors,
        ((if p = 2 then (1 : ℝ) else ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (κ p / (p : ℝ)) ^ (d.factorization p)) =
        ∏ p ∈ S,
          (if p ∈ d.primeFactors then
            (if p = 2 then (1 : ℝ) else ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
              (κ p / (p : ℝ)) ^ (d.factorization p)
           else 1) := by
      symm
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hpf_sub]
    rw [hS_prod]
    by_cases hbe : Even b
    · rw [ite_eq_left hbe, one_mul]
      apply Finset.prod_congr rfl
      intro p hpS
      have hpEodd : p ∈ Eodd := by simpa [S, hbe] using hpS
      rcases Finset.mem_filter.mp hpEodd with ⟨_, hgt, hpnd⟩
      have hpne2 : p ≠ 2 := by omega
      by_cases hpd : p ∈ d.primeFactors
      · have hepos : 1 ≤ d.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (by rwa [Nat.support_factorization]))
        have he0 : d.factorization p ≠ 0 := by omega
        rw [ite_eq_left hpd, ite_eq_right hpne2, ite_eq_right hpne2, ite_eq_right he0]
        have htp_val : tp p = ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 2)) := by
          dsimp [tp]
          rw [ite_eq_right hpne2, ite_eq_left ⟨hgt, hpnd⟩]
        rw [htp_val]
        have hpow : (κ p / (p : ℝ)) ^ (d.factorization p) =
            (κ p / (p : ℝ)) * (κ p / (p : ℝ)) ^ (d.factorization p - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [hpow]
        have hp0 : (p : ℝ) ≠ 0 := by positivity
        have hp20 : (p : ℝ) - 2 ≠ 0 := by
          have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
          linarith
        field_simp
      · have he0 : d.factorization p = 0 := by
          by_contra hne
          exact hpd (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
        rw [ite_eq_right hpd, ite_eq_right hpne2, ite_eq_left he0]
    · rw [ite_eq_right hbe]
      have h2not : 2 ∉ Eodd := by
        intro h2m
        have := (Finset.mem_filter.mp h2m).2.1
        omega
      have hS_eq : S = insert 2 Eodd := by simp [S, hbe]
      rw [hS_eq, Finset.prod_insert h2not, Finset.prod_insert h2not]
      have h2pf : 2 ∈ d.primeFactors := h2_mem hbe
      have h2pos : 1 ≤ d.factorization 2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (by rwa [Nat.support_factorization]))
      rw [ite_eq_left h2pf, ite_eq_left rfl, ite_eq_left rfl, one_mul, ← mul_assoc]
      have h2cast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
      rw [h2cast]
      have h2pow : (κ 2 / (2 : ℝ)) ^ (d.factorization 2) =
          (κ 2 / 2) * (κ 2 / 2) ^ (d.factorization 2 - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [h2pow]
      congr 1
      apply Finset.prod_congr rfl
      intro p hpEodd
      rcases Finset.mem_filter.mp hpEodd with ⟨_, hgt, hpnd⟩
      have hpne2 : p ≠ 2 := by omega
      by_cases hpd : p ∈ d.primeFactors
      · have hepos : 1 ≤ d.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (by rwa [Nat.support_factorization]))
        have he0 : d.factorization p ≠ 0 := by omega
        rw [ite_eq_left hpd, ite_eq_right hpne2, ite_eq_right hpne2, ite_eq_right he0]
        have htp_val : tp p = ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 2)) := by
          dsimp [tp]
          rw [ite_eq_right hpne2, ite_eq_left ⟨hgt, hpnd⟩]
        rw [htp_val]
        have hpow : (κ p / (p : ℝ)) ^ (d.factorization p) =
            (κ p / (p : ℝ)) * (κ p / (p : ℝ)) ^ (d.factorization p - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [hpow]
        have hp0 : (p : ℝ) ≠ 0 := by positivity
        have hp20 : (p : ℝ) - 2 ≠ 0 := by
          have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
          linarith
        field_simp
      · have he0 : d.factorization p = 0 := by
          by_contra hne
          exact hpd (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
        rw [ite_eq_right hpd, ite_eq_right hpne2, ite_eq_left he0]
  let phi : ℕ → (S → ℕ) := fun d p =>
    if p.1 = 2 then d.factorization 2 - 1 else d.factorization p.1
  have hphi_sum : ∀ d : ℕ, d ≠ 0 →
      ArithmeticFunction.cardFactors d = r →
      (∀ p ∈ d.primeFactors, p ∈ E) →
      Nat.Coprime d (Int.natAbs b) →
      Even (b * (d : ℤ)) →
      ∑ p : S, phi d p = r' := by
    intro d hd0 hcard hdE hcop heven
    have hfac := hterm_factor d hd0 hdE hcop heven
    have hpf_sub : d.primeFactors ⊆ S := hfac.1
    have h2_mem := hfac.2.1
    have htot : ∑ p ∈ S, d.factorization p = r := by
      rw [← hcard, cardFactors_eq_sum_factorization hd0]
      symm
      apply Finset.sum_subset hpf_sub
      intro p _ hpnot
      by_contra hne
      exact hpnot (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
    rw [← Finset.sum_coe_sort S] at htot
    by_cases hbe : Even b
    · have h2not : 2 ∉ S := by
        intro h2m
        have h2e : 2 ∈ Eodd := by simpa [S, hbe] using h2m
        have := (Finset.mem_filter.mp h2e).2.1
        omega
      have heq : ∑ p : S, phi d p = ∑ p : S, d.factorization p.1 := by
        apply Finset.sum_congr rfl
        intro p _
        have hne : p.1 ≠ 2 := fun h => h2not (h ▸ p.2)
        simp [phi, hne]
      rw [heq, htot]
      dsimp [r, varpi]
      rw [ite_eq_left hbe]
      omega
    · have h2S : 2 ∈ S := by simp [S, hbe]
      have h2pf : 2 ∈ d.primeFactors := h2_mem hbe
      have h2pos : 1 ≤ d.factorization 2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (by rwa [Nat.support_factorization]))
      let twoS : S := ⟨2, h2S⟩
      have hdiff : (∑ p : S, phi d p) + 1 = ∑ p : S, d.factorization p.1 := by
        have hsplit : ∀ f : S → ℕ, ∑ p : S, f p =
            f twoS + ∑ p ∈ Finset.univ.erase twoS, f p := fun f =>
          (Finset.add_sum_erase Finset.univ f (Finset.mem_univ twoS)).symm
        rw [hsplit (phi d), hsplit (fun p => d.factorization p.1)]
        have hrest : ∑ p ∈ Finset.univ.erase twoS, phi d p =
            ∑ p ∈ Finset.univ.erase twoS, d.factorization p.1 := by
          apply Finset.sum_congr rfl
          intro p hp
          have hne : p.1 ≠ 2 := by
            intro heq
            have : p = twoS := Subtype.ext heq
            exact (Finset.mem_erase.mp hp).1 this
          simp [phi, hne]
        rw [hrest]
        have hphi2 : phi d twoS = d.factorization 2 - 1 := by simp [phi, twoS]
        have hf2 : d.factorization twoS.1 = d.factorization 2 := rfl
        rw [hphi2, hf2]
        omega
      have htot' : ∑ p : S, d.factorization p.1 = r := htot
      rw [htot'] at hdiff
      dsimp [r, varpi] at hdiff
      rw [ite_eq_right hbe] at hdiff
      change (∑ p : S, phi d p) + 1 = r' + 1 at hdiff
      omega
  have hphi_inj : ∀ d₁ d₂ : ℕ,
      d₁ ≠ 0 → d₂ ≠ 0 →
      d₁.primeFactors ⊆ S → d₂.primeFactors ⊆ S →
      (¬ Even b → 2 ∈ d₁.primeFactors) → (¬ Even b → 2 ∈ d₂.primeFactors) →
      phi d₁ = phi d₂ → d₁ = d₂ := by
    intro d₁ d₂ hd1 hd2 hsub1 hsub2 h21 h22 hpeq
    have hfeq : d₁.factorization = d₂.factorization := by
      ext p
      by_cases hpS : p ∈ S
      · have hval : phi d₁ ⟨p, hpS⟩ = phi d₂ ⟨p, hpS⟩ := congrFun hpeq ⟨p, hpS⟩
        by_cases hp2 : p = 2
        · subst hp2
          have hbe : ¬ Even b := by
            intro hbe'
            have h2e : 2 ∈ Eodd := by simpa [S, hbe'] using hpS
            have := (Finset.mem_filter.mp h2e).2.1
            omega
          have h2m1 : 2 ∈ d₁.primeFactors := h21 hbe
          have h2m2 : 2 ∈ d₂.primeFactors := h22 hbe
          have hpos1 : 1 ≤ d₁.factorization 2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
            (by rwa [Nat.support_factorization]))
          have hpos2 : 1 ≤ d₂.factorization 2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
            (by rwa [Nat.support_factorization]))
          simp only [phi, ↓reduceIte] at hval
          omega
        · simpa [phi, hp2] using hval
      · have h1 : d₁.factorization p = 0 := by
          by_contra hne
          exact hpS (hsub1 (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne))
        have h2 : d₂.factorization p = 0 := by
          by_contra hne
          exact hpS (hsub2 (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne))
        rw [h1, h2]
    have h1 := Nat.prod_factorization_pow_eq_self hd1
    have h2 := Nat.prod_factorization_pow_eq_self hd2
    rw [← h1, ← h2, hfeq]
  constructor
  · let P1 : ℕ → Polynomial ℝ := fun p =>
      if p = 2 then 1 else 1 + Polynomial.C (tp p * κ p) * Polynomial.X
    have hP1_nonneg : ∀ p ∈ S, coeffNonneg (P1 p) := by
      intro p hp
      dsimp [P1]
      split_ifs with h2
      · exact coeffNonneg_one
      · intro k
        rcases k with _ | _ | k
        · simp
        · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
            one_ne_zero, ↓reduceIte, zero_add]
          exact hx_nonneg p (hS_sub hp)
        · have hz : (1 + Polynomial.C (tp p * κ p) * Polynomial.X).coeff (k + 2) = 0 := by
            rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
            simp
          rw [hz]
    have hD1_le : D (fun d => (if Squarefree d then 1 else 0) * rfun d) ≤
        (if Even b then (1 : ℝ) else κ 2 / 2) * (∏ p ∈ S, P1 p).coeff r' := by
      rw [coeff_prod_eq_sum_pi, Finset.mul_sum]
      let dom : Finset ℕ := (Finset.range ((∏ p ∈ E, p ^ r) + 1)).filter fun d =>
        d ≠ 0 ∧ ArithmeticFunction.cardFactors d = r ∧ (∀ p ∈ d.primeFactors, p ∈ E) ∧
          Squarefree d ∧ Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ))
      have hD_eq : D (fun d => (if Squarefree d then 1 else 0) * rfun d) =
          ∑ d ∈ dom, (if Even b then (1 : ℝ) else κ 2 / 2) * ∏ p : S, (P1 p.1).coeff (phi d p) := by
        dsimp [D]
        rw [← Finset.sum_filter]
        have hsub_eq :
            ∑ d ∈ (Finset.range ((∏ p ∈ E, p ^ r) + 1)).filter
              (fun d => ArithmeticFunction.cardFactors d = r ∧ ∀ p ∈ d.primeFactors, p ∈ E),
              ((if Squarefree d then (1 : ℝ) else 0) * rfun d) / (d : ℝ) *
                ∏ p ∈ d.primeFactors, κ p ^ (d.factorization p) =
            ∑ d ∈ dom, ((if Squarefree d then (1 : ℝ) else 0) * rfun d) / (d : ℝ) *
              ∏ p ∈ d.primeFactors, κ p ^ (d.factorization p) := by
          symm
          apply Finset.sum_subset
          · intro d hd
            rcases Finset.mem_filter.mp hd with ⟨hrg, _, hcf, hde, _, _, _⟩
            exact Finset.mem_filter.mpr ⟨hrg, hcf, hde⟩
          · intro d hd hnot
            rcases Finset.mem_filter.mp hd with ⟨hrg, hcf, hde⟩
            by_cases hd0 : d = 0
            · subst hd0; simp
            · by_cases hsq : Squarefree d
              · by_cases hce : Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ))
                · exfalso
                  exact hnot (Finset.mem_filter.mpr ⟨hrg, hd0, hcf, hde, hsq, hce.1, hce.2⟩)
                · simp [rfun, hce]
              · simp [hsq]
        rw [hsub_eq]
        apply Finset.sum_congr rfl
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨_, hd0, _, hde, hsq, hcop, heven⟩
        simp only [ite_eq_left hsq, one_mul, rfun, ite_eq_left (And.intro hcop heven)]
        rw [(hterm_factor d hd0 hde hcop heven).2.2]
        congr 1
        rw [← Finset.prod_coe_sort S]
        apply Finset.prod_congr rfl
        intro p _
        have hfac_le : d.factorization p.1 ≤ 1 := by
          by_contra hgt
          have h2le : 2 ≤ d.factorization p.1 := by omega
          have hpp : p.1.Prime := hEprime p.1 (hS_sub p.2)
          have hdvd : p.1 ^ 2 ∣ d := (hpp.pow_dvd_iff_le_factorization hd0).mpr h2le
          have hunit := hsq p.1 (by simpa [sq] using hdvd)
          exact hpp.ne_one (Nat.isUnit_iff.mp hunit)
        by_cases hp2 : p.1 = 2
        · have hsub0 : d.factorization 2 - 1 = 0 := by
            have : d.factorization 2 ≤ 1 := by simpa [hp2] using hfac_le
            omega
          simp [P1, phi, hp2, hsub0]
        · simp only [P1, phi, ite_eq_right hp2]
          by_cases he0 : d.factorization p.1 = 0
          · simp [he0]
          · have he1 : d.factorization p.1 = 1 := by omega
            simp [he1, Polynomial.coeff_one]
      rw [hD_eq]
      have hinj : Set.InjOn phi (dom : Set ℕ) := by
        intro d₁ hd1 d₂ hd2 hpeq
        rcases Finset.mem_filter.mp hd1 with ⟨_, h01, _, hde1, _, hc1, he1⟩
        rcases Finset.mem_filter.mp hd2 with ⟨_, h02, _, hde2, _, hc2, he2⟩
        have hf1 := hterm_factor d₁ h01 hde1 hc1 he1
        have hf2 := hterm_factor d₂ h02 hde2 hc2 he2
        exact hphi_inj d₁ d₂ h01 h02 hf1.1 hf2.1 hf1.2.1 hf2.2.1 hpeq
      have hmaps : dom.image phi ⊆
          (Fintype.piFinset fun _ : S => Finset.range (r' + 1)).filter (fun e => ∑ i : S, e i = r') := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨d, hd, rfl⟩
        rcases Finset.mem_filter.mp hd with ⟨_, hd0, hcf, hde, _, hcop, heven⟩
        have hsum := hphi_sum d hd0 hcf hde hcop heven
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, hsum⟩
        have hi := Finset.single_le_sum (f := phi d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      rw [← Finset.sum_image (f := fun e => (if Even b then (1 : ℝ) else κ 2 / 2) *
        ∏ p : S, (P1 p.1).coeff (e p)) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hmaps fun e _ _ =>
        mul_nonneg hpref_nonneg (Finset.prod_nonneg fun p _ => hP1_nonneg p.1 p.2 (e p))
    have hcoeff1 : (∏ p ∈ S, P1 p).coeff r' ≤ n ^ r' / (r'.factorial : ℝ) := by
      have hle_exp : coeffLeUpto r' (∏ p ∈ S, P1 p) (∏ p ∈ S, truncExp (tp p * κ p) r') := by
        apply coeffLeUpto_prod r' S P1 (fun p => truncExp (tp p * κ p) r') hP1_nonneg
        · intro p hp; exact coeffNonneg_truncExp (hx_nonneg p (hS_sub hp)) r'
        · intro p hp
          dsimp [P1]
          split_ifs with h2
          · intro k hk
            rw [truncExp_coeff, ite_eq_left hk]
            by_cases hk0 : k = 0
            · subst hk0; simp
            · simp [Polynomial.coeff_one, hk0]
              have := hx_nonneg p (hS_sub hp)
              positivity
          · exact single_prime_sqfree_le (tp p * κ p) (hx_nonneg p (hS_sub hp)) r'
      have h1 := hle_exp r' le_rfl
      rw [prod_truncExp_coeff S (fun p => tp p * κ p) r' r' le_rfl] at h1
      have hsum_nonneg : 0 ≤ ∑ p ∈ S, tp p * κ p :=
        Finset.sum_nonneg fun p hp => hx_nonneg p (hS_sub hp)
      have hpow : (∑ p ∈ S, tp p * κ p) ^ r' ≤ n ^ r' := pow_le_pow_left₀ hsum_nonneg hsum_S_le r'
      exact h1.trans (div_le_div_of_nonneg_right hpow (by positivity))
    calc
      D (fun d => (if Squarefree d then 1 else 0) * rfun d)
          ≤ (if Even b then (1 : ℝ) else κ 2 / 2) * (∏ p ∈ S, P1 p).coeff r' := hD1_le
      _ ≤ (if Even b then (1 : ℝ) else κ 2 / 2) * (n ^ r' / (r'.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hcoeff1 hpref_nonneg
      _ = (if Even b then (1 : ℝ) else κ 2 / 2) * n ^ r' / (r'.factorial : ℝ) := by ring
  · intro hυ0 hΘ0 hΘ1 hr'υ hκΘ
    let P2 : ℕ → Polynomial ℝ := fun p =>
      if p = 2 then genTwo (κ 2 / 2) r' else genOdd (tp p * κ p) (κ p / (p : ℝ)) r'
    have hq_nonneg : ∀ p ∈ S, 0 ≤ κ p / (p : ℝ) := fun p hp =>
      div_nonneg (by linarith [hκ1 p (hS_sub hp)]) (by positivity)
    have hP2_nonneg : ∀ p ∈ S, coeffNonneg (P2 p) := by
      intro p hp
      dsimp [P2]
      split_ifs with h2
      · subst h2; exact coeffNonneg_genTwo (hq_nonneg 2 hp) r'
      · exact coeffNonneg_genOdd (hx_nonneg p (hS_sub hp)) (hq_nonneg p hp) r'
    have hD2_le : D rfun ≤ (if Even b then (1 : ℝ) else κ 2 / 2) * (∏ p ∈ S, P2 p).coeff r' := by
      rw [coeff_prod_eq_sum_pi, Finset.mul_sum]
      let dom : Finset ℕ := (Finset.range ((∏ p ∈ E, p ^ r) + 1)).filter fun d =>
        d ≠ 0 ∧ ArithmeticFunction.cardFactors d = r ∧ (∀ p ∈ d.primeFactors, p ∈ E) ∧
          Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ))
      have hD_eq : D rfun =
          ∑ d ∈ dom, (if Even b then (1 : ℝ) else κ 2 / 2) * ∏ p : S, (P2 p.1).coeff (phi d p) := by
        dsimp [D]
        rw [← Finset.sum_filter]
        have hsub_eq :
            ∑ d ∈ (Finset.range ((∏ p ∈ E, p ^ r) + 1)).filter
              (fun d => ArithmeticFunction.cardFactors d = r ∧ ∀ p ∈ d.primeFactors, p ∈ E),
              rfun d / (d : ℝ) * ∏ p ∈ d.primeFactors, κ p ^ (d.factorization p) =
            ∑ d ∈ dom, rfun d / (d : ℝ) * ∏ p ∈ d.primeFactors, κ p ^ (d.factorization p) := by
          symm
          apply Finset.sum_subset
          · intro d hd
            rcases Finset.mem_filter.mp hd with ⟨hrg, _, hcf, hde, _, _⟩
            exact Finset.mem_filter.mpr ⟨hrg, hcf, hde⟩
          · intro d hd hnot
            rcases Finset.mem_filter.mp hd with ⟨hrg, hcf, hde⟩
            by_cases hd0 : d = 0
            · subst hd0; simp
            · by_cases hce : Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ))
              · exfalso
                exact hnot (Finset.mem_filter.mpr ⟨hrg, hd0, hcf, hde, hce.1, hce.2⟩)
              · simp [rfun, hce]
        rw [hsub_eq]
        apply Finset.sum_congr rfl
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨_, hd0, hcf, hde, hcop, heven⟩
        simp only [rfun, ite_eq_left (And.intro hcop heven)]
        rw [(hterm_factor d hd0 hde hcop heven).2.2]
        congr 1
        rw [← Finset.prod_coe_sort S]
        have hsum_d := hphi_sum d hd0 hcf hde hcop heven
        apply Finset.prod_congr rfl
        intro p _
        have hple : phi d p ≤ r' := by
          have := Finset.single_le_sum (f := phi d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
          omega
        by_cases hp2 : p.1 = 2
        · simp only [P2, phi, ite_eq_left hp2]
          rw [genTwo_coeff, ite_eq_left (by simpa [phi, hp2] using hple)]
        · simp only [P2, phi, ite_eq_right hp2]
          rw [genOdd_coeff]
          by_cases he0 : d.factorization p.1 = 0
          · simp [he0]
          · rw [ite_eq_right he0, ite_eq_right he0, ite_eq_left (by simpa [phi, hp2] using hple)]
      rw [hD_eq]
      have hinj : Set.InjOn phi (dom : Set ℕ) := by
        intro d₁ hd1 d₂ hd2 hpeq
        rcases Finset.mem_filter.mp hd1 with ⟨_, h01, _, hde1, hc1, he1⟩
        rcases Finset.mem_filter.mp hd2 with ⟨_, h02, _, hde2, hc2, he2⟩
        have hf1 := hterm_factor d₁ h01 hde1 hc1 he1
        have hf2 := hterm_factor d₂ h02 hde2 hc2 he2
        exact hphi_inj d₁ d₂ h01 h02 hf1.1 hf2.1 hf1.2.1 hf2.2.1 hpeq
      have hmaps : dom.image phi ⊆
          (Fintype.piFinset fun _ : S => Finset.range (r' + 1)).filter (fun e => ∑ i : S, e i = r') := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨d, hd, rfl⟩
        rcases Finset.mem_filter.mp hd with ⟨_, hd0, hcf, hde, hcop, heven⟩
        have hsum := hphi_sum d hd0 hcf hde hcop heven
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, hsum⟩
        have hi := Finset.single_le_sum (f := phi d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      rw [← Finset.sum_image (f := fun e => (if Even b then (1 : ℝ) else κ 2 / 2) *
        ∏ p : S, (P2 p.1).coeff (e p)) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hmaps fun e _ _ =>
        mul_nonneg hpref_nonneg (Finset.prod_nonneg fun p _ => hP2_nonneg p.1 p.2 (e p))
    let Q : Polynomial ℝ := ∏ p ∈ S, tailPoly (κ p / (p : ℝ)) r'
    have hQ_nonneg : coeffNonneg Q :=
      coeffNonneg_prod S _ fun p hp => coeffNonneg_tailPoly (hq_nonneg p hp) r'
    have hcoeff2 : (∏ p ∈ S, P2 p).coeff r' ≤ (truncExp n r' * Q).coeff r' := by
      have h1 : coeffLeUpto r' (∏ p ∈ S, P2 p)
          (∏ p ∈ S, (truncExp (tp p * κ p) r' * tailPoly (κ p / (p : ℝ)) r')) := by
        apply coeffLeUpto_prod r' S P2 _ hP2_nonneg
        · intro p hp
          exact coeffNonneg_mul (coeffNonneg_truncExp (hx_nonneg p (hS_sub hp)) r')
            (coeffNonneg_tailPoly (hq_nonneg p hp) r')
        · intro p hp
          dsimp [P2]
          split_ifs with h2
          · subst h2
            have hbe : ¬ Even b := by
              intro hbe'
              have h2e : 2 ∈ Eodd := by simpa [S, hbe'] using hp
              have := (Finset.mem_filter.mp h2e).2.1
              omega
            have htp2 : tp 2 * κ 2 = κ 2 / 2 := by
              dsimp [tp]
              rw [ite_eq_left (Int.not_even_iff_odd.mp hbe)]
              ring
            rw [htp2]
            simpa using genTwo_le_truncExp_mul_tail (hq_nonneg 2 hp) r'
          · exact genOdd_le_truncExp_mul_tail (hx_nonneg p (hS_sub hp)) (hq_nonneg p hp) r'
      have h2 := h1 r' le_rfl
      rw [Finset.prod_mul_distrib] at h2
      have h3 : coeffLeUpto r' (∏ p ∈ S, truncExp (tp p * κ p) r') (truncExp n r') := by
        intro k hk
        rw [prod_truncExp_coeff S (fun p => tp p * κ p) r' k hk, truncExp_coeff, ite_eq_left hk]
        have hsum_nonneg : 0 ≤ ∑ p ∈ S, tp p * κ p :=
          Finset.sum_nonneg fun p hp => hx_nonneg p (hS_sub hp)
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hsum_nonneg hsum_S_le k) (by positivity)
      have h4 := coeffLeUpto_mul
        (coeffNonneg_prod S _ fun p hp => coeffNonneg_truncExp (hx_nonneg p (hS_sub hp)) r')
        hQ_nonneg (coeffNonneg_truncExp hn0.le r') h3 (fun _ _ => le_rfl) r' le_rfl
      exact h2.trans h4
    have hQ_eval : Q.eval υ ≤ Real.exp (υ ^ 2 / (1 - Θ') * ∑ p ∈ E, κ p ^ 2 / (p : ℝ) ^ 2) := by
      have hprod_eval : Q.eval υ = ∏ p ∈ S, (tailPoly (κ p / (p : ℝ)) r').eval υ := by
        dsimp [Q]
        exact Polynomial.eval_prod S (fun p => tailPoly (κ p / (p : ℝ)) r') υ
      rw [hprod_eval]
      have htp_ne : ∀ p ∈ S, tp p ≠ 0 := by
        intro p hp
        dsimp [S] at hp
        split_ifs at hp with hbe
        · rcases Finset.mem_filter.mp hp with ⟨_, hgt, hpnd⟩
          have hpne2 : p ≠ 2 := by omega
          dsimp [tp]
          rw [ite_eq_right hpne2, ite_eq_left ⟨hgt, hpnd⟩]
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
          have hnum : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have hden : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 2) := by nlinarith
          exact (div_pos hnum hden).ne'
        · rcases Finset.mem_insert.mp hp with rfl | hp'
          · dsimp [tp]
            rw [ite_eq_left (Int.not_even_iff_odd.mp hbe)]
            norm_num
          · rcases Finset.mem_filter.mp hp' with ⟨_, hgt, hpnd⟩
            have hpne2 : p ≠ 2 := by omega
            dsimp [tp]
            rw [ite_eq_right hpne2, ite_eq_left ⟨hgt, hpnd⟩]
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
            have hnum : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            have hden : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 2) := by nlinarith
            exact (div_pos hnum hden).ne'
      have hfactor : ∀ p ∈ S, (tailPoly (κ p / (p : ℝ)) r').eval υ ≤
          Real.exp ((υ ^ 2 / (1 - Θ')) * (κ p ^ 2 / (p : ℝ) ^ 2)) := by
        intro p hp
        rw [tailPoly_eval]
        have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hEprime p (hS_sub hp)).pos
        have hqυ0 : 0 ≤ (κ p / (p : ℝ)) * υ := mul_nonneg (hq_nonneg p hp) hυ0.le
        have hqυΘ : (κ p / (p : ℝ)) * υ ≤ Θ' := by
          have h1 := hκΘ p (hS_sub hp) (htp_ne p hp)
          rw [div_mul_eq_mul_div]
          exact (div_le_iff₀ hppos).mpr (by linarith)
        have hle := geom_tail_le_exp hqυ0 hqυΘ hΘ1 r'
        have heq : ((κ p / (p : ℝ)) * υ) ^ 2 / (1 - Θ') =
            (υ ^ 2 / (1 - Θ')) * (κ p ^ 2 / (p : ℝ) ^ 2) := by ring
        rw [heq] at hle
        exact hle
      have hprod_le : ∏ p ∈ S, (tailPoly (κ p / (p : ℝ)) r').eval υ ≤
          ∏ p ∈ S, Real.exp ((υ ^ 2 / (1 - Θ')) * (κ p ^ 2 / (p : ℝ) ^ 2)) := by
        have hnonneg : ∀ p ∈ S, 0 ≤ (tailPoly (κ p / (p : ℝ)) r').eval υ := by
          intro p hp
          rw [tailPoly_eval]
          have hqυ0 : 0 ≤ (κ p / (p : ℝ)) * υ := mul_nonneg (hq_nonneg p hp) hυ0.le
          have hsum0 : 0 ≤ ∑ k ∈ Finset.Icc 2 r', ((κ p / (p : ℝ)) * υ) ^ k :=
            Finset.sum_nonneg fun k _ => pow_nonneg hqυ0 k
          linarith
        have haux : ∀ T : Finset ℕ, (∀ p ∈ T, 0 ≤ (tailPoly (κ p / (p : ℝ)) r').eval υ) →
            (∀ p ∈ T, (tailPoly (κ p / (p : ℝ)) r').eval υ ≤
              Real.exp ((υ ^ 2 / (1 - Θ')) * (κ p ^ 2 / (p : ℝ) ^ 2))) →
            ∏ p ∈ T, (tailPoly (κ p / (p : ℝ)) r').eval υ ≤
              ∏ p ∈ T, Real.exp ((υ ^ 2 / (1 - Θ')) * (κ p ^ 2 / (p : ℝ) ^ 2)) := by
          intro T
          induction T using Finset.induction_on with
          | empty => intros; simp
          | insert a t ha ih =>
            intro hn hf
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hf a (Finset.mem_insert_self a t))
              (ih (fun p hp => hn p (Finset.mem_insert_of_mem hp))
                  (fun p hp => hf p (Finset.mem_insert_of_mem hp)))
              (Finset.prod_nonneg fun p hp => hn p (Finset.mem_insert_of_mem hp))
              (Real.exp_nonneg _)
        exact haux S hnonneg hfactor
      rw [← Real.exp_sum, ← Finset.mul_sum] at hprod_le
      have hsum_sq : ∑ p ∈ S, κ p ^ 2 / (p : ℝ) ^ 2 ≤ ∑ p ∈ E, κ p ^ 2 / (p : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun p _ _ => by positivity
      have h1Θ : 0 < 1 - Θ' := by linarith
      exact hprod_le.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_sq (by positivity)))
    have heval := coeff_mul_eval_le hQ_nonneg hn0 hυ0 r' hr'υ
    calc
      D rfun ≤ (if Even b then (1 : ℝ) else κ 2 / 2) * (∏ p ∈ S, P2 p).coeff r' := hD2_le
      _ ≤ (if Even b then (1 : ℝ) else κ 2 / 2) * (truncExp n r' * Q).coeff r' :=
        mul_le_mul_of_nonneg_left hcoeff2 hpref_nonneg
      _ ≤ (if Even b then (1 : ℝ) else κ 2 / 2) * (n ^ r' / (r'.factorial : ℝ) * Q.eval υ) :=
        mul_le_mul_of_nonneg_left heval hpref_nonneg
      _ ≤ (if Even b then (1 : ℝ) else κ 2 / 2) *
          (n ^ r' / (r'.factorial : ℝ) * Real.exp (υ ^ 2 / (1 - Θ') * ∑ p ∈ E, κ p ^ 2 / (p : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hQ_eval (by positivity)) hpref_nonneg
      _ = (if Even b then (1 : ℝ) else κ 2 / 2) * n ^ r' / (r'.factorial : ℝ) *
          Real.exp (υ ^ 2 / (1 - Θ') * ∑ p ∈ E, κ p ^ 2 / (p : ℝ) ^ 2) := by ring

end

-- Source: KcOmegaMertensSmooth.Coefficients by aaronzhu-dev.
section
open Finset Real
open scoped BigOperators

noncomputable section
namespace KcSmooth

def tp (b : ℤ) (p : ℕ) : ℝ :=
  if p = 2 then (if Odd b then 1/2 else 0)
  else if 2 < p ∧ ¬ ((p : ℤ) ∣ b) then
    ((p : ℝ)-1)/((p : ℝ)*((p : ℝ)-2)) else 0

def rho (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)

def rwgt (b : ℤ) (d : ℕ) : ℝ :=
  if Nat.Coprime d b.natAbs ∧ Even (b * (d : ℤ)) then rho d else 0

def fwgt (b : ℤ) (d : ℕ) : ℝ := (if Squarefree d then 1 else 0) * rwgt b d

def weight (flat : Bool) (b : ℤ) : ℕ → ℝ := if flat then fwgt b else rwgt b

def mr (flat : Bool) (b : ℤ) (r : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ S, if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r then weight flat b d / d else 0

def vp (b : ℤ) : ℕ := if Even b then 0 else 1

lemma rho_nonneg (d : ℕ) : 0 ≤ rho d := by
  apply Finset.prod_nonneg
  intro p hp
  have h := (Finset.mem_filter.mp hp).2
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast h
  exact div_nonneg (by linarith) (by linarith)

lemma weight_nonneg (flat : Bool) (b : ℤ) (d : ℕ) : 0 ≤ weight flat b d := by
  have h := rho_nonneg d
  cases flat <;> simp only [weight, Bool.false_eq_true, ↓reduceIte]
  · unfold rwgt
    split_ifs <;> positivity
  · unfold fwgt rwgt
    split_ifs <;> positivity

lemma factorization_sum (d : ℕ) :
    ArithmeticFunction.cardFactors d = ∑ p ∈ d.primeFactors, d.factorization p := by
  simpa [Finsupp.sum, Nat.support_factorization] using
    (ArithmeticFunction.cardFactors_eq_sum_factorization (n := d))

lemma smooth_le (E : Finset ℕ) (r d : ℕ) (hd : d ≠ 0)
    (hE : ∀ p ∈ E, Nat.Prime p)
    (hs : ∀ p ∈ d.primeFactors, p ∈ E)
    (hr : ArithmeticFunction.cardFactors d = r) : d ≤ ∏ p ∈ E, p^r := by
  have hdprod : d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      (Nat.prod_factorization_pow_eq_self hd).symm
  calc d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := hdprod
    _ ≤ ∏ p ∈ d.primeFactors, p^r := by
      apply Finset.prod_le_prod
      intro p hp
      have he : d.factorization p ≤ ∑ q ∈ d.primeFactors, d.factorization q :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp
      have he' : d.factorization p ≤ r := by rwa [← factorization_sum, hr] at he
      exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos he'
    _ ≤ ∏ p ∈ E, p^r := by
      apply Finset.prod_le_prod_of_subset_of_one_le
      · exact hs
      · intro p hp _
        exact Nat.one_le_pow _ _ (hE p hp).pos

lemma power_factorial_bound (m a z R : ℝ) (r : ℕ)
    (hm : 0 < m) (ha : 0 ≤ a) (hz : z ≤ 1) (hr : (r : ℝ) ≤ R*m) :
    ((1-z)*m+a)^r / (r.factorial : ℝ) ≤
      Real.exp (R*a) * Real.exp (-z*(r : ℝ)) * (m^r / (r.factorial : ℝ)) := by
  have hq : 0 ≤ 1 + (a/m-z) := by
    have h := div_nonneg ha hm.le
    linarith
  have hbase : 1+(a/m-z) ≤ Real.exp (a/m-z) := by linarith [Real.add_one_le_exp (a/m-z)]
  have hpow := pow_le_pow_left₀ hq hbase r
  have hpow' : ((1-z)*m+a)^r ≤ m^r * Real.exp ((a/m-z)*(r : ℝ)) := by
    calc
      ((1-z)*m+a)^r = m^r * (1+(a/m-z))^r := by
        rw [← mul_pow]
        congr 1
        field_simp
        ring
      _ ≤ m^r * (Real.exp (a/m-z))^r := mul_le_mul_of_nonneg_left hpow (pow_nonneg hm.le _)
      _ = _ := by rw [← Real.exp_nat_mul]; congr 2; ring
  have hexp : Real.exp ((a/m-z)*(r : ℝ)) ≤ Real.exp (R*a-z*(r : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hr (div_nonneg ha hm.le)
    have he : R*m*(a/m) = R*a := by field_simp
    nlinarith
  calc ((1-z)*m+a)^r / (r.factorial : ℝ)
      ≤ (m^r * Real.exp (R*a-z*(r : ℝ))) / (r.factorial : ℝ) := by
        gcongr
        exact hpow'.trans (mul_le_mul_of_nonneg_left hexp (pow_nonneg hm.le _))
    _ = _ := by
      rw [show -z*(r : ℝ) = -(z*(r : ℝ)) by ring, Real.exp_sub, Real.exp_neg]
      ring

lemma moment_bound (flat : Bool) (b : ℤ) (E : Finset ℕ) (κ : ℕ → ℝ)
    (n υ Θ : ℝ) (r' : ℕ) (hb : b ≠ 0)
    (hE : ∀ p ∈ E, Nat.Prime p) (h2 : Odd b → 2 ∈ E)
    (hκ : ∀ p ∈ E, 1 ≤ κ p) (hn : 0 < n)
    (hs : ∑ p ∈ E, tp b p * κ p ≤ n)
    (hord : flat = false → 0 < υ ∧ 0 < Θ ∧ Θ < 1 ∧ (r' : ℝ) ≤ υ*n ∧
      ∀ p ∈ E, tp b p ≠ 0 → κ p*υ ≤ Θ*(p : ℝ)) :
    let r := r' + vp b
    let D := ∑ d ∈ Finset.range ((∏ p ∈ E, p^r)+1),
      if ArithmeticFunction.cardFactors d = r ∧ (∀ p ∈ d.primeFactors, p ∈ E) then
        weight flat b d / d * ∏ p ∈ d.primeFactors, κ p ^ d.factorization p else 0
    D ≤ (if Even b then 1 else κ 2/2) * (n^r'/(r'.factorial : ℝ)) *
      (if flat then 1 else Real.exp (υ^2/(1-Θ)*∑ p ∈ E, κ p^2/(p : ℝ)^2)) := by
  have h := Conjectures.Goldbach.KcOmegaSieveMoment b E κ n υ Θ r' hb hE h2 hκ hn hs
  cases flat
  · obtain ⟨hυ, hΘ, hΘ1, hr, hgap⟩ := hord rfl
    simpa only [weight, Bool.false_eq_true, ite_false, vp, tp, rwgt, rho, mul_div_assoc] using
      h.2 hυ hΘ hΘ1 hr hgap
  · simpa only [weight, ite_true, vp, tp, fwgt, rwgt, rho, mul_div_assoc, mul_one] using h.1

lemma transfer (flat : Bool) (b : ℤ) (E S : Finset ℕ) (κ : ℕ → ℝ)
    (r : ℕ) (B : ℝ) (hB : 0 < B)
    (hE : ∀ p ∈ E, Nat.Prime p) (hκ : ∀ p ∈ E, 1 ≤ κ p)
    (hs : ∀ d ∈ S, 1 ≤ d → ArithmeticFunction.cardFactors d = r →
      weight flat b d ≠ 0 → ∀ p ∈ d.primeFactors, p ∈ E)
    (hprod : ∀ d ∈ S, 1 ≤ d → ArithmeticFunction.cardFactors d = r →
      weight flat b d ≠ 0 → B ≤ ∏ p ∈ d.primeFactors, κ p ^ d.factorization p) :
    B * mr flat b r S ≤ ∑ d ∈ Finset.range ((∏ p ∈ E, p^r)+1),
      if ArithmeticFunction.cardFactors d = r ∧ (∀ p ∈ d.primeFactors, p ∈ E) then
        weight flat b d / d * ∏ p ∈ d.primeFactors, κ p ^ d.factorization p else 0 := by
  let T := S.filter (fun d => 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r ∧ weight flat b d ≠ 0)
  have hsub : T ⊆ Finset.range ((∏ p ∈ E, p^r)+1) := by
    intro d hd
    obtain ⟨hdS, hd1, hdr, hdw⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (smooth_le E r d (by omega) hE (hs d hdS hd1 hdr hdw) hdr))
  have heq : mr flat b r S = ∑ d ∈ T, weight flat b d / d := by
    simp only [mr, T, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> simp_all
  rw [heq, Finset.mul_sum]
  calc ∑ d ∈ T, B * (weight flat b d / d)
      ≤ ∑ d ∈ T, if ArithmeticFunction.cardFactors d = r ∧ (∀ p ∈ d.primeFactors, p ∈ E) then
          weight flat b d / d * ∏ p ∈ d.primeFactors, κ p ^ d.factorization p else 0 := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hdS, hd1, hdr, hdw⟩ := Finset.mem_filter.mp hd
        rw [if_pos ⟨hdr, hs d hdS hd1 hdr hdw⟩, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hprod d hdS hd1 hdr hdw)
          (div_nonneg (weight_nonneg ..) (Nat.cast_nonneg _))
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro d _ _
      split_ifs with hd
      · apply mul_nonneg (div_nonneg (weight_nonneg ..) (Nat.cast_nonneg _))
        exact Finset.prod_nonneg fun p hp => pow_nonneg (le_trans (by norm_num) (hκ p (hd.2 p hp))) _
      · rfl

end KcSmooth

end
