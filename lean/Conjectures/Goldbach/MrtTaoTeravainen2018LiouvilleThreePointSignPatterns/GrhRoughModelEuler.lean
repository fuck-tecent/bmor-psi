import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelTuple

/-!
# Euler Product Collision Estimate and Chernoff 8-Tuple Tail Bound

Proves the complete Euler product collision bound `1 + O(1/w)` over primes `w < p ≤ Q`
and the Chernoff tail bound `exp(1154 + 57 log log Q - 2k)` for 8-tuples of squarefree
divisors via prime-assignment bijection (`assign_sum_euler_and_tail`).
-/

namespace MrtTt2018

open Finset Real
open scoped ArithmeticFunction.Moebius

noncomputable section

private lemma abs_prod_one_add_sub_one_le {ι : Type*} (T : Finset ι) (δ : ι → ℝ) :
    |(∏ p ∈ T, (1 + δ p)) - 1| ≤ Real.exp (∑ p ∈ T, |δ p|) - 1 := by
  have haux : |(∏ p ∈ T, (1 + δ p)) - 1| ≤ (∏ p ∈ T, (1 + |δ p|)) - 1 := by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has]
      set P := ∏ p ∈ s, (1 + δ p); set Q := ∏ p ∈ s, (1 + |δ p|)
      have hP_le : |P| ≤ Q := by
        calc |P| = |(P - 1) + 1| := by ring_nf
          _ ≤ |P - 1| + 1 := abs_add_le _ _
          _ ≤ Q := by linarith
      have hid : (1 + δ a) * P - 1 = (P - 1) + δ a * P := by ring
      calc |(1 + δ a) * P - 1| ≤ |P - 1| + |δ a * P| := by rw [hid]; exact abs_add_le _ _
        _ = |P - 1| + |δ a| * |P| := by rw [abs_mul]
        _ ≤ (Q - 1) + |δ a| * Q := by linarith [mul_le_mul_of_nonneg_left hP_le (abs_nonneg (δ a))]
        _ = (1 + |δ a|) * Q - 1 := by ring
  have hexp : ∏ p ∈ T, (1 + |δ p|) ≤ Real.exp (∑ p ∈ T, |δ p|) := by
    rw [Real.exp_sum]
    exact prod_le_prod_nn (fun _ _ => by positivity) fun p _ => by linarith [Real.add_one_le_exp |δ p|]
  linarith

private lemma sum_inv_sq_Ioc_le {w Q : ℕ} (hw : 2 ≤ w) :
    ∑ p ∈ (Finset.Ioc w Q).filter Nat.Prime, ((p : ℝ) ^ 2)⁻¹ ≤ (w : ℝ)⁻¹ := by
  have hstep : ∀ m ∈ Finset.Ioc w Q, ((m : ℝ) ^ 2)⁻¹ ≤ ((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹ := by
    intro m hm
    have hm2 : 2 ≤ m := by have := (mem_Ioc.mp hm).1; omega
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1R : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hcast] at hm1R ⊢
    have h1 : ((m : ℝ) - 1)⁻¹ - (m : ℝ)⁻¹ = ((m : ℝ) * ((m : ℝ) - 1))⁻¹ := by
      field_simp [hmR.ne', hm1R.ne']; ring
    rw [h1]; exact inv_anti₀ (mul_pos hmR hm1R) (by nlinarith)
  have htele : ∀ N : ℕ, w ≤ N →
      ∑ m ∈ Finset.Ioc w N, (((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹) = (w : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
    intro N hN
    induction N with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_or_eq_of_le hN with hlt | heq
      · have hI : Finset.Ioc w (k + 1) = insert (k + 1) (Finset.Ioc w k) := by
          ext x; simp only [mem_Ioc, mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp only [mem_Ioc]; omega), ih (by omega)]
        simp only [Nat.add_sub_cancel]; ring
      · have hE : Finset.Ioc w (k + 1) = ∅ := by ext x; simp only [mem_Ioc, notMem_empty, iff_false]; omega
        rw [hE, Finset.sum_empty, heq]; ring
  calc _ ≤ ∑ m ∈ Finset.Ioc w Q, ((m : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ ≤ ∑ m ∈ Finset.Ioc w Q, (((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹) := Finset.sum_le_sum hstep
    _ ≤ (w : ℝ)⁻¹ := by
        by_cases hwQ : w ≤ Q
        · rw [htele Q hwQ]; linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) Q)]
        · have hE : Finset.Ioc w Q = ∅ := by ext x; simp only [mem_Ioc, notMem_empty, iff_false]; omega
          rw [hE, Finset.sum_empty]; positivity

private lemma exp_div_sub_one_le {A : ℝ} (hA : 1 ≤ A) {w : ℕ} (hw : 2 ≤ w) :
    Real.exp (A / (w : ℝ)) - 1 ≤ (2 * A * Real.exp (A / 2)) / (w : ℝ) := by
  have hwR : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hwpos : (0 : ℝ) < (w : ℝ) := by linarith
  by_cases hsmall : A / (w : ℝ) ≤ 1 / 2
  · have h1 : 1 - A / (w : ℝ) ≤ Real.exp (-(A / (w : ℝ))) := by
      linarith [Real.add_one_le_exp (-(A / (w : ℝ)))]
    have hpos : 0 < 1 - A / (w : ℝ) := by linarith
    have hexp_le : Real.exp (A / (w : ℝ)) ≤ (1 - A / (w : ℝ))⁻¹ := by
      rw [← inv_inv (Real.exp (A / (w : ℝ))), ← Real.exp_neg]; exact inv_anti₀ hpos h1
    have h2 : (1 - A / (w : ℝ))⁻¹ - 1 ≤ 2 * (A / (w : ℝ)) := by
      have hid : (1 - A / (w : ℝ))⁻¹ - 1 = (A / (w : ℝ)) / (1 - A / (w : ℝ)) := by
        rw [inv_eq_one_div, eq_div_iff hpos.ne', sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul]; ring
      rw [hid, div_le_iff₀ hpos]; nlinarith [div_nonneg (by linarith : 0 ≤ A) hwpos.le]
    have h3 : (1 : ℝ) ≤ Real.exp (A / 2) := Real.one_le_exp (by linarith)
    have h4 : 2 * (A / (w : ℝ)) ≤ (2 * A * Real.exp (A / 2)) / (w : ℝ) := by
      rw [show 2 * (A / (w : ℝ)) = (2 * A * 1) / (w : ℝ) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by linarith)) hwpos.le
    linarith
  · push Not at hsmall
    have hAw : A / (w : ℝ) ≤ A / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hwR
    have hwlt : (w : ℝ) ≤ 2 * A := by have := (lt_div_iff₀ hwpos).mp hsmall; linarith
    have hexp : Real.exp (A / (w : ℝ)) - 1 ≤ Real.exp (A / 2) := by linarith [Real.exp_le_exp.mpr hAw]
    exact hexp.trans ((le_div_iff₀ hwpos).mpr (by nlinarith [Real.exp_pos (A / 2)]))

private lemma local_euler_factor_err {W b p : ℕ} [NeZero p]
    (hp3 : 3 ≤ p) (hcop : Nat.Coprime W p) (S : Finset (Fin 3 → Bool)) :
    |(1 - (p : ℝ)⁻¹)⁻¹ ^ S.card *
        (∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * localDensity W b p A) - 1| ≤
      7000 * ((p : ℝ) ^ 2)⁻¹ := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hppos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1mp : (2 / 3 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by linarith [inv_anti₀ (show (0 : ℝ) < 3 by norm_num) hpR]
  have h1mp_pos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  have hid : (1 - (p : ℝ)⁻¹) ^ S.card = ∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * ((p : ℝ)⁻¹) ^ A.card := by
    have h1 : (1 - (p : ℝ)⁻¹) ^ S.card = ∏ _ω ∈ S, (1 + (-(p : ℝ)⁻¹)) := by
      rw [Finset.prod_const, sub_eq_add_neg]
    rw [h1, Finset.prod_one_add]
    exact Finset.sum_congr rfl fun A _ => by rw [Finset.prod_const, neg_eq_neg_one_mul, mul_pow]
  have hdiff :
      |(∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * localDensity W b p A) - (1 - (p : ℝ)⁻¹) ^ S.card| ≤
        256 * ((p : ℝ) ^ 2)⁻¹ := by
    rw [hid, ← Finset.sum_sub_distrib]
    have hterm : ∀ A ∈ S.powerset,
        |(-1 : ℝ) ^ A.card * localDensity W b p A - (-1 : ℝ) ^ A.card * ((p : ℝ)⁻¹) ^ A.card| ≤
          ((p : ℝ) ^ 2)⁻¹ := by
      intro A _
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rcases Nat.lt_or_ge A.card 2 with hlt | hge
      · rcases Nat.eq_zero_or_pos A.card with hc0 | hc1
        · rw [Finset.card_eq_zero.mp hc0, localDensity_empty]; simp
        · obtain ⟨ω, rfl⟩ := Finset.card_eq_one.mp (by omega : A.card = 1)
          rw [localDensity_singleton hcop ω]; simp
      · have hβ1 := localDensity_nonneg W b p A
        have hβ2 : localDensity W b p A ≤ ((p : ℝ) ^ 2)⁻¹ := localDensity_le_inv_sq hcop hge
        have hp_pow : ((p : ℝ)⁻¹) ^ A.card ≤ ((p : ℝ) ^ 2)⁻¹ := by
          rw [inv_pow]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hge)
        rw [abs_le]; constructor <;> linarith [pow_nonneg (inv_nonneg.mpr hppos.le) A.card]
    have hcard : S.powerset.card ≤ 256 := by
      rw [Finset.card_powerset]
      have hS8 : S.card ≤ 8 := (Finset.card_le_univ S).trans (show Fintype.card (Fin 3 → Bool) ≤ 8 by decide)
      exact (Nat.pow_le_pow_right (by norm_num) hS8).trans (by norm_num)
    calc _ ≤ ∑ A ∈ S.powerset, |(-1 : ℝ) ^ A.card * localDensity W b p A -
            (-1 : ℝ) ^ A.card * ((p : ℝ)⁻¹) ^ A.card| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _A ∈ S.powerset, ((p : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hterm
      _ = (S.powerset.card : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by simp
      _ ≤ 256 * ((p : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hfac_le : (1 - (p : ℝ)⁻¹)⁻¹ ^ S.card ≤ 27 := by
    have hinv : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 3 / 2 := by
      have := inv_anti₀ (show (0 : ℝ) < 2 / 3 by norm_num) h1mp; norm_num at this; exact this
    have hS8 : S.card ≤ 8 := (Finset.card_le_univ S).trans (by decide)
    calc _ ≤ (3 / 2 : ℝ) ^ S.card := pow_le_pow_left₀ (by positivity) hinv _
      _ ≤ (3 / 2 : ℝ) ^ 8 := pow_le_pow_right₀ (by norm_num) hS8
      _ ≤ 27 := by norm_num
  have hrew : (1 - (p : ℝ)⁻¹)⁻¹ ^ S.card *
      (∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * localDensity W b p A) - 1 =
      (1 - (p : ℝ)⁻¹)⁻¹ ^ S.card *
        ((∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * localDensity W b p A) - (1 - (p : ℝ)⁻¹) ^ S.card) := by
    rw [mul_sub, ← mul_pow, inv_mul_cancel₀ h1mp_pos.ne', one_pow]
  rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ 27 * (256 * ((p : ℝ) ^ 2)⁻¹) := mul_le_mul hfac_le hdiff (abs_nonneg _) (by positivity)
    _ ≤ 7000 * ((p : ℝ) ^ 2)⁻¹ := by nlinarith [show (0 : ℝ) ≤ ((p : ℝ) ^ 2)⁻¹ by positivity]

private lemma local_chernoff_factor_le {W b p : ℕ} [NeZero p]
    (hcop : Nat.Coprime W p) (S : Finset (Fin 3 → Bool)) (ω₀ : Fin 3 → Bool) :
    ∑ A ∈ S.powerset, (if ω₀ ∈ A then Real.exp 1 else 1) * localDensity W b p A ≤
      Real.exp (11 * (p : ℝ)⁻¹ + 1024 * ((p : ℝ) ^ 2)⁻¹) := by
  have he4 : Real.exp 1 ≤ 4 := exp_one_le_four
  have hsplit : S.powerset = {∅} ∪ (S.powerset.filter (fun A => A.card = 1)) ∪
      (S.powerset.filter (fun A => 2 ≤ A.card)) := by
    ext A; simp only [mem_union, mem_singleton, mem_filter, mem_powerset]
    constructor
    · intro hAS
      rcases Nat.eq_zero_or_pos A.card with hc0 | hcpos
      · exact Or.inl (Or.inl (Finset.card_eq_zero.mp hc0))
      · rcases Nat.eq_or_lt_of_le hcpos with hc1 | hc2
        · exact Or.inl (Or.inr ⟨hAS, hc1.symm⟩)
        · exact Or.inr ⟨hAS, by omega⟩
    · rintro ((rfl | ⟨hAS, _⟩) | ⟨hAS, _⟩)
      · exact empty_subset _
      · exact hAS
      · exact hAS
  have hd1 : Disjoint ({∅} : Finset (Finset (Fin 3 → Bool))) (S.powerset.filter (fun A => A.card = 1)) :=
    Finset.disjoint_left.mpr fun A h1 h2 => by rw [mem_singleton.mp h1] at h2; simp at h2
  have hd2 : Disjoint ({∅} ∪ S.powerset.filter (fun A => A.card = 1))
      (S.powerset.filter (fun A => 2 ≤ A.card)) :=
    Finset.disjoint_left.mpr fun A h1 h2 => by
      have hge := (mem_filter.mp h2).2
      rcases mem_union.mp h1 with h0 | h1'
      · rw [mem_singleton.mp h0] at hge; simp at hge
      · have := (mem_filter.mp h1').2; omega
  rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have h0 : (if ω₀ ∈ (∅ : Finset (Fin 3 → Bool)) then Real.exp 1 else 1) * localDensity W b p ∅ = 1 := by
    simp [localDensity_empty]
  have h1 : ∑ A ∈ S.powerset.filter (fun A => A.card = 1),
      (if ω₀ ∈ A then Real.exp 1 else 1) * localDensity W b p A ≤ 11 * (p : ℝ)⁻¹ := by
    have hterm : ∀ A ∈ S.powerset.filter (fun A => A.card = 1),
        (if ω₀ ∈ A then Real.exp 1 else 1) * localDensity W b p A ≤
          (if ω₀ ∈ A then (4 : ℝ) else 1) * (p : ℝ)⁻¹ := by
      intro A hA
      obtain ⟨ω, rfl⟩ := Finset.card_eq_one.mp (mem_filter.mp hA).2
      rw [localDensity_singleton hcop ω]
      exact mul_le_mul_of_nonneg_right (by split_ifs <;> linarith) (by positivity)
    have hcard1 : (S.powerset.filter (fun A => A.card = 1)).card ≤ 8 := by
      have h1' : S.powerset.filter (fun A => A.card = 1) = S.powersetCard 1 := by
        ext A; simp [mem_powersetCard]
      rw [h1', Finset.card_powersetCard, Nat.choose_one_right]
      exact (Finset.card_le_univ S).trans (by decide)
    have hcard_hit : ((S.powerset.filter (fun A => A.card = 1)).filter (fun A => ω₀ ∈ A)).card ≤ 1 := by
      have hsub : (S.powerset.filter (fun A => A.card = 1)).filter (fun A => ω₀ ∈ A) ⊆ {{ω₀}} := by
        intro A hA
        obtain ⟨ω, rfl⟩ := Finset.card_eq_one.mp (mem_filter.mp (mem_filter.mp hA).1).2
        have hmem := (mem_filter.mp hA).2; rw [mem_singleton] at hmem ⊢; subst hmem; rfl
      exact (Finset.card_le_card hsub).trans (by simp)
    calc _ ≤ ∑ A ∈ S.powerset.filter (fun A => A.card = 1),
            (if ω₀ ∈ A then (4 : ℝ) else 1) * (p : ℝ)⁻¹ := Finset.sum_le_sum hterm
      _ = (∑ A ∈ S.powerset.filter (fun A => A.card = 1), (1 + if ω₀ ∈ A then (3 : ℝ) else 0)) * (p : ℝ)⁻¹ := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
      _ ≤ (8 + 3 * 1) * (p : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          have hc1 : ((S.powerset.filter (fun A => A.card = 1)).card : ℝ) ≤ 8 := by exact_mod_cast hcard1
          have hc2 : (((S.powerset.filter (fun A => A.card = 1)).filter (fun A => ω₀ ∈ A)).card : ℝ) ≤ 1 := by
            exact_mod_cast hcard_hit
          linarith
      _ = 11 * (p : ℝ)⁻¹ := by ring
  have h2 : ∑ A ∈ S.powerset.filter (fun A => 2 ≤ A.card),
      (if ω₀ ∈ A then Real.exp 1 else 1) * localDensity W b p A ≤ 1024 * ((p : ℝ) ^ 2)⁻¹ := by
    have hterm : ∀ A ∈ S.powerset.filter (fun A => 2 ≤ A.card),
        (if ω₀ ∈ A then Real.exp 1 else 1) * localDensity W b p A ≤ 4 * ((p : ℝ) ^ 2)⁻¹ := by
      intro A hA
      exact mul_le_mul (by split_ifs <;> linarith) (localDensity_le_inv_sq hcop (mem_filter.mp hA).2)
        (localDensity_nonneg W b p A) (by norm_num)
    have hcard : (S.powerset.filter (fun A => 2 ≤ A.card)).card ≤ 256 := by
      calc _ ≤ S.powerset.card := Finset.card_filter_le _ _
        _ = 2 ^ S.card := Finset.card_powerset S
        _ ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) ((Finset.card_le_univ S).trans (by decide))
        _ = 256 := by norm_num
    calc _ ≤ ∑ _A ∈ S.powerset.filter (fun A => 2 ≤ A.card), (4 * ((p : ℝ) ^ 2)⁻¹) := Finset.sum_le_sum hterm
      _ = ((S.powerset.filter (fun A => 2 ≤ A.card)).card : ℝ) * (4 * ((p : ℝ) ^ 2)⁻¹) := by simp
      _ ≤ 256 * (4 * ((p : ℝ) ^ 2)⁻¹) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 1024 * ((p : ℝ) ^ 2)⁻¹ := by ring
  rw [h0]
  exact (by linarith : 1 + _ + _ ≤ (11 * (p : ℝ)⁻¹ + 1024 * ((p : ℝ) ^ 2)⁻¹) + 1).trans
    (Real.add_one_le_exp _)

lemma assign_sum_euler_and_tail
    {W b w Q k : ℕ} (hw : 2 ≤ w) (hQ : 2 ≤ Q)
    {Pset : Finset ℕ} (hPset : ∀ p ∈ Pset, p.Prime ∧ w < p ∧ p ≤ Q ∧ Nat.Coprime W p)
    (S : Finset (Fin 3 → Bool)) :
    let P := ∏ p ∈ Pset, p
    let M : ℝ := ((P : ℕ) : ℝ) / (Nat.totient P : ℝ)
    let Dom := Fintype.piFinset fun ω : Fin 3 → Bool => if ω ∈ S then P.divisors else {1}
    (|M ^ S.card * ∑ d ∈ Dom, (∏ ω ∈ S, (μ (d ω) : ℝ)) *
        (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)) - 1| ≤
      (14000 * Real.exp 3500) / (w : ℝ)) ∧
    (∀ ω₀ ∈ S,
      M ^ S.card * ∑ d ∈ Dom.filter (fun d => 2 * k ≤ (d ω₀).primeFactors.card),
        (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)) ≤
      Real.exp (1154 + 57 * Real.log (Real.log (Q : ℝ)) - (2 * k : ℝ))) := by
  dsimp only
  set P := ∏ p ∈ Pset, p
  set M : ℝ := ((P : ℕ) : ℝ) / (Nat.totient P : ℝ)
  set Dom := Fintype.piFinset fun ω : Fin 3 → Bool => if ω ∈ S then P.divisors else {1}
  have hPp : ∀ p ∈ Pset, p.Prime := fun p hp => (hPset p hp).1
  have hPQ : ∀ p ∈ Pset, p.Prime ∧ p ≤ Q := fun p hp => ⟨(hPset p hp).1, (hPset p hp).2.2.1⟩
  let Ptype := {p : ℕ // p ∈ Pset}
  let Assign := Fintype.piFinset fun _ : Ptype => S.powerset
  let toA : ((Fin 3 → Bool) → ℕ) → (Ptype → Finset (Fin 3 → Bool)) := fun d p =>
    S.filter (fun ω => p.val ∣ d ω)
  let ofA : (Ptype → Finset (Fin 3 → Bool)) → ((Fin 3 → Bool) → ℕ) := fun f ω =>
    if ω ∈ S then ∏ p ∈ Pset.attach.filter (fun p => ω ∈ f p), p.val else 1
  have htoA_mem : ∀ d ∈ Dom, toA d ∈ Assign := fun d _ =>
    Fintype.mem_piFinset.mpr fun _ => mem_powerset.mpr (Finset.filter_subset _ _)
  have hofA_mem : ∀ f ∈ Assign, ofA f ∈ Dom := by
    intro f _; refine Fintype.mem_piFinset.mpr fun ω => ?_
    by_cases hω : ω ∈ S
    · simp only [ofA, hω, ↓reduceIte, Nat.mem_divisors]
      refine ⟨?_, prod_primes_ne_zero hPp⟩
      have h1 : ∏ p ∈ Pset.attach.filter (fun p => ω ∈ f p), p.val =
          ∏ p ∈ Pset.filter (fun p => ∃ h : p ∈ Pset, ω ∈ f ⟨p, h⟩), p := by
        refine Finset.prod_bij (fun p _ => p.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
        · intro p hp; exact mem_filter.mpr ⟨p.2, p.2, (mem_filter.mp hp).2⟩
        · intro p hp; rcases mem_filter.mp hp with ⟨hpP, _, hωf⟩
          exact ⟨⟨p, hpP⟩, mem_filter.mpr ⟨mem_attach _ _, hωf⟩, rfl⟩
      rw [h1]; exact Finset.prod_dvd_prod_of_subset _ Pset id (Finset.filter_subset _ _)
    · simp [ofA, hω]
  have hleft : ∀ d ∈ Dom, ofA (toA d) = d := by
    intro d hd; funext ω
    have hωm := Fintype.mem_piFinset.mp hd ω
    by_cases hω : ω ∈ S
    · simp only [ofA, toA, hω, ↓reduceIte] at hωm ⊢
      have hdP : d ω ∣ P := (Nat.mem_divisors.mp hωm).1
      have hsq : Squarefree (d ω) := (prod_primes_squarefree hPp).squarefree_of_dvd hdP
      have h1 : ∏ p ∈ Pset.attach.filter (fun p => ω ∈ S.filter (fun ω' => p.val ∣ d ω')), p.val =
          ∏ p ∈ (d ω).primeFactors, p := by
        refine Finset.prod_bij (fun p _ => p.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
        · intro p hp
          exact Nat.mem_primeFactors.mpr ⟨hPp p.val p.2, (mem_filter.mp (mem_filter.mp hp).2).2,
            (Nat.pos_of_dvd_of_pos hdP (prod_primes_pos hPp)).ne'⟩
        · intro p hp
          have hpd : p ∣ d ω := Nat.dvd_of_mem_primeFactors hp
          have hpP : p ∈ Pset := (prime_dvd_prod_primes_iff hPp (Nat.prime_of_mem_primeFactors hp)).mp (hpd.trans hdP)
          exact ⟨⟨p, hpP⟩, mem_filter.mpr ⟨mem_attach _ _, mem_filter.mpr ⟨hω, hpd⟩⟩, rfl⟩
      rw [h1, Nat.prod_primeFactors_of_squarefree hsq]
    · simp only [hω, ↓reduceIte, mem_singleton] at hωm; simp [ofA, hω, hωm]
  have hright : ∀ f ∈ Assign, toA (ofA f) = f := by
    intro f hf; funext p
    have hfp : f p ⊆ S := mem_powerset.mp (Fintype.mem_piFinset.mp hf p)
    ext ω; simp only [toA, ofA, mem_filter]
    constructor
    · rintro ⟨hωS, hpd⟩; simp only [hωS, ↓reduceIte] at hpd
      have h1 : ∏ q ∈ Pset.attach.filter (fun q => ω ∈ f q), q.val =
          ∏ q ∈ Pset.filter (fun q => ∃ h : q ∈ Pset, ω ∈ f ⟨q, h⟩), q := by
        refine Finset.prod_bij (fun q _ => q.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
        · intro q hq; exact mem_filter.mpr ⟨q.2, q.2, (mem_filter.mp hq).2⟩
        · intro q hq; rcases mem_filter.mp hq with ⟨hqP, _, hωf⟩
          exact ⟨⟨q, hqP⟩, mem_filter.mpr ⟨mem_attach _ _, hωf⟩, rfl⟩
      rw [h1] at hpd
      obtain ⟨_, _, hω⟩ := mem_filter.mp
        ((prime_dvd_prod_primes_iff (fun q hq => hPp q (mem_filter.mp hq).1) (hPp p.val p.2)).mp hpd)
      exact hω
    · intro hωf; have hωS : ω ∈ S := hfp hωf
      refine ⟨hωS, ?_⟩; simp only [hωS, ↓reduceIte]
      exact Finset.dvd_prod_of_mem (fun q : Ptype => q.val) (mem_filter.mpr ⟨mem_attach _ _, hωf⟩)
  have hmu_eq : ∀ d ∈ Dom, (∏ ω ∈ S, (μ (d ω) : ℝ)) = ∏ p : Ptype, (-1 : ℝ) ^ (toA d p).card := by
    intro d hd
    have h1 : ∀ ω ∈ S, (μ (d ω) : ℝ) = (-1 : ℝ) ^ (Pset.attach.filter (fun p => p.val ∣ d ω)).card := by
      intro ω hω
      have hωm := Fintype.mem_piFinset.mp hd ω; simp only [hω, ↓reduceIte] at hωm
      have hdP : d ω ∣ P := (Nat.mem_divisors.mp hωm).1
      have hsq : Squarefree (d ω) := (prod_primes_squarefree hPp).squarefree_of_dvd hdP
      have hd0 : d ω ≠ 0 := (Nat.pos_of_dvd_of_pos hdP (prod_primes_pos hPp)).ne'
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, cardFactors_of_squarefree hd0 hsq,
        Int.cast_pow, Int.cast_neg, Int.cast_one]
      congr 1
      refine Finset.card_bij
        (fun p hp => ⟨p, (prime_dvd_prod_primes_iff hPp (Nat.prime_of_mem_primeFactors hp)).mp
          ((Nat.dvd_of_mem_primeFactors hp).trans hdP)⟩)
        (fun p hp => mem_filter.mpr ⟨mem_attach _ _, Nat.dvd_of_mem_primeFactors hp⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun p hp => ⟨p.val, Nat.mem_primeFactors.mpr ⟨hPp p.val p.2, (mem_filter.mp hp).2, hd0⟩, Subtype.ext rfl⟩)
    rw [Finset.prod_congr rfl h1, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    congr 1; simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
    change ∑ y : Ptype, ∑ x ∈ S, (if y.val ∣ d x then 1 else 0) = _
    refine Finset.sum_congr rfl fun p _ => by simp only [toA, Finset.sum_filter]
  have hprod_loc : ∀ d,
      (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)) =
      ∏ p : Ptype, (if h : p.val ≠ 0 then @localDensity W b p.val ⟨h⟩ (toA d p) else 0) := fun d => by
    rw [← Finset.prod_attach Pset]; rfl
  constructor
  · have hsum_eq :
        ∑ d ∈ Dom, (∏ ω ∈ S, (μ (d ω) : ℝ)) *
          (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)) =
        ∏ p : Ptype, ∑ A ∈ S.powerset,
          (-1 : ℝ) ^ A.card * (if h : p.val ≠ 0 then @localDensity W b p.val ⟨h⟩ A else 0) := by
      have hbij :
          ∑ d ∈ Dom, (∏ ω ∈ S, (μ (d ω) : ℝ)) *
            (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)) =
          ∑ f ∈ Assign, ∏ p : Ptype,
            (-1 : ℝ) ^ (f p).card * (if h : p.val ≠ 0 then @localDensity W b p.val ⟨h⟩ (f p) else 0) := by
        refine Finset.sum_bij (fun d _ => toA d) htoA_mem
          (fun d₁ hd₁ d₂ hd₂ h => by rw [← hleft d₁ hd₁, ← hleft d₂ hd₂, h])
          (fun f hf => ⟨ofA f, hofA_mem f hf, hright f hf⟩)
          (fun d hd => by rw [hmu_eq d hd, hprod_loc d, ← Finset.prod_mul_distrib])
      rw [hbij, Finset.prod_univ_sum]
    have hMS : M ^ S.card = ∏ p : Ptype, (1 - (p.val : ℝ)⁻¹)⁻¹ ^ S.card := by
      dsimp only [M, P]; rw [prod_primes_div_totient_eq hPp, ← Finset.prod_pow, ← Finset.prod_attach Pset]; rfl
    rw [hsum_eq, hMS, ← Finset.prod_mul_distrib]
    let δ : Ptype → ℝ := fun p =>
      (1 - (p.val : ℝ)⁻¹)⁻¹ ^ S.card *
        (∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * (if h : p.val ≠ 0 then @localDensity W b p.val ⟨h⟩ A else 0)) - 1
    have hprod_δ : (∏ p : Ptype, (1 - (p.val : ℝ)⁻¹)⁻¹ ^ S.card *
        (∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * (if h : p.val ≠ 0 then @localDensity W b p.val ⟨h⟩ A else 0))) =
        ∏ p : Ptype, (1 + δ p) := Finset.prod_congr rfl fun p _ => by dsimp only [δ]; ring
    rw [hprod_δ]
    have hδ_le : ∀ p : Ptype, |δ p| ≤ 7000 * ((p.val : ℝ) ^ 2)⁻¹ := by
      intro p; obtain ⟨hp, hwp, _, hcop⟩ := hPset p.val p.2
      have : NeZero p.val := ⟨hp.ne_zero⟩
      have hrew : (∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card *
            (if h : p.val ≠ 0 then @localDensity W b p.val ⟨h⟩ A else 0)) =
          ∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * localDensity W b p.val A :=
        Finset.sum_congr rfl fun A _ => by rw [dite_eq_left hp.ne_zero]
      dsimp only [δ]; rw [hrew]; exact local_euler_factor_err (by omega) hcop S
    have hsum_δ : ∑ p : Ptype, |δ p| ≤ 7000 / (w : ℝ) := by
      have h1 : ∑ p : Ptype, |δ p| ≤ 7000 * ∑ p ∈ Pset, ((p : ℝ) ^ 2)⁻¹ := by
        calc _ ≤ ∑ p : Ptype, 7000 * ((p.val : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum fun p _ => hδ_le p
          _ = 7000 * ∑ p : Ptype, ((p.val : ℝ) ^ 2)⁻¹ := by rw [← Finset.mul_sum]
          _ = 7000 * ∑ p ∈ Pset, ((p : ℝ) ^ 2)⁻¹ := by
              congr 1; change ∑ x ∈ Pset.attach, ((x.val : ℝ) ^ 2)⁻¹ = _
              exact Finset.sum_attach Pset (fun p => ((p : ℝ) ^ 2)⁻¹)
      have hsub : Pset ⊆ (Finset.Ioc w Q).filter Nat.Prime := fun p hp =>
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hPset p hp).2.1, (hPset p hp).2.2.1⟩, (hPset p hp).1⟩
      have h2 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (sum_inv_sq_Ioc_le hw)
      rw [div_eq_mul_inv]; linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 7000)]
    calc _ ≤ Real.exp (∑ p : Ptype, |δ p|) - 1 := abs_prod_one_add_sub_one_le Finset.univ δ
      _ ≤ Real.exp (7000 / (w : ℝ)) - 1 := by linarith [Real.exp_le_exp.mpr hsum_δ]
      _ ≤ (2 * 7000 * Real.exp (7000 / 2)) / (w : ℝ) := exp_div_sub_one_le (by norm_num) hw
      _ = (14000 * Real.exp 3500) / (w : ℝ) := by norm_num
  · intro ω₀ hω₀
    set t : ℝ := Real.exp 1
    have ht1 : 1 ≤ t := Real.one_le_exp (by norm_num)
    have hbij :
        ∑ d ∈ Dom.filter (fun d => 2 * k ≤ (d ω₀).primeFactors.card),
          (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)) ≤
        Real.exp (-(2 * k : ℝ)) *
          ∏ p : Ptype, ∑ A ∈ S.powerset,
            (if ω₀ ∈ A then t else 1) * (if h : p.val ≠ 0 then @localDensity W b p.val ⟨h⟩ A else 0) := by
      have hexp_t : Real.exp (-(2 * k : ℝ)) = (t ^ (2 * k))⁻¹ := by
        rw [Real.exp_neg, ← Real.exp_nat_mul]; simp [t]
      rw [hexp_t, ← div_eq_inv_mul, le_div_iff₀ (pow_pos (Real.exp_pos 1) _), mul_comm,
        Finset.mul_sum, Finset.prod_univ_sum]
      have hsum_le :
          ∑ d ∈ Dom.filter (fun d => 2 * k ≤ (d ω₀).primeFactors.card),
            t ^ (2 * k) * (∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)) ≤
          ∑ d ∈ Dom,
            (∏ p : Ptype, (if ω₀ ∈ toA d p then t else 1) *
              (if h : p.val ≠ 0 then @localDensity W b p.val ⟨h⟩ (toA d p) else 0)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun d hd => ?_
        rw [Finset.prod_mul_distrib, ← hprod_loc d]
        have hloc_nn : 0 ≤ ∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0) :=
          Finset.prod_nonneg fun p hp => by
            have hp0 : p ≠ 0 := (hPp p hp).ne_zero
            have : NeZero p := ⟨hp0⟩
            rw [dite_eq_left hp0]; exact localDensity_nonneg W b p _
        split_ifs with hcard
        · refine mul_le_mul_of_nonneg_right ?_ hloc_nn
          have hpow_eq : (∏ p : Ptype, if ω₀ ∈ toA d p then t else 1) = t ^ (d ω₀).primeFactors.card := by
            rw [← Finset.prod_filter, Finset.prod_const]; congr 1
            have hωm := Fintype.mem_piFinset.mp hd ω₀; simp only [hω₀, ↓reduceIte] at hωm
            have hdP : d ω₀ ∣ P := (Nat.mem_divisors.mp hωm).1
            have hd0 : d ω₀ ≠ 0 := (Nat.pos_of_dvd_of_pos hdP (prod_primes_pos hPp)).ne'
            refine Finset.card_bij (fun p _ => p.val)
              (fun p hp => Nat.mem_primeFactors.mpr ⟨hPp p.val p.2, (mem_filter.mp (mem_filter.mp hp).2).2, hd0⟩)
              (fun _ _ _ _ h => Subtype.ext h) fun p hp => ?_
            have hpd : p ∣ d ω₀ := Nat.dvd_of_mem_primeFactors hp
            have hpP : p ∈ Pset := (prime_dvd_prod_primes_iff hPp (Nat.prime_of_mem_primeFactors hp)).mp (hpd.trans hdP)
            exact ⟨⟨p, hpP⟩, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hω₀, hpd⟩⟩, rfl⟩
          rw [hpow_eq]; exact pow_le_pow_right₀ ht1 hcard
        · exact mul_nonneg (Finset.prod_nonneg fun p _ => by split_ifs <;> positivity) hloc_nn
      have hbi : ∑ d ∈ Dom, (∏ p : Ptype, (if ω₀ ∈ toA d p then t else 1) *
            (if h : p.val ≠ 0 then @localDensity W b p.val ⟨h⟩ (toA d p) else 0)) =
          ∑ f ∈ Assign, ∏ p : Ptype, (if ω₀ ∈ f p then t else 1) *
            (if h : p.val ≠ 0 then @localDensity W b p.val ⟨h⟩ (f p) else 0) :=
        Finset.sum_bij (fun d _ => toA d) htoA_mem
          (fun d₁ hd₁ d₂ hd₂ h => by rw [← hleft d₁ hd₁, ← hleft d₂ hd₂, h])
          (fun f hf => ⟨ofA f, hofA_mem f hf, hright f hf⟩) (fun _ _ => rfl)
      exact hsum_le.trans_eq hbi
    have hprod_le :
        ∏ p : Ptype, (∑ A ∈ S.powerset, (if ω₀ ∈ A then t else 1) *
          (if h : p.val ≠ 0 then @localDensity W b p.val ⟨h⟩ A else 0)) ≤
        Real.exp (1090 + 33 * Real.log (Real.log (Q : ℝ))) := by
      have hfac : ∀ p : Ptype,
          (∑ A ∈ S.powerset, (if ω₀ ∈ A then t else 1) *
            (if h : p.val ≠ 0 then @localDensity W b p.val ⟨h⟩ A else 0)) ≤
          Real.exp (11 * (p.val : ℝ)⁻¹ + 1024 * ((p.val : ℝ) ^ 2)⁻¹) := by
        intro p; obtain ⟨hp, _, _, hcop⟩ := hPset p.val p.2
        have : NeZero p.val := ⟨hp.ne_zero⟩
        have hrew : (∑ A ∈ S.powerset, (if ω₀ ∈ A then t else 1) *
              (if h : p.val ≠ 0 then @localDensity W b p.val ⟨h⟩ A else 0)) =
            ∑ A ∈ S.powerset, (if ω₀ ∈ A then Real.exp 1 else 1) * localDensity W b p.val A :=
          Finset.sum_congr rfl fun A _ => by rw [dite_eq_left hp.ne_zero]
        rw [hrew]; exact local_chernoff_factor_le hcop S ω₀
      have h1 : ∏ p : Ptype, (∑ A ∈ S.powerset, (if ω₀ ∈ A then t else 1) *
            (if h : p.val ≠ 0 then @localDensity W b p.val ⟨h⟩ A else 0)) ≤
          ∏ p : Ptype, Real.exp (11 * (p.val : ℝ)⁻¹ + 1024 * ((p.val : ℝ) ^ 2)⁻¹) :=
        prod_le_prod_nn (fun p _ => Finset.sum_nonneg fun A _ => by
          have hp0 : p.val ≠ 0 := (hPp p.val p.2).ne_zero
          have : NeZero p.val := ⟨hp0⟩
          rw [dite_eq_left hp0]
          exact mul_nonneg (by split_ifs <;> positivity) (localDensity_nonneg W b p.val A)) (fun p _ => hfac p)
      rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
      have hsubP : Pset ⊆ (Finset.Icc 1 Q).filter Nat.Prime := fun p hp =>
        mem_filter.mpr ⟨mem_Icc.mpr ⟨(hPQ p hp).1.pos, (hPQ p hp).2⟩, (hPQ p hp).1⟩
      have hsubIoc : Pset ⊆ (Finset.Ioc w Q).filter Nat.Prime := fun p hp =>
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hPset p hp).2.1, (hPset p hp).2.2.1⟩, (hPset p hp).1⟩
      have hs1 : ∑ p : Ptype, (p.val : ℝ)⁻¹ ≤ 6 + 3 * Real.log (Real.log (Q : ℝ)) := by
        change ∑ p ∈ Pset.attach, (p.val : ℝ)⁻¹ ≤ _
        rw [Finset.sum_attach Pset (fun p => (p : ℝ)⁻¹)]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsubP fun _ _ _ => by positivity).trans (sum_inv_prime_le Q hQ)
      have hs2 : ∑ p : Ptype, ((p.val : ℝ) ^ 2)⁻¹ ≤ 1 := by
        change ∑ p ∈ Pset.attach, ((p.val : ℝ) ^ 2)⁻¹ ≤ _
        rw [Finset.sum_attach Pset (fun p => ((p : ℝ) ^ 2)⁻¹)]
        exact ((Finset.sum_le_sum_of_subset_of_nonneg hsubIoc fun _ _ _ => by positivity).trans
          (sum_inv_sq_Ioc_le hw)).trans (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ w)))
      exact h1.trans (Real.exp_le_exp.mpr (by linarith))
    have hM8 : M ^ S.card ≤ Real.exp (64 + 24 * Real.log (Real.log (Q : ℝ))) := by
      have hQlog : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
      calc M ^ S.card ≤ M ^ 8 := pow_le_pow_right₀ (prod_primes_div_totient_ge_one hPp)
            ((Finset.card_le_univ S).trans (by decide))
        _ ≤ (Real.exp 8 * (Real.log (Q : ℝ)) ^ 3) ^ 8 :=
            pow_le_pow_left₀ (by positivity) (prod_primes_div_totient_le hQ hPQ) 8
        _ = Real.exp 64 * (Real.log (Q : ℝ)) ^ 24 := by
            rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul]; norm_num
        _ = Real.exp (64 + 24 * Real.log (Real.log (Q : ℝ))) := by
            rw [Real.exp_add]; congr 1
            rw [show (24 : ℝ) * Real.log (Real.log (Q : ℝ)) = Real.log ((Real.log (Q : ℝ)) ^ (24 : ℕ)) by
              rw [Real.log_pow]; push_cast; ring, Real.exp_log (pow_pos hQlog 24)]
    calc _ ≤ M ^ S.card * (Real.exp (-(2 * k : ℝ)) * Real.exp (1090 + 33 * Real.log (Real.log (Q : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hbij.trans (mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le)) (by positivity)
      _ ≤ Real.exp (64 + 24 * Real.log (Real.log (Q : ℝ))) *
          (Real.exp (-(2 * k : ℝ)) * Real.exp (1090 + 33 * Real.log (Real.log (Q : ℝ)))) :=
          mul_le_mul_of_nonneg_right hM8 (by positivity)
      _ = Real.exp (1154 + 57 * Real.log (Real.log (Q : ℝ)) - (2 * k : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end

end MrtTt2018
