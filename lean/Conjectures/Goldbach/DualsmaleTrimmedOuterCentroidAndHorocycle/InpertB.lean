import Mathlib
import Conjectures.Goldbach.DualsmaleTrimmedOuterCentroidAndHorocycle.InpertA

/-! Helper module for region INPERT of DualsmaleTrimmedOuterCentroidAndHorocycle (part B). -/

namespace DualsmaleTOC

section inp_helpers_b

open MeasureTheory
lemma inp_geom_Icc (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (s K : ℕ) (hs : 1 ≤ s) :
    Finset.sum (Finset.Icc s K) (fun i => x ^ (i - 1)) ≤ x ^ (s - 1) / (1 - x) := by
  have hsub : Finset.Icc s K ⊆ Finset.Ico s (K + 1) := by
    intro i hi; simp only [Finset.mem_Icc, Finset.mem_Ico] at hi ⊢; omega
  have h1 : Finset.sum (Finset.Icc s K) (fun i => x ^ (i - 1)) ≤
      Finset.sum (Finset.Ico s (K + 1)) (fun i => x ^ (i - 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => pow_nonneg hx0 _)
  refine h1.trans ?_
  by_cases hsK : s ≤ K + 1
  · rw [Finset.sum_Ico_eq_sum_range]
    have e : ∀ j ∈ Finset.range (K + 1 - s), x ^ (s + j - 1) = x ^ (s - 1) * x ^ j := by
      intro j _
      rw [← pow_add]; congr 1; omega
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    have hg : Finset.sum (Finset.range (K + 1 - s)) (fun j => x ^ j) ≤ 1 / (1 - x) := by
      have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := K + 1 - s) hx0 hx1
      rw [Finset.range_eq_Ico]
      calc Finset.sum (Finset.Ico 0 (K + 1 - s)) (fun j => x ^ j) ≤ x ^ 0 / (1 - x) := h
        _ = 1 / (1 - x) := by rw [pow_zero]
    calc x ^ (s - 1) * Finset.sum (Finset.range (K + 1 - s)) (fun j => x ^ j)
        ≤ x ^ (s - 1) * (1 / (1 - x)) := mul_le_mul_of_nonneg_left hg (pow_nonneg hx0 _)
      _ = x ^ (s - 1) / (1 - x) := by ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    have : 0 < 1 - x := by linarith
    positivity

lemma inp_geom_Icc_t (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (s K t : ℕ) (hs : t ≤ s) :
    Finset.sum (Finset.Icc s K) (fun i => x ^ (i - t)) ≤ x ^ (s - t) / (1 - x) := by
  have hsub : Finset.Icc s K ⊆ Finset.Ico s (K + 1) := by
    intro i hi; simp only [Finset.mem_Icc, Finset.mem_Ico] at hi ⊢; omega
  have h1 : Finset.sum (Finset.Icc s K) (fun i => x ^ (i - t)) ≤
      Finset.sum (Finset.Ico s (K + 1)) (fun i => x ^ (i - t)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => pow_nonneg hx0 _)
  refine h1.trans ?_
  by_cases hsK : s ≤ K + 1
  · rw [Finset.sum_Ico_eq_sum_range]
    have e : ∀ j ∈ Finset.range (K + 1 - s), x ^ (s + j - t) = x ^ (s - t) * x ^ j := by
      intro j _
      rw [← pow_add]; congr 1; omega
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    have hg : Finset.sum (Finset.range (K + 1 - s)) (fun j => x ^ j) ≤ 1 / (1 - x) := by
      have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := K + 1 - s) hx0 hx1
      rw [Finset.range_eq_Ico]
      calc Finset.sum (Finset.Ico 0 (K + 1 - s)) (fun j => x ^ j) ≤ x ^ 0 / (1 - x) := h
        _ = 1 / (1 - x) := by rw [pow_zero]
    calc x ^ (s - t) * Finset.sum (Finset.range (K + 1 - s)) (fun j => x ^ j)
        ≤ x ^ (s - t) * (1 / (1 - x)) := mul_le_mul_of_nonneg_left hg (pow_nonneg hx0 _)
      _ = x ^ (s - t) / (1 - x) := by ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    have : 0 < 1 - x := by linarith
    positivity

lemma inp_apow (m : ℕ) (hm : 239 ≤ m) (r a : ℝ) (hr1 : r ≤ 1) (ha0 : 0 ≤ a)
    (ha : a ^ 2 ≤ (1 - r ^ 2) * (1 - 1 / (((m + 2 : ℕ) : ℝ)))) :
    a ^ (m + 2) ≤ 61 / 100 ∧ a ^ (m + 2 - 1) ≤ 61 / 100 := by
  have hmR : (239 : ℝ) ≤ m := by exact_mod_cast hm
  have hNR : (((m + 2 : ℕ) : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  have hNb : (1 : ℝ) ≤ (((m + 2 : ℕ) : ℝ)) := by rw [hNR]; linarith
  have hinv : 1 / (((m + 2 : ℕ) : ℝ)) ≤ 1 / 241 := by
    rw [hNR, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hinv0 : 0 ≤ 1 / (((m + 2 : ℕ) : ℝ)) := by positivity
  have ha2 : a ^ 2 ≤ 1 - 1 / (((m + 2 : ℕ) : ℝ)) := by
    have h1 : (1 - r ^ 2) ≤ 1 := by nlinarith [sq_nonneg r]
    have h2 : 0 ≤ 1 - 1 / (((m + 2 : ℕ) : ℝ)) := by linarith
    calc a ^ 2 ≤ (1 - r ^ 2) * (1 - 1 / (((m + 2 : ℕ) : ℝ))) := ha
      _ ≤ 1 * (1 - 1 / (((m + 2 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_right h1 h2
      _ = _ := one_mul _
  have hpowN : (1 - 1 / (((m + 2 : ℕ) : ℝ))) ^ (m + 2) ≤ 36788 / 100000 :=
    (inp_pow_le_eminus _ hNb (m + 2) (by push_cast; ring)).trans inp_exp_neg_one_le
  constructor
  · have h1 : (a ^ (m + 2)) ^ 2 ≤ 36788 / 100000 := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact (pow_le_pow_left₀ (sq_nonneg a) ha2 _).trans hpowN
    have h0 : 0 ≤ a ^ (m + 2) := pow_nonneg ha0 _
    nlinarith
  · have hon := inp_onem_pow m 1 hm (by norm_num)
    have h1 : (a ^ (m + 2 - 1)) ^ 2 ≤ 36788 / 100000 / (1 - ((1 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ))) := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact (pow_le_pow_left₀ (sq_nonneg a) ha2 _).trans hon
    have hden : (240 : ℝ) / 241 ≤ 1 - ((1 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ)) := by
      rw [Nat.cast_one]; linarith
    have h2 : 36788 / 100000 / (1 - ((1 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ))) ≤ 3721 / 10000 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h0 : 0 ≤ a ^ (m + 2 - 1) := pow_nonneg ha0 _
    nlinarith

lemma inp_ratios (m : ℕ) (hm : 239 ≤ m) (q : ℝ) (hq0 : 0 ≤ q)
    (f1 : 4 * inp_ee ^ 3 * q * m ≤ 3 * (9 / 100) ^ 2 * ((m : ℝ) - 2) ^ 2)
    (f2 : inp_ee * q * m * 20 ≤ 2 * (9 / 100) ^ 2 * ((m : ℝ) - 19) ^ 2)
    (f3 : inp_ee * q ≤ (55 / 100) ^ 2) :
    (∀ k, 2 ≤ k → k < 20 → inp_beta q m (k + 1) ≤ (9 / 100) * inp_beta q m k) ∧
    (∀ k, 20 ≤ k → k < m / 2 → inp_beta q m (k + 1) ≤ (55 / 100) * inp_beta q m k) := by
  have hmR : (239 : ℝ) ≤ m := by exact_mod_cast hm
  have hee : 0 < inp_ee := by unfold inp_ee; norm_num
  constructor
  · intro k hk2 hk20
    by_cases hk : k = 2
    · subst hk
      exact inp_beta_ratio2 q hq0 m (by omega) (9 / 100) (by norm_num) f1
    · apply inp_beta_ratio q hq0 m k (by omega) (by omega) (9 / 100) (by norm_num)
      have hkR : (k : ℝ) + 1 ≤ 20 := by
        have : k + 1 ≤ 20 := by omega
        exact_mod_cast this
      have hk19 : (k : ℝ) ≤ 19 := by
        have : k ≤ 19 := by omega
        exact_mod_cast this
      have hmk : (m : ℝ) - 19 ≤ (m : ℝ) - k := by linarith
      have h0 : (0 : ℝ) ≤ (m : ℝ) - 19 := by linarith
      have hsq : ((m : ℝ) - 19) ^ 2 ≤ ((m : ℝ) - k) ^ 2 := pow_le_pow_left₀ h0 hmk 2
      have h1 : inp_ee * q * m * ((k : ℝ) + 1) ≤ inp_ee * q * m * 20 :=
        mul_le_mul_of_nonneg_left hkR (by positivity)
      have h2 : 2 * (9 / 100 : ℝ) ^ 2 * ((m : ℝ) - 19) ^ 2 ≤ 2 * (9 / 100) ^ 2 * ((m : ℝ) - k) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
      linarith
  · intro k hk20 hkK
    apply inp_beta_ratio q hq0 m k (by omega) (by omega) (55 / 100) (by norm_num)
    have h2k : 2 * ((k : ℝ) + 1) ≤ m := by
      have : 2 * (k + 1) ≤ m := by omega
      exact_mod_cast this
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hmk : (m : ℝ) / 2 ≤ (m : ℝ) - k := by linarith
    have hsq : ((m : ℝ) / 2) ^ 2 ≤ ((m : ℝ) - k) ^ 2 := pow_le_pow_left₀ (by linarith) hmk 2
    have h1 : (m : ℝ) * ((k : ℝ) + 1) ≤ 2 * ((m : ℝ) / 2) ^ 2 := by nlinarith
    have h2 : inp_ee * q * (m * ((k : ℝ) + 1)) ≤ (55 / 100) ^ 2 * (m * ((k : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right f3 (by positivity)
    have h3 : (55 / 100 : ℝ) ^ 2 * (m * ((k : ℝ) + 1)) ≤ (55 / 100) ^ 2 * (2 * ((m : ℝ) - k) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith
    nlinarith

lemma inp_Ebeta (m : ℕ) (hm : 239 ≤ m) (q : ℝ) (hq0 : 0 ≤ q) (E : ℕ → ℝ) (hE0 : ∀ k, 0 ≤ E k)
    (hE2 : E 2 ≤ q * m / 2)
    (hEk : ∀ k, 3 ≤ k → k ≤ m → E k ^ 2 ≤ (inp_ee * q * m / k) ^ k) :
    ∀ k, 2 ≤ k → k ≤ m → E k ≤ inp_beta q m k * ((m.choose k : ℕ) : ℝ) := by
  have hmR : (239 : ℝ) ≤ m := by exact_mod_cast hm
  have hee : 0 < inp_ee := by unfold inp_ee; norm_num
  intro k hk2 hkm
  have hC : (0 : ℝ) < ((m.choose k : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hkm
  by_cases hk : k = 2
  · subst hk
    unfold inp_beta
    rw [if_pos rfl, Nat.cast_choose_two]
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have e : q / ((m : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) - 1) / 2) = q * m / 2 := by
      field_simp
    rw [e]; exact hE2
  · have hk3 : 3 ≤ k := by omega
    unfold inp_beta
    rw [if_neg hk, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hC.le, div_mul_cancel₀ _ hC.ne']
    rw [show E k = Real.sqrt (E k ^ 2) from (Real.sqrt_sq (hE0 k)).symm]
    exact Real.sqrt_le_sqrt (hEk k hk3 hkm)

lemma inp_low (m K : ℕ) (hK : K ≤ m) (r a Nr : ℝ) (hr : 0 ≤ r) (β E T : ℕ → ℝ)
    (hβ0 : ∀ k, 0 ≤ β k) (hT0 : ∀ k, 0 ≤ T k)
    (hEβ : ∀ k, 2 ≤ k → k ≤ m → E k ≤ β k * ((m.choose k : ℕ) : ℝ))
    (hTt : ∀ k, 2 ≤ k → k ≤ m → ((m : ℝ) + 1) * r ^ 2 * ((m.choose k : ℕ) : ℝ) * T k ≤
      (Nr + k + 1) + Finset.sum (Finset.range (k + 1)) (fun i =>
        ((k : ℝ) - i + 1) * (((m + 2).choose i : ℕ) : ℝ) * r ^ i * a ^ (m + 2 - i))) :
    ((m : ℝ) + 1) * r ^ 2 * Finset.sum (Finset.Icc 2 K) (fun k => E k * T k) ≤
      Nr * Finset.sum (Finset.Icc 2 K) (fun k => β k) +
      Finset.sum (Finset.Icc 2 K) (fun k => ((k : ℝ) - (0 : ℕ) + 1) * β k) +
      Finset.sum (Finset.range (K + 1)) (fun i => ((((m + 2).choose i : ℕ) : ℝ) * r ^ i * a ^ (m + 2 - i)) *
        Finset.sum (Finset.Icc (max 2 i) K) (fun k => ((k : ℝ) - i + 1) * β k)) := by
  have hstep : ∀ k ∈ Finset.Icc 2 K, ((m : ℝ) + 1) * r ^ 2 * (E k * T k) ≤
      β k * ((Nr + k + 1) + Finset.sum (Finset.range (k + 1)) (fun i =>
        ((k : ℝ) - i + 1) * ((((m + 2).choose i : ℕ) : ℝ) * r ^ i * a ^ (m + 2 - i)))) := by
    intro k hk
    obtain ⟨hk2, hkK⟩ := Finset.mem_Icc.mp hk
    have h1 := hTt k hk2 (by omega)
    have h2 := hEβ k hk2 (by omega)
    have hA : 0 ≤ ((m : ℝ) + 1) * r ^ 2 * T k := mul_nonneg (by positivity) (hT0 k)
    have e : Finset.sum (Finset.range (k + 1)) (fun i =>
        ((k : ℝ) - i + 1) * ((((m + 2).choose i : ℕ) : ℝ) * r ^ i * a ^ (m + 2 - i))) =
        Finset.sum (Finset.range (k + 1)) (fun i =>
        ((k : ℝ) - i + 1) * (((m + 2).choose i : ℕ) : ℝ) * r ^ i * a ^ (m + 2 - i)) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    rw [e]
    calc ((m : ℝ) + 1) * r ^ 2 * (E k * T k) = E k * (((m : ℝ) + 1) * r ^ 2 * T k) := by ring
      _ ≤ (β k * ((m.choose k : ℕ) : ℝ)) * (((m : ℝ) + 1) * r ^ 2 * T k) :=
          mul_le_mul_of_nonneg_right h2 hA
      _ = β k * (((m : ℝ) + 1) * r ^ 2 * ((m.choose k : ℕ) : ℝ) * T k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (hβ0 k)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hstep).trans (le_of_eq ?_)
  have hsw := inp_swap β (fun i => (((m + 2).choose i : ℕ) : ℝ) * r ^ i * a ^ (m + 2 - i)) K
  simp only [mul_add, Finset.sum_add_distrib] at hsw ⊢
  rw [hsw, Finset.mul_sum]
  congr 1
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  push_cast
  ring

lemma inp_range_split (f : ℕ → ℝ) (K : ℕ) (hK : 20 ≤ K) :
    Finset.sum (Finset.range (K + 1)) f = f 0 + f 1 + f 2 + Finset.sum (Finset.Icc 3 19) f +
      Finset.sum (Finset.Icc 20 K) f := by
  have h1 : Finset.range (K + 1) = {0, 1, 2} ∪ (Finset.Icc 3 19 ∪ Finset.Icc 20 K) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc]; omega
  have hd1 : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.Icc 3 19 ∪ Finset.Icc 20 K) := by
    rw [Finset.disjoint_left]; intro i hi hi2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_Icc] at hi hi2
    omega
  have hd2 : Disjoint (Finset.Icc 3 19) (Finset.Icc 20 K) := by
    rw [Finset.disjoint_left]; intro i hi hi2
    simp only [Finset.mem_Icc] at hi hi2; omega
  rw [h1, Finset.sum_union hd1, Finset.sum_union hd2]
  simp [Finset.sum_insert, Finset.sum_singleton]
  ring

lemma inp_mid_sum (K3 r : ℝ) (hK3 : 0 ≤ K3) (hr : 0 ≤ r) (b β W : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hbβ : ∀ i, 3 ≤ i → i ≤ 19 → b i * β i ≤ r * K3 * (34 / 100) ^ (i - 1))
    (hW : ∀ i, 3 ≤ i → i ≤ 19 → W i ≤ β i * (12076 / 10000 + (9 / 100) ^ (20 - i) * 45)) :
    Finset.sum (Finset.Icc 3 19) (fun i => b i * W i) ≤ r * K3 * (2116 / 10000) := by
  have hterm : ∀ i ∈ Finset.Icc 3 19, b i * W i ≤
      r * K3 * ((12076 / 10000) * (34 / 100) ^ (i - 1) + 45 * (34 / 100) ^ 19) := by
    intro i hi
    obtain ⟨h3, h19⟩ := Finset.mem_Icc.mp hi
    have hw := hW i h3 h19
    have hbb := hbβ i h3 h19
    have hc : (9 / 100 : ℝ) ^ (20 - i) * (34 / 100) ^ (i - 1) ≤ (34 / 100) ^ 19 := by
      have h1 : (9 / 100 : ℝ) ^ (20 - i) ≤ (34 / 100) ^ (20 - i) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      calc (9 / 100 : ℝ) ^ (20 - i) * (34 / 100) ^ (i - 1) ≤ (34 / 100) ^ (20 - i) * (34 / 100) ^ (i - 1) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (34 / 100) ^ 19 := by rw [← pow_add]; congr 1; omega
    have hω0 : 0 ≤ 12076 / 10000 + (9 / 100 : ℝ) ^ (20 - i) * 45 := by positivity
    calc b i * W i ≤ b i * (β i * (12076 / 10000 + (9 / 100) ^ (20 - i) * 45)) :=
          mul_le_mul_of_nonneg_left hw (hb i)
      _ = (b i * β i) * (12076 / 10000 + (9 / 100) ^ (20 - i) * 45) := by ring
      _ ≤ (r * K3 * (34 / 100) ^ (i - 1)) * (12076 / 10000 + (9 / 100) ^ (20 - i) * 45) :=
          mul_le_mul_of_nonneg_right hbb hω0
      _ = r * K3 * ((12076 / 10000) * (34 / 100) ^ (i - 1) +
            45 * ((9 / 100) ^ (20 - i) * (34 / 100) ^ (i - 1))) := by ring
      _ ≤ r * K3 * ((12076 / 10000) * (34 / 100) ^ (i - 1) + 45 * (34 / 100) ^ 19) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hg := inp_geom_Icc (34 / 100) (by norm_num) (by norm_num) 3 19 (by norm_num)
  have hcard : Finset.sum (Finset.Icc 3 19) (fun _ => (45 : ℝ) * (34 / 100) ^ 19) = 17 * (45 * (34 / 100) ^ 19) := by
    rw [Finset.sum_const]; simp
  rw [hcard]
  have : (12076 / 10000 : ℝ) * Finset.sum (Finset.Icc 3 19) (fun i => (34 / 100 : ℝ) ^ (i - 1)) ≤
      (12076 / 10000) * ((34 / 100) ^ (3 - 1) / (1 - 34 / 100)) :=
    mul_le_mul_of_nonneg_left hg (by norm_num)
  have hn : (12076 / 10000 : ℝ) * ((34 / 100) ^ (3 - 1) / (1 - 34 / 100)) + 17 * (45 * (34 / 100) ^ 19) ≤ 2116 / 10000 := by
    norm_num
  linarith

lemma inp_high_sum (K4 r : ℝ) (hK4 : 0 ≤ K4) (hr : 0 ≤ r) (K : ℕ) (b β W : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hbβ : ∀ i, 20 ≤ i → i ≤ K → b i * β i ≤ r * K4 * (47 / 100) ^ (i - 1))
    (hW : ∀ i, 20 ≤ i → i ≤ K → W i ≤ β i * (1 / (1 - 55 / 100) + (55 / 100) / (1 - 55 / 100) ^ 2)) :
    Finset.sum (Finset.Icc 20 K) (fun i => b i * W i) ≤ r * K4 * (1 / 10000) := by
  have hterm : ∀ i ∈ Finset.Icc 20 K, b i * W i ≤ r * K4 * ((47 / 100) ^ (i - 1) * 5) := by
    intro i hi
    obtain ⟨h20, hK⟩ := Finset.mem_Icc.mp hi
    have hw := hW i h20 hK
    have hbb := hbβ i h20 hK
    have hω : (1 / (1 - 55 / 100) + (55 / 100) / (1 - 55 / 100) ^ 2 : ℝ) ≤ 5 := by norm_num
    have hω0 : (0 : ℝ) ≤ 1 / (1 - 55 / 100) + (55 / 100) / (1 - 55 / 100) ^ 2 := by norm_num
    calc b i * W i ≤ b i * (β i * (1 / (1 - 55 / 100) + (55 / 100) / (1 - 55 / 100) ^ 2)) :=
          mul_le_mul_of_nonneg_left hw (hb i)
      _ = (b i * β i) * (1 / (1 - 55 / 100) + (55 / 100) / (1 - 55 / 100) ^ 2) := by ring
      _ ≤ (r * K4 * (47 / 100) ^ (i - 1)) * 5 := by
          apply mul_le_mul hbb hω hω0 (by positivity)
      _ = r * K4 * ((47 / 100) ^ (i - 1) * 5) := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hg := inp_geom_Icc (47 / 100) (by norm_num) (by norm_num) 20 K (by norm_num)
  have hn : (47 / 100 : ℝ) ^ (20 - 1) / (1 - 47 / 100) * 5 ≤ 1 / 10000 := by norm_num
  calc Finset.sum (Finset.Icc 20 K) (fun i => (47 / 100 : ℝ) ^ (i - 1)) * 5
      ≤ (47 / 100 : ℝ) ^ (20 - 1) / (1 - 47 / 100) * 5 := mul_le_mul_of_nonneg_right hg (by norm_num)
    _ ≤ 1 / 10000 := hn

set_option maxHeartbeats 2000000 in

lemma inp_regT (m : ℕ) (hm : 239 ≤ m) (q : ℝ) (hq0 : 0 ≤ q)
    (f1 : 4 * inp_ee ^ 3 * q * m ≤ 3 * (9 / 100) ^ 2 * ((m : ℝ) - 2) ^ 2)
    (f2 : inp_ee * q * m * 20 ≤ 2 * (9 / 100) ^ 2 * ((m : ℝ) - 19) ^ 2)
    (f3 : inp_ee * q ≤ (55 / 100) ^ 2)
    (f4 : inp_ee * q * m ≤ Real.exp 1 * (289 / 2500) * ((m : ℝ) + 2 - 19))
    (f5 : 2 * inp_ee * q ≤ Real.exp 1 * (2209 / 10000))
    (f6 : 2 * inp_ee * q ≤ 59 / 100)
    (B2 BT2 B3 B4 : ℝ)
    (g1 : q / ((m : ℝ) - 1) ≤ B2)
    (g2 : ((m : ℝ) + 1) / 2 * (q / ((m : ℝ) - 1)) * Real.sqrt (38 / 100 / (Real.exp 1 * m)) ≤ BT2)
    (g3 : Real.sqrt ((119 / 100) ^ 2 * ((41 / 100) * (inp_ee * q * m / 6))) / ((m : ℝ) + 2) ≤ B3)
    (g4 : Real.sqrt (4 ^ 2 * (inp_ee * q * m / 20)) / ((m : ℝ) + 2) ≤ B4)
    (g5 : (473 / 100) * (121 / 100) * B2 + (1475 / 1000) * (121 / 100) * BT2 +
        (1475 / 1000) * (2116 / 10000) * B3 + (1475 / 1000) * (1 / 10000) * B4 + 1 / 1000000 ≤ 1 / 100)
    (r a : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (ha0 : 0 ≤ a)
    (ha : a ^ 2 ≤ (1 - r ^ 2) * (1 - 1 / (((m + 2 : ℕ) : ℝ))))
    (hu : 5 ≤ (((m + 2 : ℕ) : ℝ)) * r)
    (E T : ℕ → ℝ) (hE0 : ∀ k, 0 ≤ E k) (hT0 : ∀ k, 0 ≤ T k)
    (hE2 : E 2 ≤ q * m / 2)
    (hEk : ∀ k, 3 ≤ k → k ≤ m → E k ^ 2 ≤ (inp_ee * q * m / k) ^ k)
    (hTs : ∀ k, T k ≤ (((m + 2 : ℕ) : ℝ)) * r ^ k / (((k : ℝ) + 1) * ((k : ℝ) + 2)))
    (hTt : ∀ k, 2 ≤ k → k ≤ m → ((m : ℝ) + 1) * r ^ 2 * ((m.choose k : ℕ) : ℝ) * T k ≤
      ((((m + 2 : ℕ) : ℝ)) * r + k + 1) + Finset.sum (Finset.range (k + 1)) (fun i =>
        ((k : ℝ) - i + 1) * (((m + 2).choose i : ℕ) : ℝ) * r ^ i * a ^ (m + 2 - i))) :
    ((m : ℝ) + 1) * r ^ 2 * Finset.sum (Finset.Icc 2 m) (fun k => E k * T k) ≤
      ((((m + 2 : ℕ) : ℝ)) * r - 161 / 100) / 100 := by
  have hmR : (239 : ℝ) ≤ m := by exact_mod_cast hm
  have hNR : (((m + 2 : ℕ) : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  have hee : 0 < inp_ee := by unfold inp_ee; norm_num
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (((m + 2 : ℕ) : ℝ)) * r - 161 / 100 := ⟨_, rfl⟩
  rw [← hDdef]
  have hD : 339 / 100 ≤ D := by rw [hDdef]; linarith
  have hNrD : (((m + 2 : ℕ) : ℝ)) * r ≤ (1475 / 1000) * D := by rw [hDdef]; nlinarith
  have hrD : r * ((m : ℝ) + 2) ≤ (1475 / 1000) * D := by rw [hNR] at hNrD; linarith
  have h1D : (1 : ℝ) ≤ (30 / 100) * D := by linarith
  obtain ⟨haN, haN1⟩ := inp_apow m hm r a hr1 ha0 ha
  obtain ⟨hr1', hr2'⟩ := inp_ratios m hm q hq0 f1 f2 f3
  have hβ0 : ∀ k, 0 ≤ inp_beta q m k := fun k => inp_beta_nonneg q hq0 m k (by omega)
  have hEβ := inp_Ebeta m hm q hq0 E hE0 hE2 hEk
  have hsplit : Finset.Icc 2 m = Finset.Icc 2 (m / 2) ∪ Finset.Icc (m / 2 + 1) m := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 2 (m / 2)) (Finset.Icc (m / 2 + 1) m) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hsplit, Finset.sum_union hdisj, mul_add]
  have htail := inp_tail m hm q r hq0 f6 hr0.le hr1 E T hE0 hT0 hEk hTs
  have hlow := inp_low m (m / 2) (by omega) r a ((((m + 2 : ℕ) : ℝ)) * r) hr0.le (inp_beta q m) E T
    hβ0 hT0 hEβ hTt
  set β : ℕ → ℝ := inp_beta q m with hβdef
  set K : ℕ := m / 2 with hKdef
  have hK20 : 20 ≤ K := by omega
  set b : ℕ → ℝ := fun i => (((m + 2).choose i : ℕ) : ℝ) * r ^ i * a ^ (m + 2 - i) with hbdef
  have hb0 : ∀ i, 0 ≤ b i := fun i => by simp only [hbdef]; positivity
  set W : ℕ → ℝ := fun i => Finset.sum (Finset.Icc (max 2 i) K) (fun k => ((k : ℝ) - i + 1) * β k) with hWdef
  have hW2 := inp_W01 β hβ0 K
  set W2 : ℝ := Finset.sum (Finset.Icc 2 K) (fun k => ((k : ℝ) - (2 : ℕ) + 1) * β k) with hW2def
  have hW2b : W2 ≤ β 2 * (121 / 100) := by
    have h := inp_Wlow β hβ0 (9 / 100) (55 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      2 20 K (by norm_num) (fun k hk1 hk2 => hr1' k hk1 hk2) (fun k hk1 hk2 => hr2' k hk1 hk2)
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ (hβ0 2)
    norm_num
  have hβ2 : β 2 = q / ((m : ℝ) - 1) := by simp [hβdef, inp_beta]
  have hW2B : W2 ≤ (121 / 100) * B2 := by
    rw [hβ2] at hW2b; linarith
  have hW20 : 0 ≤ W2 := Finset.sum_nonneg (fun k hk => by
    have : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have := hβ0 k
    push_cast; nlinarith)
  have hrs := inp_range_split (fun i => b i * W i) K hK20
  try simp only at hrs
  have hb0v : b 0 = a ^ (m + 2) := by simp [hbdef]
  have hb1v : b 1 = (((m + 2 : ℕ) : ℝ)) * r * a ^ (m + 2 - 1) := by simp [hbdef]; try ring
  have hW0 : W 0 ≤ 3 * W2 := by simpa [hWdef, hW2def] using hW2.1
  have hW1 : W 1 ≤ 2 * W2 := by simpa [hWdef, hW2def] using hW2.2.1
  have hWs : Finset.sum (Finset.Icc 2 K) (fun k => β k) ≤ W2 := hW2.2.2
  have hW0' : Finset.sum (Finset.Icc 2 K) (fun k => ((k : ℝ) - (0 : ℕ) + 1) * β k) = W 0 := by
    simp [hWdef]
  have hW2eq : W 2 = W2 := by simp [hWdef, hW2def]
  have hT2 : b 2 * W 2 ≤ (121 / 100) * (r * ((((m + 2).choose 2 : ℕ) : ℝ) * (q / ((m : ℝ) - 1))) *
      Real.sqrt (38 / 100 / (Real.exp 1 * m))) := by
    rw [hW2eq]
    have h := inp_two m hm q r a hq0 hr0.le hr1 ha0 ha
    have hb2 : b 2 * β 2 = (((m + 2).choose 2 : ℕ) : ℝ) * r ^ 2 * a ^ (m + 2 - 2) * inp_beta q m 2 := by
      simp [hbdef, hβdef]
    calc b 2 * W2 ≤ b 2 * (β 2 * (121 / 100)) := mul_le_mul_of_nonneg_left hW2b (hb0 2)
      _ = (121 / 100) * (b 2 * β 2) := by ring
      _ ≤ _ := by rw [hb2]; exact mul_le_mul_of_nonneg_left h (by norm_num)
  set K3 : ℝ := Real.sqrt ((119 / 100) ^ 2 * ((41 / 100) * (inp_ee * q * m / 6))) with hK3def
  have hmid : Finset.sum (Finset.Icc 3 19) (fun i => b i * W i) ≤ r * K3 * (2116 / 10000) := by
    apply inp_mid_sum K3 r (Real.sqrt_nonneg _) hr0.le b β W hb0
    · intro i h3 h19
      have h := inp_mid m i hm h3 h19 q r a hq0 hr0.le hr1 ha0 ha f4
      simpa [hbdef, hβdef, hK3def] using h
    · intro i h3 h19
      have h := inp_Wlow β hβ0 (9 / 100) (55 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        i 20 K (by omega) (fun k hk1 hk2 => hr1' k (by omega) hk2) (fun k hk1 hk2 => hr2' k hk1 hk2)
      have hWi : W i = Finset.sum (Finset.Icc i K) (fun k => ((k : ℝ) - i + 1) * β k) := by
        simp only [hWdef]; rw [max_eq_right (by omega)]
      rw [hWi]
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (hβ0 i))
      have hiR : (3 : ℝ) ≤ i := by exact_mod_cast h3
      have hp : (0 : ℝ) ≤ (9 / 100) ^ (20 - i) := by positivity
      have hx : ((20 : ℕ) : ℝ) - i + 1 ≤ 18 := by push_cast; linarith
      have hy : (((20 : ℕ) : ℝ) - i + 1) / (1 - 55 / 100) + (55 / 100) / (1 - 55 / 100) ^ 2 ≤ 45 := by
        have : (((20 : ℕ) : ℝ) - i + 1) / (1 - 55 / 100) ≤ 18 / (1 - 55 / 100) :=
          div_le_div_of_nonneg_right hx (by norm_num)
        have h2 : (18 : ℝ) / (1 - 55 / 100) + (55 / 100) / (1 - 55 / 100) ^ 2 ≤ 45 := by norm_num
        linarith
      have h3' : (1 : ℝ) / (1 - 9 / 100) ^ 2 ≤ 12076 / 10000 := by norm_num
      nlinarith [mul_le_mul_of_nonneg_left hy hp]
  set K4 : ℝ := Real.sqrt (4 ^ 2 * (inp_ee * q * m / 20)) with hK4def
  have hhigh : Finset.sum (Finset.Icc 20 K) (fun i => b i * W i) ≤ r * K4 * (1 / 10000) := by
    apply inp_high_sum K4 r (Real.sqrt_nonneg _) hr0.le K b β W hb0
    · intro i h20 hK
      have h := inp_high m i hm h20 (by omega) q r a hq0 hr0.le hr1 ha0 ha f5
      simpa [hbdef, hβdef, hK4def] using h
    · intro i h20 hK
      have h := inp_wsum β (55 / 100) (by norm_num) (by norm_num) i K 1 (by norm_num) hβ0
        (fun k hk1 hk2 => hr2' k (by omega) hk2)
      have hWi : W i = Finset.sum (Finset.Icc i K) (fun k => (1 + ((k : ℝ) - i)) * β k) := by
        simp only [hWdef]; rw [max_eq_right (by omega)]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [hWi]; exact h
  have hmain : ((m : ℝ) + 1) * r ^ 2 * Finset.sum (Finset.Icc 2 K) (fun k => E k * T k) ≤
      ((((m + 2 : ℕ) : ℝ)) * r) * W2 + 3 * W2 + a ^ (m + 2) * (3 * W2) +
        (((((m + 2 : ℕ) : ℝ)) * r) * a ^ (m + 2 - 1)) * (2 * W2) +
        (121 / 100) * (r * ((((m + 2).choose 2 : ℕ) : ℝ) * (q / ((m : ℝ) - 1))) *
          Real.sqrt (38 / 100 / (Real.exp 1 * m))) + r * K3 * (2116 / 10000) + r * K4 * (1 / 10000) := by
    refine hlow.trans ?_
    rw [hW0', hrs, hb0v, hb1v]
    have hNr0 : 0 ≤ (((m + 2 : ℕ) : ℝ)) * r := by positivity
    have e1 : (((m + 2 : ℕ) : ℝ)) * r * Finset.sum (Finset.Icc 2 K) (fun k => β k) ≤
        (((m + 2 : ℕ) : ℝ)) * r * W2 := mul_le_mul_of_nonneg_left hWs hNr0
    have e2 : a ^ (m + 2) * W 0 ≤ a ^ (m + 2) * (3 * W2) :=
      mul_le_mul_of_nonneg_left hW0 (pow_nonneg ha0 _)
    have e3 : (((m + 2 : ℕ) : ℝ)) * r * a ^ (m + 2 - 1) * W 1 ≤
        (((m + 2 : ℕ) : ℝ)) * r * a ^ (m + 2 - 1) * (2 * W2) :=
      mul_le_mul_of_nonneg_left hW1 (by positivity)
    linarith
  have hC2 : (((m + 2).choose 2 : ℕ) : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have hK3B : r * K3 ≤ (1475 / 1000) * D * B3 := by
    have h : K3 / ((m : ℝ) + 2) ≤ B3 := g3
    have hK3' : K3 ≤ B3 * ((m : ℝ) + 2) := by rwa [div_le_iff₀ (by linarith)] at h
    have hK30 : 0 ≤ K3 := Real.sqrt_nonneg _
    nlinarith
  have hK4B : r * K4 ≤ (1475 / 1000) * D * B4 := by
    have h : K4 / ((m : ℝ) + 2) ≤ B4 := g4
    have hK4' : K4 ≤ B4 * ((m : ℝ) + 2) := by rwa [div_le_iff₀ (by linarith)] at h
    have hK40 : 0 ≤ K4 := Real.sqrt_nonneg _
    nlinarith
  have hT2B : r * ((((m + 2).choose 2 : ℕ) : ℝ) * (q / ((m : ℝ) - 1))) *
      Real.sqrt (38 / 100 / (Real.exp 1 * m)) ≤ (1475 / 1000) * D * BT2 := by
    rw [hC2]
    have e : r * (((m : ℝ) + 2) * ((m : ℝ) + 1) / 2 * (q / ((m : ℝ) - 1))) *
        Real.sqrt (38 / 100 / (Real.exp 1 * m)) =
        (r * ((m : ℝ) + 2)) * (((m : ℝ) + 1) / 2 * (q / ((m : ℝ) - 1)) *
          Real.sqrt (38 / 100 / (Real.exp 1 * m))) := by ring
    rw [e]
    have h0 : 0 ≤ ((m : ℝ) + 1) / 2 * (q / ((m : ℝ) - 1)) * Real.sqrt (38 / 100 / (Real.exp 1 * m)) := by
      apply mul_nonneg _ (Real.sqrt_nonneg _)
      apply mul_nonneg (by positivity) (div_nonneg hq0 (by linarith))
    calc (r * ((m : ℝ) + 2)) * (((m : ℝ) + 1) / 2 * (q / ((m : ℝ) - 1)) *
          Real.sqrt (38 / 100 / (Real.exp 1 * m)))
        ≤ ((1475 / 1000) * D) * BT2 := mul_le_mul hrD g2 h0 (by positivity)
      _ = (1475 / 1000) * D * BT2 := by ring
  have hA1 : (((m + 2 : ℕ) : ℝ)) * r * W2 ≤ (1475 / 1000) * D * ((121 / 100) * B2) := by
    have := mul_le_mul hNrD hW2B hW20 (by positivity)
    linarith
  have hA2 : 3 * W2 + a ^ (m + 2) * (3 * W2) ≤ (30 / 100) * D * (483 / 100) * ((121 / 100) * B2) := by
    have h1 : a ^ (m + 2) * (3 * W2) ≤ (61 / 100) * (3 * W2) := mul_le_mul_of_nonneg_right haN (by positivity)
    have h2 : 3 * W2 + (61 / 100) * (3 * W2) = (483 / 100) * W2 := by ring
    have h3 : (483 / 100) * W2 ≤ (483 / 100) * ((121 / 100) * B2) := mul_le_mul_of_nonneg_left hW2B (by norm_num)
    have hB2 : 0 ≤ (121 / 100) * B2 := le_trans hW20 hW2B
    have h4 : (483 / 100) * ((121 / 100) * B2) ≤ (30 / 100) * D * (483 / 100) * ((121 / 100) * B2) := by
      have : (1 : ℝ) * ((483 / 100) * ((121 / 100) * B2)) ≤ ((30 / 100) * D) * ((483 / 100) * ((121 / 100) * B2)) :=
        mul_le_mul_of_nonneg_right h1D (by positivity)
      linarith
    linarith
  have hA3 : ((((m + 2 : ℕ) : ℝ)) * r * a ^ (m + 2 - 1)) * (2 * W2) ≤
      (1475 / 1000) * D * (61 / 100) * (2 * ((121 / 100) * B2)) := by
    have h1 : (((m + 2 : ℕ) : ℝ)) * r * a ^ (m + 2 - 1) ≤ (1475 / 1000) * D * (61 / 100) :=
      mul_le_mul hNrD haN1 (pow_nonneg ha0 _) (by positivity)
    have h2 : 2 * W2 ≤ 2 * ((121 / 100) * B2) := by linarith
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have htail' : ((m : ℝ) + 1) * r ^ 2 * Finset.sum (Finset.Icc (m / 2 + 1) m) (fun k => E k * T k) ≤
      D * (1 / 1000000) := by
    refine htail.trans ?_
    nlinarith
  have hB2 : 0 ≤ B2 := by
    have : 0 ≤ (121 / 100) * B2 := le_trans hW20 hW2B
    linarith
  have hfin : ((((m + 2 : ℕ) : ℝ)) * r) * W2 + 3 * W2 + a ^ (m + 2) * (3 * W2) +
        (((((m + 2 : ℕ) : ℝ)) * r) * a ^ (m + 2 - 1)) * (2 * W2) +
        (121 / 100) * (r * ((((m + 2).choose 2 : ℕ) : ℝ) * (q / ((m : ℝ) - 1))) *
          Real.sqrt (38 / 100 / (Real.exp 1 * m))) + r * K3 * (2116 / 10000) + r * K4 * (1 / 10000) +
        D * (1 / 1000000) ≤ D / 100 := by
    have h5 : D * ((473 / 100) * (121 / 100) * B2 + (1475 / 1000) * (121 / 100) * BT2 +
        (1475 / 1000) * (2116 / 10000) * B3 + (1475 / 1000) * (1 / 10000) * B4 + 1 / 1000000) ≤ D * (1 / 100) :=
      mul_le_mul_of_nonneg_left g5 (by linarith)
    have hDB2 : 0 ≤ D * B2 := mul_nonneg (by linarith) hB2
    linarith [hA1, hA2, hA3, hT2B, hK3B, hK4B]
  linarith [hmain, htail', hfin]

lemma inp_case_facts (m : ℕ) (q : ℝ) (hq0 : 0 ≤ q)
    (hcase : (239 ≤ m ∧ q ≤ 307 / 10000) ∨ (410 ≤ m ∧ q ≤ 1081 / 10000)) :
    4 * inp_ee ^ 3 * q * m ≤ 3 * (9 / 100) ^ 2 * ((m : ℝ) - 2) ^ 2 ∧
    inp_ee * q * m * 20 ≤ 2 * (9 / 100) ^ 2 * ((m : ℝ) - 19) ^ 2 ∧
    inp_ee * q ≤ (55 / 100) ^ 2 ∧
    inp_ee * q * m ≤ Real.exp 1 * (289 / 2500) * ((m : ℝ) + 2 - 19) ∧
    2 * inp_ee * q ≤ Real.exp 1 * (2209 / 10000) ∧
    2 * inp_ee * q ≤ 59 / 100 ∧
    ∃ B2 BT2 B3 B4 : ℝ, q / ((m : ℝ) - 1) ≤ B2 ∧
      ((m : ℝ) + 1) / 2 * (q / ((m : ℝ) - 1)) * Real.sqrt (38 / 100 / (Real.exp 1 * m)) ≤ BT2 ∧
      Real.sqrt ((119 / 100) ^ 2 * ((41 / 100) * (inp_ee * q * m / 6))) / ((m : ℝ) + 2) ≤ B3 ∧
      Real.sqrt (4 ^ 2 * (inp_ee * q * m / 20)) / ((m : ℝ) + 2) ≤ B4 ∧
      (473 / 100) * (121 / 100) * B2 + (1475 / 1000) * (121 / 100) * BT2 +
        (1475 / 1000) * (2116 / 10000) * B3 + (1475 / 1000) * (1 / 10000) * B4 + 1 / 1000000 ≤ 1 / 100 := by
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hee : inp_ee = 27182818286 / 10000000000 := rfl
  have key : ∀ (m0 : ℕ) (q0 B2 BT2 B3 B4 s0 : ℝ), (m0 : ℝ) ≤ m → 239 ≤ m0 → q ≤ q0 →
      q0 / ((m0 : ℝ) - 1) ≤ B2 →
      ((m0 : ℝ) + 1) / 2 * (q0 / ((m0 : ℝ) - 1)) * s0 ≤ BT2 →
      38 / 100 / (2718281828 / 1000000000 * m0) ≤ s0 ^ 2 → 0 ≤ s0 →
      (119 / 100) ^ 2 * ((41 / 100) * (27182818286 / 10000000000 * q0 / 6)) ≤ B3 ^ 2 * m0 → 0 ≤ B3 →
      4 ^ 2 * (27182818286 / 10000000000 * q0 / 20) ≤ B4 ^ 2 * m0 → 0 ≤ B4 →
      (q / ((m : ℝ) - 1) ≤ B2 ∧
      ((m : ℝ) + 1) / 2 * (q / ((m : ℝ) - 1)) * Real.sqrt (38 / 100 / (Real.exp 1 * m)) ≤ BT2 ∧
      Real.sqrt ((119 / 100) ^ 2 * ((41 / 100) * (inp_ee * q * m / 6))) / ((m : ℝ) + 2) ≤ B3 ∧
      Real.sqrt (4 ^ 2 * (inp_ee * q * m / 20)) / ((m : ℝ) + 2) ≤ B4) := by
    intro m0 q0 B2 BT2 B3 B4 s0 hm hm0 hq h1 h2 h3 hs0 h4 hB3 h5 hB4
    have hm0R : (239 : ℝ) ≤ m0 := by exact_mod_cast hm0
    have hmpos : (0 : ℝ) < m := by linarith
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hm01 : (0 : ℝ) < (m0 : ℝ) - 1 := by linarith
    have hqq : q / ((m : ℝ) - 1) ≤ q0 / ((m0 : ℝ) - 1) := by
      rw [div_le_div_iff₀ hm1 hm01]
      have hq0' : 0 ≤ q0 := le_trans hq0 hq
      nlinarith
    refine ⟨hqq.trans h1, ?_, ?_, ?_⟩
    · have hs : Real.sqrt (38 / 100 / (Real.exp 1 * m)) ≤ s0 := by
        rw [Real.sqrt_le_left hs0]
        refine le_trans ?_ h3
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hmm : ((m : ℝ) + 1) / 2 * (q / ((m : ℝ) - 1)) ≤ ((m0 : ℝ) + 1) / 2 * (q0 / ((m0 : ℝ) - 1)) := by
        rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have hq0' : 0 ≤ q0 := le_trans hq0 hq
        have : (q : ℝ) ≤ q0 := hq
        nlinarith [mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * (2 * ((m0 : ℝ) - 1)))]
      have hq0' : 0 ≤ q0 := le_trans hq0 hq
      calc ((m : ℝ) + 1) / 2 * (q / ((m : ℝ) - 1)) * Real.sqrt (38 / 100 / (Real.exp 1 * m))
          ≤ ((m0 : ℝ) + 1) / 2 * (q0 / ((m0 : ℝ) - 1)) * s0 :=
            mul_le_mul hmm hs (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (div_nonneg hq0' hm01.le))
        _ ≤ BT2 := h2
    · rw [div_le_iff₀ (by linarith), Real.sqrt_le_left (by positivity)]
      have hq' : inp_ee * q * m ≤ 27182818286 / 10000000000 * q0 * m := by
        rw [hee]; nlinarith
      have hmm : (m : ℝ) * m0 ≤ ((m : ℝ) + 2) ^ 2 := by nlinarith
      have hq0' : 0 ≤ q0 := le_trans hq0 hq
      nlinarith [mul_le_mul_of_nonneg_left hmm (sq_nonneg B3)]
    · rw [div_le_iff₀ (by linarith), Real.sqrt_le_left (by positivity)]
      have hq' : inp_ee * q * m ≤ 27182818286 / 10000000000 * q0 * m := by
        rw [hee]; nlinarith
      have hmm : (m : ℝ) * m0 ≤ ((m : ℝ) + 2) ^ 2 := by nlinarith
      have hq0' : 0 ≤ q0 := le_trans hq0 hq
      nlinarith [mul_le_mul_of_nonneg_left hmm (sq_nonneg B4)]
  rcases hcase with ⟨hm, hq⟩ | ⟨hm, hq⟩
  · have hmR : (239 : ℝ) ≤ m := by exact_mod_cast hm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hee]; nlinarith [sq_nonneg ((m : ℝ) - 239)]
    · rw [hee]; nlinarith [sq_nonneg ((m : ℝ) - 239)]
    · rw [hee]; nlinarith
    · rw [hee]; nlinarith
    · rw [hee]; nlinarith
    · rw [hee]; nlinarith
    · obtain ⟨g1, g2, g3, g4⟩ := key 239 (307 / 10000) ((307 / 10000) / 238) ((240 / 476) * (307 / 10000) * (242 / 10000))
        (582 / 100000) (168 / 10000) (242 / 10000) (by exact_mod_cast hm) le_rfl hq (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact ⟨_, _, _, _, g1, g2, g3, g4, by norm_num⟩
  · have hmR : (410 : ℝ) ≤ m := by exact_mod_cast hm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hee]; nlinarith [sq_nonneg ((m : ℝ) - 410)]
    · rw [hee]; nlinarith [sq_nonneg ((m : ℝ) - 410)]
    · rw [hee]; nlinarith
    · rw [hee]; nlinarith
    · rw [hee]; nlinarith
    · rw [hee]; nlinarith
    · obtain ⟨g1, g2, g3, g4⟩ := key 410 (1081 / 10000) ((1081 / 10000) / 409) ((411 / 818) * (1081 / 10000) * (185 / 10000))
        (833 / 100000) (24 / 1000) (185 / 10000) (by exact_mod_cast hm) (by norm_num) hq (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact ⟨_, _, _, _, g1, g2, g3, g4, by norm_num⟩

lemma inp_binom_tail (N : ℕ) (r : ℝ) (hr : 0 ≤ r) (hu : (N : ℝ) * r < 5) :
    Finset.sum (Finset.Icc 4 N) (fun j => ((N.choose j : ℕ) : ℝ) * r ^ j) ≤
      ((N : ℝ) * r) ^ 4 / 24 / (1 - (N : ℝ) * r / 5) := by
  set u : ℝ := (N : ℝ) * r with hu_def
  have hu0 : 0 ≤ u := by positivity
  have hterm : ∀ j ∈ Finset.Icc 4 N, ((N.choose j : ℕ) : ℝ) * r ^ j ≤ u ^ 4 / 24 * (u / 5) ^ (j - 4) := by
    intro j hj
    obtain ⟨hj4, _⟩ := Finset.mem_Icc.mp hj
    have h1 : ((N.choose j : ℕ) : ℝ) ≤ ((N : ℝ) ^ j) / (Nat.factorial j : ℝ) := Nat.choose_le_pow_div j N
    have hfac : (Nat.factorial 4 : ℝ) * 5 ^ (j - 4) ≤ (Nat.factorial j : ℝ) := by
      have h := @Nat.factorial_mul_pow_le_factorial 4 (j - 4)
      rw [show 4 + (j - 4) = j by omega] at h
      exact_mod_cast h
    have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hf4] at hfac
    have hjf : (0 : ℝ) < (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hrj : 0 ≤ r ^ j := pow_nonneg hr j
    calc ((N.choose j : ℕ) : ℝ) * r ^ j ≤ ((N : ℝ) ^ j) / (Nat.factorial j : ℝ) * r ^ j :=
          mul_le_mul_of_nonneg_right h1 hrj
      _ = u ^ j / (Nat.factorial j : ℝ) := by rw [hu_def, mul_pow]; ring
      _ ≤ u ^ j / (24 * 5 ^ (j - 4)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      _ = u ^ 4 / 24 * (u / 5) ^ (j - 4) := by
          have : u ^ j = u ^ 4 * u ^ (j - 4) := by rw [← pow_add]; congr 1; omega
          rw [this, div_pow]; field_simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hx0 : 0 ≤ u / 5 := by positivity
  have hx1 : u / 5 < 1 := by rw [div_lt_one (by norm_num)]; exact hu
  have hg : Finset.sum (Finset.Icc 4 N) (fun j => (u / 5) ^ (j - 4)) ≤ 1 / (1 - u / 5) := by
    have hsub : Finset.Icc 4 N ⊆ Finset.Ico 4 (N + 1) := by
      intro j hj; simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => pow_nonneg hx0 _)).trans ?_
    by_cases hN : 4 ≤ N + 1
    · rw [Finset.sum_Ico_eq_sum_range]
      have e : ∀ k ∈ Finset.range (N + 1 - 4), (u / 5) ^ (4 + k - 4) = (u / 5) ^ k :=
        fun k _ => by rw [show 4 + k - 4 = k by omega]
      rw [Finset.sum_congr rfl e]
      have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := N + 1 - 4) hx0 hx1
      rw [Finset.range_eq_Ico]
      calc Finset.sum (Finset.Ico 0 (N + 1 - 4)) (fun k => (u / 5) ^ k) ≤ (u / 5) ^ 0 / (1 - u / 5) := h
        _ = 1 / (1 - u / 5) := by rw [pow_zero]
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      have : 0 < 1 - u / 5 := by linarith
      positivity
  calc u ^ 4 / 24 * Finset.sum (Finset.Icc 4 N) (fun j => (u / 5) ^ (j - 4)) ≤ u ^ 4 / 24 * (1 / (1 - u / 5)) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ = u ^ 4 / 24 / (1 - u / 5) := by ring

lemma inp_psi_small (N : ℕ) (hN : 4 ≤ N) (Z : ℂ) (hu : (N : ℝ) * ‖Z‖ < 5) :
    ((N.choose 2 : ℕ) : ℝ) * ‖Z‖ ^ 2 - ((N.choose 3 : ℕ) : ℝ) * ‖Z‖ ^ 3 -
      ((N : ℝ) * ‖Z‖) ^ 4 / 24 / (1 - (N : ℝ) * ‖Z‖ / 5) ≤
      ‖(N : ℂ) * Z - 1 + (1 - Z) ^ N‖ := by
  have hexp : (1 - Z) ^ N = Finset.sum (Finset.range (N + 1)) (fun j => ((N.choose j : ℕ) : ℂ) * (-Z) ^ j) := by
    rw [show (1 - Z) = (-Z) + 1 by ring, add_pow]
    refine Finset.sum_congr rfl (fun j _ => by rw [one_pow]; ring)
  have hsplit : Finset.range (N + 1) = Finset.range 4 ∪ Finset.Icc 4 N := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range 4) (Finset.Icc 4 N) := by
    rw [Finset.disjoint_left]; intro j hj hj2
    simp only [Finset.mem_range, Finset.mem_Icc] at hj hj2; omega
  set S := Finset.sum (Finset.Icc 4 N) (fun j => ((N.choose j : ℕ) : ℂ) * (-Z) ^ j) with hS
  have hψ : (N : ℂ) * Z - 1 + (1 - Z) ^ N = Z ^ 2 * (((N.choose 2 : ℕ) : ℂ) - ((N.choose 3 : ℕ) : ℂ) * Z) + S := by
    rw [hexp, hsplit, Finset.sum_union hdisj]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right,
      pow_zero, pow_one, zero_add, Nat.cast_one, one_mul]
    rw [← hS]
    ring
  rw [hψ]
  have hSn : ‖S‖ ≤ ((N : ℝ) * ‖Z‖) ^ 4 / 24 / (1 - (N : ℝ) * ‖Z‖ / 5) := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (le_of_eq ?_) (inp_binom_tail N ‖Z‖ (norm_nonneg Z) hu)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [norm_mul, Complex.norm_natCast, norm_pow, norm_neg]
  have h1 : ((N.choose 2 : ℕ) : ℝ) - ((N.choose 3 : ℕ) : ℝ) * ‖Z‖ ≤
      ‖((N.choose 2 : ℕ) : ℂ) - ((N.choose 3 : ℕ) : ℂ) * Z‖ := by
    have h := norm_sub_norm_le (((N.choose 2 : ℕ) : ℂ)) (((N.choose 3 : ℕ) : ℂ) * Z)
    rw [Complex.norm_natCast, norm_mul, Complex.norm_natCast] at h
    exact h
  have h2 : ‖Z ^ 2 * (((N.choose 2 : ℕ) : ℂ) - ((N.choose 3 : ℕ) : ℂ) * Z)‖ - ‖S‖ ≤
      ‖Z ^ 2 * (((N.choose 2 : ℕ) : ℂ) - ((N.choose 3 : ℕ) : ℂ) * Z) + S‖ := by
    have h := norm_sub_norm_le (Z ^ 2 * (((N.choose 2 : ℕ) : ℂ) - ((N.choose 3 : ℕ) : ℂ) * Z) + S) S
    have h' := norm_add_le (Z ^ 2 * (((N.choose 2 : ℕ) : ℂ) - ((N.choose 3 : ℕ) : ℂ) * Z) + S) (-S)
    rw [add_neg_cancel_right, norm_neg] at h'
    linarith
  rw [norm_mul, norm_pow] at h2
  have h3 : ‖Z‖ ^ 2 * (((N.choose 2 : ℕ) : ℝ) - ((N.choose 3 : ℕ) : ℝ) * ‖Z‖) ≤
      ‖Z‖ ^ 2 * ‖((N.choose 2 : ℕ) : ℂ) - ((N.choose 3 : ℕ) : ℂ) * Z‖ :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  nlinarith

lemma inp_poly4 (u : ℝ) (h1 : 17 / 10 ≤ u) (h2 : u ≤ 5) : u ^ 4 ≤ 200 * (u - 161 / 100) := by
  have ha : 0 ≤ u - 17 / 10 := by linarith
  have hb : 0 ≤ 5 - u := by linarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) (by positivity : (0 : ℝ) ≤ u ^ 2 + 7 * u + 31),
    mul_nonneg ha hb, sq_nonneg u]

lemma inp_small_bracket (u N : ℝ) (hu0 : 0 < u) (hu : u ≤ 17 / 10) (hN : 241 ≤ N) :
    (3 / 100 : ℝ) * u ^ 2 ≤ N * (N - 1) / 2 / N ^ 2 * u ^ 2 - N ^ 3 / 6 / N ^ 3 * u ^ 3 - u ^ 4 / 24 / (1 - u / 5) := by
  have hN0 : 0 < N := by linarith
  have e1 : N * (N - 1) / 2 / N ^ 2 = 1 / 2 - 1 / (2 * N) := by field_simp; try ring
  have e2 : N ^ 3 / 6 / N ^ 3 = 1 / 6 := by field_simp
  rw [e1, e2]
  have h5 : 0 < 1 - u / 5 := by linarith
  have hinv : 1 / (2 * N) ≤ 1 / 482 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hq : u ^ 4 / 24 / (1 - u / 5) ≤ u ^ 2 * (u ^ 2 / 24 / (1 - 17 / 50)) := by
    rw [div_div, div_div, mul_div_assoc']
    apply div_le_div₀ (by positivity) (by nlinarith) (by positivity)
    nlinarith
  have hu2 : u ^ 2 ≤ 289 / 100 := by nlinarith
  have hu3 : u ^ 3 = u ^ 2 * u := by ring
  have key : u ^ 2 * (3 / 100) ≤ u ^ 2 * (1 / 2 - 1 / (2 * N) - u / 6 - u ^ 2 / 24 / (1 - 17 / 50)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : u ^ 2 / 24 / (1 - 17 / 50) ≤ (289 / 100) / 24 / (1 - 17 / 50) := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply div_le_div_of_nonneg_right hu2 (by norm_num)
    have : u / 6 ≤ 17 / 60 := by linarith
    norm_num at *
    linarith
  nlinarith [key, hq]

lemma inp_regS_fin (P Fv2 u C2 C3 A B : ℝ) (hu0 : 0 < u) (hu5 : u ≤ 5)
    (h2 : P ≤ (8 / 10000) * u ^ 4)
    (hFv1 : 17 / 10 ≤ u → u - 161 / 100 ≤ Fv2)
    (hFv2 : u ≤ 17 / 10 → C2 - C3 - u ^ 4 / 24 / (1 - u / 5) ≤ Fv2)
    (hc2 : C2 = A * u ^ 2) (hc3 : C3 ≤ B * u ^ 3)
    (hbr : u ≤ 17 / 10 → (3 / 100 : ℝ) * u ^ 2 ≤ A * u ^ 2 - B * u ^ 3 - u ^ 4 / 24 / (1 - u / 5)) :
    P * (169 / 10000) ≤ Fv2 / 100 := by
  by_cases hu17 : 17 / 10 ≤ u
  · have h1 := hFv1 hu17
    have hpoly := inp_poly4 u hu17 hu5
    nlinarith
  · rw [not_le] at hu17
    have h1 := hFv2 hu17.le
    have hb := hbr hu17.le
    have hu2 : u ^ 2 ≤ 289 / 100 := by
      have := pow_le_pow_left₀ hu0.le hu17.le 2
      norm_num at this; linarith
    have h4 : u ^ 4 ≤ (289 / 100) * u ^ 2 := by
      have : u ^ 4 = u ^ 2 * u ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hu2 (sq_nonneg _)
    have hsq0 : 0 ≤ u ^ 2 := sq_nonneg _
    nlinarith

lemma inp_regS (m : ℕ) (hm : 239 ≤ m) (q : ℝ) (hq0 : 0 ≤ q)
    (hcase : (239 ≤ m ∧ q ≤ 307 / 10000) ∨ (410 ≤ m ∧ q ≤ 1081 / 10000))
    (r : ℝ) (hr0 : 0 < r) (hu5 : (((m + 2 : ℕ) : ℝ)) * r ≤ 5)
    (E T : ℕ → ℝ) (hE0 : ∀ k, 0 ≤ E k) (hT0 : ∀ k, 0 ≤ T k)
    (hE2 : E 2 ≤ q * m / 2)
    (hEk : ∀ k, 3 ≤ k → k ≤ m → E k ^ 2 ≤ (inp_ee * q * m / k) ^ k)
    (hTs : ∀ k, T k ≤ (((m + 2 : ℕ) : ℝ)) * r ^ k / (((k : ℝ) + 1) * ((k : ℝ) + 2)))
    (Fv : ℝ)
    (hFv1 : 17 / 10 ≤ (((m + 2 : ℕ) : ℝ)) * r → (((m + 2 : ℕ) : ℝ)) * r - 161 / 100 ≤ ((m : ℝ) + 1) * r ^ 2 * Fv)
    (hFv2 : (((m + 2 : ℕ) : ℝ)) * r ≤ 17 / 10 →
      ((((m + 2).choose 2 : ℕ) : ℝ)) * r ^ 2 - ((((m + 2).choose 3 : ℕ) : ℝ)) * r ^ 3 -
        ((((m + 2 : ℕ) : ℝ)) * r) ^ 4 / 24 / (1 - (((m + 2 : ℕ) : ℝ)) * r / 5) ≤ ((m : ℝ) + 1) * r ^ 2 * Fv) :
    Finset.sum (Finset.Icc 2 m) (fun k => E k * T k) ≤ Fv / 100 := by
  have hmR : (239 : ℝ) ≤ m := by exact_mod_cast hm
  have hee : inp_ee = 27182818286 / 10000000000 := rfl
  have hee0 : 0 < inp_ee := by rw [hee]; norm_num
  have hNR : (((m + 2 : ℕ) : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = (((m + 2 : ℕ) : ℝ)) := ⟨_, rfl⟩
  rw [← hNdef] at hu5 hTs hFv1 hFv2
  have hN : N = (m : ℝ) + 2 := by rw [hNdef]; exact hNR
  have hNpos : 0 < N := by rw [hN]; linarith
  set σ : ℝ := inp_ee * q * m * r ^ 2 with hσdef
  have hσ0 : 0 ≤ σ := by positivity
  have hσu : σ * N ^ 2 ≤ inp_ee * q * m * 25 := by
    have : r ^ 2 * N ^ 2 ≤ 25 := by
      have h : (N * r) ^ 2 ≤ 5 ^ 2 := pow_le_pow_left₀ (mul_pos hNpos hr0).le hu5 2
      nlinarith
    have hc : 0 ≤ inp_ee * q * m := by positivity
    calc σ * N ^ 2 = inp_ee * q * m * (r ^ 2 * N ^ 2) := by rw [hσdef]; ring
      _ ≤ inp_ee * q * m * 25 := mul_le_mul_of_nonneg_left this hc
  have hqb : q ≤ 1081 / 10000 := by rcases hcase with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  have hσs : σ ≤ 18 / 1000 := by
    have hm0 : (0 : ℝ) < m := by linarith
    have hN2 : (m : ℝ) * m ≤ N ^ 2 := by rw [hN]; nlinarith
    have h1 : σ * ((m : ℝ) * m) ≤ inp_ee * q * m * 25 := le_trans (mul_le_mul_of_nonneg_left hN2 hσ0) hσu
    have h2 : σ * m ≤ inp_ee * q * 25 := by
      have : (σ * m) * m ≤ (inp_ee * q * 25) * m := by nlinarith
      exact le_of_mul_le_mul_right this hm0
    rcases hcase with ⟨hm1, hq1⟩ | ⟨hm1, hq1⟩
    · have h3 : inp_ee * q * 25 ≤ (18 / 1000) * 239 := by rw [hee]; nlinarith
      nlinarith
    · have hm4 : (410 : ℝ) ≤ m := by exact_mod_cast hm1
      have h3 : inp_ee * q * 25 ≤ (18 / 1000) * 410 := by rw [hee]; nlinarith
      nlinarith
  have hk2 : E 2 * T 2 ≤ N * (q * m * r ^ 2) / 24 := by
    have h := hTs 2
    have h' : T 2 ≤ N * r ^ 2 / 12 := by
      refine h.trans (le_of_eq ?_); push_cast; ring
    calc E 2 * T 2 ≤ (q * m / 2) * (N * r ^ 2 / 12) :=
          mul_le_mul hE2 h' (hT0 2) (by positivity)
      _ = N * (q * m * r ^ 2) / 24 := by ring
  have hk3 : ∀ k ∈ Finset.Icc 3 m, E k * T k ≤ N * ((σ / 3) * (78 / 1000) ^ (k - 2)) / 20 := by
    intro k hk
    obtain ⟨h3, hkm⟩ := Finset.mem_Icc.mp hk
    have hkR : (3 : ℝ) ≤ k := by exact_mod_cast h3
    have hT : T k ≤ N * r ^ k / 20 := by
      refine (hTs k).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (20 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) := by nlinarith
      have h0 : 0 ≤ N * r ^ k := by positivity
      nlinarith
    have hEr : (E k * r ^ k) ^ 2 ≤ ((σ / 3) * (78 / 1000) ^ (k - 2)) ^ 2 := by
      have h := hEk k h3 hkm
      have hb : σ / k ≤ σ / 3 := div_le_div_of_nonneg_left hσ0 (by norm_num) hkR
      have hb' : σ / 3 ≤ (78 / 1000) ^ 2 := by nlinarith
      have hk0 : (0 : ℝ) < k := by linarith
      calc (E k * r ^ k) ^ 2 = E k ^ 2 * (r ^ 2) ^ k := by ring
        _ ≤ (inp_ee * q * m / k) ^ k * (r ^ 2) ^ k := mul_le_mul_of_nonneg_right h (by positivity)
        _ = (σ / k) ^ k := by rw [hσdef, ← mul_pow]; congr 1; field_simp
        _ ≤ (σ / 3) ^ k := pow_le_pow_left₀ (by positivity) hb k
        _ = (σ / 3) ^ 2 * (σ / 3) ^ (k - 2) := by rw [← pow_add]; congr 1; omega
        _ ≤ (σ / 3) ^ 2 * (((78 / 1000) ^ 2) ^ (k - 2)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb' _) (by positivity)
        _ = ((σ / 3) * (78 / 1000) ^ (k - 2)) ^ 2 := by rw [← pow_mul, mul_pow, ← pow_mul]; ring_nf
    have hEr' : E k * r ^ k ≤ (σ / 3) * (78 / 1000) ^ (k - 2) :=
      (sq_le_sq₀ (mul_nonneg (hE0 k) (pow_nonneg hr0.le k)) (by positivity)).mp hEr
    calc E k * T k ≤ E k * (N * r ^ k / 20) := mul_le_mul_of_nonneg_left hT (hE0 k)
      _ = N * (E k * r ^ k) / 20 := by ring
      _ ≤ N * ((σ / 3) * (78 / 1000) ^ (k - 2)) / 20 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hEr' (by positivity)
  have hsplit : Finset.Icc 2 m = insert 2 (Finset.Icc 3 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hsum3 : Finset.sum (Finset.Icc 3 m) (fun k => E k * T k) ≤ N * σ * (15 / 10000) := by
    refine (Finset.sum_le_sum hk3).trans ?_
    have hg : Finset.sum (Finset.Icc 3 m) (fun k => (78 / 1000 : ℝ) ^ (k - 2)) ≤ (78 / 1000) ^ (3 - 2) / (1 - 78 / 1000) :=
      inp_geom_Icc_t (78 / 1000) (by norm_num) (by norm_num) 3 m 2 (by norm_num)
    have e : Finset.sum (Finset.Icc 3 m) (fun k => N * ((σ / 3) * (78 / 1000 : ℝ) ^ (k - 2)) / 20) =
        (N * σ / 60) * Finset.sum (Finset.Icc 3 m) (fun k => (78 / 1000 : ℝ) ^ (k - 2)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [e]
    have hNσ : 0 ≤ N * σ / 60 := by rw [hN]; positivity
    calc (N * σ / 60) * Finset.sum (Finset.Icc 3 m) (fun k => (78 / 1000 : ℝ) ^ (k - 2))
        ≤ (N * σ / 60) * ((78 / 1000) ^ (3 - 2) / (1 - 78 / 1000)) := mul_le_mul_of_nonneg_left hg hNσ
      _ ≤ N * σ * (15 / 10000) := by
          have : (0 : ℝ) ≤ N * σ := by rw [hN]; positivity
          norm_num; nlinarith
  have htot : E 2 * T 2 + Finset.sum (Finset.Icc 3 m) (fun k => E k * T k) ≤ N * σ * (169 / 10000) := by
    have h1 : N * (q * m * r ^ 2) / 24 ≤ N * σ * (1534 / 100000) := by
      have hqm : q * m * r ^ 2 = σ / inp_ee := by rw [hσdef]; field_simp
      rw [hqm]
      have hN0 : 0 ≤ N * σ := by rw [hN]; positivity
      rw [hee]
      have : N * (σ / (27182818286 / 10000000000)) / 24 = N * σ * (10000000000 / (27182818286 * 24)) := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_left (by norm_num) hN0
    have hN0 : 0 ≤ N * σ := by rw [hN]; positivity
    linarith
  have hσN : (m : ℝ) + 1 ≤ N := by rw [hN]; linarith
  have hkey : ((m : ℝ) + 1) * r ^ 2 * (N * σ) ≤ inp_ee * q * (N * r) ^ 4 / N := by
    rw [hσdef, le_div_iff₀ hNpos]
    have hm0 : (0 : ℝ) ≤ m := by linarith
    have hq' : 0 ≤ inp_ee * q := by positivity
    have : ((m : ℝ) + 1) * (m : ℝ) ≤ N * N := by rw [hN]; nlinarith
    have e : ((m : ℝ) + 1) * r ^ 2 * (N * (inp_ee * q * m * r ^ 2)) * N =
        (inp_ee * q * r ^ 4 * N ^ 2) * (((m : ℝ) + 1) * m) := by ring
    rw [e]
    have e2 : inp_ee * q * (N * r) ^ 4 = (inp_ee * q * r ^ 4 * N ^ 2) * (N * N) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hqN : inp_ee * q / N ≤ 8 / 10000 := by
    rw [div_le_iff₀ hNpos, hN, hee]
    rcases hcase with ⟨hm1, hq1⟩ | ⟨hm1, hq1⟩
    · nlinarith
    · have : (410 : ℝ) ≤ m := by exact_mod_cast hm1
      nlinarith
  have hu0 : 0 < N * r := mul_pos hNpos hr0
  have h2 : ((m : ℝ) + 1) * r ^ 2 * (N * σ) ≤ (8 / 10000) * (N * r) ^ 4 := by
    refine hkey.trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hqN (by positivity)
  have hc2 : ((((m + 2).choose 2 : ℕ) : ℝ)) * r ^ 2 = N * (N - 1) / 2 / N ^ 2 * (N * r) ^ 2 := by
    rw [Nat.cast_choose_two, ← hNdef]; field_simp
  have hc3 : ((((m + 2).choose 3 : ℕ) : ℝ)) * r ^ 3 ≤ N ^ 3 / 6 / N ^ 3 * (N * r) ^ 3 := by
    have h := Nat.choose_le_pow_div (α := ℝ) 3 (m + 2)
    have h' : ((((m + 2).choose 3 : ℕ) : ℝ)) ≤ N ^ 3 / 6 := by
      rw [hNdef]; simpa [Nat.factorial] using h
    have e : N ^ 3 / 6 / N ^ 3 * (N * r) ^ 3 = N ^ 3 / 6 * r ^ 3 := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h' (by positivity)
  have hN241 : (241 : ℝ) ≤ N := by rw [hN]; linarith
  have hfin := inp_regS_fin (((m : ℝ) + 1) * r ^ 2 * (N * σ)) (((m : ℝ) + 1) * r ^ 2 * Fv) (N * r)
    (((((m + 2).choose 2 : ℕ) : ℝ)) * r ^ 2) (((((m + 2).choose 3 : ℕ) : ℝ)) * r ^ 3)
    (N * (N - 1) / 2 / N ^ 2) (N ^ 3 / 6 / N ^ 3) hu0 hu5 h2 hFv1 hFv2 hc2 hc3
    (fun h => inp_small_bracket (N * r) N hu0 h hN241)
  have hr2 : 0 < ((m : ℝ) + 1) * r ^ 2 := by positivity
  have hfinal : (N * σ) * (169 / 10000) ≤ Fv / 100 := by
    rw [← mul_le_mul_iff_of_pos_left hr2]
    have e1 : ((m : ℝ) + 1) * r ^ 2 * ((N * σ) * (169 / 10000)) = (((m : ℝ) + 1) * r ^ 2 * (N * σ)) * (169 / 10000) := by ring
    have e2 : ((m : ℝ) + 1) * r ^ 2 * (Fv / 100) = (((m : ℝ) + 1) * r ^ 2 * Fv) / 100 := by ring
    rw [e1, e2]; exact hfin
  linarith

lemma inp_tau_straight (m k : ℕ) (Z : ℂ) (hZ1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖1 - (t : ℂ) * Z‖ ≤ 1) :
    ‖inp_tau m Z k‖ ≤ (((m + 2 : ℕ) : ℝ)) * ‖Z‖ ^ k / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  unfold inp_tau
  rw [norm_mul, Complex.norm_natCast]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖(1 - (t : ℂ)) * ((-((t : ℂ) * Z)) ^ k * (1 - (t : ℂ) * Z) ^ (m - k))‖ ≤
      (1 - t) * t ^ k * ‖Z‖ ^ k := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    obtain ⟨ht0, ht1⟩ := ht
    have h1 : ‖1 - (t : ℂ)‖ = 1 - t := by
      rw [show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have h2 : ‖(1 - (t : ℂ) * Z) ^ (m - k)‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hZ1 t ht0.le ht1)
    rw [norm_mul, norm_mul, h1, norm_pow, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht0.le, mul_pow]
    have h3 : 0 ≤ t ^ k * ‖Z‖ ^ k := by positivity
    have h4 : 0 ≤ 1 - t := by linarith
    calc (1 - t) * (t ^ k * ‖Z‖ ^ k * ‖(1 - (t : ℂ) * Z) ^ (m - k)‖) ≤ (1 - t) * (t ^ k * ‖Z‖ ^ k * 1) := by
          gcongr
      _ = (1 - t) * t ^ k * ‖Z‖ ^ k := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (zero_le_one) (Filter.Eventually.of_forall
    (fun t ht => hbound t ht)) ((by fun_prop : Continuous (fun t : ℝ => (1 - t) * t ^ k * ‖Z‖ ^ k)).intervalIntegrable 0 1)
  have hcomp : ∫ t in (0 : ℝ)..1, (1 - t) * t ^ k * ‖Z‖ ^ k = ‖Z‖ ^ k / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    have e : (fun t : ℝ => (1 - t) * t ^ k * ‖Z‖ ^ k) = fun t => ‖Z‖ ^ k * (t ^ k - t ^ (k + 1)) := by
      funext t; ring
    rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((continuous_pow k).intervalIntegrable 0 1) ((continuous_pow (k + 1)).intervalIntegrable 0 1),
      integral_pow, integral_pow]
    push_cast
    field_simp
    ring
  rw [hcomp] at hint
  have hN0 : (0 : ℝ) ≤ (((m + 2 : ℕ) : ℝ)) := by positivity
  calc (((m + 2 : ℕ) : ℝ)) * ‖∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * ((-((t : ℂ) * Z)) ^ k * (1 - (t : ℂ) * Z) ^ (m - k))‖
      ≤ (((m + 2 : ℕ) : ℝ)) * (‖Z‖ ^ k / (((k : ℝ) + 1) * ((k : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left hint hN0
    _ = _ := by ring

noncomputable def inp_g (m : ℕ) (Z : ℂ) (j : ℕ) : ℂ :=
  if j ≤ m then ((m.choose j : ℕ) : ℂ) * inp_tau m Z j else 0

noncomputable def inp_R (m : ℕ) (Z : ℂ) (j : ℕ) : ℂ :=
  (if j = 0 then ((m + 2 : ℕ) : ℂ) * Z - 1 else 0) + (if j = 1 then ((m + 2 : ℕ) : ℂ) * Z else 0) +
    (((m + 2).choose j : ℕ) : ℂ) * (-Z) ^ j * (1 - Z) ^ (m + 2 - j)

lemma inp_coeff_rec' (m : ℕ) (Z : ℂ) :
    (((m + 1 : ℕ) : ℂ) * Z ^ 2) * inp_g m Z 0 = inp_R m Z 0 ∧
    (((m + 1 : ℕ) : ℂ) * Z ^ 2) * (inp_g m Z 1 + 2 * inp_g m Z 0) = inp_R m Z 1 ∧
    ∀ k : ℕ, (((m + 1 : ℕ) : ℂ) * Z ^ 2) * (inp_g m Z (k + 2) + 2 * inp_g m Z (k + 1) + inp_g m Z k) =
      inp_R m Z (k + 2) :=
  inp_coeff_rec m Z

lemma inp_tau_taylor (m k : ℕ) (hk : 2 ≤ k) (hkm : k ≤ m) (Z : ℂ) :
    ((m : ℝ) + 1) * ‖Z‖ ^ 2 * ((m.choose k : ℕ) : ℝ) * ‖inp_tau m Z k‖ ≤
      ((((m + 2 : ℕ) : ℝ)) * ‖Z‖ + k + 1) + Finset.sum (Finset.range (k + 1)) (fun i =>
        ((k : ℝ) - i + 1) * (((m + 2).choose i : ℕ) : ℝ) * ‖Z‖ ^ i * ‖1 - Z‖ ^ (m + 2 - i)) := by
  obtain ⟨h0, h1, h2⟩ := inp_coeff_rec' m Z
  have hsol := inp_rec_solve (((m + 1 : ℕ) : ℂ) * Z ^ 2) (inp_g m Z) (inp_R m Z) h0 h1 h2 k
  have hgk : inp_g m Z k = ((m.choose k : ℕ) : ℂ) * inp_tau m Z k := by
    unfold inp_g; rw [if_pos hkm]
  rw [hgk] at hsol
  have hb := inp_coeff_bound (m + 2) k (by omega) Z
  have hR : ∀ i, inp_R m Z i = (if i = 0 then (((m + 2 : ℕ) : ℂ)) * Z - 1 else 0) +
      (if i = 1 then (((m + 2 : ℕ) : ℂ)) * Z else 0) +
      (((m + 2).choose i : ℕ) : ℂ) * (-Z) ^ i * (1 - Z) ^ (m + 2 - i) := fun i => rfl
  simp only [hR] at hsol
  rw [← hsol] at hb
  refine le_trans (le_of_eq ?_) hb
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  push_cast
  ring

lemma inp_vF (m : ℕ) (hm : 2 ≤ m) (Z : ℂ) (η : Fin m → ℂ) (hη : Finset.sum Finset.univ η = 0) :
    ((m + 2 : ℕ) : ℂ) * (∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) *
        Finset.prod Finset.univ (fun i : Fin m => (1 - (t : ℂ) * (Z * (1 + η i))))) -
      ((m + 2 : ℕ) : ℂ) * (∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * (1 - (t : ℂ) * Z) ^ m) =
    Finset.sum (Finset.Icc 2 m) (fun k => inp_esymm m η k * inp_tau m Z k) := by
  have hfun : (fun t : ℝ => (1 - (t : ℂ)) *
      Finset.prod Finset.univ (fun i : Fin m => (1 - (t : ℂ) * (Z * (1 + η i))))) =
      fun t : ℝ => Finset.sum (Finset.range (m + 1)) (fun k => inp_esymm m η k *
        ((1 - (t : ℂ)) * ((-((t : ℂ) * Z)) ^ k * (1 - (t : ℂ) * Z) ^ (m - k)))) := by
    funext t
    have h := inp_prod_expand m η (1 - (t : ℂ) * Z) (-((t : ℂ) * Z))
    have e : Finset.prod Finset.univ (fun i : Fin m => (1 - (t : ℂ) * (Z * (1 + η i)))) =
        Finset.prod Finset.univ (fun i : Fin m => (1 - (t : ℂ) * Z) + (-((t : ℂ) * Z)) * η i) :=
      Finset.prod_congr rfl (fun i _ => by ring)
    rw [e, h, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  rw [hfun, intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    have hsplit : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Icc 2 m)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have h1 : inp_esymm m η 1 = 0 := by rw [inp_esymm_one]; exact hη
    have h0 : inp_esymm m η 0 = 1 := inp_esymm_zero m η
    rw [h1, h0]
    simp only [zero_mul, intervalIntegral.integral_zero, mul_zero, zero_add, one_mul, pow_zero,
      Nat.sub_zero]
    have hk : ∀ k ∈ Finset.Icc 2 m, ((m + 2 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, inp_esymm m η k *
        ((1 - (t : ℂ)) * ((-((t : ℂ) * Z)) ^ k * (1 - (t : ℂ) * Z) ^ (m - k))) =
        inp_esymm m η k * inp_tau m Z k := by
      intro k _
      rw [intervalIntegral.integral_const_mul]
      unfold inp_tau
      ring
    rw [Finset.sum_congr rfl hk]
    ring
  · intro k _
    exact (by fun_prop : Continuous (fun t : ℝ => inp_esymm m η k *
        ((1 - (t : ℂ)) * ((-((t : ℂ) * Z)) ^ k * (1 - (t : ℂ) * Z) ^ (m - k))))).intervalIntegrable 0 1

lemma inp_variance (m : ℕ) (hm : 1 ≤ m) (w : Fin m → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) (S : ℂ)
    (hS : S = (1 / (m : ℂ)) * Finset.sum Finset.univ w) (hS0 : S ≠ 0) :
    Finset.sum Finset.univ (fun i => ‖w i / S - 1‖ ^ 2) ≤ m * (1 - ‖S‖ ^ 2) / ‖S‖ ^ 2 := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hsum : Finset.sum Finset.univ w = (m : ℂ) * S := by rw [hS]; field_simp
  have hSn : 0 < ‖S‖ := norm_pos_iff.mpr hS0
  have e1 : ∀ i, ‖w i / S - 1‖ ^ 2 = Complex.normSq (w i - S) / ‖S‖ ^ 2 := by
    intro i
    rw [show w i / S - 1 = (w i - S) / S by field_simp, norm_div, div_pow, Complex.sq_norm]
  simp_rw [e1]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have e2 : ∀ i, Complex.normSq (w i - S) = Complex.normSq (w i) + Complex.normSq S -
      2 * (w i * (starRingEnd ℂ) S).re := fun i => Complex.normSq_sub _ _
  simp_rw [e2]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have e3 : Finset.sum Finset.univ (fun i => (w i * (starRingEnd ℂ) S).re) =
      ((Finset.sum Finset.univ w) * (starRingEnd ℂ) S).re := by
    rw [Finset.sum_mul, Complex.re_sum]
  rw [e3, hsum]
  have e4 : ((m : ℂ) * S * (starRingEnd ℂ) S).re = (m : ℝ) * Complex.normSq S := by
    rw [mul_assoc, Complex.mul_conj]
    simp [Complex.ofReal_re]
  rw [e4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hw2 : Finset.sum Finset.univ (fun i => Complex.normSq (w i)) ≤ m := by
    have : ∀ i ∈ Finset.univ, Complex.normSq (w i) ≤ 1 := by
      intro i _
      rw [Complex.normSq_eq_norm_sq]
      have := hw i
      nlinarith [norm_nonneg (w i)]
    calc Finset.sum Finset.univ (fun i => Complex.normSq (w i)) ≤ Finset.sum Finset.univ (fun _ : Fin m => (1 : ℝ)) :=
          Finset.sum_le_sum this
      _ = m := by simp
  rw [Complex.normSq_eq_norm_sq]
  nlinarith

lemma inp_q1 (R : ℝ) (h : 985 / 1000 ≤ R) : (1 - R ^ 2) / R ^ 2 ≤ 307 / 10000 := by
  have hR : 0 < R ^ 2 := by positivity
  rw [div_le_iff₀ hR]; nlinarith

lemma inp_q2 (R : ℝ) (h : 95 / 100 ≤ R) : (1 - R ^ 2) / R ^ 2 ≤ 1081 / 10000 := by
  have hR : 0 < R ^ 2 := by positivity
  rw [div_le_iff₀ hR]; nlinarith

lemma inp_Z1 (Z : ℂ) (hrx : ‖Z‖ ^ 2 ≤ Z.re) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖1 - (t : ℂ) * Z‖ ≤ 1 := by
  intro t ht0 ht1
  have hsq : ‖1 - (t : ℂ) * Z‖ ^ 2 = 1 - 2 * t * Z.re + t ^ 2 * ‖Z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]; ring
  have hx0 : 0 ≤ Z.re := le_trans (sq_nonneg _) hrx
  have h1 : t ^ 2 * ‖Z‖ ^ 2 ≤ t ^ 2 * Z.re := mul_le_mul_of_nonneg_left hrx (sq_nonneg t)
  have h2 : t ^ 2 * Z.re ≤ t * Z.re := by
    apply mul_le_mul_of_nonneg_right _ hx0; nlinarith
  have h : ‖1 - (t : ℂ) * Z‖ ^ 2 ≤ 1 := by
    rw [hsq]; nlinarith
  have hn := norm_nonneg (1 - (t : ℂ) * Z)
  nlinarith

lemma inp_Zfacts (m : ℕ) (hm : 239 ≤ m) (Z : ℂ) (hZre : Z.re < 95 / 100)
    (hD : (2 * ((m + 2 : ℕ) : ℝ) - 1) * ‖Z‖ ^ 2 - 2 * ((m + 2 : ℕ) : ℝ) * Z.re + 1 ≤ 0) :
    0 < Z.re ∧ ‖Z‖ ^ 2 ≤ Z.re ∧ ‖Z‖ ≤ 1 ∧
      ‖1 - Z‖ ^ 2 ≤ (1 - ‖Z‖ ^ 2) * (1 - 1 / (((m + 2 : ℕ) : ℝ))) := by
  have hmR : (239 : ℝ) ≤ m := by exact_mod_cast hm
  have hN : (((m + 2 : ℕ) : ℝ)) = (m : ℝ) + 2 := by push_cast; ring
  rw [hN] at hD ⊢
  set N : ℝ := (m : ℝ) + 2 with hNdef
  have hN0 : 241 ≤ N := by rw [hNdef]; linarith
  have hr2 : 0 ≤ ‖Z‖ ^ 2 := sq_nonneg _
  have hx0 : 0 < Z.re := by
    have : 0 ≤ (2 * N - 1) * ‖Z‖ ^ 2 := mul_nonneg (by linarith) hr2
    nlinarith
  have hrx : ‖Z‖ ^ 2 ≤ Z.re := by
    have h1 : (2 * N - 1) * ‖Z‖ ^ 2 ≤ 2 * N * Z.re - 1 := by linarith
    have h2 : 2 * N * Z.re - 1 ≤ (2 * N - 1) * Z.re := by nlinarith
    have h3 : 0 < 2 * N - 1 := by linarith
    have h4 : (2 * N - 1) * ‖Z‖ ^ 2 ≤ (2 * N - 1) * Z.re := le_trans h1 h2
    exact le_of_mul_le_mul_left h4 h3
  have hr1 : ‖Z‖ ≤ 1 := by
    have : ‖Z‖ ^ 2 ≤ 1 := by linarith
    nlinarith [norm_nonneg Z]
  refine ⟨hx0, hrx, hr1, ?_⟩
  have ha2 : ‖1 - Z‖ ^ 2 = 1 - 2 * Z.re + ‖Z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]; ring
  rw [ha2]
  have hNp : 0 < N := by linarith
  have h1 : 1 + (2 * N - 1) * ‖Z‖ ^ 2 ≤ 2 * N * Z.re := by linarith
  rw [show (1 - ‖Z‖ ^ 2) * (1 - 1 / N) = 1 - ‖Z‖ ^ 2 - (1 - ‖Z‖ ^ 2) / N by ring]
  have h2 : (1 - ‖Z‖ ^ 2) / N ≤ 2 * Z.re - 2 * ‖Z‖ ^ 2 := by
    rw [div_le_iff₀ hNp]; nlinarith
  linarith

lemma inp_core (m : ℕ) (ζ : Fin (m + 2 - 1) → ℂ) (j_in j_out : Fin (m + 2 - 1))
    (hne : ∀ j : Fin (m + 2 - 1), ζ j ≠ 0)
    (hmin2 : ∀ j : Fin (m + 2 - 1), j ≠ j_in → ‖ζ j_out‖ ≤ ‖ζ j‖) (R : ℝ)
    (hR : R = ‖(1 / ((m + 2 - 2 : ℕ) : ℂ)) *
      Finset.sum (Finset.univ.erase j_in) (fun j => ((‖ζ j_out‖ : ℂ) / ζ j))‖)
    (hcase : (241 ≤ m + 2 ∧ (985 : ℝ) / 1000 ≤ R) ∨ (412 ≤ m + 2 ∧ (95 : ℝ) / 100 ≤ R)) (Z : ℂ)
    (hZ : Z = ζ j_in * Finset.sum (Finset.univ.erase j_in) (fun j => 1 / ζ j) / ((m + 2 - 2 : ℕ) : ℂ))
    (hZre : Z.re < (95 : ℝ) / 100)
    (hD : (2 * ((m + 2 : ℕ) : ℝ) - 1) * ‖Z‖ ^ 2 - 2 * ((m + 2 : ℕ) : ℝ) * Z.re + 1 ≤ 0) :
    ‖((m + 2 - 1 + 1 : ℕ) : ℂ) * (∫ t in (0 : ℝ)..1,
        Finset.prod Finset.univ (fun j : Fin (m + 2 - 1) => (1 - (t : ℂ) * (ζ j_in / ζ j)))) -
      ((m + 2 - 1 + 1 : ℕ) : ℂ) * (∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * (1 - (t : ℂ) * Z) ^ (m + 2 - 1 - 1))‖ ≤
      (1 / 100 : ℝ) *
        ‖((m + 2 - 1 + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * (1 - (t : ℂ) * Z) ^ (m + 2 - 1 - 1)‖ := by
  have hm : 239 ≤ m := by rcases hcase with h | h <;> omega
  have hmR : (239 : ℝ) ≤ m := by exact_mod_cast hm
  rw [show m + 2 - 1 + 1 = m + 2 by omega, show m + 2 - 1 - 1 = m by omega]
  rw [show m + 2 - 2 = m by omega] at hR hZ
  obtain ⟨hx0, hrx, hr1, ha⟩ := inp_Zfacts m hm Z hZre hD
  let jin : Fin (m + 1) := j_in
  let σA : Fin m → Fin (m + 1) := jin.succAbove
  have hσ : ∀ i, σA i ≠ j_in := fun i => Fin.succAbove_ne jin i
  have herase : ∀ f : Fin (m + 2 - 1) → ℂ, Finset.sum (Finset.univ.erase j_in) f =
      Finset.sum Finset.univ (fun i : Fin m => f (σA i)) := by
    intro f
    have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ j_in)
    have h2 : Finset.sum Finset.univ f = f j_in + Finset.sum Finset.univ (fun i : Fin m => f (σA i)) :=
      Fin.sum_univ_succAbove f jin
    linear_combination h1 + h2
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  obtain ⟨z, hzdef⟩ : ∃ z : Fin m → ℂ, z = fun i => ζ j_in / ζ (σA i) := ⟨_, rfl⟩
  have hZz : Z = (1 / (m : ℂ)) * Finset.sum Finset.univ z := by
    rw [hZ, herase, hzdef]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    field_simp
  have hZ0 : Z ≠ 0 := by
    intro h; rw [h] at hx0; simp at hx0
  obtain ⟨η, hηdef⟩ : ∃ η : Fin m → ℂ, η = fun i => z i / Z - 1 := ⟨_, rfl⟩
  have hzη : ∀ i, z i = Z * (1 + η i) := by intro i; rw [hηdef]; field_simp; ring
  have hηsum : Finset.sum Finset.univ η = 0 := by
    rw [hηdef]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    have : Finset.sum Finset.univ z = (m : ℂ) * Z := by rw [hZz]; field_simp
    rw [this]; simp; field_simp; ring
  have hprod : ∀ t : ℝ, Finset.prod Finset.univ (fun j : Fin (m + 2 - 1) => (1 - (t : ℂ) * (ζ j_in / ζ j))) =
      (1 - (t : ℂ)) * Finset.prod Finset.univ (fun i : Fin m => (1 - (t : ℂ) * (Z * (1 + η i)))) := by
    intro t
    have h := Fin.prod_univ_succAbove (fun j : Fin (m + 2 - 1) => (1 - (t : ℂ) * (ζ j_in / ζ j))) jin
    refine h.trans ?_
    have h1 : (1 - (t : ℂ) * (ζ j_in / ζ jin)) = 1 - (t : ℂ) := by
      rw [show (jin : Fin (m + 2 - 1)) = j_in from rfl, div_self (hne j_in), mul_one]
    rw [h1]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← hzη i, hzdef]
  have hint : (∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin (m + 2 - 1) => (1 - (t : ℂ) * (ζ j_in / ζ j)))) =
      ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * Finset.prod Finset.univ (fun i : Fin m => (1 - (t : ℂ) * (Z * (1 + η i)))) := by
    congr 1; funext t; exact hprod t
  rw [hint, inp_vF m (by omega) Z η hηsum]
  have hρ0 : 0 < ‖ζ j_out‖ := norm_pos_iff.mpr (hne j_out)
  have hρC : ((‖ζ j_out‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  obtain ⟨w, hwdef⟩ : ∃ w : Fin m → ℂ, w = fun i => ((‖ζ j_out‖ : ℝ) : ℂ) / ζ (σA i) := ⟨_, rfl⟩
  have hw1 : ∀ i, ‖w i‖ ≤ 1 := by
    intro i
    rw [hwdef]
    simp only
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le, div_le_one (norm_pos_iff.mpr (hne _))]
    exact hmin2 (σA i) (hσ i)
  obtain ⟨S, hSdef⟩ : ∃ S : ℂ, S = (1 / (m : ℂ)) * Finset.sum Finset.univ w := ⟨_, rfl⟩
  have hRS : R = ‖S‖ := by
    rw [hR, herase, hSdef, hwdef]
  have hzw : ∀ i, z i = (ζ j_in / ((‖ζ j_out‖ : ℝ) : ℂ)) * w i := by
    intro i; rw [hzdef, hwdef]
    simp only
    field_simp
  have hZS : Z = (ζ j_in / ((‖ζ j_out‖ : ℝ) : ℂ)) * S := by
    rw [hZz, hSdef]
    simp_rw [hzw]
    rw [← Finset.mul_sum]; ring
  have hS0 : S ≠ 0 := by
    intro h; rw [h, mul_zero] at hZS; exact hZ0 hZS
  have hηw : ∀ i, η i = w i / S - 1 := by
    intro i; rw [hηdef]
    simp only
    rw [hzw i, hZS]
    rw [mul_div_mul_left _ _ (div_ne_zero (hne j_in) hρC)]
  have hV : Finset.sum Finset.univ (fun i => ‖η i‖ ^ 2) ≤ m * (1 - R ^ 2) / R ^ 2 := by
    rw [hRS]
    simp_rw [hηw]
    exact inp_variance m (by omega) w hw1 S hSdef hS0
  have hR0 : 0 < R := by rcases hcase with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  have hR1 : R ≤ 1 := by
    rw [hRS, hSdef, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hmpos : (0 : ℝ) < m := by linarith
    rw [div_mul_eq_mul_div, one_mul, div_le_one hmpos]
    refine (norm_sum_le _ _).trans ?_
    calc Finset.sum Finset.univ (fun i => ‖w i‖) ≤ Finset.sum Finset.univ (fun _ : Fin m => (1 : ℝ)) :=
          Finset.sum_le_sum (fun i _ => hw1 i)
      _ = m := by simp
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = (1 - R ^ 2) / R ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hqdef]; apply div_nonneg _ (by positivity)
    have : R ^ 2 ≤ 1 := by nlinarith
    linarith
  have hqcase : (239 ≤ m ∧ q ≤ 307 / 10000) ∨ (410 ≤ m ∧ q ≤ 1081 / 10000) := by
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by rw [hqdef]; exact inp_q1 R h2⟩
    · exact Or.inr ⟨by omega, by rw [hqdef]; exact inp_q2 R h2⟩
  have hVq : Finset.sum Finset.univ (fun i => ‖η i‖ ^ 2) ≤ q * m := by
    refine hV.trans (le_of_eq ?_); rw [hqdef]; ring
  have hE0 : ∀ k, 0 ≤ ‖inp_esymm m η k‖ := fun k => norm_nonneg _
  have hE2 : ‖inp_esymm m η 2‖ ≤ q * m / 2 := (inp_esymm_two_le m η hηsum).trans (by linarith [hVq])
  have hEk : ∀ k, 3 ≤ k → k ≤ m → ‖inp_esymm m η k‖ ^ 2 ≤ (inp_ee * q * m / k) ^ k := by
    intro k hk3 hkm
    refine (inp_lens_sq m k η (by omega) hkm hηsum).trans ?_
    have hV0 : 0 ≤ Finset.sum Finset.univ (fun i => ‖η i‖ ^ 2) := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    have he := inp_ee_bounds.1
    calc Real.exp 1 * Finset.sum Finset.univ (fun i => ‖η i‖ ^ 2) ≤ inp_ee * (q * m) :=
          mul_le_mul he hVq hV0 (by unfold inp_ee; norm_num)
      _ = inp_ee * q * m := by ring
  have hT0 : ∀ k, 0 ≤ ‖inp_tau m Z k‖ := fun k => norm_nonneg _
  have hTs : ∀ k, ‖inp_tau m Z k‖ ≤ (((m + 2 : ℕ) : ℝ)) * ‖Z‖ ^ k / (((k : ℝ) + 1) * ((k : ℝ) + 2)) :=
    fun k => inp_tau_straight m k Z (inp_Z1 Z hrx)
  have hTt : ∀ k, 2 ≤ k → k ≤ m → ((m : ℝ) + 1) * ‖Z‖ ^ 2 * ((m.choose k : ℕ) : ℝ) * ‖inp_tau m Z k‖ ≤
      ((((m + 2 : ℕ) : ℝ)) * ‖Z‖ + k + 1) + Finset.sum (Finset.range (k + 1)) (fun i =>
        ((k : ℝ) - i + 1) * (((m + 2).choose i : ℕ) : ℝ) * ‖Z‖ ^ i * ‖1 - Z‖ ^ (m + 2 - i)) :=
    fun k hk hkm => inp_tau_taylor m k hk hkm Z
  have hsum : ‖Finset.sum (Finset.Icc 2 m) (fun k => inp_esymm m η k * inp_tau m Z k)‖ ≤
      Finset.sum (Finset.Icc 2 m) (fun k => ‖inp_esymm m η k‖ * ‖inp_tau m Z k‖) := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [norm_mul]
  refine hsum.trans ?_
  have hcl := inp_closed m Z
  have hr0 : 0 < ‖Z‖ := norm_pos_iff.mpr hZ0
  have hFn : ((m : ℝ) + 1) * ‖Z‖ ^ 2 * ‖((m + 2 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * (1 - (t : ℂ) * Z) ^ m‖ =
      ‖((m + 2 : ℕ) : ℂ) * Z - 1 + (1 - Z) ^ (m + 2)‖ := by
    rw [← hcl, norm_mul (((m + 1 : ℕ) : ℂ) * Z ^ 2), norm_mul ((m + 1 : ℕ) : ℂ), norm_pow,
      Complex.norm_natCast]
    push_cast; ring
  have hapow := inp_apow m hm ‖Z‖ ‖1 - Z‖ hr1 (norm_nonneg _) ha
  have hLB : (((m + 2 : ℕ) : ℝ)) * ‖Z‖ - 161 / 100 ≤ ((m : ℝ) + 1) * ‖Z‖ ^ 2 *
      ‖((m + 2 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * (1 - (t : ℂ) * Z) ^ m‖ := by
    rw [hFn]
    have h1 : (((m + 2 : ℕ) : ℝ)) * ‖Z‖ - 1 ≤ ‖((m + 2 : ℕ) : ℂ) * Z - 1‖ := by
      have h := norm_sub_norm_le (((m + 2 : ℕ) : ℂ) * Z) 1
      rw [norm_mul, Complex.norm_natCast, norm_one] at h
      exact h
    have h2 : ‖((m + 2 : ℕ) : ℂ) * Z - 1‖ ≤
        ‖((m + 2 : ℕ) : ℂ) * Z - 1 + (1 - Z) ^ (m + 2)‖ + ‖(1 - Z) ^ (m + 2)‖ := by
      have h := norm_sub_le (((m + 2 : ℕ) : ℂ) * Z - 1 + (1 - Z) ^ (m + 2)) ((1 - Z) ^ (m + 2))
      rw [add_sub_cancel_right] at h
      exact h
    have h3 : ‖(1 - Z) ^ (m + 2)‖ ≤ 61 / 100 := by rw [norm_pow]; exact hapow.1
    linarith
  have hr2pos : 0 < ((m : ℝ) + 1) * ‖Z‖ ^ 2 := by positivity
  by_cases hu : (((m + 2 : ℕ) : ℝ)) * ‖Z‖ ≤ 5
  · -- small regime
    have hFv2 : (((m + 2 : ℕ) : ℝ)) * ‖Z‖ ≤ 17 / 10 →
        ((((m + 2).choose 2 : ℕ) : ℝ)) * ‖Z‖ ^ 2 - ((((m + 2).choose 3 : ℕ) : ℝ)) * ‖Z‖ ^ 3 -
          ((((m + 2 : ℕ) : ℝ)) * ‖Z‖) ^ 4 / 24 / (1 - (((m + 2 : ℕ) : ℝ)) * ‖Z‖ / 5) ≤
          ((m : ℝ) + 1) * ‖Z‖ ^ 2 *
            ‖((m + 2 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * (1 - (t : ℂ) * Z) ^ m‖ := by
      intro h17
      rw [hFn]
      exact inp_psi_small (m + 2) (by omega) Z (by linarith)
    have h := inp_regS m hm q hq0 hqcase ‖Z‖ hr0 hu (fun k => ‖inp_esymm m η k‖) (fun k => ‖inp_tau m Z k‖)
      hE0 hT0 hE2 hEk hTs _ (fun _ => hLB) hFv2
    simpa [div_eq_mul_inv, mul_comm] using h
  · rw [not_le] at hu
    obtain ⟨f1, f2, f3, f4, f5, f6, B2, BT2, B3, B4, g1, g2, g3, g4, g5⟩ := inp_case_facts m q hq0 hqcase
    have h := inp_regT m hm q hq0 f1 f2 f3 f4 f5 f6 B2 BT2 B3 B4 g1 g2 g3 g4 g5 ‖Z‖ ‖1 - Z‖ hr0 hr1
      (norm_nonneg _) ha hu.le (fun k => ‖inp_esymm m η k‖) (fun k => ‖inp_tau m Z k‖) hE0 hT0 hE2 hEk hTs hTt
    have h2 : ((m : ℝ) + 1) * ‖Z‖ ^ 2 * Finset.sum (Finset.Icc 2 m) (fun k => ‖inp_esymm m η k‖ * ‖inp_tau m Z k‖) ≤
        ((m : ℝ) + 1) * ‖Z‖ ^ 2 * ((1 / 100 : ℝ) *
          ‖((m + 2 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * (1 - (t : ℂ) * Z) ^ m‖) := by
      refine h.trans ?_
      have : (((((m + 2 : ℕ) : ℝ)) * ‖Z‖ - 161 / 100) / 100 : ℝ) ≤
          ((m : ℝ) + 1) * ‖Z‖ ^ 2 * ‖((m + 2 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * (1 - (t : ℂ) * Z) ^ m‖ / 100 := by
        linarith
      linarith
    exact le_of_mul_le_mul_left h2 hr2pos



end inp_helpers_b

end DualsmaleTOC
