import Mathlib
import Conjectures.Goldbach.Weil1948KloostermanSumSquareRootBound
import Conjectures.Goldbach.HeathBrown1982GeneralizedVaughanIdentity
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.BilinearCutoff
import Conjectures.Goldbach.DivisorCountSubpower

namespace Fkm2014Kl

open Finset KcSqrtLogInterval KcSqrtLogCutoff

/-! ## Section 1: Elementary analytic and harmonic helpers -/

lemma sum_inv_Ico_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ q ∈ Finset.Ico 1 n, (1 : ℝ) / (q : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  have hIcc : ∀ m : ℕ, 1 ≤ m → ∑ q ∈ Finset.Icc 1 m, (1 : ℝ) / (q : ℝ) ≤ 1 + Real.log (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ihk =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hs : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hn' : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hs, Finset.sum_insert hn']
        have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hk1R : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have ha := Real.log_le_sub_one_of_pos (div_pos hkR hk1R)
        rw [Real.log_div hkR.ne' hk1R.ne'] at ha
        have hb : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith [ihk hk]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hsub : Finset.Ico 1 n = Finset.Icc 1 (n - 1) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hsub]
    have hlog : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < n - 1 by omega)) (by exact_mod_cast Nat.sub_le n 1)
    linarith [hIcc (n - 1) (by omega)]

lemma exists_nat_rpow_ge (A α : ℝ) (hα : 0 < α) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → A ≤ (N : ℝ) ^ α := by
  have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ α)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h1.eventually_ge_atTop A)
  exact ⟨N₀, fun N hN => hN₀ N hN⟩

lemma log_le_inv_mul_rpow {ε x : ℝ} (hε : 0 < ε) (hx : 1 ≤ x) :
    Real.log x ≤ (1 / ε) * x ^ ε := by
  have hxpos : 0 < x := by linarith
  have h1 : Real.log (x ^ ε) ≤ x ^ ε := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos ε)]
  rw [Real.log_rpow hxpos] at h1
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hε, mul_comm]
  exact h1

lemma abel_sum_identity (A B : ℕ) (f : ℕ → ℝ) (g : ℕ → ℂ) (hAB : A < B) :
    ∑ n ∈ Finset.Ico A B, (f n : ℂ) * g n =
      (f (B - 1) : ℂ) * (∑ n ∈ Finset.Ico A B, g n) -
        ∑ t ∈ Finset.Ico A (B - 1), ((f (t + 1) - f t : ℝ) : ℂ) * (∑ n ∈ Finset.Ico A (t + 1), g n) := by
  induction B with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hAB) with rfl | hAk
    · simp
    · have h1 : Finset.Ico A (k + 1) = insert k (Finset.Ico A k) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have h2 : Finset.Ico A k = insert (k - 1) (Finset.Ico A (k - 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnk : k ∉ Finset.Ico A k := by simp
      have hnk1 : k - 1 ∉ Finset.Ico A (k - 1) := by simp
      rw [h1, Finset.sum_insert hnk, Finset.sum_insert hnk, ih hAk]
      simp only [Nat.add_sub_cancel]
      have hrhs : ∑ t ∈ Finset.Ico A k, ((f (t + 1) - f t : ℝ) : ℂ) * (∑ n ∈ Finset.Ico A (t + 1), g n) =
          ((f k - f (k - 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Ico A k, g n) +
            ∑ t ∈ Finset.Ico A (k - 1), ((f (t + 1) - f t : ℝ) : ℂ) * (∑ n ∈ Finset.Ico A (t + 1), g n) := by
        have hk1 : k - 1 + 1 = k := by omega
        conv_lhs => rw [h2, Finset.sum_insert hnk1]
        simp only [hk1]
      rw [hrhs]
      push_cast
      ring

lemma abel_log_bound (A B : ℕ) (R : ℝ) (g : ℕ → ℂ) (M : ℝ)
    (hA : 1 ≤ A) (hR : 1 ≤ R) (hBR : ∀ n ∈ Finset.Ico A B, (n : ℝ) ≤ R) (hM : 0 ≤ M)
    (hbd : ∀ t ∈ Finset.Icc A B, ‖∑ n ∈ Finset.Ico A t, g n‖ ≤ M) :
    ‖∑ n ∈ Finset.Ico A B, ((Real.log (n : ℝ) : ℝ) : ℂ) * g n‖ ≤ 2 * Real.log R * M := by
  rcases le_or_gt B A with hBA | hAB
  · have hemp : Finset.Ico A B = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hR)) hM
  · rw [abel_sum_identity A B (fun n => Real.log (n : ℝ)) g hAB]
    have hB1_mem : B - 1 ∈ Finset.Ico A B := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hB1_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < B - 1 by omega)
    have hB1_ge1 : (1 : ℝ) ≤ ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ B - 1 by omega)
    have hlogB1_le : Real.log ((B - 1 : ℕ) : ℝ) ≤ Real.log R :=
      Real.log_le_log hB1_pos (hBR (B - 1) hB1_mem)
    have hlogB1_nn : 0 ≤ Real.log ((B - 1 : ℕ) : ℝ) := Real.log_nonneg hB1_ge1
    have hterm1 : ‖((Real.log ((B - 1 : ℕ) : ℝ) : ℝ) : ℂ) * (∑ n ∈ Finset.Ico A B, g n)‖ ≤
        Real.log R * M := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogB1_nn]
      exact mul_le_mul hlogB1_le (hbd B (Finset.mem_Icc.mpr ⟨hAB.le, le_rfl⟩)) (norm_nonneg _)
        (Real.log_nonneg hR)
    have hterm2 : ‖∑ t ∈ Finset.Ico A (B - 1),
          ((Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) : ℝ) : ℂ) *
            (∑ n ∈ Finset.Ico A (t + 1), g n)‖ ≤ Real.log R * M := by
      refine le_trans (norm_sum_le _ _) ?_
      have hstep : ∑ t ∈ Finset.Ico A (B - 1),
            ‖((Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) : ℝ) : ℂ) *
              (∑ n ∈ Finset.Ico A (t + 1), g n)‖ ≤
          ∑ t ∈ Finset.Ico A (B - 1), (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) * M := by
        refine Finset.sum_le_sum (fun t ht => ?_)
        have htI := Finset.mem_Ico.mp ht
        have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
        have hdiff_nn : 0 ≤ Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) :=
          sub_nonneg.mpr (Real.log_le_log ht_pos (by exact_mod_cast Nat.le_succ t))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
        exact mul_le_mul_of_nonneg_left
          (hbd (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hdiff_nn
      refine le_trans hstep ?_
      rw [← Finset.sum_mul]
      have htel : ∑ t ∈ Finset.Ico A (B - 1), (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) =
          Real.log ((B - 1 : ℕ) : ℝ) - Real.log (A : ℝ) := by
        have htel_gen : ∀ m : ℕ, A ≤ m →
            ∑ t ∈ Finset.Ico A m, (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) =
              Real.log (m : ℝ) - Real.log (A : ℝ) := by
          intro m hm
          induction m with
          | zero =>
            have : A = 0 := by omega
            subst this; simp
          | succ k ihk =>
            rcases eq_or_lt_of_le hm with rfl | hlt
            · simp
            · have hs : Finset.Ico A (k + 1) = insert k (Finset.Ico A k) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              have hn : k ∉ Finset.Ico A k := by simp
              rw [hs, Finset.sum_insert hn, ihk (by omega)]
              ring
        exact htel_gen (B - 1) (by omega)
      rw [htel]
      have hlogA_nn : 0 ≤ Real.log (A : ℝ) := Real.log_nonneg (by exact_mod_cast hA)
      exact mul_le_mul_of_nonneg_right (by linarith) hM
    refine le_trans (norm_sub_le _ _) ?_
    linarith

lemma card_prod_eq_le {k m : ℕ} (hm : 0 < m) (S : Finset (Fin k → ℕ))
    (hS : ∀ v ∈ S, (∏ i : Fin k, v i) = m) :
    S.card ≤ (m.divisors.card) ^ k := by
  have hsub : S ⊆ Fintype.piFinset (fun _ : Fin k => m.divisors) := by
    intro v hv
    rw [Fintype.mem_piFinset]
    intro i
    refine Nat.mem_divisors.mpr ⟨?_, hm.ne'⟩
    rw [← hS v hv]
    exact Finset.dvd_prod_of_mem v (Finset.mem_univ i)
  have hcard : (Fintype.piFinset (fun _ : Fin k => m.divisors)).card = (m.divisors.card) ^ k := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact hcard ▸ Finset.card_le_card hsub

/-! ## Section 2: Kloosterman sums and correlation identities on ZMod p -/

noncomputable def Kl (p : ℕ) [Fact p.Prime] (u : ZMod p) : ℂ :=
  ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0),
    ZMod.stdAddChar (u * x + x⁻¹)

noncomputable def normKl (p : ℕ) [Fact p.Prime] (u : ZMod p) : ℂ :=
  ((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ * Kl p u

lemma conj_stdAddChar {p : ℕ} [NeZero p] (u : ZMod p) :
    (starRingEnd ℂ) (ZMod.stdAddChar u) = ZMod.stdAddChar (-u) := by
  change (starRingEnd ℂ) (ZMod.toCircle u : ℂ) = (ZMod.toCircle (-u) : ℂ)
  rw [AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

lemma orth_zmod {p : ℕ} [NeZero p] (v : ZMod p) :
    ∑ m : ZMod p, ZMod.stdAddChar (v * m) = if v = 0 then (p : ℂ) else 0 := by
  split_ifs with h
  · simp [h, AddChar.map_zero_eq_one, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)

lemma sum_units_stdAddChar {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0) :
    ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0),
      ZMod.stdAddChar (d * x) = -1 := by
  have hall : ∑ x : ZMod p, ZMod.stdAddChar (d * x) = 0 := by
    rw [orth_zmod, if_neg hd]
  have hsplit : (Finset.univ : Finset (ZMod p)) =
      insert (0 : ZMod p) ((Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0)) := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    exact eq_or_ne x 0
  have hnot : (0 : ZMod p) ∉ (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0) := by simp
  rw [hsplit, Finset.sum_insert hnot, mul_zero, AddChar.map_zero_eq_one] at hall
  exact eq_neg_of_add_eq_zero_right hall

lemma Kl_eq_Icc_sum (p : ℕ) [Fact p.Prime] (a : ℤ) (n : ℕ) :
    Kl p ((a : ZMod p) * (n : ZMod p)) =
      ∑ x ∈ Finset.Icc 1 (p - 1),
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((a * (n : ℤ) * (x : ℤ) + ((x : ZMod p)⁻¹.val : ℤ)) : ℤ) : ℂ) / (p : ℂ)) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  unfold Kl
  symm
  refine Finset.sum_bij (fun (x : ℕ) _ => (x : ZMod p)) ?_ ?_ ?_ ?_
  · intro x hx
    have hxI := Finset.mem_Icc.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hz
    have hlt : x < p := by omega
    have hv : (x : ZMod p).val = x := ZMod.val_natCast_of_lt hlt
    rw [hz, ZMod.val_zero] at hv
    omega
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 := Finset.mem_Icc.mp hx₁
    have h2 := Finset.mem_Icc.mp hx₂
    have hv1 : (x₁ : ZMod p).val = x₁ := ZMod.val_natCast_of_lt (by omega)
    have hv2 : (x₂ : ZMod p).val = x₂ := ZMod.val_natCast_of_lt (by omega)
    rw [← hv1, ← hv2, heq]
  · intro u hu
    have hne : u ≠ 0 := (Finset.mem_filter.mp hu).2
    have hlt : u.val < p := u.val_lt
    have hpos : 0 < u.val := Nat.pos_of_ne_zero (fun hz => hne (by rw [← ZMod.natCast_zmod_val u, hz]; simp))
    exact ⟨u.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ZMod.natCast_zmod_val u⟩
  · intro x _
    let z : ℤ := a * (n : ℤ) * (x : ℤ) + ((x : ZMod p)⁻¹.val : ℤ)
    have hz : (z : ZMod p) = (a : ZMod p) * (n : ZMod p) * (x : ZMod p) + (x : ZMod p)⁻¹ := by
      dsimp only [z]
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [← hz, ZMod.stdAddChar_coe]

lemma target_term_eq_normKl (p : ℕ) [Fact p.Prime] (a : ℤ) (n : ℕ) :
    ((ArithmeticFunction.vonMangoldt n / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
      (∑ x ∈ Finset.Icc 1 (p - 1),
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((a * (n : ℤ) * (x : ℤ) + ((x : ZMod p)⁻¹.val : ℤ)) : ℤ) : ℂ) / (p : ℂ))) =
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * normKl p ((a : ZMod p) * (n : ZMod p)) := by
  rw [← Kl_eq_Icc_sum p a n]
  unfold normKl
  rw [Complex.ofReal_div, div_eq_mul_inv]
  ring

lemma norm_Kl_le (p : ℕ) [Fact p.Prime] (u : ZMod p) :
    ‖Kl p u‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  have hp : p.Prime := Fact.out
  have hweil := Conjectures.Goldbach.Weil1948KloostermanSumSquareRootBound p hp (u.val : ℤ) 1 (by
    rintro ⟨_, h1⟩
    have hle := Int.le_of_dvd (by norm_num) h1
    have hp2 : 2 ≤ p := hp.two_le
    omega)
  refine le_trans (le_of_eq (congrArg norm ?_)) hweil
  have heq := Kl_eq_Icc_sum p (u.val : ℤ) 1
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Nat.cast_one, mul_one] at heq
  rw [heq]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  congr 1
  push_cast
  ring

lemma norm_normKl_le (p : ℕ) [Fact p.Prime] (u : ZMod p) :
    ‖normKl p u‖ ≤ 2 := by
  have hp : p.Prime := Fact.out
  have hsq : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  unfold normKl
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq, inv_mul_le_iff₀ hsq]
  linarith [norm_Kl_le p u]

lemma kl_sum_linear_complete {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) (h : ZMod p) :
    ∑ y : ZMod p, Kl p (c * y) * ZMod.stdAddChar (h * y) =
      if h = 0 then 0 else (p : ℂ) * ZMod.stdAddChar (-(c * h⁻¹)) := by
  unfold Kl
  have h1 : ∑ y : ZMod p, (∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0),
        ZMod.stdAddChar (c * y * x + x⁻¹)) * ZMod.stdAddChar (h * y) =
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0),
        ZMod.stdAddChar (x⁻¹) * ∑ y : ZMod p, ZMod.stdAddChar ((c * x + h) * y) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1; ring
  rw [h1]
  simp_rw [orth_zmod]
  split_ifs with hh
  · subst hh
    refine Finset.sum_eq_zero (fun x hx => ?_)
    have hne : c * x + 0 ≠ 0 := by rw [add_zero]; exact mul_ne_zero hc (Finset.mem_filter.mp hx).2
    rw [if_neg hne, mul_zero]
  · let x₀ : ZMod p := -(h * c⁻¹)
    have hx₀_ne : x₀ ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hh (inv_ne_zero hc))
    have hx₀_mem : x₀ ∈ (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀_ne⟩
    rw [Finset.sum_eq_single x₀]
    · have hzero : c * x₀ + h = 0 := by
        dsimp only [x₀]; rw [mul_neg, mul_comm h c⁻¹, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, neg_add_cancel]
      rw [if_pos hzero, mul_comm]
      congr 2
      dsimp only [x₀]
      rw [inv_neg, mul_inv, inv_inv, mul_comm]
    · intro x _ hne
      have hnz : c * x + h ≠ 0 := by
        intro hz
        apply hne
        have h2 : c * x = -h := eq_neg_of_add_eq_zero_left hz
        calc x = c⁻¹ * (c * x) := by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
          _ = c⁻¹ * (-h) := by rw [h2]
          _ = x₀ := by dsimp only [x₀]; ring
      rw [if_neg hnz, mul_zero]
    · intro hnot; exact absurd hx₀_mem hnot

lemma kl_corr_complete_zero {p : ℕ} [Fact p.Prime] {c n₁ n₂ : ZMod p}
    (hc : c ≠ 0) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hne : n₁ ≠ n₂) :
    ∑ m : ZMod p, Kl p (c * n₁ * m) * (starRingEnd ℂ) (Kl p (c * n₂ * m)) = -(p : ℂ) := by
  unfold Kl
  simp_rw [map_sum, conj_stdAddChar]
  have h1 : ∑ m : ZMod p,
        (∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0),
          ZMod.stdAddChar (c * n₁ * m * x + x⁻¹)) *
        (∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (fun y => y ≠ 0),
          ZMod.stdAddChar (-(c * n₂ * m * y + y⁻¹))) =
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0),
        ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (fun y => y ≠ 0),
          ZMod.stdAddChar (x⁻¹ - y⁻¹) *
            ∑ m : ZMod p, ZMod.stdAddChar ((c * n₁ * x - c * n₂ * y) * m) := by
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1; ring
  rw [h1]
  simp_rw [orth_zmod]
  have h2 : ∀ x ∈ (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0),
      ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (fun y => y ≠ 0),
        ZMod.stdAddChar (x⁻¹ - y⁻¹) * (if c * n₁ * x - c * n₂ * y = 0 then (p : ℂ) else 0) =
      (p : ℂ) * ZMod.stdAddChar ((1 - n₁⁻¹ * n₂) * x⁻¹) := by
    intro x hx
    have hxne : x ≠ 0 := (Finset.mem_filter.mp hx).2
    let y₀ : ZMod p := n₂⁻¹ * n₁ * x
    have hy₀_ne : y₀ ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero hn₂) hn₁) hxne
    have hy₀_mem : y₀ ∈ (Finset.univ : Finset (ZMod p)).filter (fun y => y ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀_ne⟩
    rw [Finset.sum_eq_single y₀]
    · have hzero : c * n₁ * x - c * n₂ * y₀ = 0 := by
        dsimp only [y₀]
        have : c * n₂ * (n₂⁻¹ * n₁ * x) = c * (n₂ * n₂⁻¹) * n₁ * x := by ring
        rw [this, mul_inv_cancel₀ hn₂, mul_one, sub_self]
      rw [if_pos hzero, mul_comm]
      congr 2
      dsimp only [y₀]
      rw [mul_inv, mul_inv, inv_inv]
      ring
    · intro y _ hyne
      have hnz : c * n₁ * x - c * n₂ * y ≠ 0 := by
        intro hz
        apply hyne
        have heq : c * n₂ * y = c * n₁ * x := (sub_eq_zero.mp hz).symm
        have hcn2 : c * n₂ ≠ 0 := mul_ne_zero hc hn₂
        calc y = (c * n₂)⁻¹ * (c * n₂ * y) := by rw [← mul_assoc, inv_mul_cancel₀ hcn2, one_mul]
          _ = (c * n₂)⁻¹ * (c * n₁ * x) := by rw [heq]
          _ = y₀ := by
              dsimp only [y₀]
              rw [mul_inv]
              have : c⁻¹ * n₂⁻¹ * (c * n₁ * x) = n₂⁻¹ * (c⁻¹ * c) * n₁ * x := by ring
              rw [this, inv_mul_cancel₀ hc, mul_one]
      rw [if_neg hnz, mul_zero]
    · intro hnot; exact absurd hy₀_mem hnot
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  have hd_ne : (1 : ZMod p) - n₁⁻¹ * n₂ ≠ 0 := by
    intro hz
    apply hne
    have h12 : n₁⁻¹ * n₂ = 1 := (sub_eq_zero.mp hz).symm
    calc n₁ = n₁ * (n₁⁻¹ * n₂) := by rw [h12, mul_one]
      _ = (n₁ * n₁⁻¹) * n₂ := by ring
      _ = n₂ := by rw [mul_inv_cancel₀ hn₁, one_mul]
  have hbij : ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0),
        ZMod.stdAddChar ((1 - n₁⁻¹ * n₂) * x⁻¹) =
      ∑ u ∈ (Finset.univ : Finset (ZMod p)).filter (fun u => u ≠ 0),
        ZMod.stdAddChar ((1 - n₁⁻¹ * n₂) * u) := by
    refine Finset.sum_bij (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
    · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_ne_zero (Finset.mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ heq; exact inv_injective heq
    · intro u hu; exact ⟨u⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_ne_zero (Finset.mem_filter.mp hu).2⟩, inv_inv u⟩
    · intro _ _; rfl
  rw [hbij, sum_units_stdAddChar hd_ne]
  ring

lemma kl_corr_complete_nonzero {p : ℕ} [Fact p.Prime] {c n₁ n₂ h : ZMod p}
    (hc : c ≠ 0) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hh : h ≠ 0) :
    ‖∑ m : ZMod p, Kl p (c * n₁ * m) * (starRingEnd ℂ) (Kl p (c * n₂ * m)) *
      ZMod.stdAddChar (h * m)‖ ≤ (p : ℝ) * (2 * Real.sqrt (p : ℝ) + 1) := by
  unfold Kl
  simp_rw [map_sum, conj_stdAddChar]
  have h1 : ∑ m : ZMod p,
        (∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0),
          ZMod.stdAddChar (c * n₁ * m * x + x⁻¹)) *
        (∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (fun y => y ≠ 0),
          ZMod.stdAddChar (-(c * n₂ * m * y + y⁻¹))) *
        ZMod.stdAddChar (h * m) =
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0),
        ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (fun y => y ≠ 0),
          ZMod.stdAddChar (x⁻¹ - y⁻¹) *
            ∑ m : ZMod p, ZMod.stdAddChar ((c * n₁ * x - c * n₂ * y + h) * m) := by
    simp_rw [Finset.sum_mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1; ring
  rw [h1]
  simp_rw [orth_zmod]
  let r : ZMod p := c⁻¹ * h
  have hr : r ≠ 0 := mul_ne_zero (inv_ne_zero hc) hh
  have h2 : ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0),
        ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (fun y => y ≠ 0),
          ZMod.stdAddChar (x⁻¹ - y⁻¹) *
            (if c * n₁ * x - c * n₂ * y + h = 0 then (p : ℂ) else 0) =
      (p : ℂ) * ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0 ∧ n₁ * x + r ≠ 0),
        ZMod.stdAddChar (x⁻¹ - n₂ * (n₁ * x + r)⁻¹) := by
    have hfilt : (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0 ∧ n₁ * x + r ≠ 0) =
        ((Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0)).filter (fun x => n₁ * x + r ≠ 0) := by
      ext x; simp
    conv_rhs => rw [hfilt, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [mul_ite, mul_zero]
    have hxne : x ≠ 0 := (Finset.mem_filter.mp hx).2
    by_cases hxr : n₁ * x + r = 0
    · rw [if_neg (not_not.mpr hxr)]
      refine Finset.sum_eq_zero (fun y hy => ?_)
      have hyne : y ≠ 0 := (Finset.mem_filter.mp hy).2
      have hnz : c * n₁ * x - c * n₂ * y + h ≠ 0 := by
        intro hz
        have hstep : c * (n₁ * x + r) - c * n₂ * y = 0 := by
          dsimp only [r]
          have : c * (n₁ * x + c⁻¹ * h) - c * n₂ * y = c * n₁ * x - c * n₂ * y + (c * c⁻¹) * h := by ring
          rw [this, mul_inv_cancel₀ hc, one_mul]
          exact hz
        rw [hxr, mul_zero, zero_sub, neg_eq_zero] at hstep
        exact mul_ne_zero (mul_ne_zero hc hn₂) hyne hstep
      rw [if_neg hnz, mul_zero]
    · rw [if_pos hxr]
      let y₀ : ZMod p := n₂⁻¹ * (n₁ * x + r)
      have hy₀_ne : y₀ ≠ 0 := mul_ne_zero (inv_ne_zero hn₂) hxr
      have hy₀_mem : y₀ ∈ (Finset.univ : Finset (ZMod p)).filter (fun y => y ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀_ne⟩
      rw [Finset.sum_eq_single y₀]
      · have hzero : c * n₁ * x - c * n₂ * y₀ + h = 0 := by
          dsimp only [y₀, r]
          have : c * n₁ * x - c * n₂ * (n₂⁻¹ * (n₁ * x + c⁻¹ * h)) + h =
              c * n₁ * x - c * (n₂ * n₂⁻¹) * n₁ * x - (c * c⁻¹) * (n₂ * n₂⁻¹) * h + h := by ring
          rw [this, mul_inv_cancel₀ hn₂, mul_inv_cancel₀ hc]; ring
        rw [if_pos hzero, mul_comm]
        congr 2
        dsimp only [y₀]
        rw [mul_inv, inv_inv, mul_comm]
      · intro y _ hyne
        have hnz : c * n₁ * x - c * n₂ * y + h ≠ 0 := by
          intro hz
          apply hyne
          have hstep : c * n₂ * y = c * (n₁ * x + r) := by
            dsimp only [r]
            have h3 : c * (n₁ * x + c⁻¹ * h) = c * n₁ * x + (c * c⁻¹) * h := by ring
            rw [h3, mul_inv_cancel₀ hc, one_mul]
            exact eq_of_sub_eq_zero (by linear_combination -hz)
          have hcn2 : c * n₂ ≠ 0 := mul_ne_zero hc hn₂
          calc y = (c * n₂)⁻¹ * (c * n₂ * y) := by rw [← mul_assoc, inv_mul_cancel₀ hcn2, one_mul]
            _ = (c * n₂)⁻¹ * (c * (n₁ * x + r)) := by rw [hstep]
            _ = y₀ := by
                dsimp only [y₀]
                rw [mul_inv]
                have : c⁻¹ * n₂⁻¹ * (c * (n₁ * x + r)) = n₂⁻¹ * (c⁻¹ * c) * (n₁ * x + r) := by ring
                rw [this, inv_mul_cancel₀ hc, mul_one]
        rw [if_neg hnz, mul_zero]
      · intro hnot; exact absurd hy₀_mem hnot
  rw [h2]
  have hbij : ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0 ∧ n₁ * x + r ≠ 0),
        ZMod.stdAddChar (x⁻¹ - n₂ * (n₁ * x + r)⁻¹) =
      ZMod.stdAddChar (-((n₁ + n₂) * r⁻¹)) * Kl p (n₁ * n₂ * r⁻¹ * r⁻¹) - 1 := by
    have hstep1 : ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0 ∧ n₁ * x + r ≠ 0),
          ZMod.stdAddChar (x⁻¹ - n₂ * (n₁ * x + r)⁻¹) =
        ∑ z ∈ (Finset.univ : Finset (ZMod p)).filter (fun z => z ≠ 0 ∧ z ≠ 1),
          ZMod.stdAddChar ((n₂ * r⁻¹) * z + (n₁ * r⁻¹) * z⁻¹ - (n₁ + n₂) * r⁻¹) := by
      refine Finset.sum_bij (fun x _ => n₁ * x * (n₁ * x + r)⁻¹) ?_ ?_ ?_ ?_
      · intro x hx
        have ⟨hx0, hxr⟩ := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero (mul_ne_zero hn₁ hx0) (inv_ne_zero hxr), ?_⟩
        intro hz1
        have heq : n₁ * x = n₁ * x + r := by
          calc n₁ * x = (n₁ * x * (n₁ * x + r)⁻¹) * (n₁ * x + r) := by
                rw [mul_assoc, inv_mul_cancel₀ hxr, mul_one]
            _ = 1 * (n₁ * x + r) := by rw [hz1]
            _ = n₁ * x + r := one_mul _
        exact hr (by linear_combination -heq)
      · intro x₁ hx₁ x₂ hx₂ heq
        have ⟨_, hxr1⟩ := (Finset.mem_filter.mp hx₁).2
        have ⟨_, hxr2⟩ := (Finset.mem_filter.mp hx₂).2
        have hcross : n₁ * x₁ * (n₁ * x₂ + r) = n₁ * x₂ * (n₁ * x₁ + r) := by
          have h3 := congrArg (fun v => v * (n₁ * x₁ + r) * (n₁ * x₂ + r)) heq
          have hl : n₁ * x₁ * (n₁ * x₁ + r)⁻¹ * (n₁ * x₁ + r) * (n₁ * x₂ + r) =
              n₁ * x₁ * (n₁ * x₂ + r) := by
            rw [mul_assoc (n₁ * x₁), inv_mul_cancel₀ hxr1, mul_one]
          have hr' : n₁ * x₂ * (n₁ * x₂ + r)⁻¹ * (n₁ * x₁ + r) * (n₁ * x₂ + r) =
              n₁ * x₂ * (n₁ * x₁ + r) := by
            have : n₁ * x₂ * (n₁ * x₂ + r)⁻¹ * (n₁ * x₁ + r) * (n₁ * x₂ + r) =
                n₁ * x₂ * ((n₁ * x₂ + r)⁻¹ * (n₁ * x₂ + r)) * (n₁ * x₁ + r) := by ring
            rw [this, inv_mul_cancel₀ hxr2, mul_one]
          rw [hl, hr'] at h3
          exact h3
        have hdiff : n₁ * r * (x₁ - x₂) = 0 := by linear_combination hcross
        have hsub : x₁ - x₂ = 0 := (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hn₁ hr)
        exact sub_eq_zero.mp hsub
      · intro z hz
        have ⟨hz0, hz1⟩ := (Finset.mem_filter.mp hz).2
        have h1z : (1 : ZMod p) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
        let x : ZMod p := n₁⁻¹ * r * z * (1 - z)⁻¹
        have hx0 : x ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hn₁) hr) hz0) (inv_ne_zero h1z)
        have hnxr : n₁ * x + r = r * (1 - z)⁻¹ := by
          dsimp only [x]
          have h3 : n₁ * (n₁⁻¹ * r * z * (1 - z)⁻¹) = (n₁ * n₁⁻¹) * r * z * (1 - z)⁻¹ := by ring
          rw [h3, mul_inv_cancel₀ hn₁, one_mul]
          have h4 : r = r * (1 - z) * (1 - z)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ h1z, mul_one]
          calc r * z * (1 - z)⁻¹ + r = r * z * (1 - z)⁻¹ + r * (1 - z) * (1 - z)⁻¹ :=
                congrArg (r * z * (1 - z)⁻¹ + ·) h4
            _ = r * (1 - z)⁻¹ := by ring
        have hxr : n₁ * x + r ≠ 0 := by rw [hnxr]; exact mul_ne_zero hr (inv_ne_zero h1z)
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, hxr⟩, ?_⟩
        rw [hnxr]
        dsimp only [x]
        have h3 : n₁ * (n₁⁻¹ * r * z * (1 - z)⁻¹) * (r * (1 - z)⁻¹)⁻¹ =
            (n₁ * n₁⁻¹) * (r * r⁻¹) * ((1 - z)⁻¹ * (1 - z)) * z := by
          rw [mul_inv, inv_inv]; ring
        rw [h3, mul_inv_cancel₀ hn₁, mul_inv_cancel₀ hr, inv_mul_cancel₀ h1z]; ring
      · intro x hx
        have ⟨hx0, hxr⟩ := (Finset.mem_filter.mp hx).2
        congr 1
        let z : ZMod p := n₁ * x * (n₁ * x + r)⁻¹
        have h1z : 1 - z = r * (n₁ * x + r)⁻¹ := by
          dsimp only [z]
          have h3 : (1 : ZMod p) = (n₁ * x + r) * (n₁ * x + r)⁻¹ := (mul_inv_cancel₀ hxr).symm
          calc (1 : ZMod p) - n₁ * x * (n₁ * x + r)⁻¹
              = (n₁ * x + r) * (n₁ * x + r)⁻¹ - n₁ * x * (n₁ * x + r)⁻¹ := by rw [← h3]
            _ = r * (n₁ * x + r)⁻¹ := by ring
        have hinv1 : (n₁ * x + r)⁻¹ = r⁻¹ * (1 - z) := by
          rw [h1z, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
        have hinv2 : x⁻¹ = n₁ * r⁻¹ * z⁻¹ - n₁ * r⁻¹ := by
          have hzinv : z⁻¹ = (n₁ * x + r) * x⁻¹ * n₁⁻¹ := by
            dsimp only [z]
            rw [mul_inv, mul_inv, inv_inv]
            ring
          rw [hzinv]
          have h3 : n₁ * r⁻¹ * ((n₁ * x + r) * x⁻¹ * n₁⁻¹) - n₁ * r⁻¹ =
              (n₁ * n₁⁻¹) * (r⁻¹ * r) * x⁻¹ + (n₁ * n₁⁻¹) * (x * x⁻¹) * n₁ * r⁻¹ - n₁ * r⁻¹ := by ring
          rw [h3, mul_inv_cancel₀ hn₁, inv_mul_cancel₀ hr, mul_inv_cancel₀ hx0]; ring
        change x⁻¹ - n₂ * (n₁ * x + r)⁻¹ = (n₂ * r⁻¹) * z + (n₁ * r⁻¹) * z⁻¹ - (n₁ + n₂) * r⁻¹
        rw [hinv1, hinv2]
        ring
    rw [hstep1]
    have hstep2 : ∑ z ∈ (Finset.univ : Finset (ZMod p)).filter (fun z => z ≠ 0 ∧ z ≠ 1),
          ZMod.stdAddChar ((n₂ * r⁻¹) * z + (n₁ * r⁻¹) * z⁻¹ - (n₁ + n₂) * r⁻¹) =
        (∑ z ∈ (Finset.univ : Finset (ZMod p)).filter (fun z => z ≠ 0),
          ZMod.stdAddChar ((n₂ * r⁻¹) * z + (n₁ * r⁻¹) * z⁻¹ - (n₁ + n₂) * r⁻¹)) - 1 := by
      have hset : (Finset.univ : Finset (ZMod p)).filter (fun z => z ≠ 0) =
          insert (1 : ZMod p) ((Finset.univ : Finset (ZMod p)).filter (fun z => z ≠ 0 ∧ z ≠ 1)) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hz
          by_cases h1 : z = 1
          · exact Or.inl h1
          · exact Or.inr ⟨hz, h1⟩
        · rintro (rfl | ⟨hz, _⟩)
          · exact one_ne_zero
          · exact hz
      have hnot : (1 : ZMod p) ∉ (Finset.univ : Finset (ZMod p)).filter (fun z => z ≠ 0 ∧ z ≠ 1) := by simp
      rw [hset, Finset.sum_insert hnot]
      have hval1 : (n₂ * r⁻¹) * (1 : ZMod p) + (n₁ * r⁻¹) * (1 : ZMod p)⁻¹ - (n₁ + n₂) * r⁻¹ = 0 := by
        rw [inv_one]; ring
      rw [hval1, AddChar.map_zero_eq_one, add_sub_cancel_left]
    rw [hstep2]
    congr 1
    unfold Kl
    rw [Finset.mul_sum]
    have hcoeff : n₂ * r⁻¹ ≠ 0 := mul_ne_zero hn₂ (inv_ne_zero hr)
    refine Finset.sum_bij (fun z _ => (n₂ * r⁻¹)⁻¹ * z⁻¹) ?_ ?_ ?_ ?_
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mul_ne_zero (inv_ne_zero hcoeff) (inv_ne_zero (Finset.mem_filter.mp hz).2)⟩
    · intro z₁ _ z₂ _ heq
      exact inv_injective (mul_left_cancel₀ (inv_ne_zero hcoeff) heq)
    · intro w hw
      have hw0 : w ≠ 0 := (Finset.mem_filter.mp hw).2
      refine ⟨((n₂ * r⁻¹) * w)⁻¹,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_ne_zero (mul_ne_zero hcoeff hw0)⟩, ?_⟩
      rw [inv_inv, ← mul_assoc, inv_mul_cancel₀ hcoeff, one_mul]
    · intro z _
      rw [← AddChar.map_add_eq_mul]
      congr 1
      have hinv_w : ((n₂ * r⁻¹)⁻¹ * z⁻¹)⁻¹ = (n₂ * r⁻¹) * z := by
        rw [mul_inv, inv_inv, inv_inv]
      have h3 : n₁ * n₂ * r⁻¹ * r⁻¹ * ((n₂ * r⁻¹)⁻¹ * z⁻¹) = n₁ * r⁻¹ * z⁻¹ := by
        have h4 : n₁ * n₂ * r⁻¹ * r⁻¹ * ((n₂ * r⁻¹)⁻¹ * z⁻¹) =
            n₁ * r⁻¹ * ((n₂ * r⁻¹) * (n₂ * r⁻¹)⁻¹) * z⁻¹ := by ring
        rw [h4, mul_inv_cancel₀ hcoeff, mul_one]
      rw [hinv_w, h3]
      ring
  rw [hbij, norm_mul, Complex.norm_natCast]
  have h1 : ‖ZMod.stdAddChar (-((n₁ + n₂) * r⁻¹)) * Kl p (n₁ * n₂ * r⁻¹ * r⁻¹) - 1‖ ≤
      2 * Real.sqrt (p : ℝ) + 1 := by
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_mul, KcSqrtLogInterval.stdAddChar_norm, one_mul, norm_one]
    linarith [norm_Kl_le p (n₁ * n₂ * r⁻¹ * r⁻¹)]
  exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg p)


/-! ## Section 3: Fourier interval completion and Type I, Type I2, Type II bounds -/

lemma intervalFourier_norm_eq_zero (p : ℕ) [NeZero p] (A : ℤ) (L : ℕ) (m : ZMod p) :
    ‖intervalFourier p A L m‖ = ‖intervalFourier p 0 L m‖ := by
  rw [intervalFourier_eq_geom A L m, intervalFourier_eq_geom 0 L m, norm_mul, norm_mul,
      stdAddChar_norm, stdAddChar_norm]

lemma intervalFourier_norm_le_cap (p : ℕ) [NeZero p] (A : ℤ) (L : ℕ) (hL : L ≤ p) (k : ZMod p) :
    ‖intervalFourier p A L k‖ ≤ kernelCap p k.val := by
  rw [intervalFourier_norm_eq_zero]
  exact cap_majorizes hL k

lemma sum_Ico_stdAddChar_eq_intervalFourier {p : ℕ} [NeZero p] (A B : ℕ) (v : ZMod p) :
    ∑ n ∈ Finset.Ico A B, ZMod.stdAddChar (v * (n : ZMod p)) =
      intervalFourier p (A : ℤ) (B - A) v := by
  rcases le_or_gt B A with hBA | hAB
  · have hemp : Finset.Ico A B = ∅ := Finset.Ico_eq_empty (by omega)
    have hsub : B - A = 0 := by omega
    rw [hemp, hsub, Finset.sum_empty]
    simp [intervalFourier]
  · unfold intervalFourier
    symm
    refine Finset.sum_bij (fun (j : ℕ) _ => A + j) ?_ ?_ ?_ ?_
    · intro j hj; have := Finset.mem_range.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ heq; omega
    · intro n hn; have := Finset.mem_Ico.mp hn; exact ⟨n - A, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _; push_cast; rfl

lemma interval_sum_eq_fourier {p : ℕ} [NeZero p] (A B : ℕ) (hBp : B ≤ p) (f : ZMod p → ℂ) :
    ∑ n ∈ Finset.Ico A B, f (n : ZMod p) =
      (p : ℂ)⁻¹ * ∑ h : ZMod p, intervalFourier p (A : ℤ) (B - A) (-h) *
        ∑ y : ZMod p, f y * ZMod.stdAddChar (h * y) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h1 : ∑ h : ZMod p, intervalFourier p (A : ℤ) (B - A) (-h) *
        ∑ y : ZMod p, f y * ZMod.stdAddChar (h * y) =
      ∑ n ∈ Finset.Ico A B, ∑ y : ZMod p, f y *
        ∑ h : ZMod p, ZMod.stdAddChar ((y - (n : ZMod p)) * h) := by
    simp_rw [← sum_Ico_stdAddChar_eq_intervalFourier, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    refine Finset.sum_congr rfl (fun h _ => ?_)
    have hch : ZMod.stdAddChar (-h * (n : ZMod p)) * (f y * ZMod.stdAddChar (h * y)) =
        f y * (ZMod.stdAddChar (h * y) * ZMod.stdAddChar (-h * (n : ZMod p))) := by ring
    rw [hch, ← AddChar.map_add_eq_mul]
    congr 2; ring
  rw [h1]
  simp_rw [orth_zmod]
  have h2 : ∀ n ∈ Finset.Ico A B,
      ∑ y : ZMod p, f y * (if y - (n : ZMod p) = 0 then (p : ℂ) else 0) = (p : ℂ) * f (n : ZMod p) := by
    intro n _
    rw [Finset.sum_eq_single (n : ZMod p)]
    · rw [sub_self, if_pos rfl, mul_comm]
    · intro y _ hne
      rw [if_neg (sub_ne_zero.mpr hne), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul]

lemma type_I_interval_bound {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0)
    (A B : ℕ) (hBp : B ≤ p) :
    ‖∑ n ∈ Finset.Ico A B, normKl p (c * (n : ZMod p))‖ ≤
      Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hsq_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  unfold normKl
  rw [← Finset.mul_sum, interval_sum_eq_fourier A B hBp (fun y => Kl p (c * y))]
  simp_rw [kl_sum_linear_complete hc]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq_pos,
      norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ h : ZMod p, intervalFourier p (A : ℤ) (B - A) (-h) *
        (if h = 0 then 0 else (p : ℂ) * ZMod.stdAddChar (-(c * h⁻¹)))‖ ≤
      (p : ℝ) * ((p : ℝ) * (3 + 2 * Real.log (p : ℝ))) := by
    refine le_trans (norm_sum_le _ _) ?_
    have hstep : ∑ h : ZMod p, ‖intervalFourier p (A : ℤ) (B - A) (-h) *
          (if h = 0 then 0 else (p : ℂ) * ZMod.stdAddChar (-(c * h⁻¹)))‖ ≤
        ∑ h : ZMod p, (p : ℝ) * kernelCap p (-h).val := by
      refine Finset.sum_le_sum (fun h _ => ?_)
      split_ifs with hh
      · rw [mul_zero, norm_zero]
        exact mul_nonneg (Nat.cast_nonneg p) (kernelCap_pos hp.pos (-h).val_lt).le
      · rw [norm_mul, norm_mul, Complex.norm_natCast, stdAddChar_norm, mul_one, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (intervalFourier_norm_le_cap p (A : ℤ) (B - A) (by omega) (-h)) (Nat.cast_nonneg p)
    refine le_trans hstep ?_
    rw [← Finset.mul_sum]
    have hneg : ∑ h : ZMod p, kernelCap p (-h).val = ∑ k : ZMod p, kernelCap p k.val :=
      Equiv.sum_comp (Equiv.neg (ZMod p)) (fun k : ZMod p => kernelCap p k.val)
    rw [hneg]
    exact mul_le_mul_of_nonneg_left cap_total (Nat.cast_nonneg p)
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg p)))
    (inv_nonneg.mpr hsq_pos.le)
  refine le_trans hmul ?_
  have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
  have halg : (Real.sqrt (p : ℝ))⁻¹ * ((p : ℝ)⁻¹ * ((p : ℝ) * ((p : ℝ) * (3 + 2 * Real.log (p : ℝ))))) =
      Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) := by
    field_simp [hp_pos.ne', hsq_pos.ne']
    nlinarith [hsq]
  exact le_of_eq halg

def symRep (p : ℕ) (h : ZMod p) : ℕ := min h.val (p - h.val)

lemma symRep_pos {p : ℕ} [NeZero p] {h : ZMod p} (hh : h ≠ 0) : 0 < symRep p h := by
  have h1 : 0 < h.val := Nat.pos_of_ne_zero (fun hz => hh (by rw [← ZMod.natCast_zmod_val h, hz]; simp))
  have h2 : h.val < p := h.val_lt
  dsimp only [symRep]; omega

lemma symRep_le_half {p : ℕ} [NeZero p] (h : ZMod p) : 2 * symRep p h ≤ p := by
  have h2 : h.val < p := h.val_lt
  dsimp only [symRep]; omega

lemma symRep_neg {p : ℕ} [NeZero p] (h : ZMod p) : symRep p (-h) = symRep p h := by
  by_cases hh : h = 0
  · simp [hh, symRep]
  · have hpos : 0 < h.val := Nat.pos_of_ne_zero (fun hz => hh (by rw [← ZMod.natCast_zmod_val h, hz]; simp))
    have hlt : h.val < p := h.val_lt
    have hval : (-h).val = p - h.val := by
      rw [ZMod.neg_val' h, Nat.mod_eq_of_lt (by omega)]
    dsimp only [symRep]
    rw [hval]
    have : p - (p - h.val) = h.val := by omega
    rw [this, min_comm]

lemma symRep_cast_eq_or_neg {p : ℕ} [NeZero p] (h : ZMod p) :
    ((symRep p h : ℕ) : ZMod p) = h ∨ ((symRep p h : ℕ) : ZMod p) = -h := by
  dsimp only [symRep]
  by_cases hle : h.val ≤ p - h.val
  · rw [min_eq_left hle, ZMod.natCast_zmod_val]; exact Or.inl rfl
  · rw [min_eq_right (le_of_not_ge hle), Nat.cast_sub h.val_lt.le, ZMod.natCast_self,
        ZMod.natCast_zmod_val, zero_sub]
    exact Or.inr rfl

lemma intervalFourier_norm_le_div_symRep {p : ℕ} [NeZero p] (A : ℤ) (L : ℕ)
    {h : ZMod p} (hh : h ≠ 0) :
    ‖intervalFourier p A L h‖ ≤ (p : ℝ) / (2 * (symRep p h : ℝ)) := by
  have hlow := stdAddChar_sub_one_lower (q := p) h.val h.val_lt.le
  rw [ZMod.natCast_zmod_val] at hlow
  have hsymR : (symRep p h : ℝ) = min (h.val : ℝ) ((p : ℝ) - (h.val : ℝ)) := by
    dsimp only [symRep]
    rw [Nat.cast_min, Nat.cast_sub h.val_lt.le]
  rw [← hsymR] at hlow
  have hpos : (0 : ℝ) < (symRep p h : ℝ) := by exact_mod_cast symRep_pos hh
  have hu := intervalFourier_norm_mul A L h
  have hmul : 4 * (symRep p h : ℝ) * ‖intervalFourier p A L h‖ ≤
      (p : ℝ) * (‖intervalFourier p A L h‖ * ‖ZMod.stdAddChar h - 1‖) := by
    have h1 := mul_le_mul_of_nonneg_right hlow (norm_nonneg (intervalFourier p A L h))
    linarith
  have hle2 : 4 * (symRep p h : ℝ) * ‖intervalFourier p A L h‖ ≤ 2 * (p : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg p)
    linarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (symRep p h : ℝ))]
  linarith

lemma type_I2_rect_bound {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0)
    (A₁ B₁ A₂ B₂ : ℕ) (hA₁ : 1 ≤ A₁) (hB₁ : B₁ ≤ p) (hB₂ : B₂ ≤ p)
    {C_d ε : ℝ} (hCd : 0 < C_d) (hε : 0 < ε)
    (hDiv : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C_d * (m : ℝ) ^ ε) :
    ‖∑ n₁ ∈ Finset.Ico A₁ B₁, ∑ n₂ ∈ Finset.Ico A₂ B₂,
        normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))‖ ≤
      4 * C_d * (p : ℝ) ^ (2 * ε) *
        ((((B₁ - A₁ : ℕ) : ℝ) * ((B₂ - A₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) +
          Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hsq_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsum_eq : ∑ n₁ ∈ Finset.Ico A₁ B₁, ∑ n₂ ∈ Finset.Ico A₂ B₂,
        normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p)) =
      ((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ *
        ∑ h ∈ (Finset.univ : Finset (ZMod p)).filter (fun h => h ≠ 0),
          intervalFourier p (A₂ : ℤ) (B₂ - A₂) (-h) *
            intervalFourier p (A₁ : ℤ) (B₁ - A₁) (-(c * h⁻¹)) := by
    unfold normKl
    simp_rw [← Finset.mul_sum]
    congr 1
    have hinner : ∀ n₁ ∈ Finset.Ico A₁ B₁,
        ∑ n₂ ∈ Finset.Ico A₂ B₂, Kl p (c * (n₁ : ZMod p) * (n₂ : ZMod p)) =
          ∑ h ∈ (Finset.univ : Finset (ZMod p)).filter (fun h => h ≠ 0),
            intervalFourier p (A₂ : ℤ) (B₂ - A₂) (-h) *
              ZMod.stdAddChar (-(c * h⁻¹) * (n₁ : ZMod p)) := by
      intro n₁ hn₁
      have h1 := Finset.mem_Ico.mp hn₁
      have hn₁_ne : (n₁ : ZMod p) ≠ 0 := by
        intro hz
        have hv : (n₁ : ZMod p).val = n₁ := ZMod.val_natCast_of_lt (by omega)
        rw [hz, ZMod.val_zero] at hv; omega
      have hcn : c * (n₁ : ZMod p) ≠ 0 := mul_ne_zero hc hn₁_ne
      rw [interval_sum_eq_fourier A₂ B₂ hB₂ (fun y => Kl p (c * (n₁ : ZMod p) * y))]
      simp_rw [kl_sum_linear_complete hcn]
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      by_cases hh : h = 0
      · simp [hh]
      · simp only [hh, ne_eq, not_false_eq_true, ↓reduceIte]
        have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have harg : -(c * (n₁ : ZMod p) * h⁻¹) = -(c * h⁻¹) * (n₁ : ZMod p) := by ring
        rw [harg]
        field_simp [hpC]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [← Finset.mul_sum, sum_Ico_stdAddChar_eq_intervalFourier]
  rw [hsum_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq_pos]
  let U := (Finset.univ : Finset (ZMod p)).filter (fun h => h ≠ 0)
  let prodMap : ZMod p → ℕ := fun h => symRep p h * symRep p (-(c * h⁻¹))
  have hprod_pos : ∀ h ∈ U, 0 < prodMap h := by
    intro h hh
    have hh0 : h ≠ 0 := (Finset.mem_filter.mp hh).2
    have hch0 : -(c * h⁻¹) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hc (inv_ne_zero hh0))
    exact Nat.mul_pos (symRep_pos hh0) (symRep_pos hch0)
  have hprod_mod : ∀ h ∈ U, ((prodMap h : ℕ) : ZMod p) = c ∨ ((prodMap h : ℕ) : ZMod p) = -c := by
    intro h hh
    have hh0 : h ≠ 0 := (Finset.mem_filter.mp hh).2
    have h1 := symRep_cast_eq_or_neg h
    have h2 := symRep_cast_eq_or_neg (-(c * h⁻¹))
    dsimp only [prodMap]
    push_cast
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2]
    · right
      have : h * -(c * h⁻¹) = -(c * (h * h⁻¹)) := by ring
      rw [this, mul_inv_cancel₀ hh0, mul_one]
    · left
      have : h * -(-(c * h⁻¹)) = c * (h * h⁻¹) := by ring
      rw [this, mul_inv_cancel₀ hh0, mul_one]
    · left
      have : -h * -(c * h⁻¹) = c * (h * h⁻¹) := by ring
      rw [this, mul_inv_cancel₀ hh0, mul_one]
    · right
      have : -h * -(-(c * h⁻¹)) = -(c * (h * h⁻¹)) := by ring
      rw [this, mul_inv_cancel₀ hh0, mul_one]
  have hprod_lt : ∀ h ∈ U, prodMap h < p * p := by
    intro h _
    have h1 := symRep_le_half h
    have h2 := symRep_le_half (-(c * h⁻¹))
    have hp2 : 2 ≤ p := hp.two_le
    dsimp only [prodMap]
    have h3 : symRep p h < p := by omega
    have h4 : symRep p (-(c * h⁻¹)) < p := by omega
    exact Nat.mul_lt_mul_of_lt_of_lt h3 h4
  have hfiber_card : ∀ m : ℕ, 0 < m →
      (U.filter (fun h => prodMap h = m)).card ≤ 2 * m.divisors.card := by
    intro m hm
    have hsub : U.filter (fun h => prodMap h = m) ⊆
        m.divisors.biUnion (fun u => ({(u : ZMod p), -((u : ZMod p))} : Finset (ZMod p))) := by
      intro h hh
      have ⟨_, hpm⟩ := Finset.mem_filter.mp hh
      refine Finset.mem_biUnion.mpr ⟨symRep p h, ?_, ?_⟩
      · exact Nat.mem_divisors.mpr ⟨⟨symRep p (-(c * h⁻¹)), hpm.symm⟩, hm.ne'⟩
      · rcases symRep_cast_eq_or_neg h with h1 | h1
        · exact Finset.mem_insert.mpr (Or.inl h1.symm)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by rw [h1, neg_neg])))
    refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
    calc ∑ u ∈ m.divisors, ({(u : ZMod p), -((u : ZMod p))} : Finset (ZMod p)).card
        ≤ ∑ _u ∈ m.divisors, 2 := Finset.sum_le_sum (fun _ _ => Finset.card_le_two)
      _ = 2 * m.divisors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsplit : ∑ h ∈ U, ‖intervalFourier p (A₂ : ℤ) (B₂ - A₂) (-h) *
        intervalFourier p (A₁ : ℤ) (B₁ - A₁) (-(c * h⁻¹))‖ =
      (∑ h ∈ U.filter (fun h => prodMap h ≤ p), ‖intervalFourier p (A₂ : ℤ) (B₂ - A₂) (-h) *
        intervalFourier p (A₁ : ℤ) (B₁ - A₁) (-(c * h⁻¹))‖) +
      (∑ h ∈ U.filter (fun h => ¬ prodMap h ≤ p), ‖intervalFourier p (A₂ : ℤ) (B₂ - A₂) (-h) *
        intervalFourier p (A₁ : ℤ) (B₁ - A₁) (-(c * h⁻¹))‖) :=
    (Finset.sum_filter_add_sum_filter_not U (fun h => prodMap h ≤ p) _).symm
  have hsmall_bd : ∑ h ∈ U.filter (fun h => prodMap h ≤ p),
        ‖intervalFourier p (A₂ : ℤ) (B₂ - A₂) (-h) *
          intervalFourier p (A₁ : ℤ) (B₁ - A₁) (-(c * h⁻¹))‖ ≤
      4 * C_d * (p : ℝ) ^ (2 * ε) * (((B₁ - A₁ : ℕ) : ℝ) * ((B₂ - A₂ : ℕ) : ℝ)) := by
    have hterm : ∀ h ∈ U.filter (fun h => prodMap h ≤ p),
        ‖intervalFourier p (A₂ : ℤ) (B₂ - A₂) (-h) *
          intervalFourier p (A₁ : ℤ) (B₁ - A₁) (-(c * h⁻¹))‖ ≤
          ((B₁ - A₁ : ℕ) : ℝ) * ((B₂ - A₂ : ℕ) : ℝ) := by
      intro h _
      rw [norm_mul, mul_comm]
      exact mul_le_mul (intervalFourier_norm_le_length _ _ _)
        (intervalFourier_norm_le_length _ _ _) (norm_nonneg _) (Nat.cast_nonneg _)
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((U.filter (fun h => prodMap h ≤ p)).card : ℝ) ≤ 4 * C_d * (p : ℝ) ^ (2 * ε) := by
      have hmaps : ∀ h ∈ U.filter (fun h => prodMap h ≤ p),
          prodMap h ∈ ({c.val, (-c).val} : Finset ℕ) := by
        intro h hh
        have ⟨hU, hle⟩ := Finset.mem_filter.mp hh
        have hm_pos := hprod_pos h hU
        have hm_ne_p : prodMap h ≠ p := by
          intro hpeq
          rcases hprod_mod h hU with hm | hm
          · rw [hpeq, ZMod.natCast_self] at hm; exact hc hm.symm
          · rw [hpeq, ZMod.natCast_self] at hm; exact (neg_ne_zero.mpr hc) hm.symm
        have hm_lt : prodMap h < p := by omega
        rcases hprod_mod h hU with hm | hm
        · have hv : prodMap h = c.val := by rw [← hm, ZMod.val_natCast_of_lt hm_lt]
          exact Finset.mem_insert.mpr (Or.inl hv)
        · have hv : prodMap h = (-c).val := by rw [← hm, ZMod.val_natCast_of_lt hm_lt]
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hv))
      have hsum_card : (U.filter (fun h => prodMap h ≤ p)).card =
          ∑ m ∈ ({c.val, (-c).val} : Finset ℕ),
            ((U.filter (fun h => prodMap h ≤ p)).filter (fun h => prodMap h = m)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl (fun m _ => (Finset.card_eq_sum_ones _).symm)
      rw [hsum_card, Nat.cast_sum]
      have hper : ∀ m ∈ ({c.val, (-c).val} : Finset ℕ),
          (((U.filter (fun h => prodMap h ≤ p)).filter (fun h => prodMap h = m)).card : ℝ) ≤
            2 * C_d * (p : ℝ) ^ (2 * ε) := by
        intro m hm
        have hm_pos : 0 < m := by
          rcases Finset.mem_insert.mp hm with rfl | hm2
          · exact Nat.pos_of_ne_zero (fun hz => hc (by rw [← ZMod.natCast_zmod_val c, hz]; simp))
          · rw [Finset.mem_singleton.mp hm2]
            exact Nat.pos_of_ne_zero (fun hz => (neg_ne_zero.mpr hc) (by rw [← ZMod.natCast_zmod_val (-c), hz]; simp))
        have hm_le : m ≤ p := by
          rcases Finset.mem_insert.mp hm with rfl | hm2
          · exact c.val_lt.le
          · rw [Finset.mem_singleton.mp hm2]; exact (-c).val_lt.le
        have hsub : (U.filter (fun h => prodMap h ≤ p)).filter (fun h => prodMap h = m) ⊆
            U.filter (fun h => prodMap h = m) := by
          intro h hh; have h1 := Finset.mem_filter.mp hh
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1.1).1, h1.2⟩
        have hc1 : (((U.filter (fun h => prodMap h ≤ p)).filter (fun h => prodMap h = m)).card : ℝ) ≤
            2 * (m.divisors.card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hsub) (hfiber_card m hm_pos)
        have hpow : (m : ℝ) ^ ε ≤ (p : ℝ) ^ (2 * ε) :=
          le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm_le) hε.le)
            (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith))
        calc (((U.filter (fun h => prodMap h ≤ p)).filter (fun h => prodMap h = m)).card : ℝ)
            ≤ 2 * (m.divisors.card : ℝ) := hc1
          _ ≤ 2 * (C_d * (m : ℝ) ^ ε) := mul_le_mul_of_nonneg_left (hDiv m hm_pos) (by norm_num)
          _ ≤ 2 * (C_d * (p : ℝ) ^ (2 * ε)) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow hCd.le) (by norm_num)
          _ = 2 * C_d * (p : ℝ) ^ (2 * ε) := by ring
      refine le_trans (Finset.sum_le_sum hper) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : (({c.val, (-c).val} : Finset ℕ).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
      calc (({c.val, (-c).val} : Finset ℕ).card : ℝ) * (2 * C_d * (p : ℝ) ^ (2 * ε))
          ≤ 2 * (2 * C_d * (p : ℝ) ^ (2 * ε)) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 4 * C_d * (p : ℝ) ^ (2 * ε) := by ring
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hbig_bd : ∑ h ∈ U.filter (fun h => ¬ prodMap h ≤ p),
        ‖intervalFourier p (A₂ : ℤ) (B₂ - A₂) (-h) *
          intervalFourier p (A₁ : ℤ) (B₁ - A₁) (-(c * h⁻¹))‖ ≤
      4 * C_d * (p : ℝ) ^ (2 * ε) * ((p : ℝ) * (1 + Real.log (p : ℝ))) := by
    let Tset := (Finset.Ico 1 p).biUnion (fun q => ({q * p + c.val, q * p + (-c).val} : Finset ℕ))
    have hmaps : ∀ h ∈ U.filter (fun h => ¬ prodMap h ≤ p), prodMap h ∈ Tset := by
      intro h hh
      have ⟨hU, hgt⟩ := Finset.mem_filter.mp hh
      have hlt := hprod_lt h hU
      have hq1 : 1 ≤ prodMap h / p := Nat.div_pos (by omega) hp.pos
      have hqp : prodMap h / p < p := Nat.div_lt_of_lt_mul hlt
      refine Finset.mem_biUnion.mpr ⟨prodMap h / p, Finset.mem_Ico.mpr ⟨hq1, hqp⟩, ?_⟩
      have hdiv_mod : prodMap h = (prodMap h / p) * p + prodMap h % p := by
        have := Nat.div_add_mod (prodMap h) p; linarith
      have hrem_eq : prodMap h % p = c.val ∨ prodMap h % p = (-c).val := by
        rcases hprod_mod h hU with hm | hm
        · left; rw [← ZMod.val_natCast, hm]
        · right; rw [← ZMod.val_natCast, hm]
      rcases hrem_eq with hr | hr
      · exact Finset.mem_insert.mpr (Or.inl (by omega))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by omega)))
    have hterm : ∀ h ∈ U.filter (fun h => ¬ prodMap h ≤ p),
        ‖intervalFourier p (A₂ : ℤ) (B₂ - A₂) (-h) *
          intervalFourier p (A₁ : ℤ) (B₁ - A₁) (-(c * h⁻¹))‖ ≤
          (p : ℝ) * (p : ℝ) / (4 * (prodMap h : ℝ)) := by
      intro h hh
      have hh0 : h ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2
      have hnh0 : -h ≠ 0 := neg_ne_zero.mpr hh0
      have hch0 : -(c * h⁻¹) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hc (inv_ne_zero hh0))
      rw [norm_mul]
      have hb1 := intervalFourier_norm_le_div_symRep (A₂ : ℤ) (B₂ - A₂) hnh0
      rw [symRep_neg] at hb1
      have hb2 := intervalFourier_norm_le_div_symRep (A₁ : ℤ) (B₁ - A₁) hch0
      refine le_trans (mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)) ?_
      dsimp only [prodMap]
      push_cast
      have : (p : ℝ) / (2 * (symRep p h : ℝ)) * ((p : ℝ) / (2 * (symRep p (-(c * h⁻¹)) : ℝ))) =
          (p : ℝ) * (p : ℝ) / (4 * ((symRep p h : ℝ) * (symRep p (-(c * h⁻¹)) : ℝ))) := by ring
      exact le_of_eq this
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib_le : ∑ m ∈ Tset,
          ∑ _h ∈ (U.filter (fun h => ¬ prodMap h ≤ p)).filter (fun h => prodMap h = m),
            (p : ℝ) * (p : ℝ) / (4 * (m : ℝ)) ≤
        ∑ q ∈ Finset.Ico 1 p,
          ∑ m ∈ ({q * p + c.val, q * p + (-c).val} : Finset ℕ),
            2 * C_d * (p : ℝ) ^ (2 * ε) * ((p : ℝ) / (4 * (q : ℝ))) := by
      have hsum_ub : ∑ m ∈ Tset,
            ∑ _h ∈ (U.filter (fun h => ¬ prodMap h ≤ p)).filter (fun h => prodMap h = m),
              (p : ℝ) * (p : ℝ) / (4 * (m : ℝ)) ≤
          ∑ q ∈ Finset.Ico 1 p, ∑ m ∈ ({q * p + c.val, q * p + (-c).val} : Finset ℕ),
            ∑ _h ∈ (U.filter (fun h => ¬ prodMap h ≤ p)).filter (fun h => prodMap h = m),
              (p : ℝ) * (p : ℝ) / (4 * (m : ℝ)) := by
        have hgen : ∀ (s : Finset ℕ) (f : ℕ → Finset ℕ) (g : ℕ → ℝ),
            (∀ x, 0 ≤ g x) → ∑ m ∈ s.biUnion f, g m ≤ ∑ q ∈ s, ∑ m ∈ f q, g m := by
          intro s f g hg
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have hun : ∑ m ∈ f a ∪ s.biUnion f, g m ≤ (∑ m ∈ f a, g m) + ∑ m ∈ s.biUnion f, g m := by
              have h1 := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := g)
              have h2 : 0 ≤ ∑ m ∈ f a ∩ s.biUnion f, g m := Finset.sum_nonneg (fun _ _ => hg _)
              linarith
            exact le_trans hun (add_le_add_right ih _)
        exact hgen (Finset.Ico 1 p) (fun q => {q * p + c.val, q * p + (-c).val})
          (fun m => ∑ _h ∈ (U.filter (fun h => ¬ prodMap h ≤ p)).filter (fun h => prodMap h = m),
            (p : ℝ) * (p : ℝ) / (4 * (m : ℝ)))
          (fun _ => Finset.sum_nonneg (fun _ _ => by positivity))
      refine le_trans hsum_ub (Finset.sum_le_sum (fun q hq => Finset.sum_le_sum (fun m hm => ?_)))
      have hqI := Finset.mem_Ico.mp hq
      have hm_ge : q * p ≤ m := by
        rcases Finset.mem_insert.mp hm with rfl | hm2
        · omega
        · rw [Finset.mem_singleton.mp hm2]; omega
      have hm_pos : 0 < m := lt_of_lt_of_le (Nat.mul_pos hqI.1 hp.pos) hm_ge
      have hm_le : m ≤ p * p := by
        rcases Finset.mem_insert.mp hm with rfl | hm2
        · have := c.val_lt; nlinarith
        · rw [Finset.mem_singleton.mp hm2]; have := (-c).val_lt; nlinarith
      rw [Finset.sum_const, nsmul_eq_mul]
      have hsub : (U.filter (fun h => ¬ prodMap h ≤ p)).filter (fun h => prodMap h = m) ⊆
          U.filter (fun h => prodMap h = m) := by
        intro h hh; have h1 := Finset.mem_filter.mp hh
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1.1).1, h1.2⟩
      have hcard_bd : (((U.filter (fun h => ¬ prodMap h ≤ p)).filter (fun h => prodMap h = m)).card : ℝ) ≤
          2 * C_d * (p : ℝ) ^ (2 * ε) := by
        have hc1 : (((U.filter (fun h => ¬ prodMap h ≤ p)).filter (fun h => prodMap h = m)).card : ℝ) ≤
            2 * (m.divisors.card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hsub) (hfiber_card m hm_pos)
        have hpow : (m : ℝ) ^ ε ≤ (p : ℝ) ^ (2 * ε) := by
          have h1 : (m : ℝ) ^ ε ≤ ((p * p : ℕ) : ℝ) ^ ε :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm_le) hε.le
          have h2 : ((p * p : ℕ) : ℝ) ^ ε = (p : ℝ) ^ (2 * ε) := by
            push_cast; rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_cast
          exact h2 ▸ h1
        calc _ ≤ 2 * (m.divisors.card : ℝ) := hc1
          _ ≤ 2 * (C_d * (m : ℝ) ^ ε) := mul_le_mul_of_nonneg_left (hDiv m hm_pos) (by norm_num)
          _ ≤ 2 * (C_d * (p : ℝ) ^ (2 * ε)) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow hCd.le) (by norm_num)
          _ = 2 * C_d * (p : ℝ) ^ (2 * ε) := by ring
      have hfrac : (p : ℝ) * (p : ℝ) / (4 * (m : ℝ)) ≤ (p : ℝ) / (4 * (q : ℝ)) := by
        have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqI.1
        have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
        have hqpR : (q : ℝ) * (p : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hqpR (show (0 : ℝ) ≤ 4 * (p : ℝ) by positivity)]
      exact mul_le_mul hcard_bd hfrac (by positivity) (by positivity)
    have hcongr : ∑ m ∈ Tset,
          ∑ h ∈ (U.filter (fun h => ¬ prodMap h ≤ p)).filter (fun h => prodMap h = m),
            (p : ℝ) * (p : ℝ) / (4 * (prodMap h : ℝ)) =
        ∑ m ∈ Tset,
          ∑ _h ∈ (U.filter (fun h => ¬ prodMap h ≤ p)).filter (fun h => prodMap h = m),
            (p : ℝ) * (p : ℝ) / (4 * (m : ℝ)) := by
      refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun h hh => ?_))
      rw [(Finset.mem_filter.mp hh).2]
    rw [hcongr]
    refine le_trans hfib_le ?_
    calc ∑ q ∈ Finset.Ico 1 p, ∑ _m ∈ ({q * p + c.val, q * p + (-c).val} : Finset ℕ),
            2 * C_d * (p : ℝ) ^ (2 * ε) * ((p : ℝ) / (4 * (q : ℝ)))
        ≤ ∑ q ∈ Finset.Ico 1 p, 2 * (2 * C_d * (p : ℝ) ^ (2 * ε) * ((p : ℝ) / (4 * (q : ℝ)))) := by
          refine Finset.sum_le_sum (fun q _ => ?_)
          rw [Finset.sum_const, nsmul_eq_mul]
          have h2 : (({q * p + c.val, q * p + (-c).val} : Finset ℕ).card : ℝ) ≤ 2 := by
            exact_mod_cast Finset.card_le_two
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = C_d * (p : ℝ) ^ (2 * ε) * (p : ℝ) * ∑ q ∈ Finset.Ico 1 p, (1 : ℝ) / (q : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun q _ => by ring)
      _ ≤ C_d * (p : ℝ) ^ (2 * ε) * (p : ℝ) * (1 + Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_Ico_le p hp.one_le) (by positivity)
      _ ≤ 4 * C_d * (p : ℝ) ^ (2 * ε) * ((p : ℝ) * (1 + Real.log (p : ℝ))) := by
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
          have hnn : 0 ≤ C_d * (p : ℝ) ^ (2 * ε) * (p : ℝ) * (1 + Real.log (p : ℝ)) := by positivity
          linarith
  have htotal : ‖∑ h ∈ U, intervalFourier p (A₂ : ℤ) (B₂ - A₂) (-h) *
        intervalFourier p (A₁ : ℤ) (B₁ - A₁) (-(c * h⁻¹))‖ ≤
      4 * C_d * (p : ℝ) ^ (2 * ε) *
        (((B₁ - A₁ : ℕ) : ℝ) * ((B₂ - A₂ : ℕ) : ℝ) + (p : ℝ) * (1 + Real.log (p : ℝ))) := by
    refine le_trans (norm_sum_le _ _) ?_
    rw [hsplit]
    linarith [hsmall_bd, hbig_bd]
  refine le_trans (mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr hsq_pos.le)) ?_
  have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
  have halg : (Real.sqrt (p : ℝ))⁻¹ *
        (4 * C_d * (p : ℝ) ^ (2 * ε) *
          (((B₁ - A₁ : ℕ) : ℝ) * ((B₂ - A₂ : ℕ) : ℝ) + (p : ℝ) * (1 + Real.log (p : ℝ)))) =
      4 * C_d * (p : ℝ) ^ (2 * ε) *
        ((((B₁ - A₁ : ℕ) : ℝ) * ((B₂ - A₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) +
          Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) := by
    calc (Real.sqrt (p : ℝ))⁻¹ *
          (4 * C_d * (p : ℝ) ^ (2 * ε) *
            (((B₁ - A₁ : ℕ) : ℝ) * ((B₂ - A₂ : ℕ) : ℝ) + (p : ℝ) * (1 + Real.log (p : ℝ))))
        = 4 * C_d * (p : ℝ) ^ (2 * ε) *
            ((((B₁ - A₁ : ℕ) : ℝ) * ((B₂ - A₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) +
              (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) / Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) := by
          rw [hsq]; field_simp [hsq_pos.ne']
      _ = _ := by
          have : (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) / Real.sqrt (p : ℝ) = Real.sqrt (p : ℝ) :=
            mul_div_cancel_right₀ _ hsq_pos.ne'
          rw [this]
  exact le_of_eq halg

lemma type_II_rect_bound {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0)
    (I : Finset ℕ) (hI : ∀ m ∈ I, 1 ≤ m ∧ m < p)
    (A B : ℕ) (hBp : B ≤ p)
    (α β : ℕ → ℂ) (hα : ∀ m ∈ I, ‖α m‖ ≤ 1) (hβ : ∀ n ∈ Finset.Ico A B, ‖β n‖ ≤ 1) :
    ‖∑ m ∈ I, α m * ∑ n ∈ Finset.Ico A B, β n * normKl p (c * (m : ZMod p) * (n : ZMod p))‖ ≤
      2 * Real.sqrt (I.card : ℝ) * ((Finset.Ico A B).card : ℝ) +
        2 * (I.card : ℝ) * Real.sqrt ((Finset.Ico A B).card : ℝ) *
          (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hsq_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
  let J := Finset.Ico A B
  have hswap : ∑ m ∈ I, α m * ∑ n ∈ J, β n * normKl p (c * (m : ZMod p) * (n : ZMod p)) =
      ∑ n ∈ J, β n * ∑ m ∈ I, α m * normKl p (c * (m : ZMod p) * (n : ZMod p)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ => by ring))
  rw [hswap]
  have hcs : ‖∑ n ∈ J, β n * ∑ m ∈ I, α m * normKl p (c * (m : ZMod p) * (n : ZMod p))‖ ^ 2 ≤
      (J.card : ℝ) * ∑ n ∈ J, ‖∑ m ∈ I, α m * normKl p (c * (m : ZMod p) * (n : ZMod p))‖ ^ 2 := by
    have h1 : ‖∑ n ∈ J, β n * ∑ m ∈ I, α m * normKl p (c * (m : ZMod p) * (n : ZMod p))‖ ≤
        ∑ n ∈ J, 1 * ‖∑ m ∈ I, α m * normKl p (c * (m : ZMod p) * (n : ZMod p))‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun n hn => ?_))
      rw [norm_mul, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hβ n hn)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ))
      (fun n => ‖∑ m ∈ I, α m * normKl p (c * (m : ZMod p) * (n : ZMod p))‖)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h3
    exact le_trans h2 h3
  have hexpand : ∑ n ∈ J, ‖∑ m ∈ I, α m * normKl p (c * (m : ZMod p) * (n : ZMod p))‖ ^ 2 ≤
      4 * (I.card : ℝ) * (J.card : ℝ) +
        3 * (I.card : ℝ) ^ 2 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) := by
    have hC : ((∑ n ∈ J, ‖∑ m ∈ I, α m * normKl p (c * (m : ZMod p) * (n : ZMod p))‖ ^ 2 : ℝ) : ℂ) =
        ∑ m₁ ∈ I, ∑ m₂ ∈ I, α m₁ * (starRingEnd ℂ) (α m₂) *
          ∑ n ∈ J, normKl p (c * (m₁ : ZMod p) * (n : ZMod p)) *
            (starRingEnd ℂ) (normKl p (c * (m₂ : ZMod p) * (n : ZMod p))) := by
      push_cast
      have hterm : ∀ n ∈ J, ((((‖∑ m ∈ I, α m * normKl p (c * (m : ZMod p) * (n : ZMod p))‖ : ℝ) : ℂ) ^ 2)) =
          ∑ m₁ ∈ I, ∑ m₂ ∈ I, (α m₁ * (starRingEnd ℂ) (α m₂)) *
            (normKl p (c * (m₁ : ZMod p) * (n : ZMod p)) *
              (starRingEnd ℂ) (normKl p (c * (m₂ : ZMod p) * (n : ZMod p)))) := by
        intro n _
        rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj]
        rw [map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun m₁ _ => Finset.sum_congr rfl (fun m₂ _ => ?_))
        rw [map_mul]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun m₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun m₂ _ => ?_)
      rw [Finset.mul_sum]
    have hnn_lhs : 0 ≤ ∑ n ∈ J, ‖∑ m ∈ I, α m * normKl p (c * (m : ZMod p) * (n : ZMod p))‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hnorm_eq : ∑ n ∈ J, ‖∑ m ∈ I, α m * normKl p (c * (m : ZMod p) * (n : ZMod p))‖ ^ 2 =
        ‖((∑ n ∈ J, ‖∑ m ∈ I, α m * normKl p (c * (m : ZMod p) * (n : ZMod p))‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn_lhs]
    rw [hnorm_eq, hC]
    refine le_trans (norm_sum_le _ _) ?_
    have hpair : ∀ m₁ ∈ I,
        ‖∑ m₂ ∈ I, α m₁ * (starRingEnd ℂ) (α m₂) *
          ∑ n ∈ J, normKl p (c * (m₁ : ZMod p) * (n : ZMod p)) *
            (starRingEnd ℂ) (normKl p (c * (m₂ : ZMod p) * (n : ZMod p)))‖ ≤
        4 * (J.card : ℝ) + (I.card : ℝ) * (3 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ))) := by
      intro m₁ hm₁
      refine le_trans (norm_sum_le _ _) ?_
      have hterm : ∀ m₂ ∈ I,
          ‖α m₁ * (starRingEnd ℂ) (α m₂) *
            ∑ n ∈ J, normKl p (c * (m₁ : ZMod p) * (n : ZMod p)) *
              (starRingEnd ℂ) (normKl p (c * (m₂ : ZMod p) * (n : ZMod p)))‖ ≤
          if m₁ = m₂ then 4 * (J.card : ℝ) else 3 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) := by
        intro m₂ hm₂
        rw [norm_mul, norm_mul, RCLike.norm_conj]
        have hcoef : ‖α m₁‖ * ‖α m₂‖ ≤ 1 := by
          calc ‖α m₁‖ * ‖α m₂‖ ≤ 1 * 1 := mul_le_mul (hα m₁ hm₁) (hα m₂ hm₂) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        refine le_trans (mul_le_of_le_one_left (norm_nonneg _) hcoef) ?_
        split_ifs with heq
        · refine le_trans (norm_sum_le _ _) ?_
          have h4 : ∀ n ∈ J, ‖normKl p (c * (m₁ : ZMod p) * (n : ZMod p)) *
              (starRingEnd ℂ) (normKl p (c * (m₂ : ZMod p) * (n : ZMod p)))‖ ≤ 4 := by
            intro n _
            rw [norm_mul, RCLike.norm_conj]
            calc ‖normKl p (c * (m₁ : ZMod p) * (n : ZMod p))‖ *
                  ‖normKl p (c * (m₂ : ZMod p) * (n : ZMod p))‖
                ≤ 2 * 2 := mul_le_mul (norm_normKl_le p _) (norm_normKl_le p _) (norm_nonneg _) (by norm_num)
              _ = 4 := by norm_num
          refine le_trans (Finset.sum_le_sum h4) ?_
          rw [Finset.sum_const, nsmul_eq_mul]; ring_nf; rfl
        · have hm₁I := hI m₁ hm₁
          have hm₂I := hI m₂ hm₂
          have hm₁_ne : (m₁ : ZMod p) ≠ 0 := by
            intro hz; have hv := ZMod.val_natCast_of_lt hm₁I.2; rw [hz, ZMod.val_zero] at hv; omega
          have hm₂_ne : (m₂ : ZMod p) ≠ 0 := by
            intro hz; have hv := ZMod.val_natCast_of_lt hm₂I.2; rw [hz, ZMod.val_zero] at hv; omega
          have hm12_ne : (m₁ : ZMod p) ≠ (m₂ : ZMod p) := by
            intro hzeq
            apply heq
            have hv1 := ZMod.val_natCast_of_lt hm₁I.2
            have hv2 := ZMod.val_natCast_of_lt hm₂I.2
            rw [← hv1, ← hv2, hzeq]
          have hpull : ∑ n ∈ J, normKl p (c * (m₁ : ZMod p) * (n : ZMod p)) *
                (starRingEnd ℂ) (normKl p (c * (m₂ : ZMod p) * (n : ZMod p))) =
              (p : ℂ)⁻¹ * ∑ n ∈ J, Kl p (c * (m₁ : ZMod p) * (n : ZMod p)) *
                (starRingEnd ℂ) (Kl p (c * (m₂ : ZMod p) * (n : ZMod p))) := by
            unfold normKl
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun n _ => ?_)
            rw [map_mul, map_inv₀, Complex.conj_ofReal]
            have hsqC : (((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹) = (p : ℂ)⁻¹ := by
              rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hp_pos.le, Complex.ofReal_natCast]
            calc (((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ * Kl p (c * (m₁ : ZMod p) * (n : ZMod p))) *
                  (((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (Kl p (c * (m₂ : ZMod p) * (n : ZMod p))))
                = ((((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (p : ℝ) : ℝ) : ℂ)⁻¹)) *
                  (Kl p (c * (m₁ : ZMod p) * (n : ZMod p)) *
                    (starRingEnd ℂ) (Kl p (c * (m₂ : ZMod p) * (n : ZMod p)))) := by ring
              _ = _ := by rw [hsqC]
          rw [hpull, interval_sum_eq_fourier A B hBp
            (fun y => Kl p (c * (m₁ : ZMod p) * y) * (starRingEnd ℂ) (Kl p (c * (m₂ : ZMod p) * y)))]
          rw [norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_inv, Complex.norm_natCast]
          have hcorr : ‖∑ h : ZMod p, intervalFourier p (A : ℤ) (B - A) (-h) *
                ∑ y : ZMod p, Kl p (c * (m₁ : ZMod p) * y) *
                  (starRingEnd ℂ) (Kl p (c * (m₂ : ZMod p) * y)) * ZMod.stdAddChar (h * y)‖ ≤
              (p : ℝ) * (3 * Real.sqrt (p : ℝ)) * ((p : ℝ) * (3 + 2 * Real.log (p : ℝ))) := by
            refine le_trans (norm_sum_le _ _) ?_
            have hstep : ∑ h : ZMod p, ‖intervalFourier p (A : ℤ) (B - A) (-h) *
                  ∑ y : ZMod p, Kl p (c * (m₁ : ZMod p) * y) *
                    (starRingEnd ℂ) (Kl p (c * (m₂ : ZMod p) * y)) * ZMod.stdAddChar (h * y)‖ ≤
                ∑ h : ZMod p, (p : ℝ) * (3 * Real.sqrt (p : ℝ)) * kernelCap p (-h).val := by
              refine Finset.sum_le_sum (fun h _ => ?_)
              rw [norm_mul]
              have hcap := intervalFourier_norm_le_cap p (A : ℤ) (B - A) (by omega) (-h)
              have hinner_bd : ‖∑ y : ZMod p, Kl p (c * (m₁ : ZMod p) * y) *
                    (starRingEnd ℂ) (Kl p (c * (m₂ : ZMod p) * y)) * ZMod.stdAddChar (h * y)‖ ≤
                  (p : ℝ) * (3 * Real.sqrt (p : ℝ)) := by
                by_cases hh : h = 0
                · subst hh
                  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
                  rw [kl_corr_complete_zero hc hm₁_ne hm₂_ne hm12_ne, norm_neg, Complex.norm_natCast]
                  have hsq1 : 1 ≤ Real.sqrt (p : ℝ) := by
                    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hp_ge1
                  nlinarith
                · have hnz := kl_corr_complete_nonzero hc hm₁_ne hm₂_ne hh
                  have hsq1 : 1 ≤ Real.sqrt (p : ℝ) := by
                    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hp_ge1
                  refine le_trans hnz ?_
                  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg p)
              calc ‖intervalFourier p (A : ℤ) (B - A) (-h)‖ *
                    ‖∑ y : ZMod p, Kl p (c * (m₁ : ZMod p) * y) *
                      (starRingEnd ℂ) (Kl p (c * (m₂ : ZMod p) * y)) * ZMod.stdAddChar (h * y)‖
                  ≤ kernelCap p (-h).val * ((p : ℝ) * (3 * Real.sqrt (p : ℝ))) :=
                    mul_le_mul hcap hinner_bd (norm_nonneg _) (kernelCap_pos hp.pos (-h).val_lt).le
                _ = (p : ℝ) * (3 * Real.sqrt (p : ℝ)) * kernelCap p (-h).val := by ring
            refine le_trans hstep ?_
            rw [← Finset.mul_sum]
            have hneg : ∑ h : ZMod p, kernelCap p (-h).val = ∑ k : ZMod p, kernelCap p k.val :=
              Equiv.sum_comp (Equiv.neg (ZMod p)) (fun k : ZMod p => kernelCap p k.val)
            rw [hneg]
            exact mul_le_mul_of_nonneg_left cap_total (by positivity)
          refine le_trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcorr (inv_nonneg.mpr (Nat.cast_nonneg p)))
            (inv_nonneg.mpr (Nat.cast_nonneg p))) ?_
          have halg : (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * ((p : ℝ) * (3 * Real.sqrt (p : ℝ)) *
                ((p : ℝ) * (3 + 2 * Real.log (p : ℝ))))) =
              3 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) := by
            field_simp [hp_pos.ne']
          exact le_of_eq halg
      refine le_trans (Finset.sum_le_sum hterm) ?_
      have hite : ∑ m₂ ∈ I, (if m₁ = m₂ then 4 * (J.card : ℝ)
            else 3 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ))) ≤
          4 * (J.card : ℝ) + (I.card : ℝ) * (3 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ))) := by
        have hle : ∀ m₂ ∈ I, (if m₁ = m₂ then 4 * (J.card : ℝ)
              else 3 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ))) ≤
            (if m₁ = m₂ then 4 * (J.card : ℝ) else 0) +
              3 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) := by
          intro m₂ _
          split_ifs
          · linarith [show 0 ≤ 3 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) by positivity]
          · linarith
        refine le_trans (Finset.sum_le_sum hle) ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hm₁, Finset.sum_const, nsmul_eq_mul]
      exact hite
    refine le_trans (Finset.sum_le_sum hpair) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    ring_nf; rfl
  have hsq_le : ‖∑ n ∈ J, β n * ∑ m ∈ I, α m * normKl p (c * (m : ZMod p) * (n : ZMod p))‖ ^ 2 ≤
      (2 * Real.sqrt (I.card : ℝ) * (J.card : ℝ) +
        2 * (I.card : ℝ) * Real.sqrt (J.card : ℝ) *
          (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ))) ^ 2 := by
    have hmul := le_trans hcs (mul_le_mul_of_nonneg_left hexpand (Nat.cast_nonneg J.card))
    have hA_sq : (2 * Real.sqrt (I.card : ℝ) * (J.card : ℝ)) ^ 2 = 4 * (I.card : ℝ) * (J.card : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    have hB_sq : (2 * (I.card : ℝ) * Real.sqrt (J.card : ℝ) *
          (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ))) ^ 2 =
        4 * (I.card : ℝ) ^ 2 * (J.card : ℝ) * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) := by
      have hp14 : ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (p : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((p : ℝ) ^ ((1 : ℝ) / 4)),
            ← Real.rpow_mul hp_pos.le]; congr 1; norm_num
      have hsqI : Real.sqrt (J.card : ℝ) ^ 2 = (J.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      have hsqL : Real.sqrt (3 + 2 * Real.log (p : ℝ)) ^ 2 = 3 + 2 * Real.log (p : ℝ) :=
        Real.sq_sqrt (by positivity)
      calc (2 * (I.card : ℝ) * Real.sqrt (J.card : ℝ) *
            (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ))) ^ 2
          = 4 * (I.card : ℝ) ^ 2 * (Real.sqrt (J.card : ℝ) ^ 2) *
              (((p : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) * (Real.sqrt (3 + 2 * Real.log (p : ℝ)) ^ 2) := by ring
        _ = 4 * (I.card : ℝ) ^ 2 * (J.card : ℝ) * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) := by
            rw [hsqI, hp14, hsqL]
    have hcross : 0 ≤ 2 * (2 * Real.sqrt (I.card : ℝ) * (J.card : ℝ)) *
        (2 * (I.card : ℝ) * Real.sqrt (J.card : ℝ) *
          (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ))) := by positivity
    have hcomp : (J.card : ℝ) * (4 * (I.card : ℝ) * (J.card : ℝ) +
          3 * (I.card : ℝ) ^ 2 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ))) ≤
        4 * (I.card : ℝ) * (J.card : ℝ) ^ 2 +
          4 * (I.card : ℝ) ^ 2 * (J.card : ℝ) * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) := by
      have hnn : 0 ≤ (I.card : ℝ) ^ 2 * (J.card : ℝ) * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) := by
        positivity
      linarith
    have hsq_exp : (2 * Real.sqrt (I.card : ℝ) * (J.card : ℝ) +
          2 * (I.card : ℝ) * Real.sqrt (J.card : ℝ) *
            (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ))) ^ 2 =
        (2 * Real.sqrt (I.card : ℝ) * (J.card : ℝ)) ^ 2 +
          (2 * (I.card : ℝ) * Real.sqrt (J.card : ℝ) *
            (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ))) ^ 2 +
          2 * (2 * Real.sqrt (I.card : ℝ) * (J.card : ℝ)) *
            (2 * (I.card : ℝ) * Real.sqrt (J.card : ℝ) *
              (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ))) := by ring
    linarith [hmul, hcomp, hA_sq, hB_sq, hcross, hsq_exp]
  have hrhs_nn : 0 ≤ 2 * Real.sqrt (I.card : ℝ) * (J.card : ℝ) +
      2 * (I.card : ℝ) * Real.sqrt (J.card : ℝ) *
        (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ)) := by positivity
  calc ‖∑ n ∈ J, β n * ∑ m ∈ I, α m * normKl p (c * (m : ZMod p) * (n : ZMod p))‖
      = Real.sqrt (‖∑ n ∈ J, β n * ∑ m ∈ I, α m * normKl p (c * (m : ZMod p) * (n : ZMod p))‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((2 * Real.sqrt (I.card : ℝ) * (J.card : ℝ) +
          2 * (I.card : ℝ) * Real.sqrt (J.card : ℝ) *
            (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ))) ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
    _ = _ := Real.sqrt_sq hrhs_nn

/-! ## Section 4: Hyperbola bounds (Type I, Type I2 with T-subdivision, Type II with BilinearCutoff) -/

lemma type_I2_hyperbola_bound {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0)
    (X' N₁ N₁' N₂ N₂' T : ℕ) (hN₁ : 1 ≤ N₁) (hN₁' : N₁' ≤ p) (hdyad : N₁' ≤ 2 * N₁)
    (hN₂ : 1 ≤ N₂) (hN₂' : N₂' ≤ p)
    (hT : 1 ≤ T) (hX'p : X' < p)
    (useLog : Bool)
    {C_d ε : ℝ} (hCd : 0 < C_d) (hε : 0 < ε)
    (hDiv : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C_d * (m : ℝ) ^ ε) :
    ‖∑ n₁ ∈ Finset.Ico N₁ N₁',
        (if useLog then ((Real.log (n₁ : ℝ) : ℝ) : ℂ) else 1) *
          ∑ n₂ ∈ (Finset.Ico N₂ N₂').filter (fun n₂ => n₁ * n₂ ≤ X'),
            normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))‖ ≤
      (1 + 2 * Real.log (p : ℝ)) *
        (4 * C_d * (p : ℝ) ^ (2 * ε) *
          ((((N₁' - N₁ : ℕ) : ℝ) * ((N₂' - N₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) +
            (T : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
          2 * (((N₁' - N₁ : ℕ) : ℝ) * ((X' : ℝ) / ((N₁ : ℝ) * (T : ℝ)) +
            (X' : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2))) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
  rcases le_or_gt N₂' N₂ with hle2 | hlt2
  · have hemp2 : Finset.Ico N₂ N₂' = ∅ := Finset.Ico_eq_empty (by omega)
    simp only [hemp2, Finset.filter_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, norm_zero]
    positivity
  rcases le_or_gt N₁' N₁ with hle | hlt
  · have hemp : Finset.Ico N₁ N₁' = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity
  · let L₁ := N₁' - N₁
    let step := (L₁ + T - 1) / T
    have hstep_pos : 1 ≤ step := by
      dsimp only [step, L₁]
      exact Nat.div_pos (by omega) hT
    have hstep_le : (step : ℝ) ≤ (L₁ : ℝ) / (T : ℝ) + 1 := by
      have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
      have h1 : step * T ≤ L₁ + T - 1 := Nat.div_mul_le_self (L₁ + T - 1) T
      have h2 : (step : ℝ) * (T : ℝ) ≤ (L₁ : ℝ) + (T : ℝ) := by
        exact_mod_cast le_trans h1 (by omega)
      have h3 : ((step : ℝ) - 1) * (T : ℝ) ≤ (L₁ : ℝ) := by linarith
      have h4 : (step : ℝ) - 1 ≤ (L₁ : ℝ) / (T : ℝ) := (le_div_iff₀ hTR).mpr h3
      linarith
    let subL : ℕ → ℕ := fun s => min N₁' (N₁ + s * step)
    have hsubL_mono : ∀ s₁ s₂, s₁ ≤ s₂ → subL s₁ ≤ subL s₂ := by
      intro s₁ s₂ h12; dsimp only [subL]
      exact min_le_min_left N₁' (Nat.add_le_add_left (Nat.mul_le_mul_right step h12) N₁)
    have hsubL_zero : subL 0 = N₁ := by dsimp only [subL]; omega
    have hsubL_T : subL T = N₁' := by
      dsimp only [subL]
      have hTmul : L₁ ≤ T * step := by
        dsimp only [step]
        have h1 : T * ((L₁ + T - 1) / T) + (L₁ + T - 1) % T = L₁ + T - 1 := Nat.div_add_mod (L₁ + T - 1) T
        have h2 : (L₁ + T - 1) % T < T := Nat.mod_lt (L₁ + T - 1) hT
        omega
      exact min_eq_left (by omega)
    have hpart : ∀ f : ℕ → ℂ, ∑ n₁ ∈ Finset.Ico N₁ N₁', f n₁ =
        ∑ s ∈ Finset.range T, ∑ n₁ ∈ Finset.Ico (subL s) (subL (s + 1)), f n₁ := by
      intro f
      have hind : ∀ k : ℕ, ∑ s ∈ Finset.range k, ∑ n₁ ∈ Finset.Ico (subL s) (subL (s + 1)), f n₁ =
          ∑ n₁ ∈ Finset.Ico (subL 0) (subL k), f n₁ := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          exact Finset.sum_Ico_consecutive f (hsubL_mono 0 m (Nat.zero_le m))
            (hsubL_mono m (m + 1) (Nat.le_succ m))
      rw [hind T, hsubL_zero, hsubL_T]
    rw [hpart]
    refine le_trans (norm_sum_le _ _) ?_
    have hper_s : ∀ s ∈ Finset.range T,
        ‖∑ n₁ ∈ Finset.Ico (subL s) (subL (s + 1)),
          (if useLog then ((Real.log (n₁ : ℝ) : ℝ) : ℂ) else 1) *
            ∑ n₂ ∈ (Finset.Ico N₂ N₂').filter (fun n₂ => n₁ * n₂ ≤ X'),
              normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))‖ ≤
        (1 + 2 * Real.log (p : ℝ)) *
          (4 * C_d * (p : ℝ) ^ (2 * ε) *
            ((((subL (s + 1) - subL s : ℕ) : ℝ) * ((N₂' - N₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) +
              Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
            2 * (((subL (s + 1) - subL s : ℕ) : ℝ) * ((X' : ℝ) / ((N₁ : ℝ) * (T : ℝ)) +
              (X' : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2))) := by
      intro s _
      let Ls := subL s
      let Rs := subL (s + 1)
      rcases le_or_gt Rs Ls with hRle | hRlt
      · have hemp : Finset.Ico Ls Rs = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hemp, Finset.sum_empty, norm_zero]
        positivity
      · let Us := max N₂ (min N₂' (X' / (Rs - 1) + 1))
        have hUs_le : Us ≤ N₂' := by dsimp only [Us]; omega
        have hUs_ge : N₂ ≤ Us := le_max_left _ _
        have hsplit_inner : ∀ n₁ ∈ Finset.Ico Ls Rs,
            ∑ n₂ ∈ (Finset.Ico N₂ N₂').filter (fun n₂ => n₁ * n₂ ≤ X'),
              normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p)) =
            (∑ n₂ ∈ Finset.Ico N₂ Us, normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))) +
            (∑ n₂ ∈ (Finset.Ico Us N₂').filter (fun n₂ => n₁ * n₂ ≤ X'),
              normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))) := by
          intro n₁ hn₁
          have hn₁I := Finset.mem_Ico.mp hn₁
          have hdisj : Disjoint (Finset.Ico N₂ Us)
              ((Finset.Ico Us N₂').filter (fun n₂ => n₁ * n₂ ≤ X')) := by
            rw [Finset.disjoint_left]
            intro n₂ h1 h2
            have := (Finset.mem_Ico.mp h1).2
            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
            omega
          rw [← Finset.sum_union hdisj]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext n₂
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
          constructor
          · rintro ⟨⟨h1, h2⟩, hmul⟩
            by_cases hltU : n₂ < Us
            · exact Or.inl ⟨h1, hltU⟩
            · exact Or.inr ⟨⟨by omega, h2⟩, hmul⟩
          · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, hmul⟩)
            · refine ⟨⟨h1, by omega⟩, ?_⟩
              have h2' : n₂ < X' / (Rs - 1) + 1 := by dsimp only [Us] at h2; omega
              have hle_div : n₂ ≤ X' / (Rs - 1) := by omega
              have hRs1 : 1 ≤ Rs - 1 := by
                have : N₁ ≤ Ls := by dsimp only [Ls, subL]; omega
                omega
              calc n₁ * n₂ ≤ (Rs - 1) * n₂ := Nat.mul_le_mul_right n₂ (by omega)
                _ ≤ (Rs - 1) * (X' / (Rs - 1)) := Nat.mul_le_mul_left (Rs - 1) hle_div
                _ ≤ X' := Nat.mul_div_le X' (Rs - 1)
            · exact ⟨⟨by omega, h2⟩, hmul⟩
        have hsplit_outer : ∑ n₁ ∈ Finset.Ico Ls Rs,
              (if useLog then ((Real.log (n₁ : ℝ) : ℝ) : ℂ) else 1) *
                ∑ n₂ ∈ (Finset.Ico N₂ N₂').filter (fun n₂ => n₁ * n₂ ≤ X'),
                  normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p)) =
            (∑ n₁ ∈ Finset.Ico Ls Rs,
              (if useLog then ((Real.log (n₁ : ℝ) : ℝ) : ℂ) else 1) *
                ∑ n₂ ∈ Finset.Ico N₂ Us, normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))) +
            (∑ n₁ ∈ Finset.Ico Ls Rs,
              (if useLog then ((Real.log (n₁ : ℝ) : ℝ) : ℂ) else 1) *
                ∑ n₂ ∈ (Finset.Ico Us N₂').filter (fun n₂ => n₁ * n₂ ≤ X'),
                  normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun n₁ hn₁ => ?_)
          rw [hsplit_inner n₁ hn₁, mul_add]
        rw [hsplit_outer]
        refine le_trans (norm_add_le _ _) ?_
        have hLs_ge : N₁ ≤ Ls := by dsimp only [Ls, subL]; omega
        have hRs_le : Rs ≤ N₁' := by dsimp only [Rs, subL]; exact Nat.min_le_left _ _
        have hmain_bd : ‖∑ n₁ ∈ Finset.Ico Ls Rs,
              (if useLog then ((Real.log (n₁ : ℝ) : ℝ) : ℂ) else 1) *
                ∑ n₂ ∈ Finset.Ico N₂ Us, normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))‖ ≤
            (1 + 2 * Real.log (p : ℝ)) *
              (4 * C_d * (p : ℝ) ^ (2 * ε) *
                ((((Rs - Ls : ℕ) : ℝ) * ((N₂' - N₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) +
                  Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)))) := by
          have hrect_t : ∀ t ∈ Finset.Icc Ls Rs,
              ‖∑ n₁ ∈ Finset.Ico Ls t,
                ∑ n₂ ∈ Finset.Ico N₂ Us, normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))‖ ≤
              4 * C_d * (p : ℝ) ^ (2 * ε) *
                ((((Rs - Ls : ℕ) : ℝ) * ((N₂' - N₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) +
                  Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) := by
            intro t ht
            have htI := Finset.mem_Icc.mp ht
            refine le_trans (type_I2_rect_bound hc Ls t N₂ Us (by omega) (by omega) (by omega) hCd hε hDiv) ?_
            have ht_sub : ((t - Ls : ℕ) : ℝ) ≤ ((Rs - Ls : ℕ) : ℝ) := by exact_mod_cast (show t - Ls ≤ Rs - Ls by omega)
            have hU_sub : ((Us - N₂ : ℕ) : ℝ) ≤ ((N₂' - N₂ : ℕ) : ℝ) := by exact_mod_cast (show Us - N₂ ≤ N₂' - N₂ by omega)
            gcongr
          cases useLog
          · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
            refine le_trans (hrect_t Rs (Finset.mem_Icc.mpr ⟨hRlt.le, le_rfl⟩)) ?_
            have h1 : (1 : ℝ) ≤ 1 + 2 * Real.log (p : ℝ) := by linarith
            calc _ = 1 * _ := (one_mul _).symm
              _ ≤ (1 + 2 * Real.log (p : ℝ)) * _ := mul_le_mul_of_nonneg_right h1 (by positivity)
          · simp only [↓reduceIte]
            have hab := abel_log_bound Ls Rs (p : ℝ)
              (fun n₁ => ∑ n₂ ∈ Finset.Ico N₂ Us, normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p)))
              (4 * C_d * (p : ℝ) ^ (2 * ε) *
                ((((Rs - Ls : ℕ) : ℝ) * ((N₂' - N₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) +
                  Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))))
              (by omega) hp_ge1
              (fun n₁ hn₁ => by have := (Finset.mem_Ico.mp hn₁).2; exact_mod_cast (show n₁ ≤ p by omega))
              (by positivity) hrect_t
            refine le_trans hab ?_
            have h1 : 2 * Real.log (p : ℝ) ≤ 1 + 2 * Real.log (p : ℝ) := by linarith
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        have hbdry_bd : ‖∑ n₁ ∈ Finset.Ico Ls Rs,
              (if useLog then ((Real.log (n₁ : ℝ) : ℝ) : ℂ) else 1) *
                ∑ n₂ ∈ (Finset.Ico Us N₂').filter (fun n₂ => n₁ * n₂ ≤ X'),
                  normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))‖ ≤
            (1 + 2 * Real.log (p : ℝ)) *
              (2 * (((Rs - Ls : ℕ) : ℝ) * ((X' : ℝ) / ((N₁ : ℝ) * (T : ℝ)) +
                (X' : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2))) := by
          refine le_trans (norm_sum_le _ _) ?_
          have hper_n₁ : ∀ n₁ ∈ Finset.Ico Ls Rs,
              ‖(if useLog then ((Real.log (n₁ : ℝ) : ℝ) : ℂ) else 1) *
                ∑ n₂ ∈ (Finset.Ico Us N₂').filter (fun n₂ => n₁ * n₂ ≤ X'),
                  normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))‖ ≤
              (1 + 2 * Real.log (p : ℝ)) *
                (2 * ((X' : ℝ) / ((N₁ : ℝ) * (T : ℝ)) + (X' : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2)) := by
            intro n₁ hn₁
            have hn₁I := Finset.mem_Ico.mp hn₁
            rw [norm_mul]
            have hw : ‖(if useLog then ((Real.log (n₁ : ℝ) : ℝ) : ℂ) else 1)‖ ≤ 1 + 2 * Real.log (p : ℝ) := by
              cases useLog
              · simp only [Bool.false_eq_true, ↓reduceIte, norm_one]; linarith
              · simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
                have h1 : (1 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast (show 1 ≤ n₁ by omega)
                have h2 : Real.log (n₁ : ℝ) ≤ Real.log (p : ℝ) :=
                  Real.log_le_log (by linarith) (by exact_mod_cast (show n₁ ≤ p by omega))
                rw [abs_of_nonneg (Real.log_nonneg h1)]; linarith
            have hinner_n₂ : ‖∑ n₂ ∈ (Finset.Ico Us N₂').filter (fun n₂ => n₁ * n₂ ≤ X'),
                  normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))‖ ≤
                2 * (((X' : ℝ) / ((N₁ : ℝ) * (T : ℝ)) + (X' : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2)) := by
              refine le_trans (norm_sum_le _ _) ?_
              have hle2 : ∑ n₂ ∈ (Finset.Ico Us N₂').filter (fun n₂ => n₁ * n₂ ≤ X'),
                    ‖normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))‖ ≤
                  2 * (((Finset.Ico Us N₂').filter (fun n₂ => n₁ * n₂ ≤ X')).card : ℝ) := by
                refine le_trans (Finset.sum_le_sum (fun _ _ => norm_normKl_le p _)) ?_
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
              refine le_trans hle2 (mul_le_mul_of_nonneg_left ?_ (by norm_num))
              have hsub_n₂ : (Finset.Ico Us N₂').filter (fun n₂ => n₁ * n₂ ≤ X') ⊆
                  Finset.Ico Us (min N₂' (X' / Ls + 1)) := by
                intro n₂ hn₂
                have ⟨hn₂I, hmul⟩ := Finset.mem_filter.mp hn₂
                have ⟨h1, h2⟩ := Finset.mem_Ico.mp hn₂I
                refine Finset.mem_Ico.mpr ⟨h1, Nat.lt_min.mpr ⟨h2, ?_⟩⟩
                have hle_Ls : Ls * n₂ ≤ X' := le_trans (Nat.mul_le_mul_right n₂ hn₁I.1) hmul
                have hdiv_le : n₂ ≤ X' / Ls := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hle_Ls)
                omega
              have hcard_nat : ((Finset.Ico Us N₂').filter (fun n₂ => n₁ * n₂ ≤ X')).card ≤
                  min N₂' (X' / Ls + 1) - Us := by
                rw [← Nat.card_Ico]; exact Finset.card_le_card hsub_n₂
              have hdiff_nat : min N₂' (X' / Ls + 1) - Us ≤ X' / Ls - X' / (Rs - 1) := by
                dsimp only [Us]; omega
              have hdiff_real : ((X' / Ls - X' / (Rs - 1) : ℕ) : ℝ) ≤
                  (X' : ℝ) / ((N₁ : ℝ) * (T : ℝ)) + (X' : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2 := by
                have hLs_pos : (0 : ℝ) < (Ls : ℝ) := by exact_mod_cast (show 0 < Ls by omega)
                have hRs1_pos : (0 : ℝ) < ((Rs - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < Rs - 1 by omega)
                have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁
                have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
                have hdiv_le : X' / (Rs - 1) ≤ X' / Ls := Nat.div_le_div_left (by omega) (by omega)
                rw [Nat.cast_sub hdiv_le]
                have ha : ((X' / Ls : ℕ) : ℝ) ≤ (X' : ℝ) / (Ls : ℝ) := by
                  rw [le_div_iff₀ hLs_pos]; exact_mod_cast Nat.div_mul_le_self X' Ls
                have hb : (X' : ℝ) / ((Rs - 1 : ℕ) : ℝ) - 1 ≤ ((X' / (Rs - 1) : ℕ) : ℝ) := by
                  rw [sub_le_iff_le_add, div_le_iff₀ hRs1_pos]
                  have h1 := Nat.div_add_mod X' (Rs - 1)
                  have h2 := Nat.mod_lt X' (show 0 < Rs - 1 by omega)
                  have h3 : X' ≤ (X' / (Rs - 1) + 1) * (Rs - 1) := by nlinarith
                  exact_mod_cast h3
                have hsub_diff : (X' : ℝ) / (Ls : ℝ) - (X' : ℝ) / ((Rs - 1 : ℕ) : ℝ) ≤
                    (X' : ℝ) / ((N₁ : ℝ) * (T : ℝ)) + (X' : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) := by
                  have hgap : ((Rs - 1 : ℕ) : ℝ) - (Ls : ℝ) ≤ (step : ℝ) := by
                    have h1 : Rs - Ls ≤ step := by
                      dsimp only [Rs, Ls, subL]
                      have : N₁ + (s + 1) * step = N₁ + s * step + step := by ring
                      omega
                    have h2 : Rs - 1 - Ls ≤ step := by omega
                    have h3 : (Rs - 1 : ℕ) - Ls = Rs - 1 - Ls := rfl
                    rw [← Nat.cast_sub (by omega : Ls ≤ Rs - 1)]
                    exact_mod_cast h2
                  have hgap_nn : 0 ≤ ((Rs - 1 : ℕ) : ℝ) - (Ls : ℝ) :=
                    sub_nonneg.mpr (by exact_mod_cast (show Ls ≤ Rs - 1 by omega))
                  have hEq : (X' : ℝ) / (Ls : ℝ) - (X' : ℝ) / ((Rs - 1 : ℕ) : ℝ) =
                      (X' : ℝ) * (((Rs - 1 : ℕ) : ℝ) - (Ls : ℝ)) / ((Ls : ℝ) * ((Rs - 1 : ℕ) : ℝ)) := by
                    field_simp [hLs_pos.ne', hRs1_pos.ne']
                  rw [hEq]
                  have hden : (N₁ : ℝ) * (N₁ : ℝ) ≤ (Ls : ℝ) * ((Rs - 1 : ℕ) : ℝ) := by
                    have h1 : (N₁ : ℝ) ≤ (Ls : ℝ) := by exact_mod_cast hLs_ge
                    have h2 : (N₁ : ℝ) ≤ ((Rs - 1 : ℕ) : ℝ) := by exact_mod_cast (show N₁ ≤ Rs - 1 by omega)
                    exact mul_le_mul h1 h2 hN1_pos.le hLs_pos.le
                  have hnum : (X' : ℝ) * (((Rs - 1 : ℕ) : ℝ) - (Ls : ℝ)) ≤
                      (X' : ℝ) * ((L₁ : ℝ) / (T : ℝ) + 1) :=
                    mul_le_mul_of_nonneg_left (le_trans hgap hstep_le) (Nat.cast_nonneg X')
                  have hL1_le : (L₁ : ℝ) ≤ (N₁ : ℝ) := by dsimp only [L₁]; exact_mod_cast (show N₁' - N₁ ≤ N₁ by omega)
                  have hdiv1 : (X' : ℝ) * (((Rs - 1 : ℕ) : ℝ) - (Ls : ℝ)) / ((Ls : ℝ) * ((Rs - 1 : ℕ) : ℝ)) ≤
                      (X' : ℝ) * ((N₁ : ℝ) / (T : ℝ) + 1) / ((N₁ : ℝ) * (N₁ : ℝ)) := by
                    have hnum2 : (X' : ℝ) * (((Rs - 1 : ℕ) : ℝ) - (Ls : ℝ)) ≤
                        (X' : ℝ) * ((N₁ : ℝ) / (T : ℝ) + 1) :=
                      le_trans hnum (mul_le_mul_of_nonneg_left
                        (add_le_add_left (div_le_div_of_nonneg_right hL1_le hTR.le) 1) (Nat.cast_nonneg X'))
                    exact div_le_div₀ (by positivity) hnum2 (by positivity) hden
                  have halg : (X' : ℝ) * ((N₁ : ℝ) / (T : ℝ) + 1) / ((N₁ : ℝ) * (N₁ : ℝ)) =
                      (X' : ℝ) / ((N₁ : ℝ) * (T : ℝ)) + (X' : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) := by
                    field_simp [hN1_pos.ne', hTR.ne']
                  exact halg ▸ hdiv1
                linarith
              exact le_trans (by exact_mod_cast le_trans hcard_nat hdiff_nat) hdiff_real
            exact mul_le_mul hw hinner_n₂ (norm_nonneg _) (by positivity)
          refine le_trans (Finset.sum_le_sum hper_n₁) ?_
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          ring_nf; rfl
        linarith [hmain_bd, hbdry_bd]
    refine le_trans (Finset.sum_le_sum hper_s) ?_
    have hsum_len : ∑ s ∈ Finset.range T, ((subL (s + 1) - subL s : ℕ) : ℝ) = ((N₁' - N₁ : ℕ) : ℝ) := by
      have hind : ∀ k : ℕ, ∑ s ∈ Finset.range k, ((subL (s + 1) - subL s : ℕ) : ℝ) =
          ((subL k - subL 0 : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have h1 := hsubL_mono 0 m (Nat.zero_le m)
          have h2 := hsubL_mono m (m + 1) (Nat.le_succ m)
          rw [← Nat.cast_add]; congr 1; omega
      rw [hind T, hsubL_zero, hsubL_T]
    have hsum_const : ∑ _s ∈ Finset.range T, Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) =
        (T : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hsimp : ∑ s ∈ Finset.range T, (1 + 2 * Real.log (p : ℝ)) *
          (4 * C_d * (p : ℝ) ^ (2 * ε) *
            ((((subL (s + 1) - subL s : ℕ) : ℝ) * ((N₂' - N₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) +
              Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
            2 * (((subL (s + 1) - subL s : ℕ) : ℝ) * ((X' : ℝ) / ((N₁ : ℝ) * (T : ℝ)) +
              (X' : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2))) =
        (1 + 2 * Real.log (p : ℝ)) *
          (4 * C_d * (p : ℝ) ^ (2 * ε) *
            ((((N₁' - N₁ : ℕ) : ℝ) * ((N₂' - N₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) +
              (T : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
            2 * (((N₁' - N₁ : ℕ) : ℝ) * ((X' : ℝ) / ((N₁ : ℝ) * (T : ℝ)) +
              (X' : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2))) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      apply congrArg ((1 + 2 * Real.log (p : ℝ)) * ·)
      apply congrArg₂ (· + ·)
      · rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_const]
        apply congrArg (4 * C_d * (p : ℝ) ^ (2 * ε) * ·)
        apply congrArg₂ (· + ·) _ rfl
        have h1 : ∑ s ∈ Finset.range T,
              (((subL (s + 1) - subL s : ℕ) : ℝ) * ((N₂' - N₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) =
            (∑ s ∈ Finset.range T, ((subL (s + 1) - subL s : ℕ) : ℝ)) *
              (((N₂' - N₂ : ℕ) : ℝ) / Real.sqrt (p : ℝ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        rw [h1, hsum_len]; ring
      · rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_len]
    exact le_of_eq hsimp


lemma type_II_hyperbola_bound {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0)
    (X' : ℕ) (hX'p : X' < p)
    (I : Finset ℕ) (hI : ∀ m ∈ I, 1 ≤ m ∧ m < p)
    (A B : ℕ) (hBp : B ≤ p)
    (α β : ℕ → ℂ) (M_α M_β : ℝ) (hMα : 0 ≤ M_α) (hMβ : 0 ≤ M_β)
    (hα : ∀ m ∈ I, ‖α m‖ ≤ M_α) (hβ : ∀ n ∈ Finset.Ico A B, ‖β n‖ ≤ M_β) :
    ‖∑ m ∈ I, ∑ n ∈ Finset.Ico A B,
        if m * n ≤ X' then α m * β n * normKl p (c * (m : ZMod p) * (n : ZMod p)) else 0‖ ≤
      (3 + 2 * Real.log (p : ℝ)) * M_α * M_β *
        (2 * Real.sqrt (I.card : ℝ) * ((Finset.Ico A B).card : ℝ) +
          2 * (I.card : ℝ) * Real.sqrt ((Finset.Ico A B).card : ℝ) *
            (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ))) := by
  have hp : p.Prime := Fact.out
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
  let J := Finset.Ico A B
  by_cases hM0 : M_α = 0 ∨ M_β = 0
  · have hzero : ∑ m ∈ I, ∑ n ∈ J,
        (if m * n ≤ X' then α m * β n * normKl p (c * (m : ZMod p) * (n : ZMod p)) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun m hm => Finset.sum_eq_zero (fun n hn => ?_))
      split_ifs
      · rcases hM0 with h1 | h2
        · have ha0 : α m = 0 := norm_le_zero_iff.mp (h1 ▸ hα m hm)
          rw [ha0, zero_mul, zero_mul]
        · have hb0 : β n = 0 := norm_le_zero_iff.mp (h2 ▸ hβ n hn)
          rw [hb0, mul_zero, zero_mul]
      · rfl
    rw [hzero, norm_zero]
    positivity
  · push Not at hM0
    have hMα_pos : 0 < M_α := lt_of_le_of_ne hMα (Ne.symm hM0.1)
    have hMβ_pos : 0 < M_β := lt_of_le_of_ne hMβ (Ne.symm hM0.2)
    have hT_iff : ∀ m ∈ I, ∀ n ∈ J, (m * n ≤ X' ↔ n < X' / m + 1) := by
      intro m hm n _
      have hm1 : 0 < m := (hI m hm).1
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hm1, mul_comm]
    have hrew : ∑ m ∈ I, ∑ n ∈ J,
          (if m * n ≤ X' then α m * β n * normKl p (c * (m : ZMod p) * (n : ZMod p)) else 0) =
        ∑ m ∈ I, ∑ n ∈ J,
          (if n < X' / m + 1 then α m * β n * normKl p (c * (m : ZMod p) * (n : ZMod p)) else 0) := by
      refine Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun n hn => ?_))
      simp only [hT_iff m hm n hn]
    rw [hrew]
    let Bbound : ℝ := M_α * M_β *
      (2 * Real.sqrt (I.card : ℝ) * (J.card : ℝ) +
        2 * (I.card : ℝ) * Real.sqrt (J.card : ℝ) *
          (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ)))
    have hcut := cutoff_le_rectangles I J (q := p)
      (fun n hn => lt_of_lt_of_le (Finset.mem_Ico.mp hn).2 hBp)
      (fun m => X' / m + 1)
      (fun m hm => by have := Nat.div_le_self X' m; omega)
      (fun m n => α m * β n * normKl p (c * (m : ZMod p) * (n : ZMod p)))
      Bbound (by positivity)
      (fun a b ha hb => by
        let α' : ℕ → ℂ := fun m => ((M_α : ℂ)⁻¹) * (a m * α m)
        let β' : ℕ → ℂ := fun n => ((M_β : ℂ)⁻¹) * (b n * β n)
        have hα' : ∀ m ∈ I, ‖α' m‖ ≤ 1 := by
          intro m hm
          dsimp only [α']
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMα_pos,
              norm_mul, inv_mul_le_iff₀ hMα_pos, mul_one]
          calc ‖a m‖ * ‖α m‖ ≤ 1 * M_α := mul_le_mul (ha m hm) (hα m hm) (norm_nonneg _) zero_le_one
            _ = M_α := one_mul M_α
        have hβ' : ∀ n ∈ J, ‖β' n‖ ≤ 1 := by
          intro n hn
          dsimp only [β']
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMβ_pos,
              norm_mul, inv_mul_le_iff₀ hMβ_pos, mul_one]
          calc ‖b n‖ * ‖β n‖ ≤ 1 * M_β := mul_le_mul (hb n hn) (hβ n hn) (norm_nonneg _) zero_le_one
            _ = M_β := one_mul M_β
        have hfact : ∑ m ∈ I, a m * ∑ n ∈ J, b n * (α m * β n * normKl p (c * (m : ZMod p) * (n : ZMod p))) =
            ((M_α : ℂ) * (M_β : ℂ)) *
              ∑ m ∈ I, α' m * ∑ n ∈ J, β' n * normKl p (c * (m : ZMod p) * (n : ZMod p)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          dsimp only [α', β']
          have hMaC : (M_α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMα_pos.ne'
          have hMbC : (M_β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMβ_pos.ne'
          field_simp [hMaC, hMbC]
        rw [hfact, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hMα_pos, abs_of_pos hMβ_pos]
        exact mul_le_mul_of_nonneg_left (type_II_rect_bound hc I hI A B hBp α' β' hα' hβ') (by positivity))
    refine le_trans hcut (le_of_eq ?_)
    dsimp only [Bbound, J]; ring


end Fkm2014Kl
