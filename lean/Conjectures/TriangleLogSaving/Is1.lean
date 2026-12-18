import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

-- Section from Defs
private def dFn : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card

private noncomputable def AFn : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dFn P n : ℝ)

private noncomputable def LFn : (ℕ → Bool) → ℕ → ℝ := fun P n =>
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0

private def SFn : (ℕ → ℝ) → ℕ → ℝ := fun f N =>
  ∑ a ∈ Finset.Icc 1 N, (f a-1) * ∑ b ∈ Finset.Icc 1 (N-a), (f b-1)

private noncomputable def fFn : (ℕ → Bool) → ℂ → ℝ → ℂ := fun P s x => ((AFn P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)

private noncomputable def FFn : (ℕ → Bool) → ℕ → ℂ → ℂ := fun P M s => s+s*(s-1)*
  ∫ x in Set.Ici (1:ℝ), if M = 0 ∨ x ≤ (M:ℝ) then fFn P s x else 0

private noncomputable def dCFn (P : ℕ → Bool) (n : ℕ) : ℂ := (dFn P n : ℂ)

private noncomputable def LCFn (P : ℕ → Bool) (n : ℕ) : ℂ := (LFn P n : ℂ)

private noncomputable def zFn (P : ℕ → Bool) (n : ℕ) : ℝ := if n = 0 then 0 else LFn P n - 1

private noncomputable def zCFn (P : ℕ → Bool) (n : ℕ) : ℂ := (zFn P n : ℂ)

-- Section from Part1Conv
private theorem part1_dFn_zero (P : ℕ → Bool) : dFn P 0 = 0 := by
  simp [dFn]

private theorem part1_dFn_one (P : ℕ → Bool) : dFn P 1 = 1 := by
  simp [dFn]

private theorem part1_dFn_le (P : ℕ → Bool) (θ C : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 < C)
    (hA : ∀ x : ℝ, 1 ≤ x → |AFn P x - x| ≤ C * x ^ θ) (n : ℕ) :
    (dFn P n : ℝ) ≤ (1 + 2 * C) * (n : ℝ) := by
  let _ := hθ0
  rcases n with _ | _ | m
  · simp [part1_dFn_zero]
  · rw [show (0 + 1 : ℕ) = 1 from rfl, part1_dFn_one]
    push_cast
    linarith
  · have hx1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
    have hx2 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
    have h1 := (abs_le.mp (hA ((m + 1 : ℕ) : ℝ) hx1)).1
    have h2 := (abs_le.mp (hA ((m + 2 : ℕ) : ℝ) hx2)).2
    have hr1 : ((m + 1 : ℕ) : ℝ) ^ θ ≤ ((m + 1 : ℕ) : ℝ) := by
      calc ((m + 1 : ℕ) : ℝ) ^ θ ≤ ((m + 1 : ℕ) : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1 hθ1
        _ = ((m + 1 : ℕ) : ℝ) := Real.rpow_one _
    have hr2 : ((m + 2 : ℕ) : ℝ) ^ θ ≤ ((m + 2 : ℕ) : ℝ) := by
      calc ((m + 2 : ℕ) : ℝ) ^ θ ≤ ((m + 2 : ℕ) : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx2 hθ1
        _ = ((m + 2 : ℕ) : ℝ) := Real.rpow_one _
    have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hAFn : AFn P ((m + 2 : ℕ) : ℝ) = AFn P ((m + 1 : ℕ) : ℝ) + (dFn P (m + 2) : ℝ) := by
      simp only [AFn, Nat.floor_natCast]
      rw [hIcc, Finset.sum_insert]
      · ring
      · simp
    have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    have hmul1 : C * ((m + 1 : ℕ) : ℝ) ^ θ ≤ C * ((m + 2 : ℕ) : ℝ) := by
      nlinarith
    have hmul2 : C * ((m + 2 : ℕ) : ℝ) ^ θ ≤ C * ((m + 2 : ℕ) : ℝ) := by
      nlinarith
    linarith

private theorem part1_LFn_bounds (P : ℕ → Bool) (n : ℕ) :
    0 ≤ LFn P n ∧ LFn P n ≤ (n : ℝ) ^ 2 := by
  constructor
  · refine Finset.sum_nonneg fun p hp => ?_
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
    split_ifs
    · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    · exact le_rfl
  · have hsum : LFn P n ≤ ∑ _p ∈ Finset.Icc 2 n, (n : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
      have hpn : p ≤ n := (Finset.mem_Icc.mp hp).2
      split_ifs
      · have hlog : Real.log (p : ℝ) ≤ (p : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < p))
        have hpnR : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn
        linarith
      · exact Nat.cast_nonneg n
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard : (Finset.Icc 2 n).card ≤ n := by
      rw [Nat.card_Icc]
      omega
    have hcardR : ((Finset.Icc 2 n).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith

private theorem part1_zFn_abs_le (P : ℕ → Bool) (n : ℕ) :
    |zFn P n| ≤ (n : ℝ) ^ 2 + 1 := by
  unfold zFn
  split_ifs with hn
  · subst hn
    norm_num
  · obtain ⟨h0, h1⟩ := part1_LFn_bounds P n
    have hsq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private def validSet (P : ℕ → Bool) (N m : ℕ) : Finset (Fin (N - 1) → Fin (N + 1)) :=
  Finset.univ.filter fun f =>
    (∏ i : Fin (N - 1), (i.val + 2) ^ (f i).val) = m ∧
    ∀ i : Fin (N - 1), (f i).val ≠ 0 → P (i.val + 2)

private def extVec {N m : ℕ} (hmN : m ≤ N) (g : Fin (m - 1) → Fin (m + 1)) :
    Fin (N - 1) → Fin (N + 1) :=
  fun i =>
    if hi : i.val < m - 1 then
      ⟨(g ⟨i.val, hi⟩).val, by
        have hlt := (g ⟨i.val, hi⟩).isLt
        omega⟩
    else
      ⟨0, by omega⟩

private def resVec {N m : ℕ} (hmN : m ≤ N) (f : Fin (N - 1) → Fin (N + 1)) :
    Fin (m - 1) → Fin (m + 1) :=
  fun j =>
    let i : Fin (N - 1) := ⟨j.val, by omega⟩
    if hf : (f i).val < m + 1 then ⟨(f i).val, hf⟩ else ⟨0, by omega⟩

private theorem extVec_prod {N m : ℕ} (hmN : m ≤ N) (g : Fin (m - 1) → Fin (m + 1)) :
    (∏ i : Fin (N - 1), (i.val + 2) ^ (extVec hmN g i).val) =
      ∏ j : Fin (m - 1), (j.val + 2) ^ (g j).val := by
  let F : ℕ → ℕ := fun k => if hk : k < m - 1 then (k + 2) ^ (g ⟨k, hk⟩).val else 1
  have hL : (∏ i : Fin (N - 1), (i.val + 2) ^ (extVec hmN g i).val) =
      ∏ k ∈ Finset.range (N - 1), F k := by
    rw [Finset.prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [extVec, F]
    split_ifs with hi
    · rfl
    · simp
  have hR : (∏ j : Fin (m - 1), (j.val + 2) ^ (g j).val) =
      ∏ k ∈ Finset.range (m - 1), F k := by
    rw [Finset.prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [F, j.isLt, dite_true]
  rw [hL, hR]
  symm
  refine Finset.prod_subset (Finset.range_mono (by omega : m - 1 ≤ N - 1)) fun k _ hk => ?_
  have hnk : ¬ k < m - 1 := by simpa [Finset.mem_range] using hk
  simp [F, hnk]

private theorem validSet_bounds {P : ℕ → Bool} {N m : ℕ} (hm1 : 1 ≤ m)
    {f : Fin (N - 1) → Fin (N + 1)} (hf : f ∈ validSet P N m) (i : Fin (N - 1)) :
    (f i).val < m + 1 ∧ ((f i).val ≠ 0 → i.val < m - 1) := by
  have hprod : (∏ j : Fin (N - 1), (j.val + 2) ^ (f j).val) = m :=
    (Finset.mem_filter.mp hf).2.1
  have hdvd : (i.val + 2) ^ (f i).val ∣ m := by
    have hdvd_prod : (i.val + 2) ^ (f i).val ∣
        ∏ j : Fin (N - 1), (j.val + 2) ^ (f j).val :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rwa [hprod] at hdvd_prod
  have hle : (i.val + 2) ^ (f i).val ≤ m := Nat.le_of_dvd (by omega : 0 < m) hdvd
  constructor
  · have h2pow : 2 ^ (f i).val ≤ (i.val + 2) ^ (f i).val :=
      Nat.pow_le_pow_left (by omega : 2 ≤ i.val + 2) _
    have hlt2 : (f i).val < 2 ^ (f i).val := (f i).val.lt_two_pow_self
    omega
  · intro hne
    have h1pow : i.val + 2 ≤ (i.val + 2) ^ (f i).val := by
      calc i.val + 2 = (i.val + 2) ^ 1 := (pow_one _).symm
        _ ≤ (i.val + 2) ^ (f i).val :=
          Nat.pow_le_pow_right (by omega : 0 < i.val + 2) (by omega : 1 ≤ (f i).val)
    omega

private theorem validSet_card_eq_dFn (P : ℕ → Bool) {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (validSet P N m).card = dFn P m := by
  have hm0 : m ≠ 0 := by omega
  have hd : dFn P m = (validSet P m m).card := by
    simp [dFn, validSet, hm0]
  rw [hd]
  symm
  refine Finset.card_nbij' (extVec hmN) (resVec hmN) ?_ ?_ ?_ ?_
  · intro g hg
    have hg_mem := (Finset.mem_filter.mp hg).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [extVec_prod hmN g, hg_mem.1]
    · intro i hne
      simp only [extVec] at hne
      split_ifs at hne with hi
      · exact hg_mem.2 ⟨i.val, hi⟩ hne
      · exact False.elim (hne rfl)
  · intro f hf
    have hf_mem := (Finset.mem_filter.mp hf).2
    have hrinv : extVec hmN (resVec hmN f) = f := by
      funext i
      ext
      simp only [extVec, resVec]
      split_ifs with hi hlt
      · rfl
      · exfalso
        exact hlt (validSet_bounds hm1 hf ⟨i.val, by omega⟩).1
      · symm
        by_contra hne
        exact hi ((validSet_bounds hm1 hf i).2 hne)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [← extVec_prod hmN (resVec hmN f), hrinv, hf_mem.1]
    · intro j hne
      simp only [resVec] at hne
      split_ifs at hne with hlt
      · exact hf_mem.2 ⟨j.val, by omega⟩ hne
      · exact False.elim (hne rfl)
  · intro g _
    funext j
    ext
    simp [resVec, extVec, j.isLt, (g j).isLt]
  · intro f hf
    funext i
    ext
    simp only [extVec, resVec]
    split_ifs with hi hlt
    · rfl
    · exfalso
      exact hlt (validSet_bounds hm1 hf ⟨i.val, by omega⟩).1
    · symm
      by_contra hne
      exact hi ((validSet_bounds hm1 hf i).2 hne)

private theorem LFn_eq_double_sum (P : ℕ → Bool) {n b : ℕ} (hb : b ≤ n) :
    LFn P b = ∑ p ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 n,
      if P p ∧ p ^ k = b then Real.log (p : ℝ) else 0 := by
  unfold LFn
  have hsub : ∑ p ∈ Finset.Icc 2 b,
        (if P p ∧ ((Finset.Icc 1 b).filter fun k : ℕ => p ^ k = b).card > 0
          then Real.log (p : ℝ) else 0) =
      ∑ p ∈ Finset.Icc 2 n,
        (if P p ∧ ((Finset.Icc 1 b).filter fun k : ℕ => p ^ k = b).card > 0
          then Real.log (p : ℝ) else 0) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hb) fun p hp hnp => ?_
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
    have hbp : b < p := by
      simp only [Finset.mem_Icc, not_and] at hnp
      have := hnp hp2
      omega
    have hemp : ((Finset.Icc 1 b).filter fun k : ℕ => p ^ k = b) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun k hk heq => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hpk : p ≤ p ^ k := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right (by omega : 0 < p) hk1
      omega
    simp [hemp]
  rw [hsub]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
  split_ifs with hcond
  · obtain ⟨hP, hpos⟩ := hcond
    obtain ⟨k0, hk0⟩ := Finset.card_pos.mp hpos
    have hk0_mem : k0 ∈ Finset.Icc 1 b := (Finset.mem_filter.mp hk0).1
    have hk0eq : p ^ k0 = b := (Finset.mem_filter.mp hk0).2
    have hk0n : k0 ∈ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hb hk0_mem
    symm
    rw [Finset.sum_eq_single k0]
    · simp [hP, hk0eq]
    · intro k _ hne
      have hneq : p ^ k ≠ b := by
        intro heq
        exact hne (Nat.pow_right_injective hp2 (heq.trans hk0eq.symm))
      simp [hneq]
    · intro hnot
      exact False.elim (hnot hk0n)
  · symm
    refine Finset.sum_eq_zero fun k hk => ?_
    split_ifs with hpk
    · exfalso
      obtain ⟨hP, heq⟩ := hpk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkb : k ≤ b := by
        have h1 : k < 2 ^ k := k.lt_two_pow_self
        have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
        omega
      have hpos : ((Finset.Icc 1 b).filter fun j : ℕ => p ^ j = b).card > 0 :=
        Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkb⟩, heq⟩⟩
      exact hcond ⟨hP, hpos⟩
    · rfl

private theorem conv_eq_div_sum (P : ℕ → Bool) {n : ℕ} (hn : 2 ≤ n) :
    ∑ x ∈ n.divisorsAntidiagonal, (dFn P x.1 : ℝ) * LFn P x.2 =
      ∑ p ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 n,
        (if P p ∧ p ^ k ∣ n then (dFn P (n / p ^ k) : ℝ) else 0) * Real.log (p : ℝ) := by
  have hstep1 : ∑ x ∈ n.divisorsAntidiagonal, (dFn P x.1 : ℝ) * LFn P x.2 =
      ∑ x ∈ n.divisorsAntidiagonal, ∑ p ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 n,
        if P p ∧ p ^ k = x.2 then (dFn P x.1 : ℝ) * Real.log (p : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hx2_le : x.2 ≤ n := by
      have hdvd : x.2 ∣ n := ⟨x.1, by linarith⟩
      exact Nat.le_of_dvd (by omega : 0 < n) hdvd
    rw [LFn_eq_double_sum P hx2_le, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
  have _ := hp2
  have hpk_pos : 0 < p ^ k := Nat.pos_of_ne_zero (by positivity)
  split_ifs with hcond
  · obtain ⟨hP, hdvd⟩ := hcond
    let x0 : ℕ × ℕ := (n / p ^ k, p ^ k)
    have hx0 : x0 ∈ n.divisorsAntidiagonal := by
      refine Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.div_mul_cancel hdvd, by omega⟩
    rw [Finset.sum_eq_single x0]
    · simp [x0, hP]
    · intro x hx hne
      have hneq : p ^ k ≠ x.2 := by
        intro heq
        have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
        rw [← heq] at hmul
        have hx1 : x.1 = n / p ^ k := by
          rw [← hmul, Nat.mul_div_cancel x.1 hpk_pos]
        apply hne
        ext
        · exact hx1
        · exact heq.symm
      simp [hneq]
    · intro hnot
      exact False.elim (hnot hx0)
  · rw [zero_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    split_ifs with hpx
    · exfalso
      obtain ⟨hP, heq⟩ := hpx
      have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hdvd : p ^ k ∣ n := ⟨x.1, by rw [← hmul, heq, mul_comm]⟩
      exact hcond ⟨hP, hdvd⟩
    · rfl

private def decVec {n : ℕ} (i : Fin (n - 1)) (k : ℕ) (f : Fin (n - 1) → Fin (n + 1)) :
    Fin (n - 1) → Fin (n + 1) :=
  fun j =>
    if j = i then
      ⟨(f i).val - k, by
        have hlt := (f i).isLt
        omega⟩
    else f j

private def incVec {n : ℕ} (i : Fin (n - 1)) (k : ℕ) (g : Fin (n - 1) → Fin (n + 1)) :
    Fin (n - 1) → Fin (n + 1) :=
  fun j =>
    if j = i then
      if h : (g i).val + k < n + 1 then ⟨(g i).val + k, h⟩ else ⟨0, by omega⟩
    else g j

private theorem filter_validSet_card (P : ℕ → Bool) {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (n - 1)) {k : ℕ} (hk1 : 1 ≤ k) :
    ((validSet P n n).filter fun f => k ≤ (f i).val).card =
      if P (i.val + 2) ∧ (i.val + 2) ^ k ∣ n then dFn P (n / (i.val + 2) ^ k) else 0 := by
  split_ifs with hcond
  · obtain ⟨hP, hdvd⟩ := hcond
    let pk := (i.val + 2) ^ k
    have hpk_pos : 0 < pk := by positivity
    let m := n / pk
    have hm_mul : m * pk = n := Nat.div_mul_cancel hdvd
    have hm_ne : m ≠ 0 := by
      intro hm0
      rw [hm0, zero_mul] at hm_mul
      omega
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm_ne
    have hm_le : m ≤ n := Nat.div_le_self n pk
    rw [← validSet_card_eq_dFn P hm1 hm_le]
    have hg_bound : ∀ g ∈ validSet P n m, (g i).val + k < n + 1 := by
      intro g hg
      have hg_prod : (∏ j : Fin (n - 1), (j.val + 2) ^ (g j).val) = m :=
        (Finset.mem_filter.mp hg).2.1
      have hdvd_m : (i.val + 2) ^ (g i).val ∣ m := by
        have hdvd_prod : (i.val + 2) ^ (g i).val ∣
            ∏ j : Fin (n - 1), (j.val + 2) ^ (g j).val :=
          Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        rwa [hg_prod] at hdvd_prod
      have hle_m : (i.val + 2) ^ (g i).val ≤ m := Nat.le_of_dvd (by omega : 0 < m) hdvd_m
      have hpow_le : (i.val + 2) ^ ((g i).val + k) ≤ n := by
        calc (i.val + 2) ^ ((g i).val + k)
            = (i.val + 2) ^ (g i).val * pk := pow_add (i.val + 2) (g i).val k
          _ ≤ m * pk := Nat.mul_le_mul_right pk hle_m
          _ = n := hm_mul
      have h2pow : 2 ^ ((g i).val + k) ≤ (i.val + 2) ^ ((g i).val + k) :=
        Nat.pow_le_pow_left (by omega : 2 ≤ i.val + 2) _
      have hlt2 : (g i).val + k < 2 ^ ((g i).val + k) := ((g i).val + k).lt_two_pow_self
      omega
    refine Finset.card_nbij' (decVec i k) (incVec i k) ?_ ?_ ?_ ?_
    · intro f hf
      have hf_valid := (Finset.mem_filter.mp hf).1
      have hkf : k ≤ (f i).val := (Finset.mem_filter.mp hf).2
      have hf_mem := (Finset.mem_filter.mp hf_valid).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · have herase : (∏ j ∈ Finset.univ.erase i, (j.val + 2) ^ (decVec i k f j).val) =
            ∏ j ∈ Finset.univ.erase i, (j.val + 2) ^ (f j).val := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [decVec, hji]
        have hmul_eq : (∏ j : Fin (n - 1), (j.val + 2) ^ (decVec i k f j).val) * pk = n := by
          rw [← Finset.mul_prod_erase Finset.univ
            (fun j : Fin (n - 1) => (j.val + 2) ^ (decVec i k f j).val) (Finset.mem_univ i), herase]
          have hdec_i : (decVec i k f i).val = (f i).val - k := by simp [decVec]
          rw [hdec_i]
          calc ((i.val + 2) ^ ((f i).val - k) *
                ∏ j ∈ Finset.univ.erase i, (j.val + 2) ^ (f j).val) * pk
              = ((i.val + 2) ^ ((f i).val - k) * pk) *
                ∏ j ∈ Finset.univ.erase i, (j.val + 2) ^ (f j).val := by ring
            _ = (i.val + 2) ^ (f i).val *
                ∏ j ∈ Finset.univ.erase i, (j.val + 2) ^ (f j).val := by
                rw [← pow_add, Nat.sub_add_cancel hkf]
            _ = ∏ j : Fin (n - 1), (j.val + 2) ^ (f j).val :=
                Finset.mul_prod_erase Finset.univ
                  (fun j : Fin (n - 1) => (j.val + 2) ^ (f j).val) (Finset.mem_univ i)
            _ = n := hf_mem.1
        exact Nat.mul_right_cancel hpk_pos (hmul_eq.trans hm_mul.symm)
      · intro j hne
        by_cases hji : j = i
        · subst hji
          exact hP
        · simp only [decVec, hji, ite_false] at hne
          exact hf_mem.2 j hne
    · intro g hg
      have hg_mem := (Finset.mem_filter.mp hg).2
      have hlt : (g i).val + k < n + 1 := hg_bound g hg
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · have herase : (∏ j ∈ Finset.univ.erase i, (j.val + 2) ^ (incVec i k g j).val) =
            ∏ j ∈ Finset.univ.erase i, (j.val + 2) ^ (g j).val := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [incVec, hji]
        rw [← Finset.mul_prod_erase Finset.univ
          (fun j : Fin (n - 1) => (j.val + 2) ^ (incVec i k g j).val) (Finset.mem_univ i), herase]
        have hinc_i : (incVec i k g i).val = (g i).val + k := by simp [incVec, hlt]
        have hg_erase := Finset.mul_prod_erase Finset.univ
          (fun j : Fin (n - 1) => (j.val + 2) ^ (g j).val) (Finset.mem_univ i)
        rw [hinc_i, pow_add]
        calc ((i.val + 2) ^ (g i).val * pk) *
              ∏ j ∈ Finset.univ.erase i, (j.val + 2) ^ (g j).val
            = ((i.val + 2) ^ (g i).val *
                ∏ j ∈ Finset.univ.erase i, (j.val + 2) ^ (g j).val) * pk := by ring
          _ = (∏ j : Fin (n - 1), (j.val + 2) ^ (g j).val) * pk := by rw [hg_erase]
          _ = m * pk := by rw [hg_mem.1]
          _ = n := hm_mul
      · intro j hne
        by_cases hji : j = i
        · subst hji
          exact hP
        · simp only [incVec, hji, ite_false] at hne
          exact hg_mem.2 j hne
      · simp [incVec, hlt]
    · intro f hf
      have hkf : k ≤ (f i).val := (Finset.mem_filter.mp hf).2
      funext j
      by_cases hji : j = i
      · subst hji
        ext
        have hle : (f j).val ≤ n := Nat.lt_succ_iff.mp (f j).isLt
        simp [incVec, decVec, Nat.sub_add_cancel hkf, hle]
      · simp [incVec, decVec, hji]
    · intro g hg
      have hlt : (g i).val + k < n + 1 := hg_bound g hg
      funext j
      by_cases hji : j = i
      · subst hji
        ext
        simp [decVec, incVec, hlt]
      · simp [decVec, incVec, hji]
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hf hkf => ?_)
    have hf_mem := (Finset.mem_filter.mp hf).2
    have hne0 : (f i).val ≠ 0 := by omega
    have hP : P (i.val + 2) := hf_mem.2 i hne0
    have hdvd1 : (i.val + 2) ^ k ∣ (i.val + 2) ^ (f i).val :=
      Nat.pow_dvd_pow (i.val + 2) hkf
    have hdvd2 : (i.val + 2) ^ (f i).val ∣ n := by
      have hdvd_prod : (i.val + 2) ^ (f i).val ∣
          ∏ j : Fin (n - 1), (j.val + 2) ^ (f j).val :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      rwa [hf_mem.1] at hdvd_prod
    exact hcond ⟨hP, dvd_trans hdvd1 hdvd2⟩

private theorem conv_real_eq (P : ℕ → Bool) {n : ℕ} (hn : 2 ≤ n) :
    ∑ x ∈ n.divisorsAntidiagonal, (dFn P x.1 : ℝ) * LFn P x.2 =
      (dFn P n : ℝ) * Real.log (n : ℝ) := by
  rw [conv_eq_div_sum P hn]
  have hfin : ∑ p ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 n,
        (if P p ∧ p ^ k ∣ n then (dFn P (n / p ^ k) : ℝ) else 0) * Real.log (p : ℝ) =
      ∑ i : Fin (n - 1), ∑ k ∈ Finset.Icc 1 n,
        (if P (i.val + 2) ∧ (i.val + 2) ^ k ∣ n
          then (dFn P (n / (i.val + 2) ^ k) : ℝ) else 0) *
          Real.log ((i.val + 2 : ℕ) : ℝ) := by
    symm
    refine Finset.sum_bij (fun (i : Fin (n - 1)) _ => i.val + 2) ?_ ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_Icc]
      omega
    · intro i1 _ i2 _ heq
      ext
      omega
    · intro p hp
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
      have hpn : p ≤ n := (Finset.mem_Icc.mp hp).2
      exact ⟨⟨p - 2, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro i _
      rfl
  rw [hfin]
  have hcard_rw : ∑ i : Fin (n - 1), ∑ k ∈ Finset.Icc 1 n,
        (if P (i.val + 2) ∧ (i.val + 2) ^ k ∣ n
          then (dFn P (n / (i.val + 2) ^ k) : ℝ) else 0) *
          Real.log ((i.val + 2 : ℕ) : ℝ) =
      ∑ i : Fin (n - 1), ∑ k ∈ Finset.Icc 1 n,
        ∑ f ∈ validSet P n n,
          if k ≤ (f i).val then Real.log ((i.val + 2 : ℕ) : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hfc := filter_validSet_card P hn i hk1
    have hcast :
        (if P (i.val + 2) ∧ (i.val + 2) ^ k ∣ n
          then (dFn P (n / (i.val + 2) ^ k) : ℝ) else 0) =
        (((validSet P n n).filter fun f => k ≤ (f i).val).card : ℝ) := by
      rw [hfc]
      split_ifs <;> simp
    rw [hcast, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> simp
  rw [hcard_rw]
  have hswap1 : ∑ i : Fin (n - 1), ∑ k ∈ Finset.Icc 1 n,
        ∑ f ∈ validSet P n n,
          (if k ≤ (f i).val then Real.log ((i.val + 2 : ℕ) : ℝ) else 0) =
      ∑ f ∈ validSet P n n, ∑ i : Fin (n - 1), ∑ k ∈ Finset.Icc 1 n,
        (if k ≤ (f i).val then Real.log ((i.val + 2 : ℕ) : ℝ) else 0) := by
    trans ∑ i : Fin (n - 1), ∑ f ∈ validSet P n n, ∑ k ∈ Finset.Icc 1 n,
        (if k ≤ (f i).val then Real.log ((i.val + 2 : ℕ) : ℝ) else 0)
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_comm
    · exact Finset.sum_comm
  rw [hswap1]
  have hf_sum : ∀ f ∈ validSet P n n,
      (∑ i : Fin (n - 1), ∑ k ∈ Finset.Icc 1 n,
        if k ≤ (f i).val then Real.log ((i.val + 2 : ℕ) : ℝ) else 0) =
      Real.log (n : ℝ) := by
    intro f hf
    have hf_prod : (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val) = n :=
      (Finset.mem_filter.mp hf).2.1
    have hk_eval : ∀ i : Fin (n - 1),
        (∑ k ∈ Finset.Icc 1 n,
          if k ≤ (f i).val then Real.log ((i.val + 2 : ℕ) : ℝ) else 0) =
        Real.log ((((i.val + 2 : ℕ) : ℝ)) ^ (f i).val) := by
      intro i
      rw [← Finset.sum_filter]
      have hfil : ((Finset.Icc 1 n).filter fun k => k ≤ (f i).val) =
          Finset.Icc 1 (f i).val := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have hfi := (f i).isLt
        omega
      rw [hfil, Finset.sum_const, Nat.card_Icc]
      have hsub : (f i).val + 1 - 1 = (f i).val := by omega
      rw [hsub, nsmul_eq_mul, Real.log_pow]
    have hsum_eq : (∑ i : Fin (n - 1), ∑ k ∈ Finset.Icc 1 n,
          if k ≤ (f i).val then Real.log ((i.val + 2 : ℕ) : ℝ) else 0) =
        ∑ i : Fin (n - 1), Real.log ((((i.val + 2 : ℕ) : ℝ)) ^ (f i).val) :=
      Finset.sum_congr rfl fun i _ => hk_eval i
    rw [hsum_eq, ← Real.log_prod]
    · congr 1
      have hcast_prod : (∏ i : Fin (n - 1), (((i.val + 2 : ℕ) : ℝ)) ^ (f i).val) =
          ((∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val : ℕ) : ℝ) := by
        push_cast
        rfl
      rw [hcast_prod, hf_prod]
    · intro i _
      positivity
  rw [Finset.sum_congr rfl hf_sum, Finset.sum_const, nsmul_eq_mul]
  have hd : dFn P n = (validSet P n n).card := by
    have hn0 : n ≠ 0 := by omega
    simp [dFn, validSet, hn0]
  rw [hd]

private theorem part1_convolution_eq_logMul (P : ℕ → Bool) :
    LSeries.convolution (dCFn P) (LCFn P) = LSeries.logMul (dCFn P) := by
  funext n
  by_cases hn0 : n = 0
  · subst hn0
    simp [LSeries.logMul, dCFn, part1_dFn_zero]
  · by_cases hn1 : n = 1
    · subst hn1
      rw [LSeries.convolution_def]
      have hL1 : LFn P 1 = 0 := by simp [LFn]
      simp [LSeries.logMul, LCFn, hL1]
    · have hn2 : 2 ≤ n := by omega
      rw [LSeries.convolution_def]
      dsimp only
      have hLHS : (∑ p ∈ n.divisorsAntidiagonal, dCFn P p.1 * LCFn P p.2) =
          (((∑ p ∈ n.divisorsAntidiagonal, (dFn P p.1 : ℝ) * LFn P p.2) : ℝ) : ℂ) := by
        unfold dCFn LCFn
        push_cast
        rfl
      rw [hLHS, conv_real_eq P hn2]
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.natCast_log, mul_comm]
      rfl

-- Section from Part2Mellin
private theorem part2_FFn_one (P : ℕ → Bool) : FFn P 0 1 = 1 := by
  simp [FFn]

private noncomputable def p2_IFn (P : ℕ → Bool) (s : ℂ) : ℂ :=
  ∫ x in Set.Ioi (1 : ℝ), fFn P s x

private noncomputable def p2_fFnDeriv (P : ℕ → Bool) (s : ℂ) (x : ℝ) : ℂ :=
  -((Real.log x : ℂ) * fFn P s x)

private lemma p2_FFn_zero_eq (P : ℕ → Bool) (s : ℂ) :
    FFn P 0 s = s + s * (s - 1) * p2_IFn P s := by
  simp [FFn, p2_IFn, MeasureTheory.integral_Ici_eq_integral_Ioi]

private lemma p2_measurable_AFn (P : ℕ → Bool) : Measurable (AFn P) := by
  change Measurable ((fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, (dFn P n : ℝ)) ∘ Nat.floor)
  exact Measurable.of_discrete.comp Nat.measurable_floor

private lemma p2_aestronglyMeasurable_fFn (P : ℕ → Bool) (s : ℂ) :
    MeasureTheory.AEStronglyMeasurable (fFn P s)
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
  have h1 : Measurable (fun x : ℝ => ((AFn P x - x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((p2_measurable_AFn P).sub measurable_id)
  have h2 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx
    exact ((Complex.hasStrictDerivAt_cpow_const
      (Complex.ofReal_mem_slitPlane.mpr hx0)).hasDerivAt.continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable measurableSet_Ioi)

private lemma p2_aestronglyMeasurable_fFnDeriv (P : ℕ → Bool) (s : ℂ) :
    MeasureTheory.AEStronglyMeasurable (p2_fFnDeriv P s)
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
  have hlog : Measurable (fun x : ℝ => (Real.log x : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp Real.measurable_log
  exact (hlog.aestronglyMeasurable.mul (p2_aestronglyMeasurable_fFn P s)).neg

private lemma p2_norm_fFn_le (P : ℕ → Bool) (θ C : ℝ)
    (hA : ∀ x : ℝ, 1 ≤ x → |AFn P x - x| ≤ C * x ^ θ)
    (s : ℂ) {x : ℝ} (hx : 1 < x) :
    ‖fFn P s x‖ ≤ C * x ^ (θ - s.re - 1) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hpow : 0 ≤ x ^ (-s.re - 1) := Real.rpow_nonneg hx0.le _
  unfold fFn
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hre : (-s - 1).re = -s.re - 1 := by simp
  rw [hre]
  calc
    |AFn P x - x| * x ^ (-s.re - 1) ≤ (C * x ^ θ) * x ^ (-s.re - 1) :=
      mul_le_mul_of_nonneg_right (hA x hx.le) hpow
    _ = C * (x ^ θ * x ^ (-s.re - 1)) := by ring
    _ = C * x ^ (θ - s.re - 1) := by
      rw [← Real.rpow_add hx0]
      ring_nf

private lemma p2_integrableOn_fFn (P : ℕ → Bool) (θ C : ℝ)
    (hθ14 : θ < 1 / 4) (hA : ∀ x : ℝ, 1 ≤ x → |AFn P x - x| ≤ C * x ^ θ)
    (s : ℂ) (hs : 1 / 2 < s.re) :
    MeasureTheory.IntegrableOn (fFn P s) (Set.Ioi (1 : ℝ)) := by
  have hexp : θ - s.re - 1 < -1 := by linarith
  have hdom : MeasureTheory.IntegrableOn (fun x : ℝ => C * x ^ (θ - s.re - 1)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul C
  refine hdom.mono' (p2_aestronglyMeasurable_fFn P s) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  exact p2_norm_fFn_le P θ C hA s hx

private lemma p2_log_le_eight_rpow {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 : Real.log (x ^ (1 / 8 : ℝ)) ≤ x ^ (1 / 8 : ℝ) :=
    Real.log_le_self (Real.rpow_nonneg hx0.le _)
  rw [Real.log_rpow hx0] at h1
  linarith

private lemma p2_norm_fFnDeriv_le (P : ℕ → Bool) (θ C : ℝ) (hC : 0 < C)
    (hA : ∀ x : ℝ, 1 ≤ x → |AFn P x - x| ≤ C * x ^ θ)
    {s : ℂ} (hs : 1 / 2 < s.re) {x : ℝ} (hx : 1 < x) :
    ‖p2_fFnDeriv P s x‖ ≤ 8 * C * x ^ (θ - 11 / 8) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx.le
  have hlog8 : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := p2_log_le_eight_rpow hx.le
  have hf : ‖fFn P s x‖ ≤ C * x ^ (θ - s.re - 1) := p2_norm_fFn_le P θ C hA s hx
  have hmono : x ^ (θ - s.re - 1) ≤ x ^ (θ - 3 / 2) :=
    Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hf2 : ‖fFn P s x‖ ≤ C * x ^ (θ - 3 / 2) :=
    hf.trans (mul_le_mul_of_nonneg_left hmono hC.le)
  unfold p2_fFnDeriv
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0]
  calc
    Real.log x * ‖fFn P s x‖ ≤ (8 * x ^ (1 / 8 : ℝ)) * (C * x ^ (θ - 3 / 2)) :=
      mul_le_mul hlog8 hf2 (norm_nonneg _) (by positivity)
    _ = 8 * C * (x ^ (1 / 8 : ℝ) * x ^ (θ - 3 / 2)) := by ring
    _ = 8 * C * x ^ (θ - 11 / 8) := by
      rw [← Real.rpow_add hx0]
      ring_nf

private lemma p2_hasDerivAt_fFn (P : ℕ → Bool) {x : ℝ} (hx : 1 < x) (s : ℂ) :
    HasDerivAt (fun z : ℂ => fFn P z x) (p2_fFnDeriv P s x) s := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have hexp : HasDerivAt (fun z : ℂ => -z - 1) (-1) s := by
    simpa using ((hasDerivAt_id s).neg).sub_const (1 : ℂ)
  have hpow : HasDerivAt (fun z : ℂ => (x : ℂ) ^ (-z - 1))
      ((x : ℂ) ^ (-s - 1) * Complex.log (x : ℂ) * (-1)) s :=
    hexp.const_cpow (Or.inl hxne)
  have hmul : HasDerivAt (fun z : ℂ => fFn P z x)
      (((AFn P x - x : ℝ) : ℂ) * ((x : ℂ) ^ (-s - 1) * Complex.log (x : ℂ) * (-1))) s :=
    hpow.const_mul ((AFn P x - x : ℝ) : ℂ)
  have hval : ((AFn P x - x : ℝ) : ℂ) * ((x : ℂ) ^ (-s - 1) * Complex.log (x : ℂ) * (-1)) =
      p2_fFnDeriv P s x := by
    unfold p2_fFnDeriv fFn
    rw [← Complex.ofReal_log hx0.le]
    ring
  rwa [hval] at hmul

private lemma p2_hasDerivAt_FFn (P : ℕ → Bool) (θ C : ℝ)
    (hθ14 : θ < 1 / 4) (hC : 0 < C)
    (hA : ∀ x : ℝ, 1 ≤ x → |AFn P x - x| ≤ C * x ^ θ)
    {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) :
    HasDerivAt (FFn P 0)
      (1 + ((2 * s₀ - 1) * p2_IFn P s₀ +
        s₀ * (s₀ - 1) * ∫ x in Set.Ioi (1 : ℝ), p2_fFnDeriv P s₀ x)) s₀ := by
  have hopen : IsOpen {z : ℂ | 1 / 2 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hnhds : {z : ℂ | 1 / 2 < z.re} ∈ nhds s₀ := hopen.mem_nhds hs₀
  have hbound_int : MeasureTheory.IntegrableOn
      (fun x : ℝ => 8 * C * x ^ (θ - 11 / 8)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (8 * C)
  have hI : HasDerivAt (p2_IFn P) (∫ x in Set.Ioi (1 : ℝ), p2_fFnDeriv P s₀ x) s₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds
      (Filter.Eventually.of_forall (fun z => p2_aestronglyMeasurable_fFn P z))
      (p2_integrableOn_fFn P θ C hθ14 hA s₀ hs₀)
      (p2_aestronglyMeasurable_fFnDeriv P s₀)
      (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx z hz
        exact p2_norm_fFnDeriv_le P θ C hC hA hz hx)
      hbound_int
      (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx z _
        exact p2_hasDerivAt_fFn P hx z)).2
  have hid : HasDerivAt (fun z : ℂ => z) 1 s₀ := hasDerivAt_id s₀
  have hpoly0 : HasDerivAt (fun z : ℂ => z * (z - 1)) (1 * (s₀ - 1) + s₀ * 1) s₀ :=
    hid.mul (hid.sub_const (1 : ℂ))
  have hpoly : HasDerivAt (fun z : ℂ => z * (z - 1)) (2 * s₀ - 1) s₀ := by
    rwa [show 1 * (s₀ - 1) + s₀ * 1 = 2 * s₀ - 1 by ring] at hpoly0
  have hcomb : HasDerivAt (fun z : ℂ => z + z * (z - 1) * p2_IFn P z)
      (1 + ((2 * s₀ - 1) * p2_IFn P s₀ +
        s₀ * (s₀ - 1) * ∫ x in Set.Ioi (1 : ℝ), p2_fFnDeriv P s₀ x)) s₀ :=
    hid.add (hpoly.mul hI)
  rwa [show FFn P 0 = fun z : ℂ => z + z * (z - 1) * p2_IFn P z from
    funext (p2_FFn_zero_eq P)]

private theorem part2_FFn_analyticOnNhd (P : ℕ → Bool) (θ C : ℝ)
    (hθ0 : 0 ≤ θ) (hθ14 : θ < 1 / 4) (hC : 0 < C)
    (hA : ∀ x : ℝ, 1 ≤ x → |AFn P x - x| ≤ C * x ^ θ) :
    AnalyticOnNhd ℂ (FFn P 0) {s : ℂ | 1 / 2 < s.re} := by
  let _ := hθ0
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_)
    (isOpen_lt continuous_const Complex.continuous_re)
  exact (p2_hasDerivAt_FFn P θ C hθ14 hC hA hs).differentiableAt.differentiableWithinAt

private noncomputable def p2_termFn (P : ℕ → Bool) (t : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then 0
  else Set.indicator (Set.Ici (n : ℝ)) (fun y : ℝ => (dFn P n : ℝ) * y ^ (-t - 1)) x

private lemma p2_termFn_nonneg (P : ℕ → Bool) (t : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ p2_termFn P t n x := by
  unfold p2_termFn
  split_ifs with hn
  · exact le_rfl
  · refine Set.indicator_apply_nonneg (fun hx => ?_)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
    have hx0 : 0 ≤ x := le_trans (le_trans zero_le_one hn1) hx
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hx0 _)

private lemma p2_tsum_termFn_eq (P : ℕ → Bool) (t : ℝ) {x : ℝ} (hx : 1 < x) :
    (∑' n : ℕ, p2_termFn P t n x) = AFn P x * x ^ (-t - 1) := by
  have hx0 : 0 ≤ x := (lt_trans zero_lt_one hx).le
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
  · unfold AFn
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp hn.2
    simp [p2_termFn, hn0, Set.indicator_of_mem (Set.mem_Ici.mpr hnx)]
  · intro n hn
    unfold p2_termFn
    split_ifs with hn0
    · rfl
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hnot : ¬ (n ≤ ⌊x⌋₊) := fun hle => hn (Finset.mem_Icc.mpr ⟨hn1, hle⟩)
      have hnx : ¬ ((n : ℝ) ≤ x) := fun hle => hnot ((Nat.le_floor_iff hx0).mpr hle)
      exact Set.indicator_of_notMem (by simpa [Set.mem_Ici] using hnx) _

private lemma p2_integrable_termFn (P : ℕ → Bool) {t : ℝ} (ht : 3 < t) (n : ℕ) :
    MeasureTheory.Integrable (p2_termFn P t n)
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
  unfold p2_termFn
  split_ifs with hn
  · exact MeasureTheory.integrable_zero _ _ _
  · have hg : MeasureTheory.IntegrableOn (fun y : ℝ => (dFn P n : ℝ) * y ^ (-t - 1))
        (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (dFn P n : ℝ)
    exact hg.indicator measurableSet_Ici

private lemma p2_integral_termFn (P : ℕ → Bool) {t : ℝ} (ht : 3 < t) (n : ℕ) :
    (∫ x in Set.Ioi (1 : ℝ), p2_termFn P t n x) =
      if n = 0 then 0 else (dFn P n : ℝ) * (n : ℝ) ^ (-t) / t := by
  unfold p2_termFn
  split_ifs with hn
  · simp
  · rw [MeasureTheory.integral_indicator measurableSet_Ici,
      MeasureTheory.Measure.restrict_restrict measurableSet_Ici]
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hset : (∫ x in Set.Ici (n : ℝ) ∩ Set.Ioi (1 : ℝ), (dFn P n : ℝ) * x ^ (-t - 1)) =
        ∫ x in Set.Ioi (n : ℝ), (dFn P n : ℝ) * x ^ (-t - 1) := by
      rcases eq_or_lt_of_le hn1 with rfl | hn_gt
      · have heq : Set.Ici ((1 : ℕ) : ℝ) ∩ Set.Ioi (1 : ℝ) = Set.Ioi ((1 : ℕ) : ℝ) := by
          ext y
          simp only [Nat.cast_one, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi]
          exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
        rw [heq]
      · have hn_real : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt
        have heq : Set.Ici (n : ℝ) ∩ Set.Ioi (1 : ℝ) = Set.Ici (n : ℝ) := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi]
          exact ⟨fun h => h.1, fun h => ⟨h, lt_of_lt_of_le hn_real h⟩⟩
        rw [heq, MeasureTheory.integral_Ici_eq_integral_Ioi]
    rw [hset, MeasureTheory.integral_const_mul]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [integral_Ioi_rpow_of_lt (by linarith) hn_pos]
    have hsub : -t - 1 + 1 = -t := by ring
    rw [hsub]
    have ht0 : t ≠ 0 := by linarith
    field_simp [ht0]

private lemma p2_summable_integral_norm_termFn (P : ℕ → Bool) (C : ℝ)
    (hd : ∀ n : ℕ, (dFn P n : ℝ) ≤ (1 + 2 * C) * (n : ℝ))
    {t : ℝ} (ht : 3 < t) :
    Summable (fun n : ℕ => ∫ x in Set.Ioi (1 : ℝ), ‖p2_termFn P t n x‖) := by
  have hmaj : Summable (fun n : ℕ => ((1 + 2 * C) / t) * (n : ℝ) ^ (1 - t)) :=
    (Real.summable_nat_rpow.mpr (by linarith : 1 - t < -1)).mul_left ((1 + 2 * C) / t)
  refine hmaj.of_nonneg_of_le (fun n => MeasureTheory.integral_nonneg (fun _ => norm_nonneg _))
    (fun n => ?_)
  have hnorm : (∫ x in Set.Ioi (1 : ℝ), ‖p2_termFn P t n x‖) =
      ∫ x in Set.Ioi (1 : ℝ), p2_termFn P t n x := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    exact Real.norm_of_nonneg (p2_termFn_nonneg P t n x)
  rw [hnorm, p2_integral_termFn P ht n]
  split_ifs with hn
  · subst hn
    rw [Nat.cast_zero, Real.zero_rpow (by linarith : 1 - t ≠ 0), mul_zero]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpow_nn : 0 ≤ (n : ℝ) ^ (-t) := Real.rpow_nonneg hn_pos.le _
    have ht_pos : 0 < t := by linarith
    calc
      (dFn P n : ℝ) * (n : ℝ) ^ (-t) / t
          ≤ ((1 + 2 * C) * (n : ℝ)) * (n : ℝ) ^ (-t) / t := by
            gcongr
            exact hd n
      _ = ((1 + 2 * C) / t) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-t)) := by
            rw [Real.rpow_one]
            ring
      _ = ((1 + 2 * C) / t) * (n : ℝ) ^ (1 - t) := by
            rw [← Real.rpow_add hn_pos]
            ring_nf

private lemma p2_FFn_eq_sub_one_mul_LSeries_real (P : ℕ → Bool) (θ C : ℝ)
    (hθ14 : θ < 1 / 4) (hA : ∀ x : ℝ, 1 ≤ x → |AFn P x - x| ≤ C * x ^ θ)
    (hd : ∀ n : ℕ, (dFn P n : ℝ) ≤ (1 + 2 * C) * (n : ℝ))
    {t : ℝ} (ht : 3 < t) :
    FFn P 0 (t : ℂ) = ((t : ℂ) - 1) * LSeries (dCFn P) (t : ℂ) := by
  have hI_real : p2_IFn P (t : ℂ) =
      ((∫ x in Set.Ioi (1 : ℝ), (AFn P x - x) * x ^ (-t - 1) : ℝ) : ℂ) := by
    unfold p2_IFn
    rw [← integral_complex_ofReal]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : 0 ≤ x := (lt_trans zero_lt_one hx).le
    unfold fFn
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx0]
    push_cast
    rfl
  have hint_diff : MeasureTheory.IntegrableOn
      (fun x : ℝ => (AFn P x - x) * x ^ (-t - 1)) (Set.Ioi (1 : ℝ)) := by
    have hexp : θ - t - 1 < -1 := by linarith
    have hdom : MeasureTheory.IntegrableOn (fun x : ℝ => C * x ^ (θ - t - 1)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul C
    have hmeas : Measurable (fun x : ℝ => (AFn P x - x) * x ^ (-t - 1)) :=
      ((p2_measurable_AFn P).sub measurable_id).mul (measurable_id.pow_const (-t - 1))
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    calc
      |AFn P x - x| * x ^ (-t - 1) ≤ (C * x ^ θ) * x ^ (-t - 1) :=
        mul_le_mul_of_nonneg_right (hA x hx.le) (Real.rpow_nonneg hx0.le _)
      _ = C * x ^ (θ - t - 1) := by
        rw [mul_assoc, ← Real.rpow_add hx0]
        ring_nf
  have hint_x : MeasureTheory.IntegrableOn (fun x : ℝ => x * x ^ (-t - 1)) (Set.Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -t < -1) zero_lt_one).congr_fun
      (fun x hx => ?_) measurableSet_Ioi
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    calc
      x ^ (-t) = x ^ (1 + (-t - 1)) := by ring_nf
      _ = x ^ (1 : ℝ) * x ^ (-t - 1) := Real.rpow_add hx0 1 (-t - 1)
      _ = x * x ^ (-t - 1) := by rw [Real.rpow_one]
  have hint_A : MeasureTheory.IntegrableOn
      (fun x : ℝ => AFn P x * x ^ (-t - 1)) (Set.Ioi (1 : ℝ)) := by
    refine (hint_diff.add hint_x).congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]
    ring
  have hsplit : (∫ x in Set.Ioi (1 : ℝ), (AFn P x - x) * x ^ (-t - 1)) =
      (∫ x in Set.Ioi (1 : ℝ), AFn P x * x ^ (-t - 1)) -
        ∫ x in Set.Ioi (1 : ℝ), x * x ^ (-t - 1) := by
    rw [← MeasureTheory.integral_sub hint_A hint_x]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    ring
  have hx_val : (∫ x in Set.Ioi (1 : ℝ), x * x ^ (-t - 1)) = 1 / (t - 1) := by
    have hcongr : (∫ x in Set.Ioi (1 : ℝ), x * x ^ (-t - 1)) =
        ∫ x in Set.Ioi (1 : ℝ), x ^ (-t) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
      have hx0 : 0 < x := lt_trans zero_lt_one hx
      calc
        x * x ^ (-t - 1) = x ^ (1 : ℝ) * x ^ (-t - 1) := by rw [Real.rpow_one]
        _ = x ^ (1 + (-t - 1)) := (Real.rpow_add hx0 1 (-t - 1)).symm
        _ = x ^ (-t) := by ring_nf
    rw [hcongr, integral_Ioi_rpow_of_lt (by linarith : -t < -1) zero_lt_one, Real.one_rpow]
    have ht1 : t - 1 ≠ 0 := by linarith
    have hmt1 : -t + 1 ≠ 0 := by linarith
    field_simp [ht1, hmt1]
    ring
  have hA_val : (∫ x in Set.Ioi (1 : ℝ), AFn P x * x ^ (-t - 1)) =
      (∑' n : ℕ, if n = 0 then (0 : ℝ) else (dFn P n : ℝ) * (n : ℝ) ^ (-t)) / t := by
    have hcongr : (∫ x in Set.Ioi (1 : ℝ), AFn P x * x ^ (-t - 1)) =
        ∫ x in Set.Ioi (1 : ℝ), ∑' n : ℕ, p2_termFn P t n x := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
      exact (p2_tsum_termFn_eq P t hx).symm
    rw [hcongr, ← MeasureTheory.integral_tsum_of_summable_integral_norm
      (p2_integrable_termFn P ht) (p2_summable_integral_norm_termFn P C hd ht)]
    simp_rw [p2_integral_termFn P ht]
    rw [← tsum_div_const]
    refine tsum_congr (fun n => ?_)
    split_ifs <;> simp
  let D : ℝ := ∑' n : ℕ, if n = 0 then (0 : ℝ) else (dFn P n : ℝ) * (n : ℝ) ^ (-t)
  have hreal_alg : t + t * (t - 1) * (D / t - 1 / (t - 1)) = (t - 1) * D := by
    have ht0 : t ≠ 0 := by linarith
    have ht1 : t - 1 ≠ 0 := by linarith
    field_simp [ht0, ht1]
    ring
  have hD_cast : (D : ℂ) = LSeries (dCFn P) (t : ℂ) := by
    unfold D LSeries
    rw [Complex.ofReal_tsum]
    refine tsum_congr (fun n => ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn, dCFn, Complex.ofReal_mul,
        Complex.ofReal_natCast, div_eq_mul_inv, ← Complex.cpow_neg]
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
      push_cast
      rfl
  rw [p2_FFn_zero_eq, hI_real, hsplit, hA_val, hx_val]
  have hcast : (t : ℂ) + (t : ℂ) * ((t : ℂ) - 1) * (((D / t - 1 / (t - 1) : ℝ)) : ℂ) =
      (((t + t * (t - 1) * (D / t - 1 / (t - 1)) : ℝ)) : ℂ) := by
    push_cast
    rfl
  rw [hcast, hreal_alg, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, hD_cast]

private theorem part2_real_dirichlet_id (P : ℕ → Bool) (θ C : ℝ)
    (hθ0 : 0 ≤ θ) (hθ14 : θ < 1 / 4) (hC : 0 < C)
    (hA : ∀ x : ℝ, 1 ≤ x → |AFn P x - x| ≤ C * x ^ θ)
    (hd : ∀ n : ℕ, (dFn P n : ℝ) ≤ (1 + 2 * C) * (n : ℝ))
    (hconv : LSeries.convolution (dCFn P) (LCFn P) = LSeries.logMul (dCFn P))
    (hz : ∀ n : ℕ, |zFn P n| ≤ (n : ℝ) ^ 2 + 1)
    (σ : ℝ) (hσ : 3 < σ) :
    -(((σ : ℂ) - 1) * deriv (FFn P 0) (σ : ℂ)) +
      FFn P 0 (σ : ℂ) * (1 - ((σ : ℂ) - 1) * riemannZeta (σ : ℂ)) =
      ((σ : ℂ) - 1) * FFn P 0 (σ : ℂ) * LSeries (zCFn P) (σ : ℂ) := by
  have habs_le : LSeries.abscissaOfAbsConv (dCFn P) ≤ ((1 : ℝ) + 1 : ℝ) := by
    exact_mod_cast LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (x := 1) ⟨1 + 2 * C,
      fun n _ => by
        rw [dCFn, Complex.norm_natCast, Real.rpow_one]
        exact hd n⟩
  have habs_lt : LSeries.abscissaOfAbsConv (dCFn P) < (σ : ℂ).re := by
    refine lt_of_le_of_lt habs_le ?_
    exact EReal.coe_lt_coe_iff.mpr (by simp; linarith)
  have hd_sum : LSeriesSummable (dCFn P) (σ : ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re habs_lt
  have hd_deriv : HasDerivAt (LSeries (dCFn P))
      (-LSeries (LSeries.logMul (dCFn P)) (σ : ℂ)) (σ : ℂ) :=
    LSeries_hasDerivAt habs_lt
  have hF_diff : DifferentiableAt ℂ (FFn P 0) (σ : ℂ) :=
    (part2_FFn_analyticOnNhd P θ C hθ0 hθ14 hC hA (σ : ℂ) (by simp; linarith)).differentiableAt
  have hF_real_deriv : HasDerivAt (fun t : ℝ => FFn P 0 (t : ℂ))
      (deriv (FFn P 0) (σ : ℂ)) σ :=
    hF_diff.hasDerivAt.comp_ofReal
  have hg_deriv : HasDerivAt (fun s : ℂ => (s - 1) * LSeries (dCFn P) s)
      (1 * LSeries (dCFn P) (σ : ℂ) +
        ((σ : ℂ) - 1) * (-LSeries (LSeries.logMul (dCFn P)) (σ : ℂ))) (σ : ℂ) :=
    ((hasDerivAt_id (σ : ℂ)).sub_const (1 : ℂ)).mul hd_deriv
  have hg_real_deriv : HasDerivAt (fun t : ℝ => ((t : ℂ) - 1) * LSeries (dCFn P) (t : ℂ))
      (1 * LSeries (dCFn P) (σ : ℂ) +
        ((σ : ℂ) - 1) * (-LSeries (LSeries.logMul (dCFn P)) (σ : ℂ))) σ :=
    hg_deriv.comp_ofReal
  have hev : (fun t : ℝ => FFn P 0 (t : ℂ)) =ᶠ[nhds σ]
      (fun t : ℝ => ((t : ℂ) - 1) * LSeries (dCFn P) (t : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hσ] with t ht
    exact p2_FFn_eq_sub_one_mul_LSeries_real P θ C hθ14 hA hd ht
  have hderiv_eq : deriv (FFn P 0) (σ : ℂ) =
      1 * LSeries (dCFn P) (σ : ℂ) +
        ((σ : ℂ) - 1) * (-LSeries (LSeries.logMul (dCFn P)) (σ : ℂ)) :=
    hF_real_deriv.unique (hg_real_deriv.congr_of_eventuallyEq hev)
  have hz_sum : LSeriesSummable (zCFn P) (σ : ℂ) := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := 3) (by simp; linarith) ⟨2, fun n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
    have hsq : 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    rw [zCFn, Complex.norm_real, Real.norm_eq_abs]
    have hexp : (3 : ℝ) - 1 = (2 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    linarith [hz n]
  have h1_sum : LSeriesSummable 1 (σ : ℂ) :=
    LSeriesSummable_one_iff.mpr (by simp; linarith)
  have hLz : ∀ {n : ℕ}, n ≠ 0 → LCFn P n = (zCFn P + 1) n := by
    intro n hn
    simp only [LCFn, Pi.add_apply, zCFn, zFn, hn, ↓reduceIte, Pi.one_apply, Complex.ofReal_sub,
      Complex.ofReal_one]
    ring
  have hL_sum : LSeriesSummable (LCFn P) (σ : ℂ) :=
    (LSeriesSummable_congr (σ : ℂ) hLz).mpr (LSeriesSummable.add hz_sum h1_sum)
  have hL_eq : LSeries (LCFn P) (σ : ℂ) = LSeries (zCFn P) (σ : ℂ) + riemannZeta (σ : ℂ) := by
    rw [LSeries_congr hLz (σ : ℂ), LSeries_add hz_sum h1_sum,
      LSeries_one_eq_riemannZeta (by simp; linarith)]
  have hlog_eq : LSeries (LSeries.logMul (dCFn P)) (σ : ℂ) =
      LSeries (dCFn P) (σ : ℂ) * (LSeries (zCFn P) (σ : ℂ) + riemannZeta (σ : ℂ)) := by
    rw [← hconv, LSeries_convolution' hd_sum hL_sum, hL_eq]
  have hF_eq : FFn P 0 (σ : ℂ) = ((σ : ℂ) - 1) * LSeries (dCFn P) (σ : ℂ) :=
    p2_FFn_eq_sub_one_mul_LSeries_real P θ C hθ14 hA hd hσ
  rw [hderiv_eq, hF_eq, hlog_eq]
  ring

-- Section from Part3Laplace
private noncomputable def MFn (P : ℕ → Bool) (s : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ),
    ((∑' n : ℕ, zFn P n * Real.exp (-(n : ℝ) * u) : ℝ) : ℂ) * (u : ℂ) ^ (s - 1)

namespace Part3Aux

private noncomputable def GFn (P : ℕ → Bool) (u : ℝ) : ℝ :=
  ∑' n : ℕ, zFn P n * Real.exp (-(n : ℝ) * u)

lemma MFn_eq_mellin (P : ℕ → Bool) :
    MFn P = mellin (fun u : ℝ => ((GFn P u : ℝ) : ℂ)) := by
  funext s
  simp only [MFn, GFn, mellin, smul_eq_mul, mul_comm]

lemma exp_neg_nat_mul (n : ℕ) (u : ℝ) :
    Real.exp (-(n : ℝ) * u) = (Real.exp (-u)) ^ n := by
  rw [show -(n : ℝ) * u = (n : ℝ) * (-u) by ring, Real.exp_nat_mul]

lemma norm_exp_neg_lt_one {u : ℝ} (hu : 0 < u) :
    ‖Real.exp (-u)‖ < 1 := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_lt_one_iff.mpr (by linarith)

lemma summable_pow_mul_exp (k : ℕ) {u : ℝ} (hu : 0 < u) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * Real.exp (-(n : ℝ) * u)) := by
  simp_rw [exp_neg_nat_mul]
  exact (hasSum_pow_mul_geometric_of_norm_lt_one k (norm_exp_neg_lt_one hu)).summable

lemma summable_sq_add_one_mul_exp {u : ℝ} (hu : 0 < u) :
    Summable (fun n : ℕ => ((n : ℝ) ^ 2 + 1) * Real.exp (-(n : ℝ) * u)) := by
  have h2 := summable_pow_mul_exp 2 hu
  have h0 := summable_pow_mul_exp 0 hu
  refine (h2.add h0).congr (fun n => ?_)
  simp only [pow_zero]
  ring

lemma norm_zFn_exp_le (P : ℕ → Bool)
    (hz : ∀ n : ℕ, |zFn P n| ≤ (n : ℝ) ^ 2 + 1) (n : ℕ) {u v : ℝ} (huv : v ≤ u) :
    ‖zFn P n * Real.exp (-(n : ℝ) * u)‖ ≤ ((n : ℝ) ^ 2 + 1) * Real.exp (-(n : ℝ) * v) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul (hz n) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

lemma summable_norm_zFn_exp (P : ℕ → Bool)
    (hz : ∀ n : ℕ, |zFn P n| ≤ (n : ℝ) ^ 2 + 1) {u : ℝ} (hu : 0 < u) :
    Summable (fun n : ℕ => ‖zFn P n * Real.exp (-(n : ℝ) * u)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => norm_zFn_exp_le P hz n le_rfl) (summable_sq_add_one_mul_exp hu)

lemma continuousOn_GFn (P : ℕ → Bool)
    (hz : ∀ n : ℕ, |zFn P n| ≤ (n : ℝ) ^ 2 + 1) :
    ContinuousOn (GFn P) (Set.Ioi (0 : ℝ)) := by
  refine continuousOn_of_forall_continuousAt (fun u₀ hu₀ => ?_)
  have hu₀' : (0 : ℝ) < u₀ := hu₀
  have h_cont : ContinuousOn (GFn P) (Set.Ioi (u₀ / 2)) := by
    refine continuousOn_tsum (fun n => ?_)
      (summable_sq_add_one_mul_exp (by linarith : 0 < u₀ / 2))
      (fun n u hu => norm_zFn_exp_le P hz n (le_of_lt hu))
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  exact h_cont.continuousAt (Ioi_mem_nhds (by linarith))

lemma GFn_isBigO_atTop (P : ℕ → Bool)
    (hz : ∀ n : ℕ, |zFn P n| ≤ (n : ℝ) ^ 2 + 1) :
    (fun u : ℝ => ((GFn P u : ℝ) : ℂ)) =O[Filter.atTop]
      (fun u : ℝ => Real.exp (-(1 / 2) * u)) := by
  let g : ℕ → ℝ := fun n => ((n : ℝ) ^ 2 + 1) * Real.exp (-(n : ℝ) * (1 / 2))
  have hg : Summable g := summable_sq_add_one_mul_exp (by norm_num : (0 : ℝ) < 1 / 2)
  refine Asymptotics.IsBigO.of_bound (∑' n : ℕ, g n) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h_term : ∀ n : ℕ,
      ‖zFn P n * Real.exp (-(n : ℝ) * u)‖ ≤ g n * Real.exp (-(1 / 2) * u) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [zFn, ↓reduceIte, zero_mul, norm_zero]
      positivity
    · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      dsimp only [g]
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul (hz n) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
      nlinarith
  calc ‖GFn P u‖
    _ ≤ ∑' n : ℕ, ‖zFn P n * Real.exp (-(n : ℝ) * u)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_zFn_exp P hz (by linarith))
    _ ≤ ∑' n : ℕ, g n * Real.exp (-(1 / 2) * u) :=
        (summable_norm_zFn_exp P hz (by linarith)).tsum_le_tsum h_term (hg.mul_right _)
    _ = (∑' n : ℕ, g n) * Real.exp (-(1 / 2) * u) := tsum_mul_right

private noncomputable def cFn (P : ℕ → Bool) (k : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (k + 1), zFn P a * zFn P (k - a)

lemma zFn_zero (P : ℕ → Bool) : zFn P 0 = 0 := by simp [zFn]

lemma zFn_of_pos (P : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) : zFn P n = LFn P n - 1 := by
  have : n ≠ 0 := by omega
  simp [zFn, this]

lemma SFn_eq_sum_zFn (P : ℕ → Bool) (N : ℕ) :
    SFn (LFn P) N = ∑ a ∈ Finset.Icc 1 N, zFn P a * ∑ b ∈ Finset.Icc 1 (N - a), zFn P b := by
  unfold SFn
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Finset.mem_Icc] at ha
  rw [← zFn_of_pos P ha.1]
  congr 1
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [Finset.mem_Icc] at hb
  rw [← zFn_of_pos P hb.1]

lemma SFn_zero (P : ℕ → Bool) : SFn (LFn P) 0 = 0 := by simp [SFn]

lemma SFn_one (P : ℕ → Bool) : SFn (LFn P) 1 = 0 := by simp [SFn]

lemma cFn_zero (P : ℕ → Bool) : cFn P 0 = 0 := by simp [cFn, zFn_zero]

lemma SFn_succ (P : ℕ → Bool) (N : ℕ) :
    SFn (LFn P) (N + 1) = SFn (LFn P) N + cFn P (N + 1) := by
  have hIcc : ∀ m : ℕ, Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    intro m; ext x; simp; omega
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext x; simp; omega
  rw [SFn_eq_sum_zFn P (N + 1), SFn_eq_sum_zFn P N, hIcc N,
    Finset.sum_insert (by simp)]
  have htop : zFn P (N + 1) * (∑ b ∈ Finset.Icc 1 (N + 1 - (N + 1)), zFn P b) = 0 := by
    simp
  rw [htop, zero_add]
  have hinner : ∀ a ∈ Finset.Icc 1 N,
      zFn P a * (∑ b ∈ Finset.Icc 1 (N + 1 - a), zFn P b) =
        zFn P a * (∑ b ∈ Finset.Icc 1 (N - a), zFn P b) + zFn P a * zFn P (N + 1 - a) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    have hsub : N + 1 - a = (N - a) + 1 := by omega
    rw [hsub, hIcc (N - a), Finset.sum_insert (by simp)]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  congr 1
  unfold cFn
  rw [Finset.sum_range_succ, Nat.sub_self, zFn_zero, mul_zero, add_zero,
    hrange, Finset.sum_insert (by simp), zFn_zero, zero_mul, zero_add]

lemma sum_cFn_mul_pow (P : ℕ → Bool) (r : ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), cFn P k * r ^ k =
      (1 - r) * (∑ k ∈ Finset.range M, SFn (LFn P) k * r ^ k) +
        SFn (LFn P) M * r ^ M := by
  induction M with
  | zero =>
    simp [cFn_zero, SFn_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := fun k => SFn (LFn P) k * r ^ k)]
    have hc : cFn P (M + 1) = SFn (LFn P) (M + 1) - SFn (LFn P) M := by
      linarith [SFn_succ P M]
    rw [hc, pow_succ]
    ring

lemma abs_SFn_le_cubic (P : ℕ → Bool) {B : ℝ} (hB0 : 0 < B)
    (hS : ∀ n : ℕ, 2 ≤ n → |SFn (LFn P) n| ≤ B * (n : ℝ) * (Real.log n) ^ 2) (N : ℕ) :
    |SFn (LFn P) N| ≤ B * (N : ℝ) ^ 3 := by
  rcases lt_or_ge N 2 with hN | hN
  · interval_cases N
    · simp [SFn_zero]
    · simp [SFn_one, hB0.le]
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hlogN : Real.log (N : ℝ) ≤ (N : ℝ) :=
      (Real.log_le_sub_one_of_pos hNpos).trans (by linarith)
    have hsq : (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 :=
      pow_le_pow_left₀ hlog0 hlogN 2
    calc |SFn (LFn P) N|
      _ ≤ B * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := hS N hN
      _ ≤ B * (N : ℝ) * (N : ℝ) ^ 2 := by gcongr
      _ = B * (N : ℝ) ^ 3 := by ring

lemma summable_norm_SFn_exp (P : ℕ → Bool) {B : ℝ} (hB0 : 0 < B)
    (hS : ∀ n : ℕ, 2 ≤ n → |SFn (LFn P) n| ≤ B * (n : ℝ) * (Real.log n) ^ 2)
    {u : ℝ} (hu : 0 < u) :
    Summable (fun N : ℕ => ‖SFn (LFn P) N * (Real.exp (-u)) ^ N‖) := by
  have h3 : Summable (fun N : ℕ => B * ((N : ℝ) ^ 3 * Real.exp (-(N : ℝ) * u))) :=
    (summable_pow_mul_exp 3 hu).mul_left B
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun N => ?_) h3
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (Real.exp_pos _) _),
    ← exp_neg_nat_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_SFn_le_cubic P hB0 hS N) (Real.exp_pos _).le

lemma sq_GFn_eq (P : ℕ → Bool)
    (hz : ∀ n : ℕ, |zFn P n| ≤ (n : ℝ) ^ 2 + 1)
    {B : ℝ} (hB0 : 0 < B)
    (hS : ∀ n : ℕ, 2 ≤ n → |SFn (LFn P) n| ≤ B * (n : ℝ) * (Real.log n) ^ 2)
    {u : ℝ} (hu : 0 < u) :
    (GFn P u) ^ 2 =
      (1 - Real.exp (-u)) * ∑' N : ℕ, SFn (LFn P) N * (Real.exp (-u)) ^ N := by
  let r : ℝ := Real.exp (-u)
  let f : ℕ → ℝ := fun n => zFn P n * Real.exp (-(n : ℝ) * u)
  have hf : Summable (fun n => ‖f n‖) := summable_norm_zFn_exp P hz hu
  have h_cauchy : HasSum (fun k : ℕ => cFn P k * r ^ k) ((GFn P u) ^ 2) := by
    rw [sq, GFn]
    convert hasSum_sum_range_mul_of_summable_norm hf hf using 1
    ext k
    unfold cFn f
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hexp : Real.exp (-(a : ℝ) * u) * Real.exp (-((k - a : ℕ) : ℝ) * u) = r ^ k := by
      dsimp only [r]
      rw [← Real.exp_add, ← exp_neg_nat_mul]
      congr 1
      rw [Nat.cast_sub hak]
      ring
    calc zFn P a * zFn P (k - a) * r ^ k
      _ = (zFn P a * zFn P (k - a)) *
            (Real.exp (-(a : ℝ) * u) * Real.exp (-((k - a : ℕ) : ℝ) * u)) := by rw [hexp]
      _ = (zFn P a * Real.exp (-(a : ℝ) * u)) *
            (zFn P (k - a) * Real.exp (-((k - a : ℕ) : ℝ) * u)) := by ring
  have h_lhs : Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (M + 1), cFn P k * r ^ k)
      Filter.atTop (nhds ((GFn P u) ^ 2)) :=
    h_cauchy.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have hS_sum : Summable (fun N : ℕ => SFn (LFn P) N * r ^ N) :=
    (summable_norm_SFn_exp P hB0 hS hu).of_norm
  have h_tail : Filter.Tendsto (fun M : ℕ => SFn (LFn P) M * r ^ M) Filter.atTop (nhds 0) :=
    hS_sum.tendsto_atTop_zero
  have h_rhs : Filter.Tendsto
      (fun M : ℕ => (1 - r) * (∑ k ∈ Finset.range M, SFn (LFn P) k * r ^ k) + SFn (LFn P) M * r ^ M)
      Filter.atTop (nhds ((1 - r) * (∑' N : ℕ, SFn (LFn P) N * r ^ N) + 0)) :=
    (hS_sum.hasSum.tendsto_sum_nat.const_mul (1 - r)).add h_tail
  rw [add_zero] at h_rhs
  simp_rw [← sum_cFn_mul_pow P r] at h_rhs
  exact tendsto_nhds_unique h_lhs h_rhs

lemma log_le_rpow_div {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have hxε : 0 < x ^ ε := Real.rpow_pos_of_pos hx ε
  have h1 : ε * Real.log x ≤ x ^ ε := by
    rw [← Real.log_rpow hx ε]
    linarith [Real.log_le_sub_one_of_pos hxε]
  exact (le_div_iff₀ hε).mpr (by linarith)

lemma abs_SFn_le_rpow (P : ℕ → Bool) {B ε : ℝ} (hB0 : 0 < B) (hε : 0 < ε)
    (hS : ∀ n : ℕ, 2 ≤ n → |SFn (LFn P) n| ≤ B * (n : ℝ) * (Real.log n) ^ 2) (N : ℕ) :
    |SFn (LFn P) N| ≤ (B / ε ^ 2) * ((N : ℝ) * (N : ℝ) ^ (2 * ε)) := by
  rcases lt_or_ge N 2 with hN | hN
  · interval_cases N
    · simp [SFn_zero]
    · simp only [SFn_one, abs_zero, Nat.cast_one, Real.one_rpow, mul_one]
      positivity
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hlog : Real.log (N : ℝ) ≤ (N : ℝ) ^ ε / ε := log_le_rpow_div hNpos hε
    have hsq : (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ (2 * ε) / ε ^ 2 := by
      calc (Real.log (N : ℝ)) ^ 2
        _ ≤ ((N : ℝ) ^ ε / ε) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
        _ = ((N : ℝ) ^ ε) ^ (2 : ℕ) / ε ^ 2 := div_pow _ _ 2
        _ = (N : ℝ) ^ (2 * ε) / ε ^ 2 := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ ε) 2, ← Real.rpow_mul hNpos.le]
            congr 2
            push_cast
            ring
    calc |SFn (LFn P) N|
      _ ≤ B * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := hS N hN
      _ ≤ B * (N : ℝ) * ((N : ℝ) ^ (2 * ε) / ε ^ 2) := by gcongr
      _ = (B / ε ^ 2) * ((N : ℝ) * (N : ℝ) ^ (2 * ε)) := by ring

lemma rpow_le_exp_of_pos {y α : ℝ} (hy : 0 < y) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    y ^ α ≤ Real.exp y := by
  rcases le_or_gt y 1 with hy1 | hy1
  · exact (Real.rpow_le_rpow hy.le hy1 hα0).trans
      ((Real.one_rpow α).le.trans (Real.one_le_exp hy.le))
  · exact (Real.rpow_le_rpow_of_exponent_le hy1.le hα1).trans
      ((Real.rpow_one y).le.trans (by linarith [Real.add_one_le_exp y]))

lemma nat_mul_rpow_exp_le (N : ℕ) {u ε : ℝ} (hu0 : 0 < u)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ((N : ℝ) * (N : ℝ) ^ (2 * ε)) * (Real.exp (-u)) ^ N ≤
      2 * u ^ (-(2 * ε)) * ((N : ℝ) * (Real.exp (-u / 2)) ^ N) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hy : 0 < (N : ℝ) * (u / 2) := by positivity
    have h1 : ((N : ℝ) * (u / 2)) ^ (2 * ε) ≤ Real.exp ((N : ℝ) * (u / 2)) :=
      rpow_le_exp_of_pos hy (by linarith) (by linarith)
    rw [Real.mul_rpow hNpos.le (by positivity),
      Real.div_rpow hu0.le zero_le_two] at h1
    have h2pos : (0 : ℝ) < u ^ (2 * ε) / (2 : ℝ) ^ (2 * ε) := by positivity
    have h2 : (N : ℝ) ^ (2 * ε) ≤
        (2 : ℝ) ^ (2 * ε) * u ^ (-(2 * ε)) * Real.exp ((N : ℝ) * (u / 2)) := by
      have hdiv : (N : ℝ) ^ (2 * ε) ≤
          Real.exp ((N : ℝ) * (u / 2)) / (u ^ (2 * ε) / (2 : ℝ) ^ (2 * ε)) :=
        (le_div_iff₀ h2pos).mpr h1
      refine hdiv.trans_eq ?_
      rw [Real.rpow_neg hu0.le]
      field_simp
    have h2le : (2 : ℝ) ^ (2 * ε) ≤ 2 := by
      calc (2 : ℝ) ^ (2 * ε)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have hexp : Real.exp ((N : ℝ) * (u / 2)) * (Real.exp (-u)) ^ N =
        (Real.exp (-u / 2)) ^ N := by
      rw [← exp_neg_nat_mul, ← Real.exp_add,
        show -u / 2 = -(u / 2) by ring, ← exp_neg_nat_mul]
      congr 1
      ring
    calc ((N : ℝ) * (N : ℝ) ^ (2 * ε)) * (Real.exp (-u)) ^ N
      _ = (N : ℝ) * ((N : ℝ) ^ (2 * ε) * (Real.exp (-u)) ^ N) := by ring
      _ ≤ (N : ℝ) * (((2 : ℝ) ^ (2 * ε) * u ^ (-(2 * ε)) * Real.exp ((N : ℝ) * (u / 2))) *
            (Real.exp (-u)) ^ N) := by gcongr
      _ = (2 : ℝ) ^ (2 * ε) * (u ^ (-(2 * ε)) *
            ((N : ℝ) * (Real.exp ((N : ℝ) * (u / 2)) * (Real.exp (-u)) ^ N))) := by ring
      _ = (2 : ℝ) ^ (2 * ε) * (u ^ (-(2 * ε)) * ((N : ℝ) * (Real.exp (-u / 2)) ^ N)) := by
          rw [hexp]
      _ ≤ 2 * (u ^ (-(2 * ε)) * ((N : ℝ) * (Real.exp (-u / 2)) ^ N)) := by gcongr
      _ = 2 * u ^ (-(2 * ε)) * ((N : ℝ) * (Real.exp (-u / 2)) ^ N) := by ring

lemma exp_neg_le_one_sub_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-t) ≤ 1 - t / 2 := by
  have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have h2 : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]
    simp
  have h3 : 0 < Real.exp (-t) := Real.exp_pos (-t)
  nlinarith

lemma tsum_nat_mul_exp_half_le {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∑' N : ℕ, (N : ℝ) * (Real.exp (-u / 2)) ^ N ≤ 16 / u ^ 2 := by
  let r₂ : ℝ := Real.exp (-u / 2)
  have hr₂_norm : ‖r₂‖ < 1 := by
    dsimp only [r₂]
    rw [show -u / 2 = -(u / 2) by ring]
    exact norm_exp_neg_lt_one (by linarith)
  rw [tsum_coe_mul_geometric_of_norm_lt_one hr₂_norm]
  have hr₂_le : r₂ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h_sub : u / 4 ≤ 1 - r₂ := by
    have h := exp_neg_le_one_sub_half (t := u / 2) (by linarith) (by linarith)
    dsimp only [r₂]
    rw [show -u / 2 = -(u / 2) by ring]
    linarith
  have h_sq : (u / 4) ^ 2 ≤ (1 - r₂) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h_sub 2
  calc r₂ / (1 - r₂) ^ 2
    _ ≤ 1 / (u / 4) ^ 2 := div_le_div₀ zero_le_one hr₂_le (by positivity) h_sq
    _ = 16 / u ^ 2 := by ring

lemma GFn_isBigO_zero (P : ℕ → Bool)
    (hz : ∀ n : ℕ, |zFn P n| ≤ (n : ℝ) ^ 2 + 1)
    {B ε : ℝ} (hB0 : 0 < B)
    (hS : ∀ n : ℕ, 2 ≤ n → |SFn (LFn P) n| ≤ B * (n : ℝ) * (Real.log n) ^ 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    (fun u : ℝ => ((GFn P u : ℝ) : ℂ)) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      (fun u : ℝ => u ^ (-(1 / 2 + ε))) := by
  let C : ℝ := Real.sqrt (32 * B / ε ^ 2)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with u hu
  have hu0 : 0 < u := hu.1
  have hu1 : u ≤ 1 := hu.2
  rw [Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
  have h_one_sub_nonneg : 0 ≤ 1 - Real.exp (-u) := by
    have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have h_one_sub_le : 1 - Real.exp (-u) ≤ u := by
    linarith [Real.add_one_le_exp (-u)]
  have h_sum_r₂ : Summable (fun N : ℕ => (N : ℝ) * (Real.exp (-u / 2)) ^ N) := by
    have hr₂ : ‖Real.exp (-u / 2)‖ < 1 := by
      rw [show -u / 2 = -(u / 2) by ring]
      exact norm_exp_neg_lt_one (by linarith)
    exact (hasSum_coe_mul_geometric_of_norm_lt_one hr₂).summable
  have h_term : ∀ N : ℕ,
      ‖SFn (LFn P) N * (Real.exp (-u)) ^ N‖ ≤
        (B / ε ^ 2) * (2 * u ^ (-(2 * ε)) * ((N : ℝ) * (Real.exp (-u / 2)) ^ N)) := by
    intro N
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (Real.exp_pos _) _)]
    calc |SFn (LFn P) N| * (Real.exp (-u)) ^ N
      _ ≤ ((B / ε ^ 2) * ((N : ℝ) * (N : ℝ) ^ (2 * ε))) * (Real.exp (-u)) ^ N :=
          mul_le_mul_of_nonneg_right (abs_SFn_le_rpow P hB0 hε0 hS N) (by positivity)
      _ = (B / ε ^ 2) * (((N : ℝ) * (N : ℝ) ^ (2 * ε)) * (Real.exp (-u)) ^ N) := by ring
      _ ≤ (B / ε ^ 2) * (2 * u ^ (-(2 * ε)) * ((N : ℝ) * (Real.exp (-u / 2)) ^ N)) :=
          mul_le_mul_of_nonneg_left (nat_mul_rpow_exp_le N hu0 hε0 hε1) (by positivity)
  have h_tsum_le : ∑' N : ℕ, SFn (LFn P) N * (Real.exp (-u)) ^ N ≤
      (B / ε ^ 2) * (2 * u ^ (-(2 * ε)) * (16 / u ^ 2)) := by
    have h_maj : Summable (fun N : ℕ =>
        (B / ε ^ 2) * (2 * u ^ (-(2 * ε)) * ((N : ℝ) * (Real.exp (-u / 2)) ^ N))) :=
      (h_sum_r₂.mul_left (2 * u ^ (-(2 * ε)))).mul_left (B / ε ^ 2)
    calc ∑' N : ℕ, SFn (LFn P) N * (Real.exp (-u)) ^ N
      _ ≤ |∑' N : ℕ, SFn (LFn P) N * (Real.exp (-u)) ^ N| := le_abs_self _
      _ ≤ ∑' N : ℕ, ‖SFn (LFn P) N * (Real.exp (-u)) ^ N‖ :=
          norm_tsum_le_tsum_norm (summable_norm_SFn_exp P hB0 hS hu0)
      _ ≤ ∑' N : ℕ, (B / ε ^ 2) * (2 * u ^ (-(2 * ε)) * ((N : ℝ) * (Real.exp (-u / 2)) ^ N)) :=
          (summable_norm_SFn_exp P hB0 hS hu0).tsum_le_tsum h_term h_maj
      _ = (B / ε ^ 2) * (2 * u ^ (-(2 * ε)) * ∑' N : ℕ, (N : ℝ) * (Real.exp (-u / 2)) ^ N) := by
          rw [tsum_mul_left, tsum_mul_left]
      _ ≤ (B / ε ^ 2) * (2 * u ^ (-(2 * ε)) * (16 / u ^ 2)) := by
          gcongr
          exact tsum_nat_mul_exp_half_le hu0 hu1
  have hu_alg : u * u ^ (-(2 * ε)) / u ^ 2 = (u ^ (-(1 / 2 + ε))) ^ 2 := by
    calc u * u ^ (-(2 * ε)) / u ^ 2
      _ = u ^ (1 : ℝ) * u ^ (-(2 * ε)) / u ^ (2 : ℝ) := by
          rw [Real.rpow_one, Real.rpow_two]
      _ = u ^ ((1 : ℝ) + -(2 * ε) - 2) := by
          rw [← Real.rpow_add hu0, ← Real.rpow_sub hu0]
      _ = u ^ (-(1 / 2 + ε) * (2 : ℕ)) := by
          congr 1; push_cast; ring
      _ = (u ^ (-(1 / 2 + ε))) ^ 2 := by
          rw [Real.rpow_mul hu0.le, Real.rpow_natCast]
  have h_sq_le : (GFn P u) ^ 2 ≤ (C * u ^ (-(1 / 2 + ε))) ^ 2 := by
    have h_prod_nonneg : 0 ≤ (B / ε ^ 2) * (2 * u ^ (-(2 * ε)) * (16 / u ^ 2)) := by positivity
    calc (GFn P u) ^ 2
      _ = (1 - Real.exp (-u)) * ∑' N : ℕ, SFn (LFn P) N * (Real.exp (-u)) ^ N :=
          sq_GFn_eq P hz hB0 hS hu0
      _ ≤ (1 - Real.exp (-u)) * ((B / ε ^ 2) * (2 * u ^ (-(2 * ε)) * (16 / u ^ 2))) :=
          mul_le_mul_of_nonneg_left h_tsum_le h_one_sub_nonneg
      _ ≤ u * ((B / ε ^ 2) * (2 * u ^ (-(2 * ε)) * (16 / u ^ 2))) :=
          mul_le_mul_of_nonneg_right h_one_sub_le h_prod_nonneg
      _ = (32 * B / ε ^ 2) * (u * u ^ (-(2 * ε)) / u ^ 2) := by ring
      _ = (32 * B / ε ^ 2) * (u ^ (-(1 / 2 + ε))) ^ 2 := by rw [hu_alg]
      _ = C ^ 2 * (u ^ (-(1 / 2 + ε))) ^ 2 := by
          dsimp only [C]
          rw [Real.sq_sqrt (by positivity)]
      _ = (C * u ^ (-(1 / 2 + ε))) ^ 2 := by ring
  exact abs_le_of_sq_le_sq h_sq_le (by positivity)

end Part3Aux

private theorem part3_MFn_analyticOnNhd (P : ℕ → Bool)
    (hz : ∀ n : ℕ, |zFn P n| ≤ (n : ℝ) ^ 2 + 1)
    (B : ℝ) (hB0 : 0 < B)
    (hS : ∀ n : ℕ, 2 ≤ n → |SFn (LFn P) n| ≤ B * (n : ℝ) * (Real.log n) ^ 2) :
    AnalyticOnNhd ℂ (MFn P) {s : ℂ | 1 / 2 < s.re} := by
  rw [Part3Aux.MFn_eq_mellin P]
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_)
    (isOpen_lt continuous_const Complex.continuous_re)
  have hs' : 1 / 2 < s.re := hs
  let ε : ℝ := min ((s.re - 1 / 2) / 2) (1 / 8)
  have hε0 : 0 < ε := by
    dsimp only [ε]
    exact lt_min (by linarith) (by norm_num)
  have hε1 : ε < 1 / 4 := by
    dsimp only [ε]
    exact (min_le_right _ _).trans_lt (by norm_num)
  have hbs : 1 / 2 + ε < s.re := by
    have : ε ≤ (s.re - 1 / 2) / 2 := min_le_left _ _
    linarith
  have hfc : MeasureTheory.LocallyIntegrableOn
      (fun u : ℝ => ((Part3Aux.GFn P u : ℝ) : ℂ)) (Set.Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn (Part3Aux.continuousOn_GFn P hz)).locallyIntegrableOn
      measurableSet_Ioi
  exact (mellin_differentiableAt_of_isBigO_rpow_exp (by norm_num : (0 : ℝ) < 1 / 2)
    hfc (Part3Aux.GFn_isBigO_atTop P hz)
    (Part3Aux.GFn_isBigO_zero P hz hB0 hS hε0 hε1) hbs).differentiableWithinAt

private theorem part3_MFn_real_eq_Gamma_mul_LSeries (P : ℕ → Bool)
    (hz : ∀ n : ℕ, |zFn P n| ≤ (n : ℝ) ^ 2 + 1)
    (σ : ℝ) (hσ : 3 < σ) :
    MFn P (σ : ℂ) = Complex.Gamma (σ : ℂ) * LSeries (zCFn P) (σ : ℂ) := by
  rw [congr_fun (Part3Aux.MFn_eq_mellin P) (σ : ℂ)]
  have hp : ∀ n : ℕ, zCFn P n = 0 ∨ 0 < (n : ℝ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · exact Or.inl (by simp [zCFn, zFn])
    · exact Or.inr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  have hs_re : 0 < (σ : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith
  have hF : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasSum (fun n : ℕ => zCFn P n * (Real.exp (-(n : ℝ) * u) : ℂ))
        ((Part3Aux.GFn P u : ℝ) : ℂ) := by
    intro u hu
    have h_real : HasSum (fun n : ℕ => zFn P n * Real.exp (-(n : ℝ) * u)) (Part3Aux.GFn P u) :=
      (Part3Aux.summable_norm_zFn_exp P hz hu).of_norm.hasSum
    simpa [zCFn, Complex.ofReal_mul] using Complex.hasSum_ofReal.mpr h_real
  have h_sum : Summable (fun n : ℕ => ‖zCFn P n‖ / (n : ℝ) ^ (σ : ℂ).re) := by
    rw [Complex.ofReal_re]
    have hp_ser : Summable (fun n : ℕ => 2 * (n : ℝ) ^ (2 - σ)) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left 2
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hp_ser
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [zCFn, Part3Aux.zFn_zero, Complex.ofReal_zero, norm_zero, zero_div, Nat.cast_zero]
      rw [Real.zero_rpow (by linarith), mul_zero]
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      have hz' : ‖zCFn P n‖ ≤ 2 * (n : ℝ) ^ 2 := by
        rw [zCFn, Complex.norm_real, Real.norm_eq_abs]
        have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        linarith [hz n]
      calc ‖zCFn P n‖ / (n : ℝ) ^ σ
        _ ≤ (2 * (n : ℝ) ^ 2) / (n : ℝ) ^ σ := by gcongr
        _ = 2 * ((n : ℝ) ^ (2 : ℝ) / (n : ℝ) ^ σ) := by
            rw [Real.rpow_two]
            ring
        _ = 2 * (n : ℝ) ^ (2 - σ) := by
            rw [← Real.rpow_sub hn0]
  have h_mellin := hasSum_mellin hp hs_re hF h_sum
  have hs_ne : (σ : ℂ) ≠ 0 := by
    intro h0
    have : (σ : ℂ).re = 0 := by rw [h0, Complex.zero_re]
    linarith
  have h_eq : (fun n : ℕ => Complex.Gamma (σ : ℂ) * zCFn P n / ((n : ℝ) : ℂ) ^ (σ : ℂ)) =
      (fun n : ℕ => Complex.Gamma (σ : ℂ) * LSeries.term (zCFn P) (σ : ℂ) n) := by
    ext n
    rw [LSeries.term_of_ne_zero' hs_ne, Complex.ofReal_natCast, mul_div_assoc]
  rw [h_eq] at h_mellin
  rw [← h_mellin.tsum_eq, tsum_mul_left]
  rfl

-- Section from Part4Identity
private lemma convex_combo_gt {a b x y r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : r < x) (hy : r < y) :
    r < a * x + b * y := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    linarith
  · have h1 : a * r < a * x := mul_lt_mul_of_pos_left hx ha_pos
    have h2 : b * r ≤ b * y := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : a * r + b * r = r := by
      calc
        a * r + b * r = (a + b) * r := by ring
        _ = 1 * r := by rw [hab]
        _ = r := one_mul r
    linarith

private lemma convex_combo_lt {a b x y r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : x < r) (hy : y < r) :
    a * x + b * y < r := by
  have h := convex_combo_gt ha hb hab (neg_lt_neg hx) (neg_lt_neg hy)
  linarith

private lemma isPreconnected_halfPlane :
    IsPreconnected ({s : ℂ | 1 / 2 < s.re} : Set ℂ) := by
  refine Convex.isPreconnected ?_
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.smul_re, smul_eq_mul] at hx hy ⊢
  exact convex_combo_gt ha hb hab hx hy

private lemma isPreconnected_puncturedHalfPlane :
    IsPreconnected ({s : ℂ | 1 / 2 < s.re ∧ s ≠ 1} : Set ℂ) := by
  let V_rt : Set ℂ := {s : ℂ | 1 < s.re}
  let V_up : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im}
  let V_dn : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ s.im < 0}
  let V_lt : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ s.re < 1}
  have hc_rt : IsPreconnected V_rt := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    simp only [V_rt, Set.mem_ofPred_eq, Complex.add_re, Complex.smul_re, smul_eq_mul] at hx hy ⊢
    exact convex_combo_gt ha hb hab hx hy
  have hc_up : IsPreconnected V_up := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    simp only [V_up, Set.mem_ofPred_eq, Complex.add_re, Complex.smul_re,
      Complex.add_im, Complex.smul_im, smul_eq_mul] at hx hy ⊢
    exact ⟨convex_combo_gt ha hb hab hx.1 hy.1, convex_combo_gt ha hb hab hx.2 hy.2⟩
  have hc_dn : IsPreconnected V_dn := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    simp only [V_dn, Set.mem_ofPred_eq, Complex.add_re, Complex.smul_re,
      Complex.add_im, Complex.smul_im, smul_eq_mul] at hx hy ⊢
    exact ⟨convex_combo_gt ha hb hab hx.1 hy.1, convex_combo_lt ha hb hab hx.2 hy.2⟩
  have hc_lt : IsPreconnected V_lt := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    simp only [V_lt, Set.mem_ofPred_eq, Complex.add_re, Complex.smul_re, smul_eq_mul] at hx hy ⊢
    exact ⟨convex_combo_gt ha hb hab hx.1 hy.1, convex_combo_lt ha hb hab hx.2 hy.2⟩
  have h1 : IsPreconnected (V_rt ∪ V_up) := by
    refine IsPreconnected.union ((2 : ℂ) + Complex.I) ?_ ?_ hc_rt hc_up
    · simp only [V_rt, Set.mem_ofPred_eq, Complex.add_re, Complex.re_ofNat, Complex.I_re]
      norm_num
    · simp only [V_up, Set.mem_ofPred_eq, Complex.add_re, Complex.re_ofNat, Complex.I_re,
        Complex.add_im, Complex.im_ofNat, Complex.I_im]
      norm_num
  have h2 : IsPreconnected ((V_rt ∪ V_up) ∪ V_dn) := by
    refine IsPreconnected.union ((2 : ℂ) - Complex.I) ?_ ?_ h1 hc_dn
    · left
      simp only [V_rt, Set.mem_ofPred_eq, Complex.sub_re, Complex.re_ofNat, Complex.I_re]
      norm_num
    · simp only [V_dn, Set.mem_ofPred_eq, Complex.sub_re, Complex.re_ofNat, Complex.I_re,
        Complex.sub_im, Complex.im_ofNat, Complex.I_im]
      norm_num
  have h3 : IsPreconnected (((V_rt ∪ V_up) ∪ V_dn) ∪ V_lt) := by
    refine IsPreconnected.union ((3 / 4 : ℂ) + Complex.I) ?_ ?_ h2 hc_lt
    · left
      right
      simp only [V_up, Set.mem_ofPred_eq, Complex.add_re, Complex.div_ofNat_re, Complex.re_ofNat,
        Complex.I_re, Complex.add_im, Complex.div_ofNat_im, Complex.im_ofNat, Complex.I_im]
      norm_num
    · simp only [V_lt, Set.mem_ofPred_eq, Complex.add_re, Complex.div_ofNat_re, Complex.re_ofNat,
        Complex.I_re]
      norm_num
  have h_eq : (((V_rt ∪ V_up) ∪ V_dn) ∪ V_lt) = {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1} := by
    ext s
    simp only [Set.mem_union, V_rt, V_up, V_dn, V_lt, Set.mem_ofPred_eq]
    constructor
    · rintro (((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · refine ⟨by linarith, fun hs => ?_⟩
        rw [hs, Complex.one_re] at h
        linarith
      · refine ⟨h1, fun hs => ?_⟩
        rw [hs, Complex.one_im] at h2
        linarith
      · refine ⟨h1, fun hs => ?_⟩
        rw [hs, Complex.one_im] at h2
        linarith
      · refine ⟨h1, fun hs => ?_⟩
        rw [hs, Complex.one_re] at h2
        linarith
    · rintro ⟨hs_re, hs_ne⟩
      rcases lt_trichotomy s.re 1 with hlt | heq | hgt
      · exact Or.inr ⟨hs_re, hlt⟩
      · have him : s.im ≠ 0 := by
          intro him0
          apply hs_ne
          apply Complex.ext
          · simpa using heq
          · simpa using him0
        rcases lt_or_gt_of_ne him with him_lt | him_gt
        · exact Or.inl (Or.inr ⟨hs_re, him_lt⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hs_re, him_gt⟩))
      · exact Or.inl (Or.inl (Or.inl hgt))
  rwa [← h_eq]

private lemma gamma_differentiableAt_of_half_lt_re {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ Complex.Gamma s := by
  refine Complex.differentiableAt_Gamma s (fun m hm => ?_)
  have hre := congrArg Complex.re hm
  simp only [Complex.neg_re, Complex.natCast_re] at hre
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

private theorem part4_no_zeros (F M : ℂ → ℂ)
    (hF1 : F 1 = 1)
    (hF_anal : AnalyticOnNhd ℂ F {s : ℂ | 1 / 2 < s.re})
    (hM_anal : AnalyticOnNhd ℂ M {s : ℂ | 1 / 2 < s.re})
    (h_real : ∀ σ : ℝ, 3 < σ →
      ((σ : ℂ) - 1) * F (σ : ℂ) * M (σ : ℂ) =
        Complex.Gamma (σ : ℂ) *
          (-(((σ : ℂ) - 1) * deriv F (σ : ℂ)) +
            F (σ : ℂ) * (1 - ((σ : ℂ) - 1) * riemannZeta (σ : ℂ)))) :
    ∀ s : ℂ, 1 / 2 < s.re → F s ≠ 0 := by
  let U : Set ℂ := {s : ℂ | 1 / 2 < s.re}
  let V : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hV_open : IsOpen V := hU_open.inter isOpen_compl_singleton
  have hU_preconn : IsPreconnected U := isPreconnected_halfPlane
  have hV_preconn : IsPreconnected V := isPreconnected_puncturedHalfPlane
  let H₁ : ℂ → ℂ := fun s => (s - 1) * F s * M s
  let H₂ : ℂ → ℂ := fun s =>
    Complex.Gamma s * (-((s - 1) * deriv F s) + F s * (1 - (s - 1) * riemannZeta s))
  have hF_deriv_anal : AnalyticOnNhd ℂ (deriv F) U := hF_anal.deriv
  have hH1_diff : DifferentiableOn ℂ H₁ V := by
    intro s hs
    have hd1 : DifferentiableAt ℂ (fun z : ℂ => z - 1) s :=
      differentiableAt_id.sub (differentiableAt_const (1 : ℂ))
    have hdF : DifferentiableAt ℂ F s := (hF_anal s hs.1).differentiableAt
    have hdM : DifferentiableAt ℂ M s := (hM_anal s hs.1).differentiableAt
    exact ((hd1.mul hdF).mul hdM).differentiableWithinAt
  have hH2_diff : DifferentiableOn ℂ H₂ V := by
    intro s hs
    have hdG : DifferentiableAt ℂ Complex.Gamma s := gamma_differentiableAt_of_half_lt_re hs.1
    have hd1 : DifferentiableAt ℂ (fun z : ℂ => z - 1) s :=
      differentiableAt_id.sub (differentiableAt_const (1 : ℂ))
    have hdF : DifferentiableAt ℂ F s := (hF_anal s hs.1).differentiableAt
    have hdF' : DifferentiableAt ℂ (deriv F) s := (hF_deriv_anal s hs.1).differentiableAt
    have hdZ : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs.2
    have hd_term1 : DifferentiableAt ℂ (fun z : ℂ => -((z - 1) * deriv F z)) s :=
      (hd1.mul hdF').neg
    have hd_term2 : DifferentiableAt ℂ (fun z : ℂ => F z * (1 - (z - 1) * riemannZeta z)) s :=
      hdF.mul ((differentiableAt_const (1 : ℂ)).sub (hd1.mul hdZ))
    exact (hdG.mul (hd_term1.add hd_term2)).differentiableWithinAt
  have hH1_anal : AnalyticOnNhd ℂ H₁ V := hH1_diff.analyticOnNhd hV_open
  have hH2_anal : AnalyticOnNhd ℂ H₂ V := hH2_diff.analyticOnNhd hV_open
  have h4_mem : (4 : ℂ) ∈ V := by
    refine ⟨?_, ?_⟩
    · simp only [Complex.re_ofNat]
      norm_num
    · norm_num
  have h_freq : ∃ᶠ z in nhdsWithin (4 : ℂ) {(4 : ℂ)}ᶜ, H₁ z = H₂ z := by
    by_contra h_not
    rw [Filter.not_frequently, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_not
    obtain ⟨ε, hε_pos, hε⟩ := h_not
    set σ : ℝ := 4 + ε / 2 with hσ_def
    have h_dist : dist (σ : ℂ) (4 : ℂ) < ε := by
      have h4 : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
      rw [h4, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hsub : σ - 4 = ε / 2 := by linarith
      rw [hsub, abs_of_pos (by linarith)]
      linarith
    have h_ne : (σ : ℂ) ∈ ({(4 : ℂ)}ᶜ : Set ℂ) := by
      intro h_eq
      have h_re := congrArg Complex.re h_eq
      simp only [Complex.ofReal_re, Complex.re_ofNat] at h_re
      linarith
    exact hε h_dist h_ne (h_real σ (by linarith))
  have hH_eq : ∀ z ∈ V, H₁ z = H₂ z :=
    hH1_anal.eqOn_of_preconnected_of_frequently_eq hH2_anal hV_preconn h4_mem h_freq
  intro s₀ hs0 hFs0
  have hs0_ne_1 : s₀ ≠ 1 := by
    intro h
    rw [h, hF1] at hFs0
    exact one_ne_zero hFs0
  have hs0_V : s₀ ∈ V := ⟨hs0, hs0_ne_1⟩
  have h1_U : (1 : ℂ) ∈ U := by
    simp only [U, Set.mem_ofPred_eq, Complex.one_re]
    norm_num
  have h_ord1_zero : analyticOrderAt F 1 = 0 :=
    ((hF_anal 1 h1_U).analyticOrderAt_eq_zero).mpr (by rw [hF1]; exact one_ne_zero)
  have h_ord1_ne_top : analyticOrderAt F 1 ≠ ⊤ := by
    rw [h_ord1_zero]
    exact ENat.zero_ne_top
  have h_ord_ne_top : analyticOrderAt F s₀ ≠ ⊤ :=
    hF_anal.analyticOrderAt_ne_top_of_isPreconnected hU_preconn h1_U hs0 h_ord1_ne_top
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h_ord_ne_top
  obtain ⟨g, hg_anal, hg_ne, hFg⟩ := (hF_anal s₀ hs0).analyticOrderAt_eq_natCast.mp hm.symm
  have hm_ne_zero : m ≠ 0 := by
    intro hm0
    have h0 : analyticOrderAt F s₀ = 0 := by
      rw [← hm, hm0]
      rfl
    exact (((hF_anal s₀ hs0).analyticOrderAt_eq_zero).mp h0) hFs0
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne_zero
  have hFg_mul : F =ᶠ[nhds s₀] fun z => (z - s₀) ^ (k + 1) * g z := by
    filter_upwards [hFg] with z hz
    simpa only [smul_eq_mul] using hz
  have hFg_deriv : deriv F =ᶠ[nhds s₀] deriv (fun z => (z - s₀) ^ (k + 1) * g z) :=
    hFg_mul.deriv
  let L₁ : ℂ → ℂ := fun z => (z - 1) * ((z - s₀) * g z) * M z
  let L₂ : ℂ → ℂ := fun z =>
    Complex.Gamma z *
      (-((z - 1) * (((k + 1 : ℕ) : ℂ) * g z + (z - s₀) * deriv g z)) +
        (z - s₀) * g z * (1 - (z - 1) * riemannZeta z))
  have h_nhds_V : V ∈ nhds s₀ := hV_open.mem_nhds hs0_V
  have hL_ev_nhds : ∀ᶠ z in nhds s₀, z ≠ s₀ → L₁ z = L₂ z := by
    filter_upwards [h_nhds_V, hFg_mul, hFg_deriv, hg_anal.eventually_analyticAt] with
      z hzV hFz hF'z hgz hz_ne
    have h_deriv_formula :
        deriv (fun w : ℂ => (w - s₀) ^ (k + 1) * g w) z =
          (((k + 1 : ℕ) : ℂ) * (z - s₀) ^ k * 1) * g z + (z - s₀) ^ (k + 1) * deriv g z := by
      have hd_pow : HasDerivAt (fun w : ℂ => (w - s₀) ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (z - s₀) ^ k * 1) z :=
        ((hasDerivAt_id z).sub_const s₀).fun_pow (k + 1)
      exact (hd_pow.fun_mul hgz.differentiableAt.hasDerivAt).deriv
    have hF'z_eval :
        deriv F z =
          (((k + 1 : ℕ) : ℂ) * (z - s₀) ^ k * 1) * g z + (z - s₀) ^ (k + 1) * deriv g z :=
      hF'z.trans h_deriv_formula
    have h_fac : (z - s₀) ^ k * L₁ z = (z - s₀) ^ k * L₂ z := by
      calc
        (z - s₀) ^ k * L₁ z = H₁ z := by
          simp only [H₁, L₁, hFz, pow_succ]
          ring
        _ = H₂ z := hH_eq z hzV
        _ = (z - s₀) ^ k * L₂ z := by
          simp only [H₂, L₂, hFz, hF'z_eval, pow_succ]
          ring
    exact mul_left_cancel₀ (pow_ne_zero k (sub_ne_zero.mpr hz_ne)) h_fac
  have hL_eq : L₁ =ᶠ[nhdsWithin s₀ {s₀}ᶜ] L₂ :=
    eventually_nhdsWithin_iff.mpr hL_ev_nhds
  have hL1_cont : ContinuousAt L₁ s₀ := by
    have hc1 : ContinuousAt (fun z : ℂ => z - 1) s₀ :=
      continuousAt_id.sub continuousAt_const
    have hc0 : ContinuousAt (fun z : ℂ => z - s₀) s₀ :=
      continuousAt_id.sub continuousAt_const
    exact (hc1.mul (hc0.mul hg_anal.continuousAt)).mul (hM_anal s₀ hs0).continuousAt
  have hL2_cont : ContinuousAt L₂ s₀ := by
    have hcG : ContinuousAt Complex.Gamma s₀ :=
      (gamma_differentiableAt_of_half_lt_re hs0).continuousAt
    have hc1 : ContinuousAt (fun z : ℂ => z - 1) s₀ :=
      continuousAt_id.sub continuousAt_const
    have hc0 : ContinuousAt (fun z : ℂ => z - s₀) s₀ :=
      continuousAt_id.sub continuousAt_const
    have hcg : ContinuousAt g s₀ := hg_anal.continuousAt
    have hcg' : ContinuousAt (deriv g) s₀ := hg_anal.deriv.continuousAt
    have hcZ : ContinuousAt riemannZeta s₀ := (differentiableAt_riemannZeta hs0_ne_1).continuousAt
    have hc_inner1 :
        ContinuousAt
          (fun z : ℂ => -((z - 1) * (((k + 1 : ℕ) : ℂ) * g z + (z - s₀) * deriv g z))) s₀ :=
      (hc1.mul ((continuousAt_const.mul hcg).add (hc0.mul hcg'))).neg
    have hc_inner2 :
        ContinuousAt (fun z : ℂ => (z - s₀) * g z * (1 - (z - 1) * riemannZeta z)) s₀ :=
      (hc0.mul hcg).mul (continuousAt_const.sub (hc1.mul hcZ))
    exact hcG.mul (hc_inner1.add hc_inner2)
  have hL_s0 : L₁ s₀ = L₂ s₀ :=
    ((hL1_cont.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hL2_cont).mp hL_eq).self_of_nhds
  have h_prod_zero : Complex.Gamma s₀ * (s₀ - 1) * ((k + 1 : ℕ) : ℂ) * g s₀ = 0 := by
    have h1 : L₁ s₀ = 0 := by
      simp only [L₁, sub_self, zero_mul, mul_zero]
    have h2 : L₂ s₀ = -(Complex.Gamma s₀ * (s₀ - 1) * ((k + 1 : ℕ) : ℂ) * g s₀) := by
      simp only [L₂, sub_self, zero_mul]
      ring
    rw [h1, h2] at hL_s0
    exact neg_eq_zero.mp hL_s0.symm
  have hGamma_ne : Complex.Gamma s₀ ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have h_prod_ne : Complex.Gamma s₀ * (s₀ - 1) * ((k + 1 : ℕ) : ℂ) * g s₀ ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero hGamma_ne (sub_ne_zero.mpr hs0_ne_1))
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))
      hg_ne
  exact h_prod_ne h_prod_zero

theorem Conjectures.TriangleLogSaving.Is1 :
let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
let L : (ℕ → Bool) → ℕ → ℝ := fun P n =>
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
let S : (ℕ → ℝ) → ℕ → ℝ := fun f N =>
  ∑ a ∈ Finset.Icc 1 N, (f a-1) * ∑ b ∈ Finset.Icc 1 (N-a), (f b-1)
let f : (ℕ → Bool) → ℂ → ℝ → ℂ := fun P s x => ((A P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)
let F : (ℕ → Bool) → ℕ → ℂ → ℂ := fun P M s => s+s*(s-1)*
  ∫ x in Set.Ici (1:ℝ), if M = 0 ∨ x ≤ (M:ℝ) then f P s x else 0
∀ (P : ℕ → Bool) (θ C : ℝ), 0 ≤ θ → θ < 1/4 → 0 < C →
 (∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ C*x^θ) →
 (∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
   |S (L P) n| ≤ B*(n:ℝ)*(Real.log n)^2) →
 ∀ s : ℂ, 1/2 < s.re → F P 0 s ≠ 0 := by
  intro d A L S f F P θ C hθ0 hθ14 hC hA hB s hs
  rcases hB with ⟨B, hB0, hS⟩
  have hθ1 : θ ≤ 1 := by linarith
  have hd : ∀ n : ℕ, (dFn P n : ℝ) ≤ (1 + 2 * C) * (n : ℝ) :=
    part1_dFn_le P θ C hθ0 hθ1 hC hA
  have hz : ∀ n : ℕ, |zFn P n| ≤ (n : ℝ) ^ 2 + 1 :=
    part1_zFn_abs_le P
  have hconv : LSeries.convolution (dCFn P) (LCFn P) = LSeries.logMul (dCFn P) :=
    part1_convolution_eq_logMul P
  have hF1 : FFn P 0 1 = 1 := part2_FFn_one P
  have hF_anal : AnalyticOnNhd ℂ (FFn P 0) {z : ℂ | 1 / 2 < z.re} :=
    part2_FFn_analyticOnNhd P θ C hθ0 hθ14 hC hA
  have hM_anal : AnalyticOnNhd ℂ (MFn P) {z : ℂ | 1 / 2 < z.re} :=
    part3_MFn_analyticOnNhd P hz B hB0 hS
  have h_real : ∀ σ : ℝ, 3 < σ →
      ((σ : ℂ) - 1) * FFn P 0 (σ : ℂ) * MFn P (σ : ℂ) =
        Complex.Gamma (σ : ℂ) *
          (-(((σ : ℂ) - 1) * deriv (FFn P 0) (σ : ℂ)) +
            FFn P 0 (σ : ℂ) * (1 - ((σ : ℂ) - 1) * riemannZeta (σ : ℂ))) := by
    intro σ hσ
    have hid := part2_real_dirichlet_id P θ C hθ0 hθ14 hC hA hd hconv hz σ hσ
    have hM := part3_MFn_real_eq_Gamma_mul_LSeries P hz σ hσ
    rw [hid, hM]
    ring
  exact part4_no_zeros (FFn P 0) (MFn P) hF1 hF_anal hM_anal h_real s hs
