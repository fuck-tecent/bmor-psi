import Mathlib
import Main
import Conjectures.Goldbach.VinogradovPolylogMinorSaving
import Conjectures.Goldbach.GrhWindowsWindow
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.CombL2
import Conjectures.Goldbach.KcDeviationProgressionExistence.A

/-!
Skeleton for KcDeviationProgressionExistence (K-C Prop 3AB(iii)); GRH is a theorem here
(LFunction_eq_zero_re from Main, which is SingleN2sSelberg.GRHProp).

Route (two-scale circle method, d = 1 with a polylog rate, then a trivial reduction to progressions).
M = floor N, H = floor (N ^ theta), X = 3 (M + 1), Q = Qpar Bv H = (Nat.log 2 (H + 2)) ^ Bv polylog.
SH = short prime sum of length H, P = tent-weighted von Mangoldt sum of length X (library).
The n-th Fourier coefficient of SH * P (resp. conj SH * P) is rhoM n (resp. rhoP n), a tent-weighted
version of Rm n (resp. Rp n) up to prime powers. The model Fmod lives on the major arcs of level Q
around a/q with radius Q/(qH) and equals (mu q / phi q)^2 TH(+-beta) vSum(beta) there; its n-th
coefficient is sQ Q n * J n up to 2 Q H^2 / X, with sQ the truncated singular series and J >= H/3.
Bessel: sum over n of |rho n - coeff Fmod n|^2 <= int |G - Fmod|^2, which is small by
Vinogradov (minor arcs, short sum), GRH for the short sum on major arcs (Abel summation from
GrhWindowsWindow) and the comb L2 bound (CombL2) for P on major arcs.
-/

open scoped BigOperators

namespace KcPE

-- @@ primepow

lemma primepow_wP_nonneg (k : ℕ) : 0 ≤ wP k := by
  unfold wP; split_ifs
  · exact Real.log_natCast_nonneg k
  · exact le_rfl

lemma primepow_wP_le (k : ℕ) : wP k ≤ ArithmeticFunction.vonMangoldt k := by
  unfold wP; split_ifs with h
  · rw [ArithmeticFunction.vonMangoldt_apply_prime h]
  · exact ArithmeticFunction.vonMangoldt_nonneg

lemma primepow_D_nonneg (k : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt k - wP k := by
  linarith [primepow_wP_le k]

lemma primepow_D_eq (m : ℕ) : ArithmeticFunction.vonMangoldt m - wP m =
    if 1 ≤ m ∧ ¬ Nat.Prime m then ArithmeticFunction.vonMangoldt m else 0 := by
  by_cases hp : Nat.Prime m
  · rw [if_neg (fun h => h.2 hp)]
    unfold wP; rw [if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self]
  · have hw : wP m = 0 := by unfold wP; rw [if_neg hp]
    rw [hw, sub_zero]
    by_cases h1 : 1 ≤ m
    · rw [if_pos ⟨h1, hp⟩]
    · rw [if_neg (fun h => h1 h.1)]
      have : m = 0 := by omega
      subst this; simp

lemma primepow_shift_sum (T : Finset ℕ) (f : ℕ → ℕ) (X : ℕ)
    (hinj : ∀ a ∈ T, ∀ b ∈ T, 1 ≤ f a → 1 ≤ f b → f a = f b → a = b)
    (hmap : ∀ a ∈ T, f a ≤ X) :
    ∑ n ∈ T, (ArithmeticFunction.vonMangoldt (f n) - wP (f n)) ≤
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n := by
  simp_rw [primepow_D_eq]
  rw [← Finset.sum_filter]
  have hI : Set.InjOn f ↑(T.filter (fun n => 1 ≤ f n ∧ ¬ Nat.Prime (f n))) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
    exact hinj a ha.1 b hb.1 ha.2.1 hb.2.1 hab
  rw [← Finset.sum_image (g := f) (f := fun m => ArithmeticFunction.vonMangoldt m) hI]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  intro m hm
  simp only [Finset.mem_image, Finset.mem_filter] at hm
  obtain ⟨a, ⟨haT, h1, hp⟩, rfl⟩ := hm
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨h1, hmap a haT⟩, hp⟩

lemma primepow_wsum (H : ℕ) : ∑ t ∈ Finset.Icc 1 H, wP t ≤ 6 * (H : ℝ) :=
  (Finset.sum_le_sum fun t _ => primepow_wP_le t).trans (SingleN2sMain.chebyshev_psi_le H)

lemma primepow_markov (T : Finset ℕ) (g : ℕ → ℝ) (a B : ℝ) (ha : 0 < a)
    (hg : ∀ n ∈ T, 0 ≤ g n) (hs : ∑ n ∈ T, g n ≤ B) :
    ((T.filter (fun n => a < g n)).card : ℝ) ≤ B / a := by
  rw [le_div_iff₀ ha]
  have h := Finset.card_nsmul_le_sum (T.filter (fun n => a < g n)) g a
    (fun x hx => le_of_lt (Finset.mem_filter.mp hx).2)
  rw [nsmul_eq_mul] at h
  refine h.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun x hx _ => hg x hx)).trans hs)

lemma primepow_sum_bound (T : Finset ℕ) (H X : ℕ) (f : ℕ → ℕ → ℕ)
    (hinj : ∀ t, ∀ a ∈ T, ∀ b ∈ T, 1 ≤ f a t → 1 ≤ f b t → f a t = f b t → a = b)
    (hmap : ∀ t ∈ Finset.Icc 1 H, ∀ a ∈ T, f a t ≤ X) :
    ∑ n ∈ T, ∑ t ∈ Finset.Icc 1 H, wP t * (ArithmeticFunction.vonMangoldt (f n t) - wP (f n t)) ≤
      (6 * (H : ℝ)) * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n),
        ArithmeticFunction.vonMangoldt n := by
  rw [Finset.sum_comm]
  have hS : 0 ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n),
      ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  calc ∑ t ∈ Finset.Icc 1 H, ∑ n ∈ T, wP t * (ArithmeticFunction.vonMangoldt (f n t) - wP (f n t))
      = ∑ t ∈ Finset.Icc 1 H, wP t * ∑ n ∈ T, (ArithmeticFunction.vonMangoldt (f n t) - wP (f n t)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ t ∈ Finset.Icc 1 H, wP t * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n),
          ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_le_sum fun t ht => ?_
        exact mul_le_mul_of_nonneg_left
          (primepow_shift_sum T (fun n => f n t) X (fun a ha b hb h1 h2 h => hinj t a ha b hb h1 h2 h)
            (fun a ha => hmap t ht a ha)) (primepow_wP_nonneg t)
    _ = (∑ t ∈ Finset.Icc 1 H, wP t) * ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n),
          ArithmeticFunction.vonMangoldt n := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (primepow_wsum H) hS

lemma primepow_pp_nonneg (H : ℕ) (f : ℕ → ℕ) :
    0 ≤ ∑ t ∈ Finset.Icc 1 H, wP t * (ArithmeticFunction.vonMangoldt (f t) - wP (f t)) :=
  Finset.sum_nonneg fun t _ => mul_nonneg (primepow_wP_nonneg t) (primepow_D_nonneg _)


/-- rho is at most the prime sum plus the prime-power part (tentW <= 1). -/
theorem rho_le (X H n : ℕ) :
    rhoM X H n ≤ Rm H n + ppM H n ∧ rhoP X H n ≤ Rp H n + ppP H n := by
  constructor
  · unfold rhoM Rm ppM
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (primepow_wP_nonneg t)
    have h1 := SingleN2sMain.tentW_le_one (((n - t : ℕ) : ℝ) / (X : ℝ))
    have h2 := @ArithmeticFunction.vonMangoldt_nonneg (n - t)
    nlinarith
  · unfold rhoP Rp ppP
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (primepow_wP_nonneg t)
    have h1 := SingleN2sMain.tentW_le_one (((n + t : ℕ) : ℝ) / (X : ℝ))
    have h2 := @ArithmeticFunction.vonMangoldt_nonneg (n + t)
    nlinarith

/-- Few n have a large prime-power part (Markov plus psi - theta << sqrt). -/
theorem pp_count : ∃ Cpp : ℝ, 0 < Cpp ∧ ∀ (ε : ℝ) (H M : ℕ), 0 < ε → 1 ≤ H →
    (((Finset.Icc (M + 1) (2 * M + 2)).filter
      (fun n => ε * (H : ℝ) < ppM H n ∨ ε * (H : ℝ) < ppP H n)).card : ℝ) ≤
      Cpp * Real.sqrt ((2 * M + 2 + H : ℕ) : ℝ) / ε := by
  obtain ⟨C, hC, hCb⟩ := SingleN2sMain.exists_prime_power_sum_le
  refine ⟨12 * C, by positivity, fun ε H M hε hH => ?_⟩
  set T := Finset.Icc (M + 1) (2 * M + 2) with hT
  set X := 2 * M + 2 + H with hX
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have ha : 0 < ε * (H : ℝ) := mul_pos hε hHpos
  have hSb := hCb X
  have hsM : ∑ n ∈ T, ppM H n ≤ (6 * (H : ℝ)) * (C * Real.sqrt (X : ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hSb (by positivity))
    exact primepow_sum_bound T H X (fun n t => n - t)
      (fun t a ha b hb h1 h2 h => by
        simp only [hT, Finset.mem_Icc] at ha hb; omega)
      (fun t ht a ha => by
        simp only [hT, Finset.mem_Icc] at ha ht; omega)
  have hsP : ∑ n ∈ T, ppP H n ≤ (6 * (H : ℝ)) * (C * Real.sqrt (X : ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hSb (by positivity))
    exact primepow_sum_bound T H X (fun n t => n + t)
      (fun t a ha b hb h1 h2 h => by
        simp only [hT, Finset.mem_Icc] at ha hb; omega)
      (fun t ht a ha => by
        simp only [hT, Finset.mem_Icc] at ha ht; omega)
  have cM := primepow_markov T (ppM H) _ _ ha
    (fun n _ => primepow_pp_nonneg H (fun t => n - t)) hsM
  have cP := primepow_markov T (ppP H) _ _ ha
    (fun n _ => primepow_pp_nonneg H (fun t => n + t)) hsP
  rw [Finset.filter_or]
  have hcu := Finset.card_union_le (T.filter (fun n => ε * (H : ℝ) < ppM H n))
    (T.filter (fun n => ε * (H : ℝ) < ppP H n))
  have hcu' : ((T.filter (fun n => ε * (H : ℝ) < ppM H n) ∪
      T.filter (fun n => ε * (H : ℝ) < ppP H n)).card : ℝ) ≤
      ((T.filter (fun n => ε * (H : ℝ) < ppM H n)).card : ℝ) +
      ((T.filter (fun n => ε * (H : ℝ) < ppP H n)).card : ℝ) := by exact_mod_cast hcu
  refine hcu'.trans ((add_le_add cM cP).trans (le_of_eq ?_))
  field_simp
  ring

-- @@ minor

theorem minor_SH_eq (H : ℕ) (t : ℝ) :
    SH H t = ∑ k ∈ Finset.range (H + 1), ((wP k : ℝ) : ℂ) * SingleN2sMain.e ((k : ℝ) * t) := by
  rw [Finset.sum_range_succ', SH]
  have h0 : wP 0 = 0 := by simp [wP]
  rw [h0]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  rw [show Finset.Icc 1 H = Finset.Ico 1 (H + 1) from rfl, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring_nf

/-- Minor arcs for the short sum (VinogradovPolylogMinorSaving repackaged). -/
theorem minor_bound (A : ℝ) (hA : 0 < A) : ∃ H0 : ℕ, ∀ H : ℕ, H0 ≤ H →
    ∀ t ∈ Set.Icc (0:ℝ) 1,
      (∀ x ∈ arcIdx (Qpar (2 * ⌈A⌉₊ + 16) H),
        arcRad (Qpar (2 * ⌈A⌉₊ + 16) H) H x.1 < |t - (x.2 : ℝ) / (x.1 : ℝ)|) →
      ‖SH H t‖ ≤ (H : ℝ) * (Real.log (H : ℝ)) ^ (-A) := by
  obtain ⟨N, hN⟩ := Conjectures.Goldbach.VinogradovPolylogMinorSaving A hA
  refine ⟨N, fun H hH t ht hmin => ?_⟩
  have key := hN H hH t ht (by
    rintro ⟨q, a, hq1, hqQ, haq, hcop, hle⟩
    have hqQ' : q ≤ Qpar (2 * ⌈A⌉₊ + 16) H := hqQ
    have hmem : (q, a) ∈ arcIdx (Qpar (2 * ⌈A⌉₊ + 16) H) := by
      simp only [arcIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_range]
      exact ⟨⟨⟨hq1, hqQ'⟩, by omega⟩, haq, hcop⟩
    have := hmin _ hmem
    simp only [arcRad, Qpar] at this
    linarith)
  rw [minor_SH_eq]
  exact key.2

-- @@ shortmajor

theorem shortmajor_range_Icc {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), f k = f 0 + ∑ k ∈ Finset.Icc 1 n, f k := by
  have h : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [h, Finset.sum_insert (by simp)]

theorem shortmajor_abel_id (f g : ℕ → ℂ) (H : ℕ) :
    ∑ k ∈ Finset.Icc 1 H, f k * g k = (∑ k ∈ Finset.Icc 1 H, f k) * g H -
      ∑ k ∈ Finset.range H, (∑ j ∈ Finset.Icc 1 k, f j) * (g (k + 1) - g k) := by
  induction H with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_range_succ, ih]
    ring

theorem shortmajor_abel (f g : ℕ → ℂ) (H : ℕ) (M δ : ℝ) (hg : ∀ k, ‖g k‖ ≤ 1)
    (hgd : ∀ k, ‖g (k + 1) - g k‖ ≤ δ) (hM : 0 ≤ M)
    (hA : ∀ u, 1 ≤ u → u ≤ H → ‖∑ k ∈ Finset.Icc 1 u, f k‖ ≤ M) :
    ‖∑ k ∈ Finset.Icc 1 H, f k * g k‖ ≤ M * (1 + (H : ℝ) * δ) := by
  rw [shortmajor_abel_id]
  have hA' : ∀ k, k ≤ H → ‖∑ j ∈ Finset.Icc 1 k, f j‖ ≤ M := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simpa using hM
    · exact hA k h0 hk
  have h1 : ‖(∑ k ∈ Finset.Icc 1 H, f k) * g H‖ ≤ M := by
    rw [norm_mul]
    calc _ ≤ M * 1 := mul_le_mul (hA' H le_rfl) (hg H) (norm_nonneg _) hM
      _ = M := mul_one M
  have h2 : ‖∑ k ∈ Finset.range H, (∑ j ∈ Finset.Icc 1 k, f j) * (g (k + 1) - g k)‖ ≤
      (H : ℝ) * (M * δ) := by
    calc _ ≤ ∑ k ∈ Finset.range H, ‖(∑ j ∈ Finset.Icc 1 k, f j) * (g (k + 1) - g k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range H, M * δ := by
          apply Finset.sum_le_sum
          intro k hk
          rw [norm_mul]
          exact mul_le_mul (hA' k (Finset.mem_range.mp hk).le) (hgd k) (norm_nonneg _) hM
      _ = (H : ℝ) * (M * δ) := by simp
  calc _ ≤ ‖(∑ k ∈ Finset.Icc 1 H, f k) * g H‖ +
        ‖∑ k ∈ Finset.range H, (∑ j ∈ Finset.Icc 1 k, f j) * (g (k + 1) - g k)‖ := norm_sub_le _ _
    _ ≤ M + (H : ℝ) * (M * δ) := add_le_add h1 h2
    _ = M * (1 + (H : ℝ) * δ) := by ring

theorem shortmajor_e_step (β : ℝ) (k : ℕ) :
    ‖SingleN2sMain.e (((k + 1 : ℕ) : ℝ) * β) - SingleN2sMain.e ((k : ℝ) * β)‖ ≤
      2 * Real.pi * |β| := by
  have h : SingleN2sMain.e (((k + 1 : ℕ) : ℝ) * β) - SingleN2sMain.e ((k : ℝ) * β) =
      -(SingleN2sMain.e ((k : ℝ) * β) * (1 - SingleN2sMain.e β)) := by
    rw [show (((k + 1 : ℕ) : ℝ) * β) = (k : ℝ) * β + β by push_cast; ring, SingleN2sMain.e_add]
    ring
  rw [h, norm_neg, norm_mul, SingleN2sMain.norm_e, one_mul, SingleN2sMain.norm_one_sub_e]
  have := Real.abs_sin_le_abs (x := Real.pi * β)
  rw [abs_mul, abs_of_pos Real.pi_pos] at this
  linarith

theorem shortmajor_e_mod (q a k : ℕ) (hq : 0 < q) :
    SingleN2sMain.e ((k : ℝ) * ((a : ℝ) / (q : ℝ))) =
      SingleN2sMain.e (((k % q : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 : (k : ℝ) = ((k % q : ℕ) : ℝ) + (q : ℝ) * ((k / q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div k q).symm
  have h2 : (k : ℝ) * ((a : ℝ) / (q : ℝ)) =
      ((k % q : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)) + (((k / q * a : ℕ) : ℤ) : ℝ) := by
    rw [show (((k / q * a : ℕ) : ℤ) : ℝ) = ((k / q : ℕ) : ℝ) * (a : ℝ) by
      rw [Int.cast_natCast, Nat.cast_mul], h1]
    field_simp
  rw [h2, SingleN2sMain.e_periodic]

theorem shortmajor_e_nat (n : ℕ) : SingleN2sMain.e (n : ℝ) = 1 := by
  have := SingleN2sMain.e_int (n : ℤ)
  simpa using this

theorem shortmajor_ram (q a : ℕ) (hq : 1 ≤ q) (ha : Nat.Coprime a q) :
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      SingleN2sMain.e ((r : ℝ) * ((a : ℝ) / (q : ℝ))) =
      (((ArithmeticFunction.moebius q : ℤ) : ℝ) : ℂ) := by
  set G : ℕ → ℂ := fun r => if Nat.Coprime r q then SingleN2sMain.e ((r : ℝ) * ((a : ℝ) / (q : ℝ)))
    else 0 with hGdef
  rw [Finset.sum_filter]
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hR : SingleN2sMain.ramanujanSum q a = ∑ r ∈ Finset.Icc 1 q, G r := by
    unfold SingleN2sMain.ramanujanSum
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    simp only [hGdef]
    split_ifs
    · congr 1; push_cast; ring
    · rfl
  have hG0 : G 0 = G q := by
    simp only [hGdef, Nat.coprime_zero_left, Nat.coprime_self]
    split_ifs
    · rw [show ((q : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)) = (a : ℝ) by field_simp, shortmajor_e_nat]
      simp [SingleN2sMain.e_zero]
    · rfl
  have hsum : ∑ r ∈ Finset.range q, G r = ∑ r ∈ Finset.Icc 1 q, G r := by
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    rw [shortmajor_range_Icc, Finset.sum_Icc_succ_top (by omega), hG0]
    ring
  rw [hsum, ← hR, SingleN2sMain.ramanujanSum_eq_moebius_sum hq]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro d hd hd1
    rw [if_neg]
    intro hda
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have : d ∣ Nat.gcd a q := Nat.dvd_gcd hda hdq
    rw [ha] at this
    exact hd1 (Nat.dvd_one.mp this)
  · intro h1
    exact absurd (Nat.mem_divisors.mpr ⟨one_dvd q, by omega⟩) h1

theorem shortmajor_noncop (q u : ℕ) (hq : 1 ≤ q) :
    ∑ k ∈ (Finset.Icc 1 u).filter (fun k => ¬ Nat.Coprime k q), wP k ≤ Real.log (q : ℝ) := by
  have h1 : ∑ k ∈ (Finset.Icc 1 u).filter (fun k => ¬ Nat.Coprime k q), wP k =
      ∑ k ∈ ((Finset.Icc 1 u).filter (fun k => ¬ Nat.Coprime k q)).filter Nat.Prime,
        Real.log (k : ℝ) := by
    simp only [wP]; rw [← Finset.sum_filter]
  rw [h1]
  calc _ ≤ ∑ p ∈ q.primeFactors, Real.log (p : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          simp only [Finset.mem_filter] at hk
          rw [Nat.mem_primeFactors]
          refine ⟨hk.2, ?_, by omega⟩
          by_contra hdvd
          exact hk.1.2 ((Nat.Prime.coprime_iff_not_dvd hk.2).mpr hdvd)
        · intro k _ _
          exact Real.log_natCast_nonneg k
    _ = Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ ≤ Real.log (q : ℝ) := by
        apply Real.log_le_log
        · exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr
            (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero))
        · exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)

theorem shortmajor_lam_sub_nonneg (k : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt k - wP k := by
  unfold wP
  split_ifs with hp
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]; simp
  · simpa using ArithmeticFunction.vonMangoldt_nonneg

theorem shortmajor_pt_bound : ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ u : ℕ,
    ∑ k ∈ Finset.Icc 1 u, (ArithmeticFunction.vonMangoldt k - wP k) ≤ C1 * Real.sqrt (u : ℝ) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro u
  have hI : Finset.Ioc 0 u = Finset.Icc 1 u := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  have hpsi : Chebyshev.psi (u : ℝ) - Chebyshev.theta (u : ℝ) =
      ∑ k ∈ Finset.Icc 1 u, (ArithmeticFunction.vonMangoldt k - wP k) := by
    simp only [Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast, hI, Finset.sum_sub_distrib,
      Finset.sum_filter, wP]
  rw [← hpsi]
  calc _ ≤ C * Real.sqrt (u : ℝ) := hC u
    _ ≤ max C 0 * Real.sqrt (u : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)

theorem shortmajor_psi_small (q r v : ℕ) (hv : v ≤ 2) :
    0 ≤ ∑ k ∈ (Finset.range (v + 1)).filter (fun k => k % q = r % q),
        ArithmeticFunction.vonMangoldt k ∧
    ∑ k ∈ (Finset.range (v + 1)).filter (fun k => k % q = r % q),
        ArithmeticFunction.vonMangoldt k ≤ 3 := by
  constructor
  · exact Finset.sum_nonneg (fun k _ => ArithmeticFunction.vonMangoldt_nonneg)
  calc _ ≤ ∑ k ∈ Finset.range (v + 1), ArithmeticFunction.vonMangoldt k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun k _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ k ∈ Finset.range (v + 1), (k : ℝ) := by
        apply Finset.sum_le_sum
        intro k _
        exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg k))
    _ ≤ ∑ k ∈ Finset.range 3, (k : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
          (fun k _ _ => Nat.cast_nonneg k)
    _ = 3 := by simp [Finset.sum_range_succ]; norm_num

theorem shortmajor_psi_ap : ∃ C : ℝ, 0 < C ∧ ∀ q r u : ℕ, 1 ≤ q → Nat.Coprime r q → 1 ≤ u →
    |(∑ k ∈ (Finset.range (u + 1)).filter (fun k => k % q = r % q),
        ArithmeticFunction.vonMangoldt k) - (u : ℝ) / (Nat.totient q : ℝ)| ≤
      C * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 + 5 := by
  have hW := Conjectures.Goldbach.GrhWindowsWindow LFunction_eq_zero_re
  obtain ⟨C, hC, hG⟩ := hW
  refine ⟨C, hC, ?_⟩
  intro q r u hq hr hu
  have hphi : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hphi0 : (0 : ℝ) < (Nat.totient q : ℝ) := by linarith
  have hB : 0 ≤ C * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 := by positivity
  have hinv1 : (1 : ℝ) / (Nat.totient q : ℝ) ≤ 1 := by
    rw [div_le_one hphi0]; exact hphi
  rcases Nat.lt_or_ge u 2 with hu2 | hu2
  · obtain ⟨h0, h3⟩ := shortmajor_psi_small q r u (by omega)
    have hu1 : u = 1 := by omega
    have hnn : (0 : ℝ) ≤ (u : ℝ) / (Nat.totient q : ℝ) := by positivity
    have : (u : ℝ) / (Nat.totient q : ℝ) ≤ 1 := by rw [hu1, Nat.cast_one]; exact hinv1
    rw [abs_le]; constructor <;> linarith
  · have h := hG q r 2 u (by omega) hr le_rfl hu2
    obtain ⟨h0, h3⟩ := shortmajor_psi_small q r 2 le_rfl
    have h2 : (2 : ℝ) / (Nat.totient q : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hphi0]; linarith
    have h2' : (0 : ℝ) ≤ (2 : ℝ) / (Nat.totient q : ℝ) := by positivity
    have hsplit : (u : ℝ) / (Nat.totient q : ℝ) =
        ((u : ℝ) - ((2 : ℕ) : ℝ)) / (Nat.totient q : ℝ) + (2 : ℝ) / (Nat.totient q : ℝ) := by
      push_cast; ring
    rw [abs_le] at h ⊢
    rw [hsplit]
    constructor <;> linarith [h.1, h.2]

theorem shortmajor_cop_mod (k q : ℕ) : Nat.Coprime k q ↔ Nat.Coprime (k % q) q := by
  unfold Nat.Coprime; rw [Nat.gcd_comm k q, Nat.gcd_rec]

theorem shortmajor_split_res (q a u : ℕ) (hq : 1 ≤ q) :
    ∑ k ∈ (Finset.Icc 1 u).filter (fun k => Nat.Coprime k q),
      ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * SingleN2sMain.e ((k : ℝ) * ((a : ℝ) / (q : ℝ))) =
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      SingleN2sMain.e ((r : ℝ) * ((a : ℝ) / (q : ℝ))) *
        (((∑ k ∈ (Finset.range (u + 1)).filter (fun k => k % q = r % q),
          ArithmeticFunction.vonMangoldt k : ℝ)) : ℂ) := by
  set ε : ℕ → ℂ := fun k => SingleN2sMain.e ((k : ℝ) * ((a : ℝ) / (q : ℝ))) with hε
  set F : ℕ → ℂ := fun k => if Nat.Coprime k q then
    ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * ε k else 0 with hF
  have h1 : ∑ k ∈ (Finset.Icc 1 u).filter (fun k => Nat.Coprime k q),
      ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * ε k = ∑ k ∈ Finset.range (u + 1), F k := by
    rw [Finset.sum_filter, shortmajor_range_Icc]
    have : F 0 = 0 := by simp [hF]
    rw [this, zero_add]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := Finset.range (u + 1)) (t := Finset.range q)
    (g := fun k => k % q) (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k (by omega))),
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hr
  have hrq : r % q = r := Nat.mod_eq_of_lt (Finset.mem_range.mp hr)
  rw [hrq]
  have hk : ∀ k ∈ (Finset.range (u + 1)).filter (fun k => k % q = r),
      F k = if Nat.Coprime r q then ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * ε r else 0 := by
    intro k hk
    have hkr : k % q = r := (Finset.mem_filter.mp hk).2
    simp only [hF]
    have hiff : Nat.Coprime k q ↔ Nat.Coprime r q := by rw [shortmajor_cop_mod k q, hkr]
    by_cases hc : Nat.Coprime r q
    · rw [if_pos (hiff.mpr hc), if_pos hc]
      congr 1
      simp only [hε]
      rw [shortmajor_e_mod q a k (by omega), hkr]
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
  rw [Finset.sum_congr rfl hk]
  split_ifs
  · rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · simp

theorem shortmajor_decomp (q a u : ℕ) (hq : 1 ≤ q) (ha : Nat.Coprime a q) :
    ∑ k ∈ Finset.Icc 1 u, (((wP k : ℝ) : ℂ) * SingleN2sMain.e ((k : ℝ) * ((a : ℝ) / (q : ℝ))) -
      ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ)) =
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      SingleN2sMain.e ((r : ℝ) * ((a : ℝ) / (q : ℝ))) *
        (((∑ k ∈ (Finset.range (u + 1)).filter (fun k => k % q = r % q),
          ArithmeticFunction.vonMangoldt k) - (u : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) -
    ∑ k ∈ (Finset.Icc 1 u).filter (fun k => Nat.Coprime k q),
      ((ArithmeticFunction.vonMangoldt k - wP k : ℝ) : ℂ) *
        SingleN2sMain.e ((k : ℝ) * ((a : ℝ) / (q : ℝ))) +
    ∑ k ∈ (Finset.Icc 1 u).filter (fun k => ¬ Nat.Coprime k q),
      ((wP k : ℝ) : ℂ) * SingleN2sMain.e ((k : ℝ) * ((a : ℝ) / (q : ℝ))) := by
  set ε : ℕ → ℂ := fun k => SingleN2sMain.e ((k : ℝ) * ((a : ℝ) / (q : ℝ))) with hε
  have e1 : ∑ k ∈ Finset.Icc 1 u, (((wP k : ℝ) : ℂ) * ε k -
      ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ)) =
      ∑ k ∈ Finset.Icc 1 u, ((wP k : ℝ) : ℂ) * ε k -
        (u : ℂ) * ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) := by
    rw [Finset.sum_sub_distrib]; simp
  have e2 : ∑ k ∈ Finset.Icc 1 u, ((wP k : ℝ) : ℂ) * ε k =
      ∑ k ∈ (Finset.Icc 1 u).filter (fun k => Nat.Coprime k q), ((wP k : ℝ) : ℂ) * ε k +
      ∑ k ∈ (Finset.Icc 1 u).filter (fun k => ¬ Nat.Coprime k q), ((wP k : ℝ) : ℂ) * ε k :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have e3 : ∑ k ∈ (Finset.Icc 1 u).filter (fun k => Nat.Coprime k q), ((wP k : ℝ) : ℂ) * ε k =
      ∑ k ∈ (Finset.Icc 1 u).filter (fun k => Nat.Coprime k q),
        ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * ε k -
      ∑ k ∈ (Finset.Icc 1 u).filter (fun k => Nat.Coprime k q),
        ((ArithmeticFunction.vonMangoldt k - wP k : ℝ) : ℂ) * ε k := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    push_cast; ring
  have e4 := shortmajor_split_res q a u hq
  have e6 := shortmajor_ram q a hq ha
  have e5 : ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ε r *
        (((∑ k ∈ (Finset.range (u + 1)).filter (fun k => k % q = r % q),
          ArithmeticFunction.vonMangoldt k) - (u : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) =
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ε r *
        (((∑ k ∈ (Finset.range (u + 1)).filter (fun k => k % q = r % q),
          ArithmeticFunction.vonMangoldt k : ℝ)) : ℂ) -
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ε r) *
        (((u : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    push_cast; ring
  simp only [hε] at e4 e5 e6 ⊢
  rw [e1, e2, e3, e4, e5, e6]
  push_cast
  ring

theorem shortmajor_one_le_log (x : ℝ) (hx : 4 ≤ x) : 1 ≤ Real.log x := by
  have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at hlog2
  have hlog4 : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  exact hlog4.trans (Real.log_le_log (by norm_num) hx)

theorem shortmajor_norm3 (x y z : ℂ) : ‖x - y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)

theorem shortmajor_A_bound : ∃ K : ℝ, 0 < K ∧ ∀ q a u H : ℕ, 1 ≤ q → Nat.Coprime a q →
    1 ≤ u → u ≤ H → 2 ≤ H →
    ‖∑ k ∈ Finset.Icc 1 u, (((wP k : ℝ) : ℂ) * SingleN2sMain.e ((k : ℝ) * ((a : ℝ) / (q : ℝ))) -
      ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ))‖ ≤
      K * (q : ℝ) * Real.sqrt (H : ℝ) * (Real.log (2 * (q : ℝ) * (H : ℝ))) ^ 2 := by
  obtain ⟨C, hC, hpsi⟩ := shortmajor_psi_ap
  obtain ⟨C1, hC1, hpt⟩ := shortmajor_pt_bound
  refine ⟨C + 5 + C1 + 1, by linarith, ?_⟩
  intro q a u H hq ha hu huH hH
  rw [shortmajor_decomp q a u hq ha]
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have huHR : (u : ℝ) ≤ (H : ℝ) := by exact_mod_cast huH
  have hHR : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  set L := Real.log (2 * (q : ℝ) * (H : ℝ)) with hL
  set Lu := Real.log (2 * (q : ℝ) * (u : ℝ)) with hLu
  have hL1 : 1 ≤ L := shortmajor_one_le_log _ (by nlinarith)
  have hLu0 : 0 ≤ Lu := Real.log_nonneg (by nlinarith)
  have hLuL : Lu ≤ L := Real.log_le_log (by nlinarith) (by nlinarith)
  have hLsq : Lu ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hLu0 hLuL 2
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hsu : Real.sqrt (u : ℝ) ≤ Real.sqrt (H : ℝ) := Real.sqrt_le_sqrt huHR
  have hsH : 1 ≤ Real.sqrt (H : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hsu0 : 0 ≤ Real.sqrt (u : ℝ) := Real.sqrt_nonneg _
  -- the three pieces
  have hD1 : ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      SingleN2sMain.e ((r : ℝ) * ((a : ℝ) / (q : ℝ))) *
        (((∑ k ∈ (Finset.range (u + 1)).filter (fun k => k % q = r % q),
          ArithmeticFunction.vonMangoldt k) - (u : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ)‖ ≤
      (q : ℝ) * (C * Real.sqrt (u : ℝ) * Lu ^ 2 + 5) := by
    calc _ ≤ ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖SingleN2sMain.e ((r : ℝ) * ((a : ℝ) / (q : ℝ))) *
            (((∑ k ∈ (Finset.range (u + 1)).filter (fun k => k % q = r % q),
              ArithmeticFunction.vonMangoldt k) - (u : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          (C * Real.sqrt (u : ℝ) * Lu ^ 2 + 5) := by
          apply Finset.sum_le_sum
          intro r hr
          rw [norm_mul, SingleN2sMain.norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact hpsi q r u hq (Finset.mem_filter.mp hr).2 hu
      _ = (((Finset.range q).filter (fun r => Nat.Coprime r q)).card : ℝ) *
          (C * Real.sqrt (u : ℝ) * Lu ^ 2 + 5) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (C * Real.sqrt (u : ℝ) * Lu ^ 2 + 5) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := Finset.card_filter_le (Finset.range q) (fun r => Nat.Coprime r q)
          rw [Finset.card_range] at this
          exact_mod_cast this
  have hD2 : ‖∑ k ∈ (Finset.Icc 1 u).filter (fun k => Nat.Coprime k q),
      ((ArithmeticFunction.vonMangoldt k - wP k : ℝ) : ℂ) *
        SingleN2sMain.e ((k : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ≤ C1 * Real.sqrt (u : ℝ) := by
    calc _ ≤ ∑ k ∈ (Finset.Icc 1 u).filter (fun k => Nat.Coprime k q),
          ‖((ArithmeticFunction.vonMangoldt k - wP k : ℝ) : ℂ) *
            SingleN2sMain.e ((k : ℝ) * ((a : ℝ) / (q : ℝ)))‖ := norm_sum_le _ _
      _ = ∑ k ∈ (Finset.Icc 1 u).filter (fun k => Nat.Coprime k q),
          (ArithmeticFunction.vonMangoldt k - wP k) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [norm_mul, SingleN2sMain.norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (shortmajor_lam_sub_nonneg k)]
      _ ≤ ∑ k ∈ Finset.Icc 1 u, (ArithmeticFunction.vonMangoldt k - wP k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun k _ _ => shortmajor_lam_sub_nonneg k)
      _ ≤ C1 * Real.sqrt (u : ℝ) := hpt u
  have hD3 : ‖∑ k ∈ (Finset.Icc 1 u).filter (fun k => ¬ Nat.Coprime k q),
      ((wP k : ℝ) : ℂ) * SingleN2sMain.e ((k : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ≤ (q : ℝ) := by
    calc _ ≤ ∑ k ∈ (Finset.Icc 1 u).filter (fun k => ¬ Nat.Coprime k q),
          ‖((wP k : ℝ) : ℂ) * SingleN2sMain.e ((k : ℝ) * ((a : ℝ) / (q : ℝ)))‖ := norm_sum_le _ _
      _ = ∑ k ∈ (Finset.Icc 1 u).filter (fun k => ¬ Nat.Coprime k q), wP k := by
          apply Finset.sum_congr rfl
          intro k _
          have hw : 0 ≤ wP k := by
            unfold wP; split_ifs
            · exact Real.log_natCast_nonneg k
            · exact le_rfl
          rw [norm_mul, SingleN2sMain.norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hw]
      _ ≤ Real.log (q : ℝ) := shortmajor_noncop q u hq
      _ ≤ (q : ℝ) := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q by linarith)
          linarith
  refine (shortmajor_norm3 _ _ _).trans ?_
  refine le_trans (add_le_add (add_le_add hD1 hD2) hD3) ?_
  clear hD1 hD2 hD3 hpsi hpt
  set S := Real.sqrt (H : ℝ)
  have hP1 : (q : ℝ) * (C * Real.sqrt (u : ℝ) * Lu ^ 2) ≤ C * (q * S * L ^ 2) := by
    have : Real.sqrt (u : ℝ) * Lu ^ 2 ≤ S * L ^ 2 :=
      mul_le_mul hsu hLsq (by positivity) (by positivity)
    calc (q : ℝ) * (C * Real.sqrt (u : ℝ) * Lu ^ 2) = (C * q) * (Real.sqrt (u : ℝ) * Lu ^ 2) := by
          ring
      _ ≤ (C * q) * (S * L ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = C * (q * S * L ^ 2) := by ring
  have hqSL : (q : ℝ) ≤ q * S * L ^ 2 := by
    have : 1 ≤ S * L ^ 2 := by nlinarith
    nlinarith
  have hSL : Real.sqrt (u : ℝ) ≤ q * S * L ^ 2 := by
    have : S ≤ S * L ^ 2 := by nlinarith
    have : S * L ^ 2 ≤ q * (S * L ^ 2) := by nlinarith
    nlinarith
  have : C1 * Real.sqrt (u : ℝ) ≤ C1 * (q * S * L ^ 2) := mul_le_mul_of_nonneg_left hSL hC1
  have h5 : (q : ℝ) * 5 ≤ 5 * (q * S * L ^ 2) := by linarith
  have hexp : (C + 5 + C1 + 1) * (q : ℝ) * S * L ^ 2 =
      C * (q * S * L ^ 2) + 5 * (q * S * L ^ 2) + C1 * (q * S * L ^ 2) + q * S * L ^ 2 := by ring
  rw [hexp]
  have hq5 : (q : ℝ) * (C * Real.sqrt (u : ℝ) * Lu ^ 2 + 5) =
      (q : ℝ) * (C * Real.sqrt (u : ℝ) * Lu ^ 2) + (q : ℝ) * 5 := by ring
  linarith

/-- GRH major-arc approximation of the short sum (Abel summation from GrhWindowsWindow). -/
theorem major_short : ∃ C : ℝ, 0 < C ∧ ∀ (H q a : ℕ) (β : ℝ), 2 ≤ H → 1 ≤ q → Nat.Coprime a q →
    ‖SH H ((a : ℝ) / (q : ℝ) + β) -
        ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * TH H β‖ ≤
      C * (q : ℝ) * Real.sqrt (H : ℝ) * (Real.log (2 * (q : ℝ) * (H : ℝ))) ^ 2 * (1 + |β| * (H : ℝ)) := by
  obtain ⟨K, hK, hA⟩ := shortmajor_A_bound
  refine ⟨7 * K, by positivity, ?_⟩
  intro H q a β hH hq ha
  set c : ℂ := ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) with hc
  have hid : SH H ((a : ℝ) / (q : ℝ) + β) - c * TH H β =
      ∑ k ∈ Finset.Icc 1 H, (((wP k : ℝ) : ℂ) * SingleN2sMain.e ((k : ℝ) * ((a : ℝ) / (q : ℝ))) - c) *
        SingleN2sMain.e ((k : ℝ) * β) := by
    unfold SH TH
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_add, SingleN2sMain.e_add]
    ring
  rw [hid]
  set M : ℝ := K * (q : ℝ) * Real.sqrt (H : ℝ) * (Real.log (2 * (q : ℝ) * (H : ℝ))) ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  have hab := shortmajor_abel
    (fun k => ((wP k : ℝ) : ℂ) * SingleN2sMain.e ((k : ℝ) * ((a : ℝ) / (q : ℝ))) - c)
    (fun k => SingleN2sMain.e ((k : ℝ) * β)) H M (2 * Real.pi * |β|)
    (fun k => (SingleN2sMain.norm_e _).le) (fun k => shortmajor_e_step β k) hM0
    (fun u hu huH => hA q a u H hq ha hu huH hH)
  refine hab.trans ?_
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hHb : 0 ≤ |β| * (H : ℝ) := by positivity
  have h7 : 1 + (H : ℝ) * (2 * Real.pi * |β|) ≤ 7 * (1 + |β| * (H : ℝ)) := by
    have : (H : ℝ) * (2 * Real.pi * |β|) = 2 * Real.pi * (|β| * (H : ℝ)) := by ring
    rw [this]
    nlinarith
  calc M * (1 + (H : ℝ) * (2 * Real.pi * |β|)) ≤ M * (7 * (1 + |β| * (H : ℝ))) :=
        mul_le_mul_of_nonneg_left h7 hM0
    _ = _ := by rw [hM]; ring

-- @@ arcs

theorem arcs_mem {Q : ℕ} {x : ℕ × ℕ} (hx : x ∈ arcIdx Q) :
    1 ≤ x.1 ∧ x.1 ≤ Q ∧ x.2 ≤ x.1 ∧ Nat.Coprime x.2 x.1 := by
  simp only [arcIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_range] at hx
  exact ⟨hx.1.1.1, hx.1.1.2, hx.2.1, hx.2.2⟩

theorem arcs_continuous_SH (H : ℕ) : Continuous (SH H) := by
  unfold SH SingleN2sMain.e; fun_prop

theorem arcs_continuous_TH (H : ℕ) : Continuous (TH H) := by
  unfold TH SingleN2sMain.e; fun_prop

theorem arcs_continuous_Gfun (sgn : Bool) (X H : ℕ) : Continuous (Gfun sgn X H) := by
  cases sgn
  · exact (arcs_continuous_SH H).mul (SingleN2sMain.continuous_P X)
  · exact (Complex.continuous_conj.comp (arcs_continuous_SH H)).mul (SingleN2sMain.continuous_P X)

theorem arcs_continuous_arcModel (sgn : Bool) (X H q : ℕ) : Continuous (arcModel sgn X H q) := by
  cases sgn
  · exact (continuous_const.mul (arcs_continuous_TH H)).mul (SingleN2sMain.continuous_vSum X)
  · exact (continuous_const.mul ((arcs_continuous_TH H).comp continuous_neg)).mul
      (SingleN2sMain.continuous_vSum X)

theorem arcs_set_eq (c r : ℝ) : {s : ℝ | |s - c| ≤ r} = Set.Icc (c - r) (c + r) := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem arcs_ind_le (f : ℝ → ℝ) (hf : Continuous f) (hnn : ∀ s, 0 ≤ f s) (c r : ℝ) (hr : 0 ≤ r) :
    ∫ t in (0:ℝ)..1, (Set.Icc (c - r) (c + r)).indicator f t ≤ ∫ β in (-r)..r, f (c + β) := by
  rw [intervalIntegral.integral_comp_add_left f c, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by linarith : c + -r ≤ c + r),
    MeasureTheory.setIntegral_indicator measurableSet_Icc, ← sub_eq_add_neg,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  apply MeasureTheory.setIntegral_mono_set
  · exact hf.integrableOn_Icc
  · exact Filter.Eventually.of_forall hnn
  · exact Filter.Eventually.of_forall (fun s hs => hs.2)

/-- The major arcs are pairwise disjoint inside [0,1]. -/
theorem arcs_disjoint (Q H : ℕ) (hQ : 1 ≤ Q) (hH : 2 * Q ^ 2 < H) (x y : ℕ × ℕ)
    (hx : x ∈ arcIdx Q) (hy : y ∈ arcIdx Q) (hxy : x ≠ y) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ¬ (|t - (x.2 : ℝ) / (x.1 : ℝ)| ≤ arcRad Q H x.1 ∧ |t - (y.2 : ℝ) / (y.1 : ℝ)| ≤ arcRad Q H y.1) := by
  obtain ⟨hq1, hqQ, haq, hcop⟩ := arcs_mem hx
  obtain ⟨hq1', hqQ', haq', hcop'⟩ := arcs_mem hy
  rintro ⟨h1, h2⟩
  obtain ⟨q, a⟩ := x
  obtain ⟨q', a'⟩ := y
  simp only at hq1 hqQ haq hcop hq1' hqQ' haq' hcop' h1 h2
  have hHpos : (0:ℝ) < H := by
    have : 0 < H := by omega
    exact_mod_cast this
  have hqpos : (0:ℝ) < q := by exact_mod_cast hq1
  have hqpos' : (0:ℝ) < q' := by exact_mod_cast hq1'
  have hQq : (q:ℝ) ≤ Q := by exact_mod_cast hqQ
  have hQq' : (q':ℝ) ≤ Q := by exact_mod_cast hqQ'
  have hHQ : 2 * (Q:ℝ) ^ 2 < H := by exact_mod_cast hH
  have htri : |(a:ℝ) / q - a' / q'| ≤ arcRad Q H q + arcRad Q H q' := by
    calc |(a:ℝ) / q - a' / q'| ≤ |(a:ℝ) / q - t| + |t - a' / q'| := abs_sub_le _ _ _
      _ = |t - a / q| + |t - a' / q'| := by rw [abs_sub_comm ((a:ℝ) / q) t]
      _ ≤ _ := add_le_add h1 h2
  have hkey : |((a:ℝ) * q' - a' * q)| < 1 := by
    have heq : (a:ℝ) * q' - a' * q = ((a:ℝ) / q - a' / q') * (q * q') := by
      field_simp
    rw [heq, abs_mul, abs_of_pos (mul_pos hqpos hqpos')]
    unfold arcRad at htri
    calc |(a:ℝ) / q - a' / q'| * (q * q') ≤ ((Q:ℝ) / (q * H) + Q / (q' * H)) * (q * q') :=
          mul_le_mul_of_nonneg_right htri (by positivity)
      _ = Q * (q + q') / H := by field_simp; ring
      _ < 1 := by
          rw [div_lt_one hHpos]
          nlinarith
  have hint : (a:ℤ) * q' - a' * q = 0 := by
    have h3 : |((a:ℤ) * q' - a' * q)| < 1 := by
      have : ((|((a:ℤ) * q' - a' * q)| : ℤ) : ℝ) < 1 := by push_cast; exact hkey
      exact_mod_cast this
    rw [abs_lt] at h3
    omega
  have hnat : a * q' = a' * q := by
    have : ((a * q' : ℕ) : ℤ) = ((a' * q : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hd1 : q ∣ q' := by
    have : q ∣ a * q' := ⟨a', by rw [hnat]; ring⟩
    exact (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left this
  have hd2 : q' ∣ q := by
    have : q' ∣ a' * q := ⟨a, by rw [← hnat]; ring⟩
    exact (Nat.Coprime.symm hcop').dvd_of_dvd_mul_left this
  have hqq : q = q' := Nat.dvd_antisymm hd1 hd2
  subst hqq
  have haa : a = a' := Nat.eq_of_mul_eq_mul_right (by omega) hnat
  subst haa
  exact hxy rfl

/-- Splitting the L2 distance into the minor part and the individual arcs. -/
theorem arc_split (sgn : Bool) (X H Q : ℕ) (hQ : 1 ≤ Q) (hH : 2 * Q ^ 2 < H) (Bm : ℝ) (hBm : 0 ≤ Bm)
    (hminor : ∀ t ∈ Set.Icc (0:ℝ) 1,
      (∀ x ∈ arcIdx Q, arcRad Q H x.1 < |t - (x.2 : ℝ) / (x.1 : ℝ)|) → ‖SH H t‖ ≤ Bm) :
    ∫ t in (0:ℝ)..1, ‖Gfun sgn X H t - Fmod sgn X H Q t‖ ^ 2 ≤
      Bm ^ 2 * (∫ t in (0:ℝ)..1, ‖SingleN2sMain.P X t‖ ^ 2) +
      ∑ x ∈ arcIdx Q, ∫ β in (-arcRad Q H x.1)..(arcRad Q H x.1),
        ‖Gfun sgn X H ((x.2 : ℝ) / (x.1 : ℝ) + β) - arcModel sgn X H x.1 β‖ ^ 2 := by
  classical
  have hrad : ∀ x : ℕ × ℕ, 0 ≤ arcRad Q H x.1 := fun x => by unfold arcRad; positivity
  have hcG := arcs_continuous_Gfun sgn X H
  have hcf : ∀ x : ℕ × ℕ, Continuous (fun s : ℝ =>
      ‖Gfun sgn X H s - arcModel sgn X H x.1 (s - (x.2 : ℝ) / (x.1 : ℝ))‖ ^ 2) := fun x =>
    (hcG.sub ((arcs_continuous_arcModel sgn X H x.1).comp
      (continuous_id.sub continuous_const))).norm.pow 2
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ, S = fun t => Bm ^ 2 * ‖SingleN2sMain.P X t‖ ^ 2 +
      ∑ x ∈ arcIdx Q, Set.indicator
        (Set.Icc ((x.2 : ℝ) / (x.1 : ℝ) - arcRad Q H x.1) ((x.2 : ℝ) / (x.1 : ℝ) + arcRad Q H x.1))
        (fun s => ‖Gfun sgn X H s - arcModel sgn X H x.1 (s - (x.2 : ℝ) / (x.1 : ℝ))‖ ^ 2) t :=
    ⟨_, rfl⟩
  have hpt : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖Gfun sgn X H t - Fmod sgn X H Q t‖ ^ 2 ≤ S t := by
    intro t ht
    rw [hS]
    have hterm_nn : ∀ x ∈ arcIdx Q, 0 ≤ Set.indicator
        (Set.Icc ((x.2 : ℝ) / (x.1 : ℝ) - arcRad Q H x.1) ((x.2 : ℝ) / (x.1 : ℝ) + arcRad Q H x.1))
        (fun s => ‖Gfun sgn X H s - arcModel sgn X H x.1 (s - (x.2 : ℝ) / (x.1 : ℝ))‖ ^ 2) t :=
      fun x _ => Set.indicator_nonneg (fun _ _ => by positivity) _
    have hP0 : 0 ≤ Bm ^ 2 * ‖SingleN2sMain.P X t‖ ^ 2 := by positivity
    by_cases hin : ∃ x ∈ arcIdx Q, |t - (x.2 : ℝ) / (x.1 : ℝ)| ≤ arcRad Q H x.1
    · obtain ⟨x0, hx0, hx0t⟩ := hin
      have hF : Fmod sgn X H Q t = arcModel sgn X H x0.1 (t - (x0.2 : ℝ) / (x0.1 : ℝ)) := by
        unfold Fmod
        rw [Finset.sum_eq_single x0]
        · exact Set.indicator_of_mem hx0t _
        · intro y hy hyx
          apply Set.indicator_of_notMem
          intro hyt
          exact arcs_disjoint Q H hQ hH x0 y hx0 hy (Ne.symm hyx) t ht ⟨hx0t, hyt⟩
        · intro h; exact absurd hx0 h
      have hsingle := Finset.single_le_sum hterm_nn hx0
      have hmem : t ∈ Set.Icc ((x0.2 : ℝ) / (x0.1 : ℝ) - arcRad Q H x0.1)
          ((x0.2 : ℝ) / (x0.1 : ℝ) + arcRad Q H x0.1) := by
        rw [← arcs_set_eq]; exact hx0t
      rw [Set.indicator_of_mem hmem] at hsingle
      rw [hF]
      simp only at hsingle ⊢
      linarith
    · push Not at hin
      have hF : Fmod sgn X H Q t = 0 := by
        unfold Fmod
        apply Finset.sum_eq_zero
        intro x hx
        apply Set.indicator_of_notMem
        simp only [Set.mem_ofPred_eq, not_le]
        exact hin x hx
      have hsum := Finset.sum_nonneg hterm_nn
      have hSH := hminor t ht hin
      have hG : ‖Gfun sgn X H t‖ ≤ Bm * ‖SingleN2sMain.P X t‖ := by
        unfold Gfun
        rw [norm_mul]
        have hc : ‖(if sgn then starRingEnd ℂ (SH H t) else SH H t)‖ = ‖SH H t‖ := by
          cases sgn <;> simp
        rw [hc]
        exact mul_le_mul_of_nonneg_right hSH (norm_nonneg _)
      have hG2 : ‖Gfun sgn X H t‖ ^ 2 ≤ (Bm * ‖SingleN2sMain.P X t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hG 2
      rw [hF, sub_zero]
      simp only at hsum ⊢
      nlinarith
  have hRHS_nn : 0 ≤ Bm ^ 2 * (∫ t in (0:ℝ)..1, ‖SingleN2sMain.P X t‖ ^ 2) +
      ∑ x ∈ arcIdx Q, ∫ β in (-arcRad Q H x.1)..(arcRad Q H x.1),
        ‖Gfun sgn X H ((x.2 : ℝ) / (x.1 : ℝ) + β) - arcModel sgn X H x.1 β‖ ^ 2 := by
    apply add_nonneg
    · exact mul_nonneg (sq_nonneg _)
        (intervalIntegral.integral_nonneg zero_le_one (fun _ _ => by positivity))
    · exact Finset.sum_nonneg fun x _ =>
        intervalIntegral.integral_nonneg (by linarith [hrad x]) (fun _ _ => by positivity)
  by_cases hint : IntervalIntegrable (fun t => ‖Gfun sgn X H t - Fmod sgn X H Q t‖ ^ 2)
      MeasureTheory.volume 0 1
  swap
  · rw [intervalIntegral.integral_undef hint]; exact hRHS_nn
  have hInd : ∀ x ∈ arcIdx Q, IntervalIntegrable (fun t => Set.indicator
        (Set.Icc ((x.2 : ℝ) / (x.1 : ℝ) - arcRad Q H x.1) ((x.2 : ℝ) / (x.1 : ℝ) + arcRad Q H x.1))
        (fun s => ‖Gfun sgn X H s - arcModel sgn X H x.1 (s - (x.2 : ℝ) / (x.1 : ℝ))‖ ^ 2) t)
        MeasureTheory.volume 0 1 := by
    intro x _
    have h := (hcf x).intervalIntegrable (μ := MeasureTheory.volume) 0 1
    exact ⟨h.1.indicator measurableSet_Icc, h.2.indicator measurableSet_Icc⟩
  have hP2 : IntervalIntegrable (fun t => Bm ^ 2 * ‖SingleN2sMain.P X t‖ ^ 2)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul ((SingleN2sMain.continuous_P X).norm.pow 2)).intervalIntegrable 0 1
  have hSum : IntervalIntegrable (fun t => ∑ x ∈ arcIdx Q, Set.indicator
        (Set.Icc ((x.2 : ℝ) / (x.1 : ℝ) - arcRad Q H x.1) ((x.2 : ℝ) / (x.1 : ℝ) + arcRad Q H x.1))
        (fun s => ‖Gfun sgn X H s - arcModel sgn X H x.1 (s - (x.2 : ℝ) / (x.1 : ℝ))‖ ^ 2) t)
        MeasureTheory.volume 0 1 := by
    have := IntervalIntegrable.sum (arcIdx Q) hInd
    simpa [Finset.sum_fn] using this
  have hSint : IntervalIntegrable S MeasureTheory.volume 0 1 := by
    rw [hS]; exact hP2.add hSum
  calc ∫ t in (0:ℝ)..1, ‖Gfun sgn X H t - Fmod sgn X H Q t‖ ^ 2
      ≤ ∫ t in (0:ℝ)..1, S t := intervalIntegral.integral_mono_on zero_le_one hint hSint hpt
    _ = Bm ^ 2 * (∫ t in (0:ℝ)..1, ‖SingleN2sMain.P X t‖ ^ 2) +
        ∑ x ∈ arcIdx Q, ∫ t in (0:ℝ)..1, Set.indicator
          (Set.Icc ((x.2 : ℝ) / (x.1 : ℝ) - arcRad Q H x.1) ((x.2 : ℝ) / (x.1 : ℝ) + arcRad Q H x.1))
          (fun s => ‖Gfun sgn X H s - arcModel sgn X H x.1 (s - (x.2 : ℝ) / (x.1 : ℝ))‖ ^ 2) t := by
      rw [hS, intervalIntegral.integral_add hP2 hSum, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum hInd]
    _ ≤ _ := by
      gcongr with x hx
      refine (arcs_ind_le _ (hcf x) (fun _ => by positivity) _ _ (hrad x)).trans (le_of_eq ?_)
      simp only [add_sub_cancel_left]

-- @@ arcl2

lemma arcl2_per_int (f : ℝ → ℝ) (hf : Function.Periodic f 1) (hc : Continuous f)
    (hnn : ∀ t, 0 ≤ f t) (c r : ℝ) (hr : 0 ≤ r) (hr1 : 2 * r ≤ 1) :
    ∫ β in (-r)..r, f (c + β) ≤ ∫ t in (0:ℝ)..1, f t := by
  rw [intervalIntegral.integral_comp_add_left (fun t => f t) c]
  have h1 : ∫ t in (c + -r)..(c + r), f t ≤ ∫ t in (c + -r)..(c + -r + 1), f t := by
    apply intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
    · exact Filter.Eventually.of_forall (fun t => hnn t)
    · exact hc.intervalIntegrable _ _
  have h2 := hf.intervalIntegral_add_eq (c + -r) 0
  rw [zero_add] at h2
  linarith

lemma arcl2_sq (u v P w : ℂ) (A B : ℝ) (hu : ‖u‖ ≤ A) (hv : ‖v‖ ≤ B) :
    ‖u * P + v * (P - w)‖ ^ 2 ≤ 2 * A ^ 2 * ‖P‖ ^ 2 + 2 * B ^ 2 * ‖P - w‖ ^ 2 := by
  have h1 : ‖u * P + v * (P - w)‖ ≤ A * ‖P‖ + B * ‖P - w‖ := by
    calc _ ≤ ‖u * P‖ + ‖v * (P - w)‖ := norm_add_le _ _
      _ = ‖u‖ * ‖P‖ + ‖v‖ * ‖P - w‖ := by rw [norm_mul, norm_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  have h0 : 0 ≤ ‖u * P + v * (P - w)‖ := norm_nonneg _
  have h2 := pow_le_pow_left₀ h0 h1 2
  nlinarith [sq_nonneg (A * ‖P‖ - B * ‖P - w‖)]

lemma arcl2_TH_norm (H : ℕ) (β : ℝ) : ‖TH H β‖ ≤ (H : ℝ) := by
  unfold TH
  calc _ ≤ ∑ k ∈ Finset.Icc 1 H, ‖SingleN2sMain.e ((k : ℝ) * β)‖ := norm_sum_le _ _
    _ = (H : ℝ) := by simp [SingleN2sMain.norm_e]

lemma arcl2_TH_conj (H : ℕ) (β : ℝ) : starRingEnd ℂ (TH H β) = TH H (-β) := by
  unfold TH
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← SingleN2sMain.e_neg]
  congr 1
  ring

lemma arcl2_s_abs (q : ℕ) (hq : 1 ≤ q) :
    |(((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ))| ≤ 1 := by
  have hφ : (1:ℝ) ≤ (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hμ : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < (Nat.totient q : ℝ))]
  rw [div_le_one (by linarith)]
  linarith

lemma arcl2_decomp (sgn : Bool) (X H q a : ℕ) (β : ℝ) :
    Gfun sgn X H ((a : ℝ) / (q : ℝ) + β) - arcModel sgn X H q β =
      (if sgn then starRingEnd ℂ (SH H ((a : ℝ) / (q : ℝ) + β) -
          ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * TH H β)
        else SH H ((a : ℝ) / (q : ℝ) + β) -
          ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * TH H β) *
        SingleN2sMain.P X ((a : ℝ) / (q : ℝ) + β) +
      (((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
          TH H (if sgn then -β else β)) *
        (SingleN2sMain.P X ((a : ℝ) / (q : ℝ) + β) -
          ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
            SingleN2sMain.vSum X β) := by
  have hm : ((mu2phi q : ℝ) : ℂ) =
      ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) ^ 2 := by
    simp only [mu2phi]; push_cast; ring
  cases sgn
  · simp only [Gfun, arcModel, hm, Bool.false_eq_true, ite_false]
    ring
  · simp only [Gfun, arcModel, hm, ite_true, map_sub, map_mul, arcl2_TH_conj, Complex.conj_ofReal]
    ring

/-- The comb integral of CombL2 with r = 1, c = 0. -/
noncomputable def arcl2_F (X q j : ℕ) (Δ : ℝ) : ℝ :=
  ∫ θ in (-Δ)..Δ,
    ‖SingleN2sMain.P X (((0 + 1 * j : ℕ) : ℝ) / ((q * 1 : ℕ) : ℝ) + θ) -
      ((ArithmeticFunction.moebius ((q * 1) / Nat.gcd (0 + 1 * j) (q * 1)) : ℝ) /
        (Nat.totient ((q * 1) / Nat.gcd (0 + 1 * j) (q * 1)) : ℝ) : ℂ) * SingleN2sMain.vSum X θ‖ ^ 2

lemma arcl2_F_nonneg (X q j : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) : 0 ≤ arcl2_F X q j Δ := by
  unfold arcl2_F
  exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity)

lemma arcl2_F_self (X q : ℕ) (hq : 1 ≤ q) (Δ : ℝ) : arcl2_F X q q Δ = arcl2_F X q 0 Δ := by
  unfold arcl2_F
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have h1 : ((0 + 1 * q : ℕ) : ℝ) / ((q * 1 : ℕ) : ℝ) = 1 := by
    rw [zero_add, one_mul, mul_one]; exact div_self hq0
  have h2 : ((0 + 1 * 0 : ℕ) : ℝ) / ((q * 1 : ℕ) : ℝ) = 0 := by simp
  have h3 : (q * 1) / Nat.gcd (0 + 1 * q) (q * 1) = 1 := by
    rw [zero_add, one_mul, mul_one, Nat.gcd_self]; exact Nat.div_self (by omega)
  have h4 : (q * 1) / Nat.gcd (0 + 1 * 0) (q * 1) = 1 := by
    rw [zero_add, mul_zero, mul_one, Nat.gcd_zero_left]; exact Nat.div_self (by omega)
  have hP : ∀ θ : ℝ, SingleN2sMain.P X (1 + θ) = SingleN2sMain.P X θ := by
    intro θ
    have := SingleN2sMain.P_periodic X θ 1
    rw [add_comm]; simpa using this
  rw [h1, h2, h3, h4]
  simp only [hP, zero_add]

lemma arcl2_reindex (X Q : ℕ) (r : ℕ → ℝ) (hr : ∀ q, 0 ≤ r q) :
    ∑ x ∈ arcIdx Q, arcl2_F X x.1 x.2 (r x.1) ≤
      ∑ q ∈ Finset.Icc 1 Q, 2 * ∑ j ∈ Finset.range q, arcl2_F X q j (r q) := by
  unfold arcIdx
  rw [Finset.sum_filter, Finset.sum_product]
  dsimp only
  apply Finset.sum_le_sum
  intro q hq
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  rw [← Finset.sum_filter]
  calc _ ≤ ∑ j ∈ Finset.range (q + 1), arcl2_F X q j (r q) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
          omega
        · intro j _ _; exact arcl2_F_nonneg _ _ _ _ (hr q)
    _ = ∑ j ∈ Finset.range q, arcl2_F X q j (r q) + arcl2_F X q 0 (r q) := by
        rw [Finset.sum_range_succ, arcl2_F_self X q hq1]
    _ ≤ _ := by
        have : arcl2_F X q 0 (r q) ≤ ∑ j ∈ Finset.range q, arcl2_F X q j (r q) :=
          Finset.single_le_sum (f := fun j => arcl2_F X q j (r q))
            (fun j _ => arcl2_F_nonneg _ _ _ _ (hr q))
            (Finset.mem_range.mpr (by omega))
        linarith

lemma arcl2_card (Q : ℕ) (hQ : 1 ≤ Q) : ((arcIdx Q).card : ℝ) ≤ 2 * (Q : ℝ) ^ 2 := by
  have h : (arcIdx Q).card ≤ Q * (Q + 1) := by
    unfold arcIdx
    refine (Finset.card_filter_le _ _).trans ?_
    simp
  have h2 : ((arcIdx Q).card : ℝ) ≤ (Q : ℝ) * ((Q : ℝ) + 1) := by exact_mod_cast h
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  nlinarith


/-- L2 bound on the major arcs: GRH short sum (major_short) times int |P|^2, plus
(H/phi q)^2 times the comb L2 bound (SingleN2sMain.comb_delta_L2_bound with r = 1, c = 0). -/
theorem arc_L2 : ∃ C : ℝ, 0 < C ∧ ∀ (sgn : Bool) (X H Q : ℕ), 1000 ≤ X → 1 ≤ Q → 2 * Q ≤ H →
    50 * H ≤ X →
    ∑ x ∈ arcIdx Q, ∫ β in (-arcRad Q H x.1)..(arcRad Q H x.1),
        ‖Gfun sgn X H ((x.2 : ℝ) / (x.1 : ℝ) + β) - arcModel sgn X H x.1 β‖ ^ 2 ≤
      C * (X : ℝ) * (H : ℝ) * (Q : ℝ) ^ 5 * (Real.log (X : ℝ)) ^ 6 := by
  obtain ⟨C, hC, hms⟩ := major_short
  obtain ⟨CG, hCG, hcomb⟩ := SingleN2sMain.comb_delta_L2_bound LFunction_eq_zero_re
  refine ⟨1536 * C ^ 2 + 4 * CG, by positivity, ?_⟩
  intro sgn X H Q hX hQ hQH hHX
  have hXr : (1000:ℝ) ≤ X := by exact_mod_cast hX
  have hQr : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hQHr : 2 * (Q:ℝ) ≤ H := by exact_mod_cast hQH
  have hHXr : 50 * (H:ℝ) ≤ X := by exact_mod_cast hHX
  have hHpos : (0:ℝ) < H := by linarith
  set L := Real.log (X:ℝ) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    linarith [Real.exp_one_lt_d9]
  set E : ℝ := 8 * C * (Q:ℝ) * Real.sqrt (H:ℝ) * L ^ 2 with hE
  have hIP : ∫ t in (0:ℝ)..1, ‖SingleN2sMain.P X t‖ ^ 2 ≤ 6 * (X:ℝ) * L :=
    SingleN2sMain.integral_P_sq_le (by omega)
  have hcP := SingleN2sMain.continuous_P X
  have hcV := SingleN2sMain.continuous_vSum X
  -- per-arc bound
  have harc : ∀ x ∈ arcIdx Q, ∫ β in (-arcRad Q H x.1)..(arcRad Q H x.1),
      ‖Gfun sgn X H ((x.2 : ℝ) / (x.1 : ℝ) + β) - arcModel sgn X H x.1 β‖ ^ 2 ≤
      2 * E ^ 2 * (6 * (X:ℝ) * L) + 2 * (H:ℝ) ^ 2 * arcl2_F X x.1 x.2 (arcRad Q H x.1) := by
    intro x hx
    obtain ⟨q, a⟩ := x
    simp only [arcIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range] at hx
    obtain ⟨⟨⟨hq1, hqQ⟩, _⟩, _, hcop⟩ := hx
    dsimp only
    have hq1r : (1:ℝ) ≤ q := by exact_mod_cast hq1
    have hqQr : (q:ℝ) ≤ Q := by exact_mod_cast hqQ
    set r := arcRad Q H q with hr
    have hr0 : 0 ≤ r := by rw [hr, arcRad]; positivity
    have hrq : r * (q:ℝ) * (H:ℝ) = Q := by
      rw [hr, arcRad]; field_simp
    have hr1 : 2 * r ≤ 1 := by
      have : (H:ℝ) ≤ (q:ℝ) * H := by nlinarith
      nlinarith
    set s : ℝ := ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) with hs
    have hs1 : |s| ≤ 1 := arcl2_s_abs q hq1
    -- pointwise bound
    have hpt : ∀ β ∈ Set.Icc (-r) r,
        ‖Gfun sgn X H ((a : ℝ) / (q : ℝ) + β) - arcModel sgn X H q β‖ ^ 2 ≤
          2 * E ^ 2 * ‖SingleN2sMain.P X ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 +
          2 * (H:ℝ) ^ 2 * ‖SingleN2sMain.P X ((a : ℝ) / (q : ℝ) + β) -
            (s : ℂ) * SingleN2sMain.vSum X β‖ ^ 2 := by
      intro β hβ
      have hβa : |β| ≤ r := abs_le.mpr ⟨hβ.1, hβ.2⟩
      rw [arcl2_decomp sgn X H q a β]
      apply arcl2_sq
      · have hD : ‖SH H ((a : ℝ) / (q : ℝ) + β) - (s : ℂ) * TH H β‖ ≤ E := by
          refine (hms H q a β (by omega) hq1 hcop).trans ?_
          have hlog0 : 0 ≤ Real.log (2 * (q:ℝ) * (H:ℝ)) :=
            Real.log_nonneg (by nlinarith)
          have hlog : Real.log (2 * (q:ℝ) * (H:ℝ)) ≤ 2 * L := by
            rw [hL, ← Real.log_rpow (by linarith)]
            apply Real.log_le_log (by positivity)
            have : (2:ℝ) * q ≤ X := by nlinarith
            have h2 : (X:ℝ) ^ (2:ℝ) = (X:ℝ) * X := by
              rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring
            rw [h2]; nlinarith
          have hlog2 : Real.log (2 * (q:ℝ) * (H:ℝ)) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
          have hqb : (q:ℝ) * (1 + |β| * (H:ℝ)) ≤ 2 * Q := by
            have : |β| * (q:ℝ) * H ≤ Q := by
              rw [← hrq]; gcongr
            nlinarith
          have hsq : 0 ≤ Real.sqrt (H:ℝ) := Real.sqrt_nonneg _
          calc C * (q:ℝ) * Real.sqrt (H:ℝ) * Real.log (2 * (q:ℝ) * (H:ℝ)) ^ 2 * (1 + |β| * (H:ℝ))
              = C * Real.sqrt (H:ℝ) * ((q:ℝ) * (1 + |β| * (H:ℝ))) *
                  Real.log (2 * (q:ℝ) * (H:ℝ)) ^ 2 := by ring
            _ ≤ C * Real.sqrt (H:ℝ) * (2 * Q) * (4 * L ^ 2) := by gcongr
            _ = E := by rw [hE]; ring
        cases sgn
        · simp only [Bool.false_eq_true, ite_false]; exact hD
        · simp only [ite_true]; rw [Complex.norm_conj]; exact hD
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |s| * ‖TH H (if sgn = true then -β else β)‖ ≤ 1 * (H:ℝ) :=
              mul_le_mul hs1 (arcl2_TH_norm _ _) (norm_nonneg _) zero_le_one
          _ = H := one_mul _
    -- integrate
    have hFeq : arcl2_F X q a r = ∫ β in (-r)..r, ‖SingleN2sMain.P X ((a : ℝ) / (q : ℝ) + β) -
            (s : ℂ) * SingleN2sMain.vSum X β‖ ^ 2 := by
      unfold arcl2_F
      have hg : Nat.gcd a q = 1 := hcop
      simp only [zero_add, one_mul, mul_one, hg, Nat.div_one, hs]
      push_cast
      rfl
    have hint1 : ∫ β in (-r)..r, ‖SingleN2sMain.P X ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
        6 * (X:ℝ) * L := by
      refine le_trans ?_ hIP
      apply arcl2_per_int (fun t => ‖SingleN2sMain.P X t‖ ^ 2) _ (by fun_prop)
        (fun t => by positivity) _ r hr0 hr1
      intro t
      have := SingleN2sMain.P_periodic X t 1
      simp only [Int.cast_one] at this
      simp only [this]
    rw [hFeq]
    calc _ ≤ ∫ β in (-r)..r, (2 * E ^ 2 * ‖SingleN2sMain.P X ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 +
          2 * (H:ℝ) ^ 2 * ‖SingleN2sMain.P X ((a : ℝ) / (q : ℝ) + β) -
            (s : ℂ) * SingleN2sMain.vSum X β‖ ^ 2) := by
          rw [intervalIntegral.integral_of_le (by linarith),
            intervalIntegral.integral_of_le (by linarith)]
          apply MeasureTheory.integral_mono_of_nonneg
          · exact Filter.Eventually.of_forall (fun _ => by positivity)
          · exact (Continuous.intervalIntegrable (by fun_prop) (-r) r).1
          · rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
            exact Filter.Eventually.of_forall (fun β hβ => hpt β ⟨hβ.1.le, hβ.2⟩)
      _ = 2 * E ^ 2 * (∫ β in (-r)..r, ‖SingleN2sMain.P X ((a : ℝ) / (q : ℝ) + β)‖ ^ 2) +
          2 * (H:ℝ) ^ 2 * (∫ β in (-r)..r, ‖SingleN2sMain.P X ((a : ℝ) / (q : ℝ) + β) -
            (s : ℂ) * SingleN2sMain.vSum X β‖ ^ 2) := by
          have i1 : IntervalIntegrable (fun β : ℝ =>
              2 * E ^ 2 * ‖SingleN2sMain.P X ((a : ℝ) / (q : ℝ) + β)‖ ^ 2)
              MeasureTheory.volume (-r) r := Continuous.intervalIntegrable (by fun_prop) _ _
          have i2 : IntervalIntegrable (fun β : ℝ =>
              2 * (H:ℝ) ^ 2 * ‖SingleN2sMain.P X ((a : ℝ) / (q : ℝ) + β) -
                (s : ℂ) * SingleN2sMain.vSum X β‖ ^ 2)
              MeasureTheory.volume (-r) r := Continuous.intervalIntegrable (by fun_prop) _ _
          rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hint1 (by positivity : (0:ℝ) ≤ 2 * E ^ 2)
          linarith
  have hsum1 := Finset.sum_le_sum harc
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum1
  have hcard := arcl2_card Q hQ
  have hre := arcl2_reindex X Q (fun q => arcRad Q H q) (fun q => by unfold arcRad; positivity)
  have hcq : ∀ q ∈ Finset.Icc 1 Q, ∑ j ∈ Finset.range q, arcl2_F X q j (arcRad Q H q) ≤
      CG * (Q:ℝ) / (H:ℝ) * (X:ℝ) * L ^ 2 := by
    intro q hq
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    have hq1r : (1:ℝ) ≤ q := by exact_mod_cast hq1
    have hqQr : (q:ℝ) ≤ Q := by exact_mod_cast hqQ
    have hΔ : 1 / (2 * arcRad Q H q) = (q:ℝ) * H / (2 * Q) := by
      unfold arcRad; field_simp
    have hc := hcomb X q 1 0 (arcRad Q H q) hX hq1 le_rfl (by omega)
      (by unfold arcRad; positivity)
      (by rw [hΔ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
      (by rw [hΔ, le_div_iff₀ (by positivity)]; nlinarith)
    have he : CG * (q:ℝ) * ((1:ℕ):ℝ) * arcRad Q H q * (X:ℝ) * Real.log (X:ℝ) ^ 2 =
        CG * (Q:ℝ) / (H:ℝ) * (X:ℝ) * L ^ 2 := by
      unfold arcRad; rw [hL, Nat.cast_one]; field_simp
    exact hc.trans he.le
  have hsumF : ∑ q ∈ Finset.Icc 1 Q, 2 * ∑ j ∈ Finset.range q, arcl2_F X q j (arcRad Q H q) ≤
      (Q:ℝ) * (2 * (CG * (Q:ℝ) / (H:ℝ) * (X:ℝ) * L ^ 2)) := by
    calc _ ≤ ∑ q ∈ Finset.Icc 1 Q, 2 * (CG * (Q:ℝ) / (H:ℝ) * (X:ℝ) * L ^ 2) :=
          Finset.sum_le_sum (fun q hq => by have := hcq q hq; linarith)
      _ = _ := by simp
  have hE2 : E ^ 2 = 64 * C ^ 2 * (Q:ℝ) ^ 2 * (H:ℝ) * L ^ 4 := by
    rw [hE]
    have : Real.sqrt (H:ℝ) ^ 2 = H := Real.sq_sqrt (by positivity)
    rw [show (8 * C * (Q:ℝ) * Real.sqrt (H:ℝ) * L ^ 2) ^ 2 =
      64 * C ^ 2 * (Q:ℝ) ^ 2 * Real.sqrt (H:ℝ) ^ 2 * L ^ 4 by ring, this]
  have hFnn : 0 ≤ ∑ x ∈ arcIdx Q, arcl2_F X x.1 x.2 (arcRad Q H x.1) :=
    Finset.sum_nonneg (fun x _ => arcl2_F_nonneg _ _ _ _ (by unfold arcRad; positivity))
  have hK : 0 ≤ 2 * E ^ 2 * (6 * (X:ℝ) * L) := by positivity
  have hX0 : (0:ℝ) < X := by linarith
  have hQ5a : (Q:ℝ) ^ 4 ≤ (Q:ℝ) ^ 5 := pow_le_pow_right₀ hQr (by norm_num)
  have hQ5b : (Q:ℝ) ^ 2 ≤ (Q:ℝ) ^ 5 := pow_le_pow_right₀ hQr (by norm_num)
  have hL6a : L ^ 5 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL6b : L ^ 2 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
  have hXH : 0 ≤ (X:ℝ) * H := by positivity
  have t1 : (arcIdx Q).card * (2 * E ^ 2 * (6 * (X:ℝ) * L)) ≤
      1536 * C ^ 2 * ((X:ℝ) * H * (Q:ℝ) ^ 5 * L ^ 6) := by
    calc _ ≤ 2 * (Q:ℝ) ^ 2 * (2 * E ^ 2 * (6 * (X:ℝ) * L)) := by gcongr
      _ = 1536 * C ^ 2 * ((X:ℝ) * H) * ((Q:ℝ) ^ 4 * L ^ 5) := by rw [hE2]; ring
      _ ≤ 1536 * C ^ 2 * ((X:ℝ) * H) * ((Q:ℝ) ^ 5 * L ^ 6) := by gcongr
      _ = _ := by ring
  have t2 : 2 * (H:ℝ) ^ 2 * ∑ x ∈ arcIdx Q, arcl2_F X x.1 x.2 (arcRad Q H x.1) ≤
      4 * CG * ((X:ℝ) * H * (Q:ℝ) ^ 5 * L ^ 6) := by
    calc _ ≤ 2 * (H:ℝ) ^ 2 * ((Q:ℝ) * (2 * (CG * (Q:ℝ) / (H:ℝ) * (X:ℝ) * L ^ 2))) := by
          gcongr; exact hre.trans hsumF
      _ = 4 * CG * ((X:ℝ) * H) * ((Q:ℝ) ^ 2 * L ^ 2) := by field_simp; ring
      _ ≤ 4 * CG * ((X:ℝ) * H) * ((Q:ℝ) ^ 5 * L ^ 6) := by gcongr
      _ = _ := by ring
  calc _ ≤ _ := hsum1
    _ ≤ _ := add_le_add t1 t2
    _ = _ := by ring

-- @@ l2

theorem l2_Qpar_small (B : ℕ) : ∃ H1 : ℕ, ∀ H : ℕ, H1 ≤ H → 2 * Qpar B H ^ 2 < H := by
  have hlim : Filter.Tendsto (fun n : ℕ => (Real.log n) ^ ((2 * B : ℕ) : ℝ) / (n : ℝ) ^ (1 : ℝ))
      Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop ((2 * B : ℕ) : ℝ) one_pos).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hK : (0 : ℝ) < 1 / (2 * 16 ^ B) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hK))
  refine ⟨max N 2, fun H hH => ?_⟩
  have hN' := hN H (le_of_max_le_left hH)
  have h2 : 2 ≤ H := le_of_max_le_right hH
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  simp only [Real.rpow_natCast, Real.rpow_one] at hN'
  rw [div_lt_iff₀ hHpos] at hN'
  have hc := GoldbachMajorArc.Polylog.cutoff_le_log B h2
  have hQ : ((Qpar B H : ℕ) : ℝ) ≤ (4 * Real.log H) ^ B := hc
  have hL : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ H by omega))
  have hsq : ((Qpar B H : ℕ) : ℝ) ^ 2 ≤ ((4 * Real.log H) ^ B) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 2
  have heq : ((4 * Real.log H) ^ B) ^ 2 = 16 ^ B * (Real.log H) ^ (2 * B) := by
    rw [← pow_mul, mul_pow, mul_comm B 2, pow_mul]; norm_num
  have h16 : (0 : ℝ) < 2 * 16 ^ B := by positivity
  have : (2 * Qpar B H ^ 2 : ℕ) < (H : ℝ) := by
    push_cast
    have h3 : 2 * 16 ^ B * (Real.log H) ^ (2 * B) < H := by
      have := mul_lt_mul_of_pos_left hN' h16
      rwa [← mul_assoc, mul_one_div_cancel h16.ne', one_mul] at this
    nlinarith
  exact_mod_cast this

/-- Total L2 bound for Gfun - Fmod with the Vinogradov arc level. -/
theorem L2_total (A : ℝ) (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∃ H0 : ℕ, ∀ (sgn : Bool) (X H : ℕ),
    H0 ≤ H → 50 * H ≤ X → 1000 ≤ X →
    ∫ t in (0:ℝ)..1, ‖Gfun sgn X H t - Fmod sgn X H (Qpar (2 * ⌈A⌉₊ + 16) H) t‖ ^ 2 ≤
      C * (X : ℝ) * Real.log (X : ℝ) * (H : ℝ) ^ 2 * (Real.log (H : ℝ)) ^ (-2 * A) +
      C * (X : ℝ) * (H : ℝ) * ((Qpar (2 * ⌈A⌉₊ + 16) H : ℕ) : ℝ) ^ 5 * (Real.log (X : ℝ)) ^ 6 := by
  obtain ⟨H0, hH0⟩ := minor_bound A hA
  obtain ⟨C1, hC1, hC1b⟩ := arc_L2
  obtain ⟨H1, hH1⟩ := l2_Qpar_small (2 * ⌈A⌉₊ + 16)
  refine ⟨max 6 C1, lt_of_lt_of_le (by norm_num) (le_max_left _ _), max H0 H1, ?_⟩
  intro sgn X H hH h50 hX
  set Q := Qpar (2 * ⌈A⌉₊ + 16) H with hQdef
  have hQ1 : 1 ≤ Q := by
    rw [hQdef, Qpar]
    exact Nat.one_le_pow _ _ (Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ H + 2))
  have hQH : 2 * Q ^ 2 < H := hH1 H (le_of_max_le_right hH)
  have hQ2 : 2 * Q ≤ H := by nlinarith
  have hL : 0 ≤ Real.log (H : ℝ) := Real.log_natCast_nonneg H
  have hBm : 0 ≤ (H : ℝ) * (Real.log (H : ℝ)) ^ (-A) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hL _)
  have hsplit := arc_split sgn X H Q hQ1 hQH _ hBm (hH0 H (le_of_max_le_left hH))
  have hP := SingleN2sMain.integral_P_sq_le (X := X) (by omega)
  have harc := hC1b sgn X H Q hX hQ1 hQ2 h50
  have hsqB : ((H : ℝ) * (Real.log (H : ℝ)) ^ (-A)) ^ 2 =
      (H : ℝ) ^ 2 * (Real.log (H : ℝ)) ^ (-2 * A) := by
    rw [mul_pow, ← Real.rpow_natCast ((Real.log (H : ℝ)) ^ (-A)), ← Real.rpow_mul hL]
    congr 2; push_cast; ring
  rw [hsqB] at hsplit
  have hXlog : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
  have hHp : 0 ≤ (H : ℝ) ^ 2 * (Real.log (H : ℝ)) ^ (-2 * A) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hL _)
  have hT1 : (H : ℝ) ^ 2 * (Real.log (H : ℝ)) ^ (-2 * A) * (∫ t in (0:ℝ)..1, ‖SingleN2sMain.P X t‖ ^ 2) ≤
      max 6 C1 * (X : ℝ) * Real.log (X : ℝ) * (H : ℝ) ^ 2 * (Real.log (H : ℝ)) ^ (-2 * A) := by
    have h1 := mul_le_mul_of_nonneg_left hP hHp
    have h2 : 6 * (X : ℝ) * Real.log (X : ℝ) ≤ max 6 C1 * (X : ℝ) * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) hXlog
    have h3 := mul_le_mul_of_nonneg_left h2 hHp
    nlinarith
  have hrest : 0 ≤ (X : ℝ) * (H : ℝ) * (Q : ℝ) ^ 5 * (Real.log (X : ℝ)) ^ 6 := by positivity
  have hT2 : C1 * (X : ℝ) * (H : ℝ) * (Q : ℝ) ^ 5 * (Real.log (X : ℝ)) ^ 6 ≤
      max 6 C1 * (X : ℝ) * (H : ℝ) * (Q : ℝ) ^ 5 * (Real.log (X : ℝ)) ^ 6 := by
    have := mul_le_mul_of_nonneg_right (le_max_right 6 C1) hrest
    nlinarith
  linarith

-- @@ core

theorem core_ev (K : ℝ) (hK : 0 ≤ K) (k : ℕ) (B s : ℝ) (hs : 0 < s) :
    ∀ᶠ M : ℕ in Filter.atTop, K * (4 * Real.log (M : ℝ)) ^ k * Real.log (M : ℝ) ^ B ≤ (M : ℝ) ^ s := by
  have hc : 0 < 1 / (K * 4 ^ k + 1) := by positivity
  have h1 := (isLittleO_log_rpow_rpow_atTop ((k : ℝ) + B) hs).bound hc
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 1)
  have h3 : ∀ᶠ x : ℝ in Filter.atTop, 0 ≤ x := Filter.eventually_ge_atTop 0
  have h := h1.and (h2.and h3)
  refine (tendsto_natCast_atTop_atTop.eventually h).mono ?_
  intro M ⟨hb, hL, hx⟩
  set L := Real.log (M : ℝ)
  have hL0 : 0 < L := by linarith
  have hxs : 0 ≤ (M : ℝ) ^ s := Real.rpow_nonneg hx s
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0.le _),
    abs_of_nonneg hxs] at hb
  have e : K * (4 * L) ^ k * L ^ B = (K * 4 ^ k) * L ^ ((k : ℝ) + B) := by
    rw [Real.rpow_add hL0, Real.rpow_natCast, mul_pow]; ring
  rw [e]
  have hK4 : 0 ≤ K * 4 ^ k := by positivity
  calc (K * 4 ^ k) * L ^ ((k : ℝ) + B) ≤ (K * 4 ^ k) * (1 / (K * 4 ^ k + 1) * (M : ℝ) ^ s) :=
        mul_le_mul_of_nonneg_left hb hK4
    _ = (K * 4 ^ k) / (K * 4 ^ k + 1) * (M : ℝ) ^ s := by ring
    _ ≤ 1 * (M : ℝ) ^ s := by
        apply mul_le_mul_of_nonneg_right _ hxs
        rw [div_le_one (by positivity)]; linarith
    _ = (M : ℝ) ^ s := one_mul _

theorem core_key (rho R pp sing sq J H Q X : ℝ) (c : ℂ)
    (hH : 0 < H) (hrho : rho ≤ R + pp) (hpp : pp ≤ (1/120) * H) (hR : R < (1/120) * H * sing)
    (hsing : 1 ≤ sing) (hsq : sing / 10 ≤ sq) (hJ : H / 3 ≤ J)
    (hc : ‖c - ((sq * J : ℝ) : ℂ)‖ ≤ 2 * Q * H ^ 2 / X) (hQX : 2 * Q * H ^ 2 / X ≤ H / 240) :
    H / 240 ≤ ‖((rho : ℝ) : ℂ) - c‖ := by
  have hsq0 : 0 ≤ sq := le_trans (by linarith) hsq
  have hw : sing / 10 * (H / 3) ≤ sq * J := mul_le_mul hsq hJ (by positivity) hsq0
  have h1 : ‖((rho : ℝ) : ℂ) - ((sq * J : ℝ) : ℂ)‖ = |rho - sq * J| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖((rho : ℝ) : ℂ) - ((sq * J : ℝ) : ℂ)‖ ≤ ‖((rho : ℝ) : ℂ) - c‖ + ‖c - ((sq * J : ℝ) : ℂ)‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h3 : sq * J - rho ≤ |rho - sq * J| := by rw [abs_sub_comm]; exact le_abs_self _
  nlinarith

set_option maxHeartbeats 4000000 in
theorem core_count_aux : CoreProp := by
  intro θ hθ hθ1 B hB
  set A : ℝ := 3 * B + 3 with hA
  have hA0 : 0 < A := by linarith
  obtain ⟨CL, hCL, H0, hL2⟩ := L2_total A hA0
  obtain ⟨Cs, hCs, hsQ⟩ := sQ_count
  obtain ⟨Cpp, hCpp, hpp⟩ := pp_count
  set Bv : ℕ := 2 * ⌈A⌉₊ + 16 with hBv
  have hBvA : 2 * A + 16 ≤ (Bv : ℝ) := by
    rw [hBv]; push_cast; have := Nat.le_ceil A; linarith
  have hBv4 : 4 ≤ Bv := by omega
  have F1 : ∀ᶠ M : ℕ in Filter.atTop, 333 ≤ M := Filter.eventually_ge_atTop 333
  have F2 : ∀ᶠ M : ℕ in Filter.atTop, 4 * (8 / θ + 2) / θ ≤ Real.log (M : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop _)
  have F3 := core_ev 4 (by norm_num) Bv 0 θ hθ
  have F4 := core_ev 320 (by norm_num) Bv 0 (1 - θ) (by linarith)
  have F5 : ∀ᶠ M : ℕ in Filter.atTop, 2 * (H0 : ℝ) ≤ (M : ℝ) ^ θ :=
    ((tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop _)
  have F6 := core_ev 1 (by norm_num) 0 B (1 / 2) (by norm_num)
  have F7 := core_ev 1 (by norm_num) (5 * Bv + 6) B θ hθ
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.1
    (F1.and (F2.and (F3.and (F4.and (F5.and (F6.and F7))))))
  have hθ2 : 0 < θ / 2 := by linarith
  have hθ4 : 0 < θ / 4 := by linarith
  set K : ℝ := 240 ^ 2 * 12 * CL * (θ / 2) ^ (-2 * A) + 240 ^ 2 * 12 * CL with hK
  have hK0 : 0 < K := by positivity
  set C0 : ℝ := 360 * Cpp + 2 * Cs / (θ / 4) ^ B + 2 * K with hC0
  refine ⟨C0, by positivity, M0, ?_⟩
  intro M H hM h1 h2
  clear_value K C0 Bv A
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hM0 M hM
  simp only [Real.rpow_zero, mul_one, pow_zero, one_mul] at f3 f4 f6 f7
  set m : ℝ := (M : ℝ) with hm_def
  set L : ℝ := Real.log m with hL_def
  set h : ℝ := (H : ℝ) with hh_def
  have hm : (333 : ℝ) ≤ m := by rw [hm_def]; exact_mod_cast f1
  have hm0 : 0 < m := by linarith
  set a : ℝ := θ / 4 * L with ha_def
  have hL0 : 0 ≤ L := le_trans (by positivity) f2
  have ha : 8 / θ + 2 ≤ a := by
    rw [div_le_iff₀ hθ] at f2; rw [ha_def]; linarith
  have h8θ : 0 < 8 / θ := by positivity
  have ha2 : 2 ≤ a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hLa : 4 * a = θ * L := by rw [ha_def]; ring
  have hL1 : 1 ≤ L := by nlinarith [mul_nonneg (sub_nonneg.2 hθ1.le) hL0]
  have hLpos : 0 < L := by linarith
  have hmθ_le : m ^ θ ≤ m := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ m) hθ1.le
  have hmθpos : 0 < m ^ θ := Real.rpow_pos_of_pos hm0 θ
  have hh0 : 0 < h := by linarith
  have hH1 : 1 ≤ H := by
    have : (0 : ℝ) < H := hh0
    exact_mod_cast this
  have hlog2 := Real.log_two_lt_d9
  have hlog2' := Real.log_two_gt_d9
  have hlogh : θ / 2 * L ≤ Real.log h := by
    have hh : Real.log (m ^ θ / 2) ≤ Real.log h := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_div (ne_of_gt hmθpos) two_ne_zero, Real.log_rpow hm0] at hh
    norm_num at hlog2
    linarith
  have hm2 : Real.log (m ^ 2) = 2 * L := by rw [Real.log_pow]; push_cast; ring
  set k : ℕ := Nat.log 2 (H + 2) with hk_def
  have hk_lo : a ≤ (k : ℝ) := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (H + 2)
    have hlt' : h + 2 < (2 : ℝ) ^ (k + 1) := by rw [hh_def]; exact_mod_cast hlt
    have h3 := Real.log_lt_log (by positivity) hlt'
    rw [Real.log_pow] at h3
    have h4 : Real.log h ≤ Real.log (h + 2) := Real.log_le_log hh0 (by linarith)
    have h5 : ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((k + 1 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (by norm_num at hlog2; linarith) (by positivity)
    push_cast at h3 h5
    linarith
  have hk_hi : (k : ℝ) ≤ 4 * L := by
    have hle := Nat.pow_log_le_self 2 (by omega : H + 2 ≠ 0)
    have h3 : (2 : ℝ) ^ k ≤ h + 2 := by rw [hh_def]; exact_mod_cast hle
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_pow] at h4
    have h5 : Real.log (h + 2) ≤ 2 * L := by
      have e : h + 2 ≤ m ^ 2 := by nlinarith only [hm, h2, hmθ_le]
      rw [← hm2]; exact Real.log_le_log (by positivity) e
    have hk0 : (0 : ℝ) ≤ k := by positivity
    norm_num at hlog2'
    nlinarith [mul_le_mul_of_nonneg_left hlog2'.le hk0]
  have hQ : ((Qpar Bv H : ℕ) : ℝ) = (k : ℝ) ^ Bv := by simp [Qpar, hk_def]
  set Q : ℕ := Qpar Bv H with hQ_def
  have hQlo : a ^ Bv ≤ (Q : ℝ) := hQ ▸ pow_le_pow_left₀ (by linarith) hk_lo Bv
  have hQhi : (Q : ℝ) ≤ (4 * L) ^ Bv := hQ ▸ pow_le_pow_left₀ (by positivity) hk_hi Bv
  have haBv : a ≤ a ^ Bv := le_self_pow₀ ha1 (by omega)
  have hQ2 : (2 : ℝ) ≤ Q := by linarith
  have hQ2n : 2 ≤ Q := by exact_mod_cast hQ2
  have hQ1n : 1 ≤ Q := by omega
  have hlogQ : (Real.log ((2 * M + 3 : ℕ) : ℝ)) ^ 2 ≤ (Q : ℝ) := by
    have e1 : ((2 * M + 3 : ℕ) : ℝ) ≤ m ^ 2 := by push_cast; nlinarith
    have hlg := Real.log_le_log (by positivity) e1
    rw [hm2] at hlg
    have hlg0 : 0 ≤ Real.log ((2 * M + 3 : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
    have e2 : 2 * L = a * (8 / θ) := by rw [ha_def]; field_simp; ring
    have e3 : (a * (8 / θ)) ^ 2 ≤ (a * a) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) 2
    have e4 : a ^ 4 ≤ a ^ Bv := pow_le_pow_right₀ ha1 hBv4
    calc (Real.log ((2 * M + 3 : ℕ) : ℝ)) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hlg0 hlg 2
      _ = (a * (8 / θ)) ^ 2 := by rw [e2]
      _ ≤ (a * a) ^ 2 := e3
      _ = a ^ 4 := by ring
      _ ≤ (Q : ℝ) := le_trans e4 hQlo
  have h4L1 : 1 ≤ (4 * L) ^ Bv := one_le_pow₀ (by linarith)
  have h2QH : 2 * Q ≤ H := by
    have : 2 * (Q : ℝ) ≤ h := by linarith
    rw [hh_def] at this
    exact_mod_cast this
  have hmm : m ^ (1 - θ) * m ^ θ = m := by
    rw [← Real.rpow_add hm0, sub_add_cancel, Real.rpow_one]
  have hm1θ : 0 < m ^ (1 - θ) := Real.rpow_pos_of_pos hm0 _
  have hQHX : 480 * (Q : ℝ) * h ≤ 3 * (m + 1) := by
    have e1 : 480 * (Q : ℝ) * h ≤ 480 * (4 * L) ^ Bv * (2 * m ^ θ) :=
      mul_le_mul (by linarith) h2 hh0.le (by positivity)
    have e2 : 320 * (4 * L) ^ Bv * m ^ θ ≤ m ^ (1 - θ) * m ^ θ :=
      mul_le_mul_of_nonneg_right f4 hmθpos.le
    linarith
  have h50 : 50 * H ≤ 3 * (M + 1) := by
    have e2 : 320 * 1 * m ^ θ ≤ m ^ (1 - θ) * m ^ θ :=
      mul_le_mul_of_nonneg_right (by linarith) hmθpos.le
    have : 50 * h ≤ 3 * (m + 1) := by linarith
    rw [hh_def, hm_def] at this
    exact_mod_cast this
  have hX1000 : 1000 ≤ 3 * (M + 1) := by omega
  have hH0 : H0 ≤ H := by
    have : (H0 : ℝ) ≤ h := by linarith
    rw [hh_def] at this
    exact_mod_cast this
  have hXr : ((3 * (M + 1) : ℕ) : ℝ) = 3 * (m + 1) := by push_cast; ring
  have hQX : 2 * (Q : ℝ) * h ^ 2 / ((3 * (M + 1) : ℕ) : ℝ) ≤ h / 240 := by
    rw [hXr, div_le_iff₀ (by positivity)]
    have e := mul_le_mul_of_nonneg_right hQHX hh0.le
    linarith
  classical
  let coef : Bool → ℕ → ℂ := fun s n =>
    ∫ t in (0:ℝ)..1, Fmod s (3 * (M + 1)) H Q t * SingleN2sMain.e (-((n : ℝ) * t))
  let T := Finset.Icc (M + 1) (2 * M + 2)
  let G : Bool → Finset ℕ := fun s =>
    T.filter (fun n => h / 240 ≤ ‖((rho s (3 * (M + 1)) H n : ℝ) : ℂ) - coef s n‖)
  let PP := T.filter (fun n => (1/120 : ℝ) * h < ppM H n ∨ (1/120 : ℝ) * h < ppP H n)
  let SQ := T.filter (fun n => Even n ∧ sQ Q n < sing n / 10)
  have hsub : T.filter (fun n => Even n ∧ (Rm H n < (1/120) * h * sing n ∨
      Rp H n < (1/120) * h * sing n)) ⊆ PP ∪ SQ ∪ (G false ∪ G true) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnT, hev, hbad⟩ := hn
    have hnI := Finset.mem_Icc.1 hnT
    simp only [Finset.mem_union, PP, SQ, G, Finset.mem_filter]
    by_cases hP : (1/120 : ℝ) * h < ppM H n ∨ (1/120 : ℝ) * h < ppP H n
    · exact Or.inl (Or.inl ⟨hnT, hP⟩)
    by_cases hS : sQ Q n < sing n / 10
    · exact Or.inl (Or.inr ⟨hnT, hev, hS⟩)
    right
    simp only [not_or, not_lt] at hP hS
    have hJ := J_lower (3 * (M + 1)) H n (by omega) h50 (by omega) (by omega)
    have hrl := rho_le (3 * (M + 1)) H n
    rcases hbad with hb | hb
    · left
      refine ⟨hnT, ?_⟩
      have hc := Fmod_coeff false (3 * (M + 1)) H Q n hQ1n (by omega) h2QH
      exact core_key _ _ _ _ _ _ h Q _ _ hh0 hrl.1 hP.1 hb (sing_ge_one n) hS hJ.1 hc hQX
    · right
      refine ⟨hnT, ?_⟩
      have hc := Fmod_coeff true (3 * (M + 1)) H Q n hQ1n (by omega) h2QH
      exact core_key _ _ _ _ _ _ h Q _ _ hh0 hrl.2 hP.2 hb (sing_ge_one n) hS hJ.2 hc hQX
  have hG : ∀ s, ((G s).card : ℝ) * (h / 240) ^ 2 ≤
      CL * ((3 * (M + 1) : ℕ) : ℝ) * Real.log ((3 * (M + 1) : ℕ) : ℝ) * h ^ 2 *
        (Real.log h) ^ (-2 * A) +
      CL * ((3 * (M + 1) : ℕ) : ℝ) * h * (Q : ℝ) ^ 5 * (Real.log ((3 * (M + 1) : ℕ) : ℝ)) ^ 6 := by
    intro s
    have hsum := coeff_sq_sum s (3 * (M + 1)) H Q (G s)
    have hL := hL2 s (3 * (M + 1)) H hH0 h50 hX1000
    rw [← hQ_def] at hL
    have hcard := Finset.card_nsmul_le_sum (G s)
      (fun n => ‖((rho s (3 * (M + 1)) H n : ℝ) : ℂ) - coef s n‖ ^ 2) ((h / 240) ^ 2)
      (fun n hn => pow_le_pow_left₀ (by positivity) (Finset.mem_filter.1 hn).2 2)
    rw [nsmul_eq_mul] at hcard
    exact le_trans hcard (le_trans hsum hL)
  have hcardbad : ((T.filter (fun n => Even n ∧ (Rm H n < (1/120) * h * sing n ∨
      Rp H n < (1/120) * h * sing n))).card : ℝ) ≤
      (PP.card : ℝ) + SQ.card + (G false).card + (G true).card := by
    have e0 := Finset.card_le_card hsub
    have u1 := Finset.card_union_le (PP ∪ SQ) (G false ∪ G true)
    have u2 := Finset.card_union_le PP SQ
    have u3 := Finset.card_union_le (G false) (G true)
    have : (T.filter (fun n => Even n ∧ (Rm H n < (1/120) * h * sing n ∨
      Rp H n < (1/120) * h * sing n))).card ≤ PP.card + SQ.card + (G false).card + (G true).card := by
      omega
    exact_mod_cast this
  have hppb : (PP.card : ℝ) ≤ Cpp * Real.sqrt ((2 * M + 2 + H : ℕ) : ℝ) / (1/120) :=
    hpp (1/120) H M (by norm_num) hH1
  have hsQb : (SQ.card : ℝ) ≤ Cs * (m + 1) / (Q : ℝ) ^ ((1 : ℝ) / 3) := hsQ M Q hQ2n hlogQ
  have hLB : 0 < L ^ B := Real.rpow_pos_of_pos hLpos B
  have hP0 : 0 ≤ m / L ^ B := by positivity
  have bPP : Cpp * Real.sqrt ((2 * M + 2 + H : ℕ) : ℝ) / (1/120) ≤ 360 * Cpp * (m / L ^ B) := by
    have s1 : Real.sqrt ((2 * M + 2 + H : ℕ) : ℝ) ≤ 3 * Real.sqrt m := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hm0.le]; push_cast; linarith
    have s2 : Real.sqrt m ≤ m / L ^ B := by
      rw [le_div_iff₀ hLB]
      have f6' := f6
      rw [← Real.sqrt_eq_rpow] at f6'
      calc Real.sqrt m * L ^ B ≤ Real.sqrt m * Real.sqrt m :=
            mul_le_mul_of_nonneg_left f6' (Real.sqrt_nonneg _)
        _ = m := Real.mul_self_sqrt hm0.le
    calc Cpp * Real.sqrt ((2 * M + 2 + H : ℕ) : ℝ) / (1/120)
        = 120 * Cpp * Real.sqrt ((2 * M + 2 + H : ℕ) : ℝ) := by ring
      _ ≤ 120 * Cpp * (3 * Real.sqrt m) := by gcongr
      _ = 360 * Cpp * Real.sqrt m := by ring
      _ ≤ 360 * Cpp * (m / L ^ B) := by gcongr
  have bSQ : Cs * (m + 1) / (Q : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * Cs / (θ / 4) ^ B * (m / L ^ B) := by
    have q1 : a ^ B = (θ / 4) ^ B * L ^ B := Real.mul_rpow hθ4.le hL0
    have q2 : a ^ (3 * B) ≤ (Q : ℝ) := by
      refine le_trans ?_ hQlo
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)
    have q3 : a ^ B ≤ (Q : ℝ) ^ ((1 : ℝ) / 3) := by
      have := Real.rpow_le_rpow (by positivity) q2 (by norm_num : (0:ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_mul (by linarith), show 3 * B * (1 / 3) = B by ring] at this
    have hden : 0 < (θ / 4) ^ B * L ^ B := by positivity
    calc Cs * (m + 1) / (Q : ℝ) ^ ((1 : ℝ) / 3) ≤ Cs * (m + 1) / ((θ / 4) ^ B * L ^ B) :=
          div_le_div_of_nonneg_left (by positivity) hden (q1 ▸ q3)
      _ ≤ Cs * (2 * m) / ((θ / 4) ^ B * L ^ B) := by gcongr; linarith
      _ = 2 * Cs / (θ / 4) ^ B * (m / L ^ B) := by field_simp
  have x1 : Real.log (3 * (m + 1)) ≤ 2 * L := by
    have e : 3 * (m + 1) ≤ m ^ 2 := by nlinarith only [hm]
    rw [← hm2]; exact Real.log_le_log (by positivity) e
  have x0 : 0 ≤ Real.log (3 * (m + 1)) := Real.log_nonneg (by linarith)
  have t1 : (Real.log h) ^ (-2 * A) ≤ (θ / 2) ^ (-2 * A) * L ^ (-2 * A) := by
    rw [← Real.mul_rpow hθ2.le hL0]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hlogh (by linarith)
  have t2 : L * L ^ (-2 * A) ≤ 1 / L ^ B := by
    rw [one_div, ← Real.rpow_neg hL0]
    calc L * L ^ (-2 * A) = L ^ (1 + -2 * A) := by rw [Real.rpow_add hLpos, Real.rpow_one]
      _ ≤ L ^ (-B) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have t3 : ((4 * L) ^ Bv) ^ 5 * (2 * L) ^ 6 ≤ 2 * h / L ^ B := by
    rw [le_div_iff₀ hLB]
    have e : ((4 * L) ^ Bv) ^ 5 * (2 * L) ^ 6 ≤ (4 * L) ^ (5 * Bv + 6) := by
      rw [pow_add, ← pow_mul, mul_comm Bv 5]
      gcongr
      linarith
    calc ((4 * L) ^ Bv) ^ 5 * (2 * L) ^ 6 * L ^ B ≤ (4 * L) ^ (5 * Bv + 6) * L ^ B :=
          mul_le_mul_of_nonneg_right e hLB.le
      _ ≤ m ^ θ := f7
      _ ≤ 2 * h := h1
  have hlh0 : 0 ≤ Real.log h := by
    have e := mul_nonneg hθ2.le hL0
    linarith
  have bG : ∀ s, ((G s).card : ℝ) ≤ K * (m / L ^ B) := by
    intro s
    have hg := hG s
    rw [hXr] at hg
    have p0 : 0 ≤ (Real.log h) ^ (-2 * A) := Real.rpow_nonneg hlh0 _
    have T1 : CL * (3 * (m + 1)) * Real.log (3 * (m + 1)) * h ^ 2 * (Real.log h) ^ (-2 * A) ≤
        12 * CL * (θ / 2) ^ (-2 * A) * h ^ 2 * (m * (1 / L ^ B)) := by
      calc CL * (3 * (m + 1)) * Real.log (3 * (m + 1)) * h ^ 2 * (Real.log h) ^ (-2 * A)
          ≤ CL * (3 * (2 * m)) * (2 * L) * h ^ 2 * ((θ / 2) ^ (-2 * A) * L ^ (-2 * A)) := by
            gcongr
            linarith
        _ = 12 * CL * (θ / 2) ^ (-2 * A) * h ^ 2 * (m * (L * L ^ (-2 * A))) := by ring
        _ ≤ 12 * CL * (θ / 2) ^ (-2 * A) * h ^ 2 * (m * (1 / L ^ B)) := by gcongr
    have T2 : CL * (3 * (m + 1)) * h * (Q : ℝ) ^ 5 * (Real.log (3 * (m + 1))) ^ 6 ≤
        12 * CL * h ^ 2 * (m * (1 / L ^ B)) := by
      calc CL * (3 * (m + 1)) * h * (Q : ℝ) ^ 5 * (Real.log (3 * (m + 1))) ^ 6
          ≤ CL * (6 * m) * h * (((4 * L) ^ Bv) ^ 5 * (2 * L) ^ 6) := by
            have q5 : (Q : ℝ) ^ 5 * (Real.log (3 * (m + 1))) ^ 6 ≤ ((4 * L) ^ Bv) ^ 5 * (2 * L) ^ 6 :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hQhi 5) (pow_le_pow_left₀ x0 x1 6)
                (by positivity) (by positivity)
            have q6 : CL * (3 * (m + 1)) * h ≤ CL * (6 * m) * h := by
              have : 3 * (m + 1) ≤ 6 * m := by linarith
              gcongr
            calc CL * (3 * (m + 1)) * h * (Q : ℝ) ^ 5 * (Real.log (3 * (m + 1))) ^ 6
                = (CL * (3 * (m + 1)) * h) * ((Q : ℝ) ^ 5 * (Real.log (3 * (m + 1))) ^ 6) := by ring
              _ ≤ CL * (6 * m) * h * (((4 * L) ^ Bv) ^ 5 * (2 * L) ^ 6) :=
                mul_le_mul q6 q5 (by positivity) (by positivity)
        _ ≤ CL * (6 * m) * h * (2 * h / L ^ B) := by gcongr
        _ = 12 * CL * h ^ 2 * (m * (1 / L ^ B)) := by ring
    have hk : ((G s).card : ℝ) * (h / 240) ^ 2 ≤ K * (m / L ^ B) * (h / 240) ^ 2 := by
      rw [hK]
      have : m * (1 / L ^ B) = m / L ^ B := by ring
      rw [this] at T1 T2
      linarith
    exact le_of_mul_le_mul_right hk (by positivity)
  have bG0 := bG false
  have bG1 := bG true
  calc ((T.filter (fun n => Even n ∧ (Rm H n < (1/120) * h * sing n ∨
      Rp H n < (1/120) * h * sing n))).card : ℝ)
      ≤ (PP.card : ℝ) + SQ.card + (G false).card + (G true).card := hcardbad
    _ ≤ 360 * Cpp * (m / L ^ B) + 2 * Cs / (θ / 4) ^ B * (m / L ^ B) + K * (m / L ^ B) +
        K * (m / L ^ B) := by linarith
    _ = C0 * m / L ^ B := by rw [hC0]; ring


/-- The d = 1 count with polylog rate (X = 3 (M + 1), A = 3 B + 1, c = 1/120, eps = 1/120). -/
theorem core_count : CoreProp := by
  exact core_count_aux

end KcPE
