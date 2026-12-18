import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.FunLike.Fintype
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2


open Finset
namespace EhG4

lemma bad_dvd {n q N : ℕ} (hn : n ≤ N) (hp : IsPrimePow n)
    (hc : ¬n.Coprime q) : n ∣ q ^ Nat.log 2 N := by
  obtain ⟨p, k, hprime, hk, rfl⟩ := hp
  have hpp : p.Prime := Nat.prime_iff.mpr hprime
  have hd : p ∣ q := by
    by_contra h
    exact hc ((hpp.coprime_iff_not_dvd.mpr h).pow_left k)
  have he : k ≤ Nat.log 2 N :=
    Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hpp.two_le k).trans hn)
  exact (pow_dvd_pow_of_dvd hd k).trans (Nat.pow_dvd_pow q he)

lemma bad_sum (x : ℝ) (q : ℕ) (hx : 3 ≤ x) (hq : 0 < q) (hqx : (q : ℝ) ≤ x) :
    ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Coprime q),
      ArithmeticFunction.vonMangoldt n ≤ 2 * Real.log x ^ 2 := by
  classical
  let N := ⌊x⌋₊
  let k := Nat.log 2 N
  have hx0 : 0 ≤ x := by linarith
  have hN : N ≠ 0 := (Nat.floor_pos.mpr (by linarith : 1 ≤ x)).ne'
  have hk : (k : ℝ) ≤ 2 * Real.log x := by
    have hpowN : (2 : ℝ) ^ k ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hN
    have hpow : (2 : ℝ) ^ k ≤ x := hpowN.trans (Nat.floor_le hx0)
    have hl := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ k) hpow
    rw [Real.log_pow] at hl
    have htwo : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hsub : ((Ioc 0 N).filter (fun n => ¬n.Coprime q)).filter
      (fun n => IsPrimePow n) ⊆ (q ^ k).divisors := by
    intro n hn
    obtain ⟨hn, hp⟩ := mem_filter.mp hn
    obtain ⟨hn, hc⟩ := mem_filter.mp hn
    exact Nat.mem_divisors.mpr ⟨bad_dvd (mem_Ioc.mp hn).2 hp hc, pow_ne_zero _ hq.ne'⟩
  have he : ∑ n ∈ (Ioc 0 N).filter (fun n => ¬n.Coprime q),
      ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ ((Ioc 0 N).filter (fun n => ¬n.Coprime q)).filter (fun n => IsPrimePow n),
        ArithmeticFunction.vonMangoldt n := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hnot
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (by simpa [hn] using hnot)
  rw [he]
  calc
    _ ≤ ∑ n ∈ (q ^ k).divisors, ArithmeticFunction.vonMangoldt n :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; exact ArithmeticFunction.vonMangoldt_nonneg)
    _ = (k : ℝ) * Real.log q := by rw [ArithmeticFunction.vonMangoldt_sum, Nat.cast_pow, Real.log_pow]
    _ ≤ (2 * Real.log x) * Real.log x := by
      apply mul_le_mul hk (Real.log_le_log (by exact_mod_cast hq) hqx)
      · exact Real.log_nonneg (by exact_mod_cast hq)
      · exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
    _ = _ := by ring

noncomputable def raw (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)

open scoped Classical in
noncomputable def coeff (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  (raw x χ - (if χ = 1 then (x : ℂ) else 0)) / (Real.sqrt x : ℂ)

lemma primitive_one_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter = 1 ↔ χ = 1 := by
  constructor
  · intro h
    rw [← χ.changeLevel_primitiveCharacter, h, DirichletCharacter.changeLevel_one]
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one

lemma raw_diff (x : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖raw x χ - raw x χ.primitiveCharacter‖ ≤
      ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Coprime q), ArithmeticFunction.vonMangoldt n := by
  classical
  rw [raw, raw, ← sum_sub_distrib, sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro n hn
  by_cases hc : n.Coprime q
  · have he := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ)) hc.isCoprime
    simp only [Int.cast_natCast] at he
    simp [he, hc]
  · have hz : χ (n : ZMod q) = 0 := χ.map_nonunit (by
      simpa only [ZMod.isUnit_iff_coprime] using hc)
    simp only [hz, mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, if_pos hc]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
      (χ.primitiveCharacter.norm_le_one _)

lemma coeff_diff (x : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hx : 3 ≤ x) (hqx : (q : ℝ) ≤ x) :
    ‖coeff x χ - coeff x χ.primitiveCharacter‖ ≤ 2 * Real.log x ^ 2 / Real.sqrt x := by
  classical
  have hc : (if χ.primitiveCharacter = 1 then (x : ℂ) else 0) =
      (if χ = 1 then (x : ℂ) else 0) := if_congr (primitive_one_iff χ) rfl rfl
  have he : coeff x χ - coeff x χ.primitiveCharacter =
      (raw x χ - raw x χ.primitiveCharacter) / (Real.sqrt x : ℂ) := by
    unfold coeff
    rw [hc]
    ring
  rw [he, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x)]
  exact div_le_div_of_nonneg_right ((raw_diff x χ).trans
    (bad_sum x q hx (Nat.pos_of_ne_zero (NeZero.ne q)) hqx)) (Real.sqrt_nonneg x)

end EhG4

open Finset
namespace EhG4Gram

lemma sqrt_sum_diff {ι : Type*} (s : Finset ι) (f g : ι → ℂ) :
    |Real.sqrt (∑ i ∈ s, Complex.normSq (f i)) -
      Real.sqrt (∑ i ∈ s, Complex.normSq (g i))| ^ 2 ≤
      ∑ i ∈ s, ‖f i - g i‖ ^ 2 := by
  classical
  let u : EuclideanSpace ℂ s := WithLp.toLp 2 (fun i => f i)
  let v : EuclideanSpace ℂ s := WithLp.toLp 2 (fun i => g i)
  have hu : ‖u‖ = Real.sqrt (∑ i ∈ s, Complex.normSq (f i)) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp only [u, PiLp.toLp_apply, Complex.sq_norm]
    exact sum_attach s (fun i => Complex.normSq (f i))
  have hv : ‖v‖ = Real.sqrt (∑ i ∈ s, Complex.normSq (g i)) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp only [v, PiLp.toLp_apply, Complex.sq_norm]
    exact sum_attach s (fun i => Complex.normSq (g i))
  have hd : ‖u - v‖ ^ 2 = ∑ i ∈ s, ‖f i - g i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ i : s, ‖f i - g i‖ ^ 2) = _
    exact sum_attach s (fun i => ‖f i - g i‖ ^ 2)
  rw [← hu, ← hv, ← hd]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le u v) 2

noncomputable def corr {G : Type*} [Fintype G] [Mul G] (v : G → ℂ) (a : G) :=
  ∑ b, v (a * b) * star (v b)

lemma corr_diff {G : Type*} [Fintype G] [Mul G] (v w : G → ℂ) (M e : ℝ)
    (hM : 0 ≤ M) (hv : ∀ a, ‖v a‖ ≤ M) (hw : ∀ a, ‖w a‖ ≤ M)
    (he : ∀ a, ‖v a - w a‖ ≤ e) (a : G) :
    ‖corr v a - corr w a‖ ≤ 2 * Fintype.card G * M * e := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans (he a)
  rw [corr, corr, ← sum_sub_distrib]
  calc
    _ ≤ ∑ b, ‖v (a * b) * star (v b) - w (a * b) * star (w b)‖ := norm_sum_le _ _
    _ ≤ ∑ _b : G, 2 * M * e := by
      apply sum_le_sum
      intro b _
      have hid : v (a * b) * star (v b) - w (a * b) * star (w b) =
          (v (a * b) - w (a * b)) * star (v b) +
            w (a * b) * star (v b - w b) := by rw [star_sub]; ring
      rw [hid]
      calc
        _ ≤ ‖(v (a * b) - w (a * b)) * star (v b)‖ +
          ‖w (a * b) * star (v b - w b)‖ := norm_add_le _ _
        _ ≤ e * M + M * e := by
          simp only [norm_mul, norm_star]
          exact add_le_add (mul_le_mul (he _) (hv _) (norm_nonneg _) he0)
            (mul_le_mul (hw _) (he _) (norm_nonneg _) hM)
        _ = _ := by ring
    _ = _ := by simp; ring

lemma gram_diff {G : Type*} [Fintype G] [Mul G] (s : Finset G) (v w : G → ℂ) (M e : ℝ)
    (hM : 0 ≤ M) (he0 : 0 ≤ e) (hv : ∀ a, ‖v a‖ ≤ M) (hw : ∀ a, ‖w a‖ ≤ M)
    (he : ∀ a, ‖v a - w a‖ ≤ e) :
    |Real.sqrt (∑ a ∈ s, Complex.normSq (corr v a)) -
      Real.sqrt (∑ a ∈ s, Complex.normSq (corr w a))| ^ 2 ≤
      4 * (Fintype.card G : ℝ) ^ 3 * M ^ 2 * e ^ 2 := by
  refine (sqrt_sum_diff s (corr v) (corr w)).trans ?_
  calc
    _ ≤ ∑ _a ∈ s, (2 * Fintype.card G * M * e) ^ 2 := by
      exact sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (corr_diff v w M e hM hv hw he a) 2
    _ = (s.card : ℝ) * (2 * Fintype.card G * M * e) ^ 2 := by simp
    _ ≤ (Fintype.card G : ℝ) * (2 * Fintype.card G * M * e) ^ 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast s.card_le_univ) (sq_nonneg _)
    _ = _ := by ring

end EhG4Gram

theorem Conjectures.EhMomentFrontier.EhR4G4 : (by
  classical
  exact ∀ (x M : ℝ) (q : ℕ) [NeZero q], 3 ≤ x → (q : ℝ) ≤ x → 0 ≤ M →
    let z := fun (r : ℕ) (ρ : DirichletCharacter ℂ r) =>
      ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) * ρ (n : ZMod r)) -
        (if ρ = 1 then (x : ℂ) else 0)) / (Real.sqrt x : ℂ)
    let b := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      z χ.conductor χ.primitiveCharacter
    let H := fun (q : ℕ) (v : DirichletCharacter ℂ q → ℂ) =>
      ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        Complex.normSq (∑ χ : DirichletCharacter ℂ q, v (ξ * χ) * star (v χ))
    (∀ χ, ‖z q χ‖ ≤ M ∧ ‖b q χ‖ ≤ M) →
    |Real.sqrt (H q (z q)) - Real.sqrt (H q (b q))| ^ 2 ≤
      16 * (q.totient : ℝ) ^ 3 * M ^ 2 * Real.log x ^ 4 / x) := by
  classical
  intro x M q _ hx hq hM
  dsimp only
  intro hbound
  let v : DirichletCharacter ℂ q → ℂ := fun χ => EhG4.coeff x χ
  let w : DirichletCharacter ℂ q → ℂ := fun χ => EhG4.coeff x χ.primitiveCharacter
  have hv : ∀ χ, ‖v χ‖ ≤ M := by
    intro χ
    exact (hbound χ).1
  have hw : ∀ χ, ‖w χ‖ ≤ M := by
    intro χ
    exact (hbound χ).2
  have hd : ∀ χ, ‖v χ - w χ‖ ≤ 2 * Real.log x ^ 2 / Real.sqrt x :=
    fun χ => EhG4.coeff_diff x χ hx hq
  have he0 : 0 ≤ 2 * Real.log x ^ 2 / Real.sqrt x := by positivity
  have h := EhG4Gram.gram_diff (univ.erase (1 : DirichletCharacter ℂ q)) v w M
    (2 * Real.log x ^ 2 / Real.sqrt x) hM he0 hv hw hd
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [hcard] at h
  have heq : 4 * (q.totient : ℝ) ^ 3 * M ^ 2 *
      (2 * Real.log x ^ 2 / Real.sqrt x) ^ 2 =
      16 * (q.totient : ℝ) ^ 3 * M ^ 2 * Real.log x ^ 4 / x := by
    rw [div_pow, Real.sq_sqrt (by linarith : 0 ≤ x)]
    ring
  rw [heq] at h
  convert h using 1
  congr 2
  congr 1
  all_goals
    apply congrArg Real.sqrt
    apply Finset.sum_congr
    · ext ξ
      simp only [Finset.mem_erase, Finset.mem_univ]
    · intro ξ _
      rfl
