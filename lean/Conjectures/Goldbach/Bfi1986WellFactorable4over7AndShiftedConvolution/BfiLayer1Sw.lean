import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiHeathBrown

/-!
Layer 1D (`BfiLayer1Sw`): Unconditional log-power Siegel–Walfisz property `HasLogSW` for
every Heath–Brown `k = 2` Type II factor `β` (1-, 2-, or 3-fold convolution of dyadic pieces of
`χ₂ · log`, `χ₂ · 1`, `χ₂ · μ_Z` whose longest factor has length `H ≥ X^(1/10)`).
Uses ONLY:
- elementary periodic character orthogonality + Abel summation (for `1` and `log`),
- unconditional `uncond_sw_moebius_char` from `BfiUncondSw` (for `μ_Z`),
- elementary Dirichlet convolution lift (`hasLogSW_dirConv_lift`) with ZERO `X^η` loss!
ZERO GRH is used anywhere.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter OAI.LargePrimeGaps
open scoped BigOperators Classical

noncomputable section

/-- Unconditional log-power Siegel–Walfisz property on `β`: for all odd moduli `1 < q ≤ L`,
all nonprincipal characters `χ ≠ 1` mod `q`, all divisibility shifts `1 ≤ c ≤ L^4`, and
all subintervals `[L₁, R₁]`,
`‖∑_{k ∈ [L₁, R₁], c | k} β(k) χ(k)‖ ≤ (K / c) / L^4`. -/
def HasLogSW (K : ℕ) (L : ℝ) (β : ℕ → ℂ) : Prop :=
  ∀ (L₁ R₁ c q : ℕ), L₁ ≤ R₁ → 1 ≤ c → (c : ℝ) ≤ L ^ 4 →
    1 < q → Odd q → (q : ℝ) ≤ L →
    ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ‖∑ k ∈ (Finset.Icc L₁ R₁).filter (fun k => c ∣ k), β k * χ (k : ZMod q)‖ ≤
        ((K : ℝ) / (c : ℝ)) / L ^ 4

/-- `HasLogSW` is invariant under multiplying `β` by a scalar of norm `≤ 1` (e.g. `1 / B_ab`). -/
theorem HasLogSW.scale {K : ℕ} {L : ℝ} {β : ℕ → ℂ} {s : ℂ} (hs : ‖s‖ ≤ 1)
    (h : HasLogSW K L β) : HasLogSW K L (fun k => s * β k) := by
  intro L₁ R₁ c q hLR hc1 hcL hq1 hqodd hqL χ hχ
  have heq : ∑ k ∈ (Finset.Icc L₁ R₁).filter (fun k => c ∣ k), (s * β k) * χ (k : ZMod q) =
      s * ∑ k ∈ (Finset.Icc L₁ R₁).filter (fun k => c ∣ k), β k * χ (k : ZMod q) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [heq, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans (h L₁ R₁ c q hLR hc1 hcL hq1 hqodd hqL χ hχ)

/-- `HasLogSW` restricts to any sub-box `k ∈ Icc K₁ K₂` (since the interval intersection is still an interval!). -/
theorem HasLogSW.restrict_Icc {K K₁ K₂ : ℕ} {L : ℝ} {β : ℕ → ℂ}
    (hL : 0 < L) (h : HasLogSW K L β) :
    HasLogSW K L (fun k => if k ∈ Finset.Icc K₁ K₂ then β k else 0) := by
  intro L₁ R₁ c q hLR hc1 hcL hq1 hqodd hqL χ hχ
  let A := max L₁ K₁
  let B := min R₁ K₂
  by_cases hAB : A ≤ B
  · have heq : ∑ k ∈ (Finset.Icc L₁ R₁).filter (fun k => c ∣ k),
          (if k ∈ Finset.Icc K₁ K₂ then β k else 0) * χ (k : ZMod q) =
        ∑ k ∈ (Finset.Icc A B).filter (fun k => c ∣ k), β k * χ (k : ZMod q) := by
      have h1 : ∑ k ∈ (Finset.Icc L₁ R₁).filter (fun k => c ∣ k),
            (if k ∈ Finset.Icc K₁ K₂ then β k else 0) * χ (k : ZMod q) =
          ∑ k ∈ ((Finset.Icc L₁ R₁).filter (fun k => c ∣ k)).filter (fun k => k ∈ Finset.Icc K₁ K₂),
            β k * χ (k : ZMod q) := by
        symm; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [h1]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, A, B, max_le_iff, le_min_iff]; omega
    rw [heq]
    exact h A B c q hAB hc1 hcL hq1 hqodd hqL χ hχ
  · have hzero : ∑ k ∈ (Finset.Icc L₁ R₁).filter (fun k => c ∣ k),
        (if k ∈ Finset.Icc K₁ K₂ then β k else 0) * χ (k : ZMod q) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      have hnot : k ∉ Finset.Icc K₁ K₂ := by
        simp only [Finset.mem_Icc, A, B, max_le_iff, le_min_iff] at hAB ⊢; omega
      rw [ite_eq_right hnot, zero_mul]
    rw [hzero, norm_zero]
    positivity

/-! ### 1. Elementary periodic character sum + Abel summation (for `1` and `log`) -/

/-- Complete period cancellation for `χ₂ (n : ZMod m₁) * χ (n : ZMod m₂)` when `Coprime m₁ m₂`
and `χ ≠ 1`. -/
private theorem sum_range_mul_dirichletChar_eq_zero {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 < m₂)
    (hcop : Nat.Coprime m₁ m₂)
    (χ₁ : DirichletCharacter ℂ m₁) {χ₂ : DirichletCharacter ℂ m₂} (hχ₂ : χ₂ ≠ 1) :
    ∑ n ∈ Finset.range (m₁ * m₂), χ₁ (n : ZMod m₁) * χ₂ (n : ZMod m₂) = 0 := by
  have : NeZero m₁ := ⟨by omega⟩
  have : NeZero m₂ := ⟨by omega⟩
  have : NeZero (m₁ * m₂) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have h1 : ∑ n ∈ Finset.range (m₁ * m₂), χ₁ (n : ZMod m₁) * χ₂ (n : ZMod m₂) =
      ∑ x : ZMod (m₁ * m₂), χ₁ (ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁) x) *
        χ₂ (ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂) x) := by
    refine Finset.sum_bij (fun n _ => (n : ZMod (m₁ * m₂)))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb hab => by
        have ha' := Finset.mem_range.mp ha
        have hb' := Finset.mem_range.mp hb
        have h := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at h)
      (fun x _ => ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩)
      (fun n _ => by
        rw [map_natCast (ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁)),
          map_natCast (ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂))])
  rw [h1]
  let e : ZMod (m₁ * m₂) ≃+* ZMod m₁ × ZMod m₂ := ZMod.chineseRemainder hcop
  have h2 : ∑ x : ZMod (m₁ * m₂), χ₁ (ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁) x) *
        χ₂ (ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂) x) =
      ∑ p : ZMod m₁ × ZMod m₂, χ₁ p.1 * χ₂ p.2 := by
    refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
    have hx : x = (x.val : ZMod (m₁ * m₂)) := (ZMod.natCast_zmod_val x).symm
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    rw [map_natCast (ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁)),
      map_natCast (ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂))]
    change _ = χ₁ (e (x.val : ZMod (m₁ * m₂))).1 * χ₂ (e (x.val : ZMod (m₁ * m₂))).2
    rw [map_natCast e, Prod.fst_natCast, Prod.snd_natCast]
  rw [h2, Fintype.sum_prod_type, ← Finset.sum_mul_sum]
  have hχ₂_zero : ∑ b : ZMod m₂, χ₂ b = 0 := MulChar.sum_eq_zero_of_ne_one hχ₂
  rw [hχ₂_zero, mul_zero]

/-- Uniform finite-sum bound `‖∑_{n=1}^N χ₁(n) χ₂(n)‖ ≤ m₁ * m₂` when `Coprime m₁ m₂` and `χ₂ ≠ 1`. -/
theorem norm_sum_Icc_mul_dirichletChar_le {m₁ m₂ N : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 < m₂)
    (hcop : Nat.Coprime m₁ m₂)
    (χ₁ : DirichletCharacter ℂ m₁) {χ₂ : DirichletCharacter ℂ m₂} (hχ₂ : χ₂ ≠ 1) :
    ‖∑ n ∈ Finset.Icc 1 N, χ₁ (n : ZMod m₁) * χ₂ (n : ZMod m₂)‖ ≤ ((m₁ * m₂ : ℕ) : ℝ) := by
  let P := m₁ * m₂
  have hP : 1 ≤ P := Nat.mul_pos hm₁ (by omega)
  let f : ℕ → ℂ := fun n => χ₁ (n : ZMod m₁) * χ₂ (n : ZMod m₂)
  have hf_per : ∀ k : ℕ, f (k + P) = f k := by
    intro k
    dsimp only [f, P]
    have h1 : ((k + m₁ * m₂ : ℕ) : ZMod m₁) = (k : ZMod m₁) := by
      push_cast; simp [ZMod.natCast_self]
    have h2 : ((k + m₁ * m₂ : ℕ) : ZMod m₂) = (k : ZMod m₂) := by
      push_cast; simp [ZMod.natCast_self]
    rw [h1, h2]
  have hf_block : ∀ a : ℕ, ∑ j ∈ Finset.range P, f (a + j) = 0 := by
    intro a
    induction a with
    | zero => simpa [f, P] using sum_range_mul_dirichletChar_eq_zero hm₁ hm₂ hcop χ₁ hχ₂
    | succ a ih =>
      have hstep : (∑ j ∈ Finset.range P, f (a + 1 + j)) + f a =
          (∑ j ∈ Finset.range P, f (a + j)) + f (a + P) := by
        calc (∑ j ∈ Finset.range P, f (a + 1 + j)) + f a
            = (∑ j ∈ Finset.range P, f (a + (j + 1))) + f (a + 0) := by
              congr 1
              exact Finset.sum_congr rfl fun j _ => by congr 1; omega
          _ = ∑ k ∈ Finset.range (P + 1), f (a + k) := (Finset.sum_range_succ' (fun k => f (a + k)) P).symm
          _ = (∑ j ∈ Finset.range P, f (a + j)) + f (a + P) := Finset.sum_range_succ (fun k => f (a + k)) P
      rw [hf_per a, ih, zero_add] at hstep
      simpa using hstep
  have hf_mult : ∀ q : ℕ, ∑ n ∈ Finset.Icc 1 (q * P), f n = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : Finset.Icc 1 ((q + 1) * P) =
          Finset.Icc 1 (q * P) ∪ Finset.Icc (q * P + 1) ((q + 1) * P) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union]; constructor <;> intro h
        · by_cases hle : n ≤ q * P
          · exact Or.inl ⟨h.1, hle⟩
          · exact Or.inr ⟨by omega, h.2⟩
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1, by nlinarith⟩
          · exact ⟨by omega, h2⟩
      have hdisj : Disjoint (Finset.Icc 1 (q * P)) (Finset.Icc (q * P + 1) ((q + 1) * P)) := by
        rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      have htail : ∑ n ∈ Finset.Icc (q * P + 1) ((q + 1) * P), f n = ∑ j ∈ Finset.range P, f (q * P + 1 + j) := by
        have hqP1 : (q + 1) * P = q * P + P := by ring
        refine Finset.sum_bij (fun n _ => n - (q * P + 1)) ?_ ?_ ?_ ?_
        · intro n hn; have := Finset.mem_Icc.mp hn; exact Finset.mem_range.mpr (by omega)
        · intro n₁ hn₁ n₂ hn₂ h; have := Finset.mem_Icc.mp hn₁; have := Finset.mem_Icc.mp hn₂; omega
        · intro j hj; have := Finset.mem_range.mp hj
          exact ⟨q * P + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn; have := Finset.mem_Icc.mp hn; congr 1; omega
      rw [hsplit, Finset.sum_union hdisj, ih, zero_add, htail, hf_block]
  let q := N / P
  have hqP : q * P ≤ N := Nat.div_mul_le_self N P
  have hrem_lt : N - q * P < P := by
    have hmod : q * P + N % P = N := by dsimp only [q]; rw [mul_comm]; exact Nat.div_add_mod N P
    have hlt := Nat.mod_lt N hP
    omega
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 (q * P) ∪ Finset.Icc (q * P + 1) N := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (q * P)) (Finset.Icc (q * P + 1) N) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  change ‖∑ n ∈ Finset.Icc 1 N, f n‖ ≤ (P : ℝ)
  rw [hsplit, Finset.sum_union hdisj, hf_mult q, zero_add]
  calc ‖∑ n ∈ Finset.Icc (q * P + 1) N, f n‖
      ≤ ∑ n ∈ Finset.Icc (q * P + 1) N, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc (q * P + 1) N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        dsimp only [f]; rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (χ₁.norm_le_one _)).trans (χ₂.norm_le_one _)
    _ = ((Finset.Icc (q * P + 1) N).card : ℝ) := by simp
    _ ≤ (P : ℝ) := by
        have hc : (Finset.Icc (q * P + 1) N).card ≤ P := by rw [Nat.card_Icc]; omega
        exact_mod_cast hc

/-- Discrete Abel summation bound on `[A, B]` for a nonnegative monotone real weight `w`
against a sequence `f : ℕ → ℂ` whose initial sums on `Icc 1 m` have norm `≤ P`. -/
theorem norm_sum_Icc_mul_monotone_le {A B : ℕ} {P : ℝ} (hP : 0 ≤ P) (hA : 1 ≤ A) (hAB : A ≤ B)
    {f : ℕ → ℂ} (hf : ∀ m : ℕ, ‖∑ n ∈ Finset.Icc 1 m, f n‖ ≤ P)
    {w : ℕ → ℝ} (hw_nn : ∀ n, 0 ≤ w n) (hw_mono : Monotone w) :
    ‖∑ n ∈ Finset.Icc A B, f n * (w n : ℂ)‖ ≤ 4 * P * w B := by
  let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc A n, f k
  have hS_le : ∀ n : ℕ, ‖S n‖ ≤ 2 * P := by
    intro n
    by_cases hn : n < A
    · have : S n = 0 := by dsimp only [S]; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      rw [this, norm_zero]; linarith
    · have hsplit : Finset.Icc 1 n = Finset.Icc 1 (A - 1) ∪ Finset.Icc A n := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (A - 1)) (Finset.Icc A n) := by
        rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      have hSn : S n = (∑ k ∈ Finset.Icc 1 n, f k) - (∑ k ∈ Finset.Icc 1 (A - 1), f k) := by
        dsimp only [S]; rw [hsplit, Finset.sum_union hdisj]; ring
      rw [hSn]
      exact (norm_sub_le _ _).trans (by linarith [hf n, hf (A - 1)])
  have habel : ∀ N : ℕ, A ≤ N →
      ∑ n ∈ Finset.Icc A N, f n * (w n : ℂ) =
        S N * (w N : ℂ) - ∑ n ∈ Finset.Icc A (N - 1), S n * (((w (n + 1) - w n : ℝ)) : ℂ) := by
    intro N hAN
    induction N, hAN using Nat.le_induction with
    | base =>
      have h1 : Finset.Icc A (A - 1) = ∅ := Finset.Icc_eq_empty (by omega)
      simp [S, h1]
    | succ k hk ih =>
      have hIcc1 : Finset.Icc A (k + 1) = insert (k + 1) (Finset.Icc A k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : k + 1 ∉ Finset.Icc A k := by simp
      have hIcc2 : Finset.Icc A k = insert k (Finset.Icc A (k - 1)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot2 : k ∉ Finset.Icc A (k - 1) := by simp; omega
      rw [hIcc1, Finset.sum_insert hnot1, ih]
      simp only [Nat.add_sub_cancel]
      have hSk1 : S (k + 1) = f (k + 1) + S k := by
        dsimp only [S]; rw [hIcc1, Finset.sum_insert hnot1]
      rw [hSk1]
      conv_rhs => rhs; rw [hIcc2, Finset.sum_insert hnot2]
      push_cast; ring
  rw [habel B hAB]
  have hterm1 : ‖S B * (w B : ℂ)‖ ≤ 2 * P * w B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn B)]
    exact mul_le_mul_of_nonneg_right (hS_le B) (hw_nn B)
  have hterm2 : ‖∑ n ∈ Finset.Icc A (B - 1), S n * (((w (n + 1) - w n : ℝ)) : ℂ)‖ ≤ 2 * P * w B := by
    have htele : ∀ N : ℕ, A ≤ N → ∑ n ∈ Finset.Icc A (N - 1), (w (n + 1) - w n) = w N - w A := by
      intro N hAN
      induction N, hAN using Nat.le_induction with
      | base =>
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
      | succ k hk ih =>
        have hIcc : Finset.Icc A k = insert k (Finset.Icc A (k - 1)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k ∉ Finset.Icc A (k - 1) := by simp; omega
        simp only [Nat.add_sub_cancel]
        rw [hIcc, Finset.sum_insert hnot, ih]; ring
    calc _ ≤ ∑ n ∈ Finset.Icc A (B - 1), ‖S n * (((w (n + 1) - w n : ℝ)) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc A (B - 1), (2 * P) * (w (n + 1) - w n) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have hdiff : 0 ≤ w (n + 1) - w n := sub_nonneg.mpr (hw_mono (Nat.le_succ n))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff]
          exact mul_le_mul_of_nonneg_right (hS_le n) hdiff
      _ = (2 * P) * ∑ n ∈ Finset.Icc A (B - 1), (w (n + 1) - w n) := by rw [← Finset.mul_sum]
      _ = (2 * P) * (w B - w A) := by rw [htele B hAB]
      _ ≤ 2 * P * w B := by
          have : 0 ≤ 2 * P := by linarith
          nlinarith [hw_nn A]
  exact (norm_sub_le _ _).trans (by linarith)

/-- Unconditional `HasLogSW` for a single dyadic smooth factor `k ↦ 1_{[A, B]}(k) * χ₂(k) * w(k)`
(`w = 1` or `w = log`) whenever `H ≥ X^(1/10)` and `X` is large enough! -/
theorem hasLogSW_monotone_single {v X H A B : ℕ} {L : ℝ}
    (hX : 2 ≤ X) (hA1 : 1 ≤ A) (hAB : A ≤ B) (hBX : B ≤ X)
    (hL1 : 1 ≤ L) (hH_dom : 4 * ((2 ^ v : ℕ) : ℝ) * L ^ 9 * (1 + Real.log (X : ℝ)) ≤ (H : ℝ))
    (χ₂ : DirichletCharacter ℂ (2 ^ v))
    {w : ℕ → ℝ} (hw_nn : ∀ k, 0 ≤ w k) (hw_mono : Monotone w) (hwB : w B ≤ 1 + Real.log (X : ℝ)) :
    HasLogSW H L (fun k => if k ∈ Finset.Icc A B then χ₂ (k : ZMod (2 ^ v)) * (w k : ℂ) else 0) := by
  intro L₁ R₁ c q hLR hc1 hcL hq1 hqodd hqL χ hχ
  have h2v1 : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by decide)
  have hcop : Nat.Coprime (2 ^ v) q :=
    Nat.Coprime.pow_left v (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h2 => (Nat.not_even_iff_odd.mpr hqodd) (even_iff_two_dvd.mpr h2)))
  let A' := max L₁ A
  let B' := min R₁ B
  by_cases hA'B' : A' ≤ B'
  · have hfilt : ∑ k ∈ (Finset.Icc L₁ R₁).filter (fun k => c ∣ k),
          (if k ∈ Finset.Icc A B then χ₂ (k : ZMod (2 ^ v)) * (w k : ℂ) else 0) * χ (k : ZMod q) =
        ∑ k ∈ (Finset.Icc A' B').filter (fun k => c ∣ k),
          χ₂ (k : ZMod (2 ^ v)) * (w k : ℂ) * χ (k : ZMod q) := by
      have h1 : ∑ k ∈ (Finset.Icc L₁ R₁).filter (fun k => c ∣ k),
            (if k ∈ Finset.Icc A B then χ₂ (k : ZMod (2 ^ v)) * (w k : ℂ) else 0) * χ (k : ZMod q) =
          ∑ k ∈ ((Finset.Icc L₁ R₁).filter (fun k => c ∣ k)).filter (fun k => k ∈ Finset.Icc A B),
            χ₂ (k : ZMod (2 ^ v)) * (w k : ℂ) * χ (k : ZMod q) := by
        symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [h1]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, A', B', max_le_iff, le_min_iff]; omega
    rw [hfilt]
    let M₁ := (A' + c - 1) / c
    let M₂ := B' / c
    by_cases hM : M₁ ≤ M₂
    · have hM₁_ge1 : 1 ≤ M₁ := by
        have hA'1 : 1 ≤ A' := le_trans hA1 (le_max_right L₁ A)
        dsimp only [M₁]; exact Nat.div_pos (by omega) hc1
      have hreidx : ∑ k ∈ (Finset.Icc A' B').filter (fun k => c ∣ k),
            χ₂ (k : ZMod (2 ^ v)) * (w k : ℂ) * χ (k : ZMod q) =
          (χ₂ (c : ZMod (2 ^ v)) * χ (c : ZMod q)) *
            ∑ m ∈ Finset.Icc M₁ M₂, (χ₂ (m : ZMod (2 ^ v)) * χ (m : ZMod q)) * (w (c * m) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k / c) ?_ ?_ ?_ ?_
        · intro k hk
          obtain ⟨hI, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hk
          rw [Nat.mul_div_cancel_left m hc1]
          refine Finset.mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hc1).mpr (by rw [mul_comm]; exact (Finset.mem_Icc.mp hI).2)⟩
          dsimp only [M₁]
          rw [Nat.div_le_iff_le_mul_add_pred hc1, Nat.add_sub_assoc hc1]
          have hlo : A' ≤ c * m := (Finset.mem_Icc.mp hI).1
          linarith [mul_comm c m]
        · intro k₁ hk₁ k₂ hk₂ h
          have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hk₁).2
          have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hk₂).2
          rw [← h1, ← h2, h]
        · intro m hm
          obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
          refine ⟨c * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ⟨m, rfl⟩⟩, Nat.mul_div_cancel_left m hc1⟩
          · have h1 := (Nat.div_le_iff_le_mul_add_pred hc1).mp hm1
            rw [Nat.add_sub_assoc hc1] at h1
            linarith [mul_comm c m]
          · have := (Nat.le_div_iff_mul_le hc1).mp hm2; linarith
        · intro k hk
          have hk_eq : c * (k / c) = k := Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2
          have h1 : χ₂ (k : ZMod (2 ^ v)) = χ₂ (c : ZMod (2 ^ v)) * χ₂ ((k / c : ℕ) : ZMod (2 ^ v)) := by
            conv_lhs => rw [← hk_eq]
            rw [Nat.cast_mul, map_mul]
          have h2 : χ (k : ZMod q) = χ (c : ZMod q) * χ ((k / c : ℕ) : ZMod q) := by
            conv_lhs => rw [← hk_eq]
            rw [Nat.cast_mul, map_mul]
          rw [h1, h2, hk_eq]; ring
      rw [hreidx, norm_mul, norm_mul]
      have hfac1 : ‖χ₂ (c : ZMod (2 ^ v))‖ * ‖χ (c : ZMod q)‖ ≤ 1 :=
        (mul_le_of_le_one_left (norm_nonneg _) (χ₂.norm_le_one _)).trans (χ.norm_le_one _)
      refine (mul_le_of_le_one_left (norm_nonneg _) hfac1).trans ?_
      have hmono' : Monotone (fun m => w (c * m)) := fun m₁ m₂ hm => hw_mono (Nat.mul_le_mul_left c hm)
      have hab := norm_sum_Icc_mul_monotone_le (P := ((2 ^ v * q : ℕ) : ℝ)) (by positivity) hM₁_ge1 hM
        (fun m => norm_sum_Icc_mul_dirichletChar_le h2v1 hq1 hcop χ₂ hχ) (fun m => hw_nn (c * m)) hmono'
      refine hab.trans ?_
      have hwM₂ : w (c * M₂) ≤ 1 + Real.log (X : ℝ) :=
        (hw_mono ((Nat.mul_div_le B' c).trans (min_le_right R₁ B))).trans hwB
      have hL_pos : 0 < L := by linarith
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
      have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
      calc 4 * ((2 ^ v * q : ℕ) : ℝ) * w (c * M₂)
          ≤ 4 * (((2 ^ v : ℕ) : ℝ) * L) * (1 + Real.log (X : ℝ)) := by
            rw [Nat.cast_mul]; exact mul_le_mul (by gcongr) hwM₂ (hw_nn _) (by positivity)
        _ = (4 * ((2 ^ v : ℕ) : ℝ) * L ^ 9 * (1 + Real.log (X : ℝ))) / L ^ 8 := by
            field_simp [hL_pos.ne']
        _ ≤ (H : ℝ) / L ^ 8 := div_le_div_of_nonneg_right hH_dom (by positivity)
        _ = ((H : ℝ) / L ^ 4) / L ^ 4 := by field_simp [hL_pos.ne']
        _ ≤ ((H : ℝ) / (c : ℝ)) / L ^ 4 := by gcongr
    · have hemp : (Finset.Icc A' B').filter (fun k => c ∣ k) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hlo, hhi⟩, ⟨m, rfl⟩⟩
        have hm1 : M₁ ≤ m := by
          dsimp only [M₁]; rw [Nat.div_le_iff_le_mul_add_pred hc1, Nat.add_sub_assoc hc1]
          have : A' ≤ m * c := by linarith [mul_comm c m]
          omega
        have hm2 : m ≤ M₂ := (Nat.le_div_iff_mul_le hc1).mpr (by linarith)
        omega
      rw [hemp, Finset.sum_empty, norm_zero]; positivity
  · have hzero : ∑ k ∈ (Finset.Icc L₁ R₁).filter (fun k => c ∣ k),
        (if k ∈ Finset.Icc A B then χ₂ (k : ZMod (2 ^ v)) * (w k : ℂ) else 0) * χ (k : ZMod q) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      have hnot : k ∉ Finset.Icc A B := by
        simp only [Finset.mem_Icc, A', B', max_le_iff, le_min_iff] at hA'B' ⊢; omega
      rw [ite_eq_right hnot, zero_mul]
    rw [hzero, norm_zero]; positivity

/-! ### 2. Unconditional `HasLogSW` for a single dyadic Möbius factor via `uncond_sw_moebius_char` -/

/-- Exact divisibility factorization of `χ₂(c*m) * μ(c*m) * χ(c*m)` via a lifted character
`ψ : DirichletCharacter ℂ (2^v * q * c)`. -/
private theorem moebius_mul_char_factor {v q c : ℕ} (hq1 : 1 ≤ q) (hc1 : 1 ≤ c)
    (χ₂ : DirichletCharacter ℂ (2 ^ v)) (χ : DirichletCharacter ℂ q) :
    ∃ ψ : DirichletCharacter ℂ (2 ^ v * q * c),
      ∀ m : ℕ,
        χ₂ ((c * m : ℕ) : ZMod (2 ^ v)) * ((moebius (c * m) : ℤ) : ℂ) * χ ((c * m : ℕ) : ZMod q) =
          (χ₂ (c : ZMod (2 ^ v)) * ((moebius c : ℤ) : ℂ) * χ (c : ZMod q)) *
            (ψ (m : ZMod (2 ^ v * q * c)) * ((moebius m : ℤ) : ℂ)) := by
  have h2v1 : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by decide)
  have hd1 : 2 ^ v ∣ 2 ^ v * q * c := ⟨q * c, by ring⟩
  have hd2 : q ∣ 2 ^ v * q * c := ⟨2 ^ v * c, by ring⟩
  have hd3 : c ∣ 2 ^ v * q * c := ⟨2 ^ v * q, by ring⟩
  have : NeZero (2 ^ v) := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  have : NeZero c := ⟨by omega⟩
  have : NeZero (2 ^ v * q * c) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)⟩
  let ψ : DirichletCharacter ℂ (2 ^ v * q * c) :=
    DirichletCharacter.changeLevel hd1 χ₂ *
    DirichletCharacter.changeLevel hd2 χ *
    DirichletCharacter.changeLevel hd3 (1 : DirichletCharacter ℂ c)
  refine ⟨ψ, fun m => ?_⟩
  by_cases hcop : Nat.Coprime m (2 ^ v * q * c)
  · have hcop1 : Nat.Coprime m (2 ^ v) := hcop.coprime_dvd_right hd1
    have hcop2 : Nat.Coprime m q := hcop.coprime_dvd_right hd2
    have hcop3 : Nat.Coprime m c := hcop.coprime_dvd_right hd3
    have hcl : ∀ (d : ℕ) [NeZero d] (hd : d ∣ 2 ^ v * q * c) (ξ : DirichletCharacter ℂ d),
        DirichletCharacter.changeLevel hd ξ (m : ZMod (2 ^ v * q * c)) = ξ (m : ZMod d) := by
      intro d _ hd ξ
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime m (2 ^ v * q * c)).mpr hcop
      rw [← hu, DirichletCharacter.changeLevel_eq_cast_of_dvd _ hd, hu, ZMod.cast_natCast hd]
    have hψm : ψ (m : ZMod (2 ^ v * q * c)) = χ₂ (m : ZMod (2 ^ v)) * χ (m : ZMod q) := by
      dsimp only [ψ]
      simp only [MulChar.mul_apply, hcl (2 ^ v) hd1 χ₂, hcl q hd2 χ, hcl c hd3 1]
      rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime m c).mpr hcop3), mul_one]
    have hμ : ((moebius (c * m) : ℤ) : ℂ) = ((moebius c : ℤ) : ℂ) * ((moebius m : ℤ) : ℂ) := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop3.symm]
      push_cast; rfl
    rw [hψm, hμ, Nat.cast_mul, Nat.cast_mul, map_mul, map_mul]
    ring
  · have hψ0 : ψ (m : ZMod (2 ^ v * q * c)) = 0 :=
      MulChar.map_nonunit ψ (fun hu => hcop ((ZMod.isUnit_iff_coprime m (2 ^ v * q * c)).mp hu))
    rw [hψ0, zero_mul, mul_zero]
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right] at hcop
    by_cases h1 : Nat.Coprime m (2 ^ v)
    · by_cases h2 : Nat.Coprime m q
      · have h3 : ¬ Nat.Coprime m c := fun h3 => hcop ⟨⟨h1, h2⟩, h3⟩
        have hμ0 : moebius (c * m) = 0 := by
          rcases Nat.eq_zero_or_pos m with rfl | hmpos
          · simp
          · have hg : 1 < Nat.gcd m c := by
              have hpos := Nat.gcd_pos_of_pos_left c hmpos
              have hne : Nat.gcd m c ≠ 1 := h3
              omega
            obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg.ne'
            have hpm : p ∣ m := dvd_trans hpg (Nat.gcd_dvd_left m c)
            have hpc : p ∣ c := dvd_trans hpg (Nat.gcd_dvd_right m c)
            have hp2 : p * p ∣ c * m := mul_dvd_mul hpc hpm
            exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree (fun hsq =>
              hp.not_isUnit (hsq p hp2))
        simp [hμ0]
      · have hχ0 : χ ((c * m : ℕ) : ZMod q) = 0 := by
          rw [Nat.cast_mul, map_mul,
            MulChar.map_nonunit χ (fun hu => h2 ((ZMod.isUnit_iff_coprime m q).mp hu)), mul_zero]
        rw [hχ0, mul_zero]
    · have hχ₂0 : χ₂ ((c * m : ℕ) : ZMod (2 ^ v)) = 0 := by
        rw [Nat.cast_mul, map_mul,
          MulChar.map_nonunit χ₂ (fun hu => h1 ((ZMod.isUnit_iff_coprime m (2 ^ v)).mp hu)), mul_zero]
      rw [hχ₂0, zero_mul, zero_mul]

/-- Unconditional `HasLogSW` for a single dyadic Möbius factor
`k ↦ 1_{[A, B]}(k) * χ₂(k) * μ_Z(k)` (`A ≤ B ≤ 2 * H`, `H ≥ X^(1/10)`) for arbitrary log power `B_L`! -/
theorem exists_hasLogSW_moebius_single (B_v B_L : ℝ) (hBv : 0 < B_v) (hBL : 0 < B_L) :
    ∃ X₀ : ℝ, Real.exp 20 ≤ X₀ ∧
      ∀ (X v H A B : ℕ) (χ₂ : DirichletCharacter ℂ (2 ^ v)),
        X₀ ≤ (X : ℝ) →
        ((2 ^ v : ℕ) : ℝ) ≤ 96 * (Real.log (X : ℝ)) ^ B_v →
        (X : ℝ) ^ ((1 : ℝ) / 10) ≤ (H : ℝ) →
        1 ≤ A → A ≤ B → B ≤ 2 * H → B ≤ X →
        HasLogSW H ((Real.log (X : ℝ)) ^ B_L)
          (fun k => if k ∈ Finset.Icc A B then
            χ₂ (k : ZMod (2 ^ v)) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ) else 0) := by
  let E_sw : ℝ := 4 * B_L + 4
  let Q_sw : ℝ := B_v + 5 * B_L + 2
  obtain ⟨C_sw, hCsw, hSW⟩ := uncond_sw_moebius_char E_sw Q_sw (by positivity) (by positivity)
  have hev : ∀ᶠ x : ℝ in atTop,
      Real.exp 20 ≤ x ∧
      (2 : ℝ) ≤ x ^ ((1 : ℝ) / 20) ∧
      96 * (Real.log x) ^ (B_v + 5 * B_L) ≤ ((1 / 20 : ℝ) * Real.log x) ^ Q_sw ∧
      4 * C_sw * (20 : ℝ) ^ E_sw ≤ (Real.log x) ^ (4 : ℝ) ∧
      8 * (Real.log x) ^ (8 * B_L) ≤ x ^ ((1 : ℝ) / 20) := by
    have h1 : ∀ᶠ x : ℝ in atTop, Real.exp 20 ≤ x := eventually_ge_atTop _
    have h2 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ ((1 : ℝ) / 20) :=
      (tendsto_atTop.mp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20))) 2
    have h3 : ∀ᶠ x : ℝ in atTop, 96 * (Real.log x) ^ (B_v + 5 * B_L) ≤ ((1 / 20 : ℝ) * Real.log x) ^ Q_sw := by
      have ht : Tendsto (fun x : ℝ => (Real.log x) ^ (2 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).comp Real.tendsto_log_atTop
      filter_upwards [(tendsto_atTop.mp ht) (96 * (20 : ℝ) ^ Q_sw), eventually_ge_atTop (Real.exp 2)] with x hx hxe
      have hlog : 0 < Real.log x := Real.log_pos (by linarith [Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)])
      rw [Real.mul_rpow (by norm_num) hlog.le]
      have hinv : ((1 / 20 : ℝ) ^ Q_sw) * (20 : ℝ) ^ Q_sw = 1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      have hpow : (Real.log x) ^ Q_sw = (Real.log x) ^ (B_v + 5 * B_L) * (Real.log x) ^ (2 : ℝ) := by
        rw [← Real.rpow_add hlog]
      rw [hpow]
      have hmul : 96 ≤ (1 / 20 : ℝ) ^ Q_sw * (Real.log x) ^ (2 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ (1 / 20 : ℝ) ^ Q_sw by positivity)
        linarith [show (1 / 20 : ℝ) ^ Q_sw * (96 * (20 : ℝ) ^ Q_sw) = 96 by linear_combination 96 * hinv]
      nlinarith [mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hlog.le (B_v + 5 * B_L))]
    have h4 : ∀ᶠ x : ℝ in atTop, 4 * C_sw * (20 : ℝ) ^ E_sw ≤ (Real.log x) ^ (4 : ℝ) :=
      (tendsto_atTop.mp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4)).comp Real.tendsto_log_atTop)) _
    have h5 := eventually_log_rpow_le_rpow (8 * B_L) (by norm_num : (0 : ℝ) < 1 / 40)
    have h6 : ∀ᶠ x : ℝ in atTop, (8 : ℝ) ≤ x ^ ((1 : ℝ) / 40) :=
      (tendsto_atTop.mp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40))) 8
    filter_upwards [h1, h2, h3, h4, h5, h6] with x hx1 hx2 hx3 hx4 hx5 hx6
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20) hx1
    have h8L : 8 * (Real.log x) ^ (8 * B_L) ≤ x ^ ((1 : ℝ) / 20) := by
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith [Real.add_one_lt_exp (show (20 : ℝ) ≠ 0 by norm_num)])
      calc 8 * (Real.log x) ^ (8 * B_L) ≤ x ^ ((1 : ℝ) / 40) * x ^ ((1 : ℝ) / 40) :=
            mul_le_mul hx6 hx5 (Real.rpow_nonneg hlog_nn _) (by positivity)
        _ = x ^ ((1 : ℝ) / 20) := by rw [← Real.rpow_add hxpos]; norm_num
    exact ⟨hx1, hx2, hx3, hx4, h8L⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨max X₀ (Real.exp 20), le_max_right _ _, ?_⟩
  intro X v H A B χ₂ hXX₀ hv_le hH_lo hA1 hAB hB2H hBX
  obtain ⟨hX_e20, hX20_ge2, hQ_dom, hCsw_dom, h8L_le⟩ := hX₀ (X : ℝ) ((le_max_left _ _).trans hXX₀)
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 20) hX_e20
  have hlogX_ge20 : 20 ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hX_e20
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  let L : ℝ := (Real.log (X : ℝ)) ^ B_L
  have hL_ge1 : 1 ≤ L := Real.one_le_rpow (by linarith) hBL.le
  have hL_pos : 0 < L := by linarith
  have hL4 : L ^ 4 = (Real.log (X : ℝ)) ^ (4 * B_L) := by
    dsimp only [L]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hlogX_pos.le]; congr 1; push_cast; ring
  have hL8 : L ^ 8 = (Real.log (X : ℝ)) ^ (8 * B_L) := by
    dsimp only [L]; rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul hlogX_pos.le]; congr 1; push_cast; ring
  intro L₁ R₁ c q hLR hc1 hcL hq1 hqodd hqL χ hχ
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  let A' := max L₁ A
  let B' := min R₁ (min B (Nat.sqrt X))
  by_cases hA'B' : A' ≤ B'
  · have hfilt :
        ∑ k ∈ (Finset.Icc L₁ R₁).filter (fun k => c ∣ k),
          (if k ∈ Finset.Icc A B then
            χ₂ (k : ZMod (2 ^ v)) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ) else 0) *
            χ (k : ZMod q) =
        ∑ k ∈ (Finset.Icc A' B').filter (fun k => c ∣ k),
          χ₂ (k : ZMod (2 ^ v)) * ((moebius k : ℤ) : ℂ) * χ (k : ZMod q) := by
      have h1 :
          ∑ k ∈ (Finset.Icc L₁ R₁).filter (fun k => c ∣ k),
            (if k ∈ Finset.Icc A B then
              χ₂ (k : ZMod (2 ^ v)) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ) else 0) *
              χ (k : ZMod q) =
          ∑ k ∈ ((Finset.Icc L₁ R₁).filter (fun k => c ∣ k)).filter (fun k => k ∈ Finset.Icc A B ∧ k ≤ Nat.sqrt X),
            χ₂ (k : ZMod (2 ^ v)) * ((moebius k : ℤ) : ℂ) * χ (k : ZMod q) := by
        symm; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h1 : k ∈ Finset.Icc A B
        · by_cases h2 : k ≤ Nat.sqrt X
          · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1]
            have htm : Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k = (moebius k : ℝ) := by
              change (if k ≤ Nat.sqrt X then (moebius k : ℝ) else 0) = _
              rw [ite_eq_left h2]
            rw [htm]; push_cast; rfl
          · rw [ite_eq_right (fun h => h2 h.2), ite_eq_left h1]
            have htm : Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k = 0 := by
              change (if k ≤ Nat.sqrt X then (moebius k : ℝ) else 0) = 0
              rw [ite_eq_right h2]
            rw [htm]; simp
        · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1, zero_mul]
      rw [h1]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, A', B', max_le_iff, le_min_iff]; omega
    rw [hfilt]
    let M₁ := (A' + c - 1) / c
    let M₂ := B' / c
    by_cases hM : M₁ ≤ M₂
    · have hM₁_ge1 : 1 ≤ M₁ := by
        have hA'1 : 1 ≤ A' := le_trans hA1 (le_max_right L₁ A)
        dsimp only [M₁]; exact Nat.div_pos (by omega) hc1
      obtain ⟨ψ, hψ⟩ := moebius_mul_char_factor (by omega : 1 ≤ q) hc1 χ₂ χ
      have hreidx :
          ∑ k ∈ (Finset.Icc A' B').filter (fun k => c ∣ k),
            χ₂ (k : ZMod (2 ^ v)) * ((moebius k : ℤ) : ℂ) * χ (k : ZMod q) =
          (χ₂ (c : ZMod (2 ^ v)) * ((moebius c : ℤ) : ℂ) * χ (c : ZMod q)) *
            ∑ m ∈ Finset.Icc M₁ M₂, ψ (m : ZMod (2 ^ v * q * c)) * ((moebius m : ℤ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k / c) ?_ ?_ ?_ ?_
        · intro k hk
          obtain ⟨hI, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hk
          rw [Nat.mul_div_cancel_left m hc1]
          refine Finset.mem_Icc.mpr ⟨?_,
            (Nat.le_div_iff_mul_le hc1).mpr (by rw [mul_comm]; exact (Finset.mem_Icc.mp hI).2)⟩
          dsimp only [M₁]; rw [Nat.div_le_iff_le_mul_add_pred hc1, Nat.add_sub_assoc hc1]
          have hlo : A' ≤ c * m := (Finset.mem_Icc.mp hI).1
          linarith [mul_comm c m]
        · intro k₁ hk₁ k₂ hk₂ h
          rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hk₁).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp hk₂).2, h]
        · intro m hm
          obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
          refine ⟨c * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ⟨m, rfl⟩⟩, Nat.mul_div_cancel_left m hc1⟩
          · have h1 := (Nat.div_le_iff_le_mul_add_pred hc1).mp hm1
            rw [Nat.add_sub_assoc hc1] at h1
            linarith [mul_comm c m]
          · have := (Nat.le_div_iff_mul_le hc1).mp hm2; linarith
        · intro k hk
          have hk_eq : c * (k / c) = k := Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2
          have := hψ (k / c)
          rwa [hk_eq] at this
      rw [hreidx, norm_mul]
      have hfac1 : ‖χ₂ (c : ZMod (2 ^ v)) * ((moebius c : ℤ) : ℂ) * χ (c : ZMod q)‖ ≤ 1 := by
        rw [norm_mul, norm_mul, Complex.norm_intCast]
        have hmu1 : |(moebius c : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := c)
        exact (mul_le_of_le_one_left (norm_nonneg _)
          ((mul_le_of_le_one_left (abs_nonneg _) (χ₂.norm_le_one _)).trans hmu1)).trans (χ.norm_le_one _)
      refine (mul_le_of_le_one_left (norm_nonneg _) hfac1).trans ?_
      -- Split `∑_{m=M₁}^{M₂} = S(M₂) - S(M₁ - 1)`, bounding each initial sum `S(M)` for `M ≤ 2*H/c`:
      have hsplit : ∑ m ∈ Finset.Icc M₁ M₂, ψ (m : ZMod (2 ^ v * q * c)) * ((moebius m : ℤ) : ℂ) =
          (∑ m ∈ Finset.Icc 1 M₂, ψ (m : ZMod (2 ^ v * q * c)) * ((moebius m : ℤ) : ℂ)) -
          (∑ m ∈ Finset.Icc 1 (M₁ - 1), ψ (m : ZMod (2 ^ v * q * c)) * ((moebius m : ℤ) : ℂ)) := by
        have hpart : Finset.Icc 1 M₂ = Finset.Icc 1 (M₁ - 1) ∪ Finset.Icc M₁ M₂ := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 (M₁ - 1)) (Finset.Icc M₁ M₂) := by
          rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hpart, Finset.sum_union hdisj]; ring
      have hM₂_le : (M₂ : ℝ) ≤ 2 * (H : ℝ) / (c : ℝ) := by
        have hB'le : B' ≤ 2 * H := (min_le_right _ _).trans ((min_le_left _ _).trans hB2H)
        calc (M₂ : ℝ) ≤ (B' : ℝ) / (c : ℝ) := Nat.cast_div_le
          _ ≤ (2 * (H : ℝ)) / (c : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hB'le) hc_pos.le
      have hpref : ∀ M : ℕ, (M : ℝ) ≤ 2 * (H : ℝ) / (c : ℝ) →
          ‖∑ m ∈ Finset.Icc 1 M, ψ (m : ZMod (2 ^ v * q * c)) * ((moebius m : ℤ) : ℂ)‖ ≤
          ((H : ℝ) / (c : ℝ)) / (2 * L ^ 4) := by
        intro M hM_le
        by_cases hMbig : (X : ℝ) ^ ((1 : ℝ) / 20) ≤ (M : ℝ)
        · have hM2 : (2 : ℝ) ≤ (M : ℝ) := hX20_ge2.trans hMbig
          have hlogM : (1 / 20 : ℝ) * Real.log (X : ℝ) ≤ Real.log (M : ℝ) := by
            calc (1 / 20 : ℝ) * Real.log (X : ℝ) = Real.log ((X : ℝ) ^ ((1 : ℝ) / 20)) := (Real.log_rpow hXpos _).symm
              _ ≤ Real.log (M : ℝ) := Real.log_le_log (by positivity) hMbig
          have hmod_le : ((2 ^ v * q * c : ℕ) : ℝ) ≤ (Real.log (M : ℝ)) ^ Q_sw := by
            have h1 : ((2 ^ v * q * c : ℕ) : ℝ) ≤ 96 * (Real.log (X : ℝ)) ^ (B_v + 5 * B_L) := by
              rw [Nat.cast_mul, Nat.cast_mul]
              have hL5 : L * L ^ 4 = (Real.log (X : ℝ)) ^ (5 * B_L) := by
                rw [hL4]; dsimp only [L]; rw [← Real.rpow_add hlogX_pos]; congr 1; ring
              calc ((2 ^ v : ℕ) : ℝ) * (q : ℝ) * (c : ℝ)
                  ≤ (96 * (Real.log (X : ℝ)) ^ B_v) * L * L ^ 4 := by
                    exact mul_le_mul (mul_le_mul hv_le hqL (Nat.cast_nonneg q) (by positivity)) hcL
                      (Nat.cast_nonneg c) (by positivity)
                _ = 96 * ((Real.log (X : ℝ)) ^ B_v * (L * L ^ 4)) := by ring
                _ = 96 * (Real.log (X : ℝ)) ^ (B_v + 5 * B_L) := by
                    rw [hL5, ← Real.rpow_add hlogX_pos]
            exact h1.trans (hQ_dom.trans (Real.rpow_le_rpow (by positivity) hlogM (by positivity)))
          have h2v1 : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by decide)
          have hsw := hSW (M : ℝ) (2 ^ v * q * c) ψ hM2 (Nat.mul_pos (Nat.mul_pos h2v1 (by omega)) hc1) hmod_le
          rw [Nat.floor_natCast] at hsw
          have hpow_lb : ((1 / 20 : ℝ) * Real.log (X : ℝ)) ^ E_sw ≤ (Real.log (M : ℝ)) ^ E_sw :=
            Real.rpow_le_rpow (by positivity) hlogM (by positivity)
          have hpowE : (Real.log (X : ℝ)) ^ E_sw = L ^ 4 * (Real.log (X : ℝ)) ^ (4 : ℝ) := by
            rw [hL4, ← Real.rpow_add hlogX_pos]
          have hinv20 : ((1 / 20 : ℝ) ^ E_sw)⁻¹ = (20 : ℝ) ^ E_sw := by
            rw [← Real.inv_rpow (by norm_num)]; norm_num
          calc ‖∑ m ∈ Finset.Icc 1 M, ψ (m : ZMod (2 ^ v * q * c)) * ((moebius m : ℤ) : ℂ)‖
              ≤ C_sw * (M : ℝ) / (Real.log (M : ℝ)) ^ E_sw := hsw
            _ ≤ C_sw * (2 * (H : ℝ) / (c : ℝ)) / ((1 / 20 : ℝ) * Real.log (X : ℝ)) ^ E_sw :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hM_le hCsw.le) (by positivity) hpow_lb
            _ = (2 * C_sw * (20 : ℝ) ^ E_sw) * ((H : ℝ) / (c : ℝ)) / (L ^ 4 * (Real.log (X : ℝ)) ^ (4 : ℝ)) := by
                rw [Real.mul_rpow (by norm_num) hlogX_pos.le, hpowE, div_mul_eq_div_div, div_eq_mul_inv (C_sw * _),
                  hinv20]; ring
            _ ≤ ((H : ℝ) / (c : ℝ)) / (2 * L ^ 4) := by
                have hnum : 2 * C_sw * (20 : ℝ) ^ E_sw ≤ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (4 : ℝ) := by linarith
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have : (2 * C_sw * (20 : ℝ) ^ E_sw) * ((H : ℝ) / (c : ℝ)) * (2 * L ^ 4) =
                    (4 * C_sw * (20 : ℝ) ^ E_sw) * (((H : ℝ) / (c : ℝ)) * L ^ 4) := by ring
                have h2' : ((H : ℝ) / (c : ℝ)) * (L ^ 4 * (Real.log (X : ℝ)) ^ (4 : ℝ)) =
                    (Real.log (X : ℝ)) ^ (4 : ℝ) * (((H : ℝ) / (c : ℝ)) * L ^ 4) := by ring
                rw [this, h2']
                exact mul_le_mul_of_nonneg_right hCsw_dom (by positivity)
        · push Not at hMbig
          have htriv : ‖∑ m ∈ Finset.Icc 1 M, ψ (m : ZMod (2 ^ v * q * c)) * ((moebius m : ℤ) : ℂ)‖ ≤ (M : ℝ) := by
            calc _ ≤ ∑ m ∈ Finset.Icc 1 M, ‖ψ (m : ZMod (2 ^ v * q * c)) * ((moebius m : ℤ) : ℂ)‖ := norm_sum_le _ _
              _ ≤ ∑ _m ∈ Finset.Icc 1 M, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun m _ => ?_
                  rw [norm_mul, Complex.norm_intCast]
                  exact (mul_le_of_le_one_left (abs_nonneg _) (ψ.norm_le_one _)).trans
                    (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m))
              _ = (M : ℝ) := by simp [Nat.card_Icc]
          have hsplit_x : (X : ℝ) ^ ((1 : ℝ) / 10) = (X : ℝ) ^ ((1 : ℝ) / 20) * (X : ℝ) ^ ((1 : ℝ) / 20) := by
            rw [← Real.rpow_add hXpos]; norm_num
          have hdom : (X : ℝ) ^ ((1 : ℝ) / 20) ≤ ((H : ℝ) / (c : ℝ)) / (2 * L ^ 4) := by
            rw [le_div_iff₀ (by positivity), le_div_iff₀ hc_pos]
            calc (X : ℝ) ^ ((1 : ℝ) / 20) * (2 * L ^ 4) * (c : ℝ)
                ≤ (X : ℝ) ^ ((1 : ℝ) / 20) * (2 * L ^ 4) * L ^ 4 := by gcongr
              _ = (X : ℝ) ^ ((1 : ℝ) / 20) * (2 * L ^ 8) := by ring
              _ ≤ (X : ℝ) ^ ((1 : ℝ) / 20) * (8 * (Real.log (X : ℝ)) ^ (8 * B_L)) := by
                  rw [hL8]; gcongr; norm_num
              _ ≤ (X : ℝ) ^ ((1 : ℝ) / 20) * (X : ℝ) ^ ((1 : ℝ) / 20) :=
                  mul_le_mul_of_nonneg_left h8L_le (by positivity)
              _ = (X : ℝ) ^ ((1 : ℝ) / 10) := hsplit_x.symm
              _ ≤ (H : ℝ) := hH_lo
          exact htriv.trans (hMbig.le.trans hdom)
      rw [hsplit]
      have hM₁_le : ((M₁ - 1 : ℕ) : ℝ) ≤ 2 * (H : ℝ) / (c : ℝ) :=
        (by exact_mod_cast (show M₁ - 1 ≤ M₂ by omega) : ((M₁ - 1 : ℕ) : ℝ) ≤ (M₂ : ℝ)).trans hM₂_le
      calc ‖(∑ m ∈ Finset.Icc 1 M₂, _) - (∑ m ∈ Finset.Icc 1 (M₁ - 1), _)‖
          ≤ ‖∑ m ∈ Finset.Icc 1 M₂, _‖ + ‖∑ m ∈ Finset.Icc 1 (M₁ - 1), _‖ := norm_sub_le _ _
        _ ≤ ((H : ℝ) / (c : ℝ)) / (2 * L ^ 4) + ((H : ℝ) / (c : ℝ)) / (2 * L ^ 4) := by
            exact add_le_add (hpref M₂ hM₂_le) (hpref (M₁ - 1) hM₁_le)
        _ = ((H : ℝ) / (c : ℝ)) / L ^ 4 := by ring
    · have hemp : (Finset.Icc A' B').filter (fun k => c ∣ k) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hlo, hhi⟩, ⟨m, rfl⟩⟩
        have hm1 : M₁ ≤ m := by
          dsimp only [M₁]; rw [Nat.div_le_iff_le_mul_add_pred hc1, Nat.add_sub_assoc hc1]
          have : A' ≤ m * c := by linarith [mul_comm c m]
          omega
        have hm2 : m ≤ M₂ := (Nat.le_div_iff_mul_le hc1).mpr (by linarith)
        omega
      rw [hemp, Finset.sum_empty, norm_zero]; positivity
  · have hzero : ∑ k ∈ (Finset.Icc L₁ R₁).filter (fun k => c ∣ k),
        (if k ∈ Finset.Icc A B then
          χ₂ (k : ZMod (2 ^ v)) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ) else 0) *
          χ (k : ZMod q) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      by_cases h1 : k ∈ Finset.Icc A B
      · have hgt : ¬ k ≤ Nat.sqrt X := by
          simp only [Finset.mem_Icc, A', B', max_le_iff, le_min_iff] at hA'B' h1 ⊢; omega
        rw [ite_eq_left h1]
        have htm : Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k = 0 := by
          change (if k ≤ Nat.sqrt X then (moebius k : ℝ) else 0) = 0
          rw [ite_eq_right hgt]
        rw [htm]; simp
      · rw [ite_eq_right h1, zero_mul]
    rw [hzero, norm_zero]; positivity

/-! ### 3. Elementary Dirichlet convolution lift of `HasLogSW` (ZERO `X^η` loss!) -/

/-- Elementary `∑_{m=1}^F τ(m)^2 ≤ F * (1 + log F)^4` via `divisors_card_sq_le_tau4` and
`sum_divisorMultiplicity_reciprocal_le`. -/
private theorem sum_divisors_card_sq_le {F : ℕ} (hF : 1 ≤ F) :
    ∑ m ∈ Finset.Icc 1 F, (m.divisors.card : ℝ) ^ 2 ≤ (F : ℝ) * (1 + Real.log (F : ℝ)) ^ 4 := by
  have h1 : ∀ m ∈ Finset.Icc 1 F,
      (m.divisors.card : ℝ) ^ 2 ≤ (F : ℝ) * (((divisorMultiplicity 4 m : ℕ) : ℝ) / (m : ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmF : (m : ℝ) ≤ (F : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hsq : (m.divisors.card : ℝ) ^ 2 ≤ ((divisorMultiplicity 4 m : ℕ) : ℝ) := by
      exact_mod_cast divisors_card_sq_le_tau4 m
    calc (m.divisors.card : ℝ) ^ 2
        = (m : ℝ) * ((m.divisors.card : ℝ) ^ 2 / (m : ℝ)) := by field_simp [hmpos.ne']
      _ ≤ (F : ℝ) * (((divisorMultiplicity 4 m : ℕ) : ℝ) / (m : ℝ)) :=
          mul_le_mul hmF (div_le_div_of_nonneg_right hsq hmpos.le) (by positivity) (by positivity)
  calc ∑ m ∈ Finset.Icc 1 F, (m.divisors.card : ℝ) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 F, (F : ℝ) * (((divisorMultiplicity 4 m : ℕ) : ℝ) / (m : ℝ)) := Finset.sum_le_sum h1
    _ = (F : ℝ) * ∑ m ∈ Finset.Icc 1 F, ((divisorMultiplicity 4 m : ℕ) : ℝ) / (m : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (F : ℝ) * (1 + Real.log (F : ℝ)) ^ 4 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg F)
        exact (sum_divisorMultiplicity_reciprocal_le 4 F).trans
          (pow_le_pow_left₀ (harmonic_real_nonneg F) (harmonic_le_one_add_log F) 4)

/-- Elementary `∑_{m=1}^F τ(m)^2 * gcd(c, m) ≤ c^3 * F * (1 + log F)^4`! -/
private theorem sum_divisors_sq_mul_gcd_le {F c : ℕ} (hF : 1 ≤ F) (hc : 1 ≤ c) :
    ∑ m ∈ Finset.Icc 1 F, (m.divisors.card : ℝ) ^ 2 * (Nat.gcd c m : ℝ) ≤
      (c : ℝ) ^ 3 * (F : ℝ) * (1 + Real.log (F : ℝ)) ^ 4 := by
  have hle : ∀ m ∈ Finset.Icc 1 F,
      (m.divisors.card : ℝ) ^ 2 * (Nat.gcd c m : ℝ) ≤
      ∑ g ∈ c.divisors, if g ∣ m then (g : ℝ) * (m.divisors.card : ℝ) ^ 2 else 0 := by
    intro m _
    have hg_mem : Nat.gcd c m ∈ c.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left c m, by omega⟩
    have hsingle : (Nat.gcd c m : ℝ) * (m.divisors.card : ℝ) ^ 2 ≤
        ∑ g ∈ c.divisors, if g ∣ m then (g : ℝ) * (m.divisors.card : ℝ) ^ 2 else 0 := by
      have h := Finset.single_le_sum (f := fun g => if g ∣ m then (g : ℝ) * (m.divisors.card : ℝ) ^ 2 else 0)
        (fun g _ => by split_ifs <;> positivity) hg_mem
      rwa [ite_eq_left (Nat.gcd_dvd_right c m)] at h
    linarith
  have hswap : ∑ m ∈ Finset.Icc 1 F, ∑ g ∈ c.divisors, (if g ∣ m then (g : ℝ) * (m.divisors.card : ℝ) ^ 2 else 0) =
      ∑ g ∈ c.divisors, (g : ℝ) * ∑ m' ∈ Finset.Icc 1 (F / g), ((g * m').divisors.card : ℝ) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun m _ => m / g) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hI, ⟨m', rfl⟩⟩ := Finset.mem_filter.mp hm
      rw [Nat.mul_div_cancel_left m' hg1]
      exact Finset.mem_Icc.mpr ⟨by by_contra h0; have hz : m' = 0 := (by omega); subst hz; simp at hI,
        (Nat.le_div_iff_mul_le hg1).mpr (by rw [mul_comm]; exact (Finset.mem_Icc.mp hI).2)⟩
    · intro m₁ hm₁ m₂ hm₂ h
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hm₁).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp hm₂).2, h]
    · intro m' hm'
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm'
      refine ⟨g * m', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg1 h1,
        by have := (Nat.le_div_iff_mul_le hg1).mp h2; linarith⟩, ⟨m', rfl⟩⟩, Nat.mul_div_cancel_left m' hg1⟩
    · intro m hm
      rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2]
  have htau_mul : ∀ g m' : ℕ, 1 ≤ g → 1 ≤ m' →
      ((g * m').divisors.card : ℝ) ≤ (g.divisors.card : ℝ) * (m'.divisors.card : ℝ) := by
    intro g m' hg1 hm'1
    have hsub : (g * m').divisors ⊆ (g.divisors ×ˢ m'.divisors).image (fun p => p.1 * p.2) := by
      intro d hd
      have hdvd : d ∣ g * m' := Nat.dvd_of_mem_divisors hd
      obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hdvd
      exact Finset.mem_image.mpr ⟨(d₁, d₂), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hd₁, by omega⟩, Nat.mem_divisors.mpr ⟨hd₂, by omega⟩⟩, rfl⟩
    have hc' : (g * m').divisors.card ≤ g.divisors.card * m'.divisors.card :=
      (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (Finset.card_product _ _).le)
    exact_mod_cast hc'
  have hlogF_nn : 0 ≤ Real.log (F : ℝ) := Real.log_nonneg (by exact_mod_cast hF)
  calc ∑ m ∈ Finset.Icc 1 F, (m.divisors.card : ℝ) ^ 2 * (Nat.gcd c m : ℝ)
      ≤ ∑ g ∈ c.divisors, (g : ℝ) * ∑ m' ∈ Finset.Icc 1 (F / g), ((g * m').divisors.card : ℝ) ^ 2 := by
        rw [← hswap]; exact Finset.sum_le_sum hle
    _ ≤ ∑ g ∈ c.divisors, (c : ℝ) ^ 2 * (F : ℝ) * (1 + Real.log (F : ℝ)) ^ 4 := by
        refine Finset.sum_le_sum fun g hg => ?_
        have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
        have hgc : g ≤ c := Nat.le_of_dvd hc (Nat.dvd_of_mem_divisors hg)
        have htg : (g.divisors.card : ℝ) ≤ (c : ℝ) := by
          have h1 : g.divisors.card ≤ g :=
            (Finset.card_le_card (fun d hd => Finset.mem_Icc.mpr
              ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hg1 (Nat.dvd_of_mem_divisors hd)⟩)).trans
              (by rw [Nat.card_Icc, Nat.add_sub_cancel])
          exact_mod_cast h1.trans hgc
        by_cases hFg : F / g = 0
        · rw [hFg, Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero]; positivity
        · have hFg1 : 1 ≤ F / g := Nat.one_le_iff_ne_zero.mpr hFg
          have hinner : ∑ m' ∈ Finset.Icc 1 (F / g), ((g * m').divisors.card : ℝ) ^ 2 ≤
              (g.divisors.card : ℝ) ^ 2 * ((F / g : ℕ) : ℝ) * (1 + Real.log (F : ℝ)) ^ 4 := by
            calc ∑ m' ∈ Finset.Icc 1 (F / g), ((g * m').divisors.card : ℝ) ^ 2
                ≤ ∑ m' ∈ Finset.Icc 1 (F / g), ((g.divisors.card : ℝ) ^ 2 * (m'.divisors.card : ℝ) ^ 2) := by
                  refine Finset.sum_le_sum fun m' hm' => ?_
                  have := pow_le_pow_left₀ (Nat.cast_nonneg _) (htau_mul g m' hg1 (Finset.mem_Icc.mp hm').1) 2
                  linarith [show ((g.divisors.card : ℝ) * (m'.divisors.card : ℝ)) ^ 2 =
                    (g.divisors.card : ℝ) ^ 2 * (m'.divisors.card : ℝ) ^ 2 by ring]
              _ = (g.divisors.card : ℝ) ^ 2 * ∑ m' ∈ Finset.Icc 1 (F / g), (m'.divisors.card : ℝ) ^ 2 := by
                  rw [← Finset.mul_sum]
              _ ≤ (g.divisors.card : ℝ) ^ 2 * (((F / g : ℕ) : ℝ) * (1 + Real.log ((F / g : ℕ) : ℝ)) ^ 4) :=
                  mul_le_mul_of_nonneg_left (sum_divisors_card_sq_le hFg1) (by positivity)
              _ ≤ (g.divisors.card : ℝ) ^ 2 * (((F / g : ℕ) : ℝ) * (1 + Real.log (F : ℝ)) ^ 4) := by
                  have hlog : Real.log ((F / g : ℕ) : ℝ) ≤ Real.log (F : ℝ) :=
                    Real.log_le_log (by exact_mod_cast hFg1) (by exact_mod_cast Nat.div_le_self F g)
                  have hnn : 0 ≤ 1 + Real.log ((F / g : ℕ) : ℝ) := by
                    have := Real.log_nonneg (by exact_mod_cast hFg1 : (1 : ℝ) ≤ ((F / g : ℕ) : ℝ)); linarith
                  gcongr
              _ = (g.divisors.card : ℝ) ^ 2 * ((F / g : ℕ) : ℝ) * (1 + Real.log (F : ℝ)) ^ 4 := by ring
          have hgmul : (g : ℝ) * ((F / g : ℕ) : ℝ) ≤ (F : ℝ) := by
            exact_mod_cast Nat.mul_div_le F g
          calc (g : ℝ) * ∑ m' ∈ Finset.Icc 1 (F / g), ((g * m').divisors.card : ℝ) ^ 2
              ≤ (g : ℝ) * ((g.divisors.card : ℝ) ^ 2 * ((F / g : ℕ) : ℝ) * (1 + Real.log (F : ℝ)) ^ 4) :=
                mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg g)
            _ = (g.divisors.card : ℝ) ^ 2 * ((g : ℝ) * ((F / g : ℕ) : ℝ)) * (1 + Real.log (F : ℝ)) ^ 4 := by ring
            _ ≤ (c : ℝ) ^ 2 * (F : ℝ) * (1 + Real.log (F : ℝ)) ^ 4 := by
                have hsq : (g.divisors.card : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) htg 2
                gcongr
    _ = (c.divisors.card : ℝ) * ((c : ℝ) ^ 2 * (F : ℝ) * (1 + Real.log (F : ℝ)) ^ 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (c : ℝ) * ((c : ℝ) ^ 2 * (F : ℝ) * (1 + Real.log (F : ℝ)) ^ 4) := by
        have hc_le : c.divisors.card ≤ c :=
          (Finset.card_le_card (fun d hd => Finset.mem_Icc.mpr
            ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hc (Nat.dvd_of_mem_divisors hd)⟩)).trans
            (by rw [Nat.card_Icc, Nat.add_sub_cancel])
        gcongr
    _ = (c : ℝ) ^ 3 * (F : ℝ) * (1 + Real.log (F : ℝ)) ^ 4 := by ring

/-- Master convolution lift of `HasLogSW`: if `g` has `HasLogSW H L_in g` with `L_in ≥ L`,
`f` is supported on `Icc 1 F` with `‖f m‖ ≤ B_f * τ(m)^2`, and
`B_f * (1 + log F)^4 * L^16 * (F * H) ≤ K * L_in^4`, then `dirConv f g` has `HasLogSW K L`! -/
theorem hasLogSW_dirConv_lift {F H K : ℕ} {L L_in B_f : ℝ}
    (hF : 1 ≤ F) (hL1 : 1 ≤ L) (hLLin : L ≤ L_in) (hBf : 0 ≤ B_f)
    (hdom : B_f * (1 + Real.log (F : ℝ)) ^ 4 * L ^ 16 * ((F : ℝ) * (H : ℝ)) ≤ (K : ℝ) * L_in ^ 4)
    {f g : ℕ → ℂ}
    (hf_supp : ∀ m, m ∉ Finset.Icc 1 F → f m = 0)
    (hf_norm : ∀ m ∈ Finset.Icc 1 F, ‖f m‖ ≤ B_f * (m.divisors.card : ℝ) ^ 2)
    (hg_sw : HasLogSW H L_in g) :
    HasLogSW K L (dirConv f g) := by
  intro L₁ R₁ c q hLR hc1 hcL hq1 hqodd hqL χ hχ
  have hL_pos : 0 < L := by linarith
  have hLin_pos : 0 < L_in := by linarith
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  -- Drop `k = 0` (when `L₁ = 0`) since `dirConv f g 0 = 0`, ensuring `L₁' ≥ 1`.
  let L₁' := max 1 L₁
  have hL₁'_ge1 : 1 ≤ L₁' := le_max_left 1 L₁
  have hdrop0 :
      ∑ k ∈ (Finset.Icc L₁ R₁).filter (fun k => c ∣ k), dirConv f g k * χ (k : ZMod q) =
      ∑ k ∈ (Finset.Icc L₁' R₁).filter (fun k => c ∣ k), dirConv f g k * χ (k : ZMod q) := by
    refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)).symm
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨(le_max_right 1 L₁).trans hk.1.1, hk.1.2⟩, hk.2⟩
    · intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp [dirConv]
  -- Expand `∑_{k ∈ [L₁', R₁], c | k} (dirConv f g)(k) χ(k)` as an outer sum over `m ∈ Icc 1 F`.
  have hexp :
      ∑ k ∈ (Finset.Icc L₁' R₁).filter (fun k => c ∣ k), dirConv f g k * χ (k : ZMod q) =
      ∑ m ∈ Finset.Icc 1 F, f m * χ (m : ZMod q) *
        ∑ n ∈ (Finset.Icc ((L₁' + m - 1) / m) (R₁ / m)).filter (fun n => (c / Nat.gcd c m) ∣ n),
          g n * χ (n : ZMod q) := by
    have hstep1 :
        ∑ k ∈ (Finset.Icc L₁' R₁).filter (fun k => c ∣ k), dirConv f g k * χ (k : ZMod q) =
        ∑ k ∈ (Finset.Icc L₁' R₁).filter (fun k => c ∣ k),
          ∑ p ∈ k.divisorsAntidiagonal.filter (fun p => p.1 ∈ Finset.Icc 1 F),
            (f p.1 * χ (p.1 : ZMod q)) * (g p.2 * χ (p.2 : ZMod q)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold dirConv
      rw [Finset.sum_mul]
      have hcongr : ∀ p ∈ k.divisorsAntidiagonal,
          f p.1 * g p.2 * χ (k : ZMod q) =
          (f p.1 * χ (p.1 : ZMod q)) * (g p.2 * χ (p.2 : ZMod q)) := by
        intro p hp
        have hmul : p.1 * p.2 = k := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hχp : χ (k : ZMod q) = χ (p.1 : ZMod q) * χ (p.2 : ZMod q) := by
          rw [← hmul, Nat.cast_mul, map_mul]
        rw [hχp]; ring
      rw [Finset.sum_congr rfl hcongr]
      refine (Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _) ?_ (fun _ _ => rfl)).symm
      intro p hp
      have hpnot : p.1 ∉ Finset.Icc 1 F := by
        simp only [Finset.mem_sdiff, Finset.mem_filter] at hp; exact fun h => hp.2 ⟨hp.1, h⟩
      rw [hf_supp p.1 hpnot, zero_mul, zero_mul]
    rw [hstep1]
    have hstep2 :
        ∑ m ∈ Finset.Icc 1 F, f m * χ (m : ZMod q) *
          ∑ n ∈ (Finset.Icc ((L₁' + m - 1) / m) (R₁ / m)).filter (fun n => (c / Nat.gcd c m) ∣ n),
            g n * χ (n : ZMod q) =
        ∑ m ∈ Finset.Icc 1 F,
          ∑ n ∈ (Finset.Icc ((L₁' + m - 1) / m) (R₁ / m)).filter (fun n => (c / Nat.gcd c m) ∣ n),
            (f m * χ (m : ZMod q)) * (g n * χ (n : ZMod q)) := by
      refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
    rw [hstep2,
      ← Finset.sum_sigma (f := fun x : Σ _ : ℕ, ℕ × ℕ => (f x.2.1 * χ (x.2.1 : ZMod q)) * (g x.2.2 * χ (x.2.2 : ZMod q))),
      ← Finset.sum_sigma (f := fun x : Σ _ : ℕ, ℕ => (f x.1 * χ (x.1 : ZMod q)) * (g x.2 * χ (x.2 : ZMod q)))]
    refine Finset.sum_bij (fun x _ => (⟨x.2.1, x.2.2⟩ : (m : ℕ) × ℕ)) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨k, ⟨m, n⟩⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
        Nat.mem_divisorsAntidiagonal] at hx ⊢
      obtain ⟨⟨⟨hLk, hkR⟩, hck⟩, ⟨hmn, hk0⟩, hm1, hmF⟩ := hx
      have hmpos : 0 < m := by omega
      have hlo : (L₁' + m - 1) / m ≤ n := by
        rw [Nat.div_le_iff_le_mul_add_pred hmpos, Nat.add_sub_assoc hmpos]
        have : L₁' ≤ n * m := by linarith [mul_comm m n]
        omega
      have hhi : n ≤ R₁ / m := by
        rw [Nat.le_div_iff_mul_le hmpos]
        linarith [mul_comm m n]
      have hdvd : (c / Nat.gcd c m) ∣ n := by
        have hgpos : 0 < Nat.gcd c m := Nat.gcd_pos_of_pos_left m hc1
        have hcm : Nat.gcd c m * (c / Nat.gcd c m) ∣ Nat.gcd c m * ((m / Nat.gcd c m) * n) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left c m), ← mul_assoc,
            Nat.mul_div_cancel' (Nat.gcd_dvd_right c m), hmn]
          exact hck
        have hcdvd : (c / Nat.gcd c m) ∣ (m / Nat.gcd c m) * n :=
          (mul_dvd_mul_iff_left (by omega : Nat.gcd c m ≠ 0)).mp hcm
        exact (Nat.coprime_div_gcd_div_gcd hgpos).dvd_of_dvd_mul_left hcdvd
      exact ⟨⟨hm1, hmF⟩, ⟨hlo, hhi⟩, hdvd⟩
    · rintro ⟨k₁, ⟨m₁, n₁⟩⟩ hx₁ ⟨k₂, ⟨m₂, n₂⟩⟩ hx₂ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx₁ hx₂
      have hk : k₁ = k₂ := hx₁.2.1.1.symm.trans hx₂.2.1.1
      subst hk; rfl
    · rintro ⟨m, n⟩ hy
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hy
      obtain ⟨⟨hm1, hmF⟩, ⟨hlo, hhi⟩, hdvd⟩ := hy
      have hmpos : 0 < m := by omega
      have hLmn : L₁' ≤ m * n := by
        have h1 := (Nat.div_le_iff_le_mul_add_pred hmpos).mp hlo
        rw [Nat.add_sub_assoc hmpos] at h1
        linarith [mul_comm m n]
      have hmnR : m * n ≤ R₁ := by
        have h1 := (Nat.le_div_iff_mul_le hmpos).mp hhi
        linarith [mul_comm m n]
      have hmn0 : m * n ≠ 0 := by omega
      have hcmn : c ∣ m * n := by
        have h1 : Nat.gcd c m * (c / Nat.gcd c m) ∣ m * n :=
          mul_dvd_mul (Nat.gcd_dvd_right c m) hdvd
        rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left c m)] at h1
      refine ⟨⟨m * n, (m, n)⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
        Nat.mem_divisorsAntidiagonal]
      exact ⟨⟨⟨hLmn, hmnR⟩, hcmn⟩, ⟨trivial, hmn0⟩, hm1, hmF⟩
  rw [hdrop0, hexp]
  -- Apply triangle inequality + `hg_sw` to each inner `n`-sum.
  have hterm : ∀ m ∈ Finset.Icc 1 F,
      ‖f m * χ (m : ZMod q) *
        ∑ n ∈ (Finset.Icc ((L₁' + m - 1) / m) (R₁ / m)).filter (fun n => (c / Nat.gcd c m) ∣ n),
          g n * χ (n : ZMod q)‖ ≤
      (B_f * ((H : ℝ) / (c : ℝ)) / L_in ^ 4) *
        ((m.divisors.card : ℝ) ^ 2 * (Nat.gcd c m : ℝ)) := by
    intro m hm
    let g' := Nat.gcd c m
    let c' := c / g'
    have hg'_pos : 0 < g' := Nat.gcd_pos_of_pos_left m hc1
    have hc'_ge1 : 1 ≤ c' :=
      Nat.div_pos (Nat.le_of_dvd hc1 (Nat.gcd_dvd_left c m)) hg'_pos
    have hc'_le_c : c' ≤ c := Nat.div_le_self c g'
    have hc'_L : (c' : ℝ) ≤ L_in ^ 4 := by
      have h1 : (c' : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc'_le_c
      have h2 : L ^ 4 ≤ L_in ^ 4 := pow_le_pow_left₀ (by linarith) hLLin 4
      linarith
    have hc'_eq : (H : ℝ) / (c' : ℝ) = ((H : ℝ) / (c : ℝ)) * (g' : ℝ) := by
      have hmul : (g' : ℝ) * (c' : ℝ) = (c : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left c m)
      have hc'_pos : (0 : ℝ) < (c' : ℝ) := by exact_mod_cast hc'_ge1
      field_simp [ne_of_gt hc'_pos, ne_of_gt hc_pos]
      linarith [show (H : ℝ) * (c : ℝ) = (H : ℝ) * ((g' : ℝ) * (c' : ℝ)) by rw [hmul]]
    have hinner :
        ‖∑ n ∈ (Finset.Icc ((L₁' + m - 1) / m) (R₁ / m)).filter (fun n => c' ∣ n),
          g n * χ (n : ZMod q)‖ ≤
        (((H : ℝ) / (c : ℝ)) * (g' : ℝ)) / L_in ^ 4 := by
      by_cases hle_int : (L₁' + m - 1) / m ≤ R₁ / m
      · rw [← hc'_eq]
        exact hg_sw ((L₁' + m - 1) / m) (R₁ / m) c' q hle_int hc'_ge1 hc'_L hq1 hqodd
          (hqL.trans hLLin) χ hχ
      · have hempty : (Finset.Icc ((L₁' + m - 1) / m) (R₁ / m)).filter (fun n => c' ∣ n) = ∅ := by
          rw [Finset.Icc_eq_empty hle_int, Finset.filter_empty]
        rw [hempty, Finset.sum_empty, norm_zero]
        positivity
    have hfm : ‖f m * χ (m : ZMod q)‖ ≤ B_f * (m.divisors.card : ℝ) ^ 2 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans
        (hf_norm m hm)
    rw [norm_mul]
    calc ‖f m * χ (m : ZMod q)‖ *
          ‖∑ n ∈ (Finset.Icc ((L₁' + m - 1) / m) (R₁ / m)).filter (fun n => c' ∣ n),
            g n * χ (n : ZMod q)‖
        ≤ (B_f * (m.divisors.card : ℝ) ^ 2) * ((((H : ℝ) / (c : ℝ)) * (g' : ℝ)) / L_in ^ 4) :=
          mul_le_mul hfm hinner (norm_nonneg _) (by positivity)
      _ = (B_f * ((H : ℝ) / (c : ℝ)) / L_in ^ 4) * ((m.divisors.card : ℝ) ^ 2 * (g' : ℝ)) := by
          ring
  have hc3 : (c : ℝ) ^ 3 ≤ L ^ 12 := by
    have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (c : ℝ)) hcL 3
    linarith [show (L ^ 4) ^ 3 = L ^ 12 by ring]
  have hlogF_nn : 0 ≤ 1 + Real.log (F : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast hF : (1 : ℝ) ≤ (F : ℝ)); linarith
  calc ‖∑ m ∈ Finset.Icc 1 F, f m * χ (m : ZMod q) *
          ∑ n ∈ (Finset.Icc ((L₁' + m - 1) / m) (R₁ / m)).filter (fun n => (c / Nat.gcd c m) ∣ n),
            g n * χ (n : ZMod q)‖
      ≤ ∑ m ∈ Finset.Icc 1 F,
          ‖f m * χ (m : ZMod q) *
            ∑ n ∈ (Finset.Icc ((L₁' + m - 1) / m) (R₁ / m)).filter (fun n => (c / Nat.gcd c m) ∣ n),
              g n * χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 F,
          (B_f * ((H : ℝ) / (c : ℝ)) / L_in ^ 4) *
            ((m.divisors.card : ℝ) ^ 2 * (Nat.gcd c m : ℝ)) := Finset.sum_le_sum hterm
    _ = (B_f * ((H : ℝ) / (c : ℝ)) / L_in ^ 4) *
          ∑ m ∈ Finset.Icc 1 F, (m.divisors.card : ℝ) ^ 2 * (Nat.gcd c m : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (B_f * ((H : ℝ) / (c : ℝ)) / L_in ^ 4) *
          ((c : ℝ) ^ 3 * (F : ℝ) * (1 + Real.log (F : ℝ)) ^ 4) :=
        mul_le_mul_of_nonneg_left (sum_divisors_sq_mul_gcd_le hF hc1) (by positivity)
    _ ≤ (B_f * ((H : ℝ) / (c : ℝ)) / L_in ^ 4) *
          (L ^ 12 * (F : ℝ) * (1 + Real.log (F : ℝ)) ^ 4) := by
        gcongr
    _ = (B_f * (1 + Real.log (F : ℝ)) ^ 4 * L ^ 16 * ((F : ℝ) * (H : ℝ))) /
          ((c : ℝ) * L_in ^ 4 * L ^ 4) := by
        have hL4_ne : L ^ 4 ≠ 0 := by positivity
        field_simp [ne_of_gt hc_pos, ne_of_gt (pow_pos hLin_pos 4), hL4_ne]
    _ ≤ ((K : ℝ) * L_in ^ 4) / ((c : ℝ) * L_in ^ 4 * L ^ 4) := by
        gcongr
    _ = ((K : ℝ) / (c : ℝ)) / L ^ 4 := by
        have hLin4_ne : L_in ^ 4 ≠ 0 := by positivity
        have hL4_ne : L ^ 4 ≠ 0 := by positivity
        field_simp [ne_of_gt hc_pos, hLin4_ne, hL4_ne]

end
end Bfi47

