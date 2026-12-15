import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiLayer1Assembly

/-!
Layer 2A Part 1 (`BfiBoxSep`):
Core definitions and unconditional pure-log-power box-separation tools for Part 1 (BFI 1986,
level `4/7 - ε`, ZERO `X^η` loss):
1. `boxCenteredErrZ` and `SeparatedBoxBoundBfi`,
2. Exact link `centeredErrZ_dirConv_eq_boxCenteredErrZ`,
3. Elementary all-powers divisor moment bounds `sum_divisors_pow_div_le` and
   `sum_divisors_card_pow_le` (`∑_{n=1}^X τ(n)^k ≤ X (1 + log X)^(2^k)`),
4. Pure log-power thin AP strip bound (`thin_ap_strip_bound_tau`) and thin 2-fold modulus shell
   bound (`thin_double_shell_bound_tau`),
5. Multiplicative short-interval and dyadic partitions (`exists_short_interval_partition`,
   `exists_dyadic_interval_partition`, `sum_Icc_eq_sum_blocks`),
6. `(m, k)` hyperbola decoupling `mk_box_decomposition_bfi`.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Decoupled box centered error and main separated target `SeparatedBoxBoundBfi` -/

/-- Decoupled bilinear progression discrepancy on a pure Cartesian box `Icc M₁ M₂ × Icc K₁ K₂`
for signed residue class `a : ℤ`, with no hyperbola truncation `m * k ≤ X`. -/
def boxCenteredErrZ (a : ℤ) (d' M₁ M₂ K₁ K₂ : ℕ) (α β : ℕ → ℂ) : ℂ :=
  (∑ m ∈ Finset.Icc M₁ M₂, ∑ k ∈ Finset.Icc K₁ K₂,
    if ((d' : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then α m * β k else 0) -
  (∑ m ∈ Finset.Icc M₁ M₂, ∑ k ∈ Finset.Icc K₁ K₂,
    if Nat.Coprime (m * k) d' then α m * β k else 0) / (Nat.totient d' : ℂ)

/-- Clean separated 2-fold dyadic box target for unconditional BFI `4/7 - ε`, saving
`(log X)^A_box` with `HasLogSW K₁ ((log X)^B_L) β` and divisor-squared weights `‖α m‖ ≤ τ(m)^2`,
`‖β k‖ ≤ τ(k)^2` (ZERO `X^η` loss). -/
def SeparatedBoxBoundBfi (a : ℤ) (ε A_box B_L : ℝ) : Prop :=
  ∃ X₀ : ℝ, Real.exp 2000 ≤ X₀ ∧
    ∀ (X : ℕ), X₀ ≤ (X : ℝ) →
      ∀ (M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ),
        1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
        1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 2 * K₁ →
        (X : ℝ) ^ ((1 : ℝ) / 3 - ε / 40) ≤ (K₁ : ℝ) →
        (K₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) →
        (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
        M₂ * K₂ ≤ X →
        1 ≤ D₁ → D₁ ≤ D₂ → D₂ ≤ 2 * D₁ →
        1 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
        (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) →
        (R₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) →
        (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 5) ≤ ((D₁ * R₁ : ℕ) : ℝ) →
        ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) →
        ∀ (α β : ℕ → ℂ) (γd γr : ℕ → ℝ),
          (∀ m, m ∉ Finset.Icc M₁ M₂ → α m = 0) →
          (∀ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ≤ (m.divisors.card : ℝ) ^ 2) →
          (∀ k, k ∉ Finset.Icc K₁ K₂ → β k = 0) →
          (∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
          HasLogSW K₁ ((Real.log (X : ℝ)) ^ B_L) β →
          (∀ d, |γd d| ≤ 1) → (∀ r, |γr r| ≤ 1) →
          ‖∑ d ∈ (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs),
            ∑ r ∈ (Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs),
              (γd d * γr r : ℂ) * boxCenteredErrZ a (d * r) M₁ M₂ K₁ K₂ α β‖ ≤
            (X : ℝ) / (Real.log (X : ℝ)) ^ A_box

/-! ### 2. Exact link between `centeredErrZ` and `boxCenteredErrZ` when `M₂ * K₂ ≤ X` -/

theorem centeredErrZ_dirConv_eq_boxCenteredErrZ {a : ℤ} {X d' M₁ M₂ K₁ K₂ : ℕ}
    (hM₁ : 1 ≤ M₁) (hK₁ : 1 ≤ K₁) (hMK : M₂ * K₂ ≤ X)
    {α β : ℕ → ℂ}
    (hα : ∀ m, m ∉ Finset.Icc M₁ M₂ → α m = 0)
    (hβ : ∀ k, k ∉ Finset.Icc K₁ K₂ → β k = 0) :
    centeredErrZ a X d' (dirConv α β) = boxCenteredErrZ a d' M₁ M₂ K₁ K₂ α β := by
  have hsum_P : ∀ P : ℕ → Prop, [DecidablePred P] →
      (∑ n ∈ (Finset.Icc 1 X).filter P, dirConv α β n) =
      ∑ m ∈ Finset.Icc M₁ M₂, ∑ k ∈ Finset.Icc K₁ K₂,
        if P (m * k) then α m * β k else 0 := by
    intro P _
    have h1 : ∑ n ∈ (Finset.Icc 1 X).filter P, dirConv α β n =
        ∑ n ∈ Finset.Icc 1 X, if P n then ∑ p ∈ n.divisorsAntidiagonal, α p.1 * β p.2 else 0 := by
      rw [Finset.sum_filter]; rfl
    rw [h1]
    have h2 : ∑ n ∈ Finset.Icc 1 X,
          (if P n then ∑ p ∈ n.divisorsAntidiagonal, α p.1 * β p.2 else 0) =
        ∑ n ∈ Finset.Icc 1 X, ∑ p ∈ n.divisorsAntidiagonal,
          if P (p.1 * p.2) then α p.1 * β p.2 else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hPn : P n
      · rw [ite_eq_left hPn]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Nat.mem_divisorsAntidiagonal.mp hp).1, ite_eq_left hPn]
      · rw [ite_eq_right hPn]
        symm
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [(Nat.mem_divisorsAntidiagonal.mp hp).1, ite_eq_right hPn]
    rw [h2, ← Finset.sum_sigma (f := fun (x : Σ _ : ℕ, ℕ × ℕ) =>
      if P (x.2.1 * x.2.2) then α x.2.1 * β x.2.2 else 0)]
    have hRHS : (∑ m ∈ Finset.Icc M₁ M₂, ∑ k ∈ Finset.Icc K₁ K₂,
          if P (m * k) then α m * β k else 0) =
        ∑ q ∈ (Finset.Icc M₁ M₂) ×ˢ (Finset.Icc K₁ K₂),
          if P (q.1 * q.2) then α q.1 * β q.2 else 0 := by
      rw [Finset.sum_product]
    rw [hRHS]
    refine Finset.sum_bij_ne_zero (fun x _ _ => x.2) ?_ ?_ ?_ ?_
    · rintro ⟨n, m, k⟩ _ hne
      simp only [Finset.mem_product]
      by_contra hnot
      have hz : α m * β k = 0 := by
        by_cases hm : m ∈ Finset.Icc M₁ M₂
        · have hk : k ∉ Finset.Icc K₁ K₂ := fun hk => hnot ⟨hm, hk⟩
          rw [hβ k hk, mul_zero]
        · rw [hα m hm, zero_mul]
      apply hne; simp [hz]
    · rintro ⟨n₁, m₁, k₁⟩ hx₁ _ ⟨n₂, m₂, k₂⟩ hx₂ _ heq
      simp only at heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have h1' := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx₁).2).1
      have h2' := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx₂).2).1
      have hn : n₁ = n₂ := h1'.symm.trans h2'
      subst hn; rfl
    · rintro ⟨m, k⟩ hmk hne
      obtain ⟨hm, hk⟩ := Finset.mem_product.mp hmk
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      have hmk_pos : 1 ≤ m * k := Nat.mul_pos (by omega) (by omega)
      have hmk_le : m * k ≤ X := (Nat.mul_le_mul hm2 hk2).trans hMK
      refine ⟨⟨m * k, (m, k)⟩, ?_, hne, rfl⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hmk_pos, hmk_le⟩,
        Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.pos_iff_ne_zero.mp hmk_pos⟩⟩
    · rintro ⟨n, m, k⟩ _ _; rfl
  unfold centeredErrZ boxCenteredErrZ
  rw [hsum_P (fun n => ((d' : ℤ) ∣ ((n : ℤ) - a))), hsum_P (fun n => Nat.Coprime n d')]

theorem boxCenteredErrZ_scale {a : ℤ} {d' M₁ M₂ K₁ K₂ : ℕ} {α β : ℕ → ℂ} {c₁ c₂ : ℂ} :
    boxCenteredErrZ a d' M₁ M₂ K₁ K₂ (fun m => c₁ * α m) (fun k => c₂ * β k) =
      (c₁ * c₂) * boxCenteredErrZ a d' M₁ M₂ K₁ K₂ α β := by
  unfold boxCenteredErrZ
  have h1 : ∀ P : ℕ → Prop, [DecidablePred P] →
      (∑ m ∈ Finset.Icc M₁ M₂, ∑ k ∈ Finset.Icc K₁ K₂,
        if P (m * k) then (c₁ * α m) * (c₂ * β k) else 0) =
      (c₁ * c₂) * ∑ m ∈ Finset.Icc M₁ M₂, ∑ k ∈ Finset.Icc K₁ K₂,
        if P (m * k) then α m * β k else 0 := by
    intro P _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [h1 (fun n => ((d' : ℤ) ∣ ((n : ℤ) - a))), h1 (fun n => Nat.Coprime n d')]
  ring

/-! ### 3. Elementary divisor-power moment bounds `∑ τ(n)^k ≤ X (1 + log X)^(2^k)` -/

theorem card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro d hd
    have hdvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    let d₁ : ℕ := Nat.gcd d a
    let d₂ : ℕ := d / d₁
    have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
    have hd₁_dvd_d : d₁ ∣ d := Nat.gcd_dvd_left d a
    have hd₁_dvd_a : d₁ ∣ a := Nat.gcd_dvd_right d a
    have hmul_d : d₁ * d₂ = d := Nat.mul_div_cancel' hd₁_dvd_d
    have hcop : Nat.Coprime d₂ (a / d₁) := Nat.coprime_div_gcd_div_gcd hd₁_pos
    have hd₂_dvd_ab : d₂ ∣ (a / d₁) * b := by
      have h1 : d₁ * d₂ ∣ d₁ * ((a / d₁) * b) := by
        rw [hmul_d, ← mul_assoc, Nat.mul_div_cancel' hd₁_dvd_a]; exact hdvd
      exact (mul_dvd_mul_iff_left hd₁_pos.ne').mp h1
    have hd₂_dvd_b : d₂ ∣ b := hcop.dvd_of_dvd_mul_left hd₂_dvd_ab
    exact Finset.mem_image.mpr ⟨(d₁, d₂),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁_dvd_a, ha⟩,
        Nat.mem_divisors.mpr ⟨hd₂_dvd_b, hb⟩⟩, hmul_d⟩
  calc (a * b).divisors.card
      ≤ ((a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2)).card := Finset.card_le_card hsub
    _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_image_le
    _ = a.divisors.card * b.divisors.card := Finset.card_product _ _

theorem card_divisorsAntidiagonal_eq (n : ℕ) :
    n.divisorsAntidiagonal.card = n.divisors.card := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  let emb : ℕ ↪ ℕ × ℕ := ⟨fun d => (d, n / d), fun _ _ h => congrArg Prod.fst h⟩
  rw [← Finset.card_map emb]
  congr 1; ext p
  simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_map, Nat.mem_divisors]
  constructor
  · rintro ⟨hmul, hne⟩
    have hp1_pos : 0 < p.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hmul; exact hne hmul.symm
    exact ⟨p.1, ⟨⟨p.2, hmul.symm⟩, hne⟩,
      Prod.ext rfl (show n / p.1 = p.2 by rw [← hmul, Nat.mul_div_cancel_left _ hp1_pos])⟩
  · rintro ⟨d, ⟨hdvd, hne⟩, rfl⟩
    exact ⟨Nat.mul_div_cancel' hdvd, hne⟩

/-- Harmonic divisor moment bound: `∑_{n=1}^X τ(n)^k / n ≤ (1 + log X)^(2^k)` for all `k : ℕ`. -/
theorem sum_divisors_pow_div_le (k X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ k / (n : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ (2 ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, pow_one]
    exact harmonic_sum_le_one_add_log hX
  | succ k ih =>
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    have hexp : ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ (k + 1) / (n : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 X, ∑ p ∈ n.divisorsAntidiagonal,
          ((p.1.divisors.card : ℝ) ^ k / (p.1 : ℝ)) * ((p.2.divisors.card : ℝ) ^ k / (p.2 : ℝ)) := by
      refine Finset.sum_le_sum fun n _ => ?_
      have h1 : (n.divisors.card : ℝ) ^ (k + 1) / (n : ℝ) =
          ∑ _p ∈ n.divisorsAntidiagonal, (n.divisors.card : ℝ) ^ k / (n : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_divisorsAntidiagonal_eq, pow_succ]; ring
      rw [h1]
      refine Finset.sum_le_sum fun p hp => ?_
      have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hdiv_le : (n.divisors.card : ℝ) ≤ (p.1.divisors.card : ℝ) * (p.2.divisors.card : ℝ) := by
        rw [← hmul]; exact_mod_cast card_divisors_mul_le p.1 p.2
      have hpow : (n.divisors.card : ℝ) ^ k ≤ (p.1.divisors.card : ℝ) ^ k * (p.2.divisors.card : ℝ) ^ k := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_le k
      have hcast : (n : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by exact_mod_cast hmul.symm
      rw [hcast, div_mul_div_comm]
      exact div_le_div_of_nonneg_right hpow (by positivity)
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 X : Set ℕ) Nat.divisorsAntidiagonal := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro p hpa hpb
      exact hab ((Nat.mem_divisorsAntidiagonal.mp hpa).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hpb).1)
    have hsub : (Finset.Icc 1 X).biUnion Nat.divisorsAntidiagonal ⊆ Finset.Icc 1 X ×ˢ Finset.Icc 1 X := by
      intro p hp
      obtain ⟨n, hn, hpn⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hpn
      have hnX : n ≤ X := (Finset.mem_Icc.mp hn).2
      have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hmul; exact hn0 hmul.symm
      have hp2 : 1 ≤ p.2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; exact hn0 hmul.symm
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp1, (Nat.le_mul_of_pos_right p.1 hp2).trans (hmul.le.trans hnX)⟩,
         Finset.mem_Icc.mpr ⟨hp2, (Nat.le_mul_of_pos_left p.2 hp1).trans (hmul.le.trans hnX)⟩⟩
    have hsq : ∑ n ∈ Finset.Icc 1 X, ∑ p ∈ n.divisorsAntidiagonal,
          ((p.1.divisors.card : ℝ) ^ k / (p.1 : ℝ)) * ((p.2.divisors.card : ℝ) ^ k / (p.2 : ℝ)) ≤
        (∑ a ∈ Finset.Icc 1 X, (a.divisors.card : ℝ) ^ k / (a : ℝ)) ^ 2 := by
      rw [← Finset.sum_biUnion hdisj]
      calc _ ≤ ∑ p ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 X,
              ((p.1.divisors.card : ℝ) ^ k / (p.1 : ℝ)) * ((p.2.divisors.card : ℝ) ^ k / (p.2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (∑ a ∈ Finset.Icc 1 X, (a.divisors.card : ℝ) ^ k / (a : ℝ)) ^ 2 := by
            rw [Finset.sum_product, sq, Finset.sum_mul_sum]
    calc ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ (k + 1) / (n : ℝ)
        ≤ (∑ a ∈ Finset.Icc 1 X, (a.divisors.card : ℝ) ^ k / (a : ℝ)) ^ 2 := hexp.trans hsq
      _ ≤ ((1 + Real.log (X : ℝ)) ^ (2 ^ k)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) ih 2
      _ = (1 + Real.log (X : ℝ)) ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]

/-- Elementary divisor moment bound: `∑_{n=1}^X τ(n)^k ≤ X * (1 + log X)^(2^k)` for all `k : ℕ`. -/
theorem sum_divisors_card_pow_le (k : ℕ) :
    ∀ X : ℕ, 1 ≤ X →
      ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ k ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) ^ (2 ^ k) := by
  induction k with
  | zero =>
    intro X hX
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    simp only [pow_zero, pow_one, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    exact le_mul_of_one_le_right (Nat.cast_nonneg X) (by linarith)
  | succ k ih =>
    intro X hX
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 X : Set ℕ) Nat.divisorsAntidiagonal := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro p hpa hpb
      exact hab ((Nat.mem_divisorsAntidiagonal.mp hpa).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hpb).1)
    let S_hyp : Finset (ℕ × ℕ) := (Finset.Icc 1 X).biUnion fun d => (Finset.Icc 1 (X / d)).image fun m => (d, m)
    have hsub : (Finset.Icc 1 X).biUnion Nat.divisorsAntidiagonal ⊆ S_hyp := by
      intro p hp
      obtain ⟨n, hn, hpn⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hpn
      have hnX : n ≤ X := (Finset.mem_Icc.mp hn).2
      have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hmul; exact hn0 hmul.symm
      have hp2 : 1 ≤ p.2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; exact hn0 hmul.symm
      have hp1X : p.1 ≤ X := (Nat.le_mul_of_pos_right p.1 hp2).trans (hmul.le.trans hnX)
      have hp2_le : p.2 ≤ X / p.1 := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, hmul]; exact hnX)
      exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_Icc.mpr ⟨hp1, hp1X⟩,
        Finset.mem_image.mpr ⟨p.2, Finset.mem_Icc.mpr ⟨hp2, hp2_le⟩, rfl⟩⟩
    have hdisj_hyp : Set.PairwiseDisjoint (Finset.Icc 1 X : Set ℕ)
        (fun d => (Finset.Icc 1 (X / d)).image fun m => (d, m)) := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro p hpa hpb
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpa
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hpb
      exact hab (congrArg Prod.fst heq).symm
    have hstep1 : ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ (k + 1) ≤
        ∑ d ∈ Finset.Icc 1 X, (d.divisors.card : ℝ) ^ k *
          ∑ m ∈ Finset.Icc 1 (X / d), (m.divisors.card : ℝ) ^ k := by
      have h1 : ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ (k + 1) ≤
          ∑ n ∈ Finset.Icc 1 X, ∑ p ∈ n.divisorsAntidiagonal,
            (p.1.divisors.card : ℝ) ^ k * (p.2.divisors.card : ℝ) ^ k := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hEq : (n.divisors.card : ℝ) ^ (k + 1) =
            ∑ _p ∈ n.divisorsAntidiagonal, (n.divisors.card : ℝ) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul, card_divisorsAntidiagonal_eq, pow_succ]; ring
        rw [hEq]
        refine Finset.sum_le_sum fun p hp => ?_
        have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hdiv_le : (n.divisors.card : ℝ) ≤ (p.1.divisors.card : ℝ) * (p.2.divisors.card : ℝ) := by
          rw [← hmul]; exact_mod_cast card_divisors_mul_le p.1 p.2
        rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_le k
      refine h1.trans ?_
      rw [← Finset.sum_biUnion hdisj]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans_eq ?_
      dsimp only [S_hyp]
      rw [Finset.sum_biUnion hdisj_hyp]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h), Finset.mul_sum]
    have hstep2 : ∑ d ∈ Finset.Icc 1 X, (d.divisors.card : ℝ) ^ k *
          ∑ m ∈ Finset.Icc 1 (X / d), (m.divisors.card : ℝ) ^ k ≤
        (X : ℝ) * (1 + Real.log (X : ℝ)) ^ (2 ^ k) *
          ∑ d ∈ Finset.Icc 1 X, (d.divisors.card : ℝ) ^ k / (d : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hd1, hdX⟩ := Finset.mem_Icc.mp hd
      have hXd1 : 1 ≤ X / d := Nat.div_pos hdX (by omega)
      have hXd_le : X / d ≤ X := Nat.div_le_self X d
      have hlog_le : Real.log ((X / d : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast hXd1) (by exact_mod_cast hXd_le)
      have hdiv_real : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) :=
        (le_div_iff₀ (by exact_mod_cast hd1 : (0 : ℝ) < (d : ℝ))).mpr (by exact_mod_cast Nat.div_mul_le_self X d)
      have hinner : ∑ m ∈ Finset.Icc 1 (X / d), (m.divisors.card : ℝ) ^ k ≤
          ((X : ℝ) / (d : ℝ)) * (1 + Real.log (X : ℝ)) ^ (2 ^ k) := by
        refine (ih (X / d) hXd1).trans ?_
        have hlogd_nn : 0 ≤ 1 + Real.log ((X / d : ℕ) : ℝ) := by
          have := Real.log_nonneg (by exact_mod_cast hXd1 : (1 : ℝ) ≤ ((X / d : ℕ) : ℝ)); linarith
        exact mul_le_mul hdiv_real (pow_le_pow_left₀ hlogd_nn (by linarith) (2 ^ k)) (by positivity) (by positivity)
      calc (d.divisors.card : ℝ) ^ k * ∑ m ∈ Finset.Icc 1 (X / d), (m.divisors.card : ℝ) ^ k
          ≤ (d.divisors.card : ℝ) ^ k * (((X : ℝ) / (d : ℝ)) * (1 + Real.log (X : ℝ)) ^ (2 ^ k)) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (X : ℝ) * (1 + Real.log (X : ℝ)) ^ (2 ^ k) * ((d.divisors.card : ℝ) ^ k / (d : ℝ)) := by ring
    calc ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ (k + 1)
        ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) ^ (2 ^ k) *
            ∑ d ∈ Finset.Icc 1 X, (d.divisors.card : ℝ) ^ k / (d : ℝ) := hstep1.trans hstep2
      _ ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) ^ (2 ^ k) * (1 + Real.log (X : ℝ)) ^ (2 ^ k) :=
          mul_le_mul_of_nonneg_left (sum_divisors_pow_div_le k X hX) (by positivity)
      _ = (X : ℝ) * (1 + Real.log (X : ℝ)) ^ (2 ^ (k + 1)) := by
          rw [mul_assoc, ← pow_add, pow_succ, mul_two]

/-! ### 4. Pure log-power thin AP strip and thin 2-fold modulus shell bounds (ZERO `X^η` loss) -/

/-- Cardinality of an arithmetic progression `((d : ℤ) ∣ (n : ℤ) - a)` inside `Icc L R`. -/
theorem card_Icc_filter_int_dvd_le (L R d : ℕ) (a : ℤ) (hd : 1 ≤ d) :
    ((Finset.Icc L R).filter (fun n : ℕ => ((d : ℤ) ∣ ((n : ℤ) - a)))).card ≤ (R - L) / d + 1 := by
  by_cases hLR : R < L
  · have : Finset.Icc L R = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.filter_empty, Finset.card_empty]; exact Nat.zero_le _
  push Not at hLR
  let S := (Finset.Icc L R).filter (fun n : ℕ => ((d : ℤ) ∣ ((n : ℤ) - a)))
  have hinj : Set.InjOn (fun n : ℕ => (n - L) / d) ↑S := by
    intro n₁ hn₁ n₂ hn₂ hdiv
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1
    have hd1 : (d : ℤ) ∣ ((n₁ : ℤ) - a) := (Finset.mem_filter.mp hn₁).2
    have hd2 : (d : ℤ) ∣ ((n₂ : ℤ) - a) := (Finset.mem_filter.mp hn₂).2
    have hsub_dvd : (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) := by
      have : (n₁ : ℤ) - (n₂ : ℤ) = ((n₁ : ℤ) - a) - ((n₂ : ℤ) - a) := by ring
      rw [this]; exact dvd_sub hd1 hd2
    have hmod_sub : (n₁ - L) % d = (n₂ - L) % d := by
      have heqZ : ((n₁ - L : ℕ) : ℤ) - ((n₂ - L : ℕ) : ℤ) = (n₁ : ℤ) - (n₂ : ℤ) := by omega
      have hmodZ : ((n₂ - L : ℕ) : ℤ) ≡ ((n₁ - L : ℕ) : ℤ) [ZMOD d] :=
        Int.modEq_iff_dvd.mpr (by rw [heqZ]; exact hsub_dvd)
      exact (by exact_mod_cast hmodZ : (n₂ - L) % d = (n₁ - L) % d).symm
    dsimp only at hdiv
    have hsub_eq : n₁ - L = n₂ - L := by
      calc n₁ - L = d * ((n₁ - L) / d) + (n₁ - L) % d := (Nat.div_add_mod _ d).symm
        _ = d * ((n₂ - L) / d) + (n₂ - L) % d := by rw [hdiv, hmod_sub]
        _ = n₂ - L := Nat.div_add_mod _ d
    omega
  have hsub : S.image (fun n => (n - L) / d) ⊆ Finset.range ((R - L) / d + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
    have hnR := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  calc S.card = (S.image (fun n => (n - L) / d)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range ((R - L) / d + 1)).card := Finset.card_le_card hsub
    _ = (R - L) / d + 1 := Finset.card_range _

private theorem rpow_10_2_le_12 {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ 10 * v ^ 2 ≤ u ^ 12 + v ^ 12 := by
  rcases le_total u v with h | h
  · have h1 : u ^ 10 * v ^ 2 ≤ v ^ 10 * v ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu h 10) (by positivity)
    have h2 : v ^ 10 * v ^ 2 = v ^ 12 := by ring
    linarith [pow_nonneg hu 12]
  · have h1 : u ^ 10 * v ^ 2 ≤ u ^ 10 * u ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv h 2) (by positivity)
    have h2 : u ^ 10 * u ^ 2 = u ^ 12 := by ring
    linarith [pow_nonneg hv 12]

private theorem sum_le_sqrt_card_mul_sqrt_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ≤ Real.sqrt (s.card : ℝ) * Real.sqrt (∑ i ∈ s, (f i) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have h1 := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (Finset.sum_nonneg hf), Real.sqrt_mul (Nat.cast_nonneg s.card)] at h1
  exact h1

set_option maxHeartbeats 600000 in
/-- Pure log-power thin AP strip bound for divisor-bounded functions (`‖F n‖ ≤ τ(n)^5`),
using sum-swap + Cauchy–Schwarz + `sum_divisors_card_pow_le` (ZERO `X^η` loss). -/
theorem thin_ap_strip_bound_tau {a : ℤ} {X Q L R : ℕ}
    (hX : 2 ≤ X) (hQ : 1 ≤ Q) (hQX : Q ≤ X) (hL : 1 ≤ L) (hLR : L ≤ R) (hRX : R ≤ X)
    (haL : a.natAbs < L)
    {F : ℕ → ℂ} {w : ℕ → ℝ}
    (hFsupp : ∀ n, n ∉ Finset.Icc L R → F n = 0)
    (hFnorm : ∀ n ∈ Finset.Icc L R, ‖F n‖ ≤ (n.divisors.card : ℝ) ^ 5)
    (hw : ∀ d, |w d| ≤ 1) :
    ‖∑ d' ∈ (Finset.Icc 1 Q).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
        (w d' : ℂ) * centeredErrZ a X d' F‖ ≤
      6 * Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt ((X + a.natAbs : ℕ) : ℝ) *
        (1 + Real.log ((X + a.natAbs : ℕ) : ℝ)) ^ 2048 := by
  let M_a : ℕ := X + a.natAbs
  have hMa1 : 1 ≤ M_a := by dsimp only [M_a]; omega
  have hX_le_Ma : X ≤ M_a := by dsimp only [M_a]; omega
  have hlogMa_nn : 0 ≤ Real.log (M_a : ℝ) := Real.log_nonneg (by exact_mod_cast hMa1)
  have h1logMa : 1 ≤ 1 + Real.log (M_a : ℝ) := by linarith
  have hlogX_le : Real.log (X : ℝ) ≤ Real.log (M_a : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) (by exact_mod_cast hX_le_Ma)
  -- Step 1: Split `centeredErrZ` into progression sum + main-term sum and apply triangle inequality.
  let S_d := (Finset.Icc 1 Q).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs)
  have htri : ‖∑ d' ∈ S_d, (w d' : ℂ) * centeredErrZ a X d' F‖ ≤
      (∑ d' ∈ Finset.Icc 1 Q, ∑ n ∈ (Finset.Icc L R).filter (fun n : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a))),
        (n.divisors.card : ℝ) ^ 5) +
      (∑ d' ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient d' : ℝ)) *
        (∑ n ∈ Finset.Icc L R, (n.divisors.card : ℝ) ^ 5) := by
    have hpt : ∀ d' ∈ S_d,
        ‖(w d' : ℂ) * centeredErrZ a X d' F‖ ≤
          (∑ n ∈ (Finset.Icc L R).filter (fun n : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a))),
            (n.divisors.card : ℝ) ^ 5) +
          ((1 : ℝ) / (Nat.totient d' : ℝ)) * (∑ n ∈ Finset.Icc L R, (n.divisors.card : ℝ) ^ 5) := by
      intro d' hd'
      have hd1 : 1 ≤ d' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd').1).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right (hw d') (norm_nonneg _)).trans ?_
      rw [one_mul]; unfold centeredErrZ
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · have heq : ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a))), F n =
            ∑ n ∈ (Finset.Icc L R).filter (fun n : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a))), F n := by
          symm
          refine Finset.sum_subset_zero_on_sdiff ?_ (fun n hn => hFsupp n (fun hLR' => ?_)) (fun _ _ => rfl)
          · intro n hn
            have h1 := Finset.mem_filter.mp hn
            have hI := Finset.mem_Icc.mp h1.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1.2⟩
          · exact (Finset.mem_sdiff.mp hn).2 (Finset.mem_filter.mpr ⟨hLR', (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2⟩)
        rw [heq]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => hFnorm n (Finset.mem_filter.mp hn).1)
      · rw [norm_div, Complex.norm_natCast, div_eq_mul_inv, mul_comm, ← one_div]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have heq : ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n d'), F n =
            ∑ n ∈ (Finset.Icc L R).filter (fun n : ℕ => Nat.Coprime n d'), F n := by
          symm
          refine Finset.sum_subset_zero_on_sdiff ?_ (fun n hn => hFsupp n (fun hLR' => ?_)) (fun _ _ => rfl)
          · intro n hn
            have h1 := Finset.mem_filter.mp hn
            have hI := Finset.mem_Icc.mp h1.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1.2⟩
          · exact (Finset.mem_sdiff.mp hn).2 (Finset.mem_filter.mpr ⟨hLR', (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2⟩)
        rw [heq]
        exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn => hFnorm n (Finset.mem_filter.mp hn).1).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity))
    calc ‖∑ d' ∈ S_d, (w d' : ℂ) * centeredErrZ a X d' F‖
        ≤ ∑ d' ∈ S_d, ‖(w d' : ℂ) * centeredErrZ a X d' F‖ := norm_sum_le _ _
      _ ≤ ∑ d' ∈ S_d, ((∑ n ∈ (Finset.Icc L R).filter (fun n : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a))),
            (n.divisors.card : ℝ) ^ 5) +
            ((1 : ℝ) / (Nat.totient d' : ℝ)) * (∑ n ∈ Finset.Icc L R, (n.divisors.card : ℝ) ^ 5)) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ d' ∈ Finset.Icc 1 Q, ((∑ n ∈ (Finset.Icc L R).filter (fun n : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a))),
            (n.divisors.card : ℝ) ^ 5) +
            ((1 : ℝ) / (Nat.totient d' : ℝ)) * (∑ n ∈ Finset.Icc L R, (n.divisors.card : ℝ) ^ 5)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (by
            exact add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)))
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul]
  -- Step 2: Bound progression double sum by swapping `d'` and `n`, then Cauchy–Schwarz.
  have hProg : ∑ d' ∈ Finset.Icc 1 Q,
        ∑ n ∈ (Finset.Icc L R).filter (fun n : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a))),
          (n.divisors.card : ℝ) ^ 5 ≤
      2 * Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) *
        (1 + Real.log (M_a : ℝ)) ^ 2048 := by
    have hswap : ∑ d' ∈ Finset.Icc 1 Q,
          ∑ n ∈ (Finset.Icc L R).filter (fun n : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a))),
            (n.divisors.card : ℝ) ^ 5 ≤
        ∑ n ∈ Finset.Icc L R,
          (n.divisors.card : ℝ) ^ 5 * (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun n hn => ?_
      have hnL : L ≤ n := (Finset.mem_Icc.mp hn).1
      have hna_pos : 0 < (n : ℤ) - a := by omega
      have hna_ne : ((n : ℤ) - a).natAbs ≠ 0 := by omega
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsub : (Finset.Icc 1 Q).filter (fun d' : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a))) ⊆
          (((n : ℤ) - a).natAbs).divisors := by
        intro d' hd'
        have hdvdZ : (d' : ℤ) ∣ ((n : ℤ) - a) := (Finset.mem_filter.mp hd').2
        exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvdZ), hna_ne⟩
      exact Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hcs := sum_le_sqrt_card_mul_sqrt_sq (Finset.Icc L R)
      (fun n => (n.divisors.card : ℝ) ^ 5 * (((((n : ℤ) - a).natAbs).divisors.card : ℝ)))
      (fun _ _ => by positivity)
    have hcardLR : (Finset.Icc L R).card = R - L + 1 := by rw [Nat.card_Icc]; omega
    rw [hcardLR] at hcs
    have hsq_bound : ∑ n ∈ Finset.Icc L R,
          ((n.divisors.card : ℝ) ^ 5 * (((((n : ℤ) - a).natAbs).divisors.card : ℝ))) ^ 2 ≤
        2 * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
      have h1 : ∑ n ∈ Finset.Icc L R,
            ((n.divisors.card : ℝ) ^ 5 * (((((n : ℤ) - a).natAbs).divisors.card : ℝ))) ^ 2 ≤
          (∑ n ∈ Finset.Icc L R, (n.divisors.card : ℝ) ^ 12) +
          (∑ n ∈ Finset.Icc L R, (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) ^ 12) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun n _ => ?_
        have heq : ((n.divisors.card : ℝ) ^ 5 * (((((n : ℤ) - a).natAbs).divisors.card : ℝ))) ^ 2 =
            (n.divisors.card : ℝ) ^ 10 * (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) ^ 2 := by ring
        rw [heq]; exact rpow_10_2_le_12 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h2 : ∑ n ∈ Finset.Icc L R, (n.divisors.card : ℝ) ^ 12 ≤
          (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
        have hsub : Finset.Icc L R ⊆ Finset.Icc 1 M_a := fun n hn =>
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hn).1; omega,
            by have := (Finset.mem_Icc.mp hn).2; dsimp only [M_a]; omega⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (by simpa [show (2 : ℕ) ^ 12 = 4096 by norm_num] using sum_divisors_card_pow_le 12 M_a hMa1)
      have h3 : ∑ n ∈ Finset.Icc L R, (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) ^ 12 ≤
          (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
        have hinj : Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs) ↑(Finset.Icc L R) := by
          intro n₁ hn₁ n₂ hn₂ heq
          dsimp only at heq
          have h1' := (Finset.mem_Icc.mp hn₁).1
          have h2' := (Finset.mem_Icc.mp hn₂).1
          omega
        have hsub : (Finset.Icc L R).image (fun n : ℕ => ((n : ℤ) - a).natAbs) ⊆ Finset.Icc 1 M_a := by
          intro m hm
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
          have h1' := Finset.mem_Icc.mp hn
          exact Finset.mem_Icc.mpr ⟨by omega, by dsimp only [M_a]; omega⟩
        rw [← Finset.sum_image hinj (f := fun m => (m.divisors.card : ℝ) ^ 12)]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (by simpa [show (2 : ℕ) ^ 12 = 4096 by norm_num] using sum_divisors_card_pow_le 12 M_a hMa1)
      exact h1.trans (by
        calc _ ≤ (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 + (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
              exact add_le_add h2 h3
          _ = 2 * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
              rw [← two_mul, mul_assoc])
    have hsqrt_sq : Real.sqrt (∑ n ∈ Finset.Icc L R,
          ((n.divisors.card : ℝ) ^ 5 * (((((n : ℤ) - a).natAbs).divisors.card : ℝ))) ^ 2) ≤
        2 * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048 := by
      calc _ ≤ Real.sqrt (2 * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096) := Real.sqrt_le_sqrt hsq_bound
        _ = Real.sqrt (2 * (M_a : ℝ)) * Real.sqrt (((1 + Real.log (M_a : ℝ)) ^ 2048) ^ 2) := by
            rw [Real.sqrt_mul (by positivity), show (4096 : ℕ) = 2048 * 2 by norm_num, pow_mul]
        _ = Real.sqrt 2 * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048 := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
        _ ≤ 2 * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048 := by
            have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
            gcongr
    calc ∑ d' ∈ Finset.Icc 1 Q, _
        ≤ Real.sqrt ((R - L + 1 : ℕ) : ℝ) *
            (2 * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048) :=
          hswap.trans (hcs.trans (mul_le_mul_of_nonneg_left hsqrt_sq (Real.sqrt_nonneg _)))
      _ = 2 * Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) *
            (1 + Real.log (M_a : ℝ)) ^ 2048 :=
          (fun P : ℝ => by ring : ∀ P : ℝ, Real.sqrt ((R - L + 1 : ℕ) : ℝ) * (2 * Real.sqrt (M_a : ℝ) * P) =
            2 * Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * P) _
  -- Step 3: Bound main-term sum via `sum_inv_totient_le` and Cauchy–Schwarz.
  have hMain : (∑ d' ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient d' : ℝ)) *
        (∑ n ∈ Finset.Icc L R, (n.divisors.card : ℝ) ^ 5) ≤
      Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048 := by
    have hphi : ∑ d' ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient d' : ℝ) ≤ (1 + Real.log (M_a : ℝ)) ^ 2 := by
      refine (sum_inv_totient_le hQ).trans ?_
      have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
      have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log (M_a : ℝ) :=
        Real.log_le_log (by exact_mod_cast hQ) (by exact_mod_cast hQX.trans hX_le_Ma)
      exact pow_le_pow_left₀ (by linarith only [hlogQ_nn]) (by linarith only [hlogQ_le]) 2
    have hcs := sum_le_sqrt_card_mul_sqrt_sq (Finset.Icc L R)
      (fun n => (n.divisors.card : ℝ) ^ 5) (fun _ _ => by positivity)
    have hcardLR : (Finset.Icc L R).card = R - L + 1 := by rw [Nat.card_Icc]; omega
    rw [hcardLR] at hcs
    have hsq10 : ∑ n ∈ Finset.Icc L R, ((n.divisors.card : ℝ) ^ 5) ^ 2 ≤
        (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 1024 := by
      have hsub : Finset.Icc L R ⊆ Finset.Icc 1 M_a := fun n hn =>
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hn).1; omega,
          by have := (Finset.mem_Icc.mp hn).2; dsimp only [M_a]; omega⟩
      calc ∑ n ∈ Finset.Icc L R, ((n.divisors.card : ℝ) ^ 5) ^ 2
          = ∑ n ∈ Finset.Icc L R, (n.divisors.card : ℝ) ^ 10 :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ n ∈ Finset.Icc 1 M_a, (n.divisors.card : ℝ) ^ 10 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 1024 := by
            simpa [show (2 : ℕ) ^ 10 = 1024 by norm_num] using sum_divisors_card_pow_le 10 M_a hMa1
    have hsqrt10 : Real.sqrt (∑ n ∈ Finset.Icc L R, ((n.divisors.card : ℝ) ^ 5) ^ 2) ≤
        Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 512 := by
      calc _ ≤ Real.sqrt ((M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 1024) := Real.sqrt_le_sqrt hsq10
        _ = Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 512 := by
            rw [Real.sqrt_mul (Nat.cast_nonneg M_a), show (1024 : ℕ) = 512 * 2 by norm_num,
              pow_mul, Real.sqrt_sq (by positivity)]
    have hpow_le : (1 + Real.log (M_a : ℝ)) ^ 514 ≤ (1 + Real.log (M_a : ℝ)) ^ 2048 :=
      pow_le_pow_right₀ h1logMa (by norm_num)
    calc (∑ d' ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient d' : ℝ)) *
          (∑ n ∈ Finset.Icc L R, (n.divisors.card : ℝ) ^ 5)
        ≤ (1 + Real.log (M_a : ℝ)) ^ 2 *
            (Real.sqrt ((R - L + 1 : ℕ) : ℝ) * (Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 512)) :=
          mul_le_mul hphi (hcs.trans (mul_le_mul_of_nonneg_left hsqrt10 (Real.sqrt_nonneg _)))
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 514 := by
          rw [show (514 : ℕ) = 2 + 512 by norm_num, pow_add]
          exact (fun P Q : ℝ => by ring : ∀ P Q : ℝ,
            P * (Real.sqrt ((R - L + 1 : ℕ) : ℝ) * (Real.sqrt (M_a : ℝ) * Q)) =
            Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * (P * Q)) _ _
      _ ≤ Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048 := by gcongr
  have hcomb : 2 * Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048 +
      Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048 ≤
      6 * Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048 :=
    (fun (P : ℝ) (hP : 0 ≤ P) => by
      have hnn : 0 ≤ Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * P := by positivity
      linarith only [hnn, show 2 * Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * P +
        Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * P =
        3 * (Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * P) by ring,
        show 6 * Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * P =
        6 * (Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * P) by ring] :
      ∀ P : ℝ, 0 ≤ P →
        2 * Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * P +
        Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * P ≤
        6 * Real.sqrt ((R - L + 1 : ℕ) : ℝ) * Real.sqrt (M_a : ℝ) * P) _ (by positivity)
  exact htri.trans ((add_le_add hProg hMain).trans hcomb)

set_option maxHeartbeats 800000 in
/-- Pure log-power thin 2-fold modulus shell bound for `U ≤ d * r ≤ V` (`V ≤ 2 * U ≤ 2 * X`)
and `‖F n‖ ≤ τ(n)^5` (ZERO `X^η` loss). -/
theorem thin_double_shell_bound_tau {a : ℤ} {X U V : ℕ}
    (hX : 2 ≤ X) (hU : 1 ≤ U) (hUV : U ≤ V) (hV2U : V ≤ 2 * U) (hVX : V ≤ X)
    {F : ℕ → ℂ} (hF : ∀ n ∈ Finset.Icc 1 X, ‖F n‖ ≤ (n.divisors.card : ℝ) ^ 5)
    {S_dbl : Finset (ℕ × ℕ)} (hS : ∀ p ∈ S_dbl, p.1 * p.2 ∈ Finset.Icc U V)
    {γd γr : ℕ → ℝ} (hd : ∀ d, |γd d| ≤ 1) (hr : ∀ r, |γr r| ≤ 1) :
    ‖∑ p ∈ S_dbl, (γd p.1 * γr p.2 : ℂ) * centeredErrZ a X (p.1 * p.2) F‖ ≤
      16 * (((V - U + 1 : ℕ) : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 4) * ((X + a.natAbs : ℕ) : ℝ) *
        (1 + Real.log ((X + a.natAbs : ℕ) : ℝ)) ^ 2060 +
      (V : ℝ) * (a.natAbs.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) ^ 2 := by
  let M_a : ℕ := X + a.natAbs
  have hMa1 : 1 ≤ M_a := by dsimp only [M_a]; omega
  have hX_le_Ma : X ≤ M_a := by dsimp only [M_a]; omega
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hlogMa_nn : 0 ≤ Real.log (M_a : ℝ) := Real.log_nonneg (by exact_mod_cast hMa1)
  have h1logMa : 1 ≤ 1 + Real.log (M_a : ℝ) := by linarith
  have hlogX_le : Real.log (X : ℝ) ≤ Real.log (M_a : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) (by exact_mod_cast hX_le_Ma)
  have hlogV_le : Real.log (V : ℝ) ≤ Real.log (M_a : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < V)) (by exact_mod_cast hVX.trans hX_le_Ma)
  -- Step 1: Group by fiber `q = p.1 * p.2 ∈ Icc U V` (each fiber has card ≤ τ(q)).
  have hfib := Finset.sum_fiberwise_of_maps_to (s := S_dbl) (t := Finset.Icc U V)
    (g := fun p : ℕ × ℕ => p.1 * p.2)
    (f := fun p : ℕ × ℕ => (γd p.1 * γr p.2 : ℂ) * centeredErrZ a X (p.1 * p.2) F) hS
  rw [← hfib]
  have hcard_fib : ∀ q ∈ Finset.Icc U V,
      ((S_dbl.filter (fun p => p.1 * p.2 = q)).card : ℝ) ≤ (q.divisors.card : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := hU.trans (Finset.mem_Icc.mp hq).1
    have hinj : Set.InjOn Prod.fst ((S_dbl.filter (fun p => p.1 * p.2 = q) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ hfst
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hp1_pos : 0 < p₁.1 := by
        by_contra h0
        have hp0 : p₁.1 = 0 := by omega
        rw [hp0, zero_mul] at h1; omega
      exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left hp1_pos (by rw [h1, ← h2, hfst]))
    have hsub : (S_dbl.filter (fun p => p.1 * p.2 = q)).image Prod.fst ⊆ q.divisors := by
      intro d hd'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd'
      exact Nat.mem_divisors.mpr ⟨⟨p.2, (Finset.mem_filter.mp hp).2.symm⟩, by omega⟩
    exact_mod_cast ((Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hsub))
  have hgroup : ‖∑ q ∈ Finset.Icc U V, ∑ p ∈ S_dbl.filter (fun p => p.1 * p.2 = q),
        (γd p.1 * γr p.2 : ℂ) * centeredErrZ a X (p.1 * p.2) F‖ ≤
      ∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) * ‖centeredErrZ a X q F‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    calc ‖∑ p ∈ S_dbl.filter (fun p => p.1 * p.2 = q), _‖
        ≤ ∑ p ∈ S_dbl.filter (fun p => p.1 * p.2 = q),
            ‖(γd p.1 * γr p.2 : ℂ) * centeredErrZ a X (p.1 * p.2) F‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ S_dbl.filter (fun p => p.1 * p.2 = q), ‖centeredErrZ a X q F‖ := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
          have hg1 : |γd p.1| * |γr p.2| ≤ 1 :=
            (mul_le_mul (hd p.1) (hr p.2) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          exact (mul_le_mul_of_nonneg_right hg1 (norm_nonneg _)).trans_eq (one_mul _)
      _ = ((S_dbl.filter (fun p => p.1 * p.2 = q)).card : ℝ) * ‖centeredErrZ a X q F‖ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q.divisors.card : ℝ) * ‖centeredErrZ a X q F‖ :=
          mul_le_mul_of_nonneg_right (hcard_fib q hq) (norm_nonneg _)
  -- Step 2: Bound `∑_{q ∈ Icc U V} τ(q)^2` via Cauchy–Schwarz + `sum_divisors_card_pow_le 4`.
  have htau2_UV : ∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) ^ 2 ≤
      2 * Real.sqrt (((V - U + 1 : ℕ) : ℝ) * (U : ℝ)) * (1 + Real.log (M_a : ℝ)) ^ 8 := by
    have hcs := sum_le_sqrt_card_mul_sqrt_sq (Finset.Icc U V)
      (fun q => (q.divisors.card : ℝ) ^ 2) (fun _ _ => by positivity)
    have hcard : (Finset.Icc U V).card = V - U + 1 := by rw [Nat.card_Icc]; omega
    rw [hcard] at hcs
    have h4 : ∑ q ∈ Finset.Icc U V, ((q.divisors.card : ℝ) ^ 2) ^ 2 ≤
        2 * (U : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 16 := by
      have hsub : Finset.Icc U V ⊆ Finset.Icc 1 V := fun q hq =>
        Finset.mem_Icc.mpr ⟨hU.trans (Finset.mem_Icc.mp hq).1, (Finset.mem_Icc.mp hq).2⟩
      have hV_le : (V : ℝ) ≤ 2 * (U : ℝ) := by exact_mod_cast hV2U
      have hV1 : 1 ≤ V := hU.trans hUV
      have hlogV_nn : 0 ≤ Real.log (V : ℝ) := Real.log_nonneg (by exact_mod_cast hV1)
      calc ∑ q ∈ Finset.Icc U V, ((q.divisors.card : ℝ) ^ 2) ^ 2
          = ∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) ^ 4 := Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ q ∈ Finset.Icc 1 V, (q.divisors.card : ℝ) ^ 4 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ (V : ℝ) * (1 + Real.log (V : ℝ)) ^ 16 := by
            simpa [show (2 : ℕ) ^ 4 = 16 by decide] using sum_divisors_card_pow_le 4 V hV1
        _ ≤ (2 * (U : ℝ)) * (1 + Real.log (M_a : ℝ)) ^ 16 :=
            mul_le_mul hV_le (pow_le_pow_left₀ (by linarith) (by linarith) 16) (by positivity) (by positivity)
    have hsqrt4 : Real.sqrt (∑ q ∈ Finset.Icc U V, ((q.divisors.card : ℝ) ^ 2) ^ 2) ≤
        2 * Real.sqrt (U : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 8 := by
      calc _ ≤ Real.sqrt (2 * (U : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 16) := Real.sqrt_le_sqrt h4
        _ = Real.sqrt 2 * Real.sqrt (U : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 8 := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              show (16 : ℕ) = 8 * 2 by decide, pow_mul, Real.sqrt_sq (by positivity)]
        _ ≤ 2 * Real.sqrt (U : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 8 := by
            have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
            gcongr
    calc ∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) ^ 2
        ≤ Real.sqrt ((V - U + 1 : ℕ) : ℝ) * (2 * Real.sqrt (U : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 8) :=
          hcs.trans (mul_le_mul_of_nonneg_left hsqrt4 (Real.sqrt_nonneg _))
      _ = 2 * Real.sqrt (((V - U + 1 : ℕ) : ℝ) * (U : ℝ)) * (1 + Real.log (M_a : ℝ)) ^ 8 := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
  -- Ratio `r := (V - U + 1) / U ≤ 2`, so `r^(1/2) ≤ 2 * r^(1/4)`.
  let ratio : ℝ := ((V - U + 1 : ℕ) : ℝ) / (U : ℝ)
  have hratio_nn : 0 ≤ ratio := by dsimp only [ratio]; positivity
  have hratio_le2 : ratio ≤ 2 := by
    dsimp only [ratio]
    rw [div_le_iff₀ hU_pos]
    exact_mod_cast (by omega : V - U + 1 ≤ 2 * U)
  have hsqrt_ratio_le : Real.sqrt ratio ≤ 2 * ratio ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow]
    have hsplit : ratio ^ ((1 : ℝ) / 2) = ratio ^ ((1 : ℝ) / 4) * ratio ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add' hratio_nn (by norm_num)]; congr 1; norm_num
    have hr14 : ratio ^ ((1 : ℝ) / 4) ≤ 2 := by
      calc ratio ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow hratio_nn hratio_le2 (by norm_num)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [hsplit]; nlinarith [Real.rpow_nonneg hratio_nn ((1 : ℝ) / 4)]
  -- Step 3: Split `centeredErrZ a X q F` into `n ≠ a` progression, `n = a` progression, and main term.
  have hsplit_q : ∀ q ∈ Finset.Icc U V,
      (q.divisors.card : ℝ) * ‖centeredErrZ a X q F‖ ≤
        (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))),
          (q.divisors.card : ℝ) * (n.divisors.card : ℝ) ^ 5) +
        (q.divisors.card : ℝ) * (a.natAbs.divisors.card : ℝ) ^ 5 +
        ((q.divisors.card : ℝ) ^ 2 / (U : ℝ)) * (∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 5) := by
    intro q hq
    have hq1 : 1 ≤ q := hU.trans (Finset.mem_Icc.mp hq).1
    have hqU : (U : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
    have hinv_phi : (1 : ℝ) / (Nat.totient q : ℝ) ≤ (q.divisors.card : ℝ) / (U : ℝ) := by
      calc (1 : ℝ) / (Nat.totient q : ℝ) ≤ (q.divisors.card : ℝ) / (q : ℝ) := by
            rw [div_le_div_iff₀ hphi_pos (by positivity : (0 : ℝ) < (q : ℝ)), one_mul]
            exact_mod_cast OAI.LargePrimeGaps.nat_le_card_divisors_mul_totient q
        _ ≤ (q.divisors.card : ℝ) / (U : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hU_pos hqU
    unfold centeredErrZ
    have h1 := norm_sub_le
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), F n)
      ((∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q), F n) / (Nat.totient q : ℂ))
    have hProg_q : ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), F n‖ ≤
        (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))),
          (n.divisors.card : ℝ) ^ 5) + (a.natAbs.divisors.card : ℝ) ^ 5 := by
      have hpart : (Finset.Icc 1 X).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))) =
          (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))) ∪
          (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_union]; tauto
      have hdisj_p : Disjoint
          ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))))
          ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a ∧ ((q : ℤ) ∣ ((n : ℤ) - a)))) := by
        rw [Finset.disjoint_left]; intro n h1' h2'
        exact (Finset.mem_filter.mp h1').2.1 (Finset.mem_filter.mp h2').2.1
      rw [hpart, Finset.sum_union hdisj_p]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => hF n (Finset.mem_filter.mp hn).1)
      · have hsub_eq : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))) ⊆
            {a.natAbs} := by
          intro n hn
          have heq : (n : ℤ) = a := (Finset.mem_filter.mp hn).2.1
          exact Finset.mem_singleton.mpr (by omega)
        calc ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))), F n‖
            ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))),
                (a.natAbs.divisors.card : ℝ) ^ 5 := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
              have heq : n = a.natAbs := Finset.mem_singleton.mp (hsub_eq hn)
              rw [← heq]; exact hF n (Finset.mem_filter.mp hn).1
          _ ≤ ∑ _n ∈ ({a.natAbs} : Finset ℕ), (a.natAbs.divisors.card : ℝ) ^ 5 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_eq fun _ _ _ => by positivity
          _ = (a.natAbs.divisors.card : ℝ) ^ 5 := Finset.sum_singleton _ _
    have hMain_q : ‖(∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q), F n) / (Nat.totient q : ℂ)‖ ≤
        ((q.divisors.card : ℝ) / (U : ℝ)) * (∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 5) := by
      rw [norm_div, Complex.norm_natCast, div_eq_mul_inv, mul_comm, ← one_div]
      refine mul_le_mul hinv_phi ?_ (norm_nonneg _) (by positivity)
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn => hF n (Finset.mem_filter.mp hn).1).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity))
    calc (q.divisors.card : ℝ) * ‖centeredErrZ a X q F‖
        ≤ (q.divisors.card : ℝ) * (((∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))),
            (n.divisors.card : ℝ) ^ 5) + (a.natAbs.divisors.card : ℝ) ^ 5) +
            ((q.divisors.card : ℝ) / (U : ℝ)) * (∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 5)) :=
          mul_le_mul_of_nonneg_left (h1.trans (add_le_add hProg_q hMain_q)) (Nat.cast_nonneg _)
      _ = _ := by rw [mul_add, mul_add, Finset.mul_sum]; ring
  -- Step 4: Bound Piece A (main term), Piece B (`n = a`), and Piece C (`n ≠ a` via Cauchy–Schwarz on sigma).
  have hPieceA : (∑ q ∈ Finset.Icc U V, ((q.divisors.card : ℝ) ^ 2 / (U : ℝ)) *
        (∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 5)) ≤
      4 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 := by
    have hsum5 : ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 5 ≤
        (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 32 := by
      have h5a : ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 5 ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 32 := by
        simpa [show (2 : ℕ) ^ 5 = 32 by decide] using sum_divisors_card_pow_le 5 X (by omega)
      refine h5a.trans ?_
      exact mul_le_mul (by exact_mod_cast hX_le_Ma)
        (pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X) : (1 : ℝ) ≤ (X : ℝ))])
          (by linarith) 32) (by positivity) (by positivity)
    have hrew : ∑ q ∈ Finset.Icc U V, ((q.divisors.card : ℝ) ^ 2 / (U : ℝ)) *
          (∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 5) =
        ((∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) ^ 2) / (U : ℝ)) *
          (∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 5) := by
      rw [← Finset.sum_mul, Finset.sum_div]
    rw [hrew]
    have hdiv_tau2 : (∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) ^ 2) / (U : ℝ) ≤
        2 * Real.sqrt ratio * (1 + Real.log (M_a : ℝ)) ^ 8 := by
      have hsq_eq : Real.sqrt (((V - U + 1 : ℕ) : ℝ) * (U : ℝ)) / (U : ℝ) = Real.sqrt ratio := by
        dsimp only [ratio]
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _), mul_div_assoc]
        have h1 : Real.sqrt (U : ℝ) / (U : ℝ) = 1 / Real.sqrt (U : ℝ) := by
          have hspos : 0 < Real.sqrt (U : ℝ) := Real.sqrt_pos.mpr hU_pos
          rw [div_eq_div_iff hU_pos.ne' hspos.ne', one_mul, Real.mul_self_sqrt hU_pos.le]
        rw [h1]; ring
      calc (∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) ^ 2) / (U : ℝ)
          ≤ (2 * Real.sqrt (((V - U + 1 : ℕ) : ℝ) * (U : ℝ)) * (1 + Real.log (M_a : ℝ)) ^ 8) / (U : ℝ) :=
            div_le_div_of_nonneg_right htau2_UV hU_pos.le
        _ = 2 * (Real.sqrt (((V - U + 1 : ℕ) : ℝ) * (U : ℝ)) / (U : ℝ)) * (1 + Real.log (M_a : ℝ)) ^ 8 := by ring
        _ = 2 * Real.sqrt ratio * (1 + Real.log (M_a : ℝ)) ^ 8 := by rw [hsq_eq]
    have hpow_le : (1 + Real.log (M_a : ℝ)) ^ 40 ≤ (1 + Real.log (M_a : ℝ)) ^ 2060 :=
      pow_le_pow_right₀ h1logMa (by norm_num)
    calc ((∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) ^ 2) / (U : ℝ)) *
          (∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 5)
        ≤ (2 * (2 * ratio ^ ((1 : ℝ) / 4)) * (1 + Real.log (M_a : ℝ)) ^ 8) *
            ((M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 32) :=
          mul_le_mul (hdiv_tau2.trans (by gcongr)) hsum5 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 4 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 40 := by ring
      _ ≤ 4 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 := by gcongr
  have hPieceB : ∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) * (a.natAbs.divisors.card : ℝ) ^ 5 ≤
      (V : ℝ) * (a.natAbs.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) ^ 2 := by
    rw [← Finset.sum_mul]
    have hsub : Finset.Icc U V ⊆ Finset.Icc 1 V := fun q hq =>
      Finset.mem_Icc.mpr ⟨hU.trans (Finset.mem_Icc.mp hq).1, (Finset.mem_Icc.mp hq).2⟩
    have hV1 : 1 ≤ V := hU.trans hUV
    have hsum1 : ∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) ≤ (V : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 := by
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _).trans
        (by simpa [show (2 : ℕ) ^ 1 = 2 by decide] using sum_divisors_card_pow_le 1 V hV1)
      have hlogV_X : Real.log (V : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast hV1) (by exact_mod_cast hVX)
      have hlogV_nn : 0 ≤ Real.log (V : ℝ) := Real.log_nonneg (by exact_mod_cast hV1)
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (Nat.cast_nonneg V))
    calc (∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ)) * (a.natAbs.divisors.card : ℝ) ^ 5
        ≤ ((V : ℝ) * (1 + Real.log (X : ℝ)) ^ 2) * (a.natAbs.divisors.card : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right hsum1 (by positivity)
      _ = (V : ℝ) * (a.natAbs.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) ^ 2 := by ring
  have hPieceC : ∑ q ∈ Finset.Icc U V,
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))),
          (q.divisors.card : ℝ) * (n.divisors.card : ℝ) ^ 5 ≤
      12 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 := by
    let S_nz : Finset (Σ _ : ℕ, ℕ) :=
      (Finset.Icc U V).sigma fun q =>
        (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a)))
    have hsig : ∑ q ∈ Finset.Icc U V,
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))),
            (q.divisors.card : ℝ) * (n.divisors.card : ℝ) ^ 5 =
        ∑ x ∈ S_nz, (x.1.divisors.card : ℝ) * (x.2.divisors.card : ℝ) ^ 5 := by
      dsimp only [S_nz]; rw [Finset.sum_sigma]
    rw [hsig]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_nz
      (fun x => (x.1.divisors.card : ℝ)) (fun x => (x.2.divisors.card : ℝ) ^ 5)
    have hcs_sqrt : ∑ x ∈ S_nz, (x.1.divisors.card : ℝ) * (x.2.divisors.card : ℝ) ^ 5 ≤
        Real.sqrt (∑ x ∈ S_nz, (x.1.divisors.card : ℝ) ^ 2) *
        Real.sqrt (∑ x ∈ S_nz, ((x.2.divisors.card : ℝ) ^ 5) ^ 2) := by
      have h1 := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => by positivity),
        Real.sqrt_mul (Finset.sum_nonneg fun _ _ => by positivity)] at h1
      exact h1
    -- Factor 1: `∑_{(q, n) ∈ S_nz} τ(q)^2 ≤ 4 * √ratio * M_a * (1 + log M_a)^8`.
    have hF1 : ∑ x ∈ S_nz, (x.1.divisors.card : ℝ) ^ 2 ≤
        4 * Real.sqrt ratio * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 8 := by
      dsimp only [S_nz]; rw [Finset.sum_sigma]
      have h1 : ∑ q ∈ Finset.Icc U V,
            ∑ _n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))),
              (q.divisors.card : ℝ) ^ 2 ≤
          (2 * (X : ℝ) / (U : ℝ)) * ∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q hq => ?_
        have hq1 : 1 ≤ q := hU.trans (Finset.mem_Icc.mp hq).1
        have hqU : U ≤ q := (Finset.mem_Icc.mp hq).1
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hsub : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))) ⊆
            (Finset.Icc 1 X).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))) :=
          fun n hn => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2.2⟩
        have hcard : ((Finset.Icc 1 X).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))).card ≤ X / q + 1 := by
          have := card_Icc_filter_int_dvd_le 1 X q a hq1
          exact this.trans (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1)
        have hUX : (U : ℝ) ≤ (X : ℝ) := by exact_mod_cast hUV.trans hVX
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        calc (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a)))).card : ℝ)
            ≤ ((X / q + 1 : ℕ) : ℝ) := by exact_mod_cast (Finset.card_le_card hsub).trans hcard
          _ ≤ (X : ℝ) / (q : ℝ) + 1 := by
              push_cast
              have hdiv := (le_div_iff₀ hq_pos).mpr (by exact_mod_cast Nat.div_mul_le_self X q :
                ((X / q : ℕ) : ℝ) * (q : ℝ) ≤ (X : ℝ))
              linarith only [hdiv]
          _ ≤ (X : ℝ) / (U : ℝ) + (X : ℝ) / (U : ℝ) := by
              have h1' : (X : ℝ) / (q : ℝ) ≤ (X : ℝ) / (U : ℝ) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg X) hU_pos (by exact_mod_cast hqU)
              have h2' : (1 : ℝ) ≤ (X : ℝ) / (U : ℝ) := (one_le_div hU_pos).mpr hUX
              linarith only [h1', h2']
          _ = 2 * (X : ℝ) / (U : ℝ) := by ring
      have hsq_eq : Real.sqrt (((V - U + 1 : ℕ) : ℝ) * (U : ℝ)) / (U : ℝ) = Real.sqrt ratio := by
        dsimp only [ratio]
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _), mul_div_assoc]
        have hspos : 0 < Real.sqrt (U : ℝ) := Real.sqrt_pos.mpr hU_pos
        have h1' : Real.sqrt (U : ℝ) / (U : ℝ) = 1 / Real.sqrt (U : ℝ) := by
          rw [div_eq_div_iff hU_pos.ne' hspos.ne', one_mul, Real.mul_self_sqrt hU_pos.le]
        rw [h1']; ring
      calc ∑ q ∈ Finset.Icc U V, _
          ≤ (2 * (X : ℝ) / (U : ℝ)) *
              (2 * Real.sqrt (((V - U + 1 : ℕ) : ℝ) * (U : ℝ)) * (1 + Real.log (M_a : ℝ)) ^ 8) :=
            h1.trans (mul_le_mul_of_nonneg_left htau2_UV (by positivity))
        _ = 4 * (Real.sqrt (((V - U + 1 : ℕ) : ℝ) * (U : ℝ)) / (U : ℝ)) * (X : ℝ) *
              (1 + Real.log (M_a : ℝ)) ^ 8 := by ring
        _ = 4 * Real.sqrt ratio * (X : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 8 := by rw [hsq_eq]
        _ ≤ 4 * Real.sqrt ratio * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 8 := by
            gcongr
    -- Factor 2: `∑_{(q, n) ∈ S_nz} τ(n)^{10} ≤ 4 * M_a * (1 + log M_a)^4096`.
    have hF2 : ∑ x ∈ S_nz, ((x.2.divisors.card : ℝ) ^ 5) ^ 2 ≤
        4 * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
      have hswap : ∑ x ∈ S_nz, ((x.2.divisors.card : ℝ) ^ 5) ^ 2 ≤
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
            (n.divisors.card : ℝ) ^ 10 * (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) := by
        dsimp only [S_nz]; rw [Finset.sum_sigma]
        have hrew : ∀ q ∈ Finset.Icc U V,
            ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))),
              ((n.divisors.card : ℝ) ^ 5) ^ 2 =
            ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
              if ((q : ℤ) ∣ ((n : ℤ) - a)) then (n.divisors.card : ℝ) ^ 10 else 0 := by
          intro q _
          have hfilt : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))) =
              ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))) := by
            ext n; simp only [Finset.mem_filter]; tauto
          rw [hfilt, Finset.sum_filter]
          exact Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        refine Finset.sum_le_sum fun n hn => ?_
        have hna : (n : ℤ) ≠ a := (Finset.mem_filter.mp hn).2
        have hna_ne : ((n : ℤ) - a).natAbs ≠ 0 := by omega
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsub : (Finset.Icc U V).filter (fun q : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))) ⊆
            (((n : ℤ) - a).natAbs).divisors := by
          intro q hq'
          exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Finset.mem_filter.mp hq').2), hna_ne⟩
        exact Nat.cast_le.mpr (Finset.card_le_card hsub)
      have h12 : ∀ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          (n.divisors.card : ℝ) ^ 10 * (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) ≤
            (n.divisors.card : ℝ) ^ 12 + (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) ^ 12 := by
        intro n hn
        have hna : (n : ℤ) ≠ a := (Finset.mem_filter.mp hn).2
        have ht1 : (1 : ℝ) ≤ ((((n : ℤ) - a).natAbs).divisors.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
        have hv12 : ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ≤
            ((((n : ℤ) - a).natAbs).divisors.card : ℝ) ^ 2 := by nlinarith only [ht1]
        exact (mul_le_mul_of_nonneg_left hv12 (by positivity)).trans
          (rpow_10_2_le_12 (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hsum_left : ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a), (n.divisors.card : ℝ) ^ 12 ≤
          (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
        have hsub : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a) ⊆ Finset.Icc 1 M_a := fun n hn =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,
            ((Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2).trans hX_le_Ma⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (by simpa [show (2 : ℕ) ^ 12 = 4096 by norm_num] using sum_divisors_card_pow_le 12 M_a hMa1)
      have hsum_right : ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
            (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) ^ 12 ≤
          2 * ((M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096) := by
        let S_gt := (Finset.Icc 1 X).filter (fun n : ℕ => a < (n : ℤ))
        let S_lt := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) < a)
        have hpart : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a) = S_gt ∪ S_lt := by
          ext n; simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_union]; constructor
          · rintro ⟨h1, h2⟩; rcases lt_or_gt_of_ne h2 with h | h
            · exact Or.inr ⟨h1, h⟩
            · exact Or.inl ⟨h1, h⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
        have hdisj_s : Disjoint S_gt S_lt := by
          rw [Finset.disjoint_left]; intro n h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        rw [hpart, Finset.sum_union hdisj_s]
        have hgt_b : ∑ n ∈ S_gt, (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) ^ 12 ≤
            (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
          have hinj : Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs) ↑S_gt := by
            intro n₁ h1 n₂ h2 heq
            dsimp only at heq
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          have hsub : S_gt.image (fun n : ℕ => ((n : ℤ) - a).natAbs) ⊆ Finset.Icc 1 M_a := by
            intro m hm; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
            have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
            have h2 := (Finset.mem_filter.mp hn).2
            exact Finset.mem_Icc.mpr ⟨by omega, by dsimp only [M_a]; omega⟩
          rw [← Finset.sum_image hinj (f := fun m => (m.divisors.card : ℝ) ^ 12)]
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
            (by simpa [show (2 : ℕ) ^ 12 = 4096 by norm_num] using sum_divisors_card_pow_le 12 M_a hMa1)
        have hlt_b : ∑ n ∈ S_lt, (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) ^ 12 ≤
            (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
          have hinj : Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs) ↑S_lt := by
            intro n₁ h1 n₂ h2 heq
            dsimp only at heq
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          have hsub : S_lt.image (fun n : ℕ => ((n : ℤ) - a).natAbs) ⊆ Finset.Icc 1 M_a := by
            intro m hm; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
            have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
            have h2 := (Finset.mem_filter.mp hn).2
            exact Finset.mem_Icc.mpr ⟨by omega, by dsimp only [M_a]; omega⟩
          rw [← Finset.sum_image hinj (f := fun m => (m.divisors.card : ℝ) ^ 12)]
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
            (by simpa [show (2 : ℕ) ^ 12 = 4096 by norm_num] using sum_divisors_card_pow_le 12 M_a hMa1)
        calc _ ≤ (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 + (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
              exact add_le_add hgt_b hlt_b
          _ = 2 * ((M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096) := (two_mul _).symm
      calc ∑ x ∈ S_nz, ((x.2.divisors.card : ℝ) ^ 5) ^ 2
          ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
              ((n.divisors.card : ℝ) ^ 12 + (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) ^ 12) :=
            hswap.trans (Finset.sum_le_sum h12)
        _ = (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a), (n.divisors.card : ℝ) ^ 12) +
            (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
              (((((n : ℤ) - a).natAbs).divisors.card : ℝ)) ^ 12) := Finset.sum_add_distrib
        _ ≤ 4 * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
            have hnn : 0 ≤ (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by positivity
            have h34 : (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 +
                2 * ((M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096) ≤
                4 * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096 := by
              rw [mul_assoc 4]
              exact (fun (x : ℝ) (hx : 0 ≤ x) => show x + 2 * x ≤ 4 * x by linarith only [hx]) _ hnn
            exact (add_le_add hsum_left hsum_right).trans h34
    have hsqrtF1 : Real.sqrt (∑ x ∈ S_nz, (x.1.divisors.card : ℝ) ^ 2) ≤
        2 * ratio ^ ((1 : ℝ) / 4) * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4 := by
      calc _ ≤ Real.sqrt (4 * Real.sqrt ratio * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 8) :=
            Real.sqrt_le_sqrt hF1
        _ = Real.sqrt 4 * Real.sqrt (Real.sqrt ratio) * Real.sqrt (M_a : ℝ) *
              Real.sqrt (((1 + Real.log (M_a : ℝ)) ^ 4) ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              show (8 : ℕ) = 4 * 2 by decide, pow_mul]
        _ = 2 * ratio ^ ((1 : ℝ) / 4) * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
              Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
              ← Real.rpow_mul hratio_nn]
            norm_num
    have hsqrtF2 : Real.sqrt (∑ x ∈ S_nz, ((x.2.divisors.card : ℝ) ^ 5) ^ 2) ≤
        2 * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048 := by
      calc _ ≤ Real.sqrt (4 * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4096) := Real.sqrt_le_sqrt hF2
        _ = Real.sqrt 4 * Real.sqrt (M_a : ℝ) * Real.sqrt (((1 + Real.log (M_a : ℝ)) ^ 2048) ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              show (4096 : ℕ) = 2048 * 2 by norm_num, pow_mul]
        _ = 2 * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by positivity)]
    have hpow_le : (1 + Real.log (M_a : ℝ)) ^ 2052 ≤ (1 + Real.log (M_a : ℝ)) ^ 2060 :=
      pow_le_pow_right₀ h1logMa (by norm_num)
    calc ∑ x ∈ S_nz, (x.1.divisors.card : ℝ) * (x.2.divisors.card : ℝ) ^ 5
        ≤ (2 * ratio ^ ((1 : ℝ) / 4) * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 4) *
            (2 * Real.sqrt (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2048) :=
          hcs_sqrt.trans (mul_le_mul hsqrtF1 hsqrtF2 (Real.sqrt_nonneg _) (by positivity))
      _ = 4 * ratio ^ ((1 : ℝ) / 4) * (Real.sqrt (M_a : ℝ) * Real.sqrt (M_a : ℝ)) *
            (1 + Real.log (M_a : ℝ)) ^ 2052 := by
          rw [show (2052 : ℕ) = 4 + 2048 by norm_num, pow_add]
          exact (fun P Q : ℝ => by ring : ∀ P Q : ℝ,
            (2 * ratio ^ ((1 : ℝ) / 4) * Real.sqrt (M_a : ℝ) * P) * (2 * Real.sqrt (M_a : ℝ) * Q) =
            4 * ratio ^ ((1 : ℝ) / 4) * (Real.sqrt (M_a : ℝ) * Real.sqrt (M_a : ℝ)) * (P * Q)) _ _
      _ = 4 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2052 := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg M_a)]
      _ ≤ 12 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 := by
          calc 4 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2052
              ≤ 4 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 := by gcongr
            _ ≤ 12 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 := by
                have hnn' : 0 ≤ ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 := by positivity
                calc 4 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060
                    = 4 * (ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060) := by
                        simp only [mul_assoc]
                  _ ≤ 12 * (ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060) :=
                      mul_le_mul_of_nonneg_right (by norm_num) hnn'
                  _ = 12 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 := by
                        simp only [mul_assoc]
  have hsum_split : ∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) * ‖centeredErrZ a X q F‖ ≤
      (∑ q ∈ Finset.Icc U V,
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ ((q : ℤ) ∣ ((n : ℤ) - a))),
          (q.divisors.card : ℝ) * (n.divisors.card : ℝ) ^ 5) +
      (∑ q ∈ Finset.Icc U V, (q.divisors.card : ℝ) * (a.natAbs.divisors.card : ℝ) ^ 5) +
      (∑ q ∈ Finset.Icc U V, ((q.divisors.card : ℝ) ^ 2 / (U : ℝ)) *
        (∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ 5)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hsplit_q
  have hcomb16 : 12 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 +
      (V : ℝ) * (a.natAbs.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) ^ 2 +
      4 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 =
      16 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * (1 + Real.log (M_a : ℝ)) ^ 2060 +
      (V : ℝ) * (a.natAbs.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) ^ 2 :=
    (fun P : ℝ => by ring : ∀ P : ℝ,
      12 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * P +
      (V : ℝ) * (a.natAbs.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) ^ 2 +
      4 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * P =
      16 * ratio ^ ((1 : ℝ) / 4) * (M_a : ℝ) * P +
      (V : ℝ) * (a.natAbs.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) ^ 2) _
  exact hgroup.trans (hsum_split.trans ((add_le_add (add_le_add hPieceC hPieceB) hPieceA).trans_eq hcomb16))

/-! ### 5. Multiplicative short-interval and dyadic interval partitions -/

/-- Exact partition of `Icc A B` (`1 ≤ A`) into pairwise-disjoint non-empty blocks `[lo_j, hi_j]`
with `hi_j ≤ (1 + δ) * lo_j` and total count `≤ (2 / δ) * (1 + Real.log (max 1 B)) + 4`. -/
theorem exists_short_interval_partition {A B : ℕ} {δ : ℝ}
    (hA : 1 ≤ A) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (blocks : List (ℕ × ℕ)),
      (∀ p ∈ blocks, A ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ B ∧ (p.2 : ℝ) ≤ (1 + δ) * (p.1 : ℝ)) ∧
      (∀ n ∈ Finset.Icc A B, ∃! p ∈ blocks, n ∈ Finset.Icc p.1 p.2) ∧
      blocks.Nodup ∧
      (blocks.length : ℝ) ≤ (2 / δ) * (1 + Real.log (max 1 (B : ℝ))) + 4 := by
  have hlog1d_pos : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have hlog1d_lb : δ / 2 ≤ Real.log (1 + δ) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + δ)
    have h2 : δ / 2 ≤ 1 - (1 + δ)⁻¹ := by
      have hpos : (0 : ℝ) < 1 + δ := by linarith
      have hrew : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by field_simp; ring
      rw [hrew, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos]; nlinarith
    exact h2.trans h1
  suffices hgen : ∀ (m : ℕ) (L : ℕ), 1 ≤ L → B + 1 - L ≤ m →
      ∃ (blocks : List (ℕ × ℕ)),
        (∀ p ∈ blocks, L ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ B ∧ (p.2 : ℝ) ≤ (1 + δ) * (p.1 : ℝ)) ∧
        (∀ n ∈ Finset.Icc L B, ∃! p ∈ blocks, n ∈ Finset.Icc p.1 p.2) ∧
        blocks.Nodup ∧
        (blocks.length : ℝ) ≤
          (if L ≤ B then Real.log ((B : ℝ) / (L : ℝ)) / Real.log (1 + δ) + 1 else 0) by
    obtain ⟨blocks, hmem, huniq, hnd, hlen⟩ := hgen (B + 1 - A) A hA le_rfl
    refine ⟨blocks, hmem, huniq, hnd, hlen.trans ?_⟩
    by_cases hAB : A ≤ B
    · rw [ite_eq_left hAB]
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (hA.trans hAB)
      have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      rw [max_eq_right hB1]
      have hlog_le : Real.log ((B : ℝ) / (A : ℝ)) ≤ Real.log (B : ℝ) :=
        Real.log_le_log (by positivity) (div_le_self (by positivity) hA1)
      have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg hB1
      have hdiv_le : Real.log ((B : ℝ) / (A : ℝ)) / Real.log (1 + δ) ≤ (2 / δ) * Real.log (B : ℝ) := by
        calc Real.log ((B : ℝ) / (A : ℝ)) / Real.log (1 + δ)
            ≤ Real.log (B : ℝ) / Real.log (1 + δ) := div_le_div_of_nonneg_right hlog_le hlog1d_pos.le
          _ ≤ Real.log (B : ℝ) / (δ / 2) := div_le_div_of_nonneg_left hlogB_nn (by positivity) hlog1d_lb
          _ = (2 / δ) * Real.log (B : ℝ) := by ring
      have h2d_nn : (0 : ℝ) ≤ 2 / δ := by positivity
      linarith
    · rw [ite_eq_right hAB]
      have hlog_nn : 0 ≤ Real.log (max (1 : ℝ) (B : ℝ)) := Real.log_nonneg (le_max_left _ _)
      positivity
  intro m
  induction m with
  | zero =>
    intro L _ hm
    have hnot : ¬ L ≤ B := by omega
    refine ⟨[], by simp, fun n hn => by simp only [Finset.mem_Icc] at hn; omega, List.nodup_nil, ?_⟩
    simp [hnot]
  | succ m ih =>
    intro L hL hm
    by_cases hLB : L ≤ B
    · let hi : ℕ := min B (max L ⌊(1 + δ) * (L : ℝ)⌋₊)
      have hL_le_hi : L ≤ hi := le_min hLB (le_max_left _ _)
      have hhi_le_B : hi ≤ B := min_le_left _ _
      have hhi_ratio : (hi : ℝ) ≤ (1 + δ) * (L : ℝ) := by
        have h1 : hi ≤ max L ⌊(1 + δ) * (L : ℝ)⌋₊ := min_le_right _ _
        have h2 : (hi : ℝ) ≤ max (L : ℝ) (⌊(1 + δ) * (L : ℝ)⌋₊ : ℝ) := by exact_mod_cast h1
        exact h2.trans (max_le (by nlinarith) (Nat.floor_le (by positivity)))
      obtain ⟨tail, ht_mem, ht_uniq, ht_nd, ht_len⟩ := ih (hi + 1) (by omega) (by omega)
      refine ⟨(L, hi) :: tail, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpt
        · exact ⟨le_rfl, hL_le_hi, hhi_le_B, hhi_ratio⟩
        · obtain ⟨h1, h2, h3, h4⟩ := ht_mem p hpt; exact ⟨by omega, h2, h3, h4⟩
      · intro n hn
        obtain ⟨hnL, hnB⟩ := Finset.mem_Icc.mp hn
        by_cases hnhi : n ≤ hi
        · refine ⟨(L, hi), ⟨List.mem_cons_self, Finset.mem_Icc.mpr ⟨hnL, hnhi⟩⟩, ?_⟩
          rintro p ⟨hp, hnp⟩
          rcases List.mem_cons.mp hp with rfl | hpt
          · rfl
          · exfalso; have := (ht_mem p hpt).1; have := (Finset.mem_Icc.mp hnp).1; omega
        · obtain ⟨q, ⟨hq_mem, hnq⟩, hq_u⟩ := ht_uniq n (Finset.mem_Icc.mpr ⟨by omega, hnB⟩)
          refine ⟨q, ⟨List.mem_cons_of_mem _ hq_mem, hnq⟩, ?_⟩
          rintro p ⟨hp, hnp⟩
          rcases List.mem_cons.mp hp with rfl | hpt
          · exfalso; have := (Finset.mem_Icc.mp hnp).2; omega
          · exact hq_u p ⟨hpt, hnp⟩
      · refine List.nodup_cons.mpr ⟨?_, ht_nd⟩
        intro hmem_self; have := (ht_mem (L, hi) hmem_self).1; omega
      · rw [List.length_cons, Nat.cast_add, Nat.cast_one, ite_eq_left hLB]
        by_cases hhiB : hi + 1 ≤ B
        · rw [ite_eq_left hhiB] at ht_len
          have hhi_eq : hi = max L ⌊(1 + δ) * (L : ℝ)⌋₊ := min_eq_right (by omega)
          have hgrow : (1 + δ) * (L : ℝ) < ((hi + 1 : ℕ) : ℝ) := by
            have hfl : ⌊(1 + δ) * (L : ℝ)⌋₊ ≤ hi := by rw [hhi_eq]; exact le_max_right _ _
            have hlt : (1 + δ) * (L : ℝ) < (⌊(1 + δ) * (L : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
            have hcast : ((⌊(1 + δ) * (L : ℝ)⌋₊ : ℝ) + 1) ≤ ((hi + 1 : ℕ) : ℝ) := by
              push_cast; exact_mod_cast (by omega : ⌊(1 + δ) * (L : ℝ)⌋₊ + 1 ≤ hi + 1)
            exact hlt.trans_le hcast
          have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
          have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
          have hlog_drop : Real.log ((B : ℝ) / ((hi + 1 : ℕ) : ℝ)) ≤
              Real.log ((B : ℝ) / (L : ℝ)) - Real.log (1 + δ) := by
            have hdiv_le : (B : ℝ) / ((hi + 1 : ℕ) : ℝ) ≤ (B : ℝ) / ((1 + δ) * (L : ℝ)) :=
              div_le_div_of_nonneg_left hBpos.le (by positivity) hgrow.le
            have hlog_step := Real.log_le_log (by positivity) hdiv_le
            have hlog_eq : Real.log ((B : ℝ) / ((1 + δ) * (L : ℝ))) =
                Real.log ((B : ℝ) / (L : ℝ)) - Real.log (1 + δ) := by
              rw [show (B : ℝ) / ((1 + δ) * (L : ℝ)) = ((B : ℝ) / (L : ℝ)) / (1 + δ) by
                have h1 : (L : ℝ) ≠ 0 := hLpos.ne'
                have h2 : (1 + δ) ≠ 0 := by linarith
                field_simp,
                Real.log_div (div_ne_zero hBpos.ne' hLpos.ne') (ne_of_gt (by linarith))]
            linarith
          have hquot : Real.log ((B : ℝ) / ((hi + 1 : ℕ) : ℝ)) / Real.log (1 + δ) + 1 ≤
              Real.log ((B : ℝ) / (L : ℝ)) / Real.log (1 + δ) := by
            have h1 := div_le_div_of_nonneg_right hlog_drop hlog1d_pos.le
            rw [sub_div, div_self hlog1d_pos.ne'] at h1; linarith
          linarith
        · rw [ite_eq_right hhiB] at ht_len
          have hBL : (1 : ℝ) ≤ (B : ℝ) / (L : ℝ) :=
            (one_le_div (by positivity : (0 : ℝ) < (L : ℝ))).mpr (by exact_mod_cast hLB)
          have hq_nn : 0 ≤ Real.log ((B : ℝ) / (L : ℝ)) / Real.log (1 + δ) :=
            div_nonneg (Real.log_nonneg hBL) hlog1d_pos.le
          linarith
    · refine ⟨[], by simp, fun n hn => by simp only [Finset.mem_Icc] at hn; omega, List.nodup_nil, ?_⟩
      simp [hLB]

/-- Dyadic partition of `Icc A B` (`1 ≤ A`) into blocks `[lo_j, hi_j]` with `hi_j ≤ 2 * lo_j`. -/
theorem exists_dyadic_interval_partition {A B : ℕ} (hA : 1 ≤ A) :
    ∃ (blocks : List (ℕ × ℕ)),
      (∀ p ∈ blocks, A ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ B ∧ p.2 ≤ 2 * p.1) ∧
      (∀ n ∈ Finset.Icc A B, ∃! p ∈ blocks, n ∈ Finset.Icc p.1 p.2) ∧
      blocks.Nodup ∧
      (blocks.length : ℝ) ≤ 2 * (1 + Real.log (max 1 (B : ℝ))) + 4 := by
  obtain ⟨blocks, hmem, huniq, hnd, hlen⟩ := exists_short_interval_partition (B := B) hA one_pos le_rfl
  refine ⟨blocks, ?_, huniq, hnd, ?_⟩
  · intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hmem p hp
    refine ⟨h1, h2, h3, ?_⟩
    have h4' : (p.2 : ℝ) ≤ ((2 * p.1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h4'
  · simpa using hlen

/-- Sum over `Icc A B` equals the sum over a unique interval partition `blocks`. -/
theorem sum_Icc_eq_sum_blocks {E : Type*} [AddCommMonoid E] {A B : ℕ}
    {blocks : List (ℕ × ℕ)}
    (hmem : ∀ p ∈ blocks, A ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ B)
    (huniq : ∀ n ∈ Finset.Icc A B, ∃! p ∈ blocks, n ∈ Finset.Icc p.1 p.2)
    (f : ℕ → E) :
    ∑ n ∈ Finset.Icc A B, f n =
      ∑ p ∈ blocks.toFinset, ∑ n ∈ Finset.Icc p.1 p.2, f n := by
  have hdisj : Set.PairwiseDisjoint (blocks.toFinset : Set (ℕ × ℕ)) (fun p => Finset.Icc p.1 p.2) := by
    intro p hp q hq hpq
    change Disjoint (Finset.Icc p.1 p.2) (Finset.Icc q.1 q.2)
    rw [Finset.disjoint_left]
    intro n hnp hnq
    have hpL : p ∈ blocks := List.mem_toFinset.mp hp
    have hqL : q ∈ blocks := List.mem_toFinset.mp hq
    have hnAB : n ∈ Finset.Icc A B := by
      have h1 := hmem p hpL; have h2 := Finset.mem_Icc.mp hnp
      exact Finset.mem_Icc.mpr ⟨h1.1.trans h2.1, h2.2.trans h1.2.2⟩
    obtain ⟨r, _, hr_u⟩ := huniq n hnAB
    exact hpq ((hr_u p ⟨hpL, hnp⟩).trans (hr_u q ⟨hqL, hnq⟩).symm)
  have hunion : blocks.toFinset.biUnion (fun p => Finset.Icc p.1 p.2) = Finset.Icc A B := by
    ext n; simp only [Finset.mem_biUnion, List.mem_toFinset]
    constructor
    · rintro ⟨p, hp, hnp⟩
      have h1 := hmem p hp; have h2 := Finset.mem_Icc.mp hnp
      exact Finset.mem_Icc.mpr ⟨h1.1.trans h2.1, h2.2.trans h1.2.2⟩
    · intro hn; obtain ⟨p, ⟨hp, hnp⟩, _⟩ := huniq n hn; exact ⟨p, hp, hnp⟩
  rw [← hunion, Finset.sum_biUnion hdisj]

/-! ### 6. `(m, k)` hyperbola decoupling `mk_box_decomposition_bfi` (ZERO `F_small`, ZERO `X^η`) -/

/-- Decomposes `dirConv α β` on `Icc M₁ M₂ × Icc K₁ K₂` (with `M₂ ≤ 8 * M₁`, `K₂ ≤ 8 * K₁`,
`X^(1 - ε/40) ≤ M₁ * K₁ ≤ X`, `‖α m‖ ≤ τ(m)^2`, `‖β k‖ ≤ τ(k)^2`) into:
1. a finite sum `F_good` over pairwise-disjoint dyadic boxes `b ∈ goodMK` satisfying ALL `(M, K)`
   hypotheses of `SeparatedBoxBoundBfi` (with `b.1.2 * b.2.2 ≤ X` and `K₁ ≤ b.2.1 ≤ b.2.2 ≤ K₂`),
2. a boundary strip `F_tail` supported on `Icc ⌊X / (1 + δ)⌋₊ X`,
with pure divisor bound `‖F_good n‖ ≤ τ(n)^5` and `‖F_tail n‖ ≤ τ(n)^5`. -/
theorem mk_box_decomposition_bfi {X M₁ M₂ K₁ K₂ : ℕ} {ε δ : ℝ}
    (hX : 2 ≤ X) (hM₁ : 1 ≤ M₁) (hM₁₂ : M₁ ≤ M₂) (hM₂ : M₂ ≤ 8 * M₁)
    (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂) (hK₂ : K₂ ≤ 8 * K₁)
    (hK_lb : (X : ℝ) ^ ((1 : ℝ) / 3 - ε / 40) ≤ (K₁ : ℝ))
    (hK_ub : (K₁ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2))
    (hMK_lb : (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ))
    (hMK_ub : M₁ * K₁ ≤ X)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {α β : ℕ → ℂ}
    (hα_supp : ∀ m, m ∉ Finset.Icc M₁ M₂ → α m = 0)
    (hα_norm : ∀ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ≤ (m.divisors.card : ℝ) ^ 2)
    (hβ_supp : ∀ k, k ∉ Finset.Icc K₁ K₂ → β k = 0)
    (hβ_norm : ∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ (k.divisors.card : ℝ) ^ 2) :
    ∃ (goodMK : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (F_good F_tail : ℕ → ℂ),
      (∀ n ∈ Finset.Icc 1 X, dirConv α β n = F_good n + F_tail n) ∧
      (∀ n : ℕ, F_good n = ∑ b ∈ goodMK,
        dirConv (fun m => if m ∈ Finset.Icc b.1.1 b.1.2 then α m else 0)
                (fun k => if k ∈ Finset.Icc b.2.1 b.2.2 then β k else 0) n) ∧
      (∀ b ∈ goodMK,
        1 ≤ b.1.1 ∧ b.1.1 ≤ b.1.2 ∧ b.1.2 ≤ 2 * b.1.1 ∧
        1 ≤ b.2.1 ∧ b.2.1 ≤ b.2.2 ∧ b.2.2 ≤ 2 * b.2.1 ∧
        M₁ ≤ b.1.1 ∧ b.1.2 ≤ M₂ ∧
        K₁ ≤ b.2.1 ∧ b.2.2 ≤ K₂ ∧
        (X : ℝ) ^ ((1 : ℝ) / 3 - ε / 40) ≤ (b.2.1 : ℝ) ∧
        (b.2.2 : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) ∧
        (X : ℝ) ^ (1 - ε / 40) ≤ ((b.1.1 * b.2.1 : ℕ) : ℝ) ∧
        b.1.2 * b.2.2 ≤ X) ∧
      (goodMK.card : ℝ) ≤
        ((2 / δ) * (1 + Real.log (max 1 (K₂ : ℝ))) + 4) *
        (2 * (1 + Real.log (max 1 (M₂ : ℝ))) + 4) ∧
      (∀ n : ℕ, n ∉ Finset.Icc ⌊(X : ℝ) / (1 + δ)⌋₊ X → F_tail n = 0) ∧
      (∀ n : ℕ, ‖F_good n‖ ≤ (n.divisors.card : ℝ) ^ 5) ∧
      (∀ n : ℕ, ‖F_tail n‖ ≤ (n.divisors.card : ℝ) ^ 5) := by
  obtain ⟨kBlocks, hk_mem, hk_uniq, hk_nd, hk_len⟩ :=
    exists_short_interval_partition (A := K₁) (B := K₂) hK₁ hδ0 hδ1
  let M_hi : ℕ × ℕ → ℕ := fun pK => min M₂ (X / pK.2)
  have hm_part : ∀ pK : ℕ × ℕ,
      ∃ (mBlocks : List (ℕ × ℕ)),
        (∀ pM ∈ mBlocks, M₁ ≤ pM.1 ∧ pM.1 ≤ pM.2 ∧ pM.2 ≤ M_hi pK ∧ pM.2 ≤ 2 * pM.1) ∧
        (∀ m ∈ Finset.Icc M₁ (M_hi pK), ∃! pM ∈ mBlocks, m ∈ Finset.Icc pM.1 pM.2) ∧
        mBlocks.Nodup ∧
        (mBlocks.length : ℝ) ≤ 2 * (1 + Real.log (max 1 (M₂ : ℝ))) + 4 := by
    intro pK
    obtain ⟨mB, hm1, hm2, hm3, hm4⟩ := exists_dyadic_interval_partition (A := M₁) (B := M_hi pK) hM₁
    refine ⟨mB, hm1, hm2, hm3, hm4.trans ?_⟩
    have hle : max (1 : ℝ) ((M_hi pK : ℕ) : ℝ) ≤ max (1 : ℝ) (M₂ : ℝ) :=
      max_le_max_left 1 (by exact_mod_cast (min_le_left M₂ (X / pK.2)))
    have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hle
    linarith
  choose mBlocks hm_mem hm_uniq hm_nd hm_len using hm_part
  let goodMK : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    kBlocks.toFinset.biUnion (fun pK => (mBlocks pK).toFinset.image (fun pM => (pM, pK)))
  let boxConv : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ → ℂ := fun b =>
    dirConv (fun m => if m ∈ Finset.Icc b.1.1 b.1.2 then α m else 0)
            (fun k => if k ∈ Finset.Icc b.2.1 b.2.2 then β k else 0)
  let F_good : ℕ → ℂ := fun n => ∑ b ∈ goodMK, boxConv b n
  let F_tail_raw : ℕ → ℂ := fun n =>
    ∑ pK ∈ kBlocks.toFinset,
      dirConv (fun m => if m ∈ Finset.Icc M₁ M₂ ∧ M_hi pK < m then α m else 0)
              (fun k => if k ∈ Finset.Icc pK.1 pK.2 then β k else 0) n
  let F_tail : ℕ → ℂ := fun n => if n ≤ X then F_tail_raw n else 0
  have hall_mem : ∀ b ∈ goodMK, b.2 ∈ kBlocks ∧ b.1 ∈ mBlocks b.2 := by
    intro b hb
    rcases Finset.mem_biUnion.mp hb with ⟨pK, hpK, hb'⟩
    rcases Finset.mem_image.mp hb' with ⟨pM, hpM, rfl⟩
    exact ⟨List.mem_toFinset.mp hpK, List.mem_toFinset.mp hpM⟩
  have hall_disj : ∀ b₁ ∈ goodMK, ∀ b₂ ∈ goodMK, ∀ p : ℕ × ℕ,
      p.1 ∈ Finset.Icc b₁.1.1 b₁.1.2 → p.2 ∈ Finset.Icc b₁.2.1 b₁.2.2 →
      p.1 ∈ Finset.Icc b₂.1.1 b₂.1.2 → p.2 ∈ Finset.Icc b₂.2.1 b₂.2.2 → b₁ = b₂ := by
    intro b₁ hb₁ b₂ hb₂ p hp11 hp12 hp21 hp22
    obtain ⟨hk1, hm1⟩ := hall_mem b₁ hb₁
    obtain ⟨hk2, hm2⟩ := hall_mem b₂ hb₂
    have hk_in : p.2 ∈ Finset.Icc K₁ K₂ := by
      have h1 := hk_mem b₁.2 hk1; have h2 := Finset.mem_Icc.mp hp12
      exact Finset.mem_Icc.mpr ⟨h1.1.trans h2.1, h2.2.trans h1.2.2.1⟩
    obtain ⟨qK, _, hqK_u⟩ := hk_uniq p.2 hk_in
    have hb2_eq : b₁.2 = b₂.2 := (hqK_u b₁.2 ⟨hk1, hp12⟩).trans (hqK_u b₂.2 ⟨hk2, hp22⟩).symm
    have hm_in : p.1 ∈ Finset.Icc M₁ (M_hi b₁.2) := by
      have h1 := hm_mem b₁.2 b₁.1 hm1; have h2 := Finset.mem_Icc.mp hp11
      exact Finset.mem_Icc.mpr ⟨h1.1.trans h2.1, h2.2.trans h1.2.2.1⟩
    obtain ⟨qM, _, hqM_u⟩ := hm_uniq b₁.2 p.1 hm_in
    have hm2' : b₂.1 ∈ mBlocks b₁.2 := by rwa [hb2_eq]
    have hb1_eq : b₁.1 = b₂.1 := (hqM_u b₁.1 ⟨hm1, hp11⟩).trans (hqM_u b₂.1 ⟨hm2', hp21⟩).symm
    exact Prod.ext hb1_eq hb2_eq
  have hpair_tau4 : ∀ (n : ℕ) (p : ℕ × ℕ), p ∈ n.divisorsAntidiagonal →
      ‖α p.1 * β p.2‖ ≤ (n.divisors.card : ℝ) ^ 4 := by
    intro n p hp
    obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hd1 : p.1 ∣ n := ⟨p.2, hmul.symm⟩
    have hd2 : p.2 ∣ n := ⟨p.1, by rw [mul_comm]; exact hmul.symm⟩
    have hc1 : (p.1.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hn0 hd1))
    have hc2 : (p.2.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hn0 hd2))
    have hα_n : ‖α p.1‖ ≤ (n.divisors.card : ℝ) ^ 2 := by
      by_cases hm : p.1 ∈ Finset.Icc M₁ M₂
      · exact (hα_norm p.1 hm).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hc1 2)
      · rw [hα_supp p.1 hm, norm_zero]; positivity
    have hβ_n : ‖β p.2‖ ≤ (n.divisors.card : ℝ) ^ 2 := by
      by_cases hk : p.2 ∈ Finset.Icc K₁ K₂
      · exact (hβ_norm p.2 hk).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hc2 2)
      · rw [hβ_supp p.2 hk, norm_zero]; positivity
    rw [norm_mul]
    calc ‖α p.1‖ * ‖β p.2‖
        ≤ (n.divisors.card : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ 2 :=
          mul_le_mul hα_n hβ_n (norm_nonneg _) (by positivity)
      _ = (n.divisors.card : ℝ) ^ 4 := by ring
  refine ⟨goodMK, F_good, F_tail, ?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- Identity `dirConv α β n = F_good n + F_tail n` for `n ∈ Icc 1 X`.
    intro n hn
    have hnX : n ≤ X := (Finset.mem_Icc.mp hn).2
    have hFtail_eq : F_tail n = F_tail_raw n := ite_eq_left hnX
    rw [hFtail_eq]
    have hFgood_eq : F_good n = ∑ pK ∈ kBlocks.toFinset,
        ∑ pM ∈ (mBlocks pK).toFinset, boxConv (pM, pK) n := by
      dsimp only [F_good, goodMK]
      have hdisjK : Set.PairwiseDisjoint (kBlocks.toFinset : Set (ℕ × ℕ))
          (fun pK => (mBlocks pK).toFinset.image (fun pM => (pM, pK))) := by
        intro p₁ _ p₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro b hb1 hb2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hb1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hb2
        exact hne (congrArg Prod.snd heq).symm
      rw [Finset.sum_biUnion hdisjK]
      refine Finset.sum_congr rfl fun pK _ => ?_
      exact Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)
    rw [hFgood_eq]
    dsimp only [F_tail_raw]
    rw [← Finset.sum_add_distrib]
    -- Recombine `k` over `kBlocks` and `m` over `mBlocks pK` + tail `M_hi pK < m`.
    have hbeta_eq : ∀ k, β k = ∑ pK ∈ kBlocks.toFinset, if k ∈ Finset.Icc pK.1 pK.2 then β k else 0 := by
      intro k
      by_cases hk : k ∈ Finset.Icc K₁ K₂
      · obtain ⟨qK, ⟨hqK_mem, hkqK⟩, hqK_u⟩ := hk_uniq k hk
        rw [Finset.sum_eq_single qK]
        · rw [ite_eq_left hkqK]
        · intro pK hpK hne
          refine ite_eq_right fun hk' => hne (hqK_u pK ⟨List.mem_toFinset.mp hpK, hk'⟩)
        · intro hnot; exact absurd (List.mem_toFinset.mpr hqK_mem) hnot
      · rw [hβ_supp k hk]
        symm; refine Finset.sum_eq_zero fun pK hpK => ?_
        refine ite_eq_right fun hk' => hk ?_
        have h1 := hk_mem pK (List.mem_toFinset.mp hpK); have h2 := Finset.mem_Icc.mp hk'
        exact Finset.mem_Icc.mpr ⟨h1.1.trans h2.1, h2.2.trans h1.2.2.1⟩
    have h1 : dirConv α β n = ∑ pK ∈ kBlocks.toFinset,
        dirConv α (fun k => if k ∈ Finset.Icc pK.1 pK.2 then β k else 0) n := by
      rw [show dirConv α β n = dirConv α (fun k => ∑ pK ∈ kBlocks.toFinset,
          if k ∈ Finset.Icc pK.1 pK.2 then β k else 0) n from by
        unfold dirConv; exact Finset.sum_congr rfl fun p _ => by dsimp only; rw [← hbeta_eq p.2],
        dirConv_sum_right]
    rw [h1]
    refine Finset.sum_congr rfl fun pK _ => ?_
    have halpha_eq : ∀ m, α m =
        (∑ pM ∈ (mBlocks pK).toFinset, if m ∈ Finset.Icc pM.1 pM.2 then α m else 0) +
        (if m ∈ Finset.Icc M₁ M₂ ∧ M_hi pK < m then α m else 0) := by
      intro m
      by_cases hm : m ∈ Finset.Icc M₁ M₂
      · by_cases hle : m ≤ M_hi pK
        · have hnot : ¬ (m ∈ Finset.Icc M₁ M₂ ∧ M_hi pK < m) := by omega
          rw [ite_eq_right hnot, add_zero]
          obtain ⟨qM, ⟨hqM_mem, hmqM⟩, hqM_u⟩ := hm_uniq pK m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, hle⟩)
          rw [Finset.sum_eq_single qM]
          · rw [ite_eq_left hmqM]
          · intro pM hpM hne
            refine ite_eq_right fun hm' => hne (hqM_u pM ⟨List.mem_toFinset.mp hpM, hm'⟩)
          · intro hnot'; exact absurd (List.mem_toFinset.mpr hqM_mem) hnot'
        · have hgt : m ∈ Finset.Icc M₁ M₂ ∧ M_hi pK < m := ⟨hm, by omega⟩
          rw [ite_eq_left hgt]
          have hz : ∑ pM ∈ (mBlocks pK).toFinset, (if m ∈ Finset.Icc pM.1 pM.2 then α m else 0) = 0 := by
            refine Finset.sum_eq_zero fun pM hpM => ite_eq_right fun hm' => hle ?_
            exact (Finset.mem_Icc.mp hm').2.trans (hm_mem pK pM (List.mem_toFinset.mp hpM)).2.2.1
          rw [hz, zero_add]
      · rw [hα_supp m hm]
        have hnot : ¬ (m ∈ Finset.Icc M₁ M₂ ∧ M_hi pK < m) := fun h => hm h.1
        rw [ite_eq_right hnot, add_zero]
        symm; refine Finset.sum_eq_zero fun pM hpM => ite_eq_right fun hm' => hm ?_
        have h1' := hm_mem pK pM (List.mem_toFinset.mp hpM); have h2' := Finset.mem_Icc.mp hm'
        exact Finset.mem_Icc.mpr ⟨h1'.1.trans h2'.1, h2'.2.trans (h1'.2.2.1.trans (min_le_left _ _))⟩
    have hdir_add : ∀ f₁ f₂ g : ℕ → ℂ, dirConv (fun m => f₁ m + f₂ m) g n = dirConv f₁ g n + dirConv f₂ g n := by
      intro f₁ f₂ g; unfold dirConv; simp_rw [add_mul]; exact Finset.sum_add_distrib
    have heq_a : dirConv α (fun k => if k ∈ Finset.Icc pK.1 pK.2 then β k else 0) n =
        dirConv (fun m => (∑ pM ∈ (mBlocks pK).toFinset, if m ∈ Finset.Icc pM.1 pM.2 then α m else 0) +
          (if m ∈ Finset.Icc M₁ M₂ ∧ M_hi pK < m then α m else 0))
          (fun k => if k ∈ Finset.Icc pK.1 pK.2 then β k else 0) n := by
      unfold dirConv; exact Finset.sum_congr rfl fun p _ => by dsimp only; rw [← halpha_eq p.1]
    rw [heq_a, hdir_add, dirConv_sum_left]
  · -- Every `b ∈ goodMK` satisfies all `(M, K)` box hypotheses.
    intro b hb
    obtain ⟨hk_m, hm_m⟩ := hall_mem b hb
    obtain ⟨hK1_le, hK_ord, hK_le2, hK_rat⟩ := hk_mem b.2 hk_m
    obtain ⟨hM1_le, hM_ord, hM_hi, hM_2⟩ := hm_mem b.2 b.1 hm_m
    have hK_2 : b.2.2 ≤ 2 * b.2.1 := by
      have h1 : (b.2.2 : ℝ) ≤ ((2 * b.2.1 : ℕ) : ℝ) := by
        push_cast; nlinarith only [hK_rat, hδ1, Nat.cast_nonneg (α := ℝ) b.2.1]
      exact_mod_cast h1
    have hb12_M2 : b.1.2 ≤ M₂ := hM_hi.trans (min_le_left _ _)
    have hMK_prod : b.1.2 * b.2.2 ≤ X := by
      have hle_div : b.1.2 ≤ X / b.2.2 := hM_hi.trans (min_le_right _ _)
      exact (Nat.mul_le_mul_right b.2.2 hle_div).trans (Nat.div_mul_le_self X b.2.2)
    have hK_ub_b : (b.2.2 : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (b.2.2 : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hK_le2
      have h2 : (K₂ : ℝ) ≤ 8 * (K₁ : ℝ) := by exact_mod_cast hK₂
      linarith [show (0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) by positivity]
    refine ⟨hM₁.trans hM1_le, hM_ord, hM_2, hK₁.trans hK1_le, hK_ord, hK_2,
      hM1_le, hb12_M2, hK1_le, hK_le2,
      hK_lb.trans (by exact_mod_cast hK1_le), hK_ub_b,
      hMK_lb.trans (by exact_mod_cast Nat.mul_le_mul hM1_le hK1_le), hMK_prod⟩
  · -- Cardinality bound on `goodMK`.
    have hcard : (goodMK.card : ℝ) ≤ ∑ pK ∈ kBlocks.toFinset, ((mBlocks pK).length : ℝ) := by
      have h1 : goodMK.card ≤ ∑ pK ∈ kBlocks.toFinset, ((mBlocks pK).toFinset.image (fun pM => (pM, pK))).card :=
        Finset.card_biUnion_le
      have h2 : ∀ pK ∈ kBlocks.toFinset,
          ((mBlocks pK).toFinset.image (fun pM => (pM, pK))).card ≤ (mBlocks pK).length := fun pK _ =>
        Finset.card_image_le.trans (List.toFinset_card_le _)
      exact_mod_cast h1.trans (Finset.sum_le_sum h2)
    have hk_card : (kBlocks.toFinset.card : ℝ) ≤ (2 / δ) * (1 + Real.log (max 1 (K₂ : ℝ))) + 4 :=
      (by exact_mod_cast List.toFinset_card_le kBlocks : (kBlocks.toFinset.card : ℝ) ≤ (kBlocks.length : ℝ)).trans hk_len
    calc (goodMK.card : ℝ)
        ≤ ∑ pK ∈ kBlocks.toFinset, (2 * (1 + Real.log (max 1 (M₂ : ℝ))) + 4) :=
          hcard.trans (Finset.sum_le_sum fun pK _ => hm_len pK)
      _ = (kBlocks.toFinset.card : ℝ) * (2 * (1 + Real.log (max 1 (M₂ : ℝ))) + 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 / δ) * (1 + Real.log (max 1 (K₂ : ℝ))) + 4) *
            (2 * (1 + Real.log (max 1 (M₂ : ℝ))) + 4) :=
          mul_le_mul_of_nonneg_right hk_card
            (by have := Real.log_nonneg (le_max_left (1 : ℝ) (M₂ : ℝ)); positivity)
  · -- Support of `F_tail`: `n ∈ Icc ⌊X / (1 + δ)⌋₊ X`.
    intro n hn
    dsimp only [F_tail]
    by_cases hnX : n ≤ X
    · rw [ite_eq_left hnX]
      have hlt_fl : n < ⌊(X : ℝ) / (1 + δ)⌋₊ := by
        by_contra hge; exact hn (Finset.mem_Icc.mpr ⟨by omega, hnX⟩)
      dsimp only [F_tail_raw]
      refine Finset.sum_eq_zero fun pK hpK => ?_
      unfold dirConv
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
      by_cases h1 : p.1 ∈ Finset.Icc M₁ M₂ ∧ M_hi pK < p.1
      · by_cases h2 : p.2 ∈ Finset.Icc pK.1 pK.2
        · exfalso
          have hMhi_lt : X / pK.2 < p.1 := by
            have := (Finset.mem_Icc.mp h1.1).2; dsimp only [M_hi] at h1; omega
          have hpK_prop := hk_mem pK (List.mem_toFinset.mp hpK)
          have hpK2_pos : 0 < pK.2 := by omega
          have hX_lt : X < p.1 * pK.2 := by
            have := Nat.lt_div_mul_add hpK2_pos (a := X)
            have hle : (X / pK.2 + 1) * pK.2 ≤ p.1 * pK.2 := Nat.mul_le_mul_right pK.2 (by omega)
            linarith [show (X / pK.2 + 1) * pK.2 = X / pK.2 * pK.2 + pK.2 by ring]
          have hreal : (X : ℝ) < (1 + δ) * (n : ℝ) := by
            have h1' : (X : ℝ) < (p.1 : ℝ) * (pK.2 : ℝ) := by exact_mod_cast hX_lt
            have h2' : (pK.2 : ℝ) ≤ (1 + δ) * (pK.1 : ℝ) := hpK_prop.2.2.2
            have h3' : (pK.1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp h2).1
            have h4' : (p.1 : ℝ) * (p.2 : ℝ) = (n : ℝ) := by exact_mod_cast hmul
            calc (X : ℝ) < (p.1 : ℝ) * (pK.2 : ℝ) := h1'
              _ ≤ (p.1 : ℝ) * ((1 + δ) * (pK.1 : ℝ)) :=
                  mul_le_mul_of_nonneg_left h2' (Nat.cast_nonneg p.1)
              _ ≤ (p.1 : ℝ) * ((1 + δ) * (p.2 : ℝ)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left h3' (by linarith only [hδ0])) (Nat.cast_nonneg p.1)
              _ = (1 + δ) * ((p.1 : ℝ) * (p.2 : ℝ)) := by ring
              _ = (1 + δ) * (n : ℝ) := by rw [h4']
          have hdiv : (X : ℝ) / (1 + δ) < (n : ℝ) := (div_lt_iff₀' (by linarith)).mpr hreal
          have hfl_le : (⌊(X : ℝ) / (1 + δ)⌋₊ : ℝ) ≤ (X : ℝ) / (1 + δ) := Nat.floor_le (by positivity)
          have : (⌊(X : ℝ) / (1 + δ)⌋₊ : ℝ) < (n : ℝ) := hfl_le.trans_lt hdiv
          have : ⌊(X : ℝ) / (1 + δ)⌋₊ < n := by exact_mod_cast this
          omega
        · dsimp only; rw [ite_eq_right h2, mul_zero]
      · dsimp only; rw [ite_eq_right h1, zero_mul]
    · rw [ite_eq_right hnX]
  · -- Norm bound `‖F_good n‖ ≤ τ(n)^5`.
    intro n
    have hswap : F_good n = ∑ p ∈ n.divisorsAntidiagonal,
        ∑ b ∈ goodMK, (if p.1 ∈ Finset.Icc b.1.1 b.1.2 then α p.1 else 0) *
                      (if p.2 ∈ Finset.Icc b.2.1 b.2.2 then β p.2 else 0) := by
      dsimp only [F_good, boxConv]; unfold dirConv; exact Finset.sum_comm
    rw [hswap]
    calc ‖∑ p ∈ n.divisorsAntidiagonal, _‖
        ≤ ∑ p ∈ n.divisorsAntidiagonal,
            ‖∑ b ∈ goodMK, (if p.1 ∈ Finset.Icc b.1.1 b.1.2 then α p.1 else 0) *
                           (if p.2 ∈ Finset.Icc b.2.1 b.2.2 then β p.2 else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ n.divisorsAntidiagonal, (n.divisors.card : ℝ) ^ 4 := by
          refine Finset.sum_le_sum fun p hp => ?_
          by_cases hex : ∃ b ∈ goodMK, p.1 ∈ Finset.Icc b.1.1 b.1.2 ∧ p.2 ∈ Finset.Icc b.2.1 b.2.2
          · obtain ⟨b₀, hb₀, h1, h2⟩ := hex
            rw [Finset.sum_eq_single b₀]
            · rw [ite_eq_left h1, ite_eq_left h2]; exact hpair_tau4 n p hp
            · intro b hb hne
              by_cases h1' : p.1 ∈ Finset.Icc b.1.1 b.1.2
              · by_cases h2' : p.2 ∈ Finset.Icc b.2.1 b.2.2
                · exact absurd (hall_disj b hb b₀ hb₀ p h1' h2' h1 h2) hne
                · rw [ite_eq_right h2', mul_zero]
              · rw [ite_eq_right h1', zero_mul]
            · intro hnot; exact absurd hb₀ hnot
          · push Not at hex
            have hz : ∑ b ∈ goodMK, (if p.1 ∈ Finset.Icc b.1.1 b.1.2 then α p.1 else 0) *
                (if p.2 ∈ Finset.Icc b.2.1 b.2.2 then β p.2 else 0) = 0 := by
              refine Finset.sum_eq_zero fun b hb => ?_
              by_cases h1' : p.1 ∈ Finset.Icc b.1.1 b.1.2
              · rw [ite_eq_right (hex b hb h1'), mul_zero]
              · rw [ite_eq_right h1', zero_mul]
            rw [hz, norm_zero]; positivity
      _ = (n.divisorsAntidiagonal.card : ℝ) * (n.divisors.card : ℝ) ^ 4 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (n.divisors.card : ℝ) ^ 5 := by rw [card_divisorsAntidiagonal_eq]; ring
  · -- Norm bound `‖F_tail n‖ ≤ τ(n)^5`.
    intro n
    dsimp only [F_tail]
    split_ifs
    · have hswap : F_tail_raw n = ∑ p ∈ n.divisorsAntidiagonal,
          ∑ pK ∈ kBlocks.toFinset,
            (if p.1 ∈ Finset.Icc M₁ M₂ ∧ M_hi pK < p.1 then α p.1 else 0) *
            (if p.2 ∈ Finset.Icc pK.1 pK.2 then β p.2 else 0) := by
        dsimp only [F_tail_raw]; unfold dirConv; exact Finset.sum_comm
      rw [hswap]
      calc ‖∑ p ∈ n.divisorsAntidiagonal, _‖
          ≤ ∑ p ∈ n.divisorsAntidiagonal,
              ‖∑ pK ∈ kBlocks.toFinset,
                (if p.1 ∈ Finset.Icc M₁ M₂ ∧ M_hi pK < p.1 then α p.1 else 0) *
                (if p.2 ∈ Finset.Icc pK.1 pK.2 then β p.2 else 0)‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ n.divisorsAntidiagonal, (n.divisors.card : ℝ) ^ 4 := by
            refine Finset.sum_le_sum fun p hp => ?_
            by_cases hex : ∃ pK ∈ kBlocks.toFinset, p.2 ∈ Finset.Icc pK.1 pK.2
            · obtain ⟨qK, hqK, hp2⟩ := hex
              have hp2_in : p.2 ∈ Finset.Icc K₁ K₂ := by
                have h1 := hk_mem qK (List.mem_toFinset.mp hqK); have h2 := Finset.mem_Icc.mp hp2
                exact Finset.mem_Icc.mpr ⟨h1.1.trans h2.1, h2.2.trans h1.2.2.1⟩
              obtain ⟨rK, _, hrK_u⟩ := hk_uniq p.2 hp2_in
              rw [Finset.sum_eq_single qK]
              · rw [ite_eq_left hp2]
                by_cases h1' : p.1 ∈ Finset.Icc M₁ M₂ ∧ M_hi qK < p.1
                · rw [ite_eq_left h1']; exact hpair_tau4 n p hp
                · rw [ite_eq_right h1', zero_mul, norm_zero]; positivity
              · intro pK hpK hne
                rw [ite_eq_right (fun hp2' => hne ((hrK_u pK ⟨List.mem_toFinset.mp hpK, hp2'⟩).trans
                  (hrK_u qK ⟨List.mem_toFinset.mp hqK, hp2⟩).symm)), mul_zero]
              · intro hnot; exact absurd hqK hnot
            · push Not at hex
              have hz : ∑ pK ∈ kBlocks.toFinset,
                  (if p.1 ∈ Finset.Icc M₁ M₂ ∧ M_hi pK < p.1 then α p.1 else 0) *
                  (if p.2 ∈ Finset.Icc pK.1 pK.2 then β p.2 else 0) = 0 :=
                Finset.sum_eq_zero fun pK hpK => by rw [ite_eq_right (hex pK hpK), mul_zero]
              rw [hz, norm_zero]; positivity
        _ = (n.divisorsAntidiagonal.card : ℝ) * (n.divisors.card : ℝ) ^ 4 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (n.divisors.card : ℝ) ^ 5 := by rw [card_divisorsAntidiagonal_eq]; ring
    · rw [norm_zero]; positivity

end
end Bfi47
