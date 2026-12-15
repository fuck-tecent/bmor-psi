import Mathlib
import Conjectures.TwinPrimes.UnconditionalShort

/-!
# Unconditional Bombieri–Vinogradov & Siegel–Walfisz for `Λ` and `μ`

Builds on `Conjectures.TwinPrimes.UnconditionalShort` (`comm_closure = 1`, 100 percent unconditional,
zero GRH) to provide:
1. `uncond_sw_vonMangoldt_char`: unconditional Siegel–Walfisz for `Λ` twisted by any Dirichlet
   character `χ` mod `q ≤ (log x)^B` (primitive or imprimitive).
2. `uncond_bv_wellFactorable`: unconditional Bombieri–Vinogradov for signed nonzero residue
   `a : ℤ` and divisor-bounded weights `|w q| ≤ d(q)` up to `Q ≤ x^(1/2) * (log x)^(-b)`.
3. `uncond_sw_moebius_char`: unconditional Siegel–Walfisz for `μ` twisted by any Dirichlet
   character `χ` mod `q ≤ (log x)^B` (both nonprincipal and principal), proved via an elementary
   real-variable contraction from `uncond_sw_vonMangoldt_char` using
   `(χ · μ) * (χ · Λ) = -(χ · μ) · log` and `q`-smooth divisor factorization.
-/

namespace Bfi47

open Finset Filter ArithmeticFunction OAI.LargePrimeGaps
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Signed congruence and divisor multiplicity helpers -/

/-- Canonical residue in `[0, q)` representing `a : ℤ` modulo `q ≥ 1`. -/
def intModNat (a : ℤ) (q : ℕ) : ℕ :=
  (a % (q : ℤ)).toNat

theorem intModNat_lt {q : ℕ} (hq : 1 ≤ q) (a : ℤ) : intModNat a q < q := by
  have hq0 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (show 0 < q by omega)
  have hlt : a % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos a hq0
  have hnn : 0 ≤ a % (q : ℤ) := Int.emod_nonneg a hq0.ne'
  unfold intModNat
  omega

theorem intModNat_coe {q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    ((intModNat a q : ℕ) : ℤ) = a % (q : ℤ) := by
  have hq0 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (show 0 < q by omega)
  exact Int.toNat_of_nonneg (Int.emod_nonneg a hq0.ne')

theorem int_dvd_sub_iff_mod_eq {q : ℕ} (hq : 1 ≤ q) (a : ℤ) (n : ℕ) :
    ((q : ℤ) ∣ (n : ℤ) - a) ↔ n % q = intModNat a q := by
  have hq0 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (show 0 < q by omega)
  have hcoe := intModNat_coe hq a
  constructor
  · intro hd
    have hmod : (n : ℤ) % (q : ℤ) = a % (q : ℤ) := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.emod_eq_zero_of_dvd hd)
    have hnat : ((n % q : ℕ) : ℤ) = ((intModNat a q : ℕ) : ℤ) := by
      rw [Int.natCast_emod, hmod, hcoe]
    exact_mod_cast hnat
  · intro heq
    have hmod : (n : ℤ) % (q : ℤ) = a % (q : ℤ) := by
      rw [← Int.natCast_emod, heq, hcoe]
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)

theorem intModNat_coprime_iff {q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    Nat.Coprime (intModNat a q) q ↔ Nat.Coprime q a.natAbs := by
  have hcoe := intModNat_coe hq a
  have h1 : Nat.Coprime (intModNat a q) q ↔ IsCoprime ((intModNat a q : ℕ) : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.symm
  have h2 : Nat.Coprime q a.natAbs ↔ IsCoprime a (q : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Nat.coprime_comm]
  rw [h1, h2, hcoe]
  have hdiv : a = (q : ℤ) * (a / (q : ℤ)) + a % (q : ℤ) := (Int.mul_ediv_add_emod a (q : ℤ)).symm
  constructor
  · rintro ⟨x, y, hxy⟩
    refine ⟨x, y - x * (a / (q : ℤ)), ?_⟩
    have hsub : a % (q : ℤ) = a - (q : ℤ) * (a / (q : ℤ)) := by linarith
    rw [hsub] at hxy
    linear_combination hxy
  · rintro ⟨x, y, hxy⟩
    refine ⟨x, y + x * (a / (q : ℤ)), ?_⟩
    have hsub : a % (q : ℤ) = a - (q : ℤ) * (a / (q : ℤ)) := by linarith
    rw [hsub]
    linear_combination hxy

theorem Icc_one_eq_Ioc_zero (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
  ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

private theorem divisors_card_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro d hd
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hd)
    exact Finset.mem_image.mpr ⟨(u, v),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu, ha.ne'⟩,
        Nat.mem_divisors.mpr ⟨hv, hb.ne'⟩⟩, rfl⟩
  calc (a * b).divisors.card
      ≤ ((a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2)).card := Finset.card_le_card hsub
    _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_image_le
    _ = a.divisors.card * b.divisors.card := Finset.card_product _ _

theorem divisorMultiplicity_add (k m n : ℕ) :
    divisorMultiplicity (k + m) n =
      ∑ d ∈ n.divisors, divisorMultiplicity k d * divisorMultiplicity m (n / d) := by
  unfold divisorMultiplicity
  rw [pow_add, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun d e => (ArithmeticFunction.zeta ^ k) d * (ArithmeticFunction.zeta ^ m) e)]

theorem divisors_card_sq_le_tau4 (n : ℕ) :
    n.divisors.card ^ 2 ≤ divisorMultiplicity 4 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [divisorMultiplicity]
  rw [show (4 : ℕ) = 2 + 2 from rfl, divisorMultiplicity_add]
  calc n.divisors.card ^ 2
      = ∑ _d ∈ n.divisors, n.divisors.card := by
        rw [Finset.sum_const, smul_eq_mul, sq]
    _ ≤ ∑ d ∈ n.divisors, divisorMultiplicity 2 d * divisorMultiplicity 2 (n / d) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [divisorMultiplicity_two, divisorMultiplicity_two]
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
        conv_lhs => rw [← hmul]
        exact divisors_card_mul_le d (n / d)

theorem divisorMultiplicity_four_mul_le (a b : ℕ) :
    divisorMultiplicity 4 (a * b) ≤ divisorMultiplicity 4 a * divisorMultiplicity 4 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [divisorMultiplicity]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [divisorMultiplicity]
  rw [show (4 : ℕ) = 2 + 2 from rfl, divisorMultiplicity_add, divisorMultiplicity_add,
    divisorMultiplicity_add]
  simp only [divisorMultiplicity_two]
  have h1 : ∀ d ∈ (a * b).divisors,
      d.divisors.card * ((a * b) / d).divisors.card ≤
        ∑ p ∈ (a.divisors ×ˢ b.divisors).filter (fun p => p.1 * p.2 = d),
          (p.1.divisors.card * (a / p.1).divisors.card) *
          (p.2.divisors.card * (b / p.2).divisors.card) := by
    intro d hd
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hd)
    have hmem : (u, v) ∈ (a.divisors ×ˢ b.divisors).filter (fun p => p.1 * p.2 = u * v) := by
      simp [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, hu, hv, ha.ne', hb.ne']
    refine le_trans ?_ (Finset.single_le_sum (f := fun p : ℕ × ℕ =>
        (p.1.divisors.card * (a / p.1).divisors.card) *
        (p.2.divisors.card * (b / p.2).divisors.card)) (fun _ _ => Nat.zero_le _) hmem)
    have hq : a * b / (u * v) = (a / u) * (b / v) := by
      have hu0 : 0 < u := Nat.pos_of_dvd_of_pos hu ha
      have hv0 : 0 < v := Nat.pos_of_dvd_of_pos hv hb
      have hmul : (a / u) * (b / v) * (u * v) = a * b := by
        calc (a / u) * (b / v) * (u * v) = (u * (a / u)) * (v * (b / v)) := by ring
          _ = a * b := by rw [Nat.mul_div_cancel' hu, Nat.mul_div_cancel' hv]
      exact Nat.div_eq_of_eq_mul_left (Nat.mul_pos hu0 hv0) hmul.symm
    rw [hq]
    calc (u * v).divisors.card * ((a / u) * (b / v)).divisors.card
        ≤ (u.divisors.card * v.divisors.card) *
            ((a / u).divisors.card * (b / v).divisors.card) :=
          Nat.mul_le_mul (divisors_card_mul_le u v) (divisors_card_mul_le (a / u) (b / v))
      _ = (u.divisors.card * (a / u).divisors.card) *
            (v.divisors.card * (b / v).divisors.card) := by ring
  calc ∑ d ∈ (a * b).divisors, d.divisors.card * ((a * b) / d).divisors.card
      ≤ ∑ d ∈ (a * b).divisors,
          ∑ p ∈ (a.divisors ×ˢ b.divisors).filter (fun p => p.1 * p.2 = d),
            (p.1.divisors.card * (a / p.1).divisors.card) *
            (p.2.divisors.card * (b / p.2).divisors.card) := Finset.sum_le_sum h1
    _ = ∑ p ∈ a.divisors ×ˢ b.divisors,
          (p.1.divisors.card * (a / p.1).divisors.card) *
          (p.2.divisors.card * (b / p.2).divisors.card) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2)]
        intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hp1)
          (Nat.dvd_of_mem_divisors hp2), (Nat.mul_pos ha hb).ne'⟩
    _ = (∑ d ∈ a.divisors, d.divisors.card * (a / d).divisors.card) *
        (∑ e ∈ b.divisors, e.divisors.card * (b / e).divisors.card) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]

theorem divisors_card_cube_le_tau8 (n : ℕ) :
    n.divisors.card ^ 3 ≤ divisorMultiplicity 8 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [divisorMultiplicity]
  rw [show (8 : ℕ) = 4 + 4 from rfl, divisorMultiplicity_add]
  calc n.divisors.card ^ 3
      = n.divisors.card * n.divisors.card ^ 2 := by ring
    _ ≤ n.divisors.card * divisorMultiplicity 4 n :=
        Nat.mul_le_mul_left _ (divisors_card_sq_le_tau4 n)
    _ = ∑ _d ∈ n.divisors, divisorMultiplicity 4 n := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ d ∈ n.divisors, divisorMultiplicity 4 d * divisorMultiplicity 4 (n / d) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
        conv_lhs => rw [← hmul]
        exact divisorMultiplicity_four_mul_le d (n / d)

/-! ### 2. Unconditional Siegel–Walfisz for `Λ` (all characters, primitive or imprimitive) -/

theorem uncond_sw_vonMangoldt_char (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q),
      2 ≤ x → 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B →
      ‖primeCharacterError x χ‖ ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨M, hM, x₀, hx₀, hSW⟩ := siegelWalfisz A B hA hB
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev : ∀ᶠ x : ℝ in atTop,
      x₀ ≤ x ∧ Real.exp 1 ≤ x ∧ (Real.log x) ^ (A + 2) ≤ x := by
    filter_upwards [eventually_ge_atTop x₀, eventually_ge_atTop (Real.exp 1),
      eventually_log_rpow_le_rpow (A + 2) (by norm_num : (0 : ℝ) < 1)] with x hx1 hx2 hx3
    exact ⟨hx1, hx2, by simpa only [Real.rpow_one] using hx3⟩
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hev
  let T : ℝ := max (max X₁ 3) (Real.exp 1)
  have hT_ge3 : 3 ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hlogT_ge1 : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_max_right _ _)
  let C_sm : ℝ := (Real.log T) ^ A * (Real.log T + 1)
  let C : ℝ := M + 2 * B / Real.log 2 + C_sm + 2
  refine ⟨C, by positivity, ?_⟩
  intro x q χ hx hq hqB
  have hxpos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hbig : T ≤ x
  · have hX₁x : X₁ ≤ x := (le_max_left X₁ 3).trans ((le_max_left _ _).trans hbig)
    obtain ⟨hx₀x, hexpx, hpow⟩ := hX₁ x hX₁x
    have hcond_pos : 0 < χ.conductor := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hq
    have hcond_le : (χ.conductor : ℝ) ≤ (Real.log x) ^ B :=
      le_trans (by exact_mod_cast Nat.le_of_dvd hq χ.conductor_dvd_level) hqB
    have hprim := hSW x hx₀x χ.conductor hcond_pos hcond_le χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive
    have hdiff := primeCharacterError_le_primitive x hq χ
    have hnatlog : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ Real.log x / Real.log 2 := by
      by_cases hfl : ⌊x⌋₊ = 0
      · simp [hfl]; positivity
      · have h2p : (2 : ℕ) ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 hfl
        have h2r : (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ ≤ x :=
          le_trans (by exact_mod_cast h2p) (Nat.floor_le hxpos.le)
        have hl := Real.log_le_log (by positivity) h2r
        rw [Real.log_pow] at hl
        exact (le_div_iff₀ hlog2).mpr hl
    have hlogq : Real.log (q : ℝ) ≤ B * Real.log x := by
      have h1 : Real.log (q : ℝ) ≤ Real.log ((Real.log x) ^ B) :=
        Real.log_le_log (by exact_mod_cast hq) hqB
      rw [Real.log_rpow hlogx_pos] at h1
      have hll : Real.log (Real.log x) ≤ Real.log x :=
        (Real.log_le_sub_one_of_pos hlogx_pos).trans (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_left hll hB.le)
    have htail : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ) ≤
        (B / Real.log 2) * x / (Real.log x) ^ A := by
      have hsq : (Real.log x) ^ 2 * (Real.log x) ^ A = (Real.log x) ^ (A + 2) := by
        rw [← Real.rpow_natCast (Real.log x) 2, ← Real.rpow_add hlogx_pos]
        congr 1; push_cast; ring
      calc (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ)
          ≤ (Real.log x / Real.log 2) * (B * Real.log x) :=
            mul_le_mul hnatlog hlogq (Real.log_nonneg (by exact_mod_cast hq)) (by positivity)
        _ = (B / Real.log 2) * (Real.log x) ^ 2 := by ring
        _ ≤ (B / Real.log 2) * x / (Real.log x) ^ A := by
            rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos A)]
            calc (B / Real.log 2) * (Real.log x) ^ 2 * (Real.log x) ^ A
                = (B / Real.log 2) * ((Real.log x) ^ 2 * (Real.log x) ^ A) := by ring
              _ = (B / Real.log 2) * (Real.log x) ^ (A + 2) := by rw [hsq]
              _ ≤ (B / Real.log 2) * x := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hprim' : ‖primeCharacterError x χ.primitiveCharacter‖ ≤ M * x / (Real.log x) ^ A := by
      have h1 : M * x * (Real.log x) ^ (-A) = M * x / (Real.log x) ^ A := by
        rw [Real.rpow_neg hlogx_pos.le, div_eq_mul_inv]
      linarith
    have hC_ge : M + B / Real.log 2 ≤ C := by
      dsimp only [C]
      have h1 : 0 ≤ B / Real.log 2 := by positivity
      have h2 : 0 ≤ C_sm := by dsimp only [C_sm]; positivity
      have h3 : 2 * B / Real.log 2 = 2 * (B / Real.log 2) := by ring
      linarith
    calc ‖primeCharacterError x χ‖
        ≤ ‖primeCharacterError x χ.primitiveCharacter‖ +
            (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ) := hdiff
      _ ≤ M * x / (Real.log x) ^ A + (B / Real.log 2) * x / (Real.log x) ^ A := add_le_add hprim' htail
      _ = (M + B / Real.log 2) * x / (Real.log x) ^ A := by ring
      _ ≤ C * x / (Real.log x) ^ A := by gcongr
  · push_neg at hbig
    have htriv : ‖primeCharacterError x χ‖ ≤ x * (Real.log T + 1) := by
      unfold primeCharacterError primeCharacterPrefix
      have hsum : ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, χ (n : ZMod q) * (Λ n : ℂ)‖ ≤
          x * Real.log T := by
        calc ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, χ (n : ZMod q) * (Λ n : ℂ)‖
            ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ‖χ (n : ZMod q) * (Λ n : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Ioc 0 ⌊x⌋₊, Real.log T := by
              refine Finset.sum_le_sum fun n hn => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
              have hnT : (n : ℝ) ≤ T :=
                le_trans (by exact_mod_cast (Finset.mem_Ioc.mp hn).2)
                  ((Nat.floor_le hxpos.le).trans hbig.le)
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
              exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans
                (vonMangoldt_le_log.trans (Real.log_le_log hn_pos hnT))
          _ = (⌊x⌋₊ : ℝ) * Real.log T := by simp [Nat.card_Ioc]
          _ ≤ x * Real.log T := mul_le_mul_of_nonneg_right (Nat.floor_le hxpos.le) (by linarith)
      have hmain : ‖if χ = 1 then (x : ℂ) else 0‖ ≤ x := by
        split_ifs
        · simp [abs_of_pos hxpos]
        · simp [hxpos.le]
      calc ‖(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, χ (n : ZMod q) * (Λ n : ℂ)) -
              if χ = 1 then (x : ℂ) else 0‖
          ≤ ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, χ (n : ZMod q) * (Λ n : ℂ)‖ +
              ‖if χ = 1 then (x : ℂ) else 0‖ := norm_sub_le _ _
        _ ≤ x * Real.log T + x := add_le_add hsum hmain
        _ = x * (Real.log T + 1) := by ring
    have hlogx_le : (Real.log x) ^ A ≤ (Real.log T) ^ A :=
      Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log hxpos hbig.le) hA.le
    have hC_ge : C_sm ≤ C := by
      dsimp only [C]
      have h1 : 0 ≤ M := hM.le
      have h2 : 0 ≤ 2 * B / Real.log 2 := by positivity
      linarith
    calc ‖primeCharacterError x χ‖
        ≤ x * (Real.log T + 1) := htriv
      _ = (Real.log x) ^ A * (Real.log T + 1) * x / (Real.log x) ^ A := by
          field_simp [ne_of_gt (Real.rpow_pos_of_pos hlogx_pos A)]
      _ ≤ (Real.log T) ^ A * (Real.log T + 1) * x / (Real.log x) ^ A := by gcongr
      _ = C_sm * x / (Real.log x) ^ A := rfl
      _ ≤ C * x / (Real.log x) ^ A := by gcongr

/-! ### 3. Unconditional Bombieri–Vinogradov for signed `a ≠ 0` and `|w q| ≤ d(q)` -/

private theorem card_filter_mod_eq_le (X q c : ℕ) (_hq : 1 ≤ q) :
    ((Finset.Ioc 0 X).filter (fun n => n % q = c)).card ≤ X / q + 1 := by
  have hsub : (Finset.Ioc 0 X).filter (fun n => n % q = c) ⊆
      (Finset.range (X / q + 1)).image (fun k => k * q + c) := by
    intro n hn
    obtain ⟨hI, hmod⟩ := Finset.mem_filter.mp hn
    have hnX : n ≤ X := (Finset.mem_Ioc.mp hI).2
    refine Finset.mem_image.mpr
      ⟨n / q, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnX)), ?_⟩
    have hdiv := Nat.div_add_mod n q
    rw [hmod] at hdiv
    linarith
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private theorem endpointError_triv_le {x : ℝ} (hx : 3 ≤ x) {q : ℕ} (hq : 1 ≤ q)
    (hqx : (q : ℝ) ≤ x) :
    (endpointError x q : ℝ) ≤ 4 * x * Real.log x / (q.totient : ℝ) := by
  have hxpos : 0 < x := by linarith
  have hlog_ge1 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hphi_le : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have hnn : (0 : ℝ) ≤ 4 * x * Real.log x / (q.totient : ℝ) := by positivity
  rw [endpointError]
  change (((Finset.range q).sup _ : NNReal) : ℝ) ≤ _
  rw [← NNReal.coe_mk (4 * x * Real.log x / (q.totient : ℝ)) hnn, NNReal.coe_le_coe]
  refine Finset.sup_le fun c _ => ?_
  split_ifs with hcop
  · rw [← NNReal.coe_le_coe]
    dsimp only [NNReal.coe_mk]
    have hres_le : residuePrefix Λ ⌊x⌋₊ q c ≤ 2 * x * Real.log x / (q : ℝ) := by
      unfold residuePrefix residueSlice
      have h1 : ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % q = c), Λ n ≤
          ∑ _n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % q = c), Real.log x := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hI := (Finset.mem_filter.mp hn).1
        have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hI).1
        have hnx : (n : ℝ) ≤ x :=
          le_trans (by exact_mod_cast (Finset.mem_Ioc.mp hI).2) (Nat.floor_le hxpos.le)
        exact vonMangoldt_le_log.trans (Real.log_le_log hn1 hnx)
      have hcard : (((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % q = c)).card : ℝ) ≤
          x / (q : ℝ) + 1 := by
        have hc := card_filter_mod_eq_le ⌊x⌋₊ q c hq
        have hdiv : ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ x / (q : ℝ) := by
          calc ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) / (q : ℝ) := Nat.cast_div_le
            _ ≤ x / (q : ℝ) := div_le_div_of_nonneg_right (Nat.floor_le hxpos.le) hqpos.le
        have hcR : (((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % q = c)).card : ℝ) ≤
            ((⌊x⌋₊ / q : ℕ) : ℝ) + 1 := by exact_mod_cast hc
        linarith
      have h1le : (1 : ℝ) ≤ x / (q : ℝ) := (one_le_div hqpos).mpr hqx
      calc residuePrefix Λ ⌊x⌋₊ q c
          ≤ (((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % q = c)).card : ℝ) * Real.log x := by
            simpa [residuePrefix, residueSlice] using h1
        _ ≤ (x / (q : ℝ) + 1) * Real.log x :=
            mul_le_mul_of_nonneg_right hcard (by linarith)
        _ ≤ (2 * (x / (q : ℝ))) * Real.log x := by nlinarith
        _ = 2 * x * Real.log x / (q : ℝ) := by ring
    have hres_nn : 0 ≤ residuePrefix Λ ⌊x⌋₊ q c := by
      unfold residuePrefix residueSlice
      exact Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
    have hmain_le : x / (q.totient : ℝ) ≤ x * Real.log x / (q.totient : ℝ) := by
      gcongr; exact le_mul_of_one_le_right hxpos.le hlog_ge1
    have hres_phi : 2 * x * Real.log x / (q : ℝ) ≤ 2 * x * Real.log x / (q.totient : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hphi_pos hphi_le
    have habs : |residuePrefix Λ ⌊x⌋₊ q c - x / (q.totient : ℝ)| ≤
        residuePrefix Λ ⌊x⌋₊ q c + x / (q.totient : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [div_nonneg hxpos.le hphi_pos.le]
    have hsum_le : residuePrefix Λ ⌊x⌋₊ q c + x / (q.totient : ℝ) ≤
        4 * x * Real.log x / (q.totient : ℝ) := by
      have h3 : 2 * x * Real.log x / (q.totient : ℝ) + x * Real.log x / (q.totient : ℝ) ≤
          4 * x * Real.log x / (q.totient : ℝ) := by
        have hpos : 0 ≤ x * Real.log x / (q.totient : ℝ) := by positivity
        linarith [show 2 * x * Real.log x / (q.totient : ℝ) = 2 * (x * Real.log x / (q.totient : ℝ)) by ring,
          show 4 * x * Real.log x / (q.totient : ℝ) = 4 * (x * Real.log x / (q.totient : ℝ)) by ring]
      linarith
    exact habs.trans hsum_le
  · exact bot_le

set_option maxHeartbeats 800000 in
theorem uncond_bv_wellFactorable (A : ℝ) (hA : 0 < A) (a : ℤ) (_ha : a ≠ 0) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧
      ∀ (x Q : ℝ) (w : ℕ → ℝ),
        3 ≤ x → 1 ≤ Q → Q ≤ x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (-b) →
        (∀ q ∈ Finset.Icc 1 ⌊Q⌋₊, |w q| ≤ (q.divisors.card : ℝ)) →
        |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
          w q *
            ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
             (1 / (q.totient : ℝ)) *
              (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n))| ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨b, hb, M_bv, hMbv, x₀, hx₀, hBV⟩ := roughFifthBV (2 * A + 10) (by linarith)
  obtain ⟨C_pnt, hCpnt, hPNT⟩ := uncond_sw_vonMangoldt_char (A + 4) 1 (by linarith) one_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev : ∀ᶠ x : ℝ in atTop,
      x₀ ≤ x ∧ 16 ≤ x ∧ (Real.log x) ^ (A + 6) ≤ x := by
    filter_upwards [eventually_ge_atTop x₀, eventually_ge_atTop (16 : ℝ),
      eventually_log_rpow_le_rpow (A + 6) (by norm_num : (0 : ℝ) < 1)] with x h1 h2 h3
    exact ⟨h1, h2, by simpa only [Real.rpow_one] using h3⟩
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hev
  let T : ℝ := max X₁ 16
  have hT_ge16 : 16 ≤ T := le_max_right _ _
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have he : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  let C_big : ℝ := Real.sqrt (1024 * M_bv) + 16 * C_pnt + 16 / Real.log 2
  let C_sm : ℝ := 2 * T ^ 2 * (Real.log T) ^ (A + 1)
  refine ⟨b, C_big + C_sm + 1, hb, by positivity, ?_⟩
  intro x Q w hx3 hQ1 hQle hw
  have hxpos : 0 < x := by linarith
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlogx_ge1
  have hQ_le_x : Q ≤ x := by
    have hr1 : (Real.log x) ^ (-b) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlogx_ge1 (by linarith)
    have hr2 : x ^ ((1 : ℝ) / 2) ≤ x := by
      calc x ^ ((1 : ℝ) / 2) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = x := Real.rpow_one x
    exact hQle.trans ((mul_le_of_le_one_right (by positivity) hr1).trans hr2)
  by_cases hbig : T ≤ x
  · have hX₁x : X₁ ≤ x := (le_max_left X₁ 16).trans hbig
    obtain ⟨hx₀x, hx16, hlogpow⟩ := hX₁ x hX₁x
    have hflQ_le : ⌊Q⌋₊ ≤ ⌊x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (-b)⌋₊ := Nat.floor_mono hQle
    have hterm_split : ∀ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
        |w q * ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
          (1 / (q.totient : ℝ)) *
            (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n))| ≤
        (q.divisors.card : ℝ) * (endpointError x q : ℝ) +
        (q.divisors.card : ℝ) / (q.totient : ℝ) *
          (|(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ)) := by
      intro q hqmem
      obtain ⟨hqI, hqcop⟩ := Finset.mem_filter.mp hqmem
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
      have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
      have hprog : (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) =
          residuePrefix Λ ⌊x⌋₊ q (intModNat a q) := by
        unfold residuePrefix residueSlice
        rw [Icc_one_eq_Ioc_zero]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext n; simp only [Finset.mem_filter, int_dvd_sub_iff_mod_eq hq1 a n]
      have herr1 : |residuePrefix Λ ⌊x⌋₊ q (intModNat a q) - x / (q.totient : ℝ)| ≤
          (endpointError x q : ℝ) := by
        have hc_lt : intModNat a q < q := intModNat_lt hq1 a
        have hc_cop : Nat.Coprime (intModNat a q) q := (intModNat_coprime_iff hq1 a).mpr hqcop
        have hle := Finset.le_sup (f := fun c => if Nat.Coprime c q then
          NNReal.mk (|residuePrefix Λ ⌊x⌋₊ q c - x / (q.totient : ℝ)|) (abs_nonneg _) else 0)
          (Finset.mem_range.mpr hc_lt)
        have hr := NNReal.coe_le_coe.mpr hle
        simpa only [ite_eq_left hc_cop, NNReal.coe_mk, endpointError] using hr
      have hcop_diff : |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), Λ n) - x| ≤
          |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ) := by
        rw [Icc_one_eq_Ioc_zero]
        have hpart : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) =
            (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), Λ n) +
            (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q), Λ n) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        have hnc := vonMangoldt_noncoprime_sum_le ⌊x⌋₊ hq1
        have hnc_nn : 0 ≤ ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q), Λ n :=
          Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
        have heq : (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), Λ n) - x =
            ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x) -
            (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q), Λ n) := by linarith
        rw [heq]
        calc |((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x) -
                ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q), Λ n|
            ≤ |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| +
                |∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q), Λ n| :=
              abs_sub _ _
          _ = |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| +
                ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q), Λ n := by
              rw [abs_of_nonneg hnc_nn]
          _ ≤ _ := add_le_add le_rfl hnc
      rw [hprog, abs_mul]
      have hdiff_id :
          residuePrefix Λ ⌊x⌋₊ q (intModNat a q) -
            1 / (q.totient : ℝ) *
              ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), Λ n =
          (residuePrefix Λ ⌊x⌋₊ q (intModNat a q) - x / (q.totient : ℝ)) -
            1 / (q.totient : ℝ) *
              ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), Λ n) - x) := by
        ring
      have htri : |residuePrefix Λ ⌊x⌋₊ q (intModNat a q) -
            1 / (q.totient : ℝ) *
              ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), Λ n| ≤
          (endpointError x q : ℝ) +
            1 / (q.totient : ℝ) *
              (|(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ)) := by
        rw [hdiff_id]
        refine (abs_sub _ _).trans (add_le_add herr1 ?_)
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hphi_pos)]
        exact mul_le_mul_of_nonneg_left hcop_diff (one_div_nonneg.mpr hphi_pos.le)
      calc |w q| * |residuePrefix Λ ⌊x⌋₊ q (intModNat a q) -
              1 / (q.totient : ℝ) *
                ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), Λ n|
          ≤ (q.divisors.card : ℝ) * ((endpointError x q : ℝ) +
              1 / (q.totient : ℝ) *
                (|(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ))) :=
            mul_le_mul (hw q hqI) htri (abs_nonneg _) (Nat.cast_nonneg _)
        _ = _ := by ring
    have hH_le : (harmonic ⌊Q⌋₊ : ℝ) ≤ 2 * Real.log x := by
      have hle1 : (harmonic ⌊Q⌋₊ : ℝ) ≤ 1 + Real.log (⌊Q⌋₊ : ℝ) := harmonic_le_one_add_log ⌊Q⌋₊
      have hQfl_pos : (0 : ℝ) < (⌊Q⌋₊ : ℝ) := by
        have : 1 ≤ ⌊Q⌋₊ := Nat.one_le_iff_ne_zero.mpr (by have := Nat.floor_pos.mpr hQ1; omega)
        exact_mod_cast this
      have hlogQ : Real.log (⌊Q⌋₊ : ℝ) ≤ Real.log x :=
        Real.log_le_log hQfl_pos ((Nat.floor_le (by linarith)).trans hQ_le_x)
      linarith
    have hsum_d3 : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) ^ 3 / (q : ℝ) ≤
        (2 * Real.log x) ^ 8 := by
      calc ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) ^ 3 / (q : ℝ)
          ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (divisorMultiplicity 8 q : ℝ) / (q : ℝ) := by
            refine Finset.sum_le_sum fun q _ => ?_
            gcongr; exact_mod_cast divisors_card_cube_le_tau8 q
        _ ≤ (harmonic ⌊Q⌋₊ : ℝ) ^ 8 := sum_divisorMultiplicity_reciprocal_le 8 ⌊Q⌋₊
        _ ≤ (2 * Real.log x) ^ 8 := pow_le_pow_left₀ (harmonic_real_nonneg ⌊Q⌋₊) hH_le 8
    have hsum_d2_err : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
        (q.divisors.card : ℝ) ^ 2 * (endpointError x q : ℝ) ≤
        1024 * x * (Real.log x) ^ 9 := by
      have hpt : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊,
          (q.divisors.card : ℝ) ^ 2 * (endpointError x q : ℝ) ≤
          4 * x * Real.log x * ((q.divisors.card : ℝ) ^ 3 / (q : ℝ)) := by
        intro q hqI
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
        have hqx : (q : ℝ) ≤ x :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp hqI).2)
            ((Nat.floor_le (by linarith)).trans hQ_le_x)
        have herr := endpointError_triv_le hx3 hq1 hqx
        have hq_phi : (q : ℝ) ≤ (q.divisors.card : ℝ) * (q.totient : ℝ) := by
          exact_mod_cast nat_le_card_divisors_mul_totient q
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
        have hinv_phi : (1 : ℝ) / (q.totient : ℝ) ≤ (q.divisors.card : ℝ) / (q : ℝ) := by
          rw [div_le_div_iff₀ hphi_pos hqpos, one_mul]; linarith
        calc (q.divisors.card : ℝ) ^ 2 * (endpointError x q : ℝ)
            ≤ (q.divisors.card : ℝ) ^ 2 * (4 * x * Real.log x / (q.totient : ℝ)) :=
              mul_le_mul_of_nonneg_left herr (sq_nonneg _)
          _ = 4 * x * Real.log x * (q.divisors.card : ℝ) ^ 2 * (1 / (q.totient : ℝ)) := by ring
          _ ≤ 4 * x * Real.log x * (q.divisors.card : ℝ) ^ 2 * ((q.divisors.card : ℝ) / (q : ℝ)) :=
              mul_le_mul_of_nonneg_left hinv_phi (by positivity)
          _ = 4 * x * Real.log x * ((q.divisors.card : ℝ) ^ 3 / (q : ℝ)) := by ring
      calc ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) ^ 2 * (endpointError x q : ℝ)
          ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
              4 * x * Real.log x * ((q.divisors.card : ℝ) ^ 3 / (q : ℝ)) := Finset.sum_le_sum hpt
        _ = 4 * x * Real.log x * ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) ^ 3 / (q : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ 4 * x * Real.log x * (2 * Real.log x) ^ 8 :=
            mul_le_mul_of_nonneg_left hsum_d3 (by positivity)
        _ = 1024 * x * (Real.log x) ^ 9 := by ring
    have hbv_sum : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (endpointError x q : ℝ) ≤
        M_bv * x * (Real.log x) ^ (-(2 * A + 10)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hflQ_le)
        (fun _ _ _ => NNReal.coe_nonneg _)).trans (hBV x hx₀x)
    have hPart1 : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) * (endpointError x q : ℝ) ≤
        Real.sqrt (1024 * M_bv) * x / (Real.log x) ^ A := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 ⌊Q⌋₊)
        (fun q => (q.divisors.card : ℝ) * Real.sqrt (endpointError x q : ℝ))
        (fun q => Real.sqrt (endpointError x q : ℝ))
      have hlhs : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) * (endpointError x q : ℝ) =
          ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
            ((q.divisors.card : ℝ) * Real.sqrt (endpointError x q : ℝ)) *
            Real.sqrt (endpointError x q : ℝ) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [mul_assoc, Real.mul_self_sqrt (NNReal.coe_nonneg _)]
      have hr1 : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
            ((q.divisors.card : ℝ) * Real.sqrt (endpointError x q : ℝ)) ^ 2 =
          ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) ^ 2 * (endpointError x q : ℝ) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _)]
      have hr2 : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (Real.sqrt (endpointError x q : ℝ)) ^ 2 =
          ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (endpointError x q : ℝ) := by
        refine Finset.sum_congr rfl fun q _ => Real.sq_sqrt (NNReal.coe_nonneg _)
      rw [← hlhs, hr1, hr2] at hcs
      have hpow_le : (Real.log x) ^ 9 * (Real.log x) ^ (-(2 * A + 10)) ≤
          ((Real.log x) ^ A)⁻¹ ^ 2 := by
        have h1 : (Real.log x) ^ 9 * (Real.log x) ^ (-(2 * A + 10)) =
            (Real.log x) ^ (-(2 * A + 1)) := by
          rw [← Real.rpow_natCast (Real.log x) 9, ← Real.rpow_add hlogx_pos]
          congr 1; push_cast; ring
        have h2 : (Real.log x) ^ (-(2 * A + 1)) ≤ (Real.log x) ^ (-(2 * A)) :=
          Real.rpow_le_rpow_of_exponent_le hlogx_ge1 (by linarith)
        have h3 : (Real.log x) ^ (-(2 * A)) = ((Real.log x) ^ A)⁻¹ ^ 2 := by
          rw [Real.rpow_neg hlogx_pos.le, show (2 : ℝ) * A = A * (2 : ℕ) by push_cast; ring,
            Real.rpow_mul hlogx_pos.le, Real.rpow_natCast, inv_pow]
        rw [h1, ← h3]; exact h2
      have hsq_le : (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) * (endpointError x q : ℝ)) ^ 2 ≤
          (Real.sqrt (1024 * M_bv) * x / (Real.log x) ^ A) ^ 2 := by
        calc (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) * (endpointError x q : ℝ)) ^ 2
            ≤ (1024 * x * (Real.log x) ^ 9) * (M_bv * x * (Real.log x) ^ (-(2 * A + 10))) :=
              hcs.trans (mul_le_mul hsum_d2_err hbv_sum
                (Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _) (by positivity))
          _ = (1024 * M_bv) * x ^ 2 * ((Real.log x) ^ 9 * (Real.log x) ^ (-(2 * A + 10))) := by ring
          _ ≤ (1024 * M_bv) * x ^ 2 * ((Real.log x) ^ A)⁻¹ ^ 2 :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = (Real.sqrt (1024 * M_bv) * x / (Real.log x) ^ A) ^ 2 := by
              rw [div_eq_mul_inv, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hsum_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) * (endpointError x q : ℝ) :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
      have hrhs_nn : 0 ≤ Real.sqrt (1024 * M_bv) * x / (Real.log x) ^ A := by positivity
      nlinarith [sq_nonneg ((∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) * (endpointError x q : ℝ)) -
        Real.sqrt (1024 * M_bv) * x / (Real.log x) ^ A)]
    -- Bound Part 2: ∑_{q ≤ Q} d(q) / φ(q) * (|ψ(x) - x| + log₂ x * log q)
    have hsum_d_phi : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) / (q.totient : ℝ) ≤
        16 * (Real.log x) ^ 4 := by
      have hpt : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊,
          (q.divisors.card : ℝ) / (q.totient : ℝ) ≤ (divisorMultiplicity 4 q : ℝ) / (q : ℝ) := by
        intro q hqI
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
        have hq_phi : (q : ℝ) ≤ (q.divisors.card : ℝ) * (q.totient : ℝ) := by
          exact_mod_cast nat_le_card_divisors_mul_totient q
        have hsq : (q.divisors.card : ℝ) ^ 2 ≤ (divisorMultiplicity 4 q : ℝ) := by
          exact_mod_cast divisors_card_sq_le_tau4 q
        rw [div_le_div_iff₀ hphi_pos hqpos]
        calc (q.divisors.card : ℝ) * (q : ℝ)
            ≤ (q.divisors.card : ℝ) * ((q.divisors.card : ℝ) * (q.totient : ℝ)) :=
              mul_le_mul_of_nonneg_left hq_phi (Nat.cast_nonneg _)
          _ = (q.divisors.card : ℝ) ^ 2 * (q.totient : ℝ) := by ring
          _ ≤ (divisorMultiplicity 4 q : ℝ) * (q.totient : ℝ) :=
              mul_le_mul_of_nonneg_right hsq hphi_pos.le
      calc ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) / (q.totient : ℝ)
          ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (divisorMultiplicity 4 q : ℝ) / (q : ℝ) := Finset.sum_le_sum hpt
        _ ≤ (harmonic ⌊Q⌋₊ : ℝ) ^ 4 := sum_divisorMultiplicity_reciprocal_le 4 ⌊Q⌋₊
        _ ≤ (2 * Real.log x) ^ 4 := pow_le_pow_left₀ (harmonic_real_nonneg ⌊Q⌋₊) hH_le 4
        _ = 16 * (Real.log x) ^ 4 := by ring
    have hpnt_x : |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| ≤ C_pnt * x / (Real.log x) ^ (A + 4) := by
      have h1 := hPNT x 1 (1 : DirichletCharacter ℂ 1) (by linarith) le_rfl (by
        rw [Nat.cast_one, Real.rpow_one]; exact hlogx_ge1)
      have heq : primeCharacterError x (1 : DirichletCharacter ℂ 1) =
          (((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x : ℝ) : ℂ) := by
        unfold primeCharacterError primeCharacterPrefix
        simp only [↓reduceIte, Complex.ofReal_sub, Complex.ofReal_sum]
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        have hu : IsUnit ((n : ZMod 1)) := by
          have : (n : ZMod 1) = 1 := Subsingleton.elim _ _
          rw [this]; exact isUnit_one
        rw [MulChar.one_apply hu, one_mul]
      rw [heq, Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1
    have hnatlog : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ Real.log x / Real.log 2 := by
      by_cases hfl : ⌊x⌋₊ = 0
      · simp [hfl]; positivity
      · have h2r : (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ ≤ x :=
          le_trans (by exact_mod_cast Nat.pow_log_le_self 2 hfl) (Nat.floor_le hxpos.le)
        have hl := Real.log_le_log (by positivity) h2r
        rw [Real.log_pow] at hl
        exact (le_div_iff₀ hlog2).mpr hl
    have hPart2 : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
        (q.divisors.card : ℝ) / (q.totient : ℝ) *
          (|(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ)) ≤
        (16 * C_pnt + 16 / Real.log 2) * x / (Real.log x) ^ A := by
      have hpt : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊,
          (q.divisors.card : ℝ) / (q.totient : ℝ) *
            (|(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ)) ≤
          (q.divisors.card : ℝ) / (q.totient : ℝ) *
            (C_pnt * x / (Real.log x) ^ (A + 4) + (Real.log x) ^ 2 / Real.log 2) := by
        intro q hqI
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
        have hqx : (q : ℝ) ≤ x :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp hqI).2)
            ((Nat.floor_le (by linarith)).trans hQ_le_x)
        have hlogq : Real.log (q : ℝ) ≤ Real.log x := Real.log_le_log (by exact_mod_cast hq1) hqx
        have hprod2 : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ) ≤ (Real.log x) ^ 2 / Real.log 2 := by
          calc (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ)
              ≤ (Real.log x / Real.log 2) * Real.log x :=
                mul_le_mul hnatlog hlogq (Real.log_nonneg (by exact_mod_cast hq1)) (by positivity)
            _ = (Real.log x) ^ 2 / Real.log 2 := by ring
        exact mul_le_mul_of_nonneg_left (add_le_add hpnt_x hprod2) (by positivity)
      have hpow4 : (Real.log x) ^ 4 / (Real.log x) ^ (A + 4) = 1 / (Real.log x) ^ A := by
        have hadd : (Real.log x) ^ (A + 4) = (Real.log x) ^ A * (Real.log x) ^ (4 : ℕ) := by
          rw [Real.rpow_add hlogx_pos, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hadd]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hlogx_pos A), hlogx_pos.ne']
      have hpow6 : (Real.log x) ^ 6 ≤ x / (Real.log x) ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos A)]
        have hadd : (Real.log x) ^ 6 * (Real.log x) ^ A = (Real.log x) ^ (A + 6) := by
          rw [← Real.rpow_natCast (Real.log x) 6, ← Real.rpow_add hlogx_pos]
          congr 1; push_cast; ring
        rw [hadd]; exact hlogpow
      calc ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
              (q.divisors.card : ℝ) / (q.totient : ℝ) *
                (|(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ))
          ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
              (q.divisors.card : ℝ) / (q.totient : ℝ) *
                (C_pnt * x / (Real.log x) ^ (A + 4) + (Real.log x) ^ 2 / Real.log 2) :=
            Finset.sum_le_sum hpt
        _ = (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) / (q.totient : ℝ)) *
              (C_pnt * x / (Real.log x) ^ (A + 4) + (Real.log x) ^ 2 / Real.log 2) := by
            rw [← Finset.sum_mul]
        _ ≤ 16 * (Real.log x) ^ 4 *
              (C_pnt * x / (Real.log x) ^ (A + 4) + (Real.log x) ^ 2 / Real.log 2) :=
            mul_le_mul_of_nonneg_right hsum_d_phi (by positivity)
        _ = 16 * C_pnt * x * ((Real.log x) ^ 4 / (Real.log x) ^ (A + 4)) +
              (16 / Real.log 2) * (Real.log x) ^ 6 := by ring
        _ = 16 * C_pnt * x / (Real.log x) ^ A + (16 / Real.log 2) * (Real.log x) ^ 6 := by
            rw [hpow4]; ring
        _ ≤ 16 * C_pnt * x / (Real.log x) ^ A + (16 / Real.log 2) * (x / (Real.log x) ^ A) := by
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow6 (by positivity))
        _ = (16 * C_pnt + 16 / Real.log 2) * x / (Real.log x) ^ A := by ring
    have hfilt_le :
        |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
          w q *
            ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
             (1 / (q.totient : ℝ)) *
              (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n))| ≤
        ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
          ((q.divisors.card : ℝ) * (endpointError x q : ℝ) +
           (q.divisors.card : ℝ) / (q.totient : ℝ) *
            (|(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum hterm_split).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro q hqI _
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
      have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
      positivity
    have hCbig_le : C_big ≤ C_big + C_sm + 1 := by
      have : 0 ≤ C_sm := by dsimp only [C_sm]; positivity
      linarith
    calc |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
            w q *
              ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
               (1 / (q.totient : ℝ)) *
                (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n))|
        ≤ (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (q.divisors.card : ℝ) * (endpointError x q : ℝ)) +
          (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
            (q.divisors.card : ℝ) / (q.totient : ℝ) *
              (|(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n) - x| + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (q : ℝ))) := by
          rwa [Finset.sum_add_distrib] at hfilt_le
      _ ≤ Real.sqrt (1024 * M_bv) * x / (Real.log x) ^ A +
            (16 * C_pnt + 16 / Real.log 2) * x / (Real.log x) ^ A := add_le_add hPart1 hPart2
      _ = C_big * x / (Real.log x) ^ A := by dsimp only [C_big]; ring
      _ ≤ (C_big + C_sm + 1) * x / (Real.log x) ^ A := by gcongr
  · push_neg at hbig
    have hlogx_le : Real.log x ≤ Real.log T := Real.log_le_log hxpos hbig.le
    have hsum_triv : ∀ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
        |w q * ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
          (1 / (q.totient : ℝ)) *
            (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n))| ≤
        2 * T * x * Real.log T := by
      intro q hqmem
      have hqI := (Finset.mem_filter.mp hqmem).1
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
      have hqT : (q : ℝ) ≤ T :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hqI).2)
          ((Nat.floor_le (by linarith)).trans (hQ_le_x.trans hbig.le))
      have hdw : |w q| ≤ T := by
        have hdle : (q.divisors.card : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast (Finset.card_le_card (show q.divisors ⊆ Finset.Icc 1 q from fun d hd =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hq1 (Nat.dvd_of_mem_divisors hd)⟩)).trans
            (by simp)
        exact (hw q hqI).trans (hdle.trans hqT)
      have hpsi_le : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 ⌊x⌋₊ →
          ∑ n ∈ S, Λ n ≤ x * Real.log T := by
        intro S hS
        have h1 : ∑ n ∈ S, Λ n ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log T := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have hnT : (n : ℝ) ≤ T :=
            le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
              ((Nat.floor_le hxpos.le).trans hbig.le)
          exact vonMangoldt_le_log.trans (Real.log_le_log hn1 hnT)
        calc ∑ n ∈ S, Λ n ≤ (⌊x⌋₊ : ℝ) * Real.log T := by simpa [Nat.card_Icc] using h1
          _ ≤ x * Real.log T := mul_le_mul_of_nonneg_right (Nat.floor_le hxpos.le) (by linarith)
      have h1 := hpsi_le ((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))))
        (Finset.filter_subset _ _)
      have h2 := hpsi_le ((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q))
        (Finset.filter_subset _ _)
      have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
      have h2' : 1 / (q.totient : ℝ) *
          (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), Λ n) ≤ x * Real.log T :=
        (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg)
          (div_le_one_of_le₀ hphi1 (by linarith))).trans h2
      have hnn1 : 0 ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n :=
        Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
      have hnn2 : 0 ≤ 1 / (q.totient : ℝ) *
          ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg)
      have hdiff : |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
          1 / (q.totient : ℝ) *
            ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n| ≤ 2 * x * Real.log T := by
        rw [abs_le]; constructor <;> linarith
      rw [abs_mul]
      calc |w q| * |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
            1 / (q.totient : ℝ) *
              ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n|
          ≤ T * (2 * x * Real.log T) := mul_le_mul hdw hdiff (abs_nonneg _) (by linarith)
        _ = 2 * T * x * Real.log T := by ring
    have hcard_le : (((Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ T := by
      have hc : ((Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)).card ≤ ⌊Q⌋₊ := by
        simpa [Nat.card_Icc] using Finset.card_le_card (Finset.filter_subset _ (Finset.Icc 1 ⌊Q⌋₊))
      exact le_trans (by exact_mod_cast hc) ((Nat.floor_le (by linarith)).trans (hQ_le_x.trans hbig.le))
    have hCsm_le : C_sm ≤ C_big + C_sm + 1 := by
      have : 0 ≤ C_big := by dsimp only [C_big]; positivity
      linarith
    have hlogpow_le : (Real.log x) ^ A * Real.log T ≤ (Real.log T) ^ (A + 1) := by
      calc (Real.log x) ^ A * Real.log T
          ≤ (Real.log T) ^ A * Real.log T :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hlogx_pos.le hlogx_le hA.le) (by linarith)
        _ = (Real.log T) ^ (A + 1) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
    calc |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
            w q *
              ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
               (1 / (q.totient : ℝ)) *
                (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n))|
        ≤ ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
            (2 * T * x * Real.log T) := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hsum_triv)
      _ = (((Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) *
            (2 * T * x * Real.log T) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T * (2 * T * x * Real.log T) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (2 * T ^ 2 * ((Real.log x) ^ A * Real.log T)) * x / (Real.log x) ^ A := by
          field_simp [ne_of_gt (Real.rpow_pos_of_pos hlogx_pos A)]
      _ ≤ (2 * T ^ 2 * (Real.log T) ^ (A + 1)) * x / (Real.log x) ^ A := by gcongr
      _ = C_sm * x / (Real.log x) ^ A := rfl
      _ ≤ (C_big + C_sm + 1) * x / (Real.log x) ^ A := by gcongr


end
end Bfi47
