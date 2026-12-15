import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiDispSmooth
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiDispDelta2
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiDispMain

/-!
Layer 2C (Part 1 — `BfiDispStage1`):
2-fold BFI `4/7 - ε` Stage-1 dispersion setup for signed `a : ℤ`:
1. Exact totient / Möbius identities (`M_2 = M_3`) and uniform 1-variable Poisson error bound
   `exists_uniform_poisson_Icc_modEq_error_bfi`,
2. Stage-1 Cauchy–Schwarz `norm_sum_delta1_sq_le_stage1Energy_bfi` with ZERO `X^η` loss on
   `‖α m‖ ≤ τ(m)^2`, plus exact expansion `stage1EnergyBfi = Re(S_1) - 2 Re(S_2) + Re(S_3)`
   and exact match `stage1M1Bfi - stage1M3Bfi = M₁ * Φ̂(0) * mainTermDiffSumBfi`,
3. Exact `c₁ * c₂` reciprocity `stage1_reciprocity_ck_bfi` for signed `a : ℤ` and arbitrary
   `c_k = Nat.gcd k₁ k₂ ≥ 1`.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap Classical

noncomputable section

/-! ### 1. Signed congruence helpers, totient/Möbius identities (`M_2 = M_3`), and uniform 1-var Poisson -/

/-- Exact equivalence between divisibility `(q : ℤ) ∣ (n : ℤ) - a` and `(n : ℤ) ≡ a [ZMOD q]`. -/
theorem dvd_sub_iff_modEqZ {q n : ℕ} {a : ℤ} :
    ((q : ℤ) ∣ ((n : ℤ) - a)) ↔ (n : ℤ) ≡ a [ZMOD q] :=
  ⟨fun h => (Int.modEq_iff_dvd.mpr h).symm, fun h => Int.modEq_iff_dvd.mp h.symm⟩

/-- If `(q : ℤ) ∣ (m * k : ℤ) - a` and `q.Coprime a.natAbs`, then `k.Coprime q` and `m.Coprime q`. -/
theorem coprime_of_dvd_sub_int {a : ℤ} {m k q : ℕ}
    (hqa : q.Coprime a.natAbs) (hdvd : (q : ℤ) ∣ ((m * k : ℕ) : ℤ) - a) :
    k.Coprime q ∧ m.Coprime q := by
  have hmk : (m * k).Coprime q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
    have hp_mk : p ∣ m * k := hpd.trans (Nat.gcd_dvd_left (m * k) q)
    have hp_q : p ∣ q := hpd.trans (Nat.gcd_dvd_right (m * k) q)
    have hpZ_mk : (p : ℤ) ∣ ((m * k : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hp_mk
    have hpZ_sub : (p : ℤ) ∣ ((m * k : ℕ) : ℤ) - a :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hp_q) hdvd
    have hpZ_a : (p : ℤ) ∣ a := by
      have ha_eq : a = ((m * k : ℕ) : ℤ) - (((m * k : ℕ) : ℤ) - a) := by ring
      rw [ha_eq]; exact dvd_sub hpZ_mk hpZ_sub
    have hp_a : p ∣ a.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpZ_a)
    exact hp.not_dvd_one (hqa.gcd_eq_one ▸ Nat.dvd_gcd hp_q hp_a)
  exact ⟨(Nat.coprime_mul_iff_left.mp hmk).2, (Nat.coprime_mul_iff_left.mp hmk).1⟩

/-- If `(d * r₁ : ℤ) ∣ (m * k₁) - a` and `(d * r₂ : ℤ) ∣ (m * k₂) - a` with `(d * r₁).Coprime a.natAbs`,
then `k₁ ≡ k₂ [MOD d * gcd r₁ r₂]`. -/
theorem modEq_dg_of_joint_dvd {a : ℤ} {d r₁ r₂ m k₁ k₂ : ℕ}
    (hc₁ : (d * r₁).Coprime a.natAbs)
    (h₁ : ((d * r₁ : ℕ) : ℤ) ∣ ((m * k₁ : ℕ) : ℤ) - a)
    (h₂ : ((d * r₂ : ℕ) : ℤ) ∣ ((m * k₂ : ℕ) : ℤ) - a) :
    k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) := by
  have hdvd1 : d * Nat.gcd r₁ r₂ ∣ d * r₁ := Nat.mul_dvd_mul_left d (Nat.gcd_dvd_left r₁ r₂)
  have hdvd2 : d * Nat.gcd r₁ r₂ ∣ d * r₂ := Nat.mul_dvd_mul_left d (Nat.gcd_dvd_right r₁ r₂)
  have hm1 : ((d * Nat.gcd r₁ r₂ : ℕ) : ℤ) ∣ ((m * k₁ : ℕ) : ℤ) - a :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hdvd1) h₁
  have hm2 : ((d * Nat.gcd r₁ r₂ : ℕ) : ℤ) ∣ ((m * k₂ : ℕ) : ℤ) - a :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hdvd2) h₂
  have hm_eqZ : ((m * k₁ : ℕ) : ℤ) ≡ ((m * k₂ : ℕ) : ℤ) [ZMOD ((d * Nat.gcd r₁ r₂ : ℕ) : ℤ)] :=
    (dvd_sub_iff_modEqZ.mp hm1).trans (dvd_sub_iff_modEqZ.mp hm2).symm
  have hm_eq : (m * k₁) % (d * Nat.gcd r₁ r₂) = (m * k₂) % (d * Nat.gcd r₁ r₂) :=
    Int.natCast_modEq_iff.mp hm_eqZ
  have hm_cop : m.Coprime (d * Nat.gcd r₁ r₂) :=
    (coprime_of_dvd_sub_int hc₁ h₁).2.coprime_dvd_right hdvd1
  exact Nat.ModEq.cancel_left_of_coprime hm_cop.symm hm_eq

/-- Support lemma for the Schwartz test `dispPhiS`. -/
theorem dispPhiS_eq_zero_of_not_mem {x : ℝ} (hx : x ∉ Set.Icc (1 / 2 : ℝ) (5 / 2)) :
    dispPhiS x = 0 := by
  rw [dispPhiS_apply, dispPhi_eq_zero_of_not_mem hx, Complex.ofReal_zero]

/-- Exact totient–gcd identity: `φ(a * b) * φ(gcd a b) = gcd a b * φ(a) * φ(b)`. -/
theorem totient_mul_mul_totient_gcd (a b : ℕ) :
    Nat.totient (a * b) * Nat.totient (Nat.gcd a b) =
      Nat.gcd a b * Nat.totient a * Nat.totient b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  suffices hQ : ((Nat.totient (a * b) * Nat.totient (Nat.gcd a b) : ℕ) : ℚ) =
      ((Nat.gcd a b * Nat.totient a * Nat.totient b : ℕ) : ℚ) by exact_mod_cast hQ
  push_cast
  rw [Nat.totient_eq_mul_prod_factors (a * b), Nat.totient_eq_mul_prod_factors (Nat.gcd a b),
    Nat.totient_eq_mul_prod_factors a, Nat.totient_eq_mul_prod_factors b]
  rw [Nat.primeFactors_mul ha.ne' hb.ne', Nat.primeFactors_gcd ha.ne' hb.ne']
  have hprod := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors)
    (f := fun p : ℕ => (1 : ℚ) - (p : ℚ)⁻¹)
  calc ((a * b : ℕ) : ℚ) * (∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 - (p : ℚ)⁻¹)) *
        ((Nat.gcd a b : ℕ) * ∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 - (p : ℚ)⁻¹))
      = ((Nat.gcd a b : ℕ) : ℚ) * (a : ℚ) * (b : ℚ) *
          ((∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 - (p : ℚ)⁻¹)) *
           (∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 - (p : ℚ)⁻¹))) := by
        push_cast; ring
    _ = ((Nat.gcd a b : ℕ) : ℚ) * (a : ℚ) * (b : ℚ) *
          ((∏ p ∈ a.primeFactors, (1 - (p : ℚ)⁻¹)) *
           (∏ p ∈ b.primeFactors, (1 - (p : ℚ)⁻¹))) := by rw [hprod]
    _ = _ := by ring

/-- Exact prime-valuation totient identity for Stage-1 main terms:
`φ(d * r₁ * r₂) * φ(d * gcd r₁ r₂) = gcd r₁ r₂ * φ(d * r₁) * φ(d * r₂)`. -/
theorem totient_mul_mul_gcd_eq (d r₁ r₂ : ℕ) :
    Nat.totient (d * r₁ * r₂) * Nat.totient (d * Nat.gcd r₁ r₂) =
      Nat.gcd r₁ r₂ * Nat.totient (d * r₁) * Nat.totient (d * r₂) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have h1 := totient_mul_mul_totient_gcd (d * r₁) (d * r₂)
  rw [Nat.gcd_mul_left] at h1
  have h2 : Nat.totient ((d * r₁) * (d * r₂)) = d * Nat.totient (d * r₁ * r₂) := by
    have heq : (d * r₁) * (d * r₂) = d * (d * r₁ * r₂) := by ring
    rw [heq, Nat.totient_mul_of_dvd (dvd_mul_of_dvd_left (dvd_mul_right d r₁) r₂)]
  rw [h2] at h1
  have h3 : d * (Nat.totient (d * r₁ * r₂) * Nat.totient (d * Nat.gcd r₁ r₂)) =
      d * (Nat.gcd r₁ r₂ * Nat.totient (d * r₁) * Nat.totient (d * r₂)) := by
    linarith [h1]
  exact Nat.eq_of_mul_eq_mul_left hd h3

/-- Master Möbius–totient density identity (proving `M_2 = M_3` identically!):
for all `A ≥ 1, B ≥ 1`, `∑_{e ∣ B, Coprime e A} μ(e) / e = φ(A * B) / (B * φ(A))`. -/
theorem moebius_inv_sum_coprime_eq_totient_ratio {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    (∑ e ∈ B.divisors.filter (fun e => Nat.Coprime e A),
      ((ArithmeticFunction.moebius e : ℤ) : ℂ) / (e : ℂ)) =
    (Nat.totient (A * B) : ℂ) / ((B : ℂ) * (Nat.totient A : ℂ)) := by
  suffices hQ : (∑ e ∈ B.divisors.filter (fun e => Nat.Coprime e A),
      ((ArithmeticFunction.moebius e : ℤ) : ℚ) / (e : ℚ)) =
    (Nat.totient (A * B) : ℚ) / ((B : ℚ) * (Nat.totient A : ℚ)) by
    have hC := congrArg (algebraMap ℚ ℂ) hQ
    simpa only [map_sum, map_div₀, map_mul, map_intCast, map_natCast] using hC
  have hrec : ∀ n : ℕ, 1 ≤ n →
      (∑ e ∈ n.divisors.filter (fun e => Nat.Coprime e A),
        ((ArithmeticFunction.moebius e : ℤ) : ℚ) / (e : ℚ)) =
      (Nat.totient (A * n) : ℚ) / ((n : ℚ) * (Nat.totient A : ℚ)) := by
    intro n hn
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one =>
      have hphiA : (Nat.totient A : ℚ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
      rw [Nat.divisors_one, Finset.filter_singleton, ite_eq_left (Nat.coprime_one_left A),
        Finset.sum_singleton, ArithmeticFunction.moebius_apply_one]
      simp [hphiA]
    | prime_pow p k hp hk =>
      have hp_pos : 0 < p := hp.pos
      have hpk_pos : 0 < p ^ k := pow_pos hp_pos k
      have hphiA : (Nat.totient A : ℚ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
      have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp_pos.ne'
      have hpkQ : ((p ^ k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hpk_pos.ne'
      by_cases hdiv : p ∣ A
      · have hfilt : (p ^ k).divisors.filter (fun e => Nat.Coprime e A) = {1} := by
          ext e
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hdvd, _⟩, hcop⟩
            rw [Nat.dvd_prime_pow hp] at hdvd
            rcases hdvd with ⟨j, _, rfl⟩
            rcases Nat.eq_zero_or_pos j with rfl | hj
            · simp
            · have hp_dvd : p ∣ p ^ j := dvd_pow_self p hj.ne'
              have := Nat.dvd_gcd hp_dvd hdiv
              rw [hcop.gcd_eq_one] at this
              exact absurd this hp.not_dvd_one
          · rintro rfl; exact ⟨⟨one_dvd _, hpk_pos.ne'⟩, Nat.coprime_one_left A⟩
        rw [hfilt, Finset.sum_singleton]
        have htot_pow : ∀ j : ℕ, Nat.totient (A * p ^ j) = p ^ j * Nat.totient A := by
          intro j
          induction j with
          | zero => simp
          | succ j ih =>
            rw [pow_succ, show A * (p ^ j * p) = p * (A * p ^ j) by ring,
              Nat.totient_mul_of_dvd (dvd_mul_of_dvd_left hdiv (p ^ j)), ih]
            ring
        rw [htot_pow k, Nat.cast_mul, ArithmeticFunction.moebius_apply_one]
        simp only [Int.cast_one, Nat.cast_one, div_one]
        field_simp [hphiA, hpkQ]
      · have hcop_pA : Nat.Coprime p A := (hp.coprime_iff_not_dvd).mpr hdiv
        have hcop_pk : Nat.Coprime A (p ^ k) := (hcop_pA.pow_left k).symm
        have hfilt : (p ^ k).divisors.filter (fun e => Nat.Coprime e A) = (p ^ k).divisors := by
          refine Finset.filter_true_of_mem fun e he => ?_
          exact (hcop_pk.symm).coprime_dvd_left (Nat.mem_divisors.mp he).1
        rw [hfilt, Nat.divisors_prime_pow hp, Finset.sum_map]
        have hk1 : 1 ≤ k := hk
        have hsplit : Finset.range (k + 1) = insert 0 (insert 1 ((Finset.range (k + 1)).filter (fun j => 2 ≤ j))) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hrest : ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 2 ≤ j),
            ((ArithmeticFunction.moebius (p ^ j) : ℤ) : ℚ) / ((p ^ j : ℕ) : ℚ) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
          have hnsq : ¬ Squarefree (p ^ j) := by
            intro hsq
            have hp2 : p * p ∣ p ^ j := by rw [← sq]; exact pow_dvd_pow p hj2
            exact hp.not_isUnit (hsq p hp2)
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
        simp only [Function.Embedding.coeFn_mk, pow_zero, pow_one,
          ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp]
        rw [hrest, add_zero, Nat.totient_mul hcop_pk, Nat.totient_prime_pow hp hk]
        have hpk_eq : p ^ k = p ^ (k - 1) * p := by
          conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
        have hp_ge1 : 1 ≤ p := hp.one_le
        push_cast [Nat.cast_sub hp_ge1]
        rw [show (p : ℚ) ^ k = (p : ℚ) ^ (k - 1) * (p : ℚ) by exact_mod_cast hpk_eq]
        have hpk1Q : (p : ℚ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hpQ
        field_simp [hphiA, hpQ, hpk1Q]; ring
    | coprime m n hm hn hcop ihm ihn =>
      have hm1 : 1 ≤ m := by omega
      have hn1 : 1 ≤ n := by omega
      have hLHS :
          (∑ e₁ ∈ m.divisors.filter (fun e => Nat.Coprime e A),
            ((ArithmeticFunction.moebius e₁ : ℤ) : ℚ) / (e₁ : ℚ)) *
          (∑ e₂ ∈ n.divisors.filter (fun e => Nat.Coprime e A),
            ((ArithmeticFunction.moebius e₂ : ℤ) : ℚ) / (e₂ : ℚ)) =
          ∑ e ∈ (m * n).divisors.filter (fun e => Nat.Coprime e A),
            ((ArithmeticFunction.moebius e : ℤ) : ℚ) / (e : ℚ) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
        · intro p hp
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
          obtain ⟨hd1, hc1⟩ := Finset.mem_filter.mp h1
          obtain ⟨hd2, hc2⟩ := Finset.mem_filter.mp h2
          exact Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.mem_divisors.mp hd1).1 (Nat.mem_divisors.mp hd2).1,
              Nat.mul_ne_zero (by omega) (by omega)⟩, hc1.mul_left hc2⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          obtain ⟨h11, h12⟩ := Finset.mem_product.mp hp₁
          obtain ⟨h21, h22⟩ := Finset.mem_product.mp hp₂
          have hd11 := (Nat.mem_divisors.mp (Finset.mem_filter.mp h11).1).1
          have hd12 := (Nat.mem_divisors.mp (Finset.mem_filter.mp h12).1).1
          have hd21 := (Nat.mem_divisors.mp (Finset.mem_filter.mp h21).1).1
          have hd22 := (Nat.mem_divisors.mp (Finset.mem_filter.mp h22).1).1
          have hc1 : p₁.1.Coprime p₂.2 := (hcop.coprime_dvd_left hd11).coprime_dvd_right hd22
          have hc2 : p₂.1.Coprime p₁.2 := (hcop.coprime_dvd_left hd21).coprime_dvd_right hd12
          have h1 : p₁.1 = p₂.1 := Nat.dvd_antisymm
            (hc1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right p₁.1 p₁.2))
            (hc2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right p₂.1 p₂.2))
          have h1pos : 0 < p₁.1 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp h11).1
          have h2 : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left h1pos (h1 ▸ heq)
          exact Prod.ext h1 h2
        · intro e he
          obtain ⟨hde, hce⟩ := Finset.mem_filter.mp he
          have hdvd := (Nat.mem_divisors.mp hde).1
          refine ⟨(Nat.gcd e m, Nat.gcd e n), ?_, ?_⟩
          · refine Finset.mem_product.mpr ⟨?_, ?_⟩
            · exact Finset.mem_filter.mpr
                ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right e m, by omega⟩,
                  hce.coprime_dvd_left (Nat.gcd_dvd_left e m)⟩
            · exact Finset.mem_filter.mpr
                ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right e n, by omega⟩,
                  hce.coprime_dvd_left (Nat.gcd_dvd_left e n)⟩
          · have hgcd_mul := hcop.gcd_mul e
            rw [Nat.gcd_eq_left hdvd] at hgcd_mul
            exact hgcd_mul.symm
        · intro p hp
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
          have hd1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp h1).1).1
          have hd2 := (Nat.mem_divisors.mp (Finset.mem_filter.mp h2).1).1
          have hcp : p.1.Coprime p.2 := (hcop.coprime_dvd_left hd1).coprime_dvd_right hd2
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcp]
          push_cast; ring
      rw [← hLHS, ihm hm1, ihn hn1]
      have htot := totient_mul_mul_gcd_eq A m n
      rw [hcop.gcd_eq_one, mul_one, one_mul, mul_assoc] at htot
      have htotQ : (Nat.totient (A * (m * n)) : ℚ) * (Nat.totient A : ℚ) =
          (Nat.totient (A * m) : ℚ) * (Nat.totient (A * n) : ℚ) := by exact_mod_cast htot
      have hphiA : (Nat.totient A : ℚ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
      have hmQ : (m : ℚ) ≠ 0 := by positivity
      have hnQ : (n : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp [hphiA, hmQ, hnQ]
      nlinarith [htotQ]
  exact hrec B hB

/-- Uniform 1-variable Poisson error bound for `dispPhiS`: for ALL `M₁ ≥ 1, q ≥ 1, b : ℤ`,
`‖∑_{m ∈ Icc 1 (3 M₁), m ≡ b [ZMOD q]} dispPhiS (m / M₁) - (M₁ / q) * 𝓕 dispPhiS 0‖ ≤ C_p`! -/
theorem exists_uniform_poisson_Icc_modEq_error_bfi :
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ (M₁ q : ℕ) (b : ℤ), 1 ≤ M₁ → 1 ≤ q →
        ‖(∑ m ∈ (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (m : ℤ) ≡ b [ZMOD q]),
            dispPhiS ((m : ℝ) / (M₁ : ℝ))) -
          ((((M₁ : ℝ) / (q : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0‖ ≤ C_p := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := schwartz_fourier_decay dispPhiS 2
  refine ⟨max (12 * C₂) (4 + ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖), lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro M₁ q b hM₁ hq
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  by_cases hqM : q ≤ M₁
  · have hR : ⌈3 * (M₁ : ℝ)⌉₊ ≤ 3 * M₁ := by
      have : ⌈((3 * M₁ : ℕ) : ℝ)⌉₊ = 3 * M₁ := Nat.ceil_natCast (3 * M₁)
      have hcast : 3 * (M₁ : ℝ) = ((3 * M₁ : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, this]
    rw [poisson_Icc_modEq dispPhiS (fun x hx => dispPhiS_eq_zero_of_not_mem hx) hM₁_pos hq hR b]
    have hsumm : Summable (fun h : ℤ => 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (q : ℝ)) *
        crossCuspExp (((b * h : ℤ) : ℝ) / (q : ℝ))) := by
      have h1 := summable_schwartz_fourier_scaled dispPhiS (div_pos hq_pos hM₁_pos)
      have h2 := h1.norm.mul_left ((q : ℝ) / (M₁ : ℝ))
      refine Summable.of_norm_bounded h2 fun h => ?_
      rw [norm_mul, crossCuspExp_norm, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (div_pos hq_pos hM₁_pos)), ← mul_assoc,
        mul_inv_cancel₀ (div_pos hq_pos hM₁_pos).ne', one_mul, div_div_eq_mul_div]
    have hsplit : (∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (q : ℝ)) *
        crossCuspExp (((b * h : ℤ) : ℝ) / (q : ℝ))) =
        𝓕 (dispPhiS : ℝ → ℂ) 0 +
          ∑' h : ℤ, if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (q : ℝ)) *
            crossCuspExp (((b * h : ℤ) : ℝ) / (q : ℝ)) else 0 := by
      have hfn : ∀ h : ℤ,
          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (q : ℝ)) *
            crossCuspExp (((b * h : ℤ) : ℝ) / (q : ℝ)) =
          (if h = 0 then 𝓕 (dispPhiS : ℝ → ℂ) 0 else 0) +
          (if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (q : ℝ)) *
            crossCuspExp (((b * h : ℤ) : ℝ) / (q : ℝ)) else 0) := by
        intro h; by_cases hh : h = 0
        · subst hh; simp [crossCuspExp]
        · simp [hh]
      have hs0 : Summable (fun h : ℤ => if h = 0 then 𝓕 (dispPhiS : ℝ → ℂ) 0 else 0) :=
        summable_of_ne_finset_zero (s := {0}) fun h hh => by
          have : h ≠ 0 := by simpa using hh
          simp [this]
      have hsnz : Summable (fun h : ℤ => if h ≠ 0 then
          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (q : ℝ)) *
            crossCuspExp (((b * h : ℤ) : ℝ) / (q : ℝ)) else 0) :=
        Summable.of_norm_bounded hsumm.norm fun h => by
          by_cases hh : h ≠ 0
          · simp [hh]
          · simp [hh]; positivity
      calc _ = ∑' h : ℤ, ((if h = 0 then 𝓕 (dispPhiS : ℝ → ℂ) 0 else 0) +
            (if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (q : ℝ)) *
              crossCuspExp (((b * h : ℤ) : ℝ) / (q : ℝ)) else 0)) := tsum_congr hfn
        _ = (∑' h : ℤ, if h = 0 then 𝓕 (dispPhiS : ℝ → ℂ) 0 else 0) +
            (∑' h : ℤ, if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (q : ℝ)) *
              crossCuspExp (((b * h : ℤ) : ℝ) / (q : ℝ)) else 0) := hs0.tsum_add hsnz
        _ = _ := by rw [tsum_ite_eq]
    rw [hsplit, mul_add, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hM₁_pos hq_pos)]
    have hsum_inv2_nat : (∑' n : ℕ, if 0 < n then ((n : ℝ) ^ 2)⁻¹ else 0) ≤ 2 := by
      have hpart : ∀ K : ℕ, ∑ n ∈ Finset.range K, (if 0 < n then ((n : ℝ) ^ 2)⁻¹ else 0) ≤ 2 := by
        intro K
        induction K with
        | zero => simp
        | succ k =>
          rcases k with _ | k'
          · simp
          · rcases k' with _ | k''
            · simp [Finset.sum_range_succ]
            · have htele_all : ∀ n : ℕ, ∑ j ∈ Finset.Icc 2 (n + 2), (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) =
                  1 - 1 / ((n + 2 : ℕ) : ℝ) := by
                intro n
                induction n with
                | zero => norm_num
                | succ m ih =>
                  have heq : Finset.Icc 2 (m + 1 + 2) = insert (m + 3) (Finset.Icc 2 (m + 2)) := by
                    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [heq, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
                  have hsub : m + 3 - 1 = m + 2 := by omega
                  rw [hsub]; ring
              have htele := htele_all k''
              have hsplit_r : ∑ n ∈ Finset.range (k'' + 2 + 1), (if 0 < n then ((n : ℝ) ^ 2)⁻¹ else 0) =
                  1 + ∑ n ∈ Finset.Icc 2 (k'' + 2), ((n : ℝ) ^ 2)⁻¹ := by
                have hset : (Finset.range (k'' + 2 + 1)).filter (fun n => 0 < n) =
                    insert 1 (Finset.Icc 2 (k'' + 2)) := by
                  ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
                rw [← Finset.sum_filter, hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
                norm_num
              rw [hsplit_r]
              have hle : ∑ n ∈ Finset.Icc 2 (k'' + 2), ((n : ℝ) ^ 2)⁻¹ ≤
                  ∑ n ∈ Finset.Icc 2 (k'' + 2), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
                refine Finset.sum_le_sum fun n hn => ?_
                have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
                have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
                have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
                have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
                rw [hcast, div_sub_div _ _ (by linarith only [hn2R] : (n : ℝ) - 1 ≠ 0) hn_pos.ne']
                have hnum : 1 * (n : ℝ) - ((n : ℝ) - 1) * 1 = 1 := by ring
                rw [hnum, one_div]
                exact inv_anti₀ (mul_pos (by linarith only [hn2R]) hn_pos) (by nlinarith only [hn2R])
              linarith [hle, htele, show (0 : ℝ) ≤ 1 / ((k'' + 2 : ℕ) : ℝ) by positivity]
      exact Real.tsum_le_of_sum_range_le (fun _ => by split_ifs <;> positivity) hpart
    have hsum_nat : Summable (fun n : ℕ => if 0 < n then ((n : ℝ) ^ 2)⁻¹ else 0) := by
      have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      have hrew : (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) = (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) := by
        funext n; rw [← Real.rpow_natCast]; norm_num
      exact (hrew ▸ h).of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs; exact le_rfl; positivity)
    have hsum_int : Summable (fun h : ℤ => if h ≠ 0 then ((h.natAbs : ℝ) ^ 2)⁻¹ else 0) := by
      rw [summable_int_iff_summable_nat_and_neg]
      refine ⟨?_, ?_⟩
      · simpa only [Int.natCast_ne_zero_iff_pos, Int.natAbs_natCast] using hsum_nat
      · simpa only [neg_ne_zero, Int.natCast_ne_zero_iff_pos, Int.natAbs_neg, Int.natAbs_natCast] using hsum_nat
    have hsum_int_le : (∑' h : ℤ, if h ≠ 0 then ((h.natAbs : ℝ) ^ 2)⁻¹ else 0) ≤ 4 := by
      rw [tsum_int_eq_zero_add_tsum_pnat hsum_int]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      have hpnat : (∑' n : ℕ+, (((n : ℕ) : ℝ) ^ 2)⁻¹) ≤ ∑' n : ℕ, if 0 < n then ((n : ℝ) ^ 2)⁻¹ else 0 := by
        have heq : (∑' n : ℕ+, (((n : ℕ) : ℝ) ^ 2)⁻¹) =
            ∑' n : ℕ, if 0 < n + 1 then (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0 :=
          (Equiv.tsum_eq Equiv.pnatEquivNat.symm (fun n : ℕ+ => (((n : ℕ) : ℝ) ^ 2)⁻¹)).symm.trans
            (tsum_congr fun n => by simp)
        rw [heq, hsum_nat.tsum_eq_zero_add]; simp
      have hpos_ne : ∀ n : ℕ+, (n : ℤ) ≠ 0 := fun n => by exact_mod_cast PNat.ne_zero n
      have hneg_ne : ∀ n : ℕ+, -(n : ℤ) ≠ 0 := fun n => neg_ne_zero.mpr (hpos_ne n)
      simp only [hpos_ne, hneg_ne, not_false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
      linarith [hpnat, hsum_inv2_nat]
    have hbound_each : ∀ h : ℤ,
        ‖if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (q : ℝ)) *
            crossCuspExp (((b * h : ℤ) : ℝ) / (q : ℝ)) else 0‖ ≤
        (C₂ * ((q : ℝ) / (M₁ : ℝ)) ^ 2) * (if h ≠ 0 then ((h.natAbs : ℝ) ^ 2)⁻¹ else 0) := by
      intro h
      by_cases hh : h = 0
      · simp [hh]
      · rw [ite_eq_left hh, ite_eq_left hh, norm_mul, crossCuspExp_norm, mul_one]
        have h1 := hC₂ ((h : ℝ) * (M₁ : ℝ) / (q : ℝ))
        have habs : |(h : ℝ) * (M₁ : ℝ) / (q : ℝ)| = (h.natAbs : ℝ) * ((M₁ : ℝ) / (q : ℝ)) := by
          rw [abs_div, abs_mul, abs_of_pos hM₁_pos, abs_of_pos hq_pos, ← Int.cast_abs,
            Int.abs_eq_natAbs, Int.cast_natCast, mul_div_assoc]
        have hpos_rhs : (0 : ℝ) < (h.natAbs : ℝ) * ((M₁ : ℝ) / (q : ℝ)) := by
          have : 0 < h.natAbs := Int.natAbs_pos.mpr hh
          positivity
        have hden : ((h.natAbs : ℝ) * ((M₁ : ℝ) / (q : ℝ))) ^ 2 ≤
            (1 + |(h : ℝ) * (M₁ : ℝ) / (q : ℝ)|) ^ 2 := by
          rw [habs]; exact pow_le_pow_left₀ hpos_rhs.le (by linarith) 2
        calc ‖𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (q : ℝ))‖
            ≤ C₂ / (1 + |(h : ℝ) * (M₁ : ℝ) / (q : ℝ)|) ^ 2 := h1
          _ ≤ C₂ / ((h.natAbs : ℝ) * ((M₁ : ℝ) / (q : ℝ))) ^ 2 :=
              div_le_div_of_nonneg_left hC₂_pos.le (pow_pos hpos_rhs 2) hden
          _ = (C₂ * ((q : ℝ) / (M₁ : ℝ)) ^ 2) * ((h.natAbs : ℝ) ^ 2)⁻¹ := by
              field_simp [hM₁_pos.ne', hq_pos.ne', (show (h.natAbs : ℝ) ≠ 0 by
                exact_mod_cast (Int.natAbs_pos.mpr hh).ne')]
    have hnorm_tsum : ‖∑' h : ℤ, if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (q : ℝ)) *
          crossCuspExp (((b * h : ℤ) : ℝ) / (q : ℝ)) else 0‖ ≤
        4 * C₂ * ((q : ℝ) / (M₁ : ℝ)) ^ 2 := by
      have hsnz_norm : Summable (fun h : ℤ => ‖if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (q : ℝ)) *
          crossCuspExp (((b * h : ℤ) : ℝ) / (q : ℝ)) else 0‖) :=
        hsumm.norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun h => by
          by_cases hh : h ≠ 0
          · simp [hh]
          · simp [hh]; positivity
      have h1 := norm_tsum_le_tsum_norm hsnz_norm
      have h2 := Summable.tsum_le_tsum hbound_each hsnz_norm (hsum_int.mul_left _)
      rw [tsum_mul_left] at h2
      calc _ ≤ (C₂ * ((q : ℝ) / (M₁ : ℝ)) ^ 2) * 4 :=
            (h1.trans h2).trans (mul_le_mul_of_nonneg_left hsum_int_le (by positivity))
        _ = 4 * C₂ * ((q : ℝ) / (M₁ : ℝ)) ^ 2 := by ring
    have hqM_le : (q : ℝ) / (M₁ : ℝ) ≤ 1 := (div_le_one hM₁_pos).mpr (by exact_mod_cast hqM)
    calc ((M₁ : ℝ) / (q : ℝ)) * _
        ≤ ((M₁ : ℝ) / (q : ℝ)) * (4 * C₂ * ((q : ℝ) / (M₁ : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_tsum (by positivity)
      _ = 4 * C₂ * ((q : ℝ) / (M₁ : ℝ)) := by field_simp [hM₁_pos.ne', hq_pos.ne']
      _ ≤ 4 * C₂ * 1 := mul_le_mul_of_nonneg_left hqM_le (by positivity)
      _ ≤ 12 * C₂ := by linarith only [hC₂_pos]
      _ ≤ _ := le_max_left _ _
  · push Not at hqM
    have hMq_le : (M₁ : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast hqM.le)
    have hcard : ((Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (m : ℤ) ≡ b [ZMOD q])).card ≤ 4 := by
      set S := (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (m : ℤ) ≡ b [ZMOD q])
      by_cases hne : S.Nonempty
      · obtain ⟨m₀, hm₀, hmin⟩ := S.exists_min_image id hne
        have hsub : S ⊆ (Finset.range 4).image (fun j => m₀ + j * q) := by
          intro m hm
          have hle0 : m₀ ≤ m := hmin m hm
          have hmod : (m : ℤ) ≡ (m₀ : ℤ) [ZMOD q] :=
            (Finset.mem_filter.mp hm).2.trans (Finset.mem_filter.mp hm₀).2.symm
          obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod.symm
          have ht0 : 0 ≤ t := by nlinarith only [ht, hle0, hq]
          let j : ℕ := t.toNat
          have hj_eq : (j : ℤ) = t := Int.toNat_of_nonneg ht0
          have hm_eq : m = m₀ + j * q := by
            have : (m : ℤ) = (m₀ : ℤ) + (j : ℤ) * (q : ℤ) := by rw [hj_eq]; linarith only [ht]
            exact_mod_cast this
          have hm_hi : m ≤ 3 * M₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
          have hj_lt : j < 4 := by nlinarith only [hm_eq, hm_hi, hqM]
          exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, hm_eq.symm⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
    have hsum_le : ‖∑ m ∈ (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (m : ℤ) ≡ b [ZMOD q]),
        dispPhiS ((m : ℝ) / (M₁ : ℝ))‖ ≤ 4 := by
      calc _ ≤ ∑ m ∈ (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (m : ℤ) ≡ b [ZMOD q]),
            ‖dispPhiS ((m : ℝ) / (M₁ : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (m : ℤ) ≡ b [ZMOD q]), (1 : ℝ) :=
            Finset.sum_le_sum fun m _ => by
              change ‖(dispPhi ((m : ℝ) / (M₁ : ℝ)) : ℂ)‖ ≤ 1
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dispPhi_nonneg _)]
              exact dispPhi_le_one _
        _ = (((Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (m : ℤ) ≡ b [ZMOD q])).card : ℝ) := by simp
        _ ≤ 4 := by exact_mod_cast hcard
    have hmain_le : ‖((((M₁ : ℝ) / (q : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0‖ ≤
        ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hM₁_pos hq_pos)]
      calc ((M₁ : ℝ) / (q : ℝ)) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖
          ≤ 1 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ := mul_le_mul_of_nonneg_right hMq_le (norm_nonneg _)
        _ = _ := one_mul _
    exact ((norm_sub_le _ _).trans (add_le_add hsum_le hmain_le)).trans (le_max_right _ _)

/-! ### 2. Stage-1 Cauchy–Schwarz (ZERO `X^η` loss) and `S_1 - 2 S_2 + S_3` exact expansion -/

/-- Inner sum `B(d, m)` in 2-fold Stage-1 Cauchy–Schwarz for signed `a : ℤ`. -/
def stage1BBfi (a : ℤ) (d : ℕ) (Rset : Finset ℕ) (γr : ℕ → ℝ) (K₁ K₂ : ℕ) (β : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ r ∈ Rset, (γr r : ℂ) *
    ((∑ k ∈ Finset.Icc K₁ K₂, if (((d * r : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then β k else 0) -
     ((Nat.totient d : ℂ) / (Nat.totient (d * r) : ℂ)) *
       (∑ k ∈ Finset.Icc K₁ K₂, if ((d : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k) r then β k else 0))

/-- Smoothly-weighted Stage-1 dispersion energy `∑_{d, m} dispPhi(m / M₁) * ‖B(d, m)‖²`. -/
def stage1EnergyBfi (a : ℤ) (M₁ : ℕ) (Dset Rset : Finset ℕ) (γr : ℕ → ℝ) (K₁ K₂ : ℕ) (β : ℕ → ℂ) : ℝ :=
  ∑ d ∈ Dset, ∑ m ∈ Finset.Icc 1 (3 * M₁), dispPhi ((m : ℝ) / (M₁ : ℝ)) *
    ‖stage1BBfi a d Rset γr K₁ K₂ β m‖ ^ 2

/-- Stage-1 bilinear dispersion sum `S_1` (Kloosterman/Kuznetsov term) for 2-fold `(d, r)` and signed `a : ℤ`. -/
def stage1S1Bfi (a : ℤ) (M₁ : ℕ) (Dset Rset : Finset ℕ) (γr : ℕ → ℝ) (K₁ K₂ : ℕ) (β : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
    ((γr r₁ * γr r₂ : ℝ) : ℂ) *
      ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂,
        β k₁ * starRingEnd ℂ (β k₂) *
          ∑ m ∈ Finset.Icc 1 (3 * M₁),
            if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
               (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
              dispPhiS ((m : ℝ) / (M₁ : ℝ))
            else 0

/-- Stage-1 cross term `S_2` for 2-fold `(d, r)` and signed `a : ℤ`. -/
def stage1S2Bfi (a : ℤ) (M₁ : ℕ) (Dset Rset : Finset ℕ) (γr : ℕ → ℝ) (K₁ K₂ : ℕ) (β : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
    ((γr r₁ * γr r₂ : ℝ) : ℂ) *
      ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ)) *
      ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂,
        β k₁ * starRingEnd ℂ (β k₂) *
          ∑ m ∈ Finset.Icc 1 (3 * M₁),
            if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
               ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
              dispPhiS ((m : ℝ) / (M₁ : ℝ))
            else 0

/-- Stage-1 diagonal-model term `S_3` for 2-fold `(d, r)` and signed `a : ℤ`. -/
def stage1S3Bfi (a : ℤ) (M₁ : ℕ) (Dset Rset : Finset ℕ) (γr : ℕ → ℝ) (K₁ K₂ : ℕ) (β : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
    ((γr r₁ * γr r₂ : ℝ) : ℂ) *
      ((Nat.totient d : ℂ) / (Nat.totient (d * r₁) : ℂ)) *
      ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ)) *
      ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂,
        β k₁ * starRingEnd ℂ (β k₂) *
          ∑ m ∈ Finset.Icc 1 (3 * M₁),
            if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
               ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
              dispPhiS ((m : ℝ) / (M₁ : ℝ))
            else 0

/-- Stage-1 main term `M_1` (the `h = 0` Poisson mode of `S_1`). -/
def stage1M1Bfi (M₁ : ℕ) (Dset Rset : Finset ℕ) (γr : ℕ → ℝ) (K₁ K₂ : ℕ) (β : ℕ → ℂ) : ℂ :=
  (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
    ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
      let g := Nat.gcd r₁ r₂
      ((γr r₁ * γr r₂ * ((g : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
            if k₁ % (d * g) = k₂ % (d * g) then β k₁ * starRingEnd ℂ (β k₂) else 0

/-- Stage-1 main term `M_3` (the `h = 0` Poisson mode of BOTH `S_2` and `S_3`!). -/
def stage1M3Bfi (M₁ : ℕ) (Dset Rset : Finset ℕ) (γr : ℕ → ℝ) (K₁ K₂ : ℕ) (β : ℕ → ℂ) : ℂ :=
  (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
    ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
      let g := Nat.gcd r₁ r₂
      ((γr r₁ * γr r₂ * ((g : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
        ((Nat.totient d : ℂ) / (Nat.totient (d * g) : ℂ)) *
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
            if k₁ % d = k₂ % d then β k₁ * starRingEnd ℂ (β k₂) else 0

/-- Scaling homogeneity (degree 2 in `β`) for `S_1, S_2, S_3, M_1, M_3`, allowing power-saving
files to work cleanly with `‖β' k‖ ≤ 1` while `M_1 - M_3` keeps ZERO `X^η` loss! -/
theorem stage1S1Bfi_scale {a : ℤ} {M₁ K₁ K₂ : ℕ} {Dset Rset : Finset ℕ} {γr : ℕ → ℝ}
    {β : ℕ → ℂ} {c : ℝ} :
    stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ (fun k => (c : ℂ) * β k) =
      ((c ^ 2 : ℝ) : ℂ) * stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β := by
  unfold stage1S1Bfi
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [mul_left_comm]; congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [map_mul, Complex.conj_ofReal]; push_cast; ring

theorem stage1S2Bfi_scale {a : ℤ} {M₁ K₁ K₂ : ℕ} {Dset Rset : Finset ℕ} {γr : ℕ → ℝ}
    {β : ℕ → ℂ} {c : ℝ} :
    stage1S2Bfi a M₁ Dset Rset γr K₁ K₂ (fun k => (c : ℂ) * β k) =
      ((c ^ 2 : ℝ) : ℂ) * stage1S2Bfi a M₁ Dset Rset γr K₁ K₂ β := by
  unfold stage1S2Bfi
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [mul_left_comm]; congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [map_mul, Complex.conj_ofReal]; push_cast; ring

theorem stage1S3Bfi_scale {a : ℤ} {M₁ K₁ K₂ : ℕ} {Dset Rset : Finset ℕ} {γr : ℕ → ℝ}
    {β : ℕ → ℂ} {c : ℝ} :
    stage1S3Bfi a M₁ Dset Rset γr K₁ K₂ (fun k => (c : ℂ) * β k) =
      ((c ^ 2 : ℝ) : ℂ) * stage1S3Bfi a M₁ Dset Rset γr K₁ K₂ β := by
  unfold stage1S3Bfi
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [mul_left_comm]; congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [map_mul, Complex.conj_ofReal]; push_cast; ring

theorem stage1M1Bfi_scale {M₁ K₁ K₂ : ℕ} {Dset Rset : Finset ℕ} {γr : ℕ → ℝ}
    {β : ℕ → ℂ} {c : ℝ} :
    stage1M1Bfi M₁ Dset Rset γr K₁ K₂ (fun k => (c : ℂ) * β k) =
      ((c ^ 2 : ℝ) : ℂ) * stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β := by
  unfold stage1M1Bfi
  rw [mul_left_comm]; congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂ _ => ?_
  dsimp only; rw [mul_left_comm]; congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
  split_ifs
  · rw [map_mul, Complex.conj_ofReal]; push_cast; ring
  · ring

theorem stage1M3Bfi_scale {M₁ K₁ K₂ : ℕ} {Dset Rset : Finset ℕ} {γr : ℕ → ℝ}
    {β : ℕ → ℂ} {c : ℝ} :
    stage1M3Bfi M₁ Dset Rset γr K₁ K₂ (fun k => (c : ℂ) * β k) =
      ((c ^ 2 : ℝ) : ℂ) * stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β := by
  unfold stage1M3Bfi
  rw [mul_left_comm]; congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂ _ => ?_
  dsimp only; rw [mul_left_comm]; congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
  split_ifs
  · rw [map_mul, Complex.conj_ofReal]; push_cast; ring
  · ring

/-- Stage-1 Cauchy–Schwarz with ZERO `X^η` loss on `‖α m‖ ≤ τ(m)^2`:
`‖∑_{d, r} γd d γr r Δ_1‖² ≤ |Dset| * (2 M₁ * (1 + log(2 M₁))^16) * stage1EnergyBfi`. -/
theorem norm_sum_delta1_sq_le_stage1Energy_bfi {a : ℤ} {M₁ M₂ K₁ K₂ : ℕ}
    (hM₁ : 1 ≤ M₁) (hM : M₁ ≤ M₂) (hM₂ : M₂ ≤ 2 * M₁)
    (Dset Rset : Finset ℕ) (α β : ℕ → ℂ) (γd γr : ℕ → ℝ)
    (hα_tau : ∀ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ≤ (m.divisors.card : ℝ) ^ 2)
    (hγd : ∀ d, |γd d| ≤ 1) :
    ‖∑ d ∈ Dset, ∑ r ∈ Rset,
        ((γd d * γr r : ℝ) : ℂ) * delta1TermZ a d r M₁ M₂ K₁ K₂ α β‖ ^ 2 ≤
      (Dset.card : ℝ) * (2 * (M₁ : ℝ) * (1 + Real.log (2 * (M₁ : ℝ))) ^ 16) *
        stage1EnergyBfi a M₁ Dset Rset γr K₁ K₂ β := by
  have hsum_eq :
      (∑ d ∈ Dset, ∑ r ∈ Rset,
          ((γd d * γr r : ℝ) : ℂ) * delta1TermZ a d r M₁ M₂ K₁ K₂ α β) =
      ∑ p ∈ Dset ×ˢ Finset.Icc M₁ M₂,
        ((γd p.1 : ℂ) * α p.2) * stage1BBfi a p.1 Rset γr K₁ K₂ β p.2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hpull : ∀ r,
        ((γd d * γr r : ℝ) : ℂ) * delta1TermZ a d r M₁ M₂ K₁ K₂ α β =
        ∑ m ∈ Finset.Icc M₁ M₂, ((γd d : ℂ) * α m) * ((γr r : ℂ) *
          ((∑ k ∈ Finset.Icc K₁ K₂, if (((d * r : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then β k else 0) -
           ((Nat.totient d : ℂ) / (Nat.totient (d * r) : ℂ)) *
             (∑ k ∈ Finset.Icc K₁ K₂, if ((d : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k) r then β k else 0))) := by
      intro r
      unfold delta1TermZ
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h1 : (∑ k ∈ Finset.Icc K₁ K₂, if (((d * r : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then α m * β k else 0) =
          α m * ∑ k ∈ Finset.Icc K₁ K₂, if (((d * r : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then β k else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      have h2 : (∑ k ∈ Finset.Icc K₁ K₂, if ((d : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k) r then α m * β k else 0) =
          α m * ∑ k ∈ Finset.Icc K₁ K₂, if ((d : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k) r then β k else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [h1, h2]; push_cast; ring
    simp_rw [hpull]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold stage1BBfi
    rw [Finset.mul_sum]
  rw [hsum_eq]
  have htri : ‖∑ p ∈ Dset ×ˢ Finset.Icc M₁ M₂,
      ((γd p.1 : ℂ) * α p.2) * stage1BBfi a p.1 Rset γr K₁ K₂ β p.2‖ ≤
      ∑ p ∈ Dset ×ˢ Finset.Icc M₁ M₂,
        ‖(γd p.1 : ℂ) * α p.2‖ * ‖stage1BBfi a p.1 Rset γr K₁ K₂ β p.2‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Dset ×ˢ Finset.Icc M₁ M₂)
    (fun p => ‖(γd p.1 : ℂ) * α p.2‖) (fun p => ‖stage1BBfi a p.1 Rset γr K₁ K₂ β p.2‖)
  have hL2_α : ∑ p ∈ Dset ×ˢ Finset.Icc M₁ M₂, ‖(γd p.1 : ℂ) * α p.2‖ ^ 2 ≤
      (Dset.card : ℝ) * (2 * (M₁ : ℝ) * (1 + Real.log (2 * (M₁ : ℝ))) ^ 16) := by
    rw [Finset.sum_product]
    have hM₂1 : 1 ≤ M₂ := hM₁.trans hM
    have h2M₁ : 1 ≤ 2 * M₁ := by omega
    have hlogM_le : Real.log (M₂ : ℝ) ≤ Real.log (2 * (M₁ : ℝ)) :=
      Real.log_le_log (by exact_mod_cast hM₂1) (by exact_mod_cast hM₂)
    have hlogM_nn : 0 ≤ Real.log (M₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hM₂1)
    have hinner : ∀ d ∈ Dset, ∑ m ∈ Finset.Icc M₁ M₂, ‖(γd d : ℂ) * α m‖ ^ 2 ≤
        2 * (M₁ : ℝ) * (1 + Real.log (2 * (M₁ : ℝ))) ^ 16 := by
      intro d _
      have hsub : Finset.Icc M₁ M₂ ⊆ Finset.Icc 1 M₂ := fun m hm =>
        Finset.mem_Icc.mpr ⟨hM₁.trans (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2⟩
      calc ∑ m ∈ Finset.Icc M₁ M₂, ‖(γd d : ℂ) * α m‖ ^ 2
          ≤ ∑ m ∈ Finset.Icc M₁ M₂, (m.divisors.card : ℝ) ^ 4 := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have h1 : |γd d| * ‖α m‖ ≤ (m.divisors.card : ℝ) ^ 2 :=
              (mul_le_of_le_one_left (norm_nonneg _) (hγd d)).trans (hα_tau m hm)
            calc (|γd d| * ‖α m‖) ^ 2 ≤ ((m.divisors.card : ℝ) ^ 2) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) h1 2
              _ = (m.divisors.card : ℝ) ^ 4 := by ring
        _ ≤ ∑ m ∈ Finset.Icc 1 M₂, (m.divisors.card : ℝ) ^ 4 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ (M₂ : ℝ) * (1 + Real.log (M₂ : ℝ)) ^ 16 := by
            simpa [show (2 : ℕ) ^ 4 = 16 by decide] using sum_divisors_card_pow_le 4 M₂ hM₂1
        _ ≤ (2 * (M₁ : ℝ)) * (1 + Real.log (2 * (M₁ : ℝ))) ^ 16 :=
            mul_le_mul (by exact_mod_cast hM₂)
              (pow_le_pow_left₀ (by linarith only [hlogM_nn]) (by linarith only [hlogM_le]) 16)
              (by positivity) (by positivity)
    calc ∑ d ∈ Dset, ∑ m ∈ Finset.Icc M₁ M₂, ‖(γd d : ℂ) * α m‖ ^ 2
        ≤ ∑ _d ∈ Dset, (2 * (M₁ : ℝ) * (1 + Real.log (2 * (M₁ : ℝ))) ^ 16) := Finset.sum_le_sum hinner
      _ = (Dset.card : ℝ) * (2 * (M₁ : ℝ) * (1 + Real.log (2 * (M₁ : ℝ))) ^ 16) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have henergy_ge : (∑ p ∈ Dset ×ˢ Finset.Icc M₁ M₂,
      ‖stage1BBfi a p.1 Rset γr K₁ K₂ β p.2‖ ^ 2) ≤
      stage1EnergyBfi a M₁ Dset Rset γr K₁ K₂ β := by
    rw [Finset.sum_product]
    unfold stage1EnergyBfi
    refine Finset.sum_le_sum fun d _ => ?_
    have hsub : Finset.Icc M₁ M₂ ⊆ Finset.Icc 1 (3 * M₁) := by
      intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h1 : ∑ m ∈ Finset.Icc M₁ M₂, ‖stage1BBfi a d Rset γr K₁ K₂ β m‖ ^ 2 =
        ∑ m ∈ Finset.Icc M₁ M₂, dispPhi ((m : ℝ) / (M₁ : ℝ)) *
          ‖stage1BBfi a d Rset γr K₁ K₂ β m‖ ^ 2 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hm
      have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by positivity
      have hmem : (m : ℝ) / (M₁ : ℝ) ∈ Set.Icc (1 : ℝ) 2 :=
        ⟨(le_div_iff₀ hM₁_pos).mpr (by simpa using (Nat.cast_le (α := ℝ)).mpr hl),
         (div_le_iff₀ hM₁_pos).mpr (by exact_mod_cast (hr.trans hM₂))⟩
      rw [dispPhi_eq_one hmem, one_mul]
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
      mul_nonneg (dispPhi_nonneg _) (sq_nonneg _)
  have hlog2M_nn : 0 ≤ Real.log (2 * (M₁ : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
    linarith only [this])
  calc ‖∑ p ∈ Dset ×ˢ Finset.Icc M₁ M₂, _‖ ^ 2
      ≤ (∑ p ∈ Dset ×ˢ Finset.Icc M₁ M₂,
          ‖(γd p.1 : ℂ) * α p.2‖ * ‖stage1BBfi a p.1 Rset γr K₁ K₂ β p.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ p ∈ Dset ×ˢ Finset.Icc M₁ M₂, ‖(γd p.1 : ℂ) * α p.2‖ ^ 2) *
          (∑ p ∈ Dset ×ˢ Finset.Icc M₁ M₂, ‖stage1BBfi a p.1 Rset γr K₁ K₂ β p.2‖ ^ 2) := hcs
    _ ≤ ((Dset.card : ℝ) * (2 * (M₁ : ℝ) * (1 + Real.log (2 * (M₁ : ℝ))) ^ 16)) *
          stage1EnergyBfi a M₁ Dset Rset γr K₁ K₂ β :=
        mul_le_mul hL2_α henergy_ge (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- Helper: expand `c * (∑ r₁, f₁ r₁ * ∑ k₁, g₁ r₁ k₁) * (∑ r₂, f₂ r₂ * ∑ k₂, g₂ r₂ k₂)`. -/
private lemma expand_rk_prod (Rset Kset : Finset ℕ) (c : ℂ)
    (f₁ f₂ : ℕ → ℂ) (g₁ g₂ : ℕ → ℕ → ℂ) :
    c * ((∑ r₁ ∈ Rset, f₁ r₁ * ∑ k₁ ∈ Kset, g₁ r₁ k₁) *
         (∑ r₂ ∈ Rset, f₂ r₂ * ∑ k₂ ∈ Kset, g₂ r₂ k₂)) =
    ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
      (f₁ r₁ * f₂ r₂) * ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset, g₁ r₁ k₁ * g₂ r₂ k₂ * c := by
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  have hinner : (∑ k₁ ∈ Kset, g₁ r₁ k₁) * (∑ k₂ ∈ Kset, g₂ r₂ k₂) =
      ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset, g₁ r₁ k₁ * g₂ r₂ k₂ := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k₁ _ => Finset.mul_sum _ _ _
  calc c * ((f₁ r₁ * ∑ k₁ ∈ Kset, g₁ r₁ k₁) * (f₂ r₂ * ∑ k₂ ∈ Kset, g₂ r₂ k₂))
      = (f₁ r₁ * f₂ r₂) * ((∑ k₁ ∈ Kset, g₁ r₁ k₁) * (∑ k₂ ∈ Kset, g₂ r₂ k₂) * c) := by ring
    _ = (f₁ r₁ * f₂ r₂) * ((∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset, g₁ r₁ k₁ * g₂ r₂ k₂) * c) := by rw [hinner]
    _ = (f₁ r₁ * f₂ r₂) * ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset, g₁ r₁ k₁ * g₂ r₂ k₂ * c := by
        congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_mul _ _ _

/-- Exact identity `stage1EnergyBfi = Re(S_1) - 2 Re(S_2) + Re(S_3)`. -/
theorem stage1EnergyBfi_eq_re_S1_sub_2S2_add_S3 (a : ℤ) (M₁ : ℕ) (Dset Rset : Finset ℕ)
    (γr : ℕ → ℝ) (K₁ K₂ : ℕ) (β : ℕ → ℂ) :
    stage1EnergyBfi a M₁ Dset Rset γr K₁ K₂ β =
      (stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β).re -
      2 * (stage1S2Bfi a M₁ Dset Rset γr K₁ K₂ β).re +
      (stage1S3Bfi a M₁ Dset Rset γr K₁ K₂ β).re := by
  let A (d m : ℕ) : ℂ := ∑ r ∈ Rset, (γr r : ℂ) *
    ∑ k ∈ Finset.Icc K₁ K₂, if (((d * r : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then β k else 0
  let B (d m : ℕ) : ℂ := ∑ r ∈ Rset, ((γr r : ℂ) *
    ((Nat.totient d : ℂ) / (Nat.totient (d * r) : ℂ))) *
    ∑ k ∈ Finset.Icc K₁ K₂, if ((d : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k) r then β k else 0
  have hB_split : ∀ d m, stage1BBfi a d Rset γr K₁ K₂ β m = A d m - B d m := by
    intro d m; unfold stage1BBfi; dsimp only [A, B]
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_assoc]
  have hnorm_sq : ∀ z w : ℂ, ‖z - w‖ ^ 2 = (z * starRingEnd ℂ z).re - 2 * (z * starRingEnd ℂ w).re +
      (w * starRingEnd ℂ w).re := by
    intro z w
    have h1 : ((‖z - w‖ ^ 2 : ℝ) : ℂ) = (z - w) * starRingEnd ℂ (z - w) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : ((‖z - w‖ ^ 2 : ℝ) : ℂ) =
        z * starRingEnd ℂ z - (z * starRingEnd ℂ w + w * starRingEnd ℂ z) + w * starRingEnd ℂ w := by
      rw [h1, map_sub]; ring
    have hre := congrArg Complex.re h2
    simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re] at hre
    have hconj : (w * starRingEnd ℂ z).re = (z * starRingEnd ℂ w).re := by
      rw [← Complex.conj_re (w * starRingEnd ℂ z), map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, mul_comm]
    linarith [hre, hconj]
  have hA_conj : ∀ d m, starRingEnd ℂ (A d m) =
      ∑ r ∈ Rset, (γr r : ℂ) *
        ∑ k ∈ Finset.Icc K₁ K₂,
          if (((d * r : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then starRingEnd ℂ (β k) else 0 := by
    intro d m; dsimp only [A]
    simp only [map_sum, map_mul, Complex.conj_ofReal, apply_ite (starRingEnd ℂ), (starRingEnd ℂ).map_zero]
  have hB_conj : ∀ d m, starRingEnd ℂ (B d m) =
      ∑ r ∈ Rset, ((γr r : ℂ) * ((Nat.totient d : ℂ) / (Nat.totient (d * r) : ℂ))) *
        ∑ k ∈ Finset.Icc K₁ K₂,
          if ((d : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k) r then starRingEnd ℂ (β k) else 0 := by
    intro d m; dsimp only [B]
    simp only [map_sum, map_mul, map_div₀, Complex.conj_ofReal, map_natCast, apply_ite (starRingEnd ℂ), (starRingEnd ℂ).map_zero]
  have hswap3 : ∀ (F : ℕ → ℕ → ℕ → ℂ),
      (∑ m ∈ Finset.Icc 1 (3 * M₁), ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, F r₁ r₂ m) =
      ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ m ∈ Finset.Icc 1 (3 * M₁), F r₁ r₂ m := by
    intro F
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_comm
  have hS1_eq : stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β =
      ∑ d ∈ Dset, ∑ m ∈ Finset.Icc 1 (3 * M₁), dispPhiS ((m : ℝ) / (M₁ : ℝ)) * (A d m * starRingEnd ℂ (A d m)) := by
    unfold stage1S1Bfi
    refine Finset.sum_congr rfl fun d _ => ?_
    symm
    have hexp : ∀ m : ℕ, dispPhiS ((m : ℝ) / (M₁ : ℝ)) * (A d m * starRingEnd ℂ (A d m)) =
        ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          ((γr r₁ * γr r₂ : ℝ) : ℂ) *
            ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂,
              β k₁ * starRingEnd ℂ (β k₂) *
                (if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                    (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
                  dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) := by
      intro m; rw [hA_conj d m]; dsimp only [A]; rw [expand_rk_prod]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      rw [show (γr r₁ : ℂ) * (γr r₂ : ℂ) = ((γr r₁ * γr r₂ : ℝ) : ℂ) by push_cast; ring]
      congr 1; refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      by_cases h1 : (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) <;>
        by_cases h2 : (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) <;>
        simp only [h1, h2, and_self, and_false, false_and, ite_true, ite_false, mul_zero, zero_mul] <;> ring
    simp_rw [hexp]; rw [hswap3]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [← Finset.mul_sum]
  have hS2_eq : stage1S2Bfi a M₁ Dset Rset γr K₁ K₂ β =
      ∑ d ∈ Dset, ∑ m ∈ Finset.Icc 1 (3 * M₁), dispPhiS ((m : ℝ) / (M₁ : ℝ)) * (A d m * starRingEnd ℂ (B d m)) := by
    unfold stage1S2Bfi
    refine Finset.sum_congr rfl fun d _ => ?_
    symm
    have hexp : ∀ m : ℕ, dispPhiS ((m : ℝ) / (M₁ : ℝ)) * (A d m * starRingEnd ℂ (B d m)) =
        ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          (((γr r₁ * γr r₂ : ℝ) : ℂ) * ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ))) *
            ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂,
              β k₁ * starRingEnd ℂ (β k₂) *
                (if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                    ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
                  dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) := by
      intro m; rw [hB_conj d m]; dsimp only [A]; rw [expand_rk_prod]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      rw [show (γr r₁ : ℂ) * ((γr r₂ : ℂ) * ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ))) =
        ((γr r₁ * γr r₂ : ℝ) : ℂ) * ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ)) by push_cast; ring]
      congr 1; refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      by_cases h1 : (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a))
      · by_cases h2 : ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2.1, h2.2⟩]
        · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 ⟨h.2.1, h.2.2⟩)]; ring
      · rw [ite_eq_right h1, zero_mul, zero_mul, ite_eq_right (fun h => h1 h.1), mul_zero]
    simp_rw [hexp]; rw [hswap3]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [← Finset.mul_sum]
  have hS3_eq : stage1S3Bfi a M₁ Dset Rset γr K₁ K₂ β =
      ∑ d ∈ Dset, ∑ m ∈ Finset.Icc 1 (3 * M₁), dispPhiS ((m : ℝ) / (M₁ : ℝ)) * (B d m * starRingEnd ℂ (B d m)) := by
    unfold stage1S3Bfi
    refine Finset.sum_congr rfl fun d _ => ?_
    symm
    have hexp : ∀ m : ℕ, dispPhiS ((m : ℝ) / (M₁ : ℝ)) * (B d m * starRingEnd ℂ (B d m)) =
        ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          (((γr r₁ * γr r₂ : ℝ) : ℂ) *
            ((Nat.totient d : ℂ) / (Nat.totient (d * r₁) : ℂ)) *
            ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ))) *
            ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂,
              β k₁ * starRingEnd ℂ (β k₂) *
                (if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
                    ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
                  dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) := by
      intro m; rw [hB_conj d m]; dsimp only [B]; rw [expand_rk_prod]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      rw [show ((γr r₁ : ℂ) * ((Nat.totient d : ℂ) / (Nat.totient (d * r₁) : ℂ))) *
          ((γr r₂ : ℂ) * ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ))) =
        ((γr r₁ * γr r₂ : ℝ) : ℂ) *
          ((Nat.totient d : ℂ) / (Nat.totient (d * r₁) : ℂ)) *
          ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ)) by push_cast; ring]
      congr 1; refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      by_cases h1 : ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁
      · by_cases h2 : ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1.1, h1.2, h2.1, h2.2⟩]
        · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun ⟨_, _, h2a, h2b⟩ => h2 ⟨h2a, h2b⟩)]; ring
      · have hn : ¬(((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
            ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂) := fun h => h1 ⟨h.1, h.2.1⟩
        rw [ite_eq_right h1, ite_eq_right hn]; ring
    simp_rw [hexp]; rw [hswap3]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [← Finset.mul_sum]
  rw [hS1_eq, hS2_eq, hS3_eq]
  unfold stage1EnergyBfi
  simp only [Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => ?_
  rw [hB_split, hnorm_sq]
  have hreal_mul : ∀ z : ℂ, (dispPhiS ((m : ℝ) / (M₁ : ℝ)) * z).re =
      dispPhi ((m : ℝ) / (M₁ : ℝ)) * z.re := fun z => by
    change ((dispPhi ((m : ℝ) / (M₁ : ℝ)) : ℂ) * z).re = _
    simp [Complex.mul_re]
  rw [hreal_mul, hreal_mul, hreal_mul]; ring

/-- Component decomposition of `stage1EnergyBfi` into the four centered pieces! -/
theorem stage1EnergyBfi_le_components (a : ℤ) (M₁ : ℕ) (Dset Rset : Finset ℕ)
    (γr : ℕ → ℝ) (K₁ K₂ : ℕ) (β : ℕ → ℂ) :
    stage1EnergyBfi a M₁ Dset Rset γr K₁ K₂ β ≤
      ‖stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β‖ +
      2 * ‖stage1S2Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β‖ +
      ‖stage1S3Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β‖ +
      ‖stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β‖ := by
  rw [stage1EnergyBfi_eq_re_S1_sub_2S2_add_S3]
  set S1 := stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β
  set S2 := stage1S2Bfi a M₁ Dset Rset γr K₁ K₂ β
  set S3 := stage1S3Bfi a M₁ Dset Rset γr K₁ K₂ β
  set M1 := stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β
  set M3 := stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β
  have hrew : S1.re - 2 * S2.re + S3.re =
      (S1 - M1).re - 2 * (S2 - M3).re + (S3 - M3).re + (M1 - M3).re := by
    simp only [Complex.sub_re]; ring
  rw [hrew]
  have h1 : (S1 - M1).re ≤ ‖S1 - M1‖ := Complex.re_le_norm _
  have h2 : -(S2 - M3).re ≤ ‖S2 - M3‖ := by
    have := Complex.abs_re_le_norm (S2 - M3)
    linarith [neg_le_abs (S2 - M3).re]
  have h3 : (S3 - M3).re ≤ ‖S3 - M3‖ := Complex.re_le_norm _
  have h4 : (M1 - M3).re ≤ ‖M1 - M3‖ := Complex.re_le_norm _
  linarith only [h1, h2, h3, h4]

/-- Exact match between `stage1M1Bfi - stage1M3Bfi` and `BfiDispMain.mainTermDiffSumBfi`. -/
theorem stage1M1Bfi_sub_stage1M3Bfi_eq (M₁ : ℕ) (Dset Rset : Finset ℕ)
    (γr : ℕ → ℝ) (K₁ K₂ : ℕ) (β : ℕ → ℂ) :
    stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β =
      (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
        mainTermDiffSumBfi Dset Rset γr K₁ K₂ β := by
  unfold stage1M1Bfi stage1M3Bfi mainTermDiffSumBfi
  rw [← mul_sub]
  congr 1
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun r₁ _ =>
    Finset.sum_congr rfl fun r₂ _ => ?_
  rw [show ∀ (x y z w : ℂ), x * z - x * y * w = x * (z - y * w) by intros; ring]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  split_ifs <;> ring

/-! ### 3. Exact `c₁ * c₂` reciprocity for signed `a : ℤ` and arbitrary `c_k = gcd(k₁, k₂) ≥ 1` -/

/-- Exact CRT solution and `c₁ * c₂` reciprocity phase decomposition for `S_1` at ANY `k₁ ≠ k₂`
with arbitrary `c_k = Nat.gcd k₁ k₂ ≥ 1` and signed `a : ℤ`! -/
theorem stage1_reciprocity_ck_bfi {a : ℤ} {d g r₁' r₂' k₁ k₂ : ℕ}
    (hd : 1 ≤ d) (hg : 1 ≤ g) (hr₁' : 1 ≤ r₁') (hr₂' : 1 ≤ r₂') (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hr_cop : r₁'.Coprime r₂')
    (hk₁_cop : k₁.Coprime (d * g * r₁')) (hk₂_cop : k₂.Coprime (d * g * r₂'))
    (hmod : k₁ % (d * g) = k₂ % (d * g)) (hne : k₁ ≠ k₂) :
    let L : ℕ := d * g * r₁' * r₂'
    let c_k : ℕ := Nat.gcd k₁ k₂
    let k₁' : ℕ := k₁ / c_k
    let k₂' : ℕ := k₂ / c_k
    let c₂ : ℕ := Nat.gcd c_k (k₂' ^ c_k)
    let c₁ : ℕ := c_k / c₂
    let k₁_eff : ℕ := c₁ * k₁'
    let k₂_eff : ℕ := c₂ * k₂'
    let M : ℕ := k₁_eff * r₂'
    ∃ (f' : ℤ) (b₀ : ℕ) (hM_cop : (r₁' * k₂_eff).Coprime M)
      (hc₁_cop : (L * k₂_eff).Coprime c₁) (hc₂_cop : (L * k₁_eff).Coprime c₂)
      (hM_nz : NeZero M) (hc₁_nz : NeZero c₁) (hc₂_nz : NeZero c₂),
      c₁ * c₂ = c_k ∧ c₁.Coprime c₂ ∧ c_k.Coprime L ∧ k₁'.Coprime k₂' ∧
      1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ k₁' ∧ 1 ≤ k₂' ∧ 1 ≤ M ∧
      (d * g : ℤ) * f' = (k₁' : ℤ) - (k₂' : ℤ) ∧ f' ≠ 0 ∧ b₀ < L ∧
      (∀ m : ℕ, ((((d * g * r₁' : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                 (((d * g * r₂' : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a))) ↔
                (m : ℤ) ≡ (b₀ : ℤ) [ZMOD L]) ∧
      (∀ h : ℤ,
        letI : NeZero M := hM_nz
        letI : NeZero c₁ := hc₁_nz
        letI : NeZero c₂ := hc₂_nz
        crossCuspExp ((((b₀ : ℤ) * h : ℤ) : ℝ) / (L : ℝ)) =
          crossCuspExp (((a : ℝ) * (h : ℝ)) / ((k₁ : ℝ) * (L : ℝ))) *
          ZMod.stdAddChar (((a * f' * h : ℤ) : ZMod M) *
            (↑(ZMod.unitOfCoprime (r₁' * k₂_eff) hM_cop)⁻¹ : ZMod M)) *
          ZMod.stdAddChar ((((-a) * h : ℤ) : ZMod c₁) *
            (↑(ZMod.unitOfCoprime (L * k₂_eff) hc₁_cop)⁻¹ : ZMod c₁)) *
          ZMod.stdAddChar ((((-a) * h : ℤ) : ZMod c₂) *
            (↑(ZMod.unitOfCoprime (L * k₁_eff) hc₂_cop)⁻¹ : ZMod c₂))) := by
  intro L c_k k₁' k₂' c₂ c₁ k₁_eff k₂_eff M
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hck_pos : 0 < c_k := Nat.gcd_pos_of_pos_left k₂ (by omega)
  have hk₁'_mul : c_k * k₁' = k₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left k₁ k₂)
  have hk₂'_mul : c_k * k₂' = k₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right k₁ k₂)
  have hk₁'_pos : 1 ≤ k₁' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left k₁ k₂)) hck_pos
  have hk₂'_pos : 1 ≤ k₂' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right k₁ k₂)) hck_pos
  have hk'_cop : k₁'.Coprime k₂' := Nat.coprime_div_gcd_div_gcd hck_pos
  have hck_cop_L : c_k.Coprime L := by
    have h1 : c_k.Coprime (d * g * r₁') := hk₁_cop.coprime_dvd_left (Nat.gcd_dvd_left k₁ k₂)
    have h2 : c_k.Coprime r₂' :=
      (hk₂_cop.coprime_dvd_left (Nat.gcd_dvd_right k₁ k₂)).coprime_dvd_right (dvd_mul_left r₂' (d * g))
    exact h1.mul_right h2
  have hc₂_pos : 1 ≤ c₂ := Nat.gcd_pos_of_pos_left _ hck_pos
  have hc₁_mul : c₁ * c₂ = c_k := Nat.div_mul_cancel (Nat.gcd_dvd_left c_k (k₂' ^ c_k))
  have hc₁_pos : 1 ≤ c₁ := by
    rcases Nat.eq_zero_or_pos c₁ with h0 | hpos
    · rw [h0, zero_mul] at hc₁_mul; omega
    · exact hpos
  have hc₂_prime : ∀ p : ℕ, p.Prime → p ∣ c₂ → p ∣ k₂' := fun p hp hpd =>
    hp.dvd_of_dvd_pow (hpd.trans (Nat.gcd_dvd_right c_k (k₂' ^ c_k)))
  have hc₁_cop_k₂' : c₁.Coprime k₂' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
    have hp_c₁ : p ∣ c₁ := hpd.trans (Nat.gcd_dvd_left c₁ k₂')
    have hp_k₂' : p ∣ k₂' := hpd.trans (Nat.gcd_dvd_right c₁ k₂')
    let e := c_k.factorization p
    have hpe_ck : p ^ e ∣ c_k := Nat.ordProj_dvd c_k p
    have he_le : e ≤ c_k := by
      have hp2 : 2 ≤ p := hp.two_le
      have h1 : p ^ e ≤ c_k := Nat.le_of_dvd hck_pos hpe_ck
      have h2 : e < 2 ^ e := Nat.lt_two_pow_self
      have h3 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp2 e
      omega
    have hpe_k₂ : p ^ e ∣ k₂' ^ c_k :=
      (pow_dvd_pow_of_dvd hp_k₂' e).trans (pow_dvd_pow k₂' he_le)
    have hpe_c₂ : p ^ e ∣ c₂ := Nat.dvd_gcd hpe_ck hpe_k₂
    have hpe1_ck : p ^ (e + 1) ∣ c_k := by
      rw [pow_succ, ← hc₁_mul]
      exact (mul_dvd_mul hpe_c₂ hp_c₁).trans (by rw [mul_comm])
    exact Nat.pow_succ_factorization_not_dvd hck_pos.ne' hp hpe1_ck
  have hc₁_cop_c₂ : c₁.Coprime c₂ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
    have hp_c₁ : p ∣ c₁ := hpd.trans (Nat.gcd_dvd_left c₁ c₂)
    have hp_k₂' : p ∣ k₂' := hc₂_prime p hp (hpd.trans (Nat.gcd_dvd_right c₁ c₂))
    exact hp.not_dvd_one (hc₁_cop_k₂'.gcd_eq_one ▸ Nat.dvd_gcd hp_c₁ hp_k₂')
  have hc₂_cop_k₁' : c₂.Coprime k₁' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
    have hp_k₂' : p ∣ k₂' := hc₂_prime p hp (hpd.trans (Nat.gcd_dvd_left c₂ k₁'))
    have hp_k₁' : p ∣ k₁' := hpd.trans (Nat.gcd_dvd_right c₂ k₁')
    exact hp.not_dvd_one (hk'_cop.gcd_eq_one ▸ Nat.dvd_gcd hp_k₁' hp_k₂')
  have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.mul_pos hc₁_pos hk₁'_pos) hr₂'
  have hk₁'_cop_dr₁ : k₁'.Coprime (d * g * r₁') := hk₁_cop.coprime_dvd_left (hk₁'_mul ▸ dvd_mul_left k₁' c_k)
  have hk₂'_cop_dr₂ : k₂'.Coprime (d * g * r₂') := hk₂_cop.coprime_dvd_left (hk₂'_mul ▸ dvd_mul_left k₂' c_k)
  have hc₁_cop_L : c₁.Coprime L := hck_cop_L.coprime_dvd_left (hc₁_mul ▸ dvd_mul_right c₁ c₂)
  have hc₂_cop_L : c₂.Coprime L := hck_cop_L.coprime_dvd_left (hc₁_mul ▸ dvd_mul_left c₂ c₁)
  have hM_cop : (r₁' * k₂_eff).Coprime M := by
    dsimp only [M, k₁_eff, k₂_eff]
    have hr₁_c₁ : r₁'.Coprime c₁ := (hc₁_cop_L.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left r₁' (d * g)) r₂')).symm
    have hr₁_k₁' : r₁'.Coprime k₁' := (hk₁'_cop_dr₁.coprime_dvd_right (dvd_mul_left r₁' (d * g))).symm
    have hc₂_r₂' : c₂.Coprime r₂' := hc₂_cop_L.coprime_dvd_right (dvd_mul_left r₂' (d * g * r₁'))
    have hk₂'_r₂' : k₂'.Coprime r₂' := hk₂'_cop_dr₂.coprime_dvd_right (dvd_mul_left r₂' (d * g))
    exact (hr₁_c₁.mul_right hr₁_k₁' |>.mul_right hr_cop).mul_left
      (((hc₁_cop_c₂.symm.mul_right hc₂_cop_k₁').mul_right hc₂_r₂').mul_left
        ((hc₁_cop_k₂'.symm.mul_right hk'_cop.symm).mul_right hk₂'_r₂'))
  have hc₁_cop : (L * k₂_eff).Coprime c₁ := by
    dsimp only [k₂_eff]
    exact hc₁_cop_L.symm.mul_left (hc₁_cop_c₂.symm.mul_left hc₁_cop_k₂'.symm)
  have hc₂_cop : (L * k₁_eff).Coprime c₂ := by
    dsimp only [k₁_eff]
    exact hc₂_cop_L.symm.mul_left (hc₁_cop_c₂.mul_left hc₂_cop_k₁'.symm)
  have hdg_dvd : ((d * g : ℕ) : ℤ) ∣ (k₁' : ℤ) - (k₂' : ℤ) := by
    have h1 : ((d * g : ℕ) : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ) := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm)
    have h2 : (k₁ : ℤ) - (k₂ : ℤ) = (c_k : ℤ) * ((k₁' : ℤ) - (k₂' : ℤ)) := by
      rw [← hk₁'_mul, ← hk₂'_mul]; push_cast; ring
    rw [h2] at h1
    have hcop_dg : IsCoprime ((d * g : ℕ) : ℤ) (c_k : ℤ) :=
      ((hck_cop_L.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right (d * g) r₁') r₂')).symm).isCoprime
    exact hcop_dg.dvd_of_dvd_mul_left h1
  obtain ⟨f', hf'⟩ := hdg_dvd
  have hf'_eq : (d * g : ℤ) * f' = (k₁' : ℤ) - (k₂' : ℤ) := by push_cast at hf'; linarith only [hf']
  have hf'_ne : f' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hf'_eq
    have heq : k₁' = k₂' := by omega
    exact hne (by rw [← hk₁'_mul, ← hk₂'_mul, heq])
  -- Construct unique `b₀ < L` solving the joint congruence via Bezout on `r₁', r₂'`!
  have hb₀_ex : ∃ b₀ : ℕ, b₀ < L ∧
      ∀ m : ℕ, ((((d * g * r₁' : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                (((d * g * r₂' : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a))) ↔
               (m : ℤ) ≡ (b₀ : ℤ) [ZMOD L] := by
    have : NeZero (d * g * r₁') := ⟨by positivity⟩
    have : NeZero (d * g * r₂') := ⟨by positivity⟩
    let u₁ : (ZMod (d * g * r₁'))ˣ := ZMod.unitOfCoprime k₁ hk₁_cop
    let u₂ : (ZMod (d * g * r₂'))ˣ := ZMod.unitOfCoprime k₂ hk₂_cop
    let x₁ : ℕ := ((a : ZMod (d * g * r₁')) * (↑u₁⁻¹ : ZMod (d * g * r₁'))).val
    let x₂ : ℕ := ((a : ZMod (d * g * r₂')) * (↑u₂⁻¹ : ZMod (d * g * r₂'))).val
    have hx₁ : ((x₁ * k₁ : ℕ) : ℤ) ≡ a [ZMOD (d * g * r₁' : ℕ)] := by
      have hz : (((x₁ * k₁ : ℕ) : ℤ) : ZMod (d * g * r₁')) = (a : ZMod (d * g * r₁')) := by
        rw [Int.cast_natCast, Nat.cast_mul]; dsimp only [x₁]
        rw [ZMod.natCast_zmod_val, mul_assoc (a : ZMod (d * g * r₁'))]
        have hu : (↑u₁⁻¹ : ZMod (d * g * r₁')) * (k₁ : ZMod (d * g * r₁')) = 1 := by
          change (↑u₁⁻¹ : ZMod (d * g * r₁')) * (u₁ : ZMod (d * g * r₁')) = 1
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [hu, mul_one]
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hz
    have hx₂ : ((x₂ * k₂ : ℕ) : ℤ) ≡ a [ZMOD (d * g * r₂' : ℕ)] := by
      have hz : (((x₂ * k₂ : ℕ) : ℤ) : ZMod (d * g * r₂')) = (a : ZMod (d * g * r₂')) := by
        rw [Int.cast_natCast, Nat.cast_mul]; dsimp only [x₂]
        rw [ZMod.natCast_zmod_val, mul_assoc (a : ZMod (d * g * r₂'))]
        have hu : (↑u₂⁻¹ : ZMod (d * g * r₂')) * (k₂ : ZMod (d * g * r₂')) = 1 := by
          change (↑u₂⁻¹ : ZMod (d * g * r₂')) * (u₂ : ZMod (d * g * r₂')) = 1
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [hu, mul_one]
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hz
    have hx_dg : x₁ % (d * g) = x₂ % (d * g) := by
      have h1 : ((x₁ * k₁ : ℕ) : ℤ) ≡ a [ZMOD (d * g : ℕ)] :=
        hx₁.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right (d * g) r₁'))
      have h2 : ((x₂ * k₂ : ℕ) : ℤ) ≡ a [ZMOD (d * g : ℕ)] :=
        hx₂.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right (d * g) r₂'))
      have h3N : (x₁ * k₁) % (d * g) = (x₂ * k₂) % (d * g) :=
        Int.natCast_modEq_iff.mp (h1.trans h2.symm)
      have h4N : (x₁ * k₁) % (d * g) = (x₂ * k₁) % (d * g) :=
        h3N.trans (Nat.ModEq.mul_left x₂ hmod.symm)
      exact Nat.ModEq.cancel_right_of_coprime (hk₁_cop.coprime_dvd_right (dvd_mul_right (d * g) r₁')).symm h4N
    have hbez : (r₁' : ℤ) * Nat.gcdA r₁' r₂' + (r₂' : ℤ) * Nat.gcdB r₁' r₂' = 1 := by
      have h := Nat.gcd_eq_gcd_ab r₁' r₂'; rw [hr_cop.gcd_eq_one, Nat.cast_one] at h; linarith only [h]
    let z₀ : ℤ := (x₁ : ℤ) + ((x₂ : ℤ) - (x₁ : ℤ)) * (r₁' : ℤ) * Nat.gcdA r₁' r₂'
    let b₀ : ℕ := (z₀ % (L : ℤ)).toNat
    have hb₀_lt : b₀ < L := by
      have h1 := Int.emod_nonneg z₀ (by omega : (L : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos z₀ (by exact_mod_cast hL_pos : (0 : ℤ) < (L : ℤ))
      dsimp only [b₀]; omega
    have hb₀_mod : (b₀ : ℤ) ≡ z₀ [ZMOD L] := by
      dsimp only [b₀]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg z₀ (by omega : (L : ℤ) ≠ 0))]
      exact Int.mod_modEq z₀ L
    have hz₁ : z₀ ≡ (x₁ : ℤ) [ZMOD (d * g * r₁' : ℕ)] := by
      rw [Int.modEq_iff_dvd]
      obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hx_dg)
      refine ⟨-w * Nat.gcdA r₁' r₂', ?_⟩
      dsimp only [z₀]; push_cast at hw ⊢; rw [hw]; ring
    have hz₂ : z₀ ≡ (x₂ : ℤ) [ZMOD (d * g * r₂' : ℕ)] := by
      rw [Int.modEq_iff_dvd]
      obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hx_dg)
      refine ⟨w * Nat.gcdB r₁' r₂', ?_⟩
      have hdiff : (x₂ : ℤ) - z₀ = ((x₂ : ℤ) - (x₁ : ℤ)) * ((r₂' : ℤ) * Nat.gcdB r₁' r₂') := by
        dsimp only [z₀]
        calc (x₂ : ℤ) - ((x₁ : ℤ) + ((x₂ : ℤ) - (x₁ : ℤ)) * (r₁' : ℤ) * Nat.gcdA r₁' r₂')
            = ((x₂ : ℤ) - (x₁ : ℤ)) * (1 - (r₁' : ℤ) * Nat.gcdA r₁' r₂') := by ring
          _ = ((x₂ : ℤ) - (x₁ : ℤ)) * ((r₂' : ℤ) * Nat.gcdB r₁' r₂') := by rw [← hbez]; ring_nf
      rw [hdiff, hw]; push_cast; ring
    have hb₁ : (b₀ : ℤ) ≡ (x₁ : ℤ) [ZMOD (d * g * r₁' : ℕ)] :=
      (hb₀_mod.of_dvd (by dsimp only [L]; exact_mod_cast dvd_mul_right (d * g * r₁') r₂')).trans hz₁
    have hb₂ : (b₀ : ℤ) ≡ (x₂ : ℤ) [ZMOD (d * g * r₂' : ℕ)] :=
      (hb₀_mod.of_dvd (by
        have hdvd : d * g * r₂' ∣ L := ⟨r₁', by dsimp only [L]; ring⟩
        exact_mod_cast hdvd)).trans hz₂
    refine ⟨b₀, hb₀_lt, fun m => ?_⟩
    have hiff1 : (((d * g * r₁' : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ↔
        (m : ℤ) ≡ (b₀ : ℤ) [ZMOD (d * g * r₁' : ℕ)] := by
      rw [dvd_sub_iff_modEqZ]
      have h1 : ((m * k₁ : ℕ) : ℤ) ≡ a [ZMOD (d * g * r₁' : ℕ)] ↔
          ((m * k₁ : ℕ) : ℤ) ≡ ((x₁ * k₁ : ℕ) : ℤ) [ZMOD (d * g * r₁' : ℕ)] :=
        ⟨fun h => h.trans hx₁.symm, fun h => h.trans hx₁⟩
      rw [h1, Int.natCast_modEq_iff]
      constructor
      · intro h; exact (Int.natCast_modEq_iff.mpr (Nat.ModEq.cancel_right_of_coprime hk₁_cop.symm h)).trans hb₁.symm
      · intro h; exact Nat.ModEq.mul_right k₁ (Int.natCast_modEq_iff.mp (h.trans hb₁))
    have hiff2 : (((d * g * r₂' : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ↔
        (m : ℤ) ≡ (b₀ : ℤ) [ZMOD (d * g * r₂' : ℕ)] := by
      rw [dvd_sub_iff_modEqZ]
      have h2 : ((m * k₂ : ℕ) : ℤ) ≡ a [ZMOD (d * g * r₂' : ℕ)] ↔
          ((m * k₂ : ℕ) : ℤ) ≡ ((x₂ * k₂ : ℕ) : ℤ) [ZMOD (d * g * r₂' : ℕ)] :=
        ⟨fun h => h.trans hx₂.symm, fun h => h.trans hx₂⟩
      rw [h2, Int.natCast_modEq_iff]
      constructor
      · intro h; exact (Int.natCast_modEq_iff.mpr (Nat.ModEq.cancel_right_of_coprime hk₂_cop.symm h)).trans hb₂.symm
      · intro h; exact Nat.ModEq.mul_right k₂ (Int.natCast_modEq_iff.mp (h.trans hb₂))
    rw [hiff1, hiff2, Int.modEq_iff_dvd, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
    constructor
    · rintro ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩
      have heq : ((d * g : ℕ) : ℤ) * ((r₁' : ℤ) * q₁) = ((d * g : ℕ) : ℤ) * ((r₂' : ℤ) * q₂) := by
        push_cast at hq₁ hq₂ ⊢; linarith only [hq₁, hq₂]
      have hr_eq : (r₁' : ℤ) * q₁ = (r₂' : ℤ) * q₂ :=
        mul_left_cancel₀ (by positivity : ((d * g : ℕ) : ℤ) ≠ 0) heq
      obtain ⟨w, hw⟩ := hr_cop.symm.isCoprime.dvd_of_dvd_mul_left (show (r₂' : ℤ) ∣ (r₁' : ℤ) * q₁ from ⟨q₂, hr_eq⟩)
      refine ⟨w, ?_⟩
      dsimp only [L]; push_cast at hq₁ ⊢; rw [hq₁, hw]; ring
    · rintro ⟨w, hw⟩
      dsimp only [L] at hw; push_cast at hw ⊢
      exact ⟨⟨(r₂' : ℤ) * w, by linarith only [hw]⟩, ⟨(r₁' : ℤ) * w, by linarith only [hw]⟩⟩
  obtain ⟨b₀, hb₀_lt, hb₀_iff⟩ := hb₀_ex
  have hM_nz : NeZero M := ⟨by omega⟩
  have hc₁_nz : NeZero c₁ := ⟨by omega⟩
  have hc₂_nz : NeZero c₂ := ⟨by omega⟩
  refine ⟨f', b₀, hM_cop, hc₁_cop, hc₂_cop, hM_nz, hc₁_nz, hc₂_nz,
    hc₁_mul, hc₁_cop_c₂, hck_cop_L, hk'_cop,
    hc₁_pos, hc₂_pos, hk₁'_pos, hk₂'_pos, hM_pos, hf'_eq, hf'_ne, hb₀_lt, hb₀_iff, ?_⟩
  intro h
  have : NeZero M := hM_nz
  have : NeZero c₁ := hc₁_nz
  have : NeZero c₂ := hc₂_nz
  have hb₀_sol := (hb₀_iff b₀).mpr (Int.ModEq.refl _)
  obtain ⟨j₁, hj₁⟩ := hb₀_sol.1
  obtain ⟨j₂, hj₂⟩ := hb₀_sol.2
  have hbk₁ : (b₀ : ℤ) * (k₁ : ℤ) = a + ((d * g * r₁' : ℕ) : ℤ) * j₁ := by
    push_cast at hj₁ ⊢; linarith only [hj₁]
  have hbk₂ : (b₀ : ℤ) * (k₂ : ℤ) = a + ((d * g * r₂' : ℕ) : ℤ) * j₂ := by
    push_cast at hj₂ ⊢; linarith only [hj₂]
  have hcross : (r₁' : ℤ) * (k₂' : ℤ) * j₁ - (r₂' : ℤ) * (k₁' : ℤ) * j₂ = a * f' := by
    have hsub : (k₂' : ℤ) * ((b₀ : ℤ) * (k₁ : ℤ)) - (k₁' : ℤ) * ((b₀ : ℤ) * (k₂ : ℤ)) = 0 := by
      rw [← hk₁'_mul, ← hk₂'_mul]; push_cast; ring
    rw [hbk₁, hbk₂] at hsub
    have hmul : ((d * g : ℕ) : ℤ) * ((r₁' : ℤ) * (k₂' : ℤ) * j₁ - (r₂' : ℤ) * (k₁' : ℤ) * j₂) =
        ((d * g : ℕ) : ℤ) * (a * f') := by
      have h1 : ((d * g : ℕ) : ℤ) * (a * f') = a * ((k₁' : ℤ) - (k₂' : ℤ)) := by
        rw [← hf'_eq]; push_cast; ring
      push_cast at hsub h1 ⊢
      nlinarith only [hsub, h1]
    exact mul_left_cancel₀ (by positivity : ((d * g : ℕ) : ℤ) ≠ 0) hmul
  let uM : ℕ := (↑(ZMod.unitOfCoprime (r₁' * k₂_eff) hM_cop)⁻¹ : ZMod M).val
  let u1 : ℕ := (↑(ZMod.unitOfCoprime (L * k₂_eff) hc₁_cop)⁻¹ : ZMod c₁).val
  let u2 : ℕ := (↑(ZMod.unitOfCoprime (L * k₁_eff) hc₂_cop)⁻¹ : ZMod c₂).val
  have huM_inv : ((r₁' * k₂_eff : ℕ) : ZMod M) * (uM : ZMod M) = 1 := by
    dsimp only [uM]; rw [ZMod.natCast_zmod_val]
    change ((ZMod.unitOfCoprime (r₁' * k₂_eff) hM_cop : ZMod M) *
      (↑(ZMod.unitOfCoprime (r₁' * k₂_eff) hM_cop)⁻¹ : ZMod M)) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hu1_inv : ((L * k₂_eff : ℕ) : ZMod c₁) * (u1 : ZMod c₁) = 1 := by
    dsimp only [u1]; rw [ZMod.natCast_zmod_val]
    change ((ZMod.unitOfCoprime (L * k₂_eff) hc₁_cop : ZMod c₁) *
      (↑(ZMod.unitOfCoprime (L * k₂_eff) hc₁_cop)⁻¹ : ZMod c₁)) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hu2_inv : ((L * k₁_eff : ℕ) : ZMod c₂) * (u2 : ZMod c₂) = 1 := by
    dsimp only [u2]; rw [ZMod.natCast_zmod_val]
    change ((ZMod.unitOfCoprime (L * k₁_eff) hc₂_cop : ZMod c₂) *
      (↑(ZMod.unitOfCoprime (L * k₁_eff) hc₂_cop)⁻¹ : ZMod c₂)) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hstdM : ZMod.stdAddChar (((a * f' * h : ℤ) : ZMod M) *
      (↑(ZMod.unitOfCoprime (r₁' * k₂_eff) hM_cop)⁻¹ : ZMod M)) =
      crossCuspExp (((a * f' * h * (uM : ℤ) : ℤ) : ℝ) / (M : ℝ)) := by
    rw [← stdAddChar_intCast_eq_e M (a * f' * h * (uM : ℤ))]
    congr 1; push_cast; dsimp only [uM]; rw [ZMod.natCast_zmod_val]
  have hstd1 : ZMod.stdAddChar ((((-a) * h : ℤ) : ZMod c₁) *
      (↑(ZMod.unitOfCoprime (L * k₂_eff) hc₁_cop)⁻¹ : ZMod c₁)) =
      crossCuspExp (((((-a) * h * (u1 : ℤ) : ℤ) : ℝ)) / (c₁ : ℝ)) := by
    rw [← stdAddChar_intCast_eq_e c₁ ((-a) * h * (u1 : ℤ))]
    congr 1; push_cast; dsimp only [u1]; rw [ZMod.natCast_zmod_val]
  have hstd2 : ZMod.stdAddChar ((((-a) * h : ℤ) : ZMod c₂) *
      (↑(ZMod.unitOfCoprime (L * k₁_eff) hc₂_cop)⁻¹ : ZMod c₂)) =
      crossCuspExp (((((-a) * h * (u2 : ℤ) : ℤ) : ℝ)) / (c₂ : ℝ)) := by
    rw [← stdAddChar_intCast_eq_e c₂ ((-a) * h * (u2 : ℤ))]
    congr 1; push_cast; dsimp only [u2]; rw [ZMod.natCast_zmod_val]
  rw [hstdM, hstd1, hstd2, ← crossCuspExp_add_eq, ← crossCuspExp_add_eq, ← crossCuspExp_add_eq]
  have hk₁_eq_c₂ : k₁ = c₂ * k₁_eff := by dsimp only [k₁_eff]; rw [← hk₁'_mul, ← hc₁_mul]; ring
  have hk₂_eq_c₁ : k₂ = c₁ * k₂_eff := by dsimp only [k₂_eff]; rw [← hk₂'_mul, ← hc₁_mul]; ring
  have hdiv_L : (b₀ : ℝ) / (L : ℝ) - (a : ℝ) / ((k₁ : ℝ) * (L : ℝ)) =
      (j₁ : ℝ) / ((c₂ : ℝ) * (M : ℝ)) := by
    have hk₁_posR : (0 : ℝ) < (k₁ : ℝ) := by positivity
    have hL_posR : (0 : ℝ) < (L : ℝ) := by positivity
    have hc₂_posR : (0 : ℝ) < (c₂ : ℝ) := by positivity
    have hM_posR : (0 : ℝ) < (M : ℝ) := by positivity
    have hbk₁R : (b₀ : ℝ) * (k₁ : ℝ) = (a : ℝ) + ((d * g * r₁' : ℕ) : ℝ) * (j₁ : ℝ) := by exact_mod_cast hbk₁
    have hLM : (k₁ : ℝ) * (L : ℝ) = ((d * g * r₁' : ℕ) : ℝ) * ((c₂ : ℝ) * (M : ℝ)) := by
      have : k₁ * L = (d * g * r₁') * (c₂ * M) := by dsimp only [L, M]; rw [hk₁_eq_c₂]; ring
      exact_mod_cast this
    have hsub : (b₀ : ℝ) * (k₁ : ℝ) - (a : ℝ) = ((d * g * r₁' : ℕ) : ℝ) * (j₁ : ℝ) := by linarith only [hbk₁R]
    have hkey : ((b₀ : ℝ) * (k₁ : ℝ) - (a : ℝ)) * ((c₂ : ℝ) * (M : ℝ)) = (j₁ : ℝ) * ((k₁ : ℝ) * (L : ℝ)) := by
      rw [hsub, hLM]; ring
    field_simp [hk₁_posR.ne', hL_posR.ne', hc₂_posR.ne', hM_posR.ne']
    linarith only [hkey]
  let M₁_q : ℕ := k₁' * r₂'
  have hM_eq : M = c₁ * M₁_q := by dsimp only [M, k₁_eff, M₁_q]; ring
  let N_int : ℤ := j₁ - (c₂ : ℤ) * (a * f' * (uM : ℤ)) +
    (c₂ : ℤ) * (M₁_q : ℤ) * (a * (u1 : ℤ)) + (M : ℤ) * (a * (u2 : ℤ))
  have hdvd_c₂ : (c₂ : ℤ) ∣ N_int := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hM_u2 : ((M : ℤ) * (a * (u2 : ℤ)) : ZMod c₂) = -((j₁ : ZMod c₂)) := by
      have h1 : ((d * g * r₁' : ℕ) : ZMod c₂) * (j₁ : ZMod c₂) = -((a : ZMod c₂)) := by
        have hbkZ := congrArg (Int.cast (R := ZMod c₂)) hbk₁
        have hc₂_dvd_k₁ : c₂ ∣ k₁ := ⟨k₁_eff, hk₁_eq_c₂⟩
        have hk₁_zero : (k₁ : ZMod c₂) = 0 := (ZMod.natCast_eq_zero_iff k₁ c₂).mpr hc₂_dvd_k₁
        simp only [Int.cast_mul, Int.cast_natCast, Int.cast_add, hk₁_zero, mul_zero] at hbkZ
        exact eq_neg_of_add_eq_zero_right hbkZ.symm
      have h2 : ((d * g * r₁' : ℕ) : ZMod c₂) * (((M : ℤ) * (a * (u2 : ℤ)) : ZMod c₂) + (j₁ : ZMod c₂)) = 0 := by
        have hL_eq : ((d * g * r₁' : ℕ) : ZMod c₂) * (M : ZMod c₂) = ((L * k₁_eff : ℕ) : ZMod c₂) := by
          dsimp only [L, M]; push_cast; ring
        calc _ = (((d * g * r₁' : ℕ) : ZMod c₂) * (M : ZMod c₂)) * (u2 : ZMod c₂) * (a : ZMod c₂) +
              ((d * g * r₁' : ℕ) : ZMod c₂) * (j₁ : ZMod c₂) := by push_cast; ring
          _ = (((L * k₁_eff : ℕ) : ZMod c₂) * (u2 : ZMod c₂)) * (a : ZMod c₂) + (-((a : ZMod c₂))) := by
              rw [hL_eq, h1]
          _ = 0 := by rw [hu2_inv, one_mul, add_neg_cancel]
      have hu : IsUnit ((d * g * r₁' : ℕ) : ZMod c₂) :=
        (ZMod.isUnit_iff_coprime _ c₂).mpr
          ((hc₂_cop_L.coprime_dvd_right (dvd_mul_right (d * g * r₁') r₂')).symm)
      exact eq_neg_of_add_eq_zero_left (hu.mul_right_eq_zero.mp h2)
    dsimp only [N_int]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, sub_zero, add_zero]
    rw [show (M : ZMod c₂) * ((a : ZMod c₂) * (u2 : ZMod c₂)) = ((M : ℤ) * (a * (u2 : ℤ)) : ZMod c₂) by push_cast; rfl,
      hM_u2, add_neg_cancel]
  have hdvd_M : (M : ℤ) ∣ N_int := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hu : IsUnit ((r₁' * k₂_eff : ℕ) : ZMod M) := (ZMod.isUnit_iff_coprime _ M).mpr hM_cop
    suffices hmul : ((r₁' * k₂_eff : ℕ) : ZMod M) * (N_int : ZMod M) = 0 from hu.mul_right_eq_zero.mp hmul
    have hstep1 : ((r₁' * k₂_eff : ℕ) : ZMod M) * (j₁ : ZMod M) =
        (c₂ : ZMod M) * (a : ZMod M) * (f' : ZMod M) + (c₂ : ZMod M) * (M₁_q : ZMod M) * (j₂ : ZMod M) := by
      have hZ : ((r₁' * k₂_eff : ℕ) : ℤ) * j₁ = (c₂ : ℤ) * a * f' + (c₂ : ℤ) * (M₁_q : ℤ) * j₂ := by
        dsimp only [k₂_eff, M₁_q]; push_cast; nlinarith only [hcross]
      exact_mod_cast congrArg (Int.cast (R := ZMod M)) hZ
    have hc₁_dvd_j₂ : (c₁ : ℤ) ∣ j₂ + ((r₁' * k₂_eff : ℕ) : ℤ) * a * (u1 : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h1 : ((d * g * r₂' : ℕ) : ZMod c₁) * (j₂ : ZMod c₁) = -((a : ZMod c₁)) := by
        have hbkZ := congrArg (Int.cast (R := ZMod c₁)) hbk₂
        have hc₁_dvd_k₂ : c₁ ∣ k₂ := ⟨k₂_eff, hk₂_eq_c₁⟩
        have hk₂_zero : (k₂ : ZMod c₁) = 0 := (ZMod.natCast_eq_zero_iff k₂ c₁).mpr hc₁_dvd_k₂
        simp only [Int.cast_mul, Int.cast_natCast, Int.cast_add, hk₂_zero, mul_zero] at hbkZ
        exact eq_neg_of_add_eq_zero_right hbkZ.symm
      have hu_dr₂ : IsUnit ((d * g * r₂' : ℕ) : ZMod c₁) :=
        (ZMod.isUnit_iff_coprime _ c₁).mpr
          ((hc₁_cop_L.coprime_dvd_right (show d * g * r₂' ∣ L from ⟨r₁', by dsimp only [L]; ring⟩)).symm)
      apply hu_dr₂.mul_right_eq_zero.mp
      have hL_eq : ((d * g * r₂' : ℕ) : ZMod c₁) * ((r₁' * k₂_eff : ℕ) : ZMod c₁) = ((L * k₂_eff : ℕ) : ZMod c₁) := by
        dsimp only [L]; push_cast; ring
      calc ((d * g * r₂' : ℕ) : ZMod c₁) * ((j₂ + ((r₁' * k₂_eff : ℕ) : ℤ) * a * (u1 : ℤ) : ℤ) : ZMod c₁)
          = ((d * g * r₂' : ℕ) : ZMod c₁) * (j₂ : ZMod c₁) +
            (((d * g * r₂' : ℕ) : ZMod c₁) * ((r₁' * k₂_eff : ℕ) : ZMod c₁)) * (u1 : ZMod c₁) * (a : ZMod c₁) := by
            push_cast; ring
        _ = -((a : ZMod c₁)) + (((L * k₂_eff : ℕ) : ZMod c₁) * (u1 : ZMod c₁)) * (a : ZMod c₁) := by
            rw [h1, hL_eq]
        _ = 0 := by rw [hu1_inv, one_mul, neg_add_cancel]
    have hM₁_zero : (M₁_q : ZMod M) * ((j₂ : ZMod M) + ((r₁' * k₂_eff : ℕ) : ZMod M) * (a : ZMod M) * (u1 : ZMod M)) = 0 := by
      obtain ⟨w, hw⟩ := hc₁_dvd_j₂
      have hZ : (M₁_q : ℤ) * (j₂ + ((r₁' * k₂_eff : ℕ) : ℤ) * a * (u1 : ℤ)) = (M : ℤ) * w := by
        rw [hw, hM_eq]; push_cast; ring
      have hZM := congrArg (Int.cast (R := ZMod M)) hZ
      simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, zero_mul] at hZM
      exact hZM
    dsimp only [N_int]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, add_zero]
    calc ((r₁' * k₂_eff : ℕ) : ZMod M) *
            ((j₁ : ZMod M) - (c₂ : ZMod M) * ((a : ZMod M) * (f' : ZMod M) * (uM : ZMod M)) +
             (c₂ : ZMod M) * (M₁_q : ZMod M) * ((a : ZMod M) * (u1 : ZMod M)))
        = ((r₁' * k₂_eff : ℕ) : ZMod M) * (j₁ : ZMod M) -
          (c₂ : ZMod M) * (a : ZMod M) * (f' : ZMod M) * (((r₁' * k₂_eff : ℕ) : ZMod M) * (uM : ZMod M)) +
          (c₂ : ZMod M) * (M₁_q : ZMod M) * (((r₁' * k₂_eff : ℕ) : ZMod M) * (a : ZMod M) * (u1 : ZMod M)) := by ring
      _ = ((c₂ : ZMod M) * (a : ZMod M) * (f' : ZMod M) + (c₂ : ZMod M) * (M₁_q : ZMod M) * (j₂ : ZMod M)) -
          (c₂ : ZMod M) * (a : ZMod M) * (f' : ZMod M) * 1 +
          (c₂ : ZMod M) * (M₁_q : ZMod M) * (((r₁' * k₂_eff : ℕ) : ZMod M) * (a : ZMod M) * (u1 : ZMod M)) := by
          rw [hstep1, huM_inv]
      _ = (c₂ : ZMod M) * ((M₁_q : ZMod M) *
            ((j₂ : ZMod M) + ((r₁' * k₂_eff : ℕ) : ZMod M) * (a : ZMod M) * (u1 : ZMod M))) := by ring
      _ = 0 := by rw [hM₁_zero, mul_zero]
  have hc₂_cop_M : c₂.Coprime M := by
    dsimp only [M, k₁_eff]
    exact (hc₁_cop_c₂.symm.mul_right hc₂_cop_k₁').mul_right
      (hc₂_cop_L.coprime_dvd_right (dvd_mul_left r₂' (d * g * r₁')))
  have hdvd_prod : ((c₂ * M : ℕ) : ℤ) ∣ N_int := by
    push_cast
    exact hc₂_cop_M.isCoprime.mul_dvd hdvd_c₂ hdvd_M
  obtain ⟨K_int, hK_int⟩ := hdvd_prod
  have hreal_diff : (((b₀ : ℤ) * h : ℤ) : ℝ) / (L : ℝ) =
      (((a : ℝ) * (h : ℝ)) / ((k₁ : ℝ) * (L : ℝ)) +
       ((a * f' * h * (uM : ℤ) : ℤ) : ℝ) / (M : ℝ) +
       ((((-a) * h * (u1 : ℤ) : ℤ) : ℝ)) / (c₁ : ℝ) +
       ((((-a) * h * (u2 : ℤ) : ℤ) : ℝ)) / (c₂ : ℝ)) + ((K_int * h : ℤ) : ℝ) := by
    have hc₁R : (c₁ : ℝ) ≠ 0 := by positivity
    have hc₂R : (c₂ : ℝ) ≠ 0 := by positivity
    have hMR : (M : ℝ) ≠ 0 := by positivity
    have hM_eqR : (M : ℝ) = (c₁ : ℝ) * (M₁_q : ℝ) := by exact_mod_cast hM_eq
    have hK_real : (N_int : ℝ) = (c₂ : ℝ) * (M : ℝ) * (K_int : ℝ) := by exact_mod_cast hK_int
    have hN_def : (N_int : ℝ) = (j₁ : ℝ) - (c₂ : ℝ) * ((a : ℝ) * (f' : ℝ) * (uM : ℝ)) +
        (c₂ : ℝ) * (M₁_q : ℝ) * ((a : ℝ) * (u1 : ℝ)) + (M : ℝ) * ((a : ℝ) * (u2 : ℝ)) := by
      dsimp only [N_int]; push_cast; ring
    have h1 : (j₁ : ℝ) / ((c₂ : ℝ) * (M : ℝ)) =
        ((a : ℝ) * (f' : ℝ) * (uM : ℝ)) / (M : ℝ) - ((a : ℝ) * (u1 : ℝ)) / (c₁ : ℝ) -
        ((a : ℝ) * (u2 : ℝ)) / (c₂ : ℝ) + (K_int : ℝ) := by
      have hbal : (j₁ : ℝ) = (c₂ : ℝ) * ((a : ℝ) * (f' : ℝ) * (uM : ℝ)) -
          (c₂ : ℝ) * (M₁_q : ℝ) * ((a : ℝ) * (u1 : ℝ)) - (M : ℝ) * ((a : ℝ) * (u2 : ℝ)) +
          (c₂ : ℝ) * (M : ℝ) * (K_int : ℝ) := by linarith only [hK_real, hN_def]
      field_simp [hc₁R, hc₂R, hMR]
      rw [hbal, hM_eqR]; ring
    have h2 : (((b₀ : ℤ) * h : ℤ) : ℝ) / (L : ℝ) =
        (h : ℝ) * (((a : ℝ) / ((k₁ : ℝ) * (L : ℝ))) + (j₁ : ℝ) / ((c₂ : ℝ) * (M : ℝ))) := by
      push_cast
      have hrew : (b₀ : ℝ) * (h : ℝ) / (L : ℝ) = (h : ℝ) * ((b₀ : ℝ) / (L : ℝ)) := by ring
      rw [hrew]; congr 1; linarith only [hdiv_L]
    rw [h2, h1]; push_cast; ring
  rw [hreal_diff, crossCuspExp_add_int]

end
end Bfi47
