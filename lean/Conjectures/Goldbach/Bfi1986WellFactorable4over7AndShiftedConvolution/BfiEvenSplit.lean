import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiDefs

/-!
Layer 1B (`BfiEvenSplit`): Unconditional reduction of the frozen Part-1 well-factorable sum
`wfSum a x Q w` (`1 ≤ Q ≤ x^(4/7 - ε)`, signed `a ≠ 0`) to odd-modulus `2`-adic slices
`D₀ < 2^v * d' ≤ Q` with `v < V₀`, using:
- `uncond_bv_wellFactorable` on `q ≤ D₀ = x^(1/2) / (log x)^(2A + 12)`,
- trivial `2`-adic tail clearance for `v ≥ V₀` (`2^V₀ ≥ 48 (log x)^(A + 3)`),
- exact character expansion mod `2^v` + unconditional `uncond_sw_vonMangoldt_char` for the
  `χ ≠ 1` correction term!
ZERO GRH is used anywhere.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter OAI.LargePrimeGaps
open scoped BigOperators Classical

noncomputable section

/-- Cardinality of `DirichletCharacter ℂ q` equals `Nat.totient q` for `[NeZero q]`. -/
theorem card_dirichletCharacter_eq_totient (q : ℕ) [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = Nat.totient q := by
  have h := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := q)
    (a := (1 : ZMod q)) isUnit_one (b := (1 : ZMod q))
  have hinv : (1 : ZMod q)⁻¹ = 1 := by
    have := ZMod.mul_inv_of_unit (1 : ZMod q) isUnit_one
    simpa using this
  simp only [hinv, map_one, mul_one, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact_mod_cast h

/-- Unique 2-adic splitting: every `d ≥ 1` equals `2 ^ v * d'` with `1 ≤ d'` and `Odd d'`. -/
theorem nat_eq_two_pow_mul_odd {d : ℕ} (hd : 1 ≤ d) :
    let v := d.factorization 2
    let d' := d / 2 ^ v
    d = 2 ^ v * d' ∧ 1 ≤ d' ∧ Odd d' := by
  intro v d'
  have hd0 : d ≠ 0 := by omega
  have hdvd : 2 ^ v ∣ d := Nat.ordProj_dvd d 2
  have heq : 2 ^ v * d' = d := Nat.mul_div_cancel' hdvd
  have hd'pos : 1 ≤ d' := by
    by_contra h0
    have hz : d' = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at heq
    exact hd0 heq.symm
  have hndvd : ¬ 2 ∣ d' := by
    intro h2
    have hpow : 2 ^ (v + 1) ∣ d := by
      rw [pow_succ, ← heq]
      exact Nat.mul_dvd_mul_left (2 ^ v) h2
    have hle : v + 1 ≤ d.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hd0).mp hpow
    omega
  have hodd : Odd d' := Nat.not_even_iff_odd.mp (fun hev => hndvd (even_iff_two_dvd.mp hev))
  exact ⟨heq.symm, hd'pos, hodd⟩

/-- Elementary bound on `# {n ∈ Icc 1 X : (d : ℤ) ∣ (n : ℤ) - a}`. -/
theorem card_filter_int_dvd_sub_le (X d : ℕ) (a : ℤ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 X).filter (fun n : ℕ => ((d : ℤ) ∣ ((n : ℤ) - a)))).card ≤ X / d + 1 := by
  let S := (Finset.Icc 1 X).filter (fun n : ℕ => ((d : ℤ) ∣ ((n : ℤ) - a)))
  have hinj : Set.InjOn (fun n : ℕ => n / d) ↑S := by
    intro n₁ hn₁ n₂ hn₂ hdiv
    have h1 := (int_dvd_sub_iff_mod_eq hd a n₁).mp (Finset.mem_filter.mp hn₁).2
    have h2 := (int_dvd_sub_iff_mod_eq hd a n₂).mp (Finset.mem_filter.mp hn₂).2
    dsimp only at hdiv
    calc n₁ = d * (n₁ / d) + n₁ % d := (Nat.div_add_mod n₁ d).symm
      _ = d * (n₂ / d) + n₂ % d := by rw [hdiv, h1, h2]
      _ = n₂ := Nat.div_add_mod n₂ d
  have hsub : S.image (fun n => n / d) ⊆ Finset.range (X / d + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2))
  calc S.card = (S.image (fun n => n / d)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (X / d + 1)).card := Finset.card_le_card hsub
    _ = X / d + 1 := Finset.card_range _

/-- Trivial upper bound on `|centered_vonMangoldt|` for `1 ≤ d ≤ X`, `2 ≤ X`. -/
theorem abs_centered_vonMangoldt_le_div_totient (a : ℤ) {X d : ℕ} (hX : 2 ≤ X) (hd1 : 1 ≤ d) (hdX : d ≤ X) :
    |(∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((d : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
     (1 / (Nat.totient d : ℝ)) * (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n d), Λ n)| ≤
      3 * (X : ℝ) * Real.log (X : ℝ) / (Nat.totient d : ℝ) := by
  have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hphi_pos : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd1
  have hphi_le : (Nat.totient d : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
  have hterm_le : ∀ n ∈ Finset.Icc 1 X, Λ n ≤ Real.log (X : ℝ) := fun n hn =>
    vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
      (by exact_mod_cast (Finset.mem_Icc.mp hn).2))
  have h1_nn : 0 ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((d : ℤ) ∣ ((n : ℤ) - a))), Λ n :=
    Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
  have h1_le : ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((d : ℤ) ∣ ((n : ℤ) - a))), Λ n ≤
      2 * (X : ℝ) * Real.log (X : ℝ) / (Nat.totient d : ℝ) := by
    have hcard := card_filter_int_dvd_sub_le X d a hd1
    have hdiv_le : ((X / d + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) / (d : ℝ) := by
      have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
      have h1R : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := Nat.cast_div_le
      have h2R : (1 : ℝ) ≤ (X : ℝ) / (d : ℝ) := (le_div_iff₀ hdpos).mpr (by rw [one_mul]; exact_mod_cast hdX)
      have h2x : 2 * (X : ℝ) / (d : ℝ) = (X : ℝ) / (d : ℝ) + (X : ℝ) / (d : ℝ) := by ring
      push_cast; linarith
    calc ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((d : ℤ) ∣ ((n : ℤ) - a))), Λ n
        ≤ ∑ _n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((d : ℤ) ∣ ((n : ℤ) - a))), Real.log (X : ℝ) :=
          Finset.sum_le_sum fun n hn => hterm_le n (Finset.mem_filter.mp hn).1
      _ = (((Finset.Icc 1 X).filter (fun n : ℕ => ((d : ℤ) ∣ ((n : ℤ) - a)))).card : ℝ) * Real.log (X : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((X / d + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog_nn
      _ ≤ (2 * (X : ℝ) / (d : ℝ)) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hdiv_le hlog_nn
      _ = 2 * (X : ℝ) * Real.log (X : ℝ) / (d : ℝ) := by ring
      _ ≤ 2 * (X : ℝ) * Real.log (X : ℝ) / (Nat.totient d : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hphi_pos hphi_le
  have h2_nn : 0 ≤ (1 / (Nat.totient d : ℝ)) *
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n d), Λ n :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg)
  have h2_le : (1 / (Nat.totient d : ℝ)) *
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n d), Λ n ≤
      (X : ℝ) * Real.log (X : ℝ) / (Nat.totient d : ℝ) := by
    have hfull : ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n d), Λ n ≤
        (X : ℝ) * Real.log (X : ℝ) := by
      calc ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n d), Λ n
          ≤ ∑ n ∈ Finset.Icc 1 X, Λ n :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => vonMangoldt_nonneg
        _ ≤ ∑ _n ∈ Finset.Icc 1 X, Real.log (X : ℝ) := Finset.sum_le_sum hterm_le
        _ = (X : ℝ) * Real.log (X : ℝ) := by simp [Nat.card_Icc]
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hfull hphi_pos.le
  have h3x : 3 * (X : ℝ) * Real.log (X : ℝ) / (Nat.totient d : ℝ) =
      2 * (X : ℝ) * Real.log (X : ℝ) / (Nat.totient d : ℝ) +
      (X : ℝ) * Real.log (X : ℝ) / (Nat.totient d : ℝ) := by ring
  rw [abs_le]
  constructor <;> linarith

private lemma sum_inv_two_pow_tail {V₀ M : ℕ} (hV : 1 ≤ V₀) :
    ∑ v ∈ Finset.Icc V₀ M, (1 : ℝ) / (2 : ℝ) ^ (v - 1) ≤ 4 / (2 : ℝ) ^ V₀ := by
  by_cases hle : M < V₀
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  have hshift : ∑ v ∈ Finset.Icc V₀ M, (1 : ℝ) / (2 : ℝ) ^ (v - 1) =
      (2 / (2 : ℝ) ^ V₀) * ∑ k ∈ Finset.range (M - V₀ + 1), ((1 / 2 : ℝ)) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun v _ => v - V₀) ?_ ?_ ?_ ?_
    · intro v hv; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hv; omega)
    · intro v₁ hv₁ v₂ hv₂ h; have := Finset.mem_Icc.mp hv₁; have := Finset.mem_Icc.mp hv₂; omega
    · intro k hk; exact ⟨V₀ + k, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩
    · intro v hv
      have hv1 : V₀ ≤ v := (Finset.mem_Icc.mp hv).1
      have hpow : (2 : ℝ) ^ (v - 1) * 2 = (2 : ℝ) ^ V₀ * (2 : ℝ) ^ (v - V₀) := by
        rw [← pow_succ, ← pow_add]
        congr 1; omega
      rw [one_div_pow]
      field_simp [show (2 : ℝ) ^ (v - 1) ≠ 0 by positivity, show (2 : ℝ) ^ V₀ ≠ 0 by positivity,
        show (2 : ℝ) ^ (v - V₀) ≠ 0 by positivity]
      linarith
  rw [hshift]
  have hgeom : ∑ k ∈ Finset.range (M - V₀ + 1), ((1 / 2 : ℝ)) ^ k ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : 0 ≤ ((1 / 2 : ℝ)) ^ (M - V₀ + 1) := by positivity
    have halg : (((1 / 2 : ℝ)) ^ (M - V₀ + 1) - 1) / ((1 / 2 : ℝ) - 1) =
        2 - 2 * ((1 / 2 : ℝ)) ^ (M - V₀ + 1) := by ring
    linarith
  calc (2 / (2 : ℝ) ^ V₀) * ∑ k ∈ Finset.range (M - V₀ + 1), ((1 / 2 : ℝ)) ^ k
      ≤ (2 / (2 : ℝ) ^ V₀) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 4 / (2 : ℝ) ^ V₀ := by ring

/-- Trivial clearance of the large-2-adic-valuation tail `v ≥ V₀` whenever
`48 * (log x)^(A + 3) ≤ 2^V₀`. -/
theorem large_two_val_tail_bound {a : ℤ} {x Q A : ℝ} {V₀ : ℕ} {w : ℕ → ℝ}
    (hx : Real.exp 2 ≤ x) (hQ1 : 1 ≤ Q) (hQx : Q ≤ x) (hA : 0 < A) (hV1 : 1 ≤ V₀)
    (hVlarge : 48 * (Real.log x) ^ (A + 3) ≤ (2 : ℝ) ^ V₀)
    (hw1 : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊, |w q| ≤ 1) :
    |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs ∧ V₀ ≤ q.factorization 2),
      w q *
        ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
         (1 / (Nat.totient q : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n))| ≤
      x / (Real.log x) ^ A := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hlogx_ge2 : 2 ≤ Real.log x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hX2 : 2 ≤ ⌊x⌋₊ := by
    have : (2 : ℝ) ≤ x := by linarith [Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)]
    exact Nat.le_floor this
  have hQfl_le : ⌊Q⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hQx
  let S := (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs ∧ V₀ ≤ q.factorization 2)
  let term : ℕ → ℝ := fun q => w q *
    ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
     (1 / (Nat.totient q : ℝ)) *
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n))
  have hstep1 : |∑ q ∈ S, term q| ≤
      3 * x * Real.log x * ∑ q ∈ S, (1 : ℝ) / (Nat.totient q : ℝ) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    have hqI := (Finset.mem_filter.mp hq).1
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
    have hqX : q ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hqI).2.trans hQfl_le
    dsimp only [term]; rw [abs_mul]
    have htriv := abs_centered_vonMangoldt_le_div_totient a hX2 hq1 hqX
    have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
    have hlog_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)) hfl_le
    have hnum : 3 * (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) ≤ 3 * x * Real.log x := by
      have hlogfl_nn : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ ⌊x⌋₊ by omega))
      nlinarith [mul_le_mul hfl_le hlog_le hlogfl_nn hx0.le]
    calc |w q| * _ ≤ 1 * (3 * (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) / (Nat.totient q : ℝ)) :=
          mul_le_mul (hw1 q hqI) htriv (abs_nonneg _) zero_le_one
      _ ≤ 3 * x * Real.log x / (Nat.totient q : ℝ) := by
          rw [one_mul]; exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
      _ = 3 * x * Real.log x * ((1 : ℝ) / (Nat.totient q : ℝ)) := by ring
  let f : ℕ → ℕ × ℕ := fun q => (q.factorization 2, q / 2 ^ (q.factorization 2))
  have hinj : Set.InjOn f ↑S := by
    intro q₁ hq₁ q₂ hq₂ hfeq
    have h1 := (nat_eq_two_pow_mul_odd (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₁).1).1).1
    have h2 := (nat_eq_two_pow_mul_odd (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₂).1).1).1
    have hv := congrArg Prod.fst hfeq
    have hd := congrArg Prod.snd hfeq
    dsimp only [f] at hv hd
    rw [h1, h2, hd, hv]
  have hsub : S.image f ⊆ Finset.Icc V₀ ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊ := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    have hqI := (Finset.mem_filter.mp hq).1
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
    have hqX : q ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hqI).2.trans hQfl_le
    have hv_ge : V₀ ≤ q.factorization 2 := (Finset.mem_filter.mp hq).2.2
    have hsp := nat_eq_two_pow_mul_odd hq1
    have hv_le : q.factorization 2 ≤ ⌊x⌋₊ := by
      have hpow : 2 ^ (q.factorization 2) ≤ q := by have := hsp.1; have := hsp.2.1; nlinarith
      have hlt : q.factorization 2 < 2 ^ (q.factorization 2) := Nat.lt_two_pow_self
      omega
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hv_ge, hv_le⟩,
      Finset.mem_Icc.mpr ⟨hsp.2.1, (Nat.div_le_self _ _).trans hqX⟩⟩
  have hterm_eq : ∀ q ∈ S, (1 : ℝ) / (Nat.totient q : ℝ) =
      (1 / (2 : ℝ) ^ ((f q).1 - 1)) * (1 / (Nat.totient (f q).2 : ℝ)) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hv_ge : V₀ ≤ q.factorization 2 := (Finset.mem_filter.mp hq).2.2
    obtain ⟨heq, _, hodd⟩ := nat_eq_two_pow_mul_odd hq1
    have hcop : Nat.Coprime (2 ^ (q.factorization 2)) (q / 2 ^ (q.factorization 2)) :=
      Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun h2 => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)))
    have hphi : Nat.totient q = 2 ^ (q.factorization 2 - 1) * Nat.totient (q / 2 ^ (q.factorization 2)) := by
      conv_lhs => rw [heq]
      rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp
    rw [hphi]; push_cast; dsimp only [f]; ring
  have hphi_tail : ∑ q ∈ S, (1 : ℝ) / (Nat.totient q : ℝ) ≤ (4 / (2 : ℝ) ^ V₀) * (4 * (Real.log x) ^ 2) := by
    calc ∑ q ∈ S, (1 : ℝ) / (Nat.totient q : ℝ)
        = ∑ q ∈ S, (1 / (2 : ℝ) ^ ((f q).1 - 1)) * (1 / (Nat.totient (f q).2 : ℝ)) :=
          Finset.sum_congr rfl hterm_eq
      _ = ∑ p ∈ S.image f, (1 / (2 : ℝ) ^ (p.1 - 1)) * (1 / (Nat.totient p.2 : ℝ)) := by
          rw [Finset.sum_image (fun d₁ hd₁ d₂ hd₂ h => hinj hd₁ hd₂ h)]
      _ ≤ ∑ p ∈ Finset.Icc V₀ ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊,
            (1 / (2 : ℝ) ^ (p.1 - 1)) * (1 / (Nat.totient p.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (∑ v ∈ Finset.Icc V₀ ⌊x⌋₊, (1 : ℝ) / (2 : ℝ) ^ (v - 1)) *
            (∑ d' ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / (Nat.totient d' : ℝ)) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ (4 / (2 : ℝ) ^ V₀) * (4 * (Real.log x) ^ 2) := by
          apply mul_le_mul (sum_inv_two_pow_tail hV1)
          · calc ∑ d' ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / (Nat.totient d' : ℝ)
                ≤ (1 + Real.log (⌊x⌋₊ : ℝ)) ^ 2 := sum_inv_totient_le (by omega)
              _ ≤ (2 * Real.log x) ^ 2 := by
                  have hlogfl : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
                    Real.log_le_log (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)) (Nat.floor_le hx0.le)
                  have hnn : 0 ≤ 1 + Real.log (⌊x⌋₊ : ℝ) := by
                    have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ ⌊x⌋₊ by omega) : (1 : ℝ) ≤ ⌊x⌋₊); linarith
                  exact pow_le_pow_left₀ hnn (by linarith) 2
              _ = 4 * (Real.log x) ^ 2 := by ring
          · exact Finset.sum_nonneg fun _ _ => by positivity
          · positivity
  have hpowA_pos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hlogx_pos A
  have h2V_pos : (0 : ℝ) < (2 : ℝ) ^ V₀ := by positivity
  have hlog_split : (Real.log x) ^ (A + 3) = (Real.log x) ^ A * (Real.log x) ^ 3 := by
    rw [Real.rpow_add hlogx_pos]; congr 1; exact_mod_cast Real.rpow_natCast (Real.log x) 3
  rw [hlog_split] at hVlarge
  refine hstep1.trans ?_
  calc 3 * x * Real.log x * ∑ q ∈ S, (1 : ℝ) / (Nat.totient q : ℝ)
      ≤ 3 * x * Real.log x * ((4 / (2 : ℝ) ^ V₀) * (4 * (Real.log x) ^ 2)) :=
        mul_le_mul_of_nonneg_left hphi_tail (by positivity)
    _ = (48 * x * (Real.log x) ^ 3) / (2 : ℝ) ^ V₀ := by ring
    _ ≤ x / (Real.log x) ^ A := by
        rw [div_le_div_iff₀ h2V_pos hpowA_pos]
        calc 48 * x * (Real.log x) ^ 3 * (Real.log x) ^ A
            = x * (48 * ((Real.log x) ^ A * (Real.log x) ^ 3)) := by ring
          _ ≤ x * (2 : ℝ) ^ V₀ := mul_le_mul_of_nonneg_left hVlarge hx0.le

/-- Dirichlet character expansion of the signed congruence indicator `(2^v : ℤ) ∣ (n : ℤ) - a`
when `Nat.Coprime (2^v) a.natAbs`. -/
theorem indicator_int_dvd_sub_twoPow_eq_char_sum {v : ℕ} {a : ℤ}
    (ha : Nat.Coprime (2 ^ v) a.natAbs) (n : ℕ) :
    ((if ((2 ^ v : ℕ) : ℤ) ∣ ((n : ℤ) - a) then (1 : ℝ) else 0) : ℂ) =
      ((Nat.totient (2 ^ v) : ℂ))⁻¹ *
        ∑ χ : DirichletCharacter ℂ (2 ^ v),
          χ ((a : ZMod (2 ^ v))⁻¹) * χ (n : ZMod (2 ^ v)) := by
  have h2v1 : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by decide)
  have : NeZero (2 ^ v) := ⟨by omega⟩
  have haUnit : IsUnit (a : ZMod (2 ^ v)) := (isUnit_intCast_zmod_iff h2v1).mpr ha
  have h1 := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := 2 ^ v)
    (a := (a : ZMod (2 ^ v))) haUnit (b := (n : ZMod (2 ^ v)))
  have hphi_ne : (Nat.totient (2 ^ v) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr h2v1).ne'
  rw [h1]
  have hiff : (a : ZMod (2 ^ v)) = (n : ZMod (2 ^ v)) ↔ ((2 ^ v : ℕ) : ℤ) ∣ ((n : ℤ) - a) :=
    eq_comm.trans int_dvd_sub_iff_zmod_eq.symm
  simp only [hiff]
  split_ifs with h
  · simp [hphi_ne]
  · simp

/-- Exact algebraic 2-adic character identity for `q = 2^v * d'` (`Odd d'`, `Nat.Coprime q a.natAbs`):
the principal character `χ = 1` matches the coprime main term IDENTICALLY, while the `χ ≠ 1`
coprime correction is explicitly isolated for unconditional Siegel–Walfisz clearance. -/
theorem twoPow_split_char_identity {v X d' : ℕ} {a : ℤ}
    (hd'1 : 1 ≤ d') (hodd : Odd d') (hcop : Nat.Coprime (2 ^ v * d') a.natAbs) :
    (((∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (((2 ^ v * d' : ℕ) : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
      (1 / (Nat.totient (2 ^ v * d') : ℝ)) *
        (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n (2 ^ v * d')), Λ n) : ℝ) : ℂ) =
    ((Nat.totient (2 ^ v) : ℂ))⁻¹ *
      ∑ χ : DirichletCharacter ℂ (2 ^ v),
        χ ((a : ZMod (2 ^ v))⁻¹) *
          centeredErrZ a X d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)) +
    ((Nat.totient (2 ^ v * d') : ℂ))⁻¹ *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (2 ^ v))).filter (· ≠ 1),
        χ ((a : ZMod (2 ^ v))⁻¹) *
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n d'),
            χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) := by
  have h2v1 : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by decide)
  have : NeZero (2 ^ v) := ⟨by omega⟩
  have hcop_2_d' : Nat.Coprime (2 ^ v) d' :=
    Nat.Coprime.pow_left v (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h2 => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)))
  have hcop_2_a : Nat.Coprime (2 ^ v) a.natAbs := (Nat.coprime_mul_iff_left.mp hcop).1
  have hphi_mul : Nat.totient (2 ^ v * d') = Nat.totient (2 ^ v) * Nat.totient d' :=
    Nat.totient_mul hcop_2_d'
  have hphi2_ne : (Nat.totient (2 ^ v) : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr h2v1).ne'
  have hphid_ne : (Nat.totient d' : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd'1).ne'
  -- Step 1: CRT on `(2^v * d' : ℤ) ∣ (n : ℤ) - a`
  have hcrt : ∀ n : ℕ,
      (((2 ^ v * d' : ℕ) : ℤ) ∣ ((n : ℤ) - a)) ↔
      (((2 ^ v : ℕ) : ℤ) ∣ ((n : ℤ) - a)) ∧ ((d' : ℤ) ∣ ((n : ℤ) - a)) := by
    intro n
    constructor
    · intro h
      have hcast : ((2 ^ v * d' : ℕ) : ℤ) = ((2 ^ v : ℕ) : ℤ) * (d' : ℤ) := by push_cast; rfl
      rw [hcast] at h
      exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩
    · rintro ⟨h1, h2⟩
      have hcast : ((2 ^ v * d' : ℕ) : ℤ) = ((2 ^ v : ℕ) : ℤ) * (d' : ℤ) := by push_cast; rfl
      rw [hcast]
      exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_2_d')).mul_dvd h1 h2
  have hsum1 :
      ((∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (((2 ^ v * d' : ℕ) : ℤ) ∣ ((n : ℤ) - a))), Λ n : ℝ) : ℂ) =
      ((Nat.totient (2 ^ v) : ℂ))⁻¹ *
        ∑ χ : DirichletCharacter ℂ (2 ^ v),
          χ ((a : ZMod (2 ^ v))⁻¹) *
            ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a))),
              χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) := by
    have hf1 : (Finset.Icc 1 X).filter (fun n : ℕ => (((2 ^ v * d' : ℕ) : ℤ) ∣ ((n : ℤ) - a))) =
        ((Finset.Icc 1 X).filter (fun n : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a)))).filter
          (fun n : ℕ => ((2 ^ v : ℕ) : ℤ) ∣ ((n : ℤ) - a)) := by
      ext n; simp only [Finset.mem_filter, hcrt]; tauto
    rw [hf1, Complex.ofReal_sum, Finset.sum_filter]
    have hpt : ∀ n : ℕ,
        (if ((2 ^ v : ℕ) : ℤ) ∣ ((n : ℤ) - a) then (Λ n : ℂ) else 0) =
        ((Nat.totient (2 ^ v) : ℂ))⁻¹ *
          ∑ χ : DirichletCharacter ℂ (2 ^ v),
            χ ((a : ZMod (2 ^ v))⁻¹) * (χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)) := by
      intro n
      have hmul : (if ((2 ^ v : ℕ) : ℤ) ∣ ((n : ℤ) - a) then (Λ n : ℂ) else 0) =
          ((if ((2 ^ v : ℕ) : ℤ) ∣ ((n : ℤ) - a) then (1 : ℝ) else 0) : ℂ) * (Λ n : ℂ) := by
        split_ifs <;> simp
      rw [hmul, indicator_int_dvd_sub_twoPow_eq_char_sum hcop_2_a n, mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun χ _ => by ring
    simp_rw [hpt, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => by rw [← Finset.mul_sum]
  -- Step 2: Principal character `χ = 1` matches the coprime main term identically!
  have hsum2 :
      ((∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n (2 ^ v * d')), Λ n : ℝ) : ℂ) =
      (1 : DirichletCharacter ℂ (2 ^ v)) ((a : ZMod (2 ^ v))⁻¹) *
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n d'),
          (1 : DirichletCharacter ℂ (2 ^ v)) (n : ZMod (2 ^ v)) * (Λ n : ℂ) := by
    have haUnit : IsUnit (a : ZMod (2 ^ v)) := (isUnit_intCast_zmod_iff h2v1).mpr hcop_2_a
    have h1a : (1 : DirichletCharacter ℂ (2 ^ v)) ((a : ZMod (2 ^ v))⁻¹) = 1 :=
      MulChar.one_apply (isUnit_iff_exists_inv.mpr ⟨(a : ZMod (2 ^ v)),
        by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ haUnit⟩)
    rw [h1a, one_mul]
    have hf2 : (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n (2 ^ v * d')) =
        ((Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n d')).filter
          (fun n : ℕ => Nat.Coprime n (2 ^ v)) := by
      ext n; simp only [Finset.mem_filter, Nat.coprime_mul_iff_right]; tauto
    rw [hf2, Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hcn : Nat.Coprime n (2 ^ v)
    · rw [ite_eq_left hcn, MulChar.one_apply ((ZMod.isUnit_iff_coprime n (2 ^ v)).mpr hcn), one_mul]
    · rw [ite_eq_right hcn, MulChar.map_nonunit _ (fun hu => hcn ((ZMod.isUnit_iff_coprime n (2 ^ v)).mp hu)), zero_mul]
  -- Step 3: Split `∑ χ` into `χ = 1` and `χ ≠ 1` and simplify!
  have hsplit_cop :
      ∑ χ : DirichletCharacter ℂ (2 ^ v),
        χ ((a : ZMod (2 ^ v))⁻¹) *
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n d'),
            χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) =
      ((∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n (2 ^ v * d')), Λ n : ℝ) : ℂ) +
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (2 ^ v))).filter (· ≠ 1),
        χ ((a : ZMod (2 ^ v))⁻¹) *
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n d'),
            χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) := by
    rw [hsum2]
    have h := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (DirichletCharacter ℂ (2 ^ v)))
      (fun χ => χ = 1) (fun χ => χ ((a : ZMod (2 ^ v))⁻¹) *
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n d'),
          χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))).symm
    have heq1 : (Finset.univ : Finset (DirichletCharacter ℂ (2 ^ v))).filter (fun χ => χ = 1) = {1} := by
      ext χ; simp
    rw [heq1, Finset.sum_singleton] at h
    exact h
  rw [Complex.ofReal_sub, Complex.ofReal_mul, hsum1]
  unfold centeredErrZ
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_div_assoc]
  rw [← Finset.sum_div, hsplit_cop, hphi_mul]
  push_cast
  field_simp [hphi2_ne, hphid_ne]
  ring

/-- Unconditional clearance of the `χ ≠ 1` mod `2^v` correction term summed over all `v < V₀`
and odd `d' ≤ Q / 2^v` using `uncond_sw_vonMangoldt_char`! -/
theorem uncond_twoPow_nonprincipal_corr_bound (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x Q : ℝ) (V₀ : ℕ) (w : ℕ → ℝ),
      Real.exp 2 ≤ x → 1 ≤ Q → Q ≤ x →
      ((2 ^ V₀ : ℕ) : ℝ) ≤ 96 * (Real.log x) ^ (A + 5) →
      (V₀ : ℝ) ≤ (Real.log x) ^ 2 →
      (∀ q ∈ Finset.Icc 1 ⌊Q⌋₊, |w q| ≤ 1) →
      ∀ (a : ℤ),
        ∑ v ∈ Finset.range V₀,
          ∑ d' ∈ (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
              (fun d' => Odd d' ∧ Nat.Coprime (2 ^ v * d') a.natAbs),
            ‖(w (2 ^ v * d') : ℂ) *
              (((Nat.totient (2 ^ v * d') : ℂ))⁻¹ *
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (2 ^ v))).filter (· ≠ 1),
                  χ ((a : ZMod (2 ^ v))⁻¹) *
                    ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n d'),
                      χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))‖ ≤
        C * x / (Real.log x) ^ (A + 4) := by
  obtain ⟨C_sw, hCsw, hSW⟩ := uncond_sw_vonMangoldt_char (A + 10) (A + 6) (by positivity) (by positivity)
  have hev : ∀ᶠ x : ℝ in atTop,
      96 * (Real.log x) ^ (A + 5) ≤ (Real.log x) ^ (A + 6) ∧
      (Real.log x) ^ (A + 14) / Real.log 2 ≤ x := by
    have h1 : ∀ᶠ x : ℝ in atTop, 96 ≤ Real.log x := by
      filter_upwards [eventually_ge_atTop (Real.exp 96)] with x hx
      rw [← Real.log_exp 96]; exact Real.log_le_log (Real.exp_pos 96) hx
    have h2 := eventually_log_rpow_le_rpow (A + 14) (by norm_num : (0 : ℝ) < 1 / 2)
    have h3 : ∀ᶠ x : ℝ in atTop, (1 / Real.log 2) ≤ x ^ ((1 : ℝ) / 2) := by
      have ht : Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / 2)) atTop atTop :=
        tendsto_rpow_atTop (by norm_num)
      exact (tendsto_atTop.mp ht) (1 / Real.log 2)
    filter_upwards [h1, h2, h3, eventually_ge_atTop (Real.exp 2)] with x hx96 hlp hx2 hxe
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith [Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)])
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
    refine ⟨?_, ?_⟩
    · calc 96 * (Real.log x) ^ (A + 5)
          ≤ Real.log x * (Real.log x) ^ (A + 5) := mul_le_mul_of_nonneg_right hx96 (by positivity)
        _ = (Real.log x) ^ (A + 6) := by
            conv_lhs => lhs; rw [← Real.rpow_one (Real.log x)]
            rw [← Real.rpow_add hlog_pos]; congr 1; ring
    · calc (Real.log x) ^ (A + 14) / Real.log 2
          = (1 / Real.log 2) * (Real.log x) ^ (A + 14) := by ring
        _ ≤ x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) := mul_le_mul hx2 hlp (by positivity) (by positivity)
        _ = x := by rw [← Real.rpow_add hx_pos]; norm_num
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  let T : ℝ := max X₀ (Real.exp 2)
  have hT_ge : Real.exp 2 ≤ T := le_max_right _ _
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith [Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)])
  let C_big : ℝ := 4 * (C_sw + 1)
  let C_sm : ℝ := 4 * (Real.log T) ^ (A + 10)
  have hCsm_nn : 0 ≤ C_sm := by dsimp only [C_sm]; positivity
  refine ⟨C_big + C_sm + 1, by positivity, ?_⟩
  intro x Q V₀ w hx hQ1 hQx hV₀_hi hV₀_le2 hw1 a
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hlogx_ge2 : 2 ≤ Real.log x := by rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have h2le : (2 : ℝ) ≤ x := by linarith [Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)]
  have hX2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor h2le
  have hlogfl_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)) (Nat.floor_le hxpos.le)
  have hsum_inv_phi : ∑ d' ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / (Nat.totient d' : ℝ) ≤ 4 * (Real.log x) ^ 2 := by
    calc ∑ d' ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / (Nat.totient d' : ℝ)
        ≤ (1 + Real.log (⌊x⌋₊ : ℝ)) ^ 2 := sum_inv_totient_le (by omega)
      _ ≤ (2 * Real.log x) ^ 2 := by
          have hnn : 0 ≤ 1 + Real.log (⌊x⌋₊ : ℝ) := by
            have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ ⌊x⌋₊ by omega) : (1 : ℝ) ≤ ⌊x⌋₊); linarith
          exact pow_le_pow_left₀ hnn (by linarith) 2
      _ = 4 * (Real.log x) ^ 2 := by ring
  -- Pointwise reduction of each `(v, d')` term to a uniform bound `B` on the inner character sum:
  have hinner_red : ∀ (B : ℝ), 0 ≤ B →
      (∀ v ∈ Finset.range V₀, ∀ d' ∈ Finset.Icc 1 ⌊x⌋₊,
        ∀ χ : DirichletCharacter ℂ (2 ^ v), χ ≠ 1 →
          ‖∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n d'),
            χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)‖ ≤ B) →
      ∑ v ∈ Finset.range V₀,
        ∑ d' ∈ (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
            (fun d' => Odd d' ∧ Nat.Coprime (2 ^ v * d') a.natAbs),
          ‖(w (2 ^ v * d') : ℂ) *
            (((Nat.totient (2 ^ v * d') : ℂ))⁻¹ *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (2 ^ v))).filter (· ≠ 1),
                χ ((a : ZMod (2 ^ v))⁻¹) *
                  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n d'),
                    χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))‖ ≤
        4 * (Real.log x) ^ 4 * B := by
    intro B hB hBnd
    let innerTerm : ℕ → ℕ → ℝ := fun v d' =>
      ‖(w (2 ^ v * d') : ℂ) *
        (((Nat.totient (2 ^ v * d') : ℂ))⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (2 ^ v))).filter (· ≠ 1),
            χ ((a : ZMod (2 ^ v))⁻¹) *
              ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n d'),
                χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))‖
    have hv_bnd : ∀ v ∈ Finset.range V₀,
        ∑ d' ∈ (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
            (fun d' => Odd d' ∧ Nat.Coprime (2 ^ v * d') a.natAbs),
          innerTerm v d' ≤ 4 * (Real.log x) ^ 2 * B := by
      intro v hv
      have h2v1 : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by decide)
      have : NeZero (2 ^ v) := ⟨by omega⟩
      have hsub : (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
            (fun d' => Odd d' ∧ Nat.Coprime (2 ^ v * d') a.natAbs) ⊆ Finset.Icc 1 ⌊x⌋₊ := by
        intro d' hd'
        have hdI := (Finset.mem_filter.mp hd').1
        have hdiv : Q / ((2 ^ v : ℕ) : ℝ) ≤ x :=
          (div_le_self (by linarith) (by exact_mod_cast h2v1)).trans hQx
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hdI).1, (Finset.mem_Icc.mp hdI).2.trans (Nat.floor_mono hdiv)⟩
      have hterm : ∀ d' ∈ (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
            (fun d' => Odd d' ∧ Nat.Coprime (2 ^ v * d') a.natAbs),
          innerTerm v d' ≤ ((1 : ℝ) / (Nat.totient d' : ℝ)) * B := by
        intro d' hd'
        dsimp only [innerTerm]
        have hdI := (Finset.mem_filter.mp hd').1
        have hodd := (Finset.mem_filter.mp hd').2.1
        have hd1 : 1 ≤ d' := (Finset.mem_Icc.mp hdI).1
        have hd_x : d' ∈ Finset.Icc 1 ⌊x⌋₊ := hsub hd'
        have hq_mem : 2 ^ v * d' ∈ Finset.Icc 1 ⌊Q⌋₊ := by
          refine Finset.mem_Icc.mpr ⟨Nat.mul_pos h2v1 hd1, Nat.le_floor ?_⟩
          have hd_le : (d' : ℝ) ≤ Q / ((2 ^ v : ℕ) : ℝ) :=
            (by exact_mod_cast (Finset.mem_Icc.mp hdI).2 : (d' : ℝ) ≤ (⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊ : ℝ)).trans
              (Nat.floor_le (by positivity))
          have hmul := (le_div_iff₀' (by positivity : (0 : ℝ) < ((2 ^ v : ℕ) : ℝ))).mp hd_le
          exact_mod_cast hmul
        have hcop_2_d' : Nat.Coprime (2 ^ v) d' :=
          Nat.Coprime.pow_left v (Nat.prime_two.coprime_iff_not_dvd.mpr
            (fun h2 => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)))
        have hphi_mul : Nat.totient (2 ^ v * d') = Nat.totient (2 ^ v) * Nat.totient d' :=
          Nat.totient_mul hcop_2_d'
        have hcard_chi : ((Finset.univ : Finset (DirichletCharacter ℂ (2 ^ v))).filter (· ≠ 1)).card ≤
            Nat.totient (2 ^ v) := by
          calc _ ≤ (Finset.univ : Finset (DirichletCharacter ℂ (2 ^ v))).card := Finset.card_filter_le _ _
            _ = Fintype.card (DirichletCharacter ℂ (2 ^ v)) := rfl
            _ = Nat.totient (2 ^ v) := card_dirichletCharacter_eq_totient (2 ^ v)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_natCast]
        have hw_le : |w (2 ^ v * d')| ≤ 1 := hw1 _ hq_mem
        have hsum_chi :
            ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (2 ^ v))).filter (· ≠ 1),
              χ ((a : ZMod (2 ^ v))⁻¹) *
                ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n d'),
                  χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)‖ ≤ (Nat.totient (2 ^ v) : ℝ) * B := by
          calc _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (2 ^ v))).filter (· ≠ 1),
                ‖χ ((a : ZMod (2 ^ v))⁻¹) * _‖ := norm_sum_le _ _
            _ ≤ ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (2 ^ v))).filter (· ≠ 1), B := by
                refine Finset.sum_le_sum fun χ hχ => ?_
                rw [norm_mul]
                exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
                  (hBnd v hv d' hd_x χ (Finset.mem_filter.mp hχ).2)
            _ = (((Finset.univ : Finset (DirichletCharacter ℂ (2 ^ v))).filter (· ≠ 1)).card : ℝ) * B := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (Nat.totient (2 ^ v) : ℝ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_chi) hB
        have hphi2_pos : (0 : ℝ) < (Nat.totient (2 ^ v) : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h2v1)
        calc |w (2 ^ v * d')| * (((Nat.totient (2 ^ v * d') : ℝ))⁻¹ * _)
            ≤ 1 * (((Nat.totient (2 ^ v * d') : ℝ))⁻¹ * ((Nat.totient (2 ^ v) : ℝ) * B)) :=
              mul_le_mul hw_le (mul_le_mul_of_nonneg_left hsum_chi (by positivity)) (by positivity) zero_le_one
          _ = ((1 : ℝ) / (Nat.totient d' : ℝ)) * B := by
              rw [hphi_mul]; push_cast; field_simp [hphi2_pos.ne']
      calc _ ≤ ∑ d' ∈ (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
              (fun d' => Odd d' ∧ Nat.Coprime (2 ^ v * d') a.natAbs),
              ((1 : ℝ) / (Nat.totient d' : ℝ)) * B := Finset.sum_le_sum hterm
        _ ≤ ∑ d' ∈ Finset.Icc 1 ⌊x⌋₊, ((1 : ℝ) / (Nat.totient d' : ℝ)) * B :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (∑ d' ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / (Nat.totient d' : ℝ)) * B := (Finset.sum_mul _ _ _).symm
        _ ≤ (4 * (Real.log x) ^ 2) * B := mul_le_mul_of_nonneg_right hsum_inv_phi hB
    calc _ ≤ ∑ _v ∈ Finset.range V₀, (4 * (Real.log x) ^ 2 * B) := Finset.sum_le_sum hv_bnd
      _ = (V₀ : ℝ) * (4 * (Real.log x) ^ 2 * B) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (Real.log x) ^ 2 * (4 * (Real.log x) ^ 2 * B) := mul_le_mul_of_nonneg_right hV₀_le2 (by positivity)
      _ = 4 * (Real.log x) ^ 4 * B := by ring
  by_cases hbig : T ≤ x
  · obtain ⟨h96, hlog_dom⟩ := hX₀ x ((le_max_left _ _).trans hbig)
    let B : ℝ := (C_sw + 1) * x / (Real.log x) ^ (A + 8)
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have hBnd : ∀ v ∈ Finset.range V₀, ∀ d' ∈ Finset.Icc 1 ⌊x⌋₊,
        ∀ χ : DirichletCharacter ℂ (2 ^ v), χ ≠ 1 →
          ‖∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n d'),
            χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)‖ ≤ B := by
      intro v hv d' hd' χ hχ
      have h2v1 : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by decide)
      have hv_le : v ≤ V₀ := le_of_lt (Finset.mem_range.mp hv)
      have h2v_le : ((2 ^ v : ℕ) : ℝ) ≤ (Real.log x) ^ (A + 6) :=
        (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hv_le : ((2 ^ v : ℕ) : ℝ) ≤ ((2 ^ V₀ : ℕ) : ℝ)).trans
          (hV₀_hi.trans h96)
      have hfull := hSW x (2 ^ v) χ (by linarith [Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)]) h2v1 h2v_le
      have hdiff : ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n d'),
            χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) =
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)) -
          (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬Nat.Coprime n d'),
            χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)) := by
        have h := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊) (fun n : ℕ => Nat.Coprime n d')
          (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))
        linear_combination h
      have hnc : ‖∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬Nat.Coprime n d'),
            χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)‖ ≤ (Real.log x) ^ 2 / Real.log 2 := by
        have h1 : ‖∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬Nat.Coprime n d'),
              χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)‖ ≤
            ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬Nat.Coprime n d'), Λ n := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
          exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)
        have h2 := vonMangoldt_noncoprime_sum_le ⌊x⌋₊ (Finset.mem_Icc.mp hd').1
        rw [← Icc_one_eq_Ioc_zero] at h2
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hnl : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ Real.log x / Real.log 2 := by
          rw [le_div_iff₀ hlog2]
          have hpow : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ x :=
            (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ (⌊x⌋₊ : ℝ)).trans
              (Nat.floor_le hxpos.le)
          have h := Real.log_le_log (by positivity) hpow
          rwa [Real.log_pow] at h
        have hld : Real.log (d' : ℝ) ≤ Real.log x :=
          Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hd').1)
            ((by exact_mod_cast (Finset.mem_Icc.mp hd').2 : (d' : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hxpos.le))
        calc _ ≤ (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (d' : ℝ) := h1.trans h2
          _ ≤ (Real.log x / Real.log 2) * Real.log x :=
              mul_le_mul hnl hld (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hd').1)) (by positivity)
          _ = (Real.log x) ^ 2 / Real.log 2 := by ring
      have hfull_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) =
          primeCharacterError x χ := by
        unfold primeCharacterError primeCharacterPrefix
        rw [ite_eq_right hχ, sub_zero, Icc_one_eq_Ioc_zero]
      rw [hdiff]
      refine (norm_sub_le _ _).trans ?_
      rw [hfull_eq]
      have hsw_le : ‖primeCharacterError x χ‖ ≤ C_sw * x / (Real.log x) ^ (A + 8) := by
        refine hfull.trans ?_
        have hpow_le : (Real.log x) ^ (A + 8) ≤ (Real.log x) ^ (A + 10) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
      have hnc_le : (Real.log x) ^ 2 / Real.log 2 ≤ x / (Real.log x) ^ (A + 8) := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos (A + 8))]
        have hpow_add : (Real.log x) ^ 2 * (Real.log x) ^ (A + 8) ≤ (Real.log x) ^ (A + 14) := by
          rw [← Real.rpow_natCast (Real.log x) 2, ← Real.rpow_add hlogx_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
        calc (Real.log x) ^ 2 / Real.log 2 * (Real.log x) ^ (A + 8)
            = ((Real.log x) ^ 2 * (Real.log x) ^ (A + 8)) / Real.log 2 := by ring
          _ ≤ (Real.log x) ^ (A + 14) / Real.log 2 := div_le_div_of_nonneg_right hpow_add (Real.log_pos (by norm_num)).le
          _ ≤ x := hlog_dom
      calc ‖primeCharacterError x χ‖ +
            ‖∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ¬Nat.Coprime n d'),
              χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)‖
          ≤ C_sw * x / (Real.log x) ^ (A + 8) + x / (Real.log x) ^ (A + 8) := by
            exact add_le_add hsw_le (hnc.trans hnc_le)
        _ = B := by dsimp only [B]; ring
    have hres := hinner_red B hB hBnd
    have hpow4 : (Real.log x) ^ (A + 8) = (Real.log x) ^ (A + 4) * (Real.log x) ^ 4 := by
      conv_lhs => rw [show A + 8 = (A + 4) + 4 by ring]
      rw [Real.rpow_add hlogx_pos]; congr 1; exact_mod_cast Real.rpow_natCast (Real.log x) 4
    have hCbig_le : C_big ≤ C_big + C_sm + 1 := by linarith
    calc _ ≤ 4 * (Real.log x) ^ 4 * B := hres
      _ = C_big * x / (Real.log x) ^ (A + 4) := by
          dsimp only [B, C_big]; rw [hpow4]
          field_simp [hlogx_pos.ne', ne_of_gt (Real.rpow_pos_of_pos hlogx_pos (A + 4))]
      _ ≤ (C_big + C_sm + 1) * x / (Real.log x) ^ (A + 4) := by gcongr
  · push Not at hbig
    let B : ℝ := x * Real.log x
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have hBnd : ∀ v ∈ Finset.range V₀, ∀ d' ∈ Finset.Icc 1 ⌊x⌋₊,
        ∀ χ : DirichletCharacter ℂ (2 ^ v), χ ≠ 1 →
          ‖∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n d'),
            χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)‖ ≤ B := by
      intro v _ d' _ χ _
      calc ‖∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n d'),
              χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)‖
          ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n d'), Λ n := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
            exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => vonMangoldt_nonneg
        _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log x := by
            refine Finset.sum_le_sum fun n hn => vonMangoldt_le_log.trans (Real.log_le_log
              (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
              ((by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hxpos.le)))
        _ = (⌊x⌋₊ : ℝ) * Real.log x := by simp [Nat.card_Icc]
        _ ≤ x * Real.log x := mul_le_mul_of_nonneg_right (Nat.floor_le hxpos.le) hlogx_pos.le
    have hres := hinner_red B hB hBnd
    have hlog_le : Real.log x ≤ Real.log T := Real.log_le_log hxpos hbig.le
    have hpow_le : (Real.log x) ^ (A + 9) ≤ (Real.log T) ^ (A + 10) := by
      have h1 : (Real.log x) ^ (A + 9) ≤ (Real.log T) ^ (A + 9) :=
        Real.rpow_le_rpow hlogx_pos.le hlog_le (by positivity)
      have h2 : (Real.log T) ^ (A + 9) ≤ (Real.log T) ^ (A + 10) :=
        Real.rpow_le_rpow_of_exponent_le (by
          have : (2 : ℝ) ≤ Real.log T := by rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hT_ge
          linarith) (by linarith)
      exact h1.trans h2
    have hCsm_le : C_sm ≤ C_big + C_sm + 1 := by
      have : 0 ≤ C_big := by dsimp only [C_big]; positivity
      linarith
    calc _ ≤ 4 * (Real.log x) ^ 4 * (x * Real.log x) := hres
      _ = 4 * (Real.log x) ^ (A + 9) * x / (Real.log x) ^ (A + 4) := by
          have hpow9 : (Real.log x) ^ (A + 9) = (Real.log x) ^ (A + 4) * (Real.log x) ^ 5 := by
            conv_lhs => rw [show A + 9 = (A + 4) + 5 by ring]
            rw [Real.rpow_add hlogx_pos]; congr 1; exact_mod_cast Real.rpow_natCast (Real.log x) 5
          rw [hpow9]; field_simp [hlogx_pos.ne', ne_of_gt (Real.rpow_pos_of_pos hlogx_pos (A + 4))]
      _ ≤ C_sm * x / (Real.log x) ^ (A + 4) := by dsimp only [C_sm]; gcongr
      _ ≤ (C_big + C_sm + 1) * x / (Real.log x) ^ (A + 4) := by gcongr

set_option maxHeartbeats 800000 in
/-- Master 2-adic + BV reduction of `wfSum`: reduces Part 1 (`|wfSum a x Q w| ≤ C * x / (log x)^A`)
completely unconditionally to bounding the high-modulus (`D₀ < 2^v * d' ≤ Q`, `D₀ = x^(1/2) / (log x)^b_bv`)
odd-modulus twisted centered error sums for `v < V₀` (`2^V₀ ≤ 96 (log x)^(A + 5)`) and `χ mod 2^v`! -/
theorem wf_of_odd_slice_char_bound (a : ℤ) (ha : a ≠ 0) (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A)
    (hSlice : ∀ b_bv : ℝ, 0 < b_bv → ∃ X₀ : ℝ, Real.exp 20 ≤ X₀ ∧
      ∀ (x Q : ℝ) (w : ℕ → ℝ),
        X₀ ≤ x →
        let D₀ : ℝ := x ^ ((1 : ℝ) / 2) / (Real.log x) ^ b_bv
        D₀ < Q → Q ≤ x ^ ((4 : ℝ) / 7 - ε) → IsWf Q w →
        ∀ (v : ℕ), ((2 ^ v : ℕ) : ℝ) ≤ 96 * (Real.log x) ^ (A + 5) →
        ∀ (χ : DirichletCharacter ℂ (2 ^ v)),
          ‖∑ d' ∈ (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
              (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ)),
            (w (2 ^ v * d') : ℂ) *
              centeredErrZ a ⌊x⌋₊ d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))‖ ≤
            x / (Real.log x) ^ (A + 5)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x Q : ℝ) (w : ℕ → ℝ),
        3 ≤ x → 1 ≤ Q → Q ≤ x ^ ((4 : ℝ) / 7 - ε) → IsWf Q w →
        |wfSum a x Q w| ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨b_bv, C_bv, hb_bv, hCbv, hBV⟩ := uncond_bv_wellFactorable (A + 2) (by positivity) a ha
  obtain ⟨X₀, hX₀_ge, hSl⟩ := hSlice b_bv hb_bv
  obtain ⟨C_corr, hCcorr, hCorr⟩ := uncond_twoPow_nonprincipal_corr_bound A hA
  have hev : ∀ᶠ x : ℝ in atTop,
      X₀ ≤ x ∧
      (1 : ℝ) ≤ x ^ ((1 : ℝ) / 2) / (Real.log x) ^ b_bv ∧
      (Nat.log 2 (⌈48 * (Real.log x) ^ (A + 3)⌉₊) + 2 : ℝ) ≤ (Real.log x) ^ 2 ∧
      (2 : ℝ) ^ (Nat.log 2 (⌈48 * (Real.log x) ^ (A + 3)⌉₊) + 1) ≤ 96 * (Real.log x) ^ (A + 5) := by
    have h1 := eventually_log_rpow_le_rpow b_bv (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 : ∀ᶠ x : ℝ in atTop, (48 : ℝ) * (Real.log x) ^ (A + 3) + 1 ≤ (Real.log x) ^ (A + 4) := by
      filter_upwards [eventually_ge_atTop (Real.exp 100)] with x hx
      have hlog : 100 ≤ Real.log x := by rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos 100) hx
      have hpos : 0 < Real.log x := by linarith
      have hpow : (Real.log x) ^ (A + 4) = Real.log x * (Real.log x) ^ (A + 3) := by
        conv_rhs => lhs; rw [← Real.rpow_one (Real.log x)]
        rw [← Real.rpow_add hpos]; congr 1; ring
      have hge1 : (1 : ℝ) ≤ (Real.log x) ^ (A + 3) := Real.one_le_rpow (by linarith) (by positivity)
      rw [hpow]; nlinarith
    have h3 : ∀ᶠ x : ℝ in atTop, (A + 4) * Real.log (Real.log x) / Real.log 2 + 2 ≤ (Real.log x) ^ 2 := by
      have ho := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 by norm_num)).bound
        (show (0 : ℝ) < Real.log 2 / (2 * (A + 4)) by positivity)
      filter_upwards [eventually_ge_atTop (Real.exp 16),
        Real.tendsto_log_atTop.eventually ho] with x hx hlo
      have hlog16 : 16 ≤ Real.log x := by rw [← Real.log_exp 16]; exact Real.log_le_log (Real.exp_pos 16) hx
      have hlog_pos : 0 < Real.log x := by linarith
      have hll_pos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
      rw [Real.rpow_one, Real.rpow_one, Real.norm_of_nonneg hll_pos.le, Real.norm_of_nonneg hlog_pos.le] at hlo
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hmul : (A + 4) * Real.log (Real.log x) / Real.log 2 ≤ (1 / 2 : ℝ) * Real.log x := by
        rw [div_le_iff₀ hlog2]
        have h1' : Real.log (Real.log x) * (2 * (A + 4)) ≤ Real.log 2 * Real.log x := by
          have := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ 2 * (A + 4) by positivity)
          have heq : 2 * (A + 4) * (Real.log 2 / (2 * (A + 4)) * Real.log x) = Real.log 2 * Real.log x := by
            field_simp [show (A + 4 : ℝ) ≠ 0 by positivity]
          linarith
        linarith
      nlinarith
    filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop (Real.exp 20), h1, h2, h3] with x hx0 hxe h1 h2 h3
    have hlog20 : 20 ≤ Real.log x := by rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hxe
    have hlog_pos : 0 < Real.log x := by linarith
    set M := ⌈48 * (Real.log x) ^ (A + 3)⌉₊
    have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by
      have : (0 : ℝ) < 48 * (Real.log x) ^ (A + 3) := by positivity
      exact (Nat.ceil_pos.mpr this).ne')
    have hM_le : (M : ℝ) ≤ (Real.log x) ^ (A + 4) :=
      (Nat.ceil_lt_add_one (by positivity)).le.trans h2
    refine ⟨hx0, (one_le_div (by positivity)).mpr h1, ?_, ?_⟩
    · have hlogM : (Nat.log 2 M : ℝ) ≤ (A + 4) * Real.log (Real.log x) / Real.log 2 := by
        rw [le_div_iff₀ (Real.log_pos (by norm_num))]
        have hpow : (2 : ℝ) ^ (Nat.log 2 M) ≤ (Real.log x) ^ (A + 4) :=
          (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ (Nat.log 2 M) ≤ (M : ℝ)).trans hM_le
        have h := Real.log_le_log (by positivity) hpow
        rwa [Real.log_pow, Real.log_rpow hlog_pos] at h
      push_cast; linarith
    · have hpow_le : (2 : ℝ) ^ (Nat.log 2 M) ≤ (M : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h2pow : (2 : ℝ) ^ (Nat.log 2 M + 1) ≤ 2 * (Real.log x) ^ (A + 4) := by
        rw [pow_succ]; nlinarith
      have hpow45 : (Real.log x) ^ (A + 4) ≤ (Real.log x) ^ (A + 5) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      linarith
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hev
  let X₂ := max X₁ (max X₀ (Real.exp 20))
  refine wf_of_eventually a ε A hε hA ⟨C_bv + C_corr + 3, X₂, by positivity, ?_, ?_⟩
  · have : (3 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_lt_exp (show (20 : ℝ) ≠ 0 by norm_num)]
    exact this.trans ((le_max_right _ _).trans (le_max_right _ _))
  intro x Q w hxX₂ hQ1 hQle hw
  obtain ⟨hxX₀, hD₀_ge1, hV₀_le2, h2V₀_le⟩ := hX₁ x ((le_max_left _ _).trans hxX₂)
  have hxe20 : Real.exp 20 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hxX₂)
  have hxe2 : Real.exp 2 ≤ x := (Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 20)).trans hxe20
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20) hxe20
  have hlogx_ge20 : 20 ≤ Real.log x := by rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hxe20
  have hlogx_pos : 0 < Real.log x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith [Real.add_one_lt_exp (show (20 : ℝ) ≠ 0 by norm_num)]
  have hQx : Q ≤ x := hQle.trans
    ((Real.rpow_le_rpow_of_exponent_le hx1 (show (4 : ℝ) / 7 - ε ≤ 1 by linarith)).trans (by rw [Real.rpow_one]))
  set D₀ : ℝ := x ^ ((1 : ℝ) / 2) / (Real.log x) ^ b_bv
  have hD₀_eq : D₀ = x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (-b_bv) := by
    dsimp only [D₀]; rw [Real.rpow_neg hlogx_pos.le, div_eq_mul_inv]
  have hBV_le : ∀ Q' : ℝ, 1 ≤ Q' → Q' ≤ D₀ → (∀ q ∈ Finset.Icc 1 ⌊Q'⌋₊, |w q| ≤ 1) →
      |wfSum a x Q' w| ≤ C_bv * x / (Real.log x) ^ A := by
    intro Q' hQ'1 hQ'D hw'
    have hx3 : (3 : ℝ) ≤ x := by linarith [Real.add_one_lt_exp (show (20 : ℝ) ≠ 0 by norm_num)]
    have h1 := hBV x Q' w hx3 hQ'1 (hQ'D.trans_eq hD₀_eq) (fun q hq => (hw' q hq).trans (by
      have hpos : 0 < q.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by
        have := (Finset.mem_Icc.mp hq).1; omega)⟩
      exact_mod_cast hpos))
    refine h1.trans ?_
    have hpow_le : (Real.log x) ^ A ≤ (Real.log x) ^ (A + 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
  -- Case 1: `Q ≤ D₀` -> done immediately by unconditional BV!
  by_cases hQ_le_D0 : Q ≤ D₀
  · refine (hBV_le Q hQ1 hQ_le_D0 (fun q hq => hw.abs_le_one hQ1 hq)).trans ?_
    have : C_bv ≤ C_bv + C_corr + 3 := by linarith
    gcongr
  -- Case 2: `D₀ < Q ≤ x^(4/7 - ε)` -> split `Icc 1 ⌊Q⌋₊` at `D₀`, then 2-adic split at `V₀`!
  have hD₀_lt_Q : D₀ < Q := not_le.mp hQ_le_D0
  set V₀ : ℕ := Nat.log 2 (⌈48 * (Real.log x) ^ (A + 3)⌉₊) + 1
  have hV₀_ge1 : 1 ≤ V₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hV₀_large : 48 * (Real.log x) ^ (A + 3) ≤ (2 : ℝ) ^ V₀ := by
    have hlt : ⌈48 * (Real.log x) ^ (A + 3)⌉₊ < 2 ^ V₀ := Nat.lt_pow_succ_log_self (by decide) _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hlt.le)
  have hV₀_hi : ((2 ^ V₀ : ℕ) : ℝ) ≤ 96 * (Real.log x) ^ (A + 5) := by exact_mod_cast h2V₀_le
  have hV₀_le2' : (V₀ : ℝ) ≤ (Real.log x) ^ 2 := by
    have h1 : (V₀ : ℝ) = (Nat.log 2 (⌈48 * (Real.log x) ^ (A + 3)⌉₊) : ℝ) + 1 := by
      dsimp only [V₀]; push_cast; rfl
    linarith
  let term : ℕ → ℝ := fun q => w q *
    ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
     (1 / (Nat.totient q : ℝ)) *
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n))
  let S_all := (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs)
  let S_low := S_all.filter (fun q : ℕ => (q : ℝ) ≤ D₀)
  let S_hi := S_all.filter (fun q : ℕ => ¬((q : ℝ) ≤ D₀))
  have hsplit1 : wfSum a x Q w = (∑ q ∈ S_low, term q) + (∑ q ∈ S_hi, term q) := by
    unfold wfSum
    exact (Finset.sum_filter_add_sum_filter_not S_all (fun q : ℕ => (q : ℝ) ≤ D₀) term).symm
  -- Sub-bound A: `S_low` = `wfSum a x D₀ w` bounded by unconditional BV!
  have hSlow_eq : ∑ q ∈ S_low, term q = wfSum a x D₀ w := by
    unfold wfSum
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext q
    simp only [S_low, S_all, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hq1, _⟩, hcop⟩, hqD⟩
      exact ⟨⟨hq1, Nat.le_floor hqD⟩, hcop⟩
    · rintro ⟨⟨hq1, hqDfl⟩, hcop⟩
      have hqD : (q : ℝ) ≤ D₀ := (by exact_mod_cast hqDfl : (q : ℝ) ≤ (⌊D₀⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
      exact ⟨⟨⟨hq1, Nat.le_floor (hqD.trans hD₀_lt_Q.le)⟩, hcop⟩, hqD⟩
  have hLow_bnd : |∑ q ∈ S_low, term q| ≤ C_bv * x / (Real.log x) ^ A := by
    rw [hSlow_eq]
    exact hBV_le D₀ hD₀_ge1 le_rfl (fun q hq => hw.abs_le_one hQ1
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1, (Finset.mem_Icc.mp hq).2.trans (Nat.floor_mono hD₀_lt_Q.le)⟩))
  -- Split `S_hi` into `v ≥ V₀` and `v < V₀`:
  let S_hi_bigv := S_hi.filter (fun q : ℕ => V₀ ≤ q.factorization 2)
  let S_hi_smv := S_hi.filter (fun q : ℕ => ¬(V₀ ≤ q.factorization 2))
  have hsplit2 : ∑ q ∈ S_hi, term q = (∑ q ∈ S_hi_bigv, term q) + (∑ q ∈ S_hi_smv, term q) :=
    (Finset.sum_filter_add_sum_filter_not S_hi (fun q : ℕ => V₀ ≤ q.factorization 2) term).symm
  -- Sub-bound B: `S_hi_bigv` bounded by `large_two_val_tail_bound` (by splitting `Icc 1 ⌊Q⌋₊` with `v ≥ V₀`)!
  -- Actually even cleaner: apply `large_two_val_tail_bound` with weight `w_hi q := if D₀ < q then w q else 0`!
  have hBigv_bnd : |∑ q ∈ S_hi_bigv, term q| ≤ x / (Real.log x) ^ A := by
    let w_hi : ℕ → ℝ := fun q => if ¬((q : ℝ) ≤ D₀) then w q else 0
    have heq : ∑ q ∈ S_hi_bigv, term q =
        ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs ∧ V₀ ≤ q.factorization 2),
          w_hi q *
            ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), Λ n) -
             (1 / (Nat.totient q : ℝ)) *
              (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), Λ n)) := by
      have hfilt : S_hi_bigv =
          ((Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q a.natAbs ∧ V₀ ≤ q.factorization 2)).filter
            (fun q : ℕ => ¬((q : ℝ) ≤ D₀)) := by
        ext q; simp only [S_hi_bigv, S_hi, S_all, Finset.mem_filter]; tauto
      rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => by dsimp only [term, w_hi]; split_ifs <;> ring
    rw [heq]
    exact large_two_val_tail_bound hxe2 hQ1 hQx hA hV₀_ge1 hV₀_large (fun q hq => by
      dsimp only [w_hi]
      by_cases h : ¬((q : ℝ) ≤ D₀)
      · rw [ite_eq_left h]; exact hw.abs_le_one hQ1 hq
      · rw [ite_eq_right h]; simp)
  -- Sub-bound C: `S_hi_smv` reindexed by `(v, d')` with `v < V₀`, `Odd d'`, `D₀ < 2^v * d' ≤ Q`!
  have hSmv_reidx : ∑ q ∈ S_hi_smv, term q =
      ∑ v ∈ Finset.range V₀,
        ∑ d' ∈ (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
            (fun d' => Odd d' ∧ Nat.Coprime (2 ^ v * d') a.natAbs ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ)),
          term (2 ^ v * d') := by
    rw [← Finset.sum_sigma (f := fun p : Σ _ : ℕ, ℕ => term (2 ^ p.1 * p.2))]
    refine Finset.sum_bij (fun q _ => ⟨q.factorization 2, q / 2 ^ (q.factorization 2)⟩) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [S_hi_smv, S_hi, S_all, Finset.mem_filter, Finset.mem_Icc] at hq
      obtain ⟨⟨⟨⟨hq1, hqQ⟩, hcop⟩, hqgt⟩, hvlt⟩ := hq
      obtain ⟨heq, hd'1, hodd⟩ := nat_eq_two_pow_mul_odd hq1
      have h2v_pos : (0 : ℝ) < ((2 ^ (q.factorization 2) : ℕ) : ℝ) := by positivity
      have hq_leQ : (q : ℝ) ≤ Q := (by exact_mod_cast hqQ : (q : ℝ) ≤ (⌊Q⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
      have hd'_le : ((q / 2 ^ (q.factorization 2) : ℕ) : ℝ) ≤ Q / ((2 ^ (q.factorization 2) : ℕ) : ℝ) := by
        rw [le_div_iff₀' h2v_pos]
        exact_mod_cast (by rw [← heq]; exact hq_leQ : ((2 ^ (q.factorization 2) * (q / 2 ^ (q.factorization 2)) : ℕ) : ℝ) ≤ Q)
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (not_le.mp hvlt), Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd'1, Nat.le_floor hd'_le⟩, hodd, ?_, ?_⟩⟩
      · rwa [← heq]
      · rw [← heq]; exact not_le.mp hqgt
    · intro q₁ hq₁ q₂ hq₂ h
      have h1 := (nat_eq_two_pow_mul_odd (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).1).1).1).1
      have h2 := (nat_eq_two_pow_mul_odd (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).1).1).1).1
      have hv : q₁.factorization 2 = q₂.factorization 2 := congrArg Sigma.fst h
      have hd : q₁ / 2 ^ (q₁.factorization 2) = q₂ / 2 ^ (q₂.factorization 2) := by simpa using congrArg Sigma.snd h
      rw [h1, h2, hd, hv]
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hv, hd'⟩
      rcases Finset.mem_filter.mp hd' with ⟨hdI, hodd, hcop, hgt⟩
      have hv_lt : p.1 < V₀ := Finset.mem_range.mp hv
      have hd'1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hdI).1
      have h2v_pos : 0 < 2 ^ p.1 := Nat.pow_pos (by decide)
      have hmul_le : 2 ^ p.1 * p.2 ≤ ⌊Q⌋₊ := by
        refine Nat.le_floor ?_
        have hd_le : (p.2 : ℝ) ≤ Q / ((2 ^ p.1 : ℕ) : ℝ) :=
          (by exact_mod_cast (Finset.mem_Icc.mp hdI).2 : (p.2 : ℝ) ≤ (⌊Q / ((2 ^ p.1 : ℕ) : ℝ)⌋₊ : ℝ)).trans
            (Nat.floor_le (by positivity))
        have hmul := (le_div_iff₀' (by positivity : (0 : ℝ) < ((2 ^ p.1 : ℕ) : ℝ))).mp hd_le
        exact_mod_cast hmul
      have hval2 : (2 ^ p.1 * p.2).factorization 2 = p.1 := by
        rw [Nat.factorization_mul h2v_pos.ne' (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (fun h2 => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)),
          Nat.add_zero]
      refine ⟨2 ^ p.1 * p.2, ?_, ?_⟩
      · simp only [S_hi_smv, S_hi, S_all, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨⟨⟨Nat.mul_pos h2v_pos hd'1, hmul_le⟩, hcop⟩, not_le.mpr hgt⟩, by omega⟩
      · ext
        · exact hval2
        · dsimp only; rw [hval2, Nat.mul_div_cancel_left _ h2v_pos]
    · intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1
      dsimp only; rw [← (nat_eq_two_pow_mul_odd hq1).1]
  have hSmv_bnd : |∑ q ∈ S_hi_smv, term q| ≤ (C_corr + 1) * x / (Real.log x) ^ A := by
    rw [hSmv_reidx, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
    have hdecomp_v : ∀ v ∈ Finset.range V₀,
        ‖∑ d' ∈ (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
            (fun d' => Odd d' ∧ Nat.Coprime (2 ^ v * d') a.natAbs ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ)),
          (term (2 ^ v * d') : ℂ)‖ ≤
        x / (Real.log x) ^ (A + 5) +
        ∑ d' ∈ (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
            (fun d' => Odd d' ∧ Nat.Coprime (2 ^ v * d') a.natAbs),
          ‖(w (2 ^ v * d') : ℂ) *
            (((Nat.totient (2 ^ v * d') : ℂ))⁻¹ *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (2 ^ v))).filter (· ≠ 1),
                χ ((a : ZMod (2 ^ v))⁻¹) *
                  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n d'),
                    χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))‖ := by
      intro v hv
      have hv_lt : v < V₀ := Finset.mem_range.mp hv
      have h2v_le : ((2 ^ v : ℕ) : ℝ) ≤ 96 * (Real.log x) ^ (A + 5) :=
        (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hv_lt.le :
          ((2 ^ v : ℕ) : ℝ) ≤ ((2 ^ V₀ : ℕ) : ℝ)).trans hV₀_hi
      have h2v1 : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by decide)
      let Dv := (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
          (fun d' => Odd d' ∧ Nat.Coprime (2 ^ v * d') a.natAbs ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ))
      by_cases hcop2 : Nat.Coprime (2 ^ v) a.natAbs
      · have hDv_eq : Dv = (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
            (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ)) := by
          ext d'
          simp only [Dv, Finset.mem_filter]
          constructor
          · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, (Nat.coprime_mul_iff_left.mp h3).2, h4⟩
          · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, Nat.coprime_mul_iff_left.mpr ⟨hcop2, h3⟩, h4⟩
        have hterm_eq : ∀ d' ∈ Dv,
            (term (2 ^ v * d') : ℂ) =
            (w (2 ^ v * d') : ℂ) *
              (((Nat.totient (2 ^ v) : ℂ))⁻¹ *
                ∑ χ : DirichletCharacter ℂ (2 ^ v),
                  χ ((a : ZMod (2 ^ v))⁻¹) *
                    centeredErrZ a ⌊x⌋₊ d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))) +
            (w (2 ^ v * d') : ℂ) *
              (((Nat.totient (2 ^ v * d') : ℂ))⁻¹ *
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (2 ^ v))).filter (· ≠ 1),
                  χ ((a : ZMod (2 ^ v))⁻¹) *
                    ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n d'),
                      χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)) := by
          intro d' hd'
          obtain ⟨hdI, hodd, hcop, _⟩ := Finset.mem_filter.mp hd'
          dsimp only [term]
          rw [Complex.ofReal_mul, twoPow_split_char_identity (Finset.mem_Icc.mp hdI).1 hodd hcop, mul_add]
        rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · -- Main character average over `χ mod 2^v`:
          have hswap :
              ∑ d' ∈ Dv, (w (2 ^ v * d') : ℂ) *
                (((Nat.totient (2 ^ v) : ℂ))⁻¹ *
                  ∑ χ : DirichletCharacter ℂ (2 ^ v),
                    χ ((a : ZMod (2 ^ v))⁻¹) *
                      centeredErrZ a ⌊x⌋₊ d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))) =
              ((Nat.totient (2 ^ v) : ℂ))⁻¹ *
                ∑ χ : DirichletCharacter ℂ (2 ^ v),
                  χ ((a : ZMod (2 ^ v))⁻¹) *
                    ∑ d' ∈ Dv, (w (2 ^ v * d') : ℂ) *
                      centeredErrZ a ⌊x⌋₊ d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)) := by
            have h1 : ∀ d' ∈ Dv,
                (w (2 ^ v * d') : ℂ) * (((Nat.totient (2 ^ v) : ℂ))⁻¹ *
                  ∑ χ : DirichletCharacter ℂ (2 ^ v),
                    χ ((a : ZMod (2 ^ v))⁻¹) *
                      centeredErrZ a ⌊x⌋₊ d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))) =
                ((Nat.totient (2 ^ v) : ℂ))⁻¹ *
                  ∑ χ : DirichletCharacter ℂ (2 ^ v),
                    χ ((a : ZMod (2 ^ v))⁻¹) *
                      ((w (2 ^ v * d') : ℂ) *
                        centeredErrZ a ⌊x⌋₊ d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))) := by
              intro d' _
              rw [mul_left_comm, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun χ _ => by ring
            rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun χ _ => by rw [← Finset.mul_sum]
          rw [hswap, norm_mul, norm_inv, Complex.norm_natCast]
          have hphi2_pos : (0 : ℝ) < (Nat.totient (2 ^ v) : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h2v1)
          have hcard_chi : ((Finset.univ : Finset (DirichletCharacter ℂ (2 ^ v))).card : ℝ) =
              (Nat.totient (2 ^ v) : ℝ) := by
            have : NeZero (2 ^ v) := ⟨by omega⟩
            exact_mod_cast card_dirichletCharacter_eq_totient (2 ^ v)
          calc ((Nat.totient (2 ^ v) : ℝ))⁻¹ * ‖∑ χ : DirichletCharacter ℂ (2 ^ v), _‖
              ≤ ((Nat.totient (2 ^ v) : ℝ))⁻¹ *
                  ∑ χ : DirichletCharacter ℂ (2 ^ v), ‖χ ((a : ZMod (2 ^ v))⁻¹) * _‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
            _ ≤ ((Nat.totient (2 ^ v) : ℝ))⁻¹ *
                  ∑ _χ : DirichletCharacter ℂ (2 ^ v), (x / (Real.log x) ^ (A + 5)) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => ?_) (by positivity)
                rw [norm_mul, hDv_eq]
                exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
                  (hSl x Q w hxX₀ hD₀_lt_Q hQle hw v h2v_le χ)
            _ = x / (Real.log x) ^ (A + 5) := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard_chi]; field_simp [hphi2_pos.ne']
        · refine (norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
          intro d' hd'; simp only [Dv, Finset.mem_filter] at hd' ⊢; exact ⟨hd'.1, hd'.2.1, hd'.2.2.1⟩
      · have hDv_empty : Dv = ∅ := by
          ext d'; simp only [Dv, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨_, _, hcop, _⟩; exact hcop2 (Nat.coprime_mul_iff_left.mp hcop).1
        change ‖∑ d' ∈ Dv, (term (2 ^ v * d') : ℂ)‖ ≤ _
        rw [hDv_empty, Finset.sum_empty, norm_zero]
        exact add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hcorr_bnd := hCorr x Q V₀ w hxe2 hQ1 hQx hV₀_hi hV₀_le2' (fun q hq => hw.abs_le_one hQ1 hq) a
    calc ‖∑ v ∈ Finset.range V₀, ((∑ d' ∈ _, term (2 ^ v * d') : ℝ) : ℂ)‖
        ≤ ∑ v ∈ Finset.range V₀, ‖((∑ d' ∈ _, term (2 ^ v * d') : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ v ∈ Finset.range V₀, (x / (Real.log x) ^ (A + 5) +
            ∑ d' ∈ (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
                (fun d' => Odd d' ∧ Nat.Coprime (2 ^ v * d') a.natAbs),
              ‖(w (2 ^ v * d') : ℂ) * _‖) := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [Complex.ofReal_sum]; exact hdecomp_v v hv
      _ = (V₀ : ℝ) * (x / (Real.log x) ^ (A + 5)) +
            ∑ v ∈ Finset.range V₀, ∑ d' ∈ _, ‖(w (2 ^ v * d') : ℂ) * _‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (Real.log x) ^ 2 * (x / (Real.log x) ^ (A + 5)) + C_corr * x / (Real.log x) ^ (A + 4) := by
          exact add_le_add (mul_le_mul_of_nonneg_right hV₀_le2' (by positivity)) hcorr_bnd
      _ ≤ x / (Real.log x) ^ A + C_corr * x / (Real.log x) ^ A := by
          have h1 : (Real.log x) ^ 2 * (x / (Real.log x) ^ (A + 5)) ≤ x / (Real.log x) ^ A := by
            have hpow5 : (Real.log x) ^ (A + 5) = (Real.log x) ^ A * (Real.log x) ^ 5 := by
              rw [Real.rpow_add hlogx_pos]; congr 1; exact_mod_cast Real.rpow_natCast (Real.log x) 5
            rw [hpow5]
            have h25 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 5 := by
              have : (1 : ℝ) ≤ Real.log x := by linarith
              exact pow_le_pow_right₀ this (by decide)
            have heq : (Real.log x) ^ 2 * (x / ((Real.log x) ^ A * (Real.log x) ^ 5)) =
                (x / (Real.log x) ^ A) * ((Real.log x) ^ 2 / (Real.log x) ^ 5) := by ring
            rw [heq]
            exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ h25 (by positivity))
          have h2 : C_corr * x / (Real.log x) ^ (A + 4) ≤ C_corr * x / (Real.log x) ^ A :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
          exact add_le_add h1 h2
      _ = (C_corr + 1) * x / (Real.log x) ^ A := by ring
  rw [hsplit1, hsplit2]
  have htri : |(∑ q ∈ S_low, term q) + ((∑ q ∈ S_hi_bigv, term q) + (∑ q ∈ S_hi_smv, term q))| ≤
      |∑ q ∈ S_low, term q| + |∑ q ∈ S_hi_bigv, term q| + |∑ q ∈ S_hi_smv, term q| := by
    have h1 := abs_add_le (∑ q ∈ S_low, term q) ((∑ q ∈ S_hi_bigv, term q) + (∑ q ∈ S_hi_smv, term q))
    have h2 := abs_add_le (∑ q ∈ S_hi_bigv, term q) (∑ q ∈ S_hi_smv, term q)
    linarith
  calc |(∑ q ∈ S_low, term q) + ((∑ q ∈ S_hi_bigv, term q) + (∑ q ∈ S_hi_smv, term q))|
      ≤ |∑ q ∈ S_low, term q| + |∑ q ∈ S_hi_bigv, term q| + |∑ q ∈ S_hi_smv, term q| := htri
    _ ≤ C_bv * x / (Real.log x) ^ A + x / (Real.log x) ^ A + (C_corr + 1) * x / (Real.log x) ^ A := by linarith
    _ ≤ (C_bv + C_corr + 3) * x / (Real.log x) ^ A := by
        have hnn : (0 : ℝ) ≤ x / (Real.log x) ^ A := by positivity
        have h1 : C_bv * x / (Real.log x) ^ A + x / (Real.log x) ^ A + (C_corr + 1) * x / (Real.log x) ^ A =
            (C_bv + C_corr + 2) * (x / (Real.log x) ^ A) := by ring
        have h2 : (C_bv + C_corr + 3) * x / (Real.log x) ^ A =
            (C_bv + C_corr + 3) * (x / (Real.log x) ^ A) := by ring
        rw [h1, h2]; nlinarith

end
end Bfi47
