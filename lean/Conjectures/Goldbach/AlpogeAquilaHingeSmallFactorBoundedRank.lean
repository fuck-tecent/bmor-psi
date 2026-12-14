import Mathlib
import Conjectures.Goldbach.AlpogeAquilaHingeSmallFactorBoundedRank.Primes
import Conjectures.Goldbach.AlpogeAquilaHingeSmallFactorBoundedRank.Selberg

namespace AlpogeAquilaHingeAux

open Finset

/-! ## Section 5: Proper prime power count and final assembly -/

private lemma card_proper_prime_pows_le (N : ℕ) (hN : 4 ≤ N) :
    letI := Classical.propDecidable
    (((Finset.Icc 1 N).filter (fun m => ∃ p e : ℕ, Nat.Prime p ∧ 2 ≤ e ∧ m = p ^ e)).card : ℝ) ≤
      (N : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.log (N : ℝ) + 1) := by
  classical
  let P := Finset.Icc 1 (Nat.sqrt N)
  let E := Finset.Icc 2 (Nat.log 2 N)
  let S := (Finset.Icc 1 N).filter (fun m => ∃ p e : ℕ, Nat.Prime p ∧ 2 ≤ e ∧ m = p ^ e)
  have hsub : S ⊆ (P ×ˢ E).image (fun pe => pe.1 ^ pe.2) := by
    intro m hm
    obtain ⟨hmI, p, e, hp, he2, rfl⟩ := Finset.mem_filter.mp hm
    have hmN : p ^ e ≤ N := (Finset.mem_Icc.mp hmI).2
    have hp_sq : p ^ 2 ≤ N := (Nat.pow_le_pow_right hp.pos he2).trans hmN
    have hp_le : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa [sq] using hp_sq)
    have h2e : 2 ^ e ≤ N := (Nat.pow_le_pow_left hp.two_le e).trans hmN
    have he_le : e ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h2e
    exact Finset.mem_image.mpr ⟨(p, e), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.pos, hp_le⟩, Finset.mem_Icc.mpr ⟨he2, he_le⟩⟩, rfl⟩
  have hcard : S.card ≤ Nat.sqrt N * Nat.log 2 N := by
    calc S.card ≤ ((P ×ˢ E).image (fun pe => pe.1 ^ pe.2)).card := Finset.card_le_card hsub
      _ ≤ (P ×ˢ E).card := Finset.card_image_le
      _ = P.card * E.card := Finset.card_product P E
      _ ≤ Nat.sqrt N * Nat.log 2 N := by
        simp only [P, E, Nat.card_Icc]
        exact Nat.mul_le_mul (by omega) (by omega)
  have hsqrt : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by rw [sq]; exact Nat.sqrt_le N))
  have hlog2 : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) + 1 := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have h1 := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h1
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hcardR : (S.card : ℝ) ≤ (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := by exact_mod_cast hcard
  exact hcardR.trans (mul_le_mul hsqrt hlog2 (Nat.cast_nonneg _) (by positivity))

private lemma real_log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

private lemma prod_le_max_pow {n K : ℕ} (hn : 2 ≤ n) (hK : n.primeFactorsList.length ≤ K) :
    n ≤ (n.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega))) ^ K := by
  let q := n.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega))
  have hq1 : 1 ≤ q := (Nat.prime_of_mem_primeFactors (Finset.max'_mem _ _)).pos
  have hle_len : n ≤ q ^ n.primeFactorsList.length := by
    have hprod := Nat.prod_primeFactorsList (by omega : n ≠ 0)
    conv_lhs => rw [← hprod]
    have hbound : ∀ l : List ℕ, (∀ p ∈ l, p ≤ q) → l.prod ≤ q ^ l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        intro hall
        rw [List.prod_cons, List.length_cons, pow_succ']
        exact Nat.mul_le_mul (hall a (List.mem_cons_self ..))
          (ih fun p hp => hall p (List.mem_cons_of_mem a hp))
    refine hbound n.primeFactorsList fun p hp => ?_
    have hpmem : p ∈ n.primeFactors := by
      have h1 := (Nat.mem_primeFactorsList (by omega : n ≠ 0)).mp hp
      exact Nat.mem_primeFactors.mpr ⟨h1.1, h1.2, by omega⟩
    exact Finset.le_max' _ p hpmem
  exact hle_len.trans (Nat.pow_le_pow_right hq1 hK)

private lemma err_absorb_bound {K N : ℕ} {ρ : ℝ} (hK : 2 ≤ K) (hN4 : 4 ≤ N)
    (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 100)
    (hN_pow80 : (2 : ℝ) ^ (K - 1) * 20 * (80 * (K : ℝ)) ^ 3 / ρ + 4 ≤ (N : ℝ) ^ (1 / (80 * (K : ℝ)))) :
    (2 : ℝ) ^ (K - 1) * Real.log (N : ℝ) *
      ((N : ℝ) ^ (9 / 10 : ℝ) + 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.log (N : ℝ) + 1) +
        (N : ℝ) ^ (1 / (10 * (K : ℝ))) + 2 * Real.log (N : ℝ)) +
    (2 : ℝ) ^ (K - 1) * Real.log (N : ℝ) * (N : ℝ) ^ (1 - 1 / (2 * (K : ℝ))) ≤
    ρ * (1 + Real.log (1 / ρ)) ^ (K - 2) * Sfun N * (N : ℝ) / Real.log (N : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hLpos : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hLge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    have := Real.log_le_log (by norm_num) h4
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      have : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_gt_d9]
    linarith
  have h20le : 1 / (20 * (K : ℝ)) ≤ 1 / 40 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hexp_bound : (N : ℝ) ^ (9 / 10 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (20 * (K : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hexp_half : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (20 * (K : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hexp_10K : (N : ℝ) ^ (1 / (10 * (K : ℝ))) ≤ (N : ℝ) ^ (1 - 1 / (20 * (K : ℝ))) := by
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    have : 1 / (10 * (K : ℝ)) = 2 * (1 / (20 * (K : ℝ))) := by field_simp; ring
    linarith
  have hexp_2K : (N : ℝ) ^ (1 - 1 / (2 * (K : ℝ))) ≤ (N : ℝ) ^ (1 - 1 / (20 * (K : ℝ))) := by
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    have : 1 / (20 * (K : ℝ)) ≤ 1 / (2 * (K : ℝ)) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have h1_le_pow : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (20 * (K : ℝ))) :=
    Real.one_le_rpow hN1 (by linarith)
  have hcomb :
      (2 : ℝ) ^ (K - 1) * Real.log (N : ℝ) *
        ((N : ℝ) ^ (9 / 10 : ℝ) + 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.log (N : ℝ) + 1) +
          (N : ℝ) ^ (1 / (10 * (K : ℝ))) + 2 * Real.log (N : ℝ)) +
      (2 : ℝ) ^ (K - 1) * Real.log (N : ℝ) * (N : ℝ) ^ (1 - 1 / (2 * (K : ℝ))) ≤
      (2 : ℝ) ^ (K - 1) * 20 * (N : ℝ) ^ (1 - 1 / (20 * (K : ℝ))) * (Real.log (N : ℝ)) ^ 2 := by
    have hbr : (N : ℝ) ^ (9 / 10 : ℝ) + 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.log (N : ℝ) + 1) +
          (N : ℝ) ^ (1 / (10 * (K : ℝ))) + 2 * Real.log (N : ℝ) +
          (N : ℝ) ^ (1 - 1 / (2 * (K : ℝ))) ≤
        20 * (N : ℝ) ^ (1 - 1 / (20 * (K : ℝ))) * Real.log (N : ℝ) := by
      nlinarith [hexp_bound, hexp_half, hexp_10K, hexp_2K, h1_le_pow, hLge1]
    have hnn : 0 ≤ (2 : ℝ) ^ (K - 1) * Real.log (N : ℝ) := by positivity
    nlinarith
  have hlog3 : (Real.log (N : ℝ)) ^ 3 ≤ (80 * (K : ℝ)) ^ 3 * (N : ℝ) ^ (3 / (80 * (K : ℝ))) := by
    have h1 := real_log_le_rpow_div hNpos (by positivity : (0 : ℝ) < 1 / (80 * (K : ℝ)))
    rw [div_div_eq_mul_div, div_one, mul_comm] at h1
    calc (Real.log (N : ℝ)) ^ 3 ≤ ((80 * (K : ℝ)) * (N : ℝ) ^ (1 / (80 * (K : ℝ)))) ^ 3 :=
          pow_le_pow_left₀ hLpos.le h1 3
      _ = (80 * (K : ℝ)) ^ 3 * ((N : ℝ) ^ (1 / (80 * (K : ℝ)))) ^ 3 := by rw [mul_pow]
      _ = (80 * (K : ℝ)) ^ 3 * (N : ℝ) ^ (3 / (80 * (K : ℝ))) := by
          congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
  have hcore : (2 : ℝ) ^ (K - 1) * 20 * (N : ℝ) ^ (1 - 1 / (20 * (K : ℝ))) * (Real.log (N : ℝ)) ^ 2 ≤
      ρ * (N : ℝ) / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hLpos]
    have hsplit_N : (N : ℝ) = (N : ℝ) ^ (1 - 1 / (20 * (K : ℝ))) *
        ((N : ℝ) ^ (3 / (80 * (K : ℝ))) * (N : ℝ) ^ (1 / (80 * (K : ℝ)))) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      have hexp : (1 - 1 / (20 * (K : ℝ))) + (3 / (80 * (K : ℝ)) + 1 / (80 * (K : ℝ))) = 1 := by
        field_simp; ring
      rw [hexp, Real.rpow_one]
    have hA_le : (2 : ℝ) ^ (K - 1) * 20 * (80 * (K : ℝ)) ^ 3 ≤ ρ * (N : ℝ) ^ (1 / (80 * (K : ℝ))) := by
      have h1 : (2 : ℝ) ^ (K - 1) * 20 * (80 * (K : ℝ)) ^ 3 / ρ ≤ (N : ℝ) ^ (1 / (80 * (K : ℝ))) := by
        linarith
      linarith [(div_le_iff₀ hρpos).mp h1]
    calc
      (2 : ℝ) ^ (K - 1) * 20 * (N : ℝ) ^ (1 - 1 / (20 * (K : ℝ))) * (Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ)
          = (2 : ℝ) ^ (K - 1) * 20 * (N : ℝ) ^ (1 - 1 / (20 * (K : ℝ))) * (Real.log (N : ℝ)) ^ 3 := by ring
      _ ≤ (2 : ℝ) ^ (K - 1) * 20 * (N : ℝ) ^ (1 - 1 / (20 * (K : ℝ))) *
            ((80 * (K : ℝ)) ^ 3 * (N : ℝ) ^ (3 / (80 * (K : ℝ)))) :=
          mul_le_mul_of_nonneg_left hlog3 (by positivity)
      _ = ((2 : ℝ) ^ (K - 1) * 20 * (80 * (K : ℝ)) ^ 3) *
            ((N : ℝ) ^ (1 - 1 / (20 * (K : ℝ))) * (N : ℝ) ^ (3 / (80 * (K : ℝ)))) := by ring
      _ ≤ (ρ * (N : ℝ) ^ (1 / (80 * (K : ℝ)))) *
            ((N : ℝ) ^ (1 - 1 / (20 * (K : ℝ))) * (N : ℝ) ^ (3 / (80 * (K : ℝ)))) :=
          mul_le_mul_of_nonneg_right hA_le (by positivity)
      _ = ρ * ((N : ℝ) ^ (1 - 1 / (20 * (K : ℝ))) *
            ((N : ℝ) ^ (3 / (80 * (K : ℝ))) * (N : ℝ) ^ (1 / (80 * (K : ℝ))))) := by ring
      _ = ρ * (N : ℝ) := by rw [← hsplit_N]
  have h1ρ : (1 : ℝ) ≤ (1 + Real.log (1 / ρ)) ^ (K - 2) := by
    have hge : (1 : ℝ) ≤ 1 + Real.log (1 / ρ) := by
      have : (1 : ℝ) ≤ 1 / ρ := by rw [one_le_div hρpos]; linarith
      linarith [Real.log_nonneg this]
    exact one_le_pow₀ hge
  have hS1 : (1 : ℝ) ≤ Sfun N := one_le_Sfun N
  have hfac : (1 : ℝ) ≤ (1 + Real.log (1 / ρ)) ^ (K - 2) * Sfun N := by nlinarith
  have hrhs_ge : ρ * (N : ℝ) / Real.log (N : ℝ) ≤
      ρ * (1 + Real.log (1 / ρ)) ^ (K - 2) * Sfun N * (N : ℝ) / Real.log (N : ℝ) := by
    rw [show ρ * (1 + Real.log (1 / ρ)) ^ (K - 2) * Sfun N * (N : ℝ) / Real.log (N : ℝ) =
      ((1 + Real.log (1 / ρ)) ^ (K - 2) * Sfun N) * (ρ * (N : ℝ) / Real.log (N : ℝ)) by ring]
    exact le_mul_of_one_le_left (by positivity) hfac
  exact hcomb.trans (hcore.trans hrhs_ge)

lemma main_bound (K : ℕ) (hK : 2 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ (1 / 100 : ℝ) →
      ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
        ∀ z : ℝ, (1 / 100 : ℝ) ≤ z → z ≤ (99 / 100 : ℝ) →
        (∑ n ∈ (Finset.Ico 2 N).filter (fun n =>
            n.primeFactorsList.length ≤ K ∧ (n.minFac : ℝ) ≤ (N : ℝ) ^ ρ),
          ArithmeticFunction.vonMangoldt (N - n) * |Dfun N n z|) ≤
          C * ρ * (1 + Real.log (1 / ρ)) ^ (K - 2) * Sfun N * (N : ℝ) / Real.log (N : ℝ) := by
  classical
  obtain ⟨Cr, hCrpos, hRbd⟩ := sum_r_weight_le K hK
  let Cmain : ℝ := (2 : ℝ) ^ (K - 1) * 4800 * (K : ℝ) ^ 2 * (2 : ℝ) ^ K * Cr
  refine ⟨Cmain + 1, by positivity, ?_⟩
  intro ρ hρpos hρle
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  let Aconst : ℝ := (2 : ℝ) ^ (K - 1) * 20 * (80 * (K : ℝ)) ^ 3 / ρ + 4
  let N₀ : ℕ := max 4 (Nat.ceil (Aconst ^ (80 * K)))
  refine ⟨N₀, le_max_left _ _, ?_⟩
  intro N hN hNeven z _ _
  have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hLpos : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hLge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    have := Real.log_le_log (by norm_num) h4
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      have : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_gt_d9]
    linarith
  have hN_pow80 : Aconst ≤ (N : ℝ) ^ (1 / (80 * (K : ℝ))) := by
    have hApos : 0 < Aconst := by positivity
    have hceil : Aconst ^ (80 * K) ≤ (N : ℝ) := by
      have h1 : Nat.ceil (Aconst ^ (80 * K)) ≤ N := (le_max_right _ _).trans hN
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h2 := Real.rpow_le_rpow (by positivity) hceil (by positivity : 0 ≤ 1 / (80 * (K : ℝ)))
    rw [← Real.rpow_natCast, ← Real.rpow_mul hApos.le] at h2
    have hexp : ((80 * K : ℕ) : ℝ) * (1 / (80 * (K : ℝ))) = 1 := by push_cast; field_simp
    rwa [hexp, Real.rpow_one] at h2
  have hN20 : (4 : ℝ) ≤ (N : ℝ) ^ (1 / (20 * (K : ℝ))) := by
    have h1 : (4 : ℝ) ≤ Aconst := by dsimp [Aconst]; linarith [show (0 : ℝ) < (2 : ℝ) ^ (K - 1) * 20 * (80 * (K : ℝ)) ^ 3 / ρ by positivity]
    have h2 : (N : ℝ) ^ (1 / (80 * (K : ℝ))) ≤ (N : ℝ) ^ (1 / (20 * (K : ℝ))) := by
      refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  set D : ℕ := ⌊(N : ℝ) ^ (1 / (10 * (K : ℝ)))⌋₊
  have hD_rpow : (N : ℝ) ^ (1 / (20 * (K : ℝ))) ≤ (D : ℝ) := by
    have hsq : (N : ℝ) ^ (1 / (10 * (K : ℝ))) = ((N : ℝ) ^ (1 / (20 * (K : ℝ)))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      congr 1; push_cast; field_simp; ring
    have hhalf : (N : ℝ) ^ (1 / (20 * (K : ℝ))) + 1 ≤ (N : ℝ) ^ (1 / (10 * (K : ℝ))) := by
      rw [hsq]; nlinarith
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / (10 * (K : ℝ))))
    dsimp only [D]
    linarith
  have hD2 : 2 ≤ D := by
    have : (2 : ℝ) ≤ (D : ℝ) := by linarith
    exact_mod_cast this
  have hlogD_ge : Real.log (N : ℝ) / (20 * (K : ℝ)) ≤ Real.log (D : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hD_rpow
    rw [Real.log_rpow hNpos] at h1
    have h2 : 1 / (20 * (K : ℝ)) * Real.log (N : ℝ) = Real.log (N : ℝ) / (20 * (K : ℝ)) := by ring
    linarith
  have hD_le_rpow : (D : ℝ) ≤ (N : ℝ) ^ (1 / (10 * (K : ℝ))) := Nat.floor_le (by positivity)
  -- Define All, Good, Bad
  let All := (Finset.Ico 2 N).filter (fun n : ℕ =>
    n.primeFactorsList.length ≤ K ∧ (n.minFac : ℝ) ≤ (N : ℝ) ^ ρ)
  let Good := All.filter (fun n : ℕ =>
    (N : ℝ) ^ (9 / 10 : ℝ) < (n : ℝ) ∧ 2 ≤ n.primeFactors.card ∧
    Nat.Prime (N - n) ∧ D < N - n ∧ ¬ (N - n) ∣ N)
  let Bad := All.filter (fun n : ℕ => ¬ ((N : ℝ) ^ (9 / 10 : ℝ) < (n : ℝ) ∧ 2 ≤ n.primeFactors.card ∧
    Nat.Prime (N - n) ∧ D < N - n ∧ ¬ (N - n) ∣ N))
  have hsplit_all : ∑ n ∈ All, ArithmeticFunction.vonMangoldt (N - n) * |Dfun N n z| =
      (∑ n ∈ Good, ArithmeticFunction.vonMangoldt (N - n) * |Dfun N n z|) +
      (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt (N - n) * |Dfun N n z|) :=
    (Finset.sum_filter_add_sum_filter_not All _ _).symm
  have hterm_all : ∀ n ∈ All,
      ArithmeticFunction.vonMangoldt (N - n) * |Dfun N n z| ≤
        (2 : ℝ) ^ (K - 1) * Real.log (n.minFac : ℝ) := by
    intro n hn
    obtain ⟨hI, hlen, _⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn2, hnN⟩ := Finset.mem_Ico.mp hI
    have hLam : ArithmeticFunction.vonMangoldt (N - n) ≤ Real.log (N : ℝ) := by
      refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < N - n)) (by exact_mod_cast (by omega : N - n ≤ N))
    have hD_bd := abs_Dfun_le (by omega : 2 ≤ N) hn2 hlen z
    calc
      ArithmeticFunction.vonMangoldt (N - n) * |Dfun N n z|
          ≤ Real.log (N : ℝ) * ((2 : ℝ) ^ (K - 1) * (Real.log (n.minFac : ℝ) / Real.log (N : ℝ))) :=
            mul_le_mul hLam hD_bd (abs_nonneg _) hLpos.le
      _ = (2 : ℝ) ^ (K - 1) * Real.log (n.minFac : ℝ) := by field_simp
  have hterm_logN : ∀ n ∈ All,
      ArithmeticFunction.vonMangoldt (N - n) * |Dfun N n z| ≤ (2 : ℝ) ^ (K - 1) * Real.log (N : ℝ) := by
    intro n hn
    obtain ⟨hI, _, _⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn2, hnN⟩ := Finset.mem_Ico.mp hI
    have hmin_le : n.minFac ≤ N := (Nat.minFac_le (by omega)).trans hnN.le
    have hlog_le : Real.log (n.minFac : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast (Nat.minFac_prime (by omega)).pos) (by exact_mod_cast hmin_le)
    exact (hterm_all n hn).trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  -- Step 1: Bound the Bad sum
  have hBad_le : ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt (N - n) * |Dfun N n z| ≤
      (2 : ℝ) ^ (K - 1) * Real.log (N : ℝ) *
        ((N : ℝ) ^ (9 / 10 : ℝ) + 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.log (N : ℝ) + 1) +
          (N : ℝ) ^ (1 / (10 * (K : ℝ))) + 2 * Real.log (N : ℝ)) := by
    let BadNZ := Bad.filter (fun n => ArithmeticFunction.vonMangoldt (N - n) ≠ 0)
    have hsum_nz : ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt (N - n) * |Dfun N n z| =
        ∑ n ∈ BadNZ, ArithmeticFunction.vonMangoldt (N - n) * |Dfun N n z| := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnnz => ?_
      have h0 : ArithmeticFunction.vonMangoldt (N - n) = 0 := by
        by_contra hne; exact hnnz (Finset.mem_filter.mpr ⟨hn, hne⟩)
      rw [h0, zero_mul]
    rw [hsum_nz]
    let B1 := Finset.Icc 1 ⌊(N : ℝ) ^ (9 / 10 : ℝ)⌋₊
    let B2 := (Finset.Icc 1 N).filter (fun m => ∃ p e : ℕ, Nat.Prime p ∧ 2 ≤ e ∧ m = p ^ e)
    let B3 := B2.image (fun m => N - m)
    let B4 := (Finset.Icc 1 D).image (fun m => N - m)
    let B5 := N.primeFactors.image (fun p => N - p)
    have hBad_cover : BadNZ ⊆ B1 ∪ (B2 ∪ (B3 ∪ (B4 ∪ B5))) := by
      intro n hn
      obtain ⟨hnB, hLam_ne⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnA, hnotGood⟩ := Finset.mem_filter.mp hnB
      obtain ⟨hI, _, hminρ⟩ := Finset.mem_filter.mp hnA
      obtain ⟨hn2, hnN⟩ := Finset.mem_Ico.mp hI
      by_cases h1 : (n : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor h1⟩)
      have h1' : (N : ℝ) ^ (9 / 10 : ℝ) < (n : ℝ) := lt_of_not_ge h1
      by_cases h2 : n.primeFactors.card < 2
      · have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
        have hcard1 : n.primeFactors.card = 1 := by have := Finset.card_pos.mpr hne; omega
        obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
        have hp_mem : p ∈ n.primeFactors := hp_eq ▸ Finset.mem_singleton_self p
        have hp_pr := Nat.prime_of_mem_primeFactors hp_mem
        have hn_eq : n = p ^ (n.factorization p) := by
          have := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
          rw [Finsupp.prod, Nat.support_factorization, hp_eq, Finset.prod_singleton] at this
          exact this.symm
        have he1 : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa using hp_mem))
        have he2 : 2 ≤ n.factorization p := by
          by_contra hlt
          have he_eq1 : n.factorization p = 1 := by omega
          rw [he_eq1, pow_one] at hn_eq
          have hmin_eq : n.minFac = p := by rw [hn_eq]; exact hp_pr.minFac_eq
          have hp_le_910 : (p : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by
            calc (p : ℝ) = (n.minFac : ℝ) := by rw [hmin_eq]
              _ ≤ (N : ℝ) ^ ρ := hminρ
              _ ≤ (N : ℝ) ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
          rw [hn_eq] at h1'
          linarith
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnN.le⟩, p, n.factorization p, hp_pr, he2, hn_eq⟩))
      have h2' : 2 ≤ n.primeFactors.card := by omega
      by_cases h3 : ¬ Nat.Prime (N - n)
      · have hpp : IsPrimePow (N - n) := by
          by_contra hnp
          exact hLam_ne (by simp [ArithmeticFunction.vonMangoldt_apply, hnp])
        obtain ⟨p, e, hp_p, he_pos, hpe⟩ := hpp
        have hp_pr : Nat.Prime p := Nat.prime_iff.mpr hp_p
        have he2 : 2 ≤ e := by
          by_contra hlt
          have he1 : e = 1 := by omega
          rw [he1, pow_one] at hpe
          exact h3 (hpe ▸ hp_pr)
        have hm_mem : N - n ∈ B2 := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          p, e, hp_pr, he2, hpe.symm⟩
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨N - n, hm_mem, Nat.sub_sub_self hnN.le⟩)))
      have h3' : Nat.Prime (N - n) := not_not.mp h3
      by_cases h4 : N - n ≤ D
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨N - n,
            Finset.mem_Icc.mpr ⟨by omega, h4⟩, Nat.sub_sub_self hnN.le⟩))))
      have h4' : D < N - n := by omega
      have h5 : (N - n) ∣ N := by
        by_contra hnd; exact hnotGood ⟨h1', h2', h3', h4', hnd⟩
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨N - n,
          Nat.mem_primeFactors.mpr ⟨h3', h5, by omega⟩, Nat.sub_sub_self hnN.le⟩))))
    have hcard_bad : (BadNZ.card : ℝ) ≤
        (N : ℝ) ^ (9 / 10 : ℝ) + 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.log (N : ℝ) + 1) +
        (N : ℝ) ^ (1 / (10 * (K : ℝ))) + 2 * Real.log (N : ℝ) := by
      have hc1 : (B1.card : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by
        simp only [B1, Nat.card_Icc]; rw [show ⌊(N : ℝ) ^ (9 / 10 : ℝ)⌋₊ + 1 - 1 = ⌊(N : ℝ) ^ (9 / 10 : ℝ)⌋₊ by omega]
        exact Nat.floor_le (by positivity)
      have hc2 : (B2.card : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.log (N : ℝ) + 1) :=
        card_proper_prime_pows_le N hN4
      have hc3 : (B3.card : ℝ) ≤ (B2.card : ℝ) := by exact_mod_cast Finset.card_image_le
      have hc4 : (B4.card : ℝ) ≤ (N : ℝ) ^ (1 / (10 * (K : ℝ))) := by
        have : B4.card ≤ D := Finset.card_image_le.trans (by simp [Nat.card_Icc])
        exact (by exact_mod_cast this : (B4.card : ℝ) ≤ (D : ℝ)).trans hD_le_rpow
      have hc5 : (B5.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
        have h2pow : 2 ^ N.primeFactors.card ≤ N := by
          calc 2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := by rw [Finset.prod_const]
            _ ≤ ∏ p ∈ N.primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
            _ ≤ N := Nat.le_of_dvd (by omega) (prod_primes_dvd_of_all_dvd _
              (fun p hp => Nat.prime_of_mem_primeFactors hp) (fun p hp => Nat.dvd_of_mem_primeFactors hp))
        have h1 := Real.log_le_log (by positivity) (by exact_mod_cast h2pow : (2 : ℝ) ^ N.primeFactors.card ≤ (N : ℝ))
        rw [Real.log_pow] at h1
        have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hc5' : (B5.card : ℝ) ≤ (N.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_image_le
        nlinarith
      have htot_nat : BadNZ.card ≤ B1.card + (B2.card + (B3.card + (B4.card + B5.card))) :=
        (Finset.card_le_card hBad_cover).trans <|
          (Finset.card_union_le _ _).trans <| Nat.add_le_add_left
            ((Finset.card_union_le _ _).trans <| Nat.add_le_add_left
              ((Finset.card_union_le _ _).trans <| Nat.add_le_add_left (Finset.card_union_le _ _) _) _) _
      have htotR : (BadNZ.card : ℝ) ≤ (B1.card : ℝ) + ((B2.card : ℝ) + ((B3.card : ℝ) + ((B4.card : ℝ) + (B5.card : ℝ)))) := by
        exact_mod_cast htot_nat
      linarith
    calc
      ∑ n ∈ BadNZ, ArithmeticFunction.vonMangoldt (N - n) * |Dfun N n z|
          ≤ ∑ _n ∈ BadNZ, (2 : ℝ) ^ (K - 1) * Real.log (N : ℝ) :=
            Finset.sum_le_sum fun n hn => hterm_logN n (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      _ = (BadNZ.card : ℝ) * ((2 : ℝ) ^ (K - 1) * Real.log (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
            have hnn : 0 ≤ (2 : ℝ) ^ (K - 1) * Real.log (N : ℝ) := by positivity
            nlinarith
  -- Step 2: Bound the Good sum via Selberg sieve + sum_r_weight_le
  let Rgood := (Finset.Icc 2 ⌊(N : ℝ) ^ (1 - 9 / (10 * (K : ℝ)))⌋₊).filter (fun r =>
    r.primeFactorsList.length ≤ K - 1 ∧ (r.minFac : ℝ) ≤ (N : ℝ) ^ ρ ∧ Nat.Coprime r N)
  let getQ : ℕ → ℕ := fun n => if h : 2 ≤ n then n.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega)) else 1
  let getR : ℕ → ℕ := fun n => n / getQ n
  have hGood_maps : ∀ n ∈ Good, getR n ∈ Rgood := by
    intro n hn
    obtain ⟨hnA, h910, hcard2, hprNm, hDNm, hndvdN⟩ := Finset.mem_filter.mp hn
    obtain ⟨hI, hlen, hminρ⟩ := Finset.mem_filter.mp hnA
    obtain ⟨hn2, hnN⟩ := Finset.mem_Ico.mp hI
    have hq_def : getQ n = n.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega)) := dif_pos hn2
    set q := getQ n
    have hq_mem : q ∈ n.primeFactors := by rw [hq_def]; exact Finset.max'_mem _ _
    have hq_pr : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
    have hrq : getR n * q = n := Nat.div_mul_cancel hq_dvd
    have hq_gt : (N : ℝ) ^ (9 / (10 * (K : ℝ))) < (q : ℝ) := by
      have h1 : (n : ℝ) ≤ (q : ℝ) ^ K := by
        exact_mod_cast (hq_def.symm ▸ prod_le_max_pow hn2 hlen)
      have h2 : (N : ℝ) ^ (9 / 10 : ℝ) < (q : ℝ) ^ K := lt_of_lt_of_le h910 h1
      have h3 := Real.rpow_lt_rpow (by positivity) h2 (by positivity : 0 < 1 / (K : ℝ))
      rw [← Real.rpow_mul hNpos.le, ← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast hq_pr.pos.le)] at h3
      have hexp1 : (9 / 10 : ℝ) * (1 / (K : ℝ)) = 9 / (10 * (K : ℝ)) := by ring
      have hexp2 : (K : ℝ) * (1 / (K : ℝ)) = 1 := by field_simp
      rwa [hexp1, hexp2, Real.rpow_one] at h3
    have hr_le : getR n ≤ ⌊(N : ℝ) ^ (1 - 9 / (10 * (K : ℝ)))⌋₊ := by
      refine Nat.le_floor ?_
      have h1 : (getR n : ℝ) * (q : ℝ) < (N : ℝ) := by exact_mod_cast (hrq.symm ▸ hnN)
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pr.pos
      have h2 : (getR n : ℝ) < (N : ℝ) / (N : ℝ) ^ (9 / (10 * (K : ℝ))) := by
        calc (getR n : ℝ) < (N : ℝ) / (q : ℝ) := (lt_div_iff₀ hqpos).mpr h1
          _ ≤ (N : ℝ) / (N : ℝ) ^ (9 / (10 * (K : ℝ))) :=
            div_le_div_of_nonneg_left hNpos.le (Real.rpow_pos_of_pos hNpos _) hq_gt.le
      have h3 : (N : ℝ) / (N : ℝ) ^ (9 / (10 * (K : ℝ))) = (N : ℝ) ^ (1 - 9 / (10 * (K : ℝ))) := by
        rw [Real.rpow_sub hNpos, Real.rpow_one]
      linarith
    have hmin_lt_q : n.minFac < q := by
      have hmin_mem : n.minFac ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩
      have hle : n.minFac ≤ q := by rw [hq_def]; exact Finset.le_max' _ _ hmin_mem
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        have hsub : n.primeFactors ⊆ {q} := by
          intro p hp
          rw [Finset.mem_singleton]
          have hp_ge : q ≤ p := heq ▸ Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
            (Nat.dvd_of_mem_primeFactors hp)
          have hp_le : p ≤ q := by rw [hq_def]; exact Finset.le_max' _ _ hp
          omega
        have := (Finset.card_le_card hsub).trans (by simp : ({q} : Finset ℕ).card ≤ 1)
        omega
    have hmin_dvd_r : n.minFac ∣ getR n := by
      have hpr_min : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      have hd : n.minFac ∣ getR n * q := by rw [hrq]; exact Nat.minFac_dvd n
      rcases hpr_min.dvd_mul.mp hd with h | h
      · exact h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hpr_min hq_pr).mp h) hmin_lt_q.ne
    have hr2 : 2 ≤ getR n := by
      have hr0 : getR n ≠ 0 := by intro h0; rw [h0, zero_mul] at hrq; omega
      exact (Nat.minFac_prime (by omega)).two_le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hmin_dvd_r)
    have hr_min_eq : (getR n).minFac = n.minFac := by
      apply le_antisymm
      · exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le hmin_dvd_r
      · exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
          ((Nat.minFac_dvd (getR n)).trans ⟨q, hrq.symm⟩)
    have hr_len : (getR n).primeFactorsList.length ≤ K - 1 := by
      have hperm := Nat.perm_primeFactorsList_mul (by omega : getR n ≠ 0) hq_pr.ne_zero
      rw [hrq] at hperm
      have hle := hperm.length_eq
      rw [List.length_append, Nat.primeFactorsList_prime hq_pr, List.length_singleton] at hle
      omega
    have hr_cop : Nat.Coprime (getR n) N := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      let p := (Nat.gcd (getR n) N).minFac
      have hp_pr : Nat.Prime p := Nat.minFac_prime hne1
      have hp_r : p ∣ getR n := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hp_N : p ∣ N := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      have hp_n : p ∣ n := hp_r.trans ⟨q, hrq.symm⟩
      have hp_sub : p ∣ N - n := Nat.dvd_sub hp_N hp_n
      have hp_eq : p = N - n := (Nat.prime_dvd_prime_iff_eq hp_pr hprNm).mp hp_sub
      exact hndvdN (hp_eq ▸ hp_N)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr2, hr_le⟩, hr_len, hr_min_eq ▸ hminρ, hr_cop⟩
  have hGood_fiber : ∀ r ∈ Rgood,
      ∑ n ∈ Good.filter (fun n => getR n = r), ArithmeticFunction.vonMangoldt (N - n) * |Dfun N n z| ≤
        (2 : ℝ) ^ (K - 1) * Real.log (r.minFac : ℝ) *
          (12 * oddEuler (N * r) * ((N / r : ℕ) : ℝ) / (Real.log (D : ℝ)) ^ 2 + (D : ℝ) ^ 4) := by
    intro r hr
    obtain ⟨hrI, _, _, hrcop⟩ := Finset.mem_filter.mp hr
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hrI).1
    let Qsieve := (Finset.Icc 1 (N / r)).filter (fun q : ℕ =>
      ∀ p ≤ D, Nat.Prime p → ¬ ((p : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ))))
    have hq_maps : ∀ n ∈ Good.filter (fun n => getR n = r), getQ n ∈ Qsieve := by
      intro n hn
      obtain ⟨hnG, hreq⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnA, h910, hcard2, hprNm, hDNm, _⟩ := Finset.mem_filter.mp hnG
      obtain ⟨hI, hlen, _⟩ := Finset.mem_filter.mp hnA
      obtain ⟨hn2, hnN⟩ := Finset.mem_Ico.mp hI
      have hq_def : getQ n = n.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega)) := dif_pos hn2
      set q := getQ n
      have hq_mem : q ∈ n.primeFactors := by rw [hq_def]; exact Finset.max'_mem _ _
      have hq_pr : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
      have hrq : r * q = n := hreq ▸ Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hq_mem)
      have hq_le : q ≤ N / r := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by rw [mul_comm, hrq]; omega)
      have hq_gt_D : D < q := by
        have h1 : (n : ℝ) ≤ (q : ℝ) ^ K := by exact_mod_cast (hq_def.symm ▸ prod_le_max_pow hn2 hlen)
        have h2 : (N : ℝ) ^ (9 / 10 : ℝ) < (q : ℝ) ^ K := lt_of_lt_of_le h910 h1
        have h3 := Real.rpow_lt_rpow (by positivity) h2 (by positivity : 0 < 1 / (K : ℝ))
        rw [← Real.rpow_mul hNpos.le, ← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast hq_pr.pos.le)] at h3
        have hq_gt : (N : ℝ) ^ (9 / (10 * (K : ℝ))) < (q : ℝ) := by
          have e1 : (9 / 10 : ℝ) * (1 / (K : ℝ)) = 9 / (10 * (K : ℝ)) := by ring
          have e2 : (K : ℝ) * (1 / (K : ℝ)) = 1 := by field_simp
          rwa [e1, e2, Real.rpow_one] at h3
        have hD_le : (D : ℝ) ≤ (N : ℝ) ^ (9 / (10 * (K : ℝ))) :=
          hD_le_rpow.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith))
        exact_mod_cast (lt_of_le_of_lt hD_le hq_gt)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.pos, hq_le⟩, fun p hpD hp_pr hdvd => ?_⟩
      rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp_pr)).dvd_or_dvd hdvd with h1 | h2
      · have h1N : p ∣ q := Int.natCast_dvd_natCast.mp h1
        have := (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp h1N
        omega
      · have hsubZ : ((N - n : ℕ) : ℤ) = (N : ℤ) - (r : ℤ) * (q : ℤ) := by
          rw [Nat.cast_sub hnN.le, ← hrq]; push_cast; ring
        rw [← hsubZ] at h2
        have h2N : p ∣ N - n := Int.natCast_dvd_natCast.mp h2
        have := (Nat.prime_dvd_prime_iff_eq hp_pr hprNm).mp h2N
        omega
    have hq_inj : Set.InjOn getQ (↑(Good.filter (fun n => getR n = r)) : Set ℕ) := by
      intro n1 hn1 n2 hn2 hEq
      have hn1_2 : 2 ≤ n1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn1).1).1).1).1
      have hn2_2 : 2 ≤ n2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn2).1).1).1).1
      have hd1 : getQ n1 ∣ n1 := by
        have hdef : getQ n1 = n1.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega)) := dif_pos hn1_2
        rw [hdef]; exact Nat.dvd_of_mem_primeFactors (Finset.max'_mem _ _)
      have hd2 : getQ n2 ∣ n2 := by
        have hdef : getQ n2 = n2.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega)) := dif_pos hn2_2
        rw [hdef]; exact Nat.dvd_of_mem_primeFactors (Finset.max'_mem _ _)
      have h1 : r * getQ n1 = n1 := (Finset.mem_filter.mp hn1).2 ▸ Nat.div_mul_cancel hd1
      have h2 : r * getQ n2 = n2 := (Finset.mem_filter.mp hn2).2 ▸ Nat.div_mul_cancel hd2
      rw [← h1, ← h2, hEq]
    have hcard_fib : ((Good.filter (fun n => getR n = r)).card : ℝ) ≤
        12 * oddEuler (N * r) * ((N / r : ℕ) : ℝ) / (Real.log (D : ℝ)) ^ 2 + (D : ℝ) ^ 4 := by
      have hle_Q : (Good.filter (fun n => getR n = r)).card ≤ Qsieve.card :=
        Finset.card_le_card_of_injOn getQ hq_maps hq_inj
      exact (by exact_mod_cast hle_Q : ((Good.filter (fun n => getR n = r)).card : ℝ) ≤ (Qsieve.card : ℝ)).trans
        (selberg_two_form_upper hNeven (by omega) (by omega) hrcop hD2)
    have hterm_r : ∀ n ∈ Good.filter (fun n => getR n = r),
        ArithmeticFunction.vonMangoldt (N - n) * |Dfun N n z| ≤
          (2 : ℝ) ^ (K - 1) * Real.log (r.minFac : ℝ) := by
      intro n hn
      obtain ⟨hnG, hreq⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnA, _, hcard2, _, _, _⟩ := Finset.mem_filter.mp hnG
      have hn2 : 2 ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hnA).1).1
      have hq_def : getQ n = n.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega)) := dif_pos hn2
      have hq_dvd : getQ n ∣ n := by rw [hq_def]; exact Nat.dvd_of_mem_primeFactors (Finset.max'_mem _ _)
      have hrq : r * getQ n = n := hreq ▸ Nat.div_mul_cancel hq_dvd
      have hq_pr : Nat.Prime (getQ n) := by rw [hq_def]; exact Nat.prime_of_mem_primeFactors (Finset.max'_mem _ _)
      have hmin_lt_q : n.minFac < getQ n := by
        have hmin_mem : n.minFac ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩
        have hle : n.minFac ≤ getQ n := by rw [hq_def]; exact Finset.le_max' _ _ hmin_mem
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          have hsub : n.primeFactors ⊆ {getQ n} := by
            intro p hp; rw [Finset.mem_singleton]
            have hp_ge : getQ n ≤ p := heq ▸ Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
              (Nat.dvd_of_mem_primeFactors hp)
            have hp_le : p ≤ getQ n := by rw [hq_def]; exact Finset.le_max' _ _ hp
            omega
          have := (Finset.card_le_card hsub).trans (by simp : ({getQ n} : Finset ℕ).card ≤ 1)
          omega
      have hmin_dvd_r : n.minFac ∣ r := by
        have hd : n.minFac ∣ r * getQ n := by rw [hrq]; exact Nat.minFac_dvd n
        rcases (Nat.minFac_prime (by omega)).dvd_mul.mp hd with h | h
        · exact h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime (by omega)) hq_pr).mp h) hmin_lt_q.ne
      have hmin_eq : r.minFac = n.minFac := le_antisymm
        (Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le hmin_dvd_r)
        (Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le ((Nat.minFac_dvd r).trans ⟨getQ n, hrq.symm⟩))
      rw [hmin_eq]
      exact hterm_all n hnA
    calc
      ∑ n ∈ Good.filter (fun n => getR n = r), ArithmeticFunction.vonMangoldt (N - n) * |Dfun N n z|
          ≤ ∑ _n ∈ Good.filter (fun n => getR n = r), (2 : ℝ) ^ (K - 1) * Real.log (r.minFac : ℝ) :=
            Finset.sum_le_sum hterm_r
      _ = ((Good.filter (fun n => getR n = r)).card : ℝ) * ((2 : ℝ) ^ (K - 1) * Real.log (r.minFac : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (12 * oddEuler (N * r) * ((N / r : ℕ) : ℝ) / (Real.log (D : ℝ)) ^ 2 + (D : ℝ) ^ 4) *
            ((2 : ℝ) ^ (K - 1) * Real.log (r.minFac : ℝ)) := by
            refine mul_le_mul_of_nonneg_right hcard_fib ?_
            exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (Nat.minFac_prime (by omega)).one_lt.le))
      _ = _ := by ring
  have hGood_le : ∑ n ∈ Good, ArithmeticFunction.vonMangoldt (N - n) * |Dfun N n z| ≤
      Cmain * ρ * (1 + Real.log (1 / ρ)) ^ (K - 2) * Sfun N * (N : ℝ) / Real.log (N : ℝ) +
      (2 : ℝ) ^ (K - 1) * Real.log (N : ℝ) * (N : ℝ) ^ (1 - 1 / (2 * (K : ℝ))) := by
    rw [← Finset.sum_fiberwise_of_maps_to hGood_maps]
    have hsum1 := Finset.sum_le_sum hGood_fiber
    have hsplit_r : ∑ r ∈ Rgood, (2 : ℝ) ^ (K - 1) * Real.log (r.minFac : ℝ) *
          (12 * oddEuler (N * r) * ((N / r : ℕ) : ℝ) / (Real.log (D : ℝ)) ^ 2 + (D : ℝ) ^ 4) =
        (∑ r ∈ Rgood, (2 : ℝ) ^ (K - 1) * Real.log (r.minFac : ℝ) *
          (12 * oddEuler (N * r) * ((N / r : ℕ) : ℝ) / (Real.log (D : ℝ)) ^ 2)) +
        (∑ r ∈ Rgood, (2 : ℝ) ^ (K - 1) * Real.log (r.minFac : ℝ) * (D : ℝ) ^ 4) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hmain_r : ∑ r ∈ Rgood, (2 : ℝ) ^ (K - 1) * Real.log (r.minFac : ℝ) *
          (12 * oddEuler (N * r) * ((N / r : ℕ) : ℝ) / (Real.log (D : ℝ)) ^ 2) ≤
        Cmain * ρ * (1 + Real.log (1 / ρ)) ^ (K - 2) * Sfun N * (N : ℝ) / Real.log (N : ℝ) := by
      have hterm_main : ∀ r ∈ Rgood,
          (2 : ℝ) ^ (K - 1) * Real.log (r.minFac : ℝ) *
            (12 * oddEuler (N * r) * ((N / r : ℕ) : ℝ) / (Real.log (D : ℝ)) ^ 2) ≤
          ((2 : ℝ) ^ (K - 1) * 4800 * (K : ℝ) ^ 2 * (2 : ℝ) ^ K * Sfun N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) *
            (Real.log (r.minFac : ℝ) / (r : ℝ)) := by
        intro r hr
        obtain ⟨hrI, hrlen, _, _⟩ := Finset.mem_filter.mp hr
        have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hrI).1
        have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        have hoe_bd : oddEuler (N * r) ≤ Sfun N * (2 : ℝ) ^ K := by
          calc oddEuler (N * r) ≤ oddEuler N * oddEuler r := oddEuler_le_mul N r (by omega) (by omega)
            _ ≤ Sfun N * (2 : ℝ) ^ K := by
              refine mul_le_mul (oddEuler_le_Sfun N) ?_ (oddEuler_pos r).le (le_trans zero_le_one (one_le_Sfun N))
              exact (oddEuler_le_two_pow r).trans (pow_le_pow_right₀ (by norm_num) (by omega))
        have hdiv_le : ((N / r : ℕ) : ℝ) ≤ (N : ℝ) / (r : ℝ) := by
          rw [le_div_iff₀ hrpos]; exact_mod_cast Nat.div_mul_le_self N r
        have hlogD_sq : (Real.log (N : ℝ)) ^ 2 / (400 * (K : ℝ) ^ 2) ≤ (Real.log (D : ℝ)) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hlogD_ge 2
          have h2 : (Real.log (N : ℝ) / (20 * (K : ℝ))) ^ 2 = (Real.log (N : ℝ)) ^ 2 / (400 * (K : ℝ) ^ 2) := by ring
          linarith
        have hinv_logD : 1 / (Real.log (D : ℝ)) ^ 2 ≤ 400 * (K : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
          have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 400 * (K : ℝ) ^ 2)).mp hlogD_sq
          linarith
        have hlogmin_nn : 0 ≤ Real.log (r.minFac : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (Nat.minFac_prime (by omega)).one_lt.le)
        have hSnn : 0 ≤ Sfun N := le_trans zero_le_one (one_le_Sfun N)
        have h1 : 12 * oddEuler (N * r) * ((N / r : ℕ) : ℝ) / (Real.log (D : ℝ)) ^ 2 ≤
            4800 * (K : ℝ) ^ 2 * (2 : ℝ) ^ K * Sfun N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 / (r : ℝ) := by
          calc 12 * oddEuler (N * r) * ((N / r : ℕ) : ℝ) / (Real.log (D : ℝ)) ^ 2
              = (12 * oddEuler (N * r) * ((N / r : ℕ) : ℝ)) * (1 / (Real.log (D : ℝ)) ^ 2) := by ring
            _ ≤ (12 * (Sfun N * (2 : ℝ) ^ K) * ((N : ℝ) / (r : ℝ))) * (400 * (K : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
                refine mul_le_mul ?_ hinv_logD (by positivity) (by positivity)
                refine mul_le_mul ?_ hdiv_le (Nat.cast_nonneg _) (by positivity)
                exact mul_le_mul_of_nonneg_left hoe_bd (by norm_num)
            _ = _ := by ring
        calc
          (2 : ℝ) ^ (K - 1) * Real.log (r.minFac : ℝ) * (12 * oddEuler (N * r) * ((N / r : ℕ) : ℝ) / (Real.log (D : ℝ)) ^ 2)
              ≤ (2 : ℝ) ^ (K - 1) * Real.log (r.minFac : ℝ) *
                  (4800 * (K : ℝ) ^ 2 * (2 : ℝ) ^ K * Sfun N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 / (r : ℝ)) :=
                mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity) hlogmin_nn)
          _ = _ := by ring
      have hRgood_sub : Rgood ⊆ (Finset.Icc 2 N).filter
          (fun r => r.primeFactorsList.length ≤ K - 1 ∧ (r.minFac : ℝ) ≤ (N : ℝ) ^ ρ) := by
        intro r hr
        obtain ⟨hrI, hrlen, hrmin, _⟩ := Finset.mem_filter.mp hr
        obtain ⟨hr2, hrle⟩ := Finset.mem_Icc.mp hrI
        have hrN : r ≤ N := by
          have h1 : (r : ℝ) ≤ (N : ℝ) ^ (1 - 9 / (10 * (K : ℝ))) := (Nat.le_floor_iff (by positivity)).mp hrle
          have h2 : (N : ℝ) ^ (1 - 9 / (10 * (K : ℝ))) ≤ (N : ℝ) := by
            calc _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (sub_le_self 1 (by positivity))
              _ = (N : ℝ) := Real.rpow_one _
          exact_mod_cast h1.trans h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr2, hrN⟩, hrlen, hrmin⟩
      have hsumR_bd : ∑ r ∈ Rgood, Real.log (r.minFac : ℝ) / (r : ℝ) ≤
          Cr * ρ * Real.log (N : ℝ) * (1 + Real.log (1 / ρ)) ^ (K - 2) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hRgood_sub fun r hr _ => ?_).trans (hRbd N ρ hN4 hρpos hρle)
        have hr2 : 2 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.minFac_prime (by omega)).one_lt.le)) (Nat.cast_nonneg _)
      have hSnn : 0 ≤ Sfun N := le_trans zero_le_one (one_le_Sfun N)
      calc
        ∑ r ∈ Rgood, _ ≤ ∑ r ∈ Rgood,
            ((2 : ℝ) ^ (K - 1) * 4800 * (K : ℝ) ^ 2 * (2 : ℝ) ^ K * Sfun N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) *
              (Real.log (r.minFac : ℝ) / (r : ℝ)) := Finset.sum_le_sum hterm_main
        _ = ((2 : ℝ) ^ (K - 1) * 4800 * (K : ℝ) ^ 2 * (2 : ℝ) ^ K * Sfun N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) *
              ∑ r ∈ Rgood, Real.log (r.minFac : ℝ) / (r : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ ((2 : ℝ) ^ (K - 1) * 4800 * (K : ℝ) ^ 2 * (2 : ℝ) ^ K * Sfun N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) *
              (Cr * ρ * Real.log (N : ℝ) * (1 + Real.log (1 / ρ)) ^ (K - 2)) :=
            mul_le_mul_of_nonneg_left hsumR_bd (by positivity)
        _ = Cmain * ρ * (1 + Real.log (1 / ρ)) ^ (K - 2) * Sfun N * (N : ℝ) / Real.log (N : ℝ) := by
            dsimp only [Cmain]; field_simp
    have herr_r : ∑ r ∈ Rgood, (2 : ℝ) ^ (K - 1) * Real.log (r.minFac : ℝ) * (D : ℝ) ^ 4 ≤
        (2 : ℝ) ^ (K - 1) * Real.log (N : ℝ) * (N : ℝ) ^ (1 - 1 / (2 * (K : ℝ))) := by
      have hD4 : (D : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / (10 * (K : ℝ))) := by
        calc (D : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / (10 * (K : ℝ)))) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg D) hD_le_rpow 4
          _ = (N : ℝ) ^ (4 / (10 * (K : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
      have hRcard : (Rgood.card : ℝ) ≤ (N : ℝ) ^ (1 - 9 / (10 * (K : ℝ))) := by
        have h1 : Rgood.card ≤ ⌊(N : ℝ) ^ (1 - 9 / (10 * (K : ℝ)))⌋₊ :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [Nat.card_Icc])
        exact (by exact_mod_cast h1 : (Rgood.card : ℝ) ≤ (⌊(N : ℝ) ^ (1 - 9 / (10 * (K : ℝ)))⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))
      have hterm_e : ∀ r ∈ Rgood, (2 : ℝ) ^ (K - 1) * Real.log (r.minFac : ℝ) * (D : ℝ) ^ 4 ≤
          (2 : ℝ) ^ (K - 1) * Real.log (N : ℝ) * (N : ℝ) ^ (4 / (10 * (K : ℝ))) := by
        intro r hr
        have hrI := (Finset.mem_filter.mp hr).1
        have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hrI).1
        have hrN : r ≤ N := by
          have h1 : (r : ℝ) ≤ (N : ℝ) ^ (1 - 9 / (10 * (K : ℝ))) :=
            (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hrI).2
          have h2 : (N : ℝ) ^ (1 - 9 / (10 * (K : ℝ))) ≤ (N : ℝ) := by
            calc _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (sub_le_self 1 (by positivity))
              _ = (N : ℝ) := Real.rpow_one _
          exact_mod_cast h1.trans h2
        have hlogmin : Real.log (r.minFac : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by exact_mod_cast (Nat.minFac_prime (by omega)).pos)
            (by exact_mod_cast (Nat.minFac_le (by omega)).trans hrN)
        have hlogmin_nn : 0 ≤ Real.log (r.minFac : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (Nat.minFac_prime (by omega)).one_lt.le)
        refine mul_le_mul (mul_le_mul_of_nonneg_left hlogmin (by positivity)) hD4 (by positivity) (by positivity)
      calc
        ∑ r ∈ Rgood, _ ≤ ∑ _r ∈ Rgood, (2 : ℝ) ^ (K - 1) * Real.log (N : ℝ) * (N : ℝ) ^ (4 / (10 * (K : ℝ))) :=
          Finset.sum_le_sum hterm_e
        _ = (Rgood.card : ℝ) * ((2 : ℝ) ^ (K - 1) * Real.log (N : ℝ) * (N : ℝ) ^ (4 / (10 * (K : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) ^ (1 - 9 / (10 * (K : ℝ))) *
              ((2 : ℝ) ^ (K - 1) * Real.log (N : ℝ) * (N : ℝ) ^ (4 / (10 * (K : ℝ)))) :=
          mul_le_mul_of_nonneg_right hRcard (by positivity)
        _ = (2 : ℝ) ^ (K - 1) * Real.log (N : ℝ) *
              ((N : ℝ) ^ (1 - 9 / (10 * (K : ℝ))) * (N : ℝ) ^ (4 / (10 * (K : ℝ)))) := by ring
        _ = (2 : ℝ) ^ (K - 1) * Real.log (N : ℝ) * (N : ℝ) ^ (1 - 1 / (2 * (K : ℝ))) := by
          rw [← Real.rpow_add hNpos]
          congr 2; field_simp; ring
    linarith
  -- Step 3: Absorb all error terms into 1 * ρ * (1 + log(1/ρ))^(K-2) * Sfun N * N / log N
  have herr_absorb := err_absorb_bound hK hN4 hρpos hρle hN_pow80
  rw [hsplit_all]
  have hfinal_eq : (Cmain + 1) * ρ * (1 + Real.log (1 / ρ)) ^ (K - 2) * Sfun N * (N : ℝ) / Real.log (N : ℝ) =
      Cmain * ρ * (1 + Real.log (1 / ρ)) ^ (K - 2) * Sfun N * (N : ℝ) / Real.log (N : ℝ) +
      ρ * (1 + Real.log (1 / ρ)) ^ (K - 2) * Sfun N * (N : ℝ) / Real.log (N : ℝ) := by ring
  rw [hfinal_eq]
  linarith

end AlpogeAquilaHingeAux

theorem Conjectures.Goldbach.AlpogeAquilaHingeSmallFactorBoundedRank : (by
  classical
  exact
    let S := fun N : ℕ =>
      2 * (∏' p : Nat.Primes, if 2 < p.1 then 1 - 1/((p.1 : ℝ)-1)^2 else 1) *
        (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2))
    let D := fun (N n : ℕ) (z : ℝ) =>
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        max 0 (z - Real.log d / Real.log N)
    ∀ K : ℕ, 2 ≤ K → ∃ C : ℝ, 0 < C ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ (1/100 : ℝ) →
        ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
          ∀ z : ℝ, (1/100 : ℝ) ≤ z → z ≤ (99/100 : ℝ) →
          (∑ n ∈ (Finset.Ico 2 N).filter (fun n =>
              n.primeFactorsList.length ≤ K ∧ (n.minFac : ℝ) ≤ (N : ℝ)^ρ),
            ArithmeticFunction.vonMangoldt (N-n) * |D N n z|)
          ≤ C * ρ * (1 + Real.log (1/ρ))^(K-2) * S N * (N : ℝ) / Real.log N) :=
  AlpogeAquilaHingeAux.main_bound
