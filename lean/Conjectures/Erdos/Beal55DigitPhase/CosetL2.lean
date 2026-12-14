import Mathlib
import Conjectures.Erdos.Beal55DigitPhase.FourierDigits

open scoped BigOperators
open Finset

/- Adapted from Conjectures.Goldbach.MauduitRivat2010SumOfDigitsPrimesGelfond
   in goldbach-proofs at 9fa89c4cdf73341c84acc2a7f45eef5346152ebf (Apache-2.0).
   Renamed the namespace and adjusted module references for this proof. -/
namespace BealDigitMR

noncomputable section

private def primePowSum (q : ℕ) (α : ℝ) (p e r M : ℕ) (θ : ℝ) : ℝ :=
  ∑ y ∈ range (r ^ M), ‖fHatR q α M ((p ^ (e * M) : ℕ) * ((y : ℝ) + θ))‖ ^ 2

private lemma primePowSum_continuous {q p e r : ℕ} (hq : 2 ≤ q) (α : ℝ) (M : ℕ) :
    Continuous (primePowSum q α p e r M) := by
  unfold primePowSum
  refine continuous_sum_finset (range (r ^ M)) _ fun y _ => ?_
  have heq : (fun θ : ℝ => ‖fHatR q α M ((p ^ (e * M) : ℕ) * ((y : ℝ) + θ))‖ ^ 2) =
      fun θ : ℝ => (∏ j ∈ range M, phiDigit q α (((p ^ (e * M) : ℕ) * ((y : ℝ) + θ)) / (q ^ (j + 1) : ℝ))) ^ 2 := by
    ext θ; rw [norm_fHatR_eq_prod_phi hq]
  rw [heq]
  exact (continuous_prod_finset (range M) _ fun j _ => (continuous_phiDigit q α).comp (by fun_prop)).pow 2

private lemma primePowSum_periodic {q p e r : ℕ} (hq : 2 ≤ q) (hq_eq : q = p ^ e * r)
    (hr : 0 < r) (α : ℝ) (M : ℕ) (θ : ℝ) :
    primePowSum q α p e r M (θ + 1) = primePowSum q α p e r M θ := by
  unfold primePowSum
  have hpos : 0 < r ^ M := pow_pos hr M
  have hrM : r ^ M = (r ^ M - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  have hsplit1 :
      ∑ y ∈ range (r ^ M), ‖fHatR q α M ((p ^ (e * M) : ℕ) * ((y : ℝ) + (θ + 1)))‖ ^ 2 =
      (∑ y ∈ range (r ^ M - 1), ‖fHatR q α M ((p ^ (e * M) : ℕ) * (((y + 1 : ℕ) : ℝ) + θ))‖ ^ 2) +
        ‖fHatR q α M ((p ^ (e * M) : ℕ) * (((r ^ M : ℕ) : ℝ) + θ))‖ ^ 2 := by
    conv_lhs => rw [hrM, Finset.sum_range_succ]
    have hA : ∑ y ∈ range (r ^ M - 1), ‖fHatR q α M ((p ^ (e * M) : ℕ) * ((y : ℝ) + (θ + 1)))‖ ^ 2 =
        ∑ y ∈ range (r ^ M - 1), ‖fHatR q α M ((p ^ (e * M) : ℕ) * (((y + 1 : ℕ) : ℝ) + θ))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      have harg : ((p ^ (e * M) : ℕ) : ℝ) * ((y : ℝ) + (θ + 1)) =
          ((p ^ (e * M) : ℕ) : ℝ) * (((y + 1 : ℕ) : ℝ) + θ) := by push_cast; ring
      rw [harg]
    have hB : ‖fHatR q α M ((p ^ (e * M) : ℕ) * (((r ^ M - 1 : ℕ) : ℝ) + (θ + 1)))‖ ^ 2 =
        ‖fHatR q α M ((p ^ (e * M) : ℕ) * (((r ^ M : ℕ) : ℝ) + θ))‖ ^ 2 := by
      have harg : ((p ^ (e * M) : ℕ) : ℝ) * (((r ^ M - 1 : ℕ) : ℝ) + (θ + 1)) =
          ((p ^ (e * M) : ℕ) : ℝ) * (((r ^ M : ℕ) : ℝ) + θ) := by rw [hrM]; push_cast; ring
      rw [harg]
    rw [hA, hB]
  have hsplit2 :
      ∑ y ∈ range (r ^ M), ‖fHatR q α M ((p ^ (e * M) : ℕ) * ((y : ℝ) + θ))‖ ^ 2 =
      ‖fHatR q α M ((p ^ (e * M) : ℕ) * (((0 : ℕ) : ℝ) + θ))‖ ^ 2 +
        ∑ y ∈ range (r ^ M - 1), ‖fHatR q α M ((p ^ (e * M) : ℕ) * (((y + 1 : ℕ) : ℝ) + θ))‖ ^ 2 := by
    conv_lhs => rw [hrM, Finset.sum_range_succ']
    ring
  have hend : ‖fHatR q α M ((p ^ (e * M) : ℕ) * (((r ^ M : ℕ) : ℝ) + θ))‖ =
      ‖fHatR q α M ((p ^ (e * M) : ℕ) * (((0 : ℕ) : ℝ) + θ))‖ := by
    rw [norm_fHatR_eq_prod_phi hq, norm_fHatR_eq_prod_phi hq]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjlt : j < M := Finset.mem_range.mp hj
    have hqRne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpowne : (q ^ (j + 1) : ℝ) ≠ 0 := pow_ne_zero _ hqRne
    have hprod_eq : p ^ (e * M) * r ^ M = q ^ M := by
      rw [hq_eq, mul_pow, ← pow_mul]
    have hexp : q ^ M = q ^ (M - (j + 1)) * q ^ (j + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have harg : ((p ^ (e * M) : ℕ) : ℝ) * (((r ^ M : ℕ) : ℝ) + θ) / (q ^ (j + 1) : ℝ) =
        ((p ^ (e * M) : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + θ) / (q ^ (j + 1) : ℝ) +
          ((q ^ (M - (j + 1)) : ℕ) : ℤ) := by
      have hcast : ((p ^ (e * M) : ℕ) : ℝ) * ((r ^ M : ℕ) : ℝ) = ((q ^ (M - (j + 1)) : ℕ) : ℝ) * (q ^ (j + 1) : ℝ) := by
        have : p ^ (e * M) * r ^ M = q ^ (M - (j + 1)) * q ^ (j + 1) := hprod_eq.trans hexp
        exact_mod_cast this
      simp only [Nat.cast_pow] at hcast
      push_cast
      field_simp [hpowne]
      linarith
    rw [harg, phiDigit_periodic]
  rw [hsplit1, hsplit2, hend, add_comm]

private lemma primePowSum_periodic_int {q p e r : ℕ} (hq : 2 ≤ q) (hq_eq : q = p ^ e * r)
    (hr : 0 < r) (α : ℝ) (M : ℕ) (θ : ℝ) (k : ℤ) :
    primePowSum q α p e r M (θ + k) = primePowSum q α p e r M θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h : θ + ((n : ℤ) + 1 : ℤ) = (θ + (n : ℤ)) + 1 := by push_cast; ring
    rw [h, primePowSum_periodic hq hq_eq hr, ih]
  | pred n ih =>
    have h : θ + (-(n : ℤ) : ℤ) = (θ + (-(n : ℤ) - 1 : ℤ)) + 1 := by push_cast; ring
    have h2 := primePowSum_periodic hq hq_eq hr α M (θ + (-(n : ℤ) - 1 : ℤ))
    rw [← h] at h2
    exact h2.symm.trans ih

private lemma primePowSum_eq_poisson {q p e r : ℕ} (hq : 2 ≤ q) (hq_eq : q = p ^ e * r)
    (hp : 0 < p) (hr : 0 < r) (α : ℝ) (M : ℕ) (θ : ℝ) :
    primePowSum q α p e r M θ =
      ((1 : ℝ) / ((r ^ M : ℕ) : ℝ)) *
        ∑ a ∈ range (r ^ M),
          ‖((1 : ℂ) / ((p ^ (e * M) : ℕ) : ℂ)) *
            ∑ b ∈ range (p ^ (e * M)), fDigit q α (b * r ^ M + a) * eAdd (-(b : ℝ) * θ)‖ ^ 2 := by
  set U := p ^ (e * M)
  set W := r ^ M
  have hUpos : 0 < U := pow_pos hp _
  have hWpos : 0 < W := pow_pos hr _
  have hQeq : q ^ M = U * W := by rw [hq_eq, mul_pow, ← pow_mul]
  have hURne : (U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hUpos)
  have hWRne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hWpos)
  have hUCne : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hUpos)
  have hWCne : (W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hWpos)
  have hC :
      ((primePowSum q α p e r M θ : ℝ) : ℂ) =
      ((1 : ℂ) / (W : ℂ)) *
        ∑ a ∈ range W,
          ((‖((1 : ℂ) / (U : ℂ)) *
            ∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖ ^ 2 : ℝ) : ℂ) := by
    unfold primePowSum
    push_cast
    have hL : ∀ y ∈ range W,
        ((‖fHatR q α M ((U : ℕ) * ((y : ℝ) + θ))‖ : ℂ) ^ 2) =
        ((1 : ℂ) / (((U : ℂ) * (W : ℂ)) ^ 2)) *
          ∑ n₁ ∈ range (U * W), ∑ n₂ ∈ range (U * W),
            (fDigit q α n₁ * star (fDigit q α n₂) * eAdd (-θ * ((n₁ : ℤ) - (n₂ : ℤ) : ℝ) / (W : ℝ))) *
              eAdd ((((n₂ : ℤ) - (n₁ : ℤ) : ℤ) : ℝ) * (y : ℝ) / (W : ℝ)) := by
      intro y _
      have hsq : ((‖fHatR q α M ((U : ℕ) * ((y : ℝ) + θ))‖ : ℂ) ^ 2) =
          fHatR q α M ((U : ℕ) * ((y : ℝ) + θ)) * star (fHatR q α M ((U : ℕ) * ((y : ℝ) + θ))) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
      rw [hsq]
      unfold fHatR
      have hcast_qM : ((q ^ M : ℕ) : ℝ) = (U : ℝ) * (W : ℝ) := by exact_mod_cast hQeq
      have hcast_qMC : ((q ^ M : ℕ) : ℂ) = (U : ℂ) * (W : ℂ) := by exact_mod_cast hQeq
      simp only [Nat.cast_pow] at hcast_qM hcast_qMC
      rw [hQeq, hcast_qM, hcast_qMC, star_mul', Complex.star_def, map_div₀, map_one, map_mul,
        Complex.conj_natCast, Complex.conj_natCast, map_sum]
      have hmul :
          (1 : ℂ) / ((U : ℂ) * (W : ℂ)) *
              (∑ n₁ ∈ range (U * W),
                fDigit q α n₁ * eAdd (-((U : ℕ) * ((y : ℝ) + θ)) * (n₁ : ℝ) / ((U : ℝ) * (W : ℝ)))) *
            (((1 : ℂ) / ((U : ℂ) * (W : ℂ))) *
              (∑ n₂ ∈ range (U * W),
                (starRingEnd ℂ) (fDigit q α n₂ *
                  eAdd (-((U : ℕ) * ((y : ℝ) + θ)) * (n₂ : ℝ) / ((U : ℝ) * (W : ℝ)))))) =
          ((1 : ℂ) / (((U : ℂ) * (W : ℂ)) ^ 2)) *
            ∑ n₁ ∈ range (U * W), ∑ n₂ ∈ range (U * W),
              (fDigit q α n₁ * eAdd (-((U : ℕ) * ((y : ℝ) + θ)) * (n₁ : ℝ) / ((U : ℝ) * (W : ℝ)))) *
                (starRingEnd ℂ) (fDigit q α n₂ *
                  eAdd (-((U : ℕ) * ((y : ℝ) + θ)) * (n₂ : ℝ) / ((U : ℝ) * (W : ℝ)))) := by
        have hdist :
            (∑ n₁ ∈ range (U * W),
                fDigit q α n₁ * eAdd (-((U : ℕ) * ((y : ℝ) + θ)) * (n₁ : ℝ) / ((U : ℝ) * (W : ℝ)))) *
              (∑ n₂ ∈ range (U * W),
                (starRingEnd ℂ) (fDigit q α n₂ *
                  eAdd (-((U : ℕ) * ((y : ℝ) + θ)) * (n₂ : ℝ) / ((U : ℝ) * (W : ℝ))))) =
            ∑ n₁ ∈ range (U * W), ∑ n₂ ∈ range (U * W),
              (fDigit q α n₁ * eAdd (-((U : ℕ) * ((y : ℝ) + θ)) * (n₁ : ℝ) / ((U : ℝ) * (W : ℝ)))) *
                (starRingEnd ℂ) (fDigit q α n₂ *
                  eAdd (-((U : ℕ) * ((y : ℝ) + θ)) * (n₂ : ℝ) / ((U : ℝ) * (W : ℝ)))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n₁ _ => Finset.mul_sum _ _ _
        calc _ = ((1 : ℂ) / (((U : ℂ) * (W : ℂ)) ^ 2)) *
              ((∑ n₁ ∈ range (U * W),
                  fDigit q α n₁ * eAdd (-((U : ℕ) * ((y : ℝ) + θ)) * (n₁ : ℝ) / ((U : ℝ) * (W : ℝ)))) *
                (∑ n₂ ∈ range (U * W),
                  (starRingEnd ℂ) (fDigit q α n₂ *
                    eAdd (-((U : ℕ) * ((y : ℝ) + θ)) * (n₂ : ℝ) / ((U : ℝ) * (W : ℝ)))))) := by ring
          _ = _ := by rw [hdist]
      rw [hmul]
      refine congrArg (fun z : ℂ => ((1 : ℂ) / (((U : ℂ) * (W : ℂ)) ^ 2)) * z) ?_
      refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
      rw [map_mul]
      have hst : (starRingEnd ℂ) (eAdd (-((U : ℕ) * ((y : ℝ) + θ)) * (n₂ : ℝ) / ((U : ℝ) * (W : ℝ)))) =
          eAdd (-(-((U : ℕ) * ((y : ℝ) + θ)) * (n₂ : ℝ) / ((U : ℝ) * (W : ℝ)))) := star_eAdd _
      rw [hst]
      have hreorder :
          fDigit q α n₁ * eAdd (-((U : ℕ) * ((y : ℝ) + θ)) * (n₁ : ℝ) / ((U : ℝ) * (W : ℝ))) *
            ((starRingEnd ℂ) (fDigit q α n₂) *
              eAdd (-(-((U : ℕ) * ((y : ℝ) + θ)) * (n₂ : ℝ) / ((U : ℝ) * (W : ℝ))))) =
          fDigit q α n₁ * star (fDigit q α n₂) *
            (eAdd (-((U : ℕ) * ((y : ℝ) + θ)) * (n₁ : ℝ) / ((U : ℝ) * (W : ℝ))) *
              eAdd (-(-((U : ℕ) * ((y : ℝ) + θ)) * (n₂ : ℝ) / ((U : ℝ) * (W : ℝ))))) := by
        simp only [Complex.star_def]; ring
      rw [hreorder, ← eAdd_add]
      have harg_eq : -((U : ℕ) * ((y : ℝ) + θ)) * (n₁ : ℝ) / ((U : ℝ) * (W : ℝ)) +
          -(-((U : ℕ) * ((y : ℝ) + θ)) * (n₂ : ℝ) / ((U : ℝ) * (W : ℝ))) =
        (-θ * ((n₁ : ℤ) - (n₂ : ℤ) : ℝ) / (W : ℝ)) +
          ((((n₂ : ℤ) - (n₁ : ℤ) : ℤ) : ℝ) * (y : ℝ) / (W : ℝ)) := by
        push_cast
        field_simp [hURne, hWRne]
        ring
      rw [harg_eq, eAdd_add]
      simp only [Complex.star_def]
      ring
    have hrew_L :
        ∑ y ∈ range (r ^ M), ((‖fHatR q α M ((p : ℝ) ^ (e * M) * ((y : ℝ) + θ))‖ : ℂ) ^ 2) =
        ∑ y ∈ range W, ((‖fHatR q α M ((U : ℕ) * ((y : ℝ) + θ))‖ : ℂ) ^ 2) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [U, Nat.cast_pow]
    rw [hrew_L, Finset.sum_congr rfl hL, ← Finset.mul_sum, Finset.sum_comm]
    have hswap2 :
        ∑ n₁ ∈ range (U * W), ∑ y ∈ range W, ∑ n₂ ∈ range (U * W),
          (fDigit q α n₁ * star (fDigit q α n₂) * eAdd (-θ * ((n₁ : ℤ) - (n₂ : ℤ) : ℝ) / (W : ℝ))) *
            eAdd ((((n₂ : ℤ) - (n₁ : ℤ) : ℤ) : ℝ) * (y : ℝ) / (W : ℝ)) =
        ∑ n₁ ∈ range (U * W), ∑ n₂ ∈ range (U * W),
          (fDigit q α n₁ * star (fDigit q α n₂) * eAdd (-θ * ((n₁ : ℤ) - (n₂ : ℤ) : ℝ) / (W : ℝ))) *
            (if (W : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)) then (W : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      rw [← Finset.mul_sum, sum_eAdd_div_eq_ite W hWpos ((n₂ : ℤ) - (n₁ : ℤ))]
    rw [hswap2]
    -- Reindex n₁ = b₁ * W + a₁, n₂ = b₂ * W + a₂
    rw [sum_range_mul U W]
    have hinner_b1 :
        ∑ b₁ ∈ range U, ∑ a₁ ∈ range W, ∑ n₂ ∈ range (U * W),
          (fDigit q α (b₁ * W + a₁) * star (fDigit q α n₂) *
            eAdd (-θ * (((b₁ * W + a₁ : ℕ) : ℤ) - (n₂ : ℤ) : ℝ) / (W : ℝ))) *
            (if (W : ℤ) ∣ ((n₂ : ℤ) - ((b₁ * W + a₁ : ℕ) : ℤ)) then (W : ℂ) else 0) =
        (W : ℂ) * ∑ a ∈ range W,
          (∑ b₁ ∈ range U, fDigit q α (b₁ * W + a) * eAdd (-(b₁ : ℝ) * θ)) *
            star (∑ b₂ ∈ range U, fDigit q α (b₂ * W + a) * eAdd (-(b₂ : ℝ) * θ)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have halt : a < W := Finset.mem_range.mp ha
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [sum_range_mul U W, Finset.sum_comm]
      have hcond : ∀ a₂ ∈ range W,
          ∑ b₂ ∈ range U,
            (fDigit q α (b₁ * W + a) * star (fDigit q α (b₂ * W + a₂)) *
              eAdd (-θ * (((b₁ * W + a : ℕ) : ℤ) - ((b₂ * W + a₂ : ℕ) : ℤ) : ℝ) / (W : ℝ))) *
              (if (W : ℤ) ∣ (((b₂ * W + a₂ : ℕ) : ℤ) - ((b₁ * W + a : ℕ) : ℤ)) then (W : ℂ) else 0) =
          if a₂ = a then
            (W : ℂ) * ((fDigit q α (b₁ * W + a) * eAdd (-(b₁ : ℝ) * θ)) *
              star (∑ b₂ ∈ range U, fDigit q α (b₂ * W + a) * eAdd (-(b₂ : ℝ) * θ)))
          else 0 := by
        intro a₂ ha₂
        have ha₂lt : a₂ < W := Finset.mem_range.mp ha₂
        have hdvd_iff : ∀ b₂ : ℕ,
            (W : ℤ) ∣ (((b₂ * W + a₂ : ℕ) : ℤ) - ((b₁ * W + a : ℕ) : ℤ)) ↔ a₂ = a := by
          intro b₂
          constructor
          · rintro ⟨k, hk⟩
            have h1 : (a₂ : ℤ) - (a : ℤ) = (W : ℤ) * (k - ((b₂ : ℤ) - (b₁ : ℤ))) := by
              push_cast at hk; linarith
            have ha₂Z : (a₂ : ℤ) < (W : ℤ) := by exact_mod_cast ha₂lt
            have haZ : (a : ℤ) < (W : ℤ) := by exact_mod_cast halt
            have hzero : k - ((b₂ : ℤ) - (b₁ : ℤ)) = 0 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
            rw [hzero, mul_zero] at h1
            omega
          · rintro rfl
            refine ⟨(b₂ : ℤ) - (b₁ : ℤ), ?_⟩
            push_cast; ring
        by_cases heq : a₂ = a
        · subst heq
          simp only [ite_true, hdvd_iff]
          rw [star_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₂ _ => ?_
          rw [star_mul', star_eAdd]
          have harg : -θ * (((b₁ * W + a₂ : ℕ) : ℤ) - ((b₂ * W + a₂ : ℕ) : ℤ) : ℝ) / (W : ℝ) =
              -(b₁ : ℝ) * θ + -(-(b₂ : ℝ) * θ) := by
            push_cast; field_simp [hWRne]; ring
          rw [harg, eAdd_add]
          ring
        · simp only [heq, if_false, hdvd_iff, mul_zero, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl hcond]
      simp [ha]
    rw [hinner_b1]
    have hR : ∀ a ∈ range W,
        ((‖((1 : ℂ) / (U : ℂ)) *
          ∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖ : ℂ) ^ 2) =
        ((1 : ℂ) / ((U : ℂ) ^ 2)) *
          ((∑ b₁ ∈ range U, fDigit q α (b₁ * W + a) * eAdd (-(b₁ : ℝ) * θ)) *
            star (∑ b₂ ∈ range U, fDigit q α (b₂ * W + a) * eAdd (-(b₂ : ℝ) * θ))) := by
      intro a _
      rw [← Complex.ofReal_pow]
      set S : ℂ := ∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)
      have hsq : ((‖((1 : ℂ) / (U : ℂ)) * S‖ ^ 2 : ℝ) : ℂ) =
          (((1 : ℂ) / (U : ℂ)) * S) * star (((1 : ℂ) / (U : ℂ)) * S) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq, star_mul', Complex.star_def, map_div₀, map_one, Complex.conj_natCast]
      ring
    rw [Finset.sum_congr rfl hR, ← Finset.mul_sum]
    set Ssum : ℂ := ∑ a ∈ range W,
      (∑ b₁ ∈ range U, fDigit q α (b₁ * W + a) * eAdd (-(b₁ : ℝ) * θ)) *
        star (∑ b₂ ∈ range U, fDigit q α (b₂ * W + a) * eAdd (-(b₂ : ℝ) * θ))
    field_simp [hUCne, hWCne]
  exact_mod_cast hC

private lemma unit_sum_norm_eq_card_imp_eq {U : ℕ} (z : ℕ → ℂ)
    (hnorm : ∀ b ∈ range U, ‖z b‖ = 1) (hsum : ‖∑ b ∈ range U, z b‖ = (U : ℝ)) :
    ∀ b₁ ∈ range U, ∀ b₂ ∈ range U, z b₁ = z b₂ := by
  have hsqC : ((‖∑ b ∈ range U, z b‖ ^ 2 : ℝ) : ℂ) =
      ∑ b₁ ∈ range U, ∑ b₂ ∈ range U, z b₁ * star (z b₂) := by
    have h1 : ((‖∑ b ∈ range U, z b‖ ^ 2 : ℝ) : ℂ) =
        (∑ b₁ ∈ range U, z b₁) * star (∑ b₂ ∈ range U, z b₂) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b₁ _ => Finset.mul_sum _ _ _
  have hre : ‖∑ b ∈ range U, z b‖ ^ 2 = ∑ b₁ ∈ range U, ∑ b₂ ∈ range U, (z b₁ * star (z b₂)).re := by
    have h := congrArg Complex.re hsqC
    simpa only [Complex.ofReal_re, Complex.re_sum] using h
  have hdiff0 : ∑ b₁ ∈ range U, ∑ b₂ ∈ range U, (1 - (z b₁ * star (z b₂)).re) = 0 := by
    have hcard : ∑ _b₁ ∈ range U, ∑ _b₂ ∈ range U, (1 : ℝ) = (U : ℝ) ^ 2 := by
      simp [sq]
    have hsub : ∑ b₁ ∈ range U, ∑ b₂ ∈ range U, (1 - (z b₁ * star (z b₂)).re) =
        (∑ _b₁ ∈ range U, ∑ _b₂ ∈ range U, (1 : ℝ)) -
          ∑ b₁ ∈ range U, ∑ b₂ ∈ range U, (z b₁ * star (z b₂)).re := by
      simp_rw [Finset.sum_sub_distrib]
    rw [hsub, hcard, ← hre, hsum]
    ring
  have hnonneg : ∀ b₁ ∈ range U, ∀ b₂ ∈ range U, 0 ≤ 1 - (z b₁ * star (z b₂)).re := by
    intro b₁ hb₁ b₂ hb₂
    have hle : (z b₁ * star (z b₂)).re ≤ ‖z b₁ * star (z b₂)‖ := Complex.re_le_norm _
    rw [norm_mul, norm_star, hnorm b₁ hb₁, hnorm b₂ hb₂, mul_one] at hle
    linarith
  intro b₁ hb₁ b₂ hb₂
  have hinner0 : ∑ b₂' ∈ range U, (1 - (z b₁ * star (z b₂')).re) = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg fun x hx =>
      Finset.sum_nonneg fun y hy => hnonneg x hx y hy).mp hdiff0 b₁ hb₁
  have hterm0 : 1 - (z b₁ * star (z b₂)).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y hy => hnonneg b₁ hb₁ y hy).mp hinner0 b₂ hb₂
  have hdiff_sq : ‖z b₁ - z b₂‖ ^ 2 = 0 := by
    have hC : ((‖z b₁ - z b₂‖ ^ 2 : ℝ) : ℂ) = (z b₁ - z b₂) * star (z b₁ - z b₂) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre2 := congrArg Complex.re hC
    simp only [Complex.ofReal_re, star_sub, sub_mul, mul_sub, Complex.sub_re] at hre2
    have h1 : (z b₁ * star (z b₁)).re = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
        hnorm b₁ hb₁, one_pow]
    have h2 : (z b₂ * star (z b₂)).re = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
        hnorm b₂ hb₂, one_pow]
    have h3 : (z b₂ * star (z b₁)).re = (z b₁ * star (z b₂)).re := by
      have : star (z b₁ * star (z b₂)) = z b₂ * star (z b₁) := by simp [mul_comm]
      rw [← this, Complex.star_def, Complex.conj_re]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

private lemma sumDigits_step_false_of_ge_two {q p e r : ℕ} (hq : 2 ≤ q)
    (hp : Nat.Prime p) (he : 1 ≤ e) (hr2 : 2 ≤ r) (hq_eq : q = p ^ e * r)
    (hcop : Nat.Coprime p r) (α θ : ℝ)
    (halpha : ∀ k : ℤ, ((q - 1 : ℕ) : ℝ) * α ≠ k)
    (hstep : ∀ x : ℕ, x + r ^ 4 < q ^ 4 →
      eAdd (α * ((sumDigits q (x + r ^ 4) : ℝ) - (sumDigits q x : ℝ)) - θ) = 1) :
    False := by
  set U := p ^ (e * 4)
  set W := r ^ 4
  have hQeq : q ^ 4 = U * W := by
    rw [hq_eq, mul_pow, ← pow_mul]
  have hq_not_dvd : ¬ q ∣ W := by
    intro hdvd
    have hp_dvd_q : p ∣ q := by
      rw [hq_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) r
    have hp_dvd_W : p ∣ r ^ 4 := dvd_trans hp_dvd_q hdvd
    have hp_dvd_r : p ∣ r := hp.dvd_of_dvd_pow hp_dvd_W
    have h1 : p ∣ Nat.gcd p r := Nat.dvd_gcd dvd_rfl hp_dvd_r
    rw [hcop.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  set Q₀ := W / q
  set d₀ := W % q
  have hd0_pos : 0 < d₀ := Nat.pos_of_ne_zero (fun h => hq_not_dvd (Nat.dvd_of_mod_eq_zero h))
  have hd0_lt : d₀ < q := Nat.mod_lt W (by omega)
  have hW_split : W = Q₀ * q + d₀ := by
    have hdm := Nat.div_add_mod W q
    change q * Q₀ + d₀ = W at hdm
    linarith
  set t := (q - Q₀ % q) % q
  have ht_lt : t < q := Nat.mod_lt _ (by omega)
  have hq_dvd_Qt : q ∣ (Q₀ + t) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod]
    by_cases h0 : Q₀ % q = 0
    · simp [t, h0]
    · have hmod_lt : Q₀ % q < q := Nat.mod_lt Q₀ (by omega)
      have hlt : q - Q₀ % q < q := by omega
      have ht_eq : t = q - Q₀ % q := Nat.mod_eq_of_lt hlt
      rw [ht_eq, Nat.mod_eq_of_lt hlt]
      have hsum_q : Q₀ % q + (q - Q₀ % q) = q := by omega
      rw [hsum_q, Nat.mod_self]
  set x₁ := t * q
  set x₂ := t * q + (q - d₀)
  have hpe2 : 2 ≤ p ^ e := by
    have hp2 : 2 ≤ p := hp.two_le
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have hU16 : 16 ≤ U := by
    have : (2 : ℕ) ^ 4 ≤ (p ^ e) ^ 4 := Nat.pow_le_pow_left hpe2 4
    rw [← pow_mul] at this
    omega
  have hx2_lt : x₂ + W < q ^ 4 := by
    have hx2_lt_q2 : x₂ < q ^ 2 := by
      have hsq : q ^ 2 = q * q := sq q
      have ht1 : t + 1 ≤ q := ht_lt
      have hq_d : q - d₀ < q := by omega
      have hx2_def : x₂ = t * q + (q - d₀) := rfl
      nlinarith
    have hq2_le : 2 * q ^ 2 ≤ q ^ 4 := by
      have hsq : q ^ 2 = q * q := sq q
      have hq4_ge : 4 ≤ q ^ 2 := by nlinarith
      have : q ^ 4 = q ^ 2 * q ^ 2 := by ring
      nlinarith
    have h2W_lt : q ^ 2 + W < q ^ 4 := by
      have hW_le_div : 16 * W ≤ q ^ 4 := by rw [hQeq]; nlinarith
      nlinarith
    omega
  have hx1_lt : x₁ + W < q ^ 4 := by omega
  have hs_x1 : sumDigits q x₁ = sumDigits q t := sumDigits_mul_q hq t
  have hs_x1W : sumDigits q (x₁ + W) = sumDigits q (Q₀ + t) + d₀ := by
    have heq1 : x₁ + W = (Q₀ + t) * q + d₀ := by
      change t * q + W = (Q₀ + t) * q + d₀
      rw [hW_split]
      ring
    rw [heq1, sumDigits_mul_q_add hq (Q₀ + t) d₀ hd0_lt]
  have hs_x2 : sumDigits q x₂ = sumDigits q t + (q - d₀) :=
    sumDigits_mul_q_add hq t (q - d₀) (by omega)
  have hs_x2W : sumDigits q (x₂ + W) = sumDigits q (Q₀ + t) + 1 := by
    have heq2 : x₂ + W = (Q₀ + t + 1) * q := by
      have hcancel : q - d₀ + (Q₀ * q + d₀) = (Q₀ + 1) * q := by
        calc q - d₀ + (Q₀ * q + d₀)
            = Q₀ * q + (q - d₀ + d₀) := by ring
          _ = Q₀ * q + q := by rw [Nat.sub_add_cancel (le_of_lt hd0_lt)]
          _ = (Q₀ + 1) * q := by ring
      calc x₂ + W = t * q + (q - d₀) + (Q₀ * q + d₀) := by rw [← hW_split]
        _ = t * q + (q - d₀ + (Q₀ * q + d₀)) := by ring
        _ = t * q + (Q₀ + 1) * q := by rw [hcancel]
        _ = (Q₀ + t + 1) * q := by ring
    rw [heq2, sumDigits_mul_q hq (Q₀ + t + 1), sumDigits_succ_of_dvd hq (Q₀ + t) hq_dvd_Qt]
  have he1 := hstep x₁ hx1_lt
  have he2 := hstep x₂ hx2_lt
  have hdiv : eAdd (α * ((sumDigits q (x₁ + W) : ℝ) - (sumDigits q x₁ : ℝ)) - θ) *
      (eAdd (α * ((sumDigits q (x₂ + W) : ℝ) - (sumDigits q x₂ : ℝ)) - θ))⁻¹ = 1 := by
    rw [he1, he2, inv_one, mul_one]
  rw [← eAdd_sub] at hdiv
  have harg : (α * ((sumDigits q (x₁ + W) : ℝ) - (sumDigits q x₁ : ℝ)) - θ) -
      (α * ((sumDigits q (x₂ + W) : ℝ) - (sumDigits q x₂ : ℝ)) - θ) =
      ((q - 1 : ℕ) : ℝ) * α := by
    rw [hs_x1, hs_x1W, hs_x2, hs_x2W]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (by omega : d₀ ≤ q), Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    ring
  rw [harg] at hdiv
  rcases (eAdd_eq_one_iff _).mp hdiv with ⟨k, hk⟩
  exact halpha k hk

private lemma primePowSum_lt_one_at_four {q p e r : ℕ} (hq : 2 ≤ q) (hp : p.Prime)
    (he : 1 ≤ e) (hcop : Nat.Coprime p r) (hq_eq : q = p ^ e * r) (hr : 0 < r)
    (α : ℝ) (halpha : ∀ k : ℤ, ((q - 1 : ℕ) : ℝ) * α ≠ k) (θ : ℝ) :
    primePowSum q α p e r 4 θ < 1 := by
  have hp_pos : 0 < p := hp.pos
  set U := p ^ (e * 4)
  set W := r ^ 4
  have hUpos : 0 < U := pow_pos hp_pos _
  have hWpos : 0 < W := pow_pos hr _
  have hQeq : q ^ 4 = U * W := by rw [hq_eq, mul_pow, ← pow_mul]
  have hpois := primePowSum_eq_poisson hq hq_eq hp_pos hr α 4 θ
  have hterm_le : ∀ a ∈ range W,
      ‖((1 : ℂ) / (U : ℂ)) *
        ∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖ ^ 2 ≤ 1 := by
    intro a _
    have h1 : ‖((1 : ℂ) / (U : ℂ)) *
        ∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖ ≤ 1 := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      have hs : ‖∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖ ≤ (U : ℝ) := by
        calc ‖∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖
            ≤ ∑ b ∈ range U, ‖fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖ := norm_sum_le _ _
          _ = (U : ℝ) := by simp [norm_fDigit, norm_eAdd]
      have hUposR : (0 : ℝ) < U := by positivity
      calc 1 / (U : ℝ) * ‖∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖
          ≤ 1 / (U : ℝ) * (U : ℝ) := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 1 := by field_simp
    nlinarith [norm_nonneg (((1 : ℂ) / (U : ℂ)) *
      ∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ))]
  have hle : primePowSum q α p e r 4 θ ≤ 1 := by
    rw [hpois]
    have hWposR : (0 : ℝ) < W := by positivity
    calc ((1 : ℝ) / (W : ℝ)) * ∑ a ∈ range W, _
        ≤ ((1 : ℝ) / (W : ℝ)) * ∑ _a ∈ range W, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
      _ = 1 := by simp [ne_of_gt hWposR]
  by_contra hnotlt
  have heq : primePowSum q α p e r 4 θ = 1 := le_antisymm hle (not_lt.mp hnotlt)
  rw [hpois] at heq
  have hWposR : (0 : ℝ) < W := by positivity
  have hsumW : ∑ a ∈ range W, (1 - ‖((1 : ℂ) / (U : ℂ)) *
      ∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖ ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have h2 : ∑ a ∈ range W, ‖((1 : ℂ) / (U : ℂ)) *
        ∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖ ^ 2 = (W : ℝ) := by
      have heq' : ((1 : ℝ) / (W : ℝ)) * ∑ a ∈ range W, ‖((1 : ℂ) / (U : ℂ)) *
          ∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖ ^ 2 = 1 := heq
      have hmul := congrArg (fun z : ℝ => (W : ℝ) * z) heq'
      have hW_ne : (W : ℝ) ≠ 0 := ne_of_gt hWposR
      calc ∑ a ∈ range W, ‖((1 : ℂ) / (U : ℂ)) *
              ∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖ ^ 2
          = (W : ℝ) * (((1 : ℝ) / (W : ℝ)) * ∑ a ∈ range W, ‖((1 : ℂ) / (U : ℂ)) *
              ∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖ ^ 2) := by
              rw [← mul_assoc, mul_one_div_cancel hW_ne, one_mul]
        _ = (W : ℝ) * 1 := hmul
        _ = (W : ℝ) := mul_one _
    linarith
  have hall_eq : ∀ a ∈ range W, ∀ b₁ ∈ range U, ∀ b₂ ∈ range U,
      fDigit q α (b₁ * W + a) * eAdd (-(b₁ : ℝ) * θ) =
        fDigit q α (b₂ * W + a) * eAdd (-(b₂ : ℝ) * θ) := by
    intro a ha
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx => by linarith [hterm_le x hx]).mp hsumW a ha
    have hnorm1 : ‖((1 : ℂ) / (U : ℂ)) *
        ∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖ = 1 := by
      nlinarith [norm_nonneg (((1 : ℂ) / (U : ℂ)) *
        ∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ))]
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast] at hnorm1
    have hUposR : (0 : ℝ) < U := by positivity
    have hnormU : ‖∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖ = (U : ℝ) := by
      have h1 : 1 / (U : ℝ) * ‖∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖ = 1 := hnorm1
      have hU_ne : (U : ℝ) ≠ 0 := ne_of_gt hUposR
      calc ‖∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖
          = (U : ℝ) * (1 / (U : ℝ) * ‖∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖) := by
              rw [← mul_assoc, mul_one_div_cancel hU_ne, one_mul]
        _ = (U : ℝ) * 1 := congrArg (fun z : ℝ => (U : ℝ) * z) h1
        _ = (U : ℝ) := mul_one _
    exact unit_sum_norm_eq_card_imp_eq _ (fun b _ => by simp [norm_fDigit, norm_eAdd]) hnormU
  -- Helper: extract eAdd (α * (s(x + W) - s(x)) - θ) = 1 for all x < q^4 - W
  have hstep : ∀ x : ℕ, x + W < q ^ 4 →
      eAdd (α * ((sumDigits q (x + W) : ℝ) - (sumDigits q x : ℝ)) - θ) = 1 := by
    intro x hx
    set a := x % W
    set b := x / W
    have ha : a ∈ range W := Finset.mem_range.mpr (Nat.mod_lt x hWpos)
    have hbx : b * W + a = x := by
      have hdm := Nat.div_add_mod x W
      change W * b + a = x at hdm
      linarith
    have hb1_lt : b + 1 < U := by
      have h1 : (b + 1) * W ≤ x + W := by nlinarith
      have h2 : (b + 1) * W < U * W := by rw [← hQeq]; omega
      exact Nat.lt_of_mul_lt_mul_right h2
    have hb_lt : b < U := by omega
    have heq_ab := hall_eq a ha (b + 1) (Finset.mem_range.mpr hb1_lt) b (Finset.mem_range.mpr hb_lt)
    have hbx1 : (b + 1) * W + a = x + W := by nlinarith
    rw [hbx1, hbx] at heq_ab
    unfold fDigit at heq_ab
    rw [← eAdd_add, ← eAdd_add] at heq_ab
    have hinv : eAdd (α * (sumDigits q (x + W) : ℝ) + -((b + 1 : ℕ) : ℝ) * θ) *
        (eAdd (α * (sumDigits q x : ℝ) + -(b : ℝ) * θ))⁻¹ = 1 := by
      rw [heq_ab, mul_inv_cancel₀]
      intro h0
      have := congrArg norm h0
      rw [norm_eAdd, norm_zero] at this
      norm_num at this
    rw [← eAdd_sub] at hinv
    have harg : (α * (sumDigits q (x + W) : ℝ) + -((b + 1 : ℕ) : ℝ) * θ) -
        (α * (sumDigits q x : ℝ) + -(b : ℝ) * θ) =
        α * ((sumDigits q (x + W) : ℝ) - (sumDigits q x : ℝ)) - θ := by
      push_cast; ring
    rwa [harg] at hinv
  rcases eq_or_ne r 1 with rfl | hr_ne1
  · -- Case r = 1: q = p^e, W = 1, U = q^4
    have hq4_gt : q < q ^ 4 := by
      have hq2 : 2 ≤ q := hq
      have : q ^ 1 < q ^ 4 := Nat.pow_lt_pow_right (by omega) (by norm_num)
      simpa using this
    have h0mem : 0 ∈ range W := Finset.mem_range.mpr (by positivity)
    have hUeq : U = q ^ 4 := by simpa [W] using hQeq.symm
    have h1 := hall_eq 0 h0mem 1 (Finset.mem_range.mpr (by rw [hUeq]; omega)) 0
      (Finset.mem_range.mpr (by rw [hUeq]; positivity))
    have hq_eq' := hall_eq 0 h0mem q (Finset.mem_range.mpr (by rw [hUeq]; exact hq4_gt)) 0
      (Finset.mem_range.mpr (by rw [hUeq]; positivity))
    have hs1 : sumDigits q 1 = 1 := sumDigits_of_lt hq (by omega)
    have hsq : sumDigits q q = 1 := by
      have hmul : q = 1 * q + 0 := by ring
      calc sumDigits q q = sumDigits q (1 * q + 0) := congrArg (sumDigits q) hmul
        _ = sumDigits q 1 + 0 := sumDigits_mul_q_add hq 1 0 (by omega)
        _ = 1 := by rw [hs1]
    simp only [W, one_pow, mul_one, add_zero, zero_mul, Nat.cast_zero, neg_zero, eAdd_zero,
      fDigit, sumDigits_zero, mul_zero, one_mul, Nat.cast_one, hs1, hsq] at h1 hq_eq'
    rw [← eAdd_add] at h1 hq_eq'
    have h1' : eAdd (α + -θ) = 1 := by simpa [neg_mul] using h1
    have hq' : eAdd (α + -((q : ℝ) * θ)) = 1 := by simpa [neg_mul] using hq_eq'
    have hpow : (eAdd (α + -θ)) ^ q = 1 := by rw [h1', one_pow]
    rw [← eAdd_nat_mul] at hpow
    have hdiv : eAdd ((q : ℝ) * (α + -θ)) * (eAdd (α + -((q : ℝ) * θ)))⁻¹ = 1 := by
      rw [hpow, hq', inv_one, mul_one]
    rw [← eAdd_sub] at hdiv
    have harg : (q : ℝ) * (α + -θ) - (α + -((q : ℝ) * θ)) = ((q - 1 : ℕ) : ℝ) * α := by
      rw [Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; ring
    rw [harg] at hdiv
    rcases (eAdd_eq_one_iff _).mp hdiv with ⟨k, hk⟩
    exact halpha k hk
  · -- Case r ≥ 2: use helper lemma
    exact sumDigits_step_false_of_ge_two hq hp he (by omega) hq_eq hcop α θ halpha hstep

private lemma primePowSum_le_one {q p e r : ℕ} (hq : 2 ≤ q) (hq_eq : q = p ^ e * r)
    (hp : 0 < p) (hr : 0 < r) (α : ℝ) (M : ℕ) (θ : ℝ) :
    primePowSum q α p e r M θ ≤ 1 := by
  rw [primePowSum_eq_poisson hq hq_eq hp hr]
  set U := p ^ (e * M)
  set W := r ^ M
  have hUpos : (0 : ℝ) < U := by positivity
  have hWpos : (0 : ℝ) < W := by positivity
  calc ((1 : ℝ) / (W : ℝ)) * ∑ a ∈ range W, _
      ≤ ((1 : ℝ) / (W : ℝ)) * ∑ _a ∈ range W, (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun a _ => ?_
        have h1 : ‖((1 : ℂ) / (U : ℂ)) *
            ∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖ ≤ 1 := by
          rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
          have hs : ‖∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖ ≤ (U : ℝ) := by
            calc _ ≤ ∑ b ∈ range U, ‖fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ)‖ := norm_sum_le _ _
              _ = (U : ℝ) := by simp [norm_fDigit, norm_eAdd]
          calc 1 / (U : ℝ) * _ ≤ 1 / (U : ℝ) * (U : ℝ) := mul_le_mul_of_nonneg_left hs (by positivity)
            _ = 1 := by field_simp
        nlinarith [norm_nonneg (((1 : ℂ) / (U : ℂ)) *
          ∑ b ∈ range U, fDigit q α (b * W + a) * eAdd (-(b : ℝ) * θ))]
    _ = 1 := by simp [ne_of_gt hWpos]

private lemma primePowSum_add_le {q p e r : ℕ} (hq : 2 ≤ q) (hq_eq : q = p ^ e * r)
    (hcop : Nat.Coprime p r) (hr : 0 < r) (α : ℝ) (A B : ℕ) (cB : ℝ)
    (hcB : ∀ ψ : ℝ, primePowSum q α p e r B ψ ≤ cB) (θ : ℝ) :
    primePowSum q α p e r (A + B) θ ≤ cB * primePowSum q α p e r A ((p ^ (e * B) : ℕ) * θ) := by
  unfold primePowSum
  have hrAB : r ^ (A + B) = r ^ B * r ^ A := by rw [pow_add, mul_comm]
  rw [hrAB, sum_range_mul, Finset.sum_comm]
  have hinner : ∀ y₁ ∈ range (r ^ A),
      ∑ y₂ ∈ range (r ^ B),
        ‖fHatR q α (A + B) ((p ^ (e * (A + B)) : ℕ) * (((y₂ * r ^ A + y₁ : ℕ) : ℝ) + θ))‖ ^ 2 =
      ‖fHatR q α A ((p ^ (e * A) : ℕ) * (((p ^ (e * B) * y₁ : ℕ) : ℝ) + (p ^ (e * B) : ℕ) * θ))‖ ^ 2 *
        primePowSum q α p e r B (((y₁ : ℝ) + θ) / ((r ^ A : ℕ) : ℝ)) := by
    intro y₁ _
    unfold primePowSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [norm_fHatR_eq_prod_phi hq, norm_fHatR_eq_prod_phi hq, norm_fHatR_eq_prod_phi hq,
      Finset.prod_range_add, mul_pow]
    have hleft :
        ∏ j ∈ range A, phiDigit q α (((p ^ (e * (A + B)) : ℕ) * (((y₂ * r ^ A + y₁ : ℕ) : ℝ) + θ)) / (q ^ (j + 1) : ℝ)) =
        ∏ j ∈ range A, phiDigit q α (((p ^ (e * A) : ℕ) * (((p ^ (e * B) * y₁ : ℕ) : ℝ) + (p ^ (e * B) : ℕ) * θ)) / (q ^ (j + 1) : ℝ)) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjlt : j < A := Finset.mem_range.mp hj
      have hqRne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpowne : (q ^ (j + 1) : ℝ) ≠ 0 := pow_ne_zero _ hqRne
      have hdvd : q ^ (j + 1) ∣ (p ^ (e * (A + B)) * r ^ A) := by
        have h1 : q ^ (j + 1) = p ^ (e * (j + 1)) * r ^ (j + 1) := by rw [hq_eq, mul_pow, ← pow_mul]
        rw [h1]
        exact mul_dvd_mul (Nat.pow_dvd_pow p (by nlinarith)) (Nat.pow_dvd_pow r (by omega))
      rcases hdvd with ⟨K, hK⟩
      have harg : ((p ^ (e * (A + B)) : ℕ) : ℝ) * (((y₂ * r ^ A + y₁ : ℕ) : ℝ) + θ) / (q ^ (j + 1) : ℝ) =
          ((p ^ (e * A) : ℕ) : ℝ) * (((p ^ (e * B) * y₁ : ℕ) : ℝ) + (p ^ (e * B) : ℕ) * θ) / (q ^ (j + 1) : ℝ) +
            ((y₂ * K : ℕ) : ℤ) := by
        have hpow_mul : p ^ (e * (A + B)) = p ^ (e * A) * p ^ (e * B) := by rw [mul_add, pow_add]
        have hKR : ((p ^ (e * (A + B)) : ℕ) : ℝ) * ((r ^ A : ℕ) : ℝ) = (q ^ (j + 1) : ℝ) * (K : ℝ) := by
          exact_mod_cast hK
        have hpowR : ((p ^ (e * (A + B)) : ℕ) : ℝ) = ((p ^ (e * A) : ℕ) : ℝ) * ((p ^ (e * B) : ℕ) : ℝ) := by
          exact_mod_cast hpow_mul
        simp only [Nat.cast_pow] at hKR hpowR
        push_cast
        field_simp [hpowne]
        calc (p : ℝ) ^ (e * (A + B)) * ((y₂ : ℝ) * (r : ℝ) ^ A + (y₁ : ℝ) + θ)
            = (y₂ : ℝ) * ((p : ℝ) ^ (e * (A + B)) * (r : ℝ) ^ A) +
              (p : ℝ) ^ (e * (A + B)) * ((y₁ : ℝ) + θ) := by ring
          _ = (y₂ : ℝ) * ((q : ℝ) ^ (j + 1) * (K : ℝ)) +
              ((p : ℝ) ^ (e * A) * (p : ℝ) ^ (e * B)) * ((y₁ : ℝ) + θ) := by rw [hKR, hpowR]
          _ = _ := by ring
      rw [harg, phiDigit_periodic]
    have hright :
        ∏ i ∈ range B, phiDigit q α (((p ^ (e * (A + B)) : ℕ) * (((y₂ * r ^ A + y₁ : ℕ) : ℝ) + θ)) / (q ^ (A + i + 1) : ℝ)) =
        ∏ i ∈ range B, phiDigit q α (((p ^ (e * B) : ℕ) * ((y₂ : ℝ) + ((y₁ : ℝ) + θ) / ((r ^ A : ℕ) : ℝ))) / (q ^ (i + 1) : ℝ)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have harg : ((p ^ (e * (A + B)) : ℕ) : ℝ) * (((y₂ * r ^ A + y₁ : ℕ) : ℝ) + θ) / (q ^ (A + i + 1) : ℝ) =
          ((p ^ (e * B) : ℕ) : ℝ) * ((y₂ : ℝ) + ((y₁ : ℝ) + θ) / ((r ^ A : ℕ) : ℝ)) / (q ^ (i + 1) : ℝ) := by
        have hqRne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hrAne : ((r ^ A : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (pow_pos hr A))
        have hqine : (q ^ (i + 1) : ℝ) ≠ 0 := pow_ne_zero _ hqRne
        have hpeAne : ((p ^ (e * A) : ℕ) : ℝ) ≠ 0 := by
          have hqA_pos : 0 < q ^ A := pow_pos (by omega) A
          have hqA_nat : q ^ A = p ^ (e * A) * r ^ A := by rw [hq_eq, mul_pow, ← pow_mul]
          have hpe_pos : 0 < p ^ (e * A) := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hqA_nat; omega)
          exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpe_pos)
        have hqA_eq : (q ^ A : ℝ) = ((p ^ (e * A) : ℕ) : ℝ) * ((r ^ A : ℕ) : ℝ) := by
          have : q ^ A = p ^ (e * A) * r ^ A := by rw [hq_eq, mul_pow, ← pow_mul]
          exact_mod_cast this
        have hpow_eq : ((p ^ (e * (A + B)) : ℕ) : ℝ) = ((p ^ (e * A) : ℕ) : ℝ) * ((p ^ (e * B) : ℕ) : ℝ) := by
          have : p ^ (e * (A + B)) = p ^ (e * A) * p ^ (e * B) := by rw [mul_add, pow_add]
          exact_mod_cast this
        have hexp : (q : ℝ) ^ (A + i + 1) = (q ^ A : ℝ) * (q ^ (i + 1) : ℝ) := by
          rw [add_assoc, pow_add]
        rw [hexp, hqA_eq, hpow_eq, Nat.cast_add, Nat.cast_mul]
        field_simp [hpeAne, hrAne, hqine]
        ring
      rw [harg]
    rw [hleft, hright]
  rw [Finset.sum_congr rfl hinner]
  have hle :
      ∑ y₁ ∈ range (r ^ A),
        ‖fHatR q α A ((p ^ (e * A) : ℕ) * (((p ^ (e * B) * y₁ : ℕ) : ℝ) + (p ^ (e * B) : ℕ) * θ))‖ ^ 2 *
          primePowSum q α p e r B (((y₁ : ℝ) + θ) / ((r ^ A : ℕ) : ℝ)) ≤
      cB * ∑ y₁ ∈ range (r ^ A),
        ‖fHatR q α A ((p ^ (e * A) : ℕ) * (((p ^ (e * B) * y₁ : ℕ) : ℝ) + (p ^ (e * B) : ℕ) * θ))‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y₁ _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hcB _) (sq_nonneg _)
  -- Reindex z = (p^(e*B) * y₁) % r^A, which is a bijection on range (r^A) since gcd(p^(e*B), r^A) = 1
  have hbij :
      ∑ y₁ ∈ range (r ^ A),
        ‖fHatR q α A ((p ^ (e * A) : ℕ) * (((p ^ (e * B) * y₁ : ℕ) : ℝ) + (p ^ (e * B) : ℕ) * θ))‖ ^ 2 =
      ∑ z ∈ range (r ^ A),
        ‖fHatR q α A ((p ^ (e * A) : ℕ) * ((z : ℝ) + (p ^ (e * B) : ℕ) * θ))‖ ^ 2 := by
    have hmod_eq : ∀ y₁ ∈ range (r ^ A),
        ‖fHatR q α A ((p ^ (e * A) : ℕ) * (((p ^ (e * B) * y₁ : ℕ) : ℝ) + (p ^ (e * B) : ℕ) * θ))‖ ^ 2 =
        ‖fHatR q α A ((p ^ (e * A) : ℕ) * ((((p ^ (e * B) * y₁) % r ^ A : ℕ) : ℝ) + (p ^ (e * B) : ℕ) * θ))‖ ^ 2 := by
      intro y₁ _
      refine congrArg (fun z : ℝ => z ^ 2) ?_
      rw [norm_fHatR_eq_prod_phi hq, norm_fHatR_eq_prod_phi hq]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjlt : j < A := Finset.mem_range.mp hj
      have hqRne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpowne : (q ^ (j + 1) : ℝ) ≠ 0 := pow_ne_zero _ hqRne
      have hdm := Nat.div_add_mod (p ^ (e * B) * y₁) (r ^ A)
      have hprod_eq : p ^ (e * A) * r ^ A = q ^ (A - (j + 1)) * q ^ (j + 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega), hq_eq, mul_pow, ← pow_mul]
      have harg :
          ((p ^ (e * A) : ℕ) : ℝ) * (((p ^ (e * B) * y₁ : ℕ) : ℝ) + (p ^ (e * B) : ℕ) * θ) / (q ^ (j + 1) : ℝ) =
          ((p ^ (e * A) : ℕ) : ℝ) * ((((p ^ (e * B) * y₁) % r ^ A : ℕ) : ℝ) + (p ^ (e * B) : ℕ) * θ) / (q ^ (j + 1) : ℝ) +
            (((p ^ (e * B) * y₁) / r ^ A * q ^ (A - (j + 1)) : ℕ) : ℤ) := by
        have hdmR : ((p ^ (e * B) * y₁ : ℕ) : ℝ) =
            ((r ^ A : ℕ) : ℝ) * (((p ^ (e * B) * y₁) / r ^ A : ℕ) : ℝ) +
              (((p ^ (e * B) * y₁) % r ^ A : ℕ) : ℝ) := by exact_mod_cast hdm.symm
        have hpR : ((p ^ (e * A) : ℕ) : ℝ) * ((r ^ A : ℕ) : ℝ) =
            ((q ^ (A - (j + 1)) : ℕ) : ℝ) * (q ^ (j + 1) : ℝ) := by exact_mod_cast hprod_eq
        rw [hdmR, Int.cast_natCast, Nat.cast_mul]
        field_simp [hpowne]
        calc ((p ^ (e * A) : ℕ) : ℝ) *
              (((r ^ A : ℕ) : ℝ) * (((p ^ (e * B) * y₁) / r ^ A : ℕ) : ℝ) +
                (((p ^ (e * B) * y₁) % r ^ A : ℕ) : ℝ) + ((p ^ (e * B) : ℕ) : ℝ) * θ)
            = (((p ^ (e * A) : ℕ) : ℝ) * ((r ^ A : ℕ) : ℝ)) * (((p ^ (e * B) * y₁) / r ^ A : ℕ) : ℝ) +
              ((p ^ (e * A) : ℕ) : ℝ) * ((((p ^ (e * B) * y₁) % r ^ A : ℕ) : ℝ) + ((p ^ (e * B) : ℕ) : ℝ) * θ) := by ring
          _ = (((q ^ (A - (j + 1)) : ℕ) : ℝ) * (q ^ (j + 1) : ℝ)) * (((p ^ (e * B) * y₁) / r ^ A : ℕ) : ℝ) +
              ((p ^ (e * A) : ℕ) : ℝ) * ((((p ^ (e * B) * y₁) % r ^ A : ℕ) : ℝ) + ((p ^ (e * B) : ℕ) : ℝ) * θ) := by rw [hpR]
          _ = _ := by ring
      rw [harg, phiDigit_periodic]
    rw [Finset.sum_congr rfl hmod_eq]
    have hcop_pow : Nat.Coprime (p ^ (e * B)) (r ^ A) := (hcop.pow_left _).pow_right _
    have hrApos : 0 < r ^ A := pow_pos hr A
    refine Finset.sum_bij (fun y₁ _ => (p ^ (e * B) * y₁) % r ^ A) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y₁ _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hrApos)
    · intro y₁ hy₁ y₂ hy₂ heq
      have hy1 : y₁ < r ^ A := Finset.mem_range.mp hy₁
      have hy2 : y₂ < r ^ A := Finset.mem_range.mp hy₂
      have hmod : p ^ (e * B) * y₁ ≡ p ^ (e * B) * y₂ [MOD r ^ A] := heq
      have hmod' : y₁ ≡ y₂ [MOD r ^ A] := hmod.cancel_left_of_coprime hcop_pow.symm
      rw [Nat.ModEq, Nat.mod_eq_of_lt hy1, Nat.mod_eq_of_lt hy2] at hmod'
      exact hmod'
    · intro z hz
      have hzlt : z < r ^ A := Finset.mem_range.mp hz
      let inv := Nat.gcdA (p ^ (e * B)) (r ^ A)
      set y₁ : ℕ := ((inv * (z : ℤ)) % ((r ^ A : ℕ) : ℤ)).toNat
      have hposZ : (0 : ℤ) < ((r ^ A : ℕ) : ℤ) := by exact_mod_cast hrApos
      have hy1_lt : y₁ < r ^ A := by
        have hnn : 0 ≤ (inv * (z : ℤ)) % ((r ^ A : ℕ) : ℤ) := Int.emod_nonneg _ (ne_of_gt hposZ)
        have hltZ : (inv * (z : ℤ)) % ((r ^ A : ℕ) : ℤ) < ((r ^ A : ℕ) : ℤ) := Int.emod_lt_of_pos _ hposZ
        have hcast : (y₁ : ℤ) < ((r ^ A : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hnn]; exact hltZ
        exact_mod_cast hcast
      refine ⟨y₁, Finset.mem_range.mpr hy1_lt, ?_⟩
      have hy1Z : (y₁ : ℤ) = (inv * (z : ℤ)) % ((r ^ A : ℕ) : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hposZ))
      have hbez : ((p ^ (e * B) : ℕ) : ℤ) * inv + ((r ^ A : ℕ) : ℤ) * Nat.gcdB (p ^ (e * B)) (r ^ A) = 1 := by
        have h := Nat.gcd_eq_gcd_ab (p ^ (e * B)) (r ^ A)
        rw [hcop_pow.gcd_eq_one, Nat.cast_one] at h
        linarith
      have hdvd : ((r ^ A : ℕ) : ℤ) ∣ (((p ^ (e * B) : ℕ) : ℤ) * (y₁ : ℤ) - (z : ℤ)) := by
        have hmod1 : (y₁ : ℤ) ≡ inv * (z : ℤ) [ZMOD ((r ^ A : ℕ) : ℤ)] := by
          rw [hy1Z]; exact Int.mod_modEq _ _
        have hmod2 : ((p ^ (e * B) : ℕ) : ℤ) * (y₁ : ℤ) ≡
            ((p ^ (e * B) : ℕ) : ℤ) * (inv * (z : ℤ)) [ZMOD ((r ^ A : ℕ) : ℤ)] :=
          hmod1.mul_left _
        have hmod3 : ((p ^ (e * B) : ℕ) : ℤ) * (inv * (z : ℤ)) ≡ (z : ℤ) [ZMOD ((r ^ A : ℕ) : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨Nat.gcdB (p ^ (e * B)) (r ^ A) * (z : ℤ), ?_⟩
          nlinarith
        exact (Int.modEq_iff_dvd.mp (hmod2.trans hmod3).symm)
      have hmodZ : ((p ^ (e * B) * y₁ : ℕ) : ℤ) % ((r ^ A : ℕ) : ℤ) = (z : ℤ) % ((r ^ A : ℕ) : ℤ) := by
        have h : ((p ^ (e * B) : ℕ) : ℤ) * (y₁ : ℤ) ≡ (z : ℤ) [ZMOD ((r ^ A : ℕ) : ℤ)] :=
          (Int.modEq_iff_dvd.mpr hdvd).symm
        change (((p ^ (e * B) : ℕ) : ℤ) * (y₁ : ℤ)) % ((r ^ A : ℕ) : ℤ) = (z : ℤ) % ((r ^ A : ℕ) : ℤ) at h
        simpa only [Nat.cast_mul] using h
      have hmodN : (p ^ (e * B) * y₁) % r ^ A = z % r ^ A := by
        have h2 : (((p ^ (e * B) * y₁) % r ^ A : ℕ) : ℤ) = ((z % r ^ A : ℕ) : ℤ) := by
          simpa only [Int.natCast_emod] using hmodZ
        exact_mod_cast h2
      rwa [Nat.mod_eq_of_lt hzlt] at hmodN
  rw [hbij] at hle
  exact hle

private lemma primePowSum_exp_decay {q p e r : ℕ} (hq : 2 ≤ q) (hp : p.Prime)
    (he : 1 ≤ e) (hcop : Nat.Coprime p r) (hq_eq : q = p ^ e * r) (hr : 0 < r)
    (α : ℝ) (halpha : ∀ k : ℤ, ((q - 1 : ℕ) : ℝ) * α ≠ k) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      ∀ (M : ℕ) (θ : ℝ), primePowSum q α p e r M θ ≤ γ ^ (M / 4) := by
  have hcont : ContinuousOn (primePowSum q α p e r 4) (Set.Icc (0 : ℝ) 1) :=
    (primePowSum_continuous hq α 4).continuousOn
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  rcases isCompact_Icc.exists_isMaxOn hne hcont with ⟨θ₀, _, hmax⟩
  have hlt : primePowSum q α p e r 4 θ₀ < 1 :=
    primePowSum_lt_one_at_four hq hp he hcop hq_eq hr α halpha θ₀
  set γ : ℝ := max (primePowSum q α p e r 4 θ₀) (1 / 2)
  have hγ_pos : 0 < γ := by positivity
  have hγ_lt : γ < 1 := max_lt hlt (by norm_num)
  have hbound4 : ∀ ψ : ℝ, primePowSum q α p e r 4 ψ ≤ γ := by
    intro ψ
    set ψ' := ψ - (Int.floor ψ : ℝ)
    have hmem : ψ' ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg ψ, le_of_lt (Int.fract_lt_one ψ)⟩
    have hper : primePowSum q α p e r 4 ψ = primePowSum q α p e r 4 ψ' := by
      have heq : ψ = ψ' + (Int.floor ψ : ℤ) := by simp [ψ']
      rw [heq, primePowSum_periodic_int hq hq_eq hr]
    rw [hper]
    exact le_trans (hmax hmem) (le_max_left _ _)
  refine ⟨γ, hγ_pos, hγ_lt, ?_⟩
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro θ
    by_cases hM : M < 4
    · have hdiv : M / 4 = 0 := Nat.div_eq_of_lt hM
      rw [hdiv, pow_zero]
      exact primePowSum_le_one hq hq_eq hp.pos hr α M θ
    · have hM4 : 4 ≤ M := Nat.le_of_not_lt hM
      have hsplit : M = (M - 4) + 4 := (Nat.sub_add_cancel hM4).symm
      have hdiv : M / 4 = (M - 4) / 4 + 1 := by omega
      rw [hdiv, pow_succ]
      conv_lhs => rw [hsplit]
      calc primePowSum q α p e r ((M - 4) + 4) θ
          ≤ γ * primePowSum q α p e r (M - 4) ((p ^ (e * 4) : ℕ) * θ) :=
            primePowSum_add_le hq hq_eq hcop hr α (M - 4) 4 γ hbound4 θ
        _ ≤ γ * γ ^ ((M - 4) / 4) :=
            mul_le_mul_of_nonneg_left (ih (M - 4) (by omega) _) (le_of_lt hγ_pos)
        _ = γ ^ ((M - 4) / 4) * γ := mul_comm _ _

private lemma sum_fHat_coset_le_primePowSum {q p e r : ℕ} (hq : 2 ≤ q) (hq_eq : q = p ^ e * r)
    (hp : 0 < p) (hr : 0 < r) (α : ℝ) (μ M w h₀ : ℕ) (hM : M ≤ μ) (hdvd : p ^ (e * M) ∣ w) :
    ∑ x ∈ (range (q ^ μ)).filter (fun x => x % w = h₀ % w), ‖fHat q α μ (x : ℤ)‖ ^ 2 ≤
      primePowSum q α p e r M (((h₀ % p ^ (e * M) : ℕ) : ℝ) / ((p ^ (e * M) : ℕ) : ℝ)) := by
  set U := p ^ (e * M)
  set W := r ^ M
  have hUpos : 0 < U := pow_pos hp _
  have hQMeq : q ^ M = U * W := by rw [hq_eq, mul_pow, ← pow_mul]
  have hsub : (range (q ^ μ)).filter (fun x => x % w = h₀ % w) ⊆
      (range (q ^ μ)).filter (fun x => x % U = h₀ % U) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have h1 := Nat.mod_mod_of_dvd x hdvd
    have h2 := Nat.mod_mod_of_dvd h₀ hdvd
    rw [← h1, ← h2, hx.2]
  calc ∑ x ∈ (range (q ^ μ)).filter (fun x => x % w = h₀ % w), ‖fHat q α μ (x : ℤ)‖ ^ 2
      ≤ ∑ x ∈ (range (q ^ μ)).filter (fun x => x % U = h₀ % U), ‖fHat q α μ (x : ℤ)‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ = ∑ x₀ ∈ (range (q ^ M)).filter (fun x => x % U = h₀ % U), ‖fHat q α M (x₀ : ℤ)‖ ^ 2 := by
        have hqpow : q ^ μ = q ^ (μ - M) * q ^ M := by
          rw [← pow_add, Nat.sub_add_cancel hM]
        rw [Finset.sum_filter, hqpow, sum_range_mul, Finset.sum_comm]
        have hinner : ∀ x₀ ∈ range (q ^ M),
            ∑ x₁ ∈ range (q ^ (μ - M)),
              (if (x₁ * q ^ M + x₀) % U = h₀ % U then ‖fHat q α μ ((x₁ * q ^ M + x₀ : ℕ) : ℤ)‖ ^ 2 else 0) =
            if x₀ % U = h₀ % U then ‖fHat q α M (x₀ : ℤ)‖ ^ 2 else 0 := by
          intro x₀ _
          have hmodU : ∀ x₁ : ℕ, (x₁ * q ^ M + x₀) % U = x₀ % U := by
            intro x₁
            have hUdvd : U ∣ q ^ M := ⟨W, hQMeq⟩
            rcases hUdvd with ⟨k, hk⟩
            have : x₁ * q ^ M + x₀ = x₀ + (x₁ * k) * U := by rw [hk]; ring
            rw [this, Nat.add_mul_mod_self_right]
          simp_rw [hmodU]
          split_ifs with hcond
          · have hterm : ∀ x₁ ∈ range (q ^ (μ - M)),
                ‖fHat q α μ ((x₁ * q ^ M + x₀ : ℕ) : ℤ)‖ ^ 2 =
                  ‖fHat q α M (x₀ : ℤ)‖ ^ 2 *
                    ‖fHatR q α (μ - M) ((x₁ : ℝ) + (x₀ : ℝ) / ((q ^ M : ℕ) : ℝ))‖ ^ 2 := by
              intro x₁ _
              rw [norm_fHat_eq_prod_phi hq, norm_fHat_eq_prod_phi hq, norm_fHatR_eq_prod_phi hq]
              have hexp : μ = M + (μ - M) := (Nat.add_sub_of_le hM).symm
              conv_lhs => rw [hexp]
              rw [Finset.prod_range_add, mul_pow]
              have hleft :
                  ∏ j ∈ range M, phiDigit q α ((((x₁ * q ^ M + x₀ : ℕ) : ℤ) : ℝ) / (q ^ (j + 1) : ℝ)) =
                  ∏ j ∈ range M, phiDigit q α (((x₀ : ℤ) : ℝ) / (q ^ (j + 1) : ℝ)) := by
                refine Finset.prod_congr rfl fun j hj => ?_
                have hjlt : j < M := Finset.mem_range.mp hj
                have hqRne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                have hpowne : (q ^ (j + 1) : ℝ) ≠ 0 := pow_ne_zero _ hqRne
                have hqMsplit : q ^ M = q ^ (M - (j + 1)) * q ^ (j + 1) := by
                  rw [← pow_add, Nat.sub_add_cancel (by omega)]
                have harg : (((x₁ * q ^ M + x₀ : ℕ) : ℤ) : ℝ) / (q ^ (j + 1) : ℝ) =
                    ((x₀ : ℤ) : ℝ) / (q ^ (j + 1) : ℝ) + ((x₁ * q ^ (M - (j + 1)) : ℕ) : ℤ) := by
                  rw [hqMsplit]; push_cast; field_simp [hpowne]; ring
                rw [harg, phiDigit_periodic]
              have hright :
                  ∏ i ∈ range (μ - M), phiDigit q α ((((x₁ * q ^ M + x₀ : ℕ) : ℤ) : ℝ) / (q ^ (M + i + 1) : ℝ)) =
                  ∏ i ∈ range (μ - M), phiDigit q α (((x₁ : ℝ) + (x₀ : ℝ) / ((q ^ M : ℕ) : ℝ)) / (q ^ (i + 1) : ℝ)) := by
                refine Finset.prod_congr rfl fun i _ => ?_
                have harg : (((x₁ * q ^ M + x₀ : ℕ) : ℤ) : ℝ) / (q ^ (M + i + 1) : ℝ) =
                    ((x₁ : ℝ) + (x₀ : ℝ) / ((q ^ M : ℕ) : ℝ)) / (q ^ (i + 1) : ℝ) := by
                  have hqRne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                  have hqMne : (q ^ M : ℝ) ≠ 0 := pow_ne_zero _ hqRne
                  have hqine : (q ^ (i + 1) : ℝ) ≠ 0 := pow_ne_zero _ hqRne
                  have hpowadd : (q : ℝ) ^ (M + i + 1) = (q ^ M : ℝ) * (q ^ (i + 1) : ℝ) := by
                    rw [add_assoc, pow_add]
                  rw [hpowadd]
                  push_cast
                  field_simp [hqMne, hqine]
                rw [harg]
              rw [hleft, hright]
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_norm_fHatR_sq_eq_one hq, mul_one]
          · simp
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    _ = primePowSum q α p e r M (((h₀ % U : ℕ) : ℝ) / (U : ℝ)) := by
        unfold primePowSum
        have hURne : (U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hUpos)
        refine (Finset.sum_bij (fun y _ => y * U + h₀ % U) ?_ ?_ ?_ ?_).symm
        · intro y hy
          have hylt : y < W := Finset.mem_range.mp hy
          have hrem : h₀ % U < U := Nat.mod_lt h₀ hUpos
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
          · rw [hQMeq]; nlinarith
          · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem]
        · intro y₁ _ y₂ _ heq
          have : y₁ * U = y₂ * U := by omega
          exact Nat.eq_of_mul_eq_mul_right hUpos this
        · intro x₀ hx₀
          simp only [Finset.mem_filter, Finset.mem_range] at hx₀
          refine ⟨x₀ / U, Finset.mem_range.mpr ?_, ?_⟩
          · rw [hQMeq] at hx₀
            exact (Nat.div_lt_iff_lt_mul hUpos).mpr (by rw [mul_comm]; exact hx₀.1)
          · have hdm := Nat.div_add_mod x₀ U
            rw [hx₀.2] at hdm
            linarith
        · intro y _
          rw [fHat_eq_fHatR]
          have harg : (((y * U + h₀ % U : ℕ) : ℤ) : ℝ) =
              ((p ^ (e * M) : ℕ) : ℝ) * ((y : ℝ) + ((h₀ % U : ℕ) : ℝ) / (U : ℝ)) := by
            change (((y * U + h₀ % U : ℕ) : ℤ) : ℝ) = (U : ℝ) * ((y : ℝ) + ((h₀ % U : ℕ) : ℝ) / (U : ℝ))
            rw [Int.cast_natCast, Nat.cast_add, Nat.cast_mul]
            field_simp [hURne]
          rw [harg]

theorem coset_l2_fHat_bound {q : ℕ} (hq : 2 ≤ q) (α : ℝ)
    (halpha : ∀ k : ℤ, ((q - 1 : ℕ) : ℝ) * α ≠ k) :
    ∃ (C₂ η₂ : ℝ), 0 < C₂ ∧ 0 < η₂ ∧
      ∀ (μ w h₀ : ℕ), w ∣ q ^ μ → 1 ≤ w →
        ∑ x ∈ (range (q ^ μ)).filter (fun x => x % w = h₀ % w),
          ‖fHat q α μ (x : ℤ)‖ ^ 2 ≤ C₂ * (w : ℝ) ^ (-η₂) := by
  have hqne0 : q ≠ 0 := by omega
  have hpf_ne : q.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hpf_card_pos : 0 < q.primeFactors.card := Finset.card_pos.mpr hpf_ne
  have hex_p : ∀ p ∈ q.primeFactors, ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      ∀ (M : ℕ) (θ : ℝ),
        primePowSum q α p (q.factorization p) (q / p ^ (q.factorization p)) M θ ≤ γ ^ (M / 4) := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ q := Nat.dvd_of_mem_primeFactors hp_mem
    set e := q.factorization p
    have he : 1 ≤ e := by
      have : 0 < e := hp.factorization_pos_of_dvd hqne0 hpdvd
      omega
    have hpe_dvd : p ^ e ∣ q := Nat.ordProj_dvd q p
    set r := q / p ^ e
    have hq_eq : q = p ^ e * r := (Nat.mul_div_cancel' hpe_dvd).symm
    have hr : 0 < r := Nat.pos_of_ne_zero (fun hr0 => by rw [hr0, mul_zero] at hq_eq; omega)
    have hcop : Nat.Coprime p r := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hpr
      have hpe1 : p ^ (e + 1) ∣ q := by
        rcases hpr with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [hq_eq, hk, pow_succ]; ring
      have hle := (hp.pow_dvd_iff_le_factorization hqne0).mp hpe1
      omega
    exact primePowSum_exp_decay hq hp he hcop hq_eq hr α halpha
  choose γ_fn hγ_pos hγ_lt hγ_bd using hex_p
  set γ : ℝ := q.primeFactors.sup' hpf_ne (fun p => if hp : p ∈ q.primeFactors then γ_fn p hp else 0)
  have hγ_pos' : 0 < γ := by
    rcases hpf_ne with ⟨p0, hp0⟩
    have hle : γ_fn p0 hp0 ≤ γ := by
      have h := Finset.le_sup' (fun p => if hp : p ∈ q.primeFactors then γ_fn p hp else 0) hp0
      simpa only [hp0, dite_true] using h
    exact lt_of_lt_of_le (hγ_pos p0 hp0) hle
  have hγ_lt' : γ < 1 := by
    rw [Finset.sup'_lt_iff]
    intro p hp
    simp only [hp, dite_true]
    exact hγ_lt p hp
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hlogγ_neg : Real.log γ < 0 := Real.log_neg hγ_pos' hγ_lt'
  set k_pf : ℕ := q.primeFactors.card
  set η₂ : ℝ := -Real.log γ / (4 * (k_pf : ℝ) * Real.log (q : ℝ))
  have hη₂_pos : 0 < η₂ := by
    have hden : 0 < 4 * (k_pf : ℝ) * Real.log (q : ℝ) := by positivity
    exact div_pos (neg_pos.mpr hlogγ_neg) hden
  refine ⟨γ⁻¹, η₂, inv_pos.mpr hγ_pos', hη₂_pos, ?_⟩
  intro μ w h₀ hw_dvd hw1
  have hwne0 : w ≠ 0 := by omega
  have hwpf_sub : w.primeFactors ⊆ q.primeFactors := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ q ^ μ := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hw_dvd
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpp.dvd_of_dvd_pow hpdvd, hqne0⟩
  rcases Finset.exists_max_image q.primeFactors (fun p => p ^ (w.factorization p)) hpf_ne with
    ⟨p, hp_mem, hp_max⟩
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpdvd : p ∣ q := Nat.dvd_of_mem_primeFactors hp_mem
  set K := w.factorization p
  set e := q.factorization p
  have he : 1 ≤ e := by
    have : 0 < e := hp.factorization_pos_of_dvd hqne0 hpdvd
    omega
  have hpe_dvd : p ^ e ∣ q := Nat.ordProj_dvd q p
  set r := q / p ^ e
  have hq_eq : q = p ^ e * r := (Nat.mul_div_cancel' hpe_dvd).symm
  have hr : 0 < r := Nat.pos_of_ne_zero (fun hr0 => by rw [hr0, mul_zero] at hq_eq; omega)
  set M := K / e
  have hM_le : M ≤ μ := by
    have hK_le : K ≤ (q ^ μ).factorization p := (Nat.factorization_le_iff_dvd hwne0 (by positivity)).mpr hw_dvd p
    rw [Nat.factorization_pow] at hK_le
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hK_le
    exact Nat.div_le_of_le_mul (by linarith)
  have hpeM_dvd_w : p ^ (e * M) ∣ w := by
    have h1 : p ^ (e * M) ∣ p ^ K := Nat.pow_dvd_pow p (Nat.mul_div_le K e)
    exact dvd_trans h1 (Nat.ordProj_dvd w p)
  have hcoset := sum_fHat_coset_le_primePowSum hq hq_eq hp.pos hr α μ M w h₀ hM_le hpeM_dvd_w
  have hγp_le : γ_fn p hp_mem ≤ γ := by
    have h := Finset.le_sup' (fun p' => if hp' : p' ∈ q.primeFactors then γ_fn p' hp' else 0) hp_mem
    simpa only [hp_mem, dite_true] using h
  have hstep1 : primePowSum q α p e r M (((h₀ % p ^ (e * M) : ℕ) : ℝ) / ((p ^ (e * M) : ℕ) : ℝ)) ≤
      γ ^ (M / 4) := by
    calc _ ≤ (γ_fn p hp_mem) ^ (M / 4) := hγ_bd p hp_mem M _
      _ ≤ γ ^ (M / 4) := pow_le_pow_left₀ (le_of_lt (hγ_pos p hp_mem)) hγp_le _
  have hw_le_pow : w ≤ (q ^ (M + 1)) ^ k_pf := by
    have hw_prod : w = ∏ p' ∈ q.primeFactors, p' ^ (w.factorization p') := by
      have hfac := Nat.prod_factorization_pow_eq_self hwne0
      rw [Finsupp.prod] at hfac
      have hsub_supp : w.factorization.support ⊆ q.primeFactors := by
        simpa [Nat.support_factorization] using hwpf_sub
      calc w = ∏ a ∈ w.factorization.support, a ^ (w.factorization a) := hfac.symm
        _ = ∏ p' ∈ q.primeFactors, p' ^ (w.factorization p') :=
            Finset.prod_subset hsub_supp fun p' _ hp'not => by
              rw [Finsupp.notMem_support_iff.mp hp'not, pow_zero]
    have hpk_le : p ^ K ≤ q ^ (M + 1) := by
      have hKlt : K ≤ e * (M + 1) := by
        have hlt := Nat.lt_mul_div_succ K (by omega : 0 < e)
        change K < e * (M + 1) at hlt
        omega
      calc p ^ K ≤ p ^ (e * (M + 1)) := Nat.pow_le_pow_right hp.pos hKlt
        _ = (p ^ e) ^ (M + 1) := pow_mul p e (M + 1)
        _ ≤ q ^ (M + 1) := Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hpe_dvd) _
    calc w = ∏ p' ∈ q.primeFactors, p' ^ (w.factorization p') := hw_prod
      _ ≤ ∏ _p' ∈ q.primeFactors, (p ^ K) :=
          Finset.prod_le_prod fun p' hp' => hp_max p' hp'
      _ = (p ^ K) ^ k_pf := by simp [k_pf]
      _ ≤ (q ^ (M + 1)) ^ k_pf := Nat.pow_le_pow_left hpk_le k_pf
  have hwRpos : (0 : ℝ) < w := by positivity
  have hlogw_le : Real.log (w : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * (k_pf : ℝ) * Real.log (q : ℝ) := by
    have hw_leR : (w : ℝ) ≤ ((q : ℝ) ^ ((M + 1) * k_pf)) := by
      have : w ≤ q ^ ((M + 1) * k_pf) := by rwa [← pow_mul] at hw_le_pow
      exact_mod_cast this
    have hlog := Real.log_le_log hwRpos hw_leR
    rw [Real.log_pow] at hlog
    push_cast at hlog ⊢
    linarith
  have hMdiv_ge : Real.log (w : ℝ) / (4 * (k_pf : ℝ) * Real.log (q : ℝ)) - 1 ≤ ((M / 4 : ℕ) : ℝ) := by
    have hden : 0 < 4 * (k_pf : ℝ) * Real.log (q : ℝ) :=
      mul_pos (mul_pos (by norm_num) (by exact_mod_cast hpf_card_pos)) hlogq_pos
    have h1 : Real.log (w : ℝ) / (4 * (k_pf : ℝ) * Real.log (q : ℝ)) ≤ ((M + 1 : ℕ) : ℝ) / 4 := by
      rw [div_le_iff₀ hden]
      linarith
    have h2 : ((M + 1 : ℕ) : ℝ) / 4 - 1 ≤ ((M / 4 : ℕ) : ℝ) := by
      have hnat : M + 1 ≤ (M / 4) * 4 + 4 := by omega
      have hR : ((M + 1 : ℕ) : ℝ) ≤ ((M / 4 : ℕ) : ℝ) * 4 + 4 := by exact_mod_cast hnat
      linarith
    linarith
  have hpow_le : γ ^ (M / 4) ≤ γ⁻¹ * (w : ℝ) ^ (-η₂) := by
    rw [← Real.rpow_natCast]
    have hanti : γ ^ ((M / 4 : ℕ) : ℝ) ≤
        γ ^ (Real.log (w : ℝ) / (4 * (k_pf : ℝ) * Real.log (q : ℝ)) - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hγ_pos' (le_of_lt hγ_lt') hMdiv_ge
    calc γ ^ ((M / 4 : ℕ) : ℝ)
        ≤ γ ^ (Real.log (w : ℝ) / (4 * (k_pf : ℝ) * Real.log (q : ℝ)) - 1) := hanti
      _ = γ ^ (Real.log (w : ℝ) / (4 * (k_pf : ℝ) * Real.log (q : ℝ))) * γ ^ (-1 : ℝ) := by
          rw [sub_eq_add_neg, Real.rpow_add hγ_pos']
      _ = γ⁻¹ * (w : ℝ) ^ (-η₂) := by
          rw [Real.rpow_neg_one, mul_comm]
          congr 1
          rw [Real.rpow_def_of_pos hγ_pos', Real.rpow_def_of_pos hwRpos]
          congr 1
          simp only [η₂]
          ring
  exact le_trans hcoset (le_trans hstep1 hpow_le)

end

end BealDigitMR
