import Mathlib
import Conjectures.Goldbach.Dfi1997BilinearKloostermanFractionTheoremOne.Helpers

/-!
Duke-Friedlander-Iwaniec (Invent. Math. 128, 1997, Theorem 1):
Bilinear forms with Kloosterman fractions.
-/

namespace Dfi1997Thm1

open Finset BigOperators

private lemma card_Ioc_double (X : ℕ) : (Finset.Ioc X (2 * X)).card = X := by
  rw [Nat.card_Ioc]
  omega

private lemma cauchy_expand_m (a M N : ℕ) (α β : ℕ → ℂ) :
    ‖∑ m ∈ Finset.Ioc M (2 * M),
        ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n => Nat.Coprime m n),
          α m * β n * e (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖ ^ 2 ≤
    (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
      ∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
        ‖β n₁‖ * ‖β n₂‖ *
          ‖∑ m ∈ (Finset.Ioc M (2 * M)).filter (fun m => Nat.Coprime m n₁ ∧ Nat.Coprime m n₂),
            e (((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) / (n₁ : ℝ) -
                ((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) / (n₂ : ℝ))‖ := by
  let Mset := Finset.Ioc M (2 * M)
  let Nset := Finset.Ioc N (2 * N)
  let ph : ℕ → ℕ → ℂ := fun m n => e (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))
  let S : ℕ → ℂ := fun m => ∑ n ∈ Nset.filter (fun n => Nat.Coprime m n), β n * ph m n
  have hfac :
      ∑ m ∈ Mset, ∑ n ∈ Nset.filter (fun n => Nat.Coprime m n), α m * β n * ph m n =
      ∑ m ∈ Mset, α m * S m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hcs : ‖∑ m ∈ Mset, α m * S m‖ ^ 2 ≤
      (∑ m ∈ Mset, ‖α m‖ ^ 2) * (∑ m ∈ Mset, ‖S m‖ ^ 2) := by
    have h1 : ‖∑ m ∈ Mset, α m * S m‖ ≤ ∑ m ∈ Mset, ‖α m‖ * ‖S m‖ := by
      calc
        ‖∑ m ∈ Mset, α m * S m‖ ≤ ∑ m ∈ Mset, ‖α m * S m‖ := norm_sum_le _ _
        _ = ∑ m ∈ Mset, ‖α m‖ * ‖S m‖ := Finset.sum_congr rfl fun _ _ => norm_mul _ _
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Mset (fun m => ‖α m‖) (fun m => ‖S m‖))
  have hexp :
      ((∑ m ∈ Mset, ‖S m‖ ^ 2 : ℝ) : ℂ) =
      ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset, β n₁ * starRingEnd ℂ (β n₂) *
        ∑ m ∈ Mset.filter (fun m => Nat.Coprime m n₁ ∧ Nat.Coprime m n₂),
          e (((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) / (n₁ : ℝ) -
              ((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) / (n₂ : ℝ)) := by
    calc
      ((∑ m ∈ Mset, ‖S m‖ ^ 2 : ℝ) : ℂ)
        = ∑ m ∈ Mset, S m * starRingEnd ℂ (S m) := by
            rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [mul_comm, Complex.conj_mul']
            push_cast
            rfl
      _ = ∑ m ∈ Mset, ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset,
            if Nat.Coprime m n₁ ∧ Nat.Coprime m n₂ then
              β n₁ * starRingEnd ℂ (β n₂) *
                e (((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) / (n₁ : ℝ) -
                    ((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) / (n₂ : ℝ))
            else 0 := by
            refine Finset.sum_congr rfl fun m _ => ?_
            dsimp only [S]
            rw [map_sum, Finset.sum_mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun n₁ _ => ?_
            by_cases h1 : Nat.Coprime m n₁
            · rw [if_pos h1, Finset.sum_filter]
              refine Finset.sum_congr rfl fun n₂ _ => ?_
              by_cases h2 : Nat.Coprime m n₂
              · rw [if_pos h2, if_pos ⟨h1, h2⟩, map_mul]
                have hpe : ph m n₁ * starRingEnd ℂ (ph m n₂) =
                    e (((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) / (n₁ : ℝ) -
                        ((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) / (n₂ : ℝ)) := by
                  dsimp only [ph]
                  rw [star_e, ← e_sub]
                rw [← hpe]
                ring
              · rw [if_neg h2, if_neg (by tauto)]
            · rw [if_neg h1]
              symm
              refine Finset.sum_eq_zero fun n₂ _ => by rw [if_neg (by tauto)]
      _ = ∑ n₁ ∈ Nset, ∑ m ∈ Mset, ∑ n₂ ∈ Nset,
            if Nat.Coprime m n₁ ∧ Nat.Coprime m n₂ then
              β n₁ * starRingEnd ℂ (β n₂) *
                e (((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) / (n₁ : ℝ) -
                    ((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) / (n₂ : ℝ))
            else 0 := Finset.sum_comm
      _ = ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset, ∑ m ∈ Mset,
            if Nat.Coprime m n₁ ∧ Nat.Coprime m n₂ then
              β n₁ * starRingEnd ℂ (β n₂) *
                e (((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) / (n₁ : ℝ) -
                    ((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) / (n₂ : ℝ))
            else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
  have hSnorm :
      ∑ m ∈ Mset, ‖S m‖ ^ 2 ≤
      ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset,
        ‖β n₁‖ * ‖β n₂‖ *
          ‖∑ m ∈ Mset.filter (fun m => Nat.Coprime m n₁ ∧ Nat.Coprime m n₂),
            e (((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) / (n₁ : ℝ) -
                ((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) / (n₂ : ℝ))‖ := by
    have hreal : ∑ m ∈ Mset, ‖S m‖ ^ 2 = ‖((∑ m ∈ Mset, ‖S m‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [hreal, hexp]
    calc
      ‖∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset, β n₁ * starRingEnd ℂ (β n₂) *
          ∑ m ∈ Mset.filter (fun m => Nat.Coprime m n₁ ∧ Nat.Coprime m n₂),
            e (((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) / (n₁ : ℝ) -
                ((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) / (n₂ : ℝ))‖
        ≤ ∑ n₁ ∈ Nset, ‖∑ n₂ ∈ Nset, β n₁ * starRingEnd ℂ (β n₂) *
            ∑ m ∈ Mset.filter (fun m => Nat.Coprime m n₁ ∧ Nat.Coprime m n₂),
              e (((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) / (n₁ : ℝ) -
                  ((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) / (n₂ : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset,
            ‖β n₁ * starRingEnd ℂ (β n₂) *
              ∑ m ∈ Mset.filter (fun m => Nat.Coprime m n₁ ∧ Nat.Coprime m n₂),
                e (((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) / (n₁ : ℝ) -
                    ((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) / (n₂ : ℝ))‖ :=
            Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ = _ := by
            refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
            rw [norm_mul, norm_mul, RCLike.norm_conj]
  rw [hfac]
  exact hcs.trans (mul_le_mul_of_nonneg_left hSnorm (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private lemma cauchy_expand_n (a M N : ℕ) (α β : ℕ → ℂ) :
    ‖∑ m ∈ Finset.Ioc M (2 * M),
        ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n => Nat.Coprime m n),
          α m * β n * e (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖ ^ 2 ≤
    (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) *
      ∑ m₁ ∈ Finset.Ioc M (2 * M), ∑ m₂ ∈ Finset.Ioc M (2 * M),
        ‖α m₁‖ * ‖α m₂‖ *
          ‖∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n => Nat.Coprime m₁ n ∧ Nat.Coprime m₂ n),
            e (((a * (m₁ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ) -
                ((a * (m₂ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖ := by
  let Mset := Finset.Ioc M (2 * M)
  let Nset := Finset.Ioc N (2 * N)
  let ph : ℕ → ℕ → ℂ := fun m n => e (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))
  let T : ℕ → ℂ := fun n => ∑ m ∈ Mset.filter (fun m => Nat.Coprime m n), α m * ph m n
  have hfac :
      ∑ m ∈ Mset, ∑ n ∈ Nset.filter (fun n => Nat.Coprime m n), α m * β n * ph m n =
      ∑ n ∈ Nset, β n * T n := by
    calc
      ∑ m ∈ Mset, ∑ n ∈ Nset.filter (fun n => Nat.Coprime m n), α m * β n * ph m n
        = ∑ m ∈ Mset, ∑ n ∈ Nset, if Nat.Coprime m n then α m * β n * ph m n else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
      _ = ∑ n ∈ Nset, ∑ m ∈ Mset, if Nat.Coprime m n then α m * β n * ph m n else 0 :=
            Finset.sum_comm
      _ = ∑ n ∈ Nset, β n * T n := by
            refine Finset.sum_congr rfl fun n _ => ?_
            dsimp only [T]
            rw [← Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
  have hcs : ‖∑ n ∈ Nset, β n * T n‖ ^ 2 ≤
      (∑ n ∈ Nset, ‖β n‖ ^ 2) * (∑ n ∈ Nset, ‖T n‖ ^ 2) := by
    have h1 : ‖∑ n ∈ Nset, β n * T n‖ ≤ ∑ n ∈ Nset, ‖β n‖ * ‖T n‖ := by
      calc
        ‖∑ n ∈ Nset, β n * T n‖ ≤ ∑ n ∈ Nset, ‖β n * T n‖ := norm_sum_le _ _
        _ = ∑ n ∈ Nset, ‖β n‖ * ‖T n‖ := Finset.sum_congr rfl fun _ _ => norm_mul _ _
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Nset (fun n => ‖β n‖) (fun n => ‖T n‖))
  have hexp :
      ((∑ n ∈ Nset, ‖T n‖ ^ 2 : ℝ) : ℂ) =
      ∑ m₁ ∈ Mset, ∑ m₂ ∈ Mset, α m₁ * starRingEnd ℂ (α m₂) *
        ∑ n ∈ Nset.filter (fun n => Nat.Coprime m₁ n ∧ Nat.Coprime m₂ n),
          e (((a * (m₁ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ) -
              ((a * (m₂ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ)) := by
    calc
      ((∑ n ∈ Nset, ‖T n‖ ^ 2 : ℝ) : ℂ)
        = ∑ n ∈ Nset, T n * starRingEnd ℂ (T n) := by
            rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [mul_comm, Complex.conj_mul']
            push_cast
            rfl
      _ = ∑ n ∈ Nset, ∑ m₁ ∈ Mset, ∑ m₂ ∈ Mset,
            if Nat.Coprime m₁ n ∧ Nat.Coprime m₂ n then
              α m₁ * starRingEnd ℂ (α m₂) *
                e (((a * (m₁ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ) -
                    ((a * (m₂ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))
            else 0 := by
            refine Finset.sum_congr rfl fun n _ => ?_
            dsimp only [T]
            rw [map_sum, Finset.sum_mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun m₁ _ => ?_
            by_cases h1 : Nat.Coprime m₁ n
            · rw [if_pos h1, Finset.sum_filter]
              refine Finset.sum_congr rfl fun m₂ _ => ?_
              by_cases h2 : Nat.Coprime m₂ n
              · rw [if_pos h2, if_pos ⟨h1, h2⟩, map_mul]
                have hpe : ph m₁ n * starRingEnd ℂ (ph m₂ n) =
                    e (((a * (m₁ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ) -
                        ((a * (m₂ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ)) := by
                  dsimp only [ph]
                  rw [star_e, ← e_sub]
                rw [← hpe]
                ring
              · rw [if_neg h2, if_neg (by tauto)]
            · rw [if_neg h1]
              symm
              refine Finset.sum_eq_zero fun m₂ _ => by rw [if_neg (by tauto)]
      _ = ∑ m₁ ∈ Mset, ∑ n ∈ Nset, ∑ m₂ ∈ Mset,
            if Nat.Coprime m₁ n ∧ Nat.Coprime m₂ n then
              α m₁ * starRingEnd ℂ (α m₂) *
                e (((a * (m₁ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ) -
                    ((a * (m₂ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))
            else 0 := Finset.sum_comm
      _ = ∑ m₁ ∈ Mset, ∑ m₂ ∈ Mset, ∑ n ∈ Nset,
            if Nat.Coprime m₁ n ∧ Nat.Coprime m₂ n then
              α m₁ * starRingEnd ℂ (α m₂) *
                e (((a * (m₁ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ) -
                    ((a * (m₂ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))
            else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
  have hTnorm :
      ∑ n ∈ Nset, ‖T n‖ ^ 2 ≤
      ∑ m₁ ∈ Mset, ∑ m₂ ∈ Mset,
        ‖α m₁‖ * ‖α m₂‖ *
          ‖∑ n ∈ Nset.filter (fun n => Nat.Coprime m₁ n ∧ Nat.Coprime m₂ n),
            e (((a * (m₁ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ) -
                ((a * (m₂ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖ := by
    have hreal : ∑ n ∈ Nset, ‖T n‖ ^ 2 = ‖((∑ n ∈ Nset, ‖T n‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [hreal, hexp]
    calc
      ‖∑ m₁ ∈ Mset, ∑ m₂ ∈ Mset, α m₁ * starRingEnd ℂ (α m₂) *
          ∑ n ∈ Nset.filter (fun n => Nat.Coprime m₁ n ∧ Nat.Coprime m₂ n),
            e (((a * (m₁ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ) -
                ((a * (m₂ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖
        ≤ ∑ m₁ ∈ Mset, ‖∑ m₂ ∈ Mset, α m₁ * starRingEnd ℂ (α m₂) *
            ∑ n ∈ Nset.filter (fun n => Nat.Coprime m₁ n ∧ Nat.Coprime m₂ n),
              e (((a * (m₁ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ) -
                  ((a * (m₂ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ m₁ ∈ Mset, ∑ m₂ ∈ Mset,
            ‖α m₁ * starRingEnd ℂ (α m₂) *
              ∑ n ∈ Nset.filter (fun n => Nat.Coprime m₁ n ∧ Nat.Coprime m₂ n),
                e (((a * (m₁ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ) -
                    ((a * (m₂ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖ :=
            Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ = _ := by
            refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
            rw [norm_mul, norm_mul, RCLike.norm_conj]
  rw [hfac]
  exact hcs.trans (mul_le_mul_of_nonneg_left hTnorm (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private lemma sum_bilinear_symm_kernel (X : ℕ) (γ : ℕ → ℂ) (K : ℕ → ℕ → ℝ)
    (hK_nn : ∀ u v, 0 ≤ K u v)
    (hK_symm : ∀ u v, K u v = K v u)
    (R : ℝ) (hR : ∀ u ∈ Finset.Ioc X (2 * X),
      ∑ v ∈ (Finset.Ioc X (2 * X)).filter (fun v => v ≠ u), K u v ≤ R) :
    ∑ u ∈ Finset.Ioc X (2 * X), ∑ v ∈ (Finset.Ioc X (2 * X)).filter (fun v => v ≠ u),
      ‖γ u‖ * ‖γ v‖ * K u v ≤
    R * ∑ u ∈ Finset.Ioc X (2 * X), ‖γ u‖ ^ 2 := by
  let I := Finset.Ioc X (2 * X)
  have hamgm :
      ∑ u ∈ I, ∑ v ∈ I.filter (fun v => v ≠ u), ‖γ u‖ * ‖γ v‖ * K u v ≤
      ∑ u ∈ I, ∑ v ∈ I.filter (fun v => v ≠ u), ((‖γ u‖ ^ 2 + ‖γ v‖ ^ 2) / 2) * K u v := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (hK_nn u v)
    nlinarith [sq_nonneg (‖γ u‖ - ‖γ v‖)]
  have hsplit :
      ∑ u ∈ I, ∑ v ∈ I.filter (fun v => v ≠ u), ((‖γ u‖ ^ 2 + ‖γ v‖ ^ 2) / 2) * K u v =
      (1 / 2) * (∑ u ∈ I, ∑ v ∈ I.filter (fun v => v ≠ u), ‖γ u‖ ^ 2 * K u v) +
      (1 / 2) * (∑ u ∈ I, ∑ v ∈ I.filter (fun v => v ≠ u), ‖γ v‖ ^ 2 * K u v) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hswap :
      ∑ u ∈ I, ∑ v ∈ I.filter (fun v => v ≠ u), ‖γ v‖ ^ 2 * K u v =
      ∑ u ∈ I, ∑ v ∈ I.filter (fun v => v ≠ u), ‖γ u‖ ^ 2 * K u v := by
    calc
      ∑ u ∈ I, ∑ v ∈ I.filter (fun v => v ≠ u), ‖γ v‖ ^ 2 * K u v
        = ∑ u ∈ I, ∑ v ∈ I, if v ≠ u then ‖γ v‖ ^ 2 * K u v else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
      _ = ∑ v ∈ I, ∑ u ∈ I, if v ≠ u then ‖γ v‖ ^ 2 * K u v else 0 := Finset.sum_comm
      _ = ∑ v ∈ I, ∑ u ∈ I, if u ≠ v then ‖γ v‖ ^ 2 * K v u else 0 := by
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
            rw [hK_symm u v]
            by_cases h : u = v
            · simp [h]
            · simp [h, Ne.symm h]
      _ = ∑ u ∈ I, ∑ v ∈ I.filter (fun v => v ≠ u), ‖γ u‖ ^ 2 * K u v := by
            refine Finset.sum_congr rfl fun u _ => (Finset.sum_filter _ _).symm
  rw [hswap] at hsplit
  have hrow :
      ∑ u ∈ I, ∑ v ∈ I.filter (fun v => v ≠ u), ‖γ u‖ ^ 2 * K u v ≤
      R * ∑ u ∈ I, ‖γ u‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [← Finset.mul_sum, mul_comm R]
    exact mul_le_mul_of_nonneg_left (hR u hu) (sq_nonneg _)
  linarith

private lemma sum_norm_mul_norm_le (X : ℕ) (γ : ℕ → ℂ) :
    ∑ u ∈ Finset.Ioc X (2 * X), ∑ v ∈ Finset.Ioc X (2 * X), ‖γ u‖ * ‖γ v‖ ≤
      (X : ℝ) * ∑ u ∈ Finset.Ioc X (2 * X), ‖γ u‖ ^ 2 := by
  let I := Finset.Ioc X (2 * X)
  have hfact : ∑ u ∈ I, ∑ v ∈ I, ‖γ u‖ * ‖γ v‖ = (∑ u ∈ I, ‖γ u‖) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  rw [hfact]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (fun u => ‖γ u‖)
  have hcard : ∑ _u ∈ I, (1 : ℝ) ^ 2 = (X : ℝ) := by
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, I, card_Ioc_double]
  rw [hcard] at hcs
  simpa only [one_mul] using hcs

private lemma trivial_bound (a M N : ℕ) (α β : ℕ → ℂ) :
    ‖∑ m ∈ Finset.Ioc M (2 * M),
        ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n => Nat.Coprime m n),
          α m * β n * e (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖ ≤
    Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
      Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) *
      Real.sqrt ((M : ℝ) * (N : ℝ)) := by
  let Mset := Finset.Ioc M (2 * M)
  let Nset := Finset.Ioc N (2 * N)
  have h1 :
      ‖∑ m ∈ Mset, ∑ n ∈ Nset.filter (fun n => Nat.Coprime m n),
          α m * β n * e (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖ ≤
      (∑ m ∈ Mset, ‖α m‖) * (∑ n ∈ Nset, ‖β n‖) := by
    calc
      ‖∑ m ∈ Mset, ∑ n ∈ Nset.filter (fun n => Nat.Coprime m n),
          α m * β n * e (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖
        ≤ ∑ m ∈ Mset, ‖∑ n ∈ Nset.filter (fun n => Nat.Coprime m n),
            α m * β n * e (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Mset, ∑ n ∈ Nset.filter (fun n => Nat.Coprime m n), ‖α m‖ * ‖β n‖ := by
            refine Finset.sum_le_sum fun m _ => ?_
            calc
              ‖∑ n ∈ Nset.filter (fun n => Nat.Coprime m n),
                  α m * β n * e (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖
                ≤ ∑ n ∈ Nset.filter (fun n => Nat.Coprime m n),
                    ‖α m * β n * e (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖ :=
                  norm_sum_le _ _
              _ = ∑ n ∈ Nset.filter (fun n => Nat.Coprime m n), ‖α m‖ * ‖β n‖ := by
                    refine Finset.sum_congr rfl fun n _ => ?_
                    rw [norm_mul, norm_mul, norm_e, mul_one]
      _ ≤ ∑ m ∈ Mset, ∑ n ∈ Nset, ‖α m‖ * ‖β n‖ := by
            refine Finset.sum_le_sum fun m _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => by positivity)
      _ = (∑ m ∈ Mset, ‖α m‖) * (∑ n ∈ Nset, ‖β n‖) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
  have hα : ∑ m ∈ Mset, ‖α m‖ ≤ Real.sqrt (M : ℝ) * Real.sqrt (∑ m ∈ Mset, ‖α m‖ ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Mset (fun _ => (1 : ℝ)) (fun m => ‖α m‖)
    have hcard : ∑ _m ∈ Mset, (1 : ℝ) ^ 2 = (M : ℝ) := by
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Mset, card_Ioc_double]
    rw [hcard] at hcs
    have h2 : (∑ m ∈ Mset, ‖α m‖) ^ 2 ≤ (M : ℝ) * ∑ m ∈ Mset, ‖α m‖ ^ 2 := by
      simpa only [one_mul] using hcs
    rw [← Real.sqrt_mul (Nat.cast_nonneg M)]
    exact Real.le_sqrt_of_sq_le h2
  have hβ : ∑ n ∈ Nset, ‖β n‖ ≤ Real.sqrt (N : ℝ) * Real.sqrt (∑ n ∈ Nset, ‖β n‖ ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Nset (fun _ => (1 : ℝ)) (fun n => ‖β n‖)
    have hcard : ∑ _n ∈ Nset, (1 : ℝ) ^ 2 = (N : ℝ) := by
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Nset, card_Ioc_double]
    rw [hcard] at hcs
    have h2 : (∑ n ∈ Nset, ‖β n‖) ^ 2 ≤ (N : ℝ) * ∑ n ∈ Nset, ‖β n‖ ^ 2 := by
      simpa only [one_mul] using hcs
    rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
    exact Real.le_sqrt_of_sq_le h2
  calc
    ‖∑ m ∈ Mset, ∑ n ∈ Nset.filter (fun n => Nat.Coprime m n),
        α m * β n * e (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖
      ≤ (Real.sqrt (M : ℝ) * Real.sqrt (∑ m ∈ Mset, ‖α m‖ ^ 2)) *
          (Real.sqrt (N : ℝ) * Real.sqrt (∑ n ∈ Nset, ‖β n‖ ^ 2)) :=
        h1.trans (mul_le_mul hα hβ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
    _ = Real.sqrt (∑ m ∈ Mset, ‖α m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Nset, ‖β n‖ ^ 2) *
          Real.sqrt ((M : ℝ) * (N : ℝ)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg M)]
        ring

private lemma log_add_one_le_rpow (δ : ℝ) (hδ : 0 < δ) (x : ℝ) (hx : 1 ≤ x) :
    Real.log x + 1 ≤ (1 / δ + 1) * x ^ δ := by
  have hx_pos : 0 < x := by linarith
  have h1 : Real.log x ≤ x ^ δ / δ := by
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos δ)
    rw [Real.log_rpow hx_pos] at hlog
    have : δ * Real.log x ≤ x ^ δ := by linarith
    exact (le_div_iff₀ hδ).mpr (by linarith)
  have h2 : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  have hdiv : x ^ δ / δ = (1 / δ) * x ^ δ := by ring
  linarith

private lemma inner_reciprocity_bound (a M N m₁ m₂ : ℕ) (ha : 1 ≤ a) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hm₁ : m₁ ∈ Finset.Ioc M (2 * M)) (hm₂ : m₂ ∈ Finset.Ioc M (2 * M))
    (Q Lq : ℝ) (hQ_nn : 0 ≤ Q) (hLq_nn : 0 ≤ Lq)
    (htau : ((Nat.divisors (Nat.lcm m₁ m₂)).card : ℝ) ≤ Q)
    (hlog : Real.log (Nat.lcm m₁ m₂ : ℝ) + 1 ≤ Lq) :
    ‖∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n => Nat.Coprime m₁ n ∧ Nat.Coprime m₂ n),
        e (((a * (m₁ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ) -
            ((a * (m₂ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖ ≤
    (1 + 2 * Real.pi) *
      ((N : ℝ) * Q *
        ((Nat.gcd (a * Int.natAbs (((m₂ / Nat.gcd m₁ m₂ : ℕ) : ℤ) - ((m₁ / Nat.gcd m₁ m₂ : ℕ) : ℤ)))
          (Nat.lcm m₁ m₂) : ℝ) / (Nat.lcm m₁ m₂ : ℝ)) +
        (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (2 * (M : ℝ) * Q ^ 2 * Lq)) := by
  rw [Finset.mem_Ioc] at hm₁ hm₂
  let d := Nat.gcd m₁ m₂
  let q := Nat.lcm m₁ m₂
  have hq1 : 1 ≤ q := Nat.lcm_pos (by omega) (by omega)
  have hqle : q ≤ 4 * M ^ 2 := by
    have h1 : q ≤ m₁ * m₂ := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul m₁ m₂)
    nlinarith
  let K : ℕ := a / (M * N) + 1
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hK_le : (K : ℝ) ≤ 1 + (a : ℝ) / ((M : ℝ) * (N : ℝ)) := by
    have hdiv : ((a / (M * N) : ℕ) : ℝ) ≤ (a : ℝ) / ((M : ℝ) * (N : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self a (M * N)
    dsimp only [K]
    push_cast
    linarith
  have hK_gt : (a : ℝ) / ((M : ℝ) * (N : ℝ)) ≤ (K : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hposMN : 0 < M * N := Nat.mul_pos (by omega) (by omega)
    have hlt : a < (a / (M * N) + 1) * (M * N) := by
      have h1 := Nat.lt_mul_div_succ a hposMN
      nlinarith
    have hle : a ≤ K * (M * N) := le_of_lt hlt
    exact_mod_cast hle
  let b : ℤ := (a : ℤ) * (((m₁ / d : ℕ) : ℤ) - ((m₂ / d : ℕ) : ℤ))
  let f : ℕ → ℂ := fun n =>
    if Nat.Coprime n q then e ((b : ℝ) * ((n : ZMod q)⁻¹.val : ℝ) / (q : ℝ)) else 0
  let w : ℕ → ℂ := fun n =>
    e ((a : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ)) / ((m₁ : ℝ) * (m₂ : ℝ) * (n : ℝ)))
  let ker : ℝ :=
    (Nat.gcd (a * Int.natAbs (((m₂ / d : ℕ) : ℤ) - ((m₁ / d : ℕ) : ℤ))) q : ℝ) / (q : ℝ)
  have hrew :
      ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n => Nat.Coprime m₁ n ∧ Nat.Coprime m₂ n),
        e (((a * (m₁ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ) -
            ((a * (m₂ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ)) =
      ∑ n ∈ Finset.Ioc N (2 * N), f n * w n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    have hcop_iff : (Nat.Coprime m₁ n ∧ Nat.Coprime m₂ n) ↔ Nat.Coprime n q := by
      constructor
      · rintro ⟨h1, h2⟩; exact coprime_lcm_right h1.symm h2.symm
      · intro hnq
        exact ⟨(hnq.coprime_dvd_right (Nat.dvd_lcm_left m₁ m₂)).symm,
          (hnq.coprime_dvd_right (Nat.dvd_lcm_right m₁ m₂)).symm⟩
    by_cases hc : Nat.Coprime m₁ n ∧ Nat.Coprime m₂ n
    · rw [if_pos hc]
      dsimp only [f, w]
      rw [if_pos (hcop_iff.mp hc)]
      exact phase_merge_reciprocity a n m₁ m₂ (by omega) (by omega) (by omega) hc.1 hc.2
    · rw [if_neg hc]
      dsimp only [f]
      rw [if_neg (mt hcop_iff.mpr hc), zero_mul]
  have hV_bound : ∀ n : ℕ, N + 1 ≤ n →
      ‖w n - w (n + 1)‖ ≤ 2 * Real.pi * (a : ℝ) / ((M : ℝ) * (N : ℝ) ^ 2) := by
    intro n hn
    have h1 := norm_e_sub_le
      ((a : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ)) / ((m₁ : ℝ) * (m₂ : ℝ) * (n : ℝ)))
      ((a : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ)) / ((m₁ : ℝ) * (m₂ : ℝ) * ((n + 1 : ℕ) : ℝ)))
    have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (show 0 < m₁ by omega)
    have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (show 0 < m₂ by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hm1R : (M : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁.1
    have hm2R : (M : ℝ) < (m₂ : ℝ) := by exact_mod_cast hm₂.1
    have hm1_2 : (m₁ : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hm₁.2
    have hm2_2 : (m₂ : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hm₂.2
    have hnR : (N : ℝ) < (n : ℝ) := by exact_mod_cast (show N < n by omega)
    have hdiff_eq :
        (a : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ)) / ((m₁ : ℝ) * (m₂ : ℝ) * (n : ℝ)) -
        (a : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ)) / ((m₁ : ℝ) * (m₂ : ℝ) * ((n + 1 : ℕ) : ℝ)) =
        (a : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ)) / ((m₁ : ℝ) * (m₂ : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
      push_cast
      field_simp [hm1_pos.ne', hm2_pos.ne', hn_pos.ne', hn1_pos.ne']
      ring
    have hden_pos : (0 : ℝ) < (m₁ : ℝ) * (m₂ : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by positivity
    rw [hdiff_eq, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg a), abs_of_pos hden_pos] at h1
    have habs_m : |(m₂ : ℝ) - (m₁ : ℝ)| ≤ (M : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have hden_ge : (M : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤ (m₁ : ℝ) * (m₂ : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      have h1' : (M : ℝ) ^ 2 ≤ (m₁ : ℝ) * (m₂ : ℝ) := by nlinarith
      have h2' : (N : ℝ) ^ 2 ≤ (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by
        have : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      have := mul_le_mul h1' h2' (by positivity) (by positivity)
      linarith
    have hfrac :
        (a : ℝ) * |(m₂ : ℝ) - (m₁ : ℝ)| / ((m₁ : ℝ) * (m₂ : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
        (a : ℝ) / ((M : ℝ) * (N : ℝ) ^ 2) := by
      have hnum : (a : ℝ) * |(m₂ : ℝ) - (m₁ : ℝ)| ≤ (a : ℝ) * (M : ℝ) :=
        mul_le_mul_of_nonneg_left habs_m (Nat.cast_nonneg a)
      calc
        (a : ℝ) * |(m₂ : ℝ) - (m₁ : ℝ)| / ((m₁ : ℝ) * (m₂ : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ))
          ≤ ((a : ℝ) * (M : ℝ)) / ((M : ℝ) ^ 2 * (N : ℝ) ^ 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden_ge
        _ = (a : ℝ) / ((M : ℝ) * (N : ℝ) ^ 2) := by
            have hMR : (M : ℝ) ≠ 0 := by positivity
            field_simp [hMR]
    calc
      ‖w n - w (n + 1)‖
        ≤ 2 * Real.pi *
            ((a : ℝ) * |(m₂ : ℝ) - (m₁ : ℝ)| / ((m₁ : ℝ) * (m₂ : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ))) := h1
      _ ≤ 2 * Real.pi * ((a : ℝ) / ((M : ℝ) * (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 2 * Real.pi * (a : ℝ) / ((M : ℝ) * (N : ℝ) ^ 2) := by ring
  have hbabs : b.natAbs = a * Int.natAbs (((m₂ / d : ℕ) : ℤ) - ((m₁ / d : ℕ) : ℤ)) := by
    dsimp only [b]
    rw [Int.natAbs_mul, Int.natAbs_natCast, ← Int.natAbs_neg, neg_sub]
  have hsqrtq : Real.sqrt (q : ℝ) ≤ 2 * (M : ℝ) := by
    have hqR : (q : ℝ) ≤ (2 * (M : ℝ)) ^ 2 := by
      have : (q : ℝ) ≤ ((4 * M ^ 2 : ℕ) : ℝ) := by exact_mod_cast hqle
      push_cast at this
      linarith
    exact (Real.sqrt_le_sqrt hqR).trans (by rw [Real.sqrt_sq (by positivity)])
  have hpart_piece : ∀ j ∈ Finset.range K,
      ‖∑ n ∈ Finset.Ioc (N + j * N / K) (N + (j + 1) * N / K), f n * w n‖ ≤
      (1 + 2 * Real.pi) *
        ((((N + (j + 1) * N / K) - (N + j * N / K) : ℕ) : ℝ) * Q * ker +
          2 * (M : ℝ) * Q ^ 2 * Lq) := by
    intro j _
    set A := N + j * N / K
    set B := N + (j + 1) * N / K
    have hAB : A ≤ B :=
      Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right N (Nat.le_succ j))) N
    set Sj : ℝ := ((B - A : ℕ) : ℝ) * Q * ker + 2 * (M : ℝ) * Q ^ 2 * Lq
    have habel := abel_sum_Ioc A B hAB f w (2 * Real.pi * (a : ℝ) / ((M : ℝ) * (N : ℝ) ^ 2)) Sj
      (by positivity) (by positivity)
      (fun n _ => norm_e _)
      (fun n hn => hV_bound n (by
        rw [Finset.mem_Ico] at hn
        have : N + 1 ≤ A + 1 := Nat.add_le_add_right (Nat.le_add_right N _) 1
        exact this.trans hn.1))
      (fun C hAC hCB => by
        have hsumf : ∑ n ∈ Finset.Ioc A C, f n =
            ∑ n ∈ (Finset.Ioc A C).filter (fun n => Nat.Coprime n q),
              e ((b : ℝ) * ((n : ZMod q)⁻¹.val : ℝ) / (q : ℝ)) := by
          dsimp only [f]
          rw [Finset.sum_filter]
        rw [hsumf]
        have hbnd := incomplete_kloosterman_bound q hq1 b A C hAC
        have hCA : ((C - A : ℕ) : ℝ) ≤ ((B - A : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le_sub_right hCB A
        calc
          ‖∑ n ∈ (Finset.Ioc A C).filter (fun n => Nat.Coprime n q),
              e ((b : ℝ) * ((n : ZMod q)⁻¹.val : ℝ) / (q : ℝ))‖
            ≤ ((C - A : ℕ) : ℝ) / (q : ℝ) * ((Nat.divisors q).card : ℝ) * (Nat.gcd b.natAbs q : ℝ) +
                ((Nat.divisors q).card : ℝ) ^ 2 * (Real.log (q : ℝ) + 1) * Real.sqrt (q : ℝ) := hbnd
          _ ≤ Sj := by
                dsimp only [Sj]
                refine add_le_add ?_ ?_
                · have hrew' : ((C - A : ℕ) : ℝ) / (q : ℝ) * ((Nat.divisors q).card : ℝ) *
                      (Nat.gcd b.natAbs q : ℝ) =
                      ((C - A : ℕ) : ℝ) * ((Nat.divisors q).card : ℝ) * ker := by
                    dsimp only [ker]
                    rw [hbabs]
                    ring
                  rw [hrew']
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul hCA htau (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
                · have hsq : ((Nat.divisors q).card : ℝ) ^ 2 ≤ Q ^ 2 :=
                    pow_le_pow_left₀ (Nat.cast_nonneg _) htau 2
                  have h1 : ((Nat.divisors q).card : ℝ) ^ 2 * (Real.log (q : ℝ) + 1) ≤ Q ^ 2 * Lq :=
                    mul_le_mul hsq hlog
                      (by have := Real.log_nonneg (by exact_mod_cast hq1 : (1 : ℝ) ≤ q); linarith)
                      (by positivity)
                  have h2 := mul_le_mul h1 hsqrtq (Real.sqrt_nonneg _) (by positivity)
                  linarith)
    have hlen_le : ((B - A - 1 : ℕ) : ℝ) ≤ (N : ℝ) / (K : ℝ) := by
      have hKpos : 0 < K := Nat.succ_pos _
      have hnat : B - A - 1 ≤ N / K := by
        have h1 : B - A = (j + 1) * N / K - j * N / K := Nat.add_sub_add_left N _ _
        have h2 : (j + 1) * N = j * N + N := by ring
        have h3 : (j * N + N) / K ≤ j * N / K + N / K + 1 := by
          have hrem1 := Nat.div_add_mod (j * N) K
          have hrem2 := Nat.div_add_mod N K
          have hlt1 := Nat.mod_lt (j * N) hKpos
          have hlt2 := Nat.mod_lt N hKpos
          have hsum_lt : j * N + N < K * (j * N / K + N / K + 2) := by nlinarith
          have hdiv_lt : (j * N + N) / K < j * N / K + N / K + 2 :=
            (Nat.div_lt_iff_lt_mul hKpos).mpr (by linarith)
          exact Nat.lt_succ_iff.mp hdiv_lt
        rw [h1, h2]
        have h4 : (j * N + N) / K - j * N / K ≤ N / K + 1 :=
          Nat.sub_le_of_le_add (by linarith [h3])
        exact Nat.sub_le_of_le_add h4
      have hdivR : ((N / K : ℕ) : ℝ) ≤ (N : ℝ) / (K : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self N K
      exact (by exact_mod_cast hnat : ((B - A - 1 : ℕ) : ℝ) ≤ ((N / K : ℕ) : ℝ)).trans hdivR
    have hvar_le : ((B - A - 1 : ℕ) : ℝ) * (2 * Real.pi * (a : ℝ) / ((M : ℝ) * (N : ℝ) ^ 2)) ≤
        2 * Real.pi := by
      calc
        ((B - A - 1 : ℕ) : ℝ) * (2 * Real.pi * (a : ℝ) / ((M : ℝ) * (N : ℝ) ^ 2))
          ≤ ((N : ℝ) / (K : ℝ)) * (2 * Real.pi * (a : ℝ) / ((M : ℝ) * (N : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hlen_le (by positivity)
        _ = 2 * Real.pi * ((a : ℝ) / ((M : ℝ) * (N : ℝ)) / (K : ℝ)) := by
            have hNR : (N : ℝ) ≠ 0 := by positivity
            have hMR : (M : ℝ) ≠ 0 := by positivity
            have hKR : (K : ℝ) ≠ 0 := by positivity
            field_simp [hNR, hMR, hKR]
        _ ≤ 2 * Real.pi * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (div_le_one (by positivity)).mpr hK_gt
        _ = 2 * Real.pi := mul_one _
    exact habel.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have htelescope :
      ∑ j ∈ Finset.range K, (((N + (j + 1) * N / K) - (N + j * N / K) : ℕ) : ℝ) = (N : ℝ) := by
    have hnat : ∑ j ∈ Finset.range K, ((N + (j + 1) * N / K) - (N + j * N / K)) = N := by
      have haux : ∀ r : ℕ,
          ∑ j ∈ Finset.range r, ((N + (j + 1) * N / K) - (N + j * N / K)) = r * N / K := by
        intro r
        induction r with
        | zero => simp
        | succ s ih =>
          rw [Finset.sum_range_succ, ih]
          have hmono : s * N / K ≤ (s + 1) * N / K :=
            Nat.div_le_div_right (Nat.mul_le_mul_right N (Nat.le_succ s))
          omega
      rw [haux K, Nat.mul_div_cancel_left N (Nat.succ_pos _)]
    exact_mod_cast hnat
  rw [hrew, sum_Ioc_partition N K hK1 (fun n => f n * w n)]
  calc
    ‖∑ j ∈ Finset.range K,
        ∑ n ∈ Finset.Ioc (N + j * N / K) (N + (j + 1) * N / K), f n * w n‖
      ≤ ∑ j ∈ Finset.range K,
          ‖∑ n ∈ Finset.Ioc (N + j * N / K) (N + (j + 1) * N / K), f n * w n‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range K,
          (1 + 2 * Real.pi) *
            ((((N + (j + 1) * N / K) - (N + j * N / K) : ℕ) : ℝ) * Q * ker +
              2 * (M : ℝ) * Q ^ 2 * Lq) := Finset.sum_le_sum hpart_piece
    _ = (1 + 2 * Real.pi) *
          ((∑ j ∈ Finset.range K, (((N + (j + 1) * N / K) - (N + j * N / K) : ℕ) : ℝ)) *
            Q * ker + (K : ℝ) * (2 * (M : ℝ) * Q ^ 2 * Lq)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (1 + 2 * Real.pi) * ((N : ℝ) * Q * ker +
          (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (2 * (M : ℝ) * Q ^ 2 * Lq)) := by
          rw [htelescope]
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right hK_le (by positivity)

set_option maxHeartbeats 800000 in
private lemma case_N_le_M (ε : ℝ) (hε : 0 < ε) (D : ℝ) (hD1 : 1 ≤ D)
    (hD : ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ D * (n : ℝ) ^ (ε / 4))
    (a M N : ℕ) (ha : 1 ≤ a) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hNM : N ≤ M) (ha_lt : a < M ^ 2) (α β : ℕ → ℂ) :
    ‖∑ m ∈ Finset.Ioc M (2 * M),
        ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n => Nat.Coprime m n),
          α m * β n * e (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖ ^ 2 ≤
    ((4 * (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) + 1) * (((M * N : ℕ) : ℝ) ^ (2 * ε))) *
      (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
      (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) *
      ((M : ℝ) + (N : ℝ) ^ 2) := by
  have hMN1 : (1 : ℝ) ≤ ((M * N : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos (by omega) (by omega))
  have hN2_le : ((4 * N ^ 2 : ℕ) : ℝ) ≤ 4 * ((M * N : ℕ) : ℝ) := by
    have hnat : N ^ 2 ≤ M * N := by nlinarith
    have hnat4 : 4 * N ^ 2 ≤ 4 * (M * N) := Nat.mul_le_mul_left 4 hnat
    exact_mod_cast hnat4
  have ha_le : (a : ℝ) ≤ ((M * N : ℕ) : ℝ) ^ 2 := by
    have hMle : M ≤ M * N := Nat.le_mul_of_pos_right M (by omega)
    have hnat : a ≤ (M * N) ^ 2 := by nlinarith
    exact_mod_cast hnat
  have hdiv_a : ((Nat.divisors a).card : ℝ) ≤ D * ((M * N : ℕ) : ℝ) ^ (ε / 2) := by
    calc
      ((Nat.divisors a).card : ℝ) ≤ D * (a : ℝ) ^ (ε / 4) := hD a ha
      _ ≤ D * (((M * N : ℕ) : ℝ) ^ 2) ^ (ε / 4) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) ha_le (by positivity))
              (by positivity)
      _ = D * ((M * N : ℕ) : ℝ) ^ (ε / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 2; ring
  have hdiv_q : ∀ q : ℕ, 1 ≤ q → q ≤ 4 * N ^ 2 →
      ((Nat.divisors q).card : ℝ) ≤ D * (4 : ℝ) ^ (ε / 4) * ((M * N : ℕ) : ℝ) ^ (ε / 4) := by
    intro q hq1 hqle
    have hqR : (q : ℝ) ≤ 4 * ((M * N : ℕ) : ℝ) :=
      (by exact_mod_cast hqle : (q : ℝ) ≤ ((4 * N ^ 2 : ℕ) : ℝ)).trans hN2_le
    calc
      ((Nat.divisors q).card : ℝ) ≤ D * (q : ℝ) ^ (ε / 4) := hD q hq1
      _ ≤ D * (4 * ((M * N : ℕ) : ℝ)) ^ (ε / 4) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hqR (by positivity))
              (by positivity)
      _ = D * (4 : ℝ) ^ (ε / 4) * ((M * N : ℕ) : ℝ) ^ (ε / 4) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hdiv_n : ∀ n : ℕ, n ∈ Finset.Ioc N (2 * N) →
      ((Nat.divisors n).card : ℝ) ≤ D * (4 : ℝ) ^ (ε / 4) * ((M * N : ℕ) : ℝ) ^ (ε / 4) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    exact hdiv_q n (by omega) (by nlinarith)
  let Q := D * (4 : ℝ) ^ (ε / 4) * ((M * N : ℕ) : ℝ) ^ (ε / 4)
  let Lq := (4 / ε + 1) * (4 : ℝ) ^ (ε / 4) * ((M * N : ℕ) : ℝ) ^ (ε / 4)
  have hlog_q : ∀ q : ℕ, 1 ≤ q → q ≤ 4 * N ^ 2 → Real.log (q : ℝ) + 1 ≤ Lq := by
    intro q hq1 hqle
    have hqR : (q : ℝ) ≤ 4 * ((M * N : ℕ) : ℝ) :=
      (by exact_mod_cast hqle : (q : ℝ) ≤ ((4 * N ^ 2 : ℕ) : ℝ)).trans hN2_le
    have h1 := log_add_one_le_rpow (ε / 4) (by positivity) (q : ℝ) (by exact_mod_cast hq1)
    have h2 : (q : ℝ) ^ (ε / 4) ≤ (4 : ℝ) ^ (ε / 4) * ((M * N : ℕ) : ℝ) ^ (ε / 4) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hqR (by positivity)
    have h4e : 1 / (ε / 4) + 1 = 4 / ε + 1 := by field_simp [hε.ne']
    rw [h4e] at h1
    calc
      Real.log (q : ℝ) + 1 ≤ (4 / ε + 1) * (q : ℝ) ^ (ε / 4) := h1
      _ ≤ (4 / ε + 1) * ((4 : ℝ) ^ (ε / 4) * ((M * N : ℕ) : ℝ) ^ (ε / 4)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Lq := by dsimp [Lq]; ring
  have hcs := cauchy_expand_m a M N α β
  let Mset := Finset.Ioc M (2 * M)
  let Nset := Finset.Ioc N (2 * N)
  let inner : ℕ → ℕ → ℝ := fun n₁ n₂ =>
    ‖∑ m ∈ Mset.filter (fun m => Nat.Coprime m n₁ ∧ Nat.Coprime m n₂),
      e (((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) / (n₁ : ℝ) -
          ((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) / (n₂ : ℝ))‖
  have hdiag_off :
      ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset, ‖β n₁‖ * ‖β n₂‖ * inner n₁ n₂ =
      (∑ n₁ ∈ Nset, ‖β n₁‖ ^ 2 * inner n₁ n₁) +
      (∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset.filter (fun n₂ => n₂ ≠ n₁), ‖β n₁‖ * ‖β n₂‖ * inner n₁ n₂) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    have hpart : Nset = insert n₁ (Nset.filter (fun n₂ => n₂ ≠ n₁)) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro hx; by_cases h : x = n₁ <;> simp [h, hx]
      · rintro (rfl | ⟨hx, _⟩); exact hn₁; exact hx
    have hnot : n₁ ∉ Nset.filter (fun n₂ => n₂ ≠ n₁) := by simp
    conv_lhs => rw [hpart]
    rw [Finset.sum_insert hnot, sq]
  have hdiag : ∑ n₁ ∈ Nset, ‖β n₁‖ ^ 2 * inner n₁ n₁ ≤
      (M : ℝ) * ∑ n₁ ∈ Nset, ‖β n₁‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n₁ _ => ?_
    rw [mul_comm (M : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    dsimp only [inner]
    calc
      ‖∑ m ∈ Mset.filter (fun m => Nat.Coprime m n₁ ∧ Nat.Coprime m n₁),
          e (((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) / (n₁ : ℝ) -
              ((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) / (n₁ : ℝ))‖
        ≤ ∑ m ∈ Mset.filter (fun m => Nat.Coprime m n₁ ∧ Nat.Coprime m n₁),
            ‖e (((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) / (n₁ : ℝ) -
                ((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) / (n₁ : ℝ))‖ := norm_sum_le _ _
      _ = (((Mset.filter (fun m => Nat.Coprime m n₁ ∧ Nat.Coprime m n₁)).card : ℕ) : ℝ) := by
            simp [norm_e]
      _ ≤ ((Mset.card : ℕ) : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ = (M : ℝ) := by simp only [Mset, card_Ioc_double]
  let Kker : ℕ → ℕ → ℝ := fun n₁ n₂ =>
    (Nat.gcd (a * Int.natAbs (((n₂ / Nat.gcd n₁ n₂ : ℕ) : ℤ) - ((n₁ / Nat.gcd n₁ n₂ : ℕ) : ℤ)))
      (Nat.lcm n₁ n₂) : ℝ) / (Nat.lcm n₁ n₂ : ℝ)
  have hoff_term : ∀ n₁ ∈ Nset, ∀ n₂ ∈ Nset.filter (fun n₂ => n₂ ≠ n₁),
      inner n₁ n₂ ≤ (M : ℝ) * Q * Kker n₁ n₂ + 2 * (N : ℝ) * Q ^ 2 * Lq := by
    intro n₁ hn₁ n₂ hn₂
    rcases Finset.mem_filter.mp hn₂ with ⟨hn₂I, _⟩
    rw [Finset.mem_Ioc] at hn₁ hn₂I
    let d := Nat.gcd n₁ n₂
    let q := Nat.lcm n₁ n₂
    have hq1 : 1 ≤ q := Nat.lcm_pos (by omega) (by omega)
    have hqle : q ≤ 4 * N ^ 2 := by
      have h1 : q ≤ n₁ * n₂ := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul n₁ n₂)
      nlinarith
    let b : ℤ := (a : ℤ) * (((n₂ / d : ℕ) : ℤ) - ((n₁ / d : ℕ) : ℤ))
    have hfilt :
        Mset.filter (fun m => Nat.Coprime m n₁ ∧ Nat.Coprime m n₂) =
        Mset.filter (fun m => Nat.Coprime m q) := by
      ext m
      simp only [Finset.mem_filter, q]
      exact ⟨fun ⟨hm, h1, h2⟩ => ⟨hm, coprime_lcm_right h1 h2⟩,
        fun ⟨hm, hq⟩ => ⟨hm, hq.coprime_dvd_right (Nat.dvd_lcm_left n₁ n₂),
          hq.coprime_dvd_right (Nat.dvd_lcm_right n₁ n₂)⟩⟩
    have hsum_eq :
        ∑ m ∈ Mset.filter (fun m => Nat.Coprime m n₁ ∧ Nat.Coprime m n₂),
          e (((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) / (n₁ : ℝ) -
              ((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) / (n₂ : ℝ)) =
        ∑ m ∈ Mset.filter (fun m => Nat.Coprime m q),
          e ((b : ℝ) * ((m : ZMod q)⁻¹.val : ℝ) / (q : ℝ)) := by
      rw [hfilt]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_filter] at hm
      have h1 := hm.2.coprime_dvd_right (Nat.dvd_lcm_left n₁ n₂)
      have h2 := hm.2.coprime_dvd_right (Nat.dvd_lcm_right n₁ n₂)
      exact phase_merge_direct a m n₁ n₂ (by omega) (by omega) h1 h2
    dsimp only [inner]
    rw [hsum_eq]
    have hbnd := incomplete_kloosterman_bound q hq1 b M (2 * M) (by omega)
    have h2MM : (2 * M - M : ℕ) = M := by omega
    rw [h2MM] at hbnd
    have hbabs : b.natAbs = a * Int.natAbs (((n₂ / d : ℕ) : ℤ) - ((n₁ / d : ℕ) : ℤ)) := by
      dsimp only [b]
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have htau : ((Nat.divisors q).card : ℝ) ≤ Q := hdiv_q q hq1 hqle
    have hlog : Real.log (q : ℝ) + 1 ≤ Lq := hlog_q q hq1 hqle
    have hsqrtq : Real.sqrt (q : ℝ) ≤ 2 * (N : ℝ) := by
      have hqR : (q : ℝ) ≤ (2 * (N : ℝ)) ^ 2 := by
        have : (q : ℝ) ≤ ((4 * N ^ 2 : ℕ) : ℝ) := by exact_mod_cast hqle
        push_cast at this
        linarith
      exact (Real.sqrt_le_sqrt hqR).trans (by rw [Real.sqrt_sq (by positivity)])
    calc
      ‖∑ m ∈ Mset.filter (fun m => Nat.Coprime m q),
          e ((b : ℝ) * ((m : ZMod q)⁻¹.val : ℝ) / (q : ℝ))‖
        ≤ (M : ℝ) / (q : ℝ) * ((Nat.divisors q).card : ℝ) * (Nat.gcd b.natAbs q : ℝ) +
            ((Nat.divisors q).card : ℝ) ^ 2 * (Real.log (q : ℝ) + 1) * Real.sqrt (q : ℝ) := hbnd
      _ ≤ (M : ℝ) * Q * Kker n₁ n₂ + 2 * (N : ℝ) * Q ^ 2 * Lq := by
            refine add_le_add ?_ ?_
            · have hrew : (M : ℝ) / (q : ℝ) * ((Nat.divisors q).card : ℝ) * (Nat.gcd b.natAbs q : ℝ) =
                  (M : ℝ) * ((Nat.divisors q).card : ℝ) * Kker n₁ n₂ := by
                dsimp only [Kker, q, d]
                rw [hbabs]
                ring
              rw [hrew]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left htau (Nat.cast_nonneg _)) (by positivity)
            · have hsq : ((Nat.divisors q).card : ℝ) ^ 2 ≤ Q ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) htau 2
              have h1 : ((Nat.divisors q).card : ℝ) ^ 2 * (Real.log (q : ℝ) + 1) ≤ Q ^ 2 * Lq :=
                mul_le_mul hsq hlog
                  (by have := Real.log_nonneg (by exact_mod_cast hq1 : (1 : ℝ) ≤ q); linarith)
                  (by positivity)
              have h2 := mul_le_mul h1 hsqrtq (Real.sqrt_nonneg _) (by positivity)
              linarith
  have hoff :
      ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset.filter (fun n₂ => n₂ ≠ n₁), ‖β n₁‖ * ‖β n₂‖ * inner n₁ n₂ ≤
      (2 * (M : ℝ) * Q ^ 3 * (D * ((M * N : ℕ) : ℝ) ^ (ε / 2)) + 2 * (N : ℝ) ^ 2 * Q ^ 2 * Lq) *
        ∑ n ∈ Nset, ‖β n‖ ^ 2 := by
    have hsplit_off :
        ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset.filter (fun n₂ => n₂ ≠ n₁), ‖β n₁‖ * ‖β n₂‖ * inner n₁ n₂ ≤
        (M : ℝ) * Q * (∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset.filter (fun n₂ => n₂ ≠ n₁),
          ‖β n₁‖ * ‖β n₂‖ * Kker n₁ n₂) +
        (2 * (N : ℝ) * Q ^ 2 * Lq) *
          (∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset.filter (fun n₂ => n₂ ≠ n₁), ‖β n₁‖ * ‖β n₂‖) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ => ?_
      have h1 := mul_le_mul_of_nonneg_left (hoff_term n₁ hn₁ n₂ hn₂)
        (mul_nonneg (norm_nonneg (β n₁)) (norm_nonneg (β n₂)))
      linarith
    have hker_symm : ∀ u v, Kker u v = Kker v u := by
      intro u v
      dsimp only [Kker]
      rw [Nat.gcd_comm u v, Nat.lcm_comm u v]
      have habs : Int.natAbs (((v / Nat.gcd v u : ℕ) : ℤ) - ((u / Nat.gcd v u : ℕ) : ℤ)) =
          Int.natAbs (((u / Nat.gcd v u : ℕ) : ℤ) - ((v / Nat.gcd v u : ℕ) : ℤ)) := by
        rw [← Int.natAbs_neg, neg_sub]
      rw [habs]
    have hrow : ∀ u ∈ Nset, ∑ v ∈ Nset.filter (fun v => v ≠ u), Kker u v ≤
        2 * Q ^ 2 * (D * ((M * N : ℕ) : ℝ) ^ (ε / 2)) := by
      intro u hu
      have hrb := row_sum_gcd_lcm_bound a N ha hN u hu
      have hdu : ((Nat.divisors u).card : ℝ) ^ 2 ≤ Q ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv_n u hu) 2
      calc
        ∑ v ∈ Nset.filter (fun v => v ≠ u), Kker u v
          ≤ 2 * ((Nat.divisors u).card : ℝ) ^ 2 * ((Nat.divisors a).card : ℝ) := hrb
        _ ≤ 2 * Q ^ 2 * (D * ((M * N : ℕ) : ℝ) ^ (ε / 2)) := by
              refine mul_le_mul ?_ hdiv_a (Nat.cast_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_left hdu (by positivity)
    have hpart1 := sum_bilinear_symm_kernel N β Kker (fun _ _ => by positivity) hker_symm
      (2 * Q ^ 2 * (D * ((M * N : ℕ) : ℝ) ^ (ε / 2))) hrow
    have hpart2 :
        ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset.filter (fun n₂ => n₂ ≠ n₁), ‖β n₁‖ * ‖β n₂‖ ≤
        (N : ℝ) * ∑ n ∈ Nset, ‖β n‖ ^ 2 := by
      calc
        ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset.filter (fun n₂ => n₂ ≠ n₁), ‖β n₁‖ * ‖β n₂‖
          ≤ ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset, ‖β n₁‖ * ‖β n₂‖ :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ ≤ (N : ℝ) * ∑ n ∈ Nset, ‖β n‖ ^ 2 := sum_norm_mul_norm_le N β
    have h1 := mul_le_mul_of_nonneg_left hpart1 (by positivity : (0 : ℝ) ≤ (M : ℝ) * Q)
    have h2 := mul_le_mul_of_nonneg_left hpart2 (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) * Q ^ 2 * Lq)
    nlinarith [hsplit_off, h1, h2]
  have hQ_pow : Q ^ 3 * (D * ((M * N : ℕ) : ℝ) ^ (ε / 2)) ≤
      (4 : ℝ) ^ ε * D ^ 4 * ((M * N : ℕ) : ℝ) ^ (2 * ε) := by
    have h4pow : ((4 : ℝ) ^ (ε / 4)) ^ 3 ≤ (4 : ℝ) ^ ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hMNpow : (((M * N : ℕ) : ℝ) ^ (ε / 4)) ^ 3 * ((M * N : ℕ) : ℝ) ^ (ε / 2) ≤
        ((M * N : ℕ) : ℝ) ^ (2 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hMN1 (by linarith)
    have hrew : Q ^ 3 * (D * ((M * N : ℕ) : ℝ) ^ (ε / 2)) =
        D ^ 4 * ((4 : ℝ) ^ (ε / 4)) ^ 3 *
          ((((M * N : ℕ) : ℝ) ^ (ε / 4)) ^ 3 * ((M * N : ℕ) : ℝ) ^ (ε / 2)) := by
      dsimp only [Q]; ring
    rw [hrew]
    calc
      D ^ 4 * ((4 : ℝ) ^ (ε / 4)) ^ 3 *
          ((((M * N : ℕ) : ℝ) ^ (ε / 4)) ^ 3 * ((M * N : ℕ) : ℝ) ^ (ε / 2))
        ≤ D ^ 4 * (4 : ℝ) ^ ε * ((M * N : ℕ) : ℝ) ^ (2 * ε) := by
            refine mul_le_mul ?_ hMNpow (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left h4pow (by positivity)
      _ = (4 : ℝ) ^ ε * D ^ 4 * ((M * N : ℕ) : ℝ) ^ (2 * ε) := by ring
  have hQL_pow : Q ^ 2 * Lq ≤
      (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) * ((M * N : ℕ) : ℝ) ^ (2 * ε) := by
    have h4pow : ((4 : ℝ) ^ (ε / 4)) ^ 3 ≤ (4 : ℝ) ^ ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hMNpow : (((M * N : ℕ) : ℝ) ^ (ε / 4)) ^ 3 ≤ ((M * N : ℕ) : ℝ) ^ (2 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hMN1 (by linarith)
    have hDpow : D ^ 2 ≤ D ^ 4 := pow_le_pow_right₀ hD1 (by omega)
    have hrew : Q ^ 2 * Lq =
        D ^ 2 * (4 / ε + 1) * ((4 : ℝ) ^ (ε / 4)) ^ 3 * (((M * N : ℕ) : ℝ) ^ (ε / 4)) ^ 3 := by
      dsimp only [Q, Lq]; ring
    rw [hrew]
    calc
      D ^ 2 * (4 / ε + 1) * ((4 : ℝ) ^ (ε / 4)) ^ 3 * (((M * N : ℕ) : ℝ) ^ (ε / 4)) ^ 3
        ≤ D ^ 4 * (4 / ε + 1) * (4 : ℝ) ^ ε * ((M * N : ℕ) : ℝ) ^ (2 * ε) := by
            refine mul_le_mul ?_ hMNpow (by positivity) (by positivity)
            refine mul_le_mul ?_ h4pow (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hDpow (by positivity)
      _ = (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) * ((M * N : ℕ) : ℝ) ^ (2 * ε) := by ring
  have h1le_rpow : (1 : ℝ) ≤ ((M * N : ℕ) : ℝ) ^ (2 * ε) :=
    Real.one_le_rpow hMN1 (by positivity)
  have h4ge1 : (1 : ℝ) ≤ 4 / ε + 1 := by
    have : 0 < 4 / ε := by positivity
    linarith
  have hsum_all :
      ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset, ‖β n₁‖ * ‖β n₂‖ * inner n₁ n₂ ≤
      ((4 * (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) + 1) * (((M * N : ℕ) : ℝ) ^ (2 * ε))) *
        ((M : ℝ) + (N : ℝ) ^ 2) * ∑ n ∈ Nset, ‖β n‖ ^ 2 := by
    rw [hdiag_off]
    have hC1 : (M : ℝ) + 2 * (M : ℝ) * Q ^ 3 * (D * ((M * N : ℕ) : ℝ) ^ (ε / 2)) +
        2 * (N : ℝ) ^ 2 * Q ^ 2 * Lq ≤
        ((4 * (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) + 1) * (((M * N : ℕ) : ℝ) ^ (2 * ε))) *
          ((M : ℝ) + (N : ℝ) ^ 2) := by
      have htermM : 2 * (M : ℝ) * (Q ^ 3 * (D * ((M * N : ℕ) : ℝ) ^ (ε / 2))) ≤
          2 * (M : ℝ) * ((4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) * ((M * N : ℕ) : ℝ) ^ (2 * ε)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : (4 : ℝ) ^ ε * D ^ 4 * ((M * N : ℕ) : ℝ) ^ (2 * ε) ≤
            (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) * ((M * N : ℕ) : ℝ) ^ (2 * ε) := by
          nlinarith [h4ge1, show (0 : ℝ) ≤ (4 : ℝ) ^ ε * D ^ 4 * ((M * N : ℕ) : ℝ) ^ (2 * ε) by positivity]
        exact hQ_pow.trans this
      have htermN : 2 * (N : ℝ) ^ 2 * (Q ^ 2 * Lq) ≤
          2 * (N : ℝ) ^ 2 * ((4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) * ((M * N : ℕ) : ℝ) ^ (2 * ε)) :=
        mul_le_mul_of_nonneg_left hQL_pow (by positivity)
      have htermM0 : (M : ℝ) ≤ (M : ℝ) * ((M * N : ℕ) : ℝ) ^ (2 * ε) := by
        nlinarith [h1le_rpow, (Nat.cast_nonneg M : (0 : ℝ) ≤ (M : ℝ))]
      nlinarith [htermM, htermN, htermM0,
        show (0 : ℝ) ≤ (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) * ((M * N : ℕ) : ℝ) ^ (2 * ε) by positivity,
        show (0 : ℝ) ≤ ((M * N : ℕ) : ℝ) ^ (2 * ε) by positivity,
        sq_nonneg (N : ℝ), (Nat.cast_nonneg M : (0 : ℝ) ≤ (M : ℝ))]
    have hβ_nn : 0 ≤ ∑ n ∈ Nset, ‖β n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcomb := add_le_add hdiag hoff
    have hcomb2 := mul_le_mul_of_nonneg_right hC1 hβ_nn
    nlinarith [hcomb, hcomb2]
  have hfinal := hcs.trans (mul_le_mul_of_nonneg_left hsum_all
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  calc
    ‖∑ m ∈ Mset, ∑ n ∈ Nset.filter (fun n => Nat.Coprime m n),
        α m * β n * e (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖ ^ 2
      ≤ (∑ m ∈ Mset, ‖α m‖ ^ 2) *
          (((4 * (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) + 1) * (((M * N : ℕ) : ℝ) ^ (2 * ε))) *
            ((M : ℝ) + (N : ℝ) ^ 2) * ∑ n ∈ Nset, ‖β n‖ ^ 2) := hfinal
    _ = ((4 * (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) + 1) * (((M * N : ℕ) : ℝ) ^ (2 * ε))) *
          (∑ m ∈ Mset, ‖α m‖ ^ 2) * (∑ n ∈ Nset, ‖β n‖ ^ 2) * ((M : ℝ) + (N : ℝ) ^ 2) := by ring

set_option maxHeartbeats 800000 in
private lemma case_M_lt_N (ε : ℝ) (hε : 0 < ε) (D : ℝ) (hD1 : 1 ≤ D)
    (hD : ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ D * (n : ℝ) ^ (ε / 4))
    (a M N : ℕ) (ha : 1 ≤ a) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hMN : M < N) (ha_lt : a < N ^ 2) (α β : ℕ → ℂ) :
    ‖∑ m ∈ Finset.Ioc M (2 * M),
        ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n => Nat.Coprime m n),
          α m * β n * e (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖ ^ 2 ≤
    ((4 * (1 + 2 * Real.pi) * (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) + 1) *
        (((M * N : ℕ) : ℝ) ^ (2 * ε))) *
      (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
      (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) *
      ((N : ℝ) + (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (M : ℝ) ^ 2) := by
  have hMN1 : (1 : ℝ) ≤ ((M * N : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos (by omega) (by omega))
  have hM2_le : ((4 * M ^ 2 : ℕ) : ℝ) ≤ 4 * ((M * N : ℕ) : ℝ) := by
    have hnat : M ^ 2 ≤ M * N := by nlinarith
    have hnat4 : 4 * M ^ 2 ≤ 4 * (M * N) := Nat.mul_le_mul_left 4 hnat
    exact_mod_cast hnat4
  have ha_le : (a : ℝ) ≤ ((M * N : ℕ) : ℝ) ^ 2 := by
    have hNle : N ≤ M * N := Nat.le_mul_of_pos_left N (by omega)
    have hnat : a ≤ (M * N) ^ 2 := by nlinarith
    exact_mod_cast hnat
  have hdiv_a : ((Nat.divisors a).card : ℝ) ≤ D * ((M * N : ℕ) : ℝ) ^ (ε / 2) := by
    calc
      ((Nat.divisors a).card : ℝ) ≤ D * (a : ℝ) ^ (ε / 4) := hD a ha
      _ ≤ D * (((M * N : ℕ) : ℝ) ^ 2) ^ (ε / 4) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) ha_le (by positivity))
              (by positivity)
      _ = D * ((M * N : ℕ) : ℝ) ^ (ε / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 2; ring
  have hdiv_q : ∀ q : ℕ, 1 ≤ q → q ≤ 4 * M ^ 2 →
      ((Nat.divisors q).card : ℝ) ≤ D * (4 : ℝ) ^ (ε / 4) * ((M * N : ℕ) : ℝ) ^ (ε / 4) := by
    intro q hq1 hqle
    have hqR : (q : ℝ) ≤ 4 * ((M * N : ℕ) : ℝ) :=
      (by exact_mod_cast hqle : (q : ℝ) ≤ ((4 * M ^ 2 : ℕ) : ℝ)).trans hM2_le
    calc
      ((Nat.divisors q).card : ℝ) ≤ D * (q : ℝ) ^ (ε / 4) := hD q hq1
      _ ≤ D * (4 * ((M * N : ℕ) : ℝ)) ^ (ε / 4) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hqR (by positivity))
              (by positivity)
      _ = D * (4 : ℝ) ^ (ε / 4) * ((M * N : ℕ) : ℝ) ^ (ε / 4) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hdiv_m : ∀ m : ℕ, m ∈ Finset.Ioc M (2 * M) →
      ((Nat.divisors m).card : ℝ) ≤ D * (4 : ℝ) ^ (ε / 4) * ((M * N : ℕ) : ℝ) ^ (ε / 4) := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    exact hdiv_q m (by omega) (by nlinarith)
  let Q := D * (4 : ℝ) ^ (ε / 4) * ((M * N : ℕ) : ℝ) ^ (ε / 4)
  let Lq := (4 / ε + 1) * (4 : ℝ) ^ (ε / 4) * ((M * N : ℕ) : ℝ) ^ (ε / 4)
  have hlog_q : ∀ q : ℕ, 1 ≤ q → q ≤ 4 * M ^ 2 → Real.log (q : ℝ) + 1 ≤ Lq := by
    intro q hq1 hqle
    have hqR : (q : ℝ) ≤ 4 * ((M * N : ℕ) : ℝ) :=
      (by exact_mod_cast hqle : (q : ℝ) ≤ ((4 * M ^ 2 : ℕ) : ℝ)).trans hM2_le
    have h1 := log_add_one_le_rpow (ε / 4) (by positivity) (q : ℝ) (by exact_mod_cast hq1)
    have h2 : (q : ℝ) ^ (ε / 4) ≤ (4 : ℝ) ^ (ε / 4) * ((M * N : ℕ) : ℝ) ^ (ε / 4) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hqR (by positivity)
    have h4e : 1 / (ε / 4) + 1 = 4 / ε + 1 := by field_simp [hε.ne']
    rw [h4e] at h1
    calc
      Real.log (q : ℝ) + 1 ≤ (4 / ε + 1) * (q : ℝ) ^ (ε / 4) := h1
      _ ≤ (4 / ε + 1) * ((4 : ℝ) ^ (ε / 4) * ((M * N : ℕ) : ℝ) ^ (ε / 4)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Lq := by dsimp [Lq]; ring
  have hcs := cauchy_expand_n a M N α β
  let Mset := Finset.Ioc M (2 * M)
  let Nset := Finset.Ioc N (2 * N)
  let inner : ℕ → ℕ → ℝ := fun m₁ m₂ =>
    ‖∑ n ∈ Nset.filter (fun n => Nat.Coprime m₁ n ∧ Nat.Coprime m₂ n),
      e (((a * (m₁ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ) -
          ((a * (m₂ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖
  have hdiag_off :
      ∑ m₁ ∈ Mset, ∑ m₂ ∈ Mset, ‖α m₁‖ * ‖α m₂‖ * inner m₁ m₂ =
      (∑ m₁ ∈ Mset, ‖α m₁‖ ^ 2 * inner m₁ m₁) +
      (∑ m₁ ∈ Mset, ∑ m₂ ∈ Mset.filter (fun m₂ => m₂ ≠ m₁), ‖α m₁‖ * ‖α m₂‖ * inner m₁ m₂) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
    have hpart : Mset = insert m₁ (Mset.filter (fun m₂ => m₂ ≠ m₁)) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro hx; by_cases h : x = m₁ <;> simp [h, hx]
      · rintro (rfl | ⟨hx, _⟩); exact hm₁; exact hx
    have hnot : m₁ ∉ Mset.filter (fun m₂ => m₂ ≠ m₁) := by simp
    conv_lhs => rw [hpart]
    rw [Finset.sum_insert hnot, sq]
  have hdiag : ∑ m₁ ∈ Mset, ‖α m₁‖ ^ 2 * inner m₁ m₁ ≤
      (N : ℝ) * ∑ m₁ ∈ Mset, ‖α m₁‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m₁ _ => ?_
    rw [mul_comm (N : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    dsimp only [inner]
    calc
      ‖∑ n ∈ Nset.filter (fun n => Nat.Coprime m₁ n ∧ Nat.Coprime m₁ n),
          e (((a * (m₁ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ) -
              ((a * (m₁ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖
        ≤ ∑ n ∈ Nset.filter (fun n => Nat.Coprime m₁ n ∧ Nat.Coprime m₁ n),
            ‖e (((a * (m₁ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ) -
                ((a * (m₁ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖ := norm_sum_le _ _
      _ = (((Nset.filter (fun n => Nat.Coprime m₁ n ∧ Nat.Coprime m₁ n)).card : ℕ) : ℝ) := by
            simp [norm_e]
      _ ≤ ((Nset.card : ℕ) : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ = (N : ℝ) := by simp only [Nset, card_Ioc_double]
  let Kker : ℕ → ℕ → ℝ := fun m₁ m₂ =>
    (Nat.gcd (a * Int.natAbs (((m₂ / Nat.gcd m₁ m₂ : ℕ) : ℤ) - ((m₁ / Nat.gcd m₁ m₂ : ℕ) : ℤ)))
      (Nat.lcm m₁ m₂) : ℝ) / (Nat.lcm m₁ m₂ : ℝ)
  have hoff_term : ∀ m₁ ∈ Mset, ∀ m₂ ∈ Mset.filter (fun m₂ => m₂ ≠ m₁),
      inner m₁ m₂ ≤
        (1 + 2 * Real.pi) * ((N : ℝ) * Q * Kker m₁ m₂ +
          (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (2 * (M : ℝ) * Q ^ 2 * Lq)) := by
    intro m₁ hm₁ m₂ hm₂
    rcases Finset.mem_filter.mp hm₂ with ⟨hm₂I, _⟩
    have hm₁' := Finset.mem_Ioc.mp hm₁
    have hm₂' := Finset.mem_Ioc.mp hm₂I
    have hq1 : 1 ≤ Nat.lcm m₁ m₂ := Nat.lcm_pos (by omega) (by omega)
    have hqle : Nat.lcm m₁ m₂ ≤ 4 * M ^ 2 := by
      have h1 : Nat.lcm m₁ m₂ ≤ m₁ * m₂ :=
        Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul m₁ m₂)
      nlinarith
    exact inner_reciprocity_bound a M N m₁ m₂ ha hM hN hm₁ hm₂I Q Lq (by positivity) (by positivity)
      (hdiv_q _ hq1 hqle) (hlog_q _ hq1 hqle)
  have hoff :
      ∑ m₁ ∈ Mset, ∑ m₂ ∈ Mset.filter (fun m₂ => m₂ ≠ m₁), ‖α m₁‖ * ‖α m₂‖ * inner m₁ m₂ ≤
      ((1 + 2 * Real.pi) *
        (2 * (N : ℝ) * Q ^ 3 * (D * ((M * N : ℕ) : ℝ) ^ (ε / 2)) +
          (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (2 * (M : ℝ) ^ 2 * Q ^ 2 * Lq))) *
        ∑ m ∈ Mset, ‖α m‖ ^ 2 := by
    have hsplit_off :
        ∑ m₁ ∈ Mset, ∑ m₂ ∈ Mset.filter (fun m₂ => m₂ ≠ m₁), ‖α m₁‖ * ‖α m₂‖ * inner m₁ m₂ ≤
        ((1 + 2 * Real.pi) * (N : ℝ) * Q) *
          (∑ m₁ ∈ Mset, ∑ m₂ ∈ Mset.filter (fun m₂ => m₂ ≠ m₁), ‖α m₁‖ * ‖α m₂‖ * Kker m₁ m₂) +
        ((1 + 2 * Real.pi) * (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (2 * (M : ℝ) * Q ^ 2 * Lq)) *
          (∑ m₁ ∈ Mset, ∑ m₂ ∈ Mset.filter (fun m₂ => m₂ ≠ m₁), ‖α m₁‖ * ‖α m₂‖) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m₁ hm₁ => Finset.sum_le_sum fun m₂ hm₂ => ?_
      have h1 := mul_le_mul_of_nonneg_left (hoff_term m₁ hm₁ m₂ hm₂)
        (mul_nonneg (norm_nonneg (α m₁)) (norm_nonneg (α m₂)))
      linarith
    have hker_symm : ∀ u v, Kker u v = Kker v u := by
      intro u v
      dsimp only [Kker]
      rw [Nat.gcd_comm u v, Nat.lcm_comm u v]
      have habs : Int.natAbs (((v / Nat.gcd v u : ℕ) : ℤ) - ((u / Nat.gcd v u : ℕ) : ℤ)) =
          Int.natAbs (((u / Nat.gcd v u : ℕ) : ℤ) - ((v / Nat.gcd v u : ℕ) : ℤ)) := by
        rw [← Int.natAbs_neg, neg_sub]
      rw [habs]
    have hrow : ∀ u ∈ Mset, ∑ v ∈ Mset.filter (fun v => v ≠ u), Kker u v ≤
        2 * Q ^ 2 * (D * ((M * N : ℕ) : ℝ) ^ (ε / 2)) := by
      intro u hu
      have hrb := row_sum_gcd_lcm_bound a M ha hM u hu
      have hdu : ((Nat.divisors u).card : ℝ) ^ 2 ≤ Q ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv_m u hu) 2
      calc
        ∑ v ∈ Mset.filter (fun v => v ≠ u), Kker u v
          ≤ 2 * ((Nat.divisors u).card : ℝ) ^ 2 * ((Nat.divisors a).card : ℝ) := hrb
        _ ≤ 2 * Q ^ 2 * (D * ((M * N : ℕ) : ℝ) ^ (ε / 2)) := by
              refine mul_le_mul ?_ hdiv_a (Nat.cast_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_left hdu (by positivity)
    have hpart1 := sum_bilinear_symm_kernel M α Kker (fun _ _ => by positivity) hker_symm
      (2 * Q ^ 2 * (D * ((M * N : ℕ) : ℝ) ^ (ε / 2))) hrow
    have hpart2 :
        ∑ m₁ ∈ Mset, ∑ m₂ ∈ Mset.filter (fun m₂ => m₂ ≠ m₁), ‖α m₁‖ * ‖α m₂‖ ≤
        (M : ℝ) * ∑ m ∈ Mset, ‖α m‖ ^ 2 := by
      calc
        ∑ m₁ ∈ Mset, ∑ m₂ ∈ Mset.filter (fun m₂ => m₂ ≠ m₁), ‖α m₁‖ * ‖α m₂‖
          ≤ ∑ m₁ ∈ Mset, ∑ m₂ ∈ Mset, ‖α m₁‖ * ‖α m₂‖ :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ ≤ (M : ℝ) * ∑ m ∈ Mset, ‖α m‖ ^ 2 := sum_norm_mul_norm_le M α
    have h1 := mul_le_mul_of_nonneg_left hpart1
      (by positivity : (0 : ℝ) ≤ (1 + 2 * Real.pi) * (N : ℝ) * Q)
    have h2 := mul_le_mul_of_nonneg_left hpart2
      (by positivity : (0 : ℝ) ≤ (1 + 2 * Real.pi) * (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) *
        (2 * (M : ℝ) * Q ^ 2 * Lq))
    nlinarith [hsplit_off, h1, h2]
  have hQ_pow : Q ^ 3 * (D * ((M * N : ℕ) : ℝ) ^ (ε / 2)) ≤
      (4 : ℝ) ^ ε * D ^ 4 * ((M * N : ℕ) : ℝ) ^ (2 * ε) := by
    have h4pow : ((4 : ℝ) ^ (ε / 4)) ^ 3 ≤ (4 : ℝ) ^ ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hMNpow : (((M * N : ℕ) : ℝ) ^ (ε / 4)) ^ 3 * ((M * N : ℕ) : ℝ) ^ (ε / 2) ≤
        ((M * N : ℕ) : ℝ) ^ (2 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hMN1 (by linarith)
    have hrew : Q ^ 3 * (D * ((M * N : ℕ) : ℝ) ^ (ε / 2)) =
        D ^ 4 * ((4 : ℝ) ^ (ε / 4)) ^ 3 *
          ((((M * N : ℕ) : ℝ) ^ (ε / 4)) ^ 3 * ((M * N : ℕ) : ℝ) ^ (ε / 2)) := by
      dsimp only [Q]; ring
    rw [hrew]
    calc
      D ^ 4 * ((4 : ℝ) ^ (ε / 4)) ^ 3 *
          ((((M * N : ℕ) : ℝ) ^ (ε / 4)) ^ 3 * ((M * N : ℕ) : ℝ) ^ (ε / 2))
        ≤ D ^ 4 * (4 : ℝ) ^ ε * ((M * N : ℕ) : ℝ) ^ (2 * ε) := by
            refine mul_le_mul ?_ hMNpow (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left h4pow (by positivity)
      _ = (4 : ℝ) ^ ε * D ^ 4 * ((M * N : ℕ) : ℝ) ^ (2 * ε) := by ring
  have hQL_pow : Q ^ 2 * Lq ≤
      (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) * ((M * N : ℕ) : ℝ) ^ (2 * ε) := by
    have h4pow : ((4 : ℝ) ^ (ε / 4)) ^ 3 ≤ (4 : ℝ) ^ ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hMNpow : (((M * N : ℕ) : ℝ) ^ (ε / 4)) ^ 3 ≤ ((M * N : ℕ) : ℝ) ^ (2 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hMN1 (by linarith)
    have hDpow : D ^ 2 ≤ D ^ 4 := pow_le_pow_right₀ hD1 (by omega)
    have hrew : Q ^ 2 * Lq =
        D ^ 2 * (4 / ε + 1) * ((4 : ℝ) ^ (ε / 4)) ^ 3 * (((M * N : ℕ) : ℝ) ^ (ε / 4)) ^ 3 := by
      dsimp only [Q, Lq]; ring
    rw [hrew]
    calc
      D ^ 2 * (4 / ε + 1) * ((4 : ℝ) ^ (ε / 4)) ^ 3 * (((M * N : ℕ) : ℝ) ^ (ε / 4)) ^ 3
        ≤ D ^ 4 * (4 / ε + 1) * (4 : ℝ) ^ ε * ((M * N : ℕ) : ℝ) ^ (2 * ε) := by
            refine mul_le_mul ?_ hMNpow (by positivity) (by positivity)
            refine mul_le_mul ?_ h4pow (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hDpow (by positivity)
      _ = (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) * ((M * N : ℕ) : ℝ) ^ (2 * ε) := by ring
  have h1le_rpow : (1 : ℝ) ≤ ((M * N : ℕ) : ℝ) ^ (2 * ε) :=
    Real.one_le_rpow hMN1 (by positivity)
  have h4ge1 : (1 : ℝ) ≤ 4 / ε + 1 := by
    have : 0 < 4 / ε := by positivity
    linarith
  have hsum_all :
      ∑ m₁ ∈ Mset, ∑ m₂ ∈ Mset, ‖α m₁‖ * ‖α m₂‖ * inner m₁ m₂ ≤
      ((4 * (1 + 2 * Real.pi) * (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) + 1) *
          (((M * N : ℕ) : ℝ) ^ (2 * ε))) *
        ((N : ℝ) + (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (M : ℝ) ^ 2) *
        ∑ m ∈ Mset, ‖α m‖ ^ 2 := by
    rw [hdiag_off]
    set P := (1 + 2 * Real.pi) * (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) * ((M * N : ℕ) : ℝ) ^ (2 * ε)
    have hP_nn : 0 ≤ P := by positivity
    have htermN : (1 + 2 * Real.pi) * (2 * (N : ℝ) * (Q ^ 3 * (D * ((M * N : ℕ) : ℝ) ^ (ε / 2)))) ≤
        2 * (N : ℝ) * P := by
      have h1 : (4 : ℝ) ^ ε * D ^ 4 * ((M * N : ℕ) : ℝ) ^ (2 * ε) ≤
          (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) * ((M * N : ℕ) : ℝ) ^ (2 * ε) := by
        nlinarith [h4ge1, show (0 : ℝ) ≤ (4 : ℝ) ^ ε * D ^ 4 * ((M * N : ℕ) : ℝ) ^ (2 * ε) by positivity]
      have h2 := mul_le_mul_of_nonneg_left (hQ_pow.trans h1)
        (by positivity : (0 : ℝ) ≤ (1 + 2 * Real.pi) * (2 * (N : ℝ)))
      dsimp only [P]
      linarith
    have htermM : (1 + 2 * Real.pi) *
        ((1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (2 * (M : ℝ) ^ 2 * (Q ^ 2 * Lq))) ≤
        2 * ((1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (M : ℝ) ^ 2) * P := by
      have h2 := mul_le_mul_of_nonneg_left hQL_pow
        (by positivity : (0 : ℝ) ≤ (1 + 2 * Real.pi) *
          ((1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (2 * (M : ℝ) ^ 2)))
      dsimp only [P]
      linarith
    have htermN0 : (N : ℝ) ≤ (N : ℝ) * ((M * N : ℕ) : ℝ) ^ (2 * ε) := by
      nlinarith [h1le_rpow, (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))]
    have hC1 :
        (N : ℝ) + (1 + 2 * Real.pi) *
          (2 * (N : ℝ) * Q ^ 3 * (D * ((M * N : ℕ) : ℝ) ^ (ε / 2)) +
            (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (2 * (M : ℝ) ^ 2 * Q ^ 2 * Lq)) ≤
        ((4 * (1 + 2 * Real.pi) * (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) + 1) *
            (((M * N : ℕ) : ℝ) ^ (2 * ε))) *
          ((N : ℝ) + (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (M : ℝ) ^ 2) := by
      have hrew_rhs :
          ((4 * (1 + 2 * Real.pi) * (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) + 1) *
              (((M * N : ℕ) : ℝ) ^ (2 * ε))) *
            ((N : ℝ) + (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (M : ℝ) ^ 2) =
          (4 * P + ((M * N : ℕ) : ℝ) ^ (2 * ε)) *
            ((N : ℝ) + (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (M : ℝ) ^ 2) := by
        dsimp only [P]; ring
      rw [hrew_rhs]
      nlinarith [htermN, htermM, htermN0, hP_nn,
        show (0 : ℝ) ≤ ((M * N : ℕ) : ℝ) ^ (2 * ε) by positivity,
        show (0 : ℝ) ≤ (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (M : ℝ) ^ 2 by positivity,
        (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))]
    have hα_nn : 0 ≤ ∑ m ∈ Mset, ‖α m‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcomb := add_le_add hdiag hoff
    have hcomb2 := mul_le_mul_of_nonneg_right hC1 hα_nn
    nlinarith [hcomb, hcomb2]
  have hfinal := hcs.trans (mul_le_mul_of_nonneg_left hsum_all
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  calc
    ‖∑ m ∈ Mset, ∑ n ∈ Nset.filter (fun n => Nat.Coprime m n),
        α m * β n * e (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖ ^ 2
      ≤ (∑ n ∈ Nset, ‖β n‖ ^ 2) *
          (((4 * (1 + 2 * Real.pi) * (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) + 1) *
              (((M * N : ℕ) : ℝ) ^ (2 * ε))) *
            ((N : ℝ) + (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (M : ℝ) ^ 2) *
            ∑ m ∈ Mset, ‖α m‖ ^ 2) := hfinal
    _ = ((4 * (1 + 2 * Real.pi) * (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) + 1) *
            (((M * N : ℕ) : ℝ) ^ (2 * ε))) *
          (∑ m ∈ Mset, ‖α m‖ ^ 2) * (∑ n ∈ Nset, ‖β n‖ ^ 2) *
          ((N : ℝ) + (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (M : ℝ) ^ 2) := by ring

lemma main_theorem_body (ε : ℝ) (hε : 0 < ε) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (a M N : ℕ) (α β : ℕ → ℂ),
        1 ≤ a → 1 ≤ M → 1 ≤ N →
        ‖∑ m ∈ Finset.Ioc M (2 * M),
            ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime m n),
              α m * β n * e (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖ ≤
          C * Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
            Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) *
            (Real.sqrt ((M : ℝ) + (N : ℝ)) +
              Real.sqrt (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (min (M : ℝ) (N : ℝ))) *
            (((M * N : ℕ) : ℝ) ^ ε) := by
  obtain ⟨D, hD1, hD⟩ := divisors_card_le_rpow (ε / 4) (by positivity)
  set C2 : ℝ := 4 * (1 + 2 * Real.pi) * (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) + 1
  have hC2_ge1 : 1 ≤ C2 := by
    have hpos : 0 ≤ 4 * (1 + 2 * Real.pi) * (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) := by positivity
    linarith
  set C : ℝ := Real.sqrt C2
  have hC_ge1 : 1 ≤ C := Real.one_le_sqrt.mpr hC2_ge1
  refine ⟨C, by linarith, ?_⟩
  intro a M N α β ha hM hN
  have hMN1 : (1 : ℝ) ≤ ((M * N : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos (by omega) (by omega))
  have hMN_eps : (1 : ℝ) ≤ ((M * N : ℕ) : ℝ) ^ ε := Real.one_le_rpow hMN1 hε.le
  have hA_nn : 0 ≤ ∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB_nn : 0 ≤ ∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set R1 : ℝ := Real.sqrt ((M : ℝ) + (N : ℝ))
  set R2 : ℝ := Real.sqrt (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * min (M : ℝ) (N : ℝ)
  set Rfactor : ℝ := R1 + R2
  have hR1_nn : 0 ≤ R1 := Real.sqrt_nonneg _
  have hR2_nn : 0 ≤ R2 := by positivity
  have hR_nn : 0 ≤ Rfactor := add_nonneg hR1_nn hR2_nn
  have hRsq_expand : R1 ^ 2 + R2 ^ 2 ≤ Rfactor ^ 2 := by
    have hprod : 0 ≤ R1 * R2 := mul_nonneg hR1_nn hR2_nn
    have hexp : Rfactor ^ 2 = R1 ^ 2 + 2 * (R1 * R2) + R2 ^ 2 := by dsimp [Rfactor]; ring
    linarith
  by_cases ha_big : (max M N) ^ 2 ≤ a
  · have htriv := trivial_bound a M N α β
    have hsqrt_le : Real.sqrt ((M : ℝ) * (N : ℝ)) ≤ Rfactor := by
      have ha_ge : ((max M N : ℕ) : ℝ) ^ 2 ≤ (a : ℝ) := by exact_mod_cast ha_big
      have hmin_max : min (M : ℝ) (N : ℝ) * max (M : ℝ) (N : ℝ) = (M : ℝ) * (N : ℝ) :=
        min_mul_max (M : ℝ) (N : ℝ)
      have hmax_cast : ((max M N : ℕ) : ℝ) = max (M : ℝ) (N : ℝ) := Nat.cast_max M N
      rw [hmax_cast] at ha_ge
      have hprod_le : (M : ℝ) * (N : ℝ) ≤
          (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (min (M : ℝ) (N : ℝ)) ^ 2 := by
        have hMN_pos : (0 : ℝ) < (M : ℝ) * (N : ℝ) := by positivity
        have h1 : (M : ℝ) * (N : ℝ) ≤
            ((a : ℝ) / ((M : ℝ) * (N : ℝ))) * (min (M : ℝ) (N : ℝ)) ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hMN_pos]
          have hsq : ((M : ℝ) * (N : ℝ)) ^ 2 = (min (M : ℝ) (N : ℝ)) ^ 2 * (max (M : ℝ) (N : ℝ)) ^ 2 := by
            rw [← mul_pow, hmin_max]
          nlinarith [ha_ge, hsq, sq_nonneg (min (M : ℝ) (N : ℝ))]
        nlinarith [sq_nonneg (min (M : ℝ) (N : ℝ))]
      have hsq_r : Real.sqrt ((M : ℝ) * (N : ℝ)) ≤ R2 := by
        dsimp only [R2]
        rw [← Real.sqrt_sq (by positivity : 0 ≤ min (M : ℝ) (N : ℝ)),
          ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hprod_le
      dsimp only [Rfactor]
      linarith [hR1_nn]
    calc
      ‖∑ m ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime m n),
            α m * β n * e (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖
        ≤ Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
            Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) * Rfactor :=
            htriv.trans (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
      _ = 1 * Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
            Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) * Rfactor * 1 := by ring
      _ ≤ C * Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
            Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) * Rfactor *
            (((M * N : ℕ) : ℝ) ^ ε) := by
            refine mul_le_mul ?_ hMN_eps zero_le_one (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ hR_nn
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            refine mul_le_mul_of_nonneg_right hC_ge1 (Real.sqrt_nonneg _)
  · push_neg at ha_big
    by_cases hNM : N ≤ M
    · have ha_lt : a < M ^ 2 := by
        have : max M N = M := max_eq_left hNM
        rwa [this] at ha_big
      have hcase := case_N_le_M ε hε D hD1 hD a M N ha hM hN hNM ha_lt α β
      have hC_le : 4 * (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) + 1 ≤ C2 := by
        have hpi : (1 : ℝ) ≤ 1 + 2 * Real.pi := by linarith [Real.pi_pos]
        dsimp only [C2]
        nlinarith [hpi, show (0 : ℝ) ≤ 4 * (4 : ℝ) ^ ε * D ^ 4 * (4 / ε + 1) by positivity]
      have hR_sq : (M : ℝ) + (N : ℝ) ^ 2 ≤ Rfactor ^ 2 := by
        have hmin : min (M : ℝ) (N : ℝ) = (N : ℝ) := min_eq_right (by exact_mod_cast hNM)
        have h1 : (M : ℝ) ≤ R1 ^ 2 := by
          dsimp only [R1]
          rw [Real.sq_sqrt (by positivity)]
          linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))]
        have h2 : (N : ℝ) ^ 2 ≤ R2 ^ 2 := by
          dsimp only [R2]
          rw [hmin, mul_pow, Real.sq_sqrt (by positivity)]
          have : (0 : ℝ) ≤ (a : ℝ) / ((M : ℝ) * (N : ℝ)) := by positivity
          nlinarith [sq_nonneg (N : ℝ)]
        linarith
      have hsq_all :
          ‖∑ m ∈ Finset.Ioc M (2 * M),
              ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime m n),
                α m * β n * e (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖ ^ 2 ≤
          (C * Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
            Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) * Rfactor *
            (((M * N : ℕ) : ℝ) ^ ε)) ^ 2 := by
        have hrhs_sq :
            (C * Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
              Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) * Rfactor *
              (((M * N : ℕ) : ℝ) ^ ε)) ^ 2 =
            (C2 * (((M * N : ℕ) : ℝ) ^ (2 * ε))) *
              (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
              (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) * Rfactor ^ 2 := by
          have hrpow2 : (((M * N : ℕ) : ℝ) ^ ε) ^ 2 = ((M * N : ℕ) : ℝ) ^ (2 * ε) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; ring
          simp only [mul_pow, hrpow2, C, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ C2),
            Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
          ring
        rw [hrhs_sq]
        refine hcase.trans ?_
        refine mul_le_mul ?_ hR_sq (by positivity) (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ hB_nn
        refine mul_le_mul_of_nonneg_right ?_ hA_nn
        exact mul_le_mul_of_nonneg_right hC_le (by positivity)
      exact le_of_sq_le_sq hsq_all (by positivity)
    · have hMN : M < N := by omega
      have ha_lt : a < N ^ 2 := by
        have : max M N = N := max_eq_right (le_of_lt hMN)
        rwa [this] at ha_big
      have hcase := case_M_lt_N ε hε D hD1 hD a M N ha hM hN hMN ha_lt α β
      have hR_sq : (N : ℝ) + (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (M : ℝ) ^ 2 ≤ Rfactor ^ 2 := by
        have hmin : min (M : ℝ) (N : ℝ) = (M : ℝ) := min_eq_left (by exact_mod_cast le_of_lt hMN)
        have h1 : (N : ℝ) ≤ R1 ^ 2 := by
          dsimp only [R1]
          rw [Real.sq_sqrt (by positivity)]
          linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ (M : ℝ))]
        have h2 : (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (M : ℝ) ^ 2 = R2 ^ 2 := by
          dsimp only [R2]
          rw [hmin, mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      have hsq_all :
          ‖∑ m ∈ Finset.Ioc M (2 * M),
              ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime m n),
                α m * β n * e (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ))‖ ^ 2 ≤
          (C * Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
            Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) * Rfactor *
            (((M * N : ℕ) : ℝ) ^ ε)) ^ 2 := by
        have hrhs_sq :
            (C * Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
              Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) * Rfactor *
              (((M * N : ℕ) : ℝ) ^ ε)) ^ 2 =
            (C2 * (((M * N : ℕ) : ℝ) ^ (2 * ε))) *
              (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
              (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) * Rfactor ^ 2 := by
          have hrpow2 : (((M * N : ℕ) : ℝ) ^ ε) ^ 2 = ((M * N : ℕ) : ℝ) ^ (2 * ε) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; ring
          simp only [mul_pow, hrpow2, C, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ C2),
            Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
          ring
        rw [hrhs_sq]
        refine hcase.trans ?_
        exact mul_le_mul_of_nonneg_left hR_sq (by positivity)
      exact le_of_sq_le_sq hsq_all (by positivity)

end Dfi1997Thm1

theorem Conjectures.Goldbach.Dfi1997BilinearKloostermanFractionTheoremOne : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (a M N : ℕ) (α β : ℕ → ℂ),
      1 ≤ a → 1 ≤ M → 1 ≤ N →
      ‖∑ m ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime m n),
            α m * β n *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) : ℂ) / (n : ℂ))‖ ≤
        C * Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) *
          (Real.sqrt ((M : ℝ) + (N : ℝ)) +
            Real.sqrt (1 + (a : ℝ) / ((M : ℝ) * (N : ℝ))) * (min (M : ℝ) (N : ℝ))) *
          (((M * N : ℕ) : ℝ) ^ ε)) := by
  let _ := Classical.propDecidable
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := Dfi1997Thm1.main_theorem_body ε hε
  refine ⟨C, hC, ?_⟩
  intro a M N α β ha hM hN
  convert hbound a M N α β ha hM hN using 2
  refine Finset.sum_congr rfl fun m _ => ?_
  refine Finset.sum_congr (by ext n; simp) fun n _ => ?_
  unfold Dfi1997Thm1.e
  congr 2
  push_cast
  ring
