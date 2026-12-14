import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Ramanujan
import Conjectures.Goldbach.AnalyticLargeSieve

noncomputable section
namespace PrimeMid
open Finset

/-- Fourier mass at the reduced residues with denominator `l`. -/
private def row (A : Finset ℕ) (l : ℕ) : ℝ :=
  ∑ j ∈ (range l).filter (Nat.Coprime · l), ‖∑ a ∈ A, e ((a : ℝ) * (j / (l:ℝ)))‖ ^ 2

private lemma row_nonneg (A : Finset ℕ) (l : ℕ) : 0 ≤ row A l :=
  sum_nonneg fun _ _ => sq_nonneg _

private lemma row_eq (A : Finset ℕ) {l : ℕ} (hl : Squarefree l) :
    row A l = (l : ℝ) * B A (kp C l) 1 1 := by
  have hp : 0 < l := Nat.pos_of_ne_zero hl.ne_zero
  apply Complex.ofReal_injective
  simp only [B, Pi.one_apply, one_mul, mul_sum]
  simp only [row, Complex.ofReal_sum,
    Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_C_eq_ram hl a b, ram_phase hp]
  refine sum_congr rfl fun j _ => ?_
  unfold e
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem B_C_nonneg (A : Finset ℕ) {l : ℕ} (hl : Squarefree l) :
    0 ≤ B A (kp C l) 1 1 := by
  have hp : 0 < (l : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl.ne_zero)
  exact nonneg_of_mul_nonneg_right ((row_eq A hl) ▸ row_nonneg A l) hp

private lemma row_sum {X : ℕ} {A : Finset ℕ} (hA : Good X A) (T : ℕ) :
    ∑ l ∈ Icc 1 T, row A l ≤ (Real.pi * (2 * X : ℕ) + (T : ℝ) ^ 2) * A.card := by
  classical
  let c : ℕ → ℂ := fun a => if a ∈ A then 1 else 0
  have hsub : A ⊆ Ico 1 (1 + 2 * X) := by
    intro a ha
    obtain ⟨_, h1, h2⟩ := hA.mem a ha
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hs (t : ℝ) : (∑ k ∈ Ico 1 (1 + 2 * X), c k * e ((k:ℝ) * t)) =
      ∑ k ∈ A, e ((k:ℝ) * t) := by
    rw [← sum_subset hsub (f := fun k => c k * e ((k:ℝ) * t)) (fun k _ hk => by simp [c, hk])]
    exact sum_congr rfl fun k hk => by simp [c, hk]
  have hn : (∑ k ∈ Ico 1 (1 + 2 * X), ‖c k‖ ^ 2) = (A.card : ℝ) := by
    rw [← sum_subset hsub (f := fun k => ‖c k‖ ^ 2) (fun k _ hk => by simp [c, hk])]
    calc
      _ = ∑ _k ∈ A, (1 : ℝ) := sum_congr rfl fun k hk => by simp [c, hk]
      _ = _ := by simp
  have h := Conjectures.Goldbach.AnalyticLargeSieve 1 (2 * X) T c
  dsimp only at h
  unfold e at hs
  simp_rw [hs, hn] at h
  exact h

private lemma weight_bound {l : ℕ} (hl : Squarefree l) :
    (40 : ℝ) ^ l.primeFactors.card ≤ 40 ^ 1600 * Real.sqrt l := by
  let f (p : ℕ) := if p < 1600 then (40 : ℝ) else 1
  have hmass : ∏ p ∈ l.primeFactors, f p ≤ 40 ^ 1600 := by
    have hsmall : l.primeFactors.filter (· < 1600) ⊆ range 1600 :=
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2
    unfold f
    rw [← prod_filter, prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    simpa only [card_range] using card_le_card hsmall
  have hsqrt : ∏ p ∈ l.primeFactors, Real.sqrt p = Real.sqrt l := by
    rw [← Real.sqrt_prod _ (fun p _ => Nat.cast_nonneg p), ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree hl]
  calc
    _ = ∏ _p ∈ l.primeFactors, (40 : ℝ) := (prod_const _).symm
    _ ≤ ∏ p ∈ l.primeFactors, f p * Real.sqrt p := by
      refine prod_le_prod₀ (fun _ _ => by norm_num) (fun p hp => ?_)
      have h1 : 1 ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
      unfold f
      split
      · exact le_mul_of_one_le_right (by norm_num) (Real.one_le_sqrt.mpr h1)
      · rename_i h
        rw [one_mul, Real.le_sqrt (by norm_num) (by positivity)]
        norm_num
        exact_mod_cast le_of_not_gt h
    _ ≤ _ := by
      rw [prod_mul_distrib, hsqrt]
      exact mul_le_mul_of_nonneg_right hmass (Real.sqrt_nonneg _)

private lemma weight_constant : ∃ c : ℝ, 0 < c ∧
    ∀ {l : ℕ}, Squarefree l → (40 : ℝ) ^ l.primeFactors.card ≤ c * Real.sqrt l := by
  refine ⟨40 ^ 1600, ?_, fun {_} h => weight_bound h⟩
  generalize (1600 : ℕ) = n
  exact pow_pos (by norm_num) n

/-- On squarefree moduli above `D`, the factor `40^ω(l) / l` is at most
a constant times `1 / √D`. The large sieve bounds the remaining Fourier mass. -/
theorem tail_bound : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {X R D : ℕ} {A : Finset ℕ},
    Good X A → 1 ≤ D → D ≤ R → (R * D)^2 ≤ X →
    (∑ l ∈ (Q (R * D)).filter (D < ·),
      (40 : ℝ)^l.primeFactors.card * B A (kp C l) 1 1) ≤
      C₀ * X * (A.card : ℝ) / Real.sqrt D := by
  obtain ⟨c, hc, hweight⟩ := weight_constant
  refine ⟨c * (2 * Real.pi + 1), by positivity, ?_⟩
  intro X R D A hA hD _ hRD
  let T := (Q (R * D)).filter (D < ·)
  have hsub : T ⊆ Icc 1 (R * D) := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have hcost : Real.pi * ((2 * X : ℕ) : ℝ) + ((R * D : ℕ) : ℝ)^2 ≤
      (2 * Real.pi + 1) * X := by
    have hs : ((R * D : ℕ) : ℝ)^2 ≤ (X : ℝ) := by exact_mod_cast hRD
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hpos : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hpos)).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ l ∈ T, c * row A l := by
      refine sum_le_sum ?_
      intro l hl'
      obtain ⟨hl', hDl⟩ := mem_filter.mp hl'
      have hl : Squarefree l := (mem_filter.mp hl').2
      have hB := B_C_nonneg A hl
      have hle : Real.sqrt D ≤ Real.sqrt l :=
        Real.sqrt_le_sqrt (by exact_mod_cast hDl.le)
      calc
        _ ≤ (c * Real.sqrt l * B A (kp C l) 1 1) * Real.sqrt l :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hweight hl) hB) hle
            (Real.sqrt_nonneg _) (by positivity)
        _ = c * row A l := by
          rw [row_eq A hl, mul_right_comm (c * Real.sqrt l), mul_assoc c (Real.sqrt l),
            Real.mul_self_sqrt (Nat.cast_nonneg _), mul_assoc]
    _ ≤ c * ∑ l ∈ Icc 1 (R * D), row A l := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => row_nonneg A l)) hc.le
    _ ≤ c * (((2 * Real.pi + 1) * X) * (A.card : ℝ)) :=
      mul_le_mul_of_nonneg_left
        ((row_sum hA (R * D)).trans (mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg _))) hc.le
    _ = _ := by ring

end PrimeMid
