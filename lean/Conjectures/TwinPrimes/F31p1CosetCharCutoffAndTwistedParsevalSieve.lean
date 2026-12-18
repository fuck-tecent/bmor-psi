import Mathlib

namespace TwinPrimesCosetSieve

open scoped BigOperators

private lemma coset_char_annihilation
    (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (fun h => h ∈ H)] (chi : G →* ℂ) (g : G)
    (hne : ∃ h0 : G, h0 ∈ H ∧ chi h0 ≠ 1) :
    ((Finset.univ : Finset G).filter (fun h => h ∈ H)).sum (fun h => chi (g * h)) = 0 := by
  obtain ⟨h0, hh0, hchi⟩ := hne
  let T : Finset G := (Finset.univ : Finset G).filter (fun h => h ∈ H)
  have hmul : T.sum (fun h => chi (g * h)) * chi h0 = T.sum (fun h => chi (g * h)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun h _ => h * h0) ?_ ?_ ?_ ?_
    · intro h hh
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      exact H.mul_mem hh hh0
    · intro h1 _ h2 _ heq
      exact mul_right_cancel heq
    · intro h hh
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hh
      refine ⟨h * h0⁻¹, ?_, by group⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact H.mul_mem hh (H.inv_mem hh0)
    · intro h _
      rw [← map_mul, mul_assoc]
  have hzero : T.sum (fun h => chi (g * h)) * (chi h0 - 1) = 0 := by
    linear_combination hmul
  rcases mul_eq_zero.mp hzero with hsum | hsub
  · exact hsum
  · exact (hchi (sub_eq_zero.mp hsub)).elim

private lemma ofReal_norm_sq_eq_mul_star (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma twisted_parseval_and_sieve
    (α R : Type) [DecidableEq α] [Fintype R] [DecidableEq R]
    (S : Finset α) (res : α → R) (e : R → R → ℂ) (b theta : α → ℂ) (M : ℕ)
    (horth : ∀ r1 r2 : R,
      (Finset.univ : Finset R).sum (fun d => e r1 d * star (e r2 d)) =
        if r1 = r2 then (Fintype.card R : ℂ) else 0)
    (htheta : ∀ n ∈ S, ‖theta n‖ = 1)
    (hcard : ∀ r0 : R, (S.filter (fun n => res n = r0)).card ≤ M) :
    ((Finset.univ : Finset R).sum (fun d =>
        ‖S.sum (fun n => (b n * theta n) * e (res n) d)‖ ^ 2) =
      (Fintype.card R : ℝ) *
        (Finset.univ : Finset R).sum (fun r0 =>
          ‖(S.filter (fun n => res n = r0)).sum (fun n => b n * theta n)‖ ^ 2)) ∧
    ((Finset.univ : Finset R).sum (fun d =>
        ‖S.sum (fun n => (b n * theta n) * e (res n) d)‖ ^ 2) ≤
      (Fintype.card R : ℝ) * (M : ℝ) * S.sum (fun n => ‖b n‖ ^ 2)) := by
  let c : R → ℂ := fun r0 => (S.filter (fun n => res n = r0)).sum (fun n => b n * theta n)
  have hgroup : ∀ d : R,
      S.sum (fun n => (b n * theta n) * e (res n) d) =
        (Finset.univ : Finset R).sum (fun r0 => c r0 * e r0 d) := by
    intro d
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset R))
      (g := res) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r0 _ => ?_
    dsimp only [c]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [(Finset.mem_filter.mp hn).2]
  have hparseval :
      (Finset.univ : Finset R).sum (fun d =>
          ‖S.sum (fun n => (b n * theta n) * e (res n) d)‖ ^ 2) =
        (Fintype.card R : ℝ) * (Finset.univ : Finset R).sum (fun r0 => ‖c r0‖ ^ 2) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
      ofReal_norm_sq_eq_mul_star]
    calc
      (Finset.univ : Finset R).sum (fun d =>
          S.sum (fun n => (b n * theta n) * e (res n) d) *
            star (S.sum (fun n => (b n * theta n) * e (res n) d)))
        = (Finset.univ : Finset R).sum (fun d =>
            ((Finset.univ : Finset R).sum (fun r1 => c r1 * e r1 d)) *
              (Finset.univ : Finset R).sum (fun r2 => star (c r2) * star (e r2 d))) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [hgroup d, star_sum]
            congr 1
            refine Finset.sum_congr rfl fun r2 _ => ?_
            rw [star_mul']
      _ = (Finset.univ : Finset R).sum (fun d =>
            (Finset.univ : Finset R).sum (fun r1 =>
              (Finset.univ : Finset R).sum (fun r2 =>
                c r1 * star (c r2) * (e r1 d * star (e r2 d))))) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun r1 _ => ?_
            refine Finset.sum_congr rfl fun r2 _ => ?_
            ring
      _ = (Finset.univ : Finset R).sum (fun r1 =>
            (Finset.univ : Finset R).sum (fun r2 =>
              c r1 * star (c r2) *
                (Finset.univ : Finset R).sum (fun d => e r1 d * star (e r2 d)))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r1 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r2 _ => ?_
            rw [Finset.mul_sum]
      _ = (Finset.univ : Finset R).sum (fun r1 =>
            (Finset.univ : Finset R).sum (fun r2 =>
              if r1 = r2 then c r1 * star (c r2) * (Fintype.card R : ℂ) else 0)) := by
            refine Finset.sum_congr rfl fun r1 _ => ?_
            refine Finset.sum_congr rfl fun r2 _ => ?_
            rw [horth r1 r2]
            split_ifs <;> simp
      _ = (Finset.univ : Finset R).sum (fun r1 =>
            c r1 * star (c r1) * (Fintype.card R : ℂ)) := by
            refine Finset.sum_congr rfl fun r1 _ => ?_
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      _ = (Fintype.card R : ℂ) *
            (Finset.univ : Finset R).sum (fun r0 => c r0 * star (c r0)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r0 _ => by ring
  refine ⟨hparseval, ?_⟩
  rw [hparseval, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hpart : S.sum (fun n => ‖b n‖ ^ 2) =
      (Finset.univ : Finset R).sum (fun r0 =>
        (S.filter (fun n => res n = r0)).sum (fun n => ‖b n‖ ^ 2)) :=
    (Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset R))
      (g := res) (fun _ _ => Finset.mem_univ _) (fun n => ‖b n‖ ^ 2)).symm
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_le_sum fun r0 _ => ?_
  let F : Finset α := S.filter (fun n => res n = r0)
  have hnorm_le : ‖F.sum (fun n => b n * theta n)‖ ≤ F.sum (fun n => ‖b n‖) := by
    calc
      ‖F.sum (fun n => b n * theta n)‖
        ≤ F.sum (fun n => ‖b n * theta n‖) := norm_sum_le _ _
      _ = F.sum (fun n => ‖b n‖) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [norm_mul, htheta n (Finset.mem_filter.mp hn).1, mul_one]
  have hsq_le : ‖c r0‖ ^ 2 ≤ (F.sum (fun n => ‖b n‖)) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hcs : (F.sum (fun n => ‖b n‖)) ^ 2 ≤ (F.card : ℝ) * F.sum (fun n => ‖b n‖ ^ 2) :=
    sq_sum_le_card_mul_sum_sq
  have hcard_le : (F.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard r0
  have hsum_nn : 0 ≤ F.sum (fun n => ‖b n‖ ^ 2) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact hsq_le.trans (hcs.trans (mul_le_mul_of_nonneg_right hcard_le hsum_nn))

private lemma shell_geom_sum_and_bound (K : ℕ) (X R : ℚ) :
    ((Finset.range K).sum (fun j => ((3 : ℚ) ^ j + X / R)) =
      ((3 : ℚ) ^ K - 1) / 2 + (K : ℚ) * (X / R)) ∧
    (1 ≤ K → 0 < R → R * (3 : ℚ) ^ (K - 1) = X →
      1 + (Finset.range K).sum (fun j => ((3 : ℚ) ^ j + X / R)) ≤
        1 + ((K : ℚ) + 2) * (X / R)) := by
  have hsum : (Finset.range K).sum (fun j => ((3 : ℚ) ^ j + X / R)) =
      ((3 : ℚ) ^ K - 1) / 2 + (K : ℚ) * (X / R) := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      ring
  refine ⟨hsum, fun hK hR hX => ?_⟩
  rw [hsum]
  have hdiv : X / R = (3 : ℚ) ^ (K - 1) := by
    rw [← hX, mul_div_cancel_left₀ _ hR.ne']
  have hpow : (3 : ℚ) ^ K = 3 * (3 : ℚ) ^ (K - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ']
  have hpow_pos : (0 : ℚ) ≤ (3 : ℚ) ^ (K - 1) := by positivity
  rw [hpow, hdiv]
  linarith

private lemma spectral_geometric_assembly
    (S C_bes C_ls R A B M K N_a N_b : ℚ)
    (_hCbes : 0 ≤ C_bes) (hCls : 0 ≤ C_ls) (hR : 0 < R)
    (hM : 0 ≤ M) (_hK : 0 ≤ K) (hNa : 0 ≤ N_a) (_hNb : 0 ≤ N_b)
    (hS : S ^ 2 ≤ C_bes ^ 2 * R * A ^ 2 * B ^ 2)
    (hA : A ^ 2 ≤ C_ls * (1 + M / R) * N_a)
    (hB : B ^ 2 ≤ C_ls * (1 + K / R) * N_b) :
    S ^ 2 ≤ (C_bes * C_ls) ^ 2 * R * (1 + M / R) * (1 + K / R) * N_a * N_b := by
  have hB0 : 0 ≤ B ^ 2 := sq_nonneg B
  have hA_rhs : 0 ≤ C_ls * (1 + M / R) * N_a := by positivity
  have hCR : 0 ≤ C_bes ^ 2 * R := by positivity
  have hAB : A ^ 2 * B ^ 2 ≤ (C_ls * (1 + M / R) * N_a) * (C_ls * (1 + K / R) * N_b) :=
    mul_le_mul hA hB hB0 hA_rhs
  calc
    S ^ 2 ≤ C_bes ^ 2 * R * A ^ 2 * B ^ 2 := hS
    _ = (C_bes ^ 2 * R) * (A ^ 2 * B ^ 2) := by ring
    _ ≤ (C_bes ^ 2 * R) * ((C_ls * (1 + M / R) * N_a) * (C_ls * (1 + K / R) * N_b)) :=
      mul_le_mul_of_nonneg_left hAB hCR
    _ = (C_bes * C_ls) ^ 2 * R * (1 + M / R) * (1 + K / R) * N_a * N_b := by ring

end TwinPrimesCosetSieve

theorem Conjectures.TwinPrimes.F31p1CosetCharCutoffAndTwistedParsevalSieve : ((∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
   (H : Subgroup G) [DecidablePred (fun h => h ∈ H)] (chi : G →* ℂ) (g : G),
  (∃ h0 : G, h0 ∈ H ∧ chi h0 ≠ 1) →
  ((Finset.univ : Finset G).filter (fun h => h ∈ H)).sum (fun h => chi (g * h)) = 0) ∧
(∀ (α R : Type) [DecidableEq α] [Fintype R] [DecidableEq R]
   (S : Finset α) (res : α → R) (e : R → R → ℂ) (b theta : α → ℂ) (M : ℕ),
  (∀ r1 r2 : R,
    (Finset.univ : Finset R).sum (fun d => e r1 d * star (e r2 d)) =
      if r1 = r2 then (Fintype.card R : ℂ) else 0) →
  (∀ n ∈ S, ‖theta n‖ = 1) →
  (∀ r0 : R, (S.filter (fun n => res n = r0)).card ≤ M) →
  ((Finset.univ : Finset R).sum (fun d =>
      ‖S.sum (fun n => (b n * theta n) * e (res n) d)‖ ^ 2) =
    (Fintype.card R : ℝ) *
      (Finset.univ : Finset R).sum (fun r0 =>
        ‖(S.filter (fun n => res n = r0)).sum (fun n => b n * theta n)‖ ^ 2)) ∧
  ((Finset.univ : Finset R).sum (fun d =>
      ‖S.sum (fun n => (b n * theta n) * e (res n) d)‖ ^ 2) ≤
    (Fintype.card R : ℝ) * (M : ℝ) * S.sum (fun n => ‖b n‖ ^ 2))) ∧
(∀ (K : ℕ) (X R : ℚ),
  ((Finset.range K).sum (fun j => ((3 : ℚ) ^ j + X / R)) =
    ((3 : ℚ) ^ K - 1) / 2 + (K : ℚ) * (X / R)) ∧
  (1 ≤ K → 0 < R → R * (3 : ℚ) ^ (K - 1) = X →
    1 + (Finset.range K).sum (fun j => ((3 : ℚ) ^ j + X / R)) ≤
      1 + ((K : ℚ) + 2) * (X / R))) ∧
((∀ delta : ℤ, 2 ≤ delta → max 2 (Int.toNat (4 - delta)) = 2) ∧
 (∀ d_g : ℚ, 0 < d_g →
    -2 * d_g + (1 / 2 : ℚ) * d_g = -(3 / 2 : ℚ) * d_g ∧ -(3 / 2 : ℚ) * d_g < 0) ∧
 (∀ (S C_bes C_ls R A B M K N_a N_b : ℚ),
    0 ≤ C_bes → 0 ≤ C_ls → 0 < R → 0 ≤ M → 0 ≤ K → 0 ≤ N_a → 0 ≤ N_b →
    S ^ 2 ≤ C_bes ^ 2 * R * A ^ 2 * B ^ 2 →
    A ^ 2 ≤ C_ls * (1 + M / R) * N_a →
    B ^ 2 ≤ C_ls * (1 + K / R) * N_b →
    S ^ 2 ≤ (C_bes * C_ls) ^ 2 * R * (1 + M / R) * (1 + K / R) * N_a * N_b))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact TwinPrimesCosetSieve.coset_char_annihilation
  · exact TwinPrimesCosetSieve.twisted_parseval_and_sieve
  · exact TwinPrimesCosetSieve.shell_geom_sum_and_bound
  · intro delta hdelta
    omega
  · intro d_g hd
    constructor <;> linarith
  · exact TwinPrimesCosetSieve.spectral_geometric_assembly
