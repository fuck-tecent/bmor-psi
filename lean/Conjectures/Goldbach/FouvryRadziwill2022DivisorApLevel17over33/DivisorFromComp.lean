import Mathlib
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.LandreauShiu
import Conjectures.Goldbach.FouvryRadziwill2022DivisorApLevel17over33.Defs
import Conjectures.Goldbach.FouvryRadziwill2022DivisorApLevel17over33.DivisorFromCompHelpers

open Finset BigOperators

namespace FouvryRadziwillDiv

abbrev TrivialSBoundProp : Prop :=
  ∀ (k : ℕ) (δ : ℝ), 1 ≤ k → 0 < δ → δ < 1 / (20 * (k : ℝ)) →
    ∃ (A_good C X₀ : ℝ), 2 ≤ A_good ∧ 0 < C ∧ 12 ≤ X₀ ∧
    ∀ (x Q : ℝ) (a : ℤ),
      X₀ ≤ x → 1 ≤ Q → Q ≤ x ^ ((17 : ℝ) / 33) →
      1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      ∑ q ∈ compSet Q a,
        ((∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
            (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ n ∉ goodSet δ A_good x), tauK k n) +
         (1 / (Nat.totient q : ℝ)) *
          (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
            (fun n : ℕ => Nat.Coprime n q ∧ n ∉ goodSet δ A_good x), tauK k n)) ≤
        C * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ))

/-! ### 6-Call Dyadic Short-Interval Reduction to `CompModuliProp` -/

private noncomputable def compDiff (x : ℝ) (a : ℤ) (α : ℕ → ℂ) (M N : ℝ) (q : ℕ) : ℂ :=
  letI := Classical.propDecidable
  (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
    ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
      (fun n : ℕ =>
        x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
        ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
      α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) -
  (((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
    (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
      ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
        (fun n : ℕ =>
          x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
          Nat.Coprime (m * n) q),
        α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))

private abbrev CompVmBound (k : ℕ) (δ A_cm C_cm : ℝ) : Prop :=
  letI := Classical.propDecidable;
  ∀ (M N x Q : ℝ) (a : ℤ) (α : ℕ → ℂ),
    2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
    1 ≤ Q → 1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
    (Real.exp ((Real.log x) ^ δ) ≤ N ∧
      N ≤ (Q ^ (-((11 : ℝ) / 12))) * (x ^ (((17 : ℝ) / 36) - δ))) →
    (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
    ∑ q ∈ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter
        (fun q : ℕ => 1 ≤ q ∧ Nat.Coprime q (Int.natAbs a)),
      ‖(∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
          ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
            (fun n : ℕ =>
              x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
              ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
            α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) -
       (((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
         (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
           ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
             (fun n : ℕ =>
               x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
               Nat.Coprime (m * n) q),
             α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))‖ ≤
      C_cm * x / ((Real.log x) ^ A_cm)

private lemma short_interval_vm_pointwise {k : ℕ} {x u v : ℝ} {a : ℤ} {q : ℕ}
    {P_m : ℕ → Prop} [DecidablePred P_m]
    (hx : 0 < x) (hu_pos : 0 < u) (huv : u < v) (hvu : v ≤ (5 / 4) * u) :
    let M_a : ℝ := x / v
    let α : ℕ → ℂ := fun m => if P_m m then ((tauK k m : ℝ) : ℂ) else 0
    |(∑ m ∈ (Finset.Ioc ⌊M_a⌋₊ ⌊4 * M_a⌋₊).filter P_m,
        ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter
          (fun n : ℕ => x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
            ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
          tauK k m * ArithmeticFunction.vonMangoldt n) -
     (1 / (Nat.totient q : ℝ)) *
       (∑ m ∈ (Finset.Ioc ⌊M_a⌋₊ ⌊4 * M_a⌋₊).filter P_m,
         ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter
           (fun n : ℕ => x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
             Nat.Coprime (m * n) q),
           tauK k m * ArithmeticFunction.vonMangoldt n)| ≤
      ‖compDiff x a α M_a u q‖ + ‖compDiff x a α M_a v q‖ +
      ‖compDiff x a α M_a (2 * u) q‖ + ‖compDiff x a α M_a (2 * v) q‖ +
      ‖compDiff x a α (2 * M_a) u q‖ + ‖compDiff x a α (2 * M_a) v q‖ := by
  intro M_a α
  have hv_pos : 0 < v := lt_trans hu_pos huv
  have hMa_pos : 0 < M_a := div_pos hx hv_pos
  have hsplit_Ioc : Finset.Ioc ⌊M_a⌋₊ ⌊4 * M_a⌋₊ =
      Finset.Ioc ⌊M_a⌋₊ ⌊2 * M_a⌋₊ ∪ Finset.Ioc ⌊2 * M_a⌋₊ ⌊2 * (2 * M_a)⌋₊ := by
    rw [show 2 * (2 * M_a) = 4 * M_a by ring]
    exact (Finset.Ioc_union_Ioc_eq_Ioc (Nat.floor_mono (by linarith))
      (Nat.floor_mono (by linarith))).symm
  have hdisj_Ioc : Disjoint (Finset.Ioc ⌊M_a⌋₊ ⌊2 * M_a⌋₊)
      (Finset.Ioc ⌊2 * M_a⌋₊ ⌊2 * (2 * M_a)⌋₊) := by
    refine Finset.disjoint_left.mpr fun m hm1 hm2 => ?_
    have ha := (Finset.mem_Ioc.mp hm1).2
    have hb := (Finset.mem_Ioc.mp hm2).1
    omega
  let P1 : ℕ → ℕ → Prop := fun m n =>
    x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
  let P2 : ℕ → ℕ → Prop := fun m n =>
    x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ Nat.Coprime (m * n) q
  have hcast_sum : ∀ (Q_p : ℕ → ℕ → Prop) [∀ m, DecidablePred (Q_p m)],
      (((∑ m ∈ (Finset.Ioc ⌊M_a⌋₊ ⌊4 * M_a⌋₊).filter P_m,
          ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter (Q_p m),
            tauK k m * ArithmeticFunction.vonMangoldt n : ℝ)) : ℂ) =
      ∑ m ∈ Finset.Ioc ⌊M_a⌋₊ ⌊4 * M_a⌋₊,
        ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter (Q_p m),
          α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
    intro Q_p _
    rw [Finset.sum_filter]
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [α]
    by_cases hPm : P_m m
    · simp [hPm]
    · simp [hPm]
  have hsplit_sum : ∀ (Q_p : ℕ → ℕ → Prop) [∀ m, DecidablePred (Q_p m)],
      (∀ m n, Q_p m n → ((m * n : ℕ) : ℝ) ≤ 2 * x) →
      ∑ m ∈ Finset.Ioc ⌊M_a⌋₊ ⌊4 * M_a⌋₊,
        ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter (Q_p m),
          α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) =
      (∑ m ∈ Finset.Ioc ⌊M_a⌋₊ ⌊2 * M_a⌋₊,
        ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter (Q_p m),
          α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) -
      (∑ m ∈ Finset.Ioc ⌊M_a⌋₊ ⌊2 * M_a⌋₊,
        ∑ n ∈ (Finset.Ioc ⌊v⌋₊ ⌊2 * v⌋₊).filter (Q_p m),
          α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) +
      (∑ m ∈ Finset.Ioc ⌊M_a⌋₊ ⌊2 * M_a⌋₊,
        ∑ n ∈ (Finset.Ioc ⌊2 * u⌋₊ ⌊2 * (2 * u)⌋₊).filter (Q_p m),
          α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) -
      (∑ m ∈ Finset.Ioc ⌊M_a⌋₊ ⌊2 * M_a⌋₊,
        ∑ n ∈ (Finset.Ioc ⌊2 * v⌋₊ ⌊2 * (2 * v)⌋₊).filter (Q_p m),
          α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) +
      ((∑ m ∈ Finset.Ioc ⌊2 * M_a⌋₊ ⌊2 * (2 * M_a)⌋₊,
        ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter (Q_p m),
          α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) -
      (∑ m ∈ Finset.Ioc ⌊2 * M_a⌋₊ ⌊2 * (2 * M_a)⌋₊,
        ∑ n ∈ (Finset.Ioc ⌊v⌋₊ ⌊2 * v⌋₊).filter (Q_p m),
          α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))) := by
    intro Q_p _ hQp
    rw [hsplit_Ioc, Finset.sum_union hdisj_Ioc]
    congr 1
    · have hpt : ∀ m ∈ Finset.Ioc ⌊M_a⌋₊ ⌊2 * M_a⌋₊,
          ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter (Q_p m),
            α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) =
          (∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter (Q_p m),
            α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) -
          (∑ n ∈ (Finset.Ioc ⌊v⌋₊ ⌊2 * v⌋₊).filter (Q_p m),
            α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) +
          (∑ n ∈ (Finset.Ioc ⌊2 * u⌋₊ ⌊2 * (2 * u)⌋₊).filter (Q_p m),
            α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) -
          (∑ n ∈ (Finset.Ioc ⌊2 * v⌋₊ ⌊2 * (2 * v)⌋₊).filter (Q_p m),
            α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) := by
        intro m hm
        have hm_gt : x / v < (m : ℝ) :=
          (Nat.floor_lt hMa_pos.le).mp (Finset.mem_Ioc.mp hm).1
        exact sum_Ioc_short_eq_four_dyadic hu_pos huv hvu hm_gt (Q_p m) (hQp m) _
      rw [Finset.sum_congr rfl hpt]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    · have hpt : ∀ m ∈ Finset.Ioc ⌊2 * M_a⌋₊ ⌊2 * (2 * M_a)⌋₊,
          ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter (Q_p m),
            α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) =
          (∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter (Q_p m),
            α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) -
          (∑ n ∈ (Finset.Ioc ⌊v⌋₊ ⌊2 * v⌋₊).filter (Q_p m),
            α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) := by
        intro m hm
        have hm_gt : 2 * (x / v) < (m : ℝ) :=
          (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hm).1
        exact sum_Ioc_short_eq_two_dyadic hu_pos huv hvu hm_gt (Q_p m) (hQp m) _
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
  have hcomp_eq : ∀ M N : ℝ,
      compDiff x a α M N q =
      (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
        ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (P1 m),
          α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) -
      (((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
        (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
          ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (P2 m),
            α m * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) := by
    intro M N
    unfold compDiff
    congr 1
    · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext n; simp only [Finset.mem_filter, P1]
    · congr 1
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext n; simp only [Finset.mem_filter, P2]
  have hnorm_eq :
      |(∑ m ∈ (Finset.Ioc ⌊M_a⌋₊ ⌊4 * M_a⌋₊).filter P_m,
          ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter (P1 m),
            tauK k m * ArithmeticFunction.vonMangoldt n) -
       (1 / (Nat.totient q : ℝ)) *
         (∑ m ∈ (Finset.Ioc ⌊M_a⌋₊ ⌊4 * M_a⌋₊).filter P_m,
           ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter (P2 m),
             tauK k m * ArithmeticFunction.vonMangoldt n)| =
      ‖compDiff x a α M_a u q - compDiff x a α M_a v q + compDiff x a α M_a (2 * u) q -
        compDiff x a α M_a (2 * v) q +
        (compDiff x a α (2 * M_a) u q - compDiff x a α (2 * M_a) v q)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1
    rw [Complex.ofReal_sub, Complex.ofReal_mul, hcast_sum P1, hcast_sum P2,
      hsplit_sum P1 (fun _ _ h => h.2.1), hsplit_sum P2 (fun _ _ h => h.2.1),
      hcomp_eq M_a u, hcomp_eq M_a v, hcomp_eq M_a (2 * u), hcomp_eq M_a (2 * v),
      hcomp_eq (2 * M_a) u, hcomp_eq (2 * M_a) v]
    ring
  rw [hnorm_eq]
  set d1 := compDiff x a α M_a u q
  set d2 := compDiff x a α M_a v q
  set d3 := compDiff x a α M_a (2 * u) q
  set d4 := compDiff x a α M_a (2 * v) q
  set d5 := compDiff x a α (2 * M_a) u q
  set d6 := compDiff x a α (2 * M_a) v q
  calc
    ‖d1 - d2 + d3 - d4 + (d5 - d6)‖
      ≤ ‖d1 - d2 + d3 - d4‖ + ‖d5 - d6‖ := norm_add_le _ _
    _ ≤ (‖d1 - d2 + d3‖ + ‖d4‖) + (‖d5‖ + ‖d6‖) := add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ ≤ ((‖d1 - d2‖ + ‖d3‖) + ‖d4‖) + (‖d5‖ + ‖d6‖) :=
        (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl)
    _ ≤ ((‖d1‖ + ‖d2‖ + ‖d3‖) + ‖d4‖) + (‖d5‖ + ‖d6‖) :=
        (add_le_add (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl) le_rfl)
    _ = ‖d1‖ + ‖d2‖ + ‖d3‖ + ‖d4‖ + ‖d5‖ + ‖d6‖ := by ring

private lemma short_interval_vm_bound {k : ℕ} {ε δ A_cm C_cm x Q u v : ℝ} {a : ℤ}
    {P_m : ℕ → Prop} [DecidablePred P_m]
    (hPm_pos : ∀ m, P_m m → 1 ≤ m)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    (hx : 3072 ≤ x) (hQ1 : 1 ≤ Q) (hQ_le : Q ≤ x ^ (((17 : ℝ) / 33) - ε))
    (ha1 : 1 ≤ a.natAbs) (ha_le : (a.natAbs : ℝ) ≤ x / 12)
    (h8_le : 8 * x ^ δ ≤ x ^ (((11 : ℝ) / 12) * ε - δ))
    (hu_lo : jLo δ x ≤ u) (huv : u < v) (hvu : v ≤ (5 / 4) * u) (hv_hi : v ≤ 4 * x ^ δ)
    (hcm : CompVmBound k δ A_cm C_cm) :
    ∑ q ∈ compSet Q a,
      |(∑ m ∈ (Finset.Ioc ⌊x / v⌋₊ ⌊4 * (x / v)⌋₊).filter P_m,
          ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter
            (fun n : ℕ => x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
              ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
            tauK k m * ArithmeticFunction.vonMangoldt n) -
       (1 / (Nat.totient q : ℝ)) *
         (∑ m ∈ (Finset.Ioc ⌊x / v⌋₊ ⌊4 * (x / v)⌋₊).filter P_m,
           ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter
             (fun n : ℕ => x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
               Nat.Coprime (m * n) q),
             tauK k m * ArithmeticFunction.vonMangoldt n)| ≤
      6 * C_cm * x / (Real.log x) ^ A_cm := by
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h1
  have hjLo_ge2 : 2 ≤ jLo δ x := by
    unfold jLo
    have h1 : (1 : ℝ) ≤ (Real.log x) ^ δ := by
      calc
        (1 : ℝ) = (Real.log x) ^ (0 : ℝ) := by simp
        _ ≤ (Real.log x) ^ δ := Real.rpow_le_rpow_of_exponent_le hlogx_ge1 hδ0.le
    calc
      (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      _ ≤ Real.exp ((Real.log x) ^ δ) := Real.exp_le_exp.mpr h1
  have hu_ge2 : 2 ≤ u := hjLo_ge2.trans hu_lo
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  set M_a : ℝ := x / v
  have hMa_ge : (1 / 4) * x ^ (1 - δ) ≤ M_a := by
    have h1 : x / (4 * x ^ δ) ≤ x / v := div_le_div_of_nonneg_left (by linarith) hv_pos hv_hi
    have h2 : x / (4 * x ^ δ) = (1 / 4) * x ^ (1 - δ) := by
      rw [Real.rpow_sub (by linarith), Real.rpow_one]; ring
    linarith
  have h2v_le_Ma : 2 * v ≤ M_a := by
    have h1 : 2 * v ≤ 8 * x ^ δ := by linarith
    have h2 : 8 * x ^ δ ≤ (1 / 4) * x ^ (1 - δ) := by
      have h32 : (32 : ℝ) ≤ x ^ (1 - 2 * δ) := by
        have hhalf : (32 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
          have hsq : (32 : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 2)) ^ 2 := by
            rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul (by linarith)]
            norm_num; linarith
          nlinarith [Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < x) ((1 : ℝ) / 2)]
        exact hhalf.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      have hmul := mul_le_mul_of_nonneg_right h32
        (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < x) δ).le
      rw [← Real.rpow_add (by linarith)] at hmul
      have hexp : 1 - 2 * δ + δ = 1 - δ := by ring
      rw [hexp] at hmul
      linarith
    linarith
  have hQ_upper : x ^ (((11 : ℝ) / 12) * ε - δ) ≤
      (Q ^ (-((11 : ℝ) / 12))) * (x ^ (((17 : ℝ) / 36) - δ)) := by
    have hQpow : (x ^ (((17 : ℝ) / 33) - ε)) ^ (-((11 : ℝ) / 12)) ≤ Q ^ (-((11 : ℝ) / 12)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hQ_le (by norm_num)
    have hrpow : (x ^ (((17 : ℝ) / 33) - ε)) ^ (-((11 : ℝ) / 12)) =
        x ^ (-((17 : ℝ) / 36) + ((11 : ℝ) / 12) * ε) := by
      rw [← Real.rpow_mul (by linarith)]
      congr 1; ring
    rw [hrpow] at hQpow
    have hmul := mul_le_mul_of_nonneg_right hQpow
      (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < x) (((17 : ℝ) / 36) - δ)).le
    rw [← Real.rpow_add (by linarith)] at hmul
    have hexp : -((17 : ℝ) / 36) + ((11 : ℝ) / 12) * ε + (((17 : ℝ) / 36) - δ) =
        ((11 : ℝ) / 12) * ε - δ := by ring
    rwa [hexp] at hmul
  let α : ℕ → ℂ := fun m => if P_m m then ((tauK k m : ℝ) : ℂ) else 0
  have hα_bound : ∀ (M : ℝ) (m : ℕ), m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ →
      ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k) := by
    intro _ m _
    dsimp [α]
    split_ifs with hPm
    · rw [Complex.norm_real, Real.norm_of_nonneg (tauK_nonneg k m)]
      exact tauK_le_tau_pow k m (hPm_pos m hPm)
    · rw [norm_zero]
      positivity
  have hcall : ∀ M N : ℝ, u ≤ N → N ≤ 2 * v → M_a ≤ M →
      M * N / 2 ≤ x → x ≤ 4 * M * N →
      ∑ q ∈ compSet Q a, ‖compDiff x a α M N q‖ ≤ C_cm * x / (Real.log x) ^ A_cm := by
    intro M N hNu hN2v hMMa hMN1 hMN2
    have hupper : N ≤ (Q ^ (-((11 : ℝ) / 12))) * (x ^ (((17 : ℝ) / 36) - δ)) :=
      calc
        N ≤ 2 * v := hN2v
        _ ≤ 8 * x ^ δ := by linarith
        _ ≤ x ^ (((11 : ℝ) / 12) * ε - δ) := h8_le
        _ ≤ (Q ^ (-((11 : ℝ) / 12))) * (x ^ (((17 : ℝ) / 36) - δ)) := hQ_upper
    have hbound := hcm M N x Q a α (hu_ge2.trans hNu) ((hN2v.trans h2v_le_Ma).trans hMMa)
      hMN1 hMN2 hQ1 ha1 ha_le ⟨hu_lo.trans hNu, hupper⟩ (hα_bound M)
    have heq_sum : ∑ q ∈ compSet Q a, ‖compDiff x a α M N q‖ =
        ∑ q ∈ (letI := Classical.propDecidable
          (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ => 1 ≤ q ∧ Nat.Coprime q a.natAbs)),
          ‖compDiff x a α M N q‖ := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext q; unfold compSet; simp only [Finset.mem_filter]
    rw [heq_sum]
    exact hbound
  have hMau_le : M_a * u ≤ x := by
    dsimp [M_a]; rw [div_mul_eq_mul_div x v u, div_le_iff₀ hv_pos]; nlinarith
  have hMau_ge : (4 / 5) * x ≤ M_a * u := by
    dsimp [M_a]; rw [div_mul_eq_mul_div x v u, le_div_iff₀ hv_pos]; nlinarith
  have hMav_eq : M_a * v = x := div_mul_cancel₀ x hv_pos.ne'
  have h1 := hcall M_a u le_rfl (by linarith) le_rfl (by linarith) (by linarith)
  have h2 := hcall M_a v huv.le (by linarith) le_rfl (by linarith) (by linarith)
  have h3 := hcall M_a (2 * u) (by linarith) (by linarith) le_rfl (by linarith) (by linarith)
  have h4 := hcall M_a (2 * v) (by linarith) le_rfl le_rfl (by linarith) (by linarith)
  have h5 := hcall (2 * M_a) u le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
  have h6 := hcall (2 * M_a) v huv.le (by linarith) (by linarith) (by linarith) (by linarith)
  calc
    ∑ q ∈ compSet Q a, _
      ≤ ∑ q ∈ compSet Q a,
          (‖compDiff x a α M_a u q‖ + ‖compDiff x a α M_a v q‖ +
          ‖compDiff x a α M_a (2 * u) q‖ + ‖compDiff x a α M_a (2 * v) q‖ +
          ‖compDiff x a α (2 * M_a) u q‖ + ‖compDiff x a α (2 * M_a) v q‖) :=
        Finset.sum_le_sum fun q _ => short_interval_vm_pointwise (by linarith) hu_pos huv hvu
    _ = (∑ q ∈ compSet Q a, ‖compDiff x a α M_a u q‖) +
        (∑ q ∈ compSet Q a, ‖compDiff x a α M_a v q‖) +
        (∑ q ∈ compSet Q a, ‖compDiff x a α M_a (2 * u) q‖) +
        (∑ q ∈ compSet Q a, ‖compDiff x a α M_a (2 * v) q‖) +
        (∑ q ∈ compSet Q a, ‖compDiff x a α (2 * M_a) u q‖) +
        (∑ q ∈ compSet Q a, ‖compDiff x a α (2 * M_a) v q‖) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ 6 * C_cm * x / (Real.log x) ^ A_cm := by
        have h6eq : 6 * (C_cm * x / (Real.log x) ^ A_cm) = 6 * C_cm * x / (Real.log x) ^ A_cm := by
          ring
        linarith

/-! ### Comparing Primes to von Mangoldt on Each Subinterval -/

private lemma abs_one_sub_log_div_le {u v : ℝ} {B p : ℕ} {x : ℝ}
    (hu_ge : Real.exp 1 ≤ u)
    (huv_le : v ≤ u * (1 + 1 / (Real.log x) ^ B))
    (hp_gt : u < (p : ℝ)) (hp_le : (p : ℝ) ≤ v) :
    |1 - Real.log (p : ℝ) / Real.log u| ≤ 1 / (Real.log x) ^ B := by
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu_ge
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans hu_pos hp_gt
  have hlogu_ge1 : 1 ≤ Real.log u := by
    have h := Real.log_le_log (Real.exp_pos 1) hu_ge
    rwa [Real.log_exp] at h
  have hlogp_ge : Real.log u ≤ Real.log (p : ℝ) := Real.log_le_log hu_pos hp_gt.le
  have hratio_ge1 : 1 ≤ Real.log (p : ℝ) / Real.log u := (one_le_div (by linarith)).mpr hlogp_ge
  rw [abs_of_nonpos (by linarith)]
  have hdiff_eq : -(1 - Real.log (p : ℝ) / Real.log u) =
      Real.log ((p : ℝ) / u) / Real.log u := by
    rw [Real.log_div hp_pos.ne' hu_pos.ne']
    field_simp [show Real.log u ≠ 0 by linarith]
    ring
  rw [hdiff_eq]
  have hlog_div_le : Real.log ((p : ℝ) / u) ≤ (p : ℝ) / u - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hp_pos hu_pos)
  have hp_div_le : (p : ℝ) / u ≤ 1 + 1 / (Real.log x) ^ B := by
    rw [div_le_iff₀ hu_pos]
    linarith
  have hnum_le : Real.log ((p : ℝ) / u) ≤ 1 / (Real.log x) ^ B := by linarith
  have hnum_nn : 0 ≤ Real.log ((p : ℝ) / u) :=
    Real.log_nonneg ((one_le_div hu_pos).mpr hp_gt.le)
  calc
    Real.log ((p : ℝ) / u) / Real.log u
      ≤ Real.log ((p : ℝ) / u) / 1 := div_le_div_of_nonneg_left hnum_nn zero_lt_one hlogu_ge1
    _ = Real.log ((p : ℝ) / u) := div_one _
    _ ≤ 1 / (Real.log x) ^ B := hnum_le

private lemma diff_prime_log_vs_vm_sum {δ A x : ℝ} {B k ℓ r : ℕ}
    (hx : 2 ≤ x) (hA : 0 ≤ A) (hB : 1 ≤ B) (hlog : 4 ≤ Real.log x)
    (hu_ge : Real.exp 1 ≤ subPt δ A B x ℓ r)
    (P : ℕ → Prop) [DecidablePred P] :
    |∑ m ∈ complFilter δ A x B ℓ r,
        ∑ p ∈ primeSubFilter δ A x B ℓ r m P,
          (k : ℝ) * tauK k m * (Real.log (p : ℝ) / Real.log (subPt δ A B x ℓ r)) -
     ∑ m ∈ complFilter δ A x B ℓ r,
        ∑ n ∈ (Finset.Ioc ⌊subPt δ A B x ℓ r⌋₊ ⌊subPt δ A B x ℓ (r + 1)⌋₊).filter
          (fun n : ℕ => x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P (m * n)),
          (k : ℝ) * tauK k m * (ArithmeticFunction.vonMangoldt n / Real.log (subPt δ A B x ℓ r))| ≤
      2 * ∑ n ∈ (Finset.Ioc ⌊subPt δ A B x ℓ r⌋₊ ⌊subPt δ A B x ℓ (r + 1)⌋₊).filter
          (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime),
        ∑ m ∈ (Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊).filter (fun m : ℕ => P (m * n)),
          (k : ℝ) * tauK k m := by
  classical
  set u : ℝ := subPt δ A B x ℓ r
  set v : ℝ := subPt δ A B x ℓ (r + 1)
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu_ge
  have hv_pos : 0 < v := subPt_pos hx ℓ (r + 1)
  have hlogu_ge1 : 1 ≤ Real.log u := by
    have h := Real.log_le_log (Real.exp_pos 1) hu_ge
    rwa [Real.log_exp] at h
  have hvu : v ≤ (5 / 4) * u := subPt_step_le_five_fourths hx hA hB hlog ℓ r
  have hv_le_sq : v ≤ u ^ 2 := by
    have hu_ge2 : 2 ≤ u := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  -- Pointwise for each m, the difference is the sum over prime powers (non-prime)
  have hinner_eq : ∀ m ∈ complFilter δ A x B ℓ r,
      (∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter
          (fun n : ℕ => x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P (m * n)),
          (k : ℝ) * tauK k m * (ArithmeticFunction.vonMangoldt n / Real.log u)) -
      (∑ p ∈ primeSubFilter δ A x B ℓ r m P,
          (k : ℝ) * tauK k m * (Real.log (p : ℝ) / Real.log u)) =
      ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter
          (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime ∧
            x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P (m * n)),
          (k : ℝ) * tauK k m * (ArithmeticFunction.vonMangoldt n / Real.log u) := by
    intro m _
    have hprime_eq : ∑ p ∈ primeSubFilter δ A x B ℓ r m P,
        (k : ℝ) * tauK k m * (Real.log (p : ℝ) / Real.log u) =
        ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊,
          if n.Prime ∧ x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P (m * n) then
            (k : ℝ) * tauK k m * (ArithmeticFunction.vonMangoldt n / Real.log u)
          else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun n hn => ?_
      · ext n; rw [mem_primeSubFilter, Finset.mem_filter]
      · have hnp : n.Prime := (Finset.mem_filter.mp hn).2.1
        rw [ArithmeticFunction.vonMangoldt_apply_prime hnp]
    rw [hprime_eq, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hcond : x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P (m * n)
    · by_cases hpr : n.Prime
      · simp only [hcond, hpr, not_true_eq_false, and_false, and_true, ↓reduceIte, sub_self]
      · by_cases hpp : IsPrimePow n
        · simp only [hcond, hpr, hpp, and_self, false_and, not_false_eq_true, ↓reduceIte, sub_zero]
        · have hvm0 : ArithmeticFunction.vonMangoldt n = 0 :=
            ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
          simp only [hcond, hpr, hpp, hvm0, zero_div, mul_zero, false_and, and_true, ↓reduceIte,
            sub_zero]
    · simp only [hcond, and_false, ↓reduceIte, sub_self]
  have hdiff_eq :
      ∑ m ∈ complFilter δ A x B ℓ r,
        ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter
          (fun n : ℕ => x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P (m * n)),
          (k : ℝ) * tauK k m * (ArithmeticFunction.vonMangoldt n / Real.log u) -
      ∑ m ∈ complFilter δ A x B ℓ r,
        ∑ p ∈ primeSubFilter δ A x B ℓ r m P,
          (k : ℝ) * tauK k m * (Real.log (p : ℝ) / Real.log u) =
      ∑ m ∈ complFilter δ A x B ℓ r,
        ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter
          (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime ∧
            x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P (m * n)),
          (k : ℝ) * tauK k m * (ArithmeticFunction.vonMangoldt n / Real.log u) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hinner_eq
  rw [abs_sub_comm, hdiff_eq]
  have hnn : 0 ≤ ∑ m ∈ complFilter δ A x B ℓ r,
      ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter
        (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime ∧
          x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P (m * n)),
        (k : ℝ) * tauK k m * (ArithmeticFunction.vonMangoldt n / Real.log u) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (tauK_nonneg k _))
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith))
  rw [abs_of_nonneg hnn]
  have hbound_vm : ∀ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊,
      ArithmeticFunction.vonMangoldt n / Real.log u ≤ 2 := by
    intro n hn
    have hn_gt : u < (n : ℝ) := (Nat.floor_lt hu_pos.le).mp (Finset.mem_Ioc.mp hn).1
    have hn_le : (n : ℝ) ≤ v := (Nat.le_floor_iff hv_pos.le).mp (Finset.mem_Ioc.mp hn).2
    have hlogn_le : Real.log (n : ℝ) ≤ 2 * Real.log u := by
      have h1 := Real.log_le_log (lt_trans hu_pos hn_gt) (hn_le.trans hv_le_sq)
      rw [Real.log_pow] at h1
      simpa using h1
    rw [div_le_iff₀ (by linarith)]
    exact ArithmeticFunction.vonMangoldt_le_log.trans hlogn_le
  -- Bound by 2 * swapped sum over n and m
  calc
    ∑ m ∈ complFilter δ A x B ℓ r,
        ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter
          (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime ∧
            x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P (m * n)),
          (k : ℝ) * tauK k m * (ArithmeticFunction.vonMangoldt n / Real.log u)
      ≤ ∑ m ∈ complFilter δ A x B ℓ r,
          ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter
            (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime ∧
              x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P (m * n)),
            2 * ((k : ℝ) * tauK k m) := by
        refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n hn => ?_
        have hvm := hbound_vm n (Finset.mem_filter.mp hn).1
        have hkm : 0 ≤ (k : ℝ) * tauK k m := mul_nonneg (Nat.cast_nonneg k) (tauK_nonneg k m)
        nlinarith
    _ = 2 * ∑ m ∈ complFilter δ A x B ℓ r,
          ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime),
            if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P (m * n) then
              (k : ℝ) * tauK k m else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        simp_rw [mul_ite, mul_zero]
        rw [← Finset.sum_filter, Finset.filter_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext n; simp only [Finset.mem_filter]; tauto
    _ = 2 * ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime),
          ∑ m ∈ (complFilter δ A x B ℓ r).filter
            (fun m : ℕ => x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P (m * n)),
            (k : ℝ) * tauK k m := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => (Finset.sum_filter _ _).symm
    _ ≤ 2 * ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime),
          ∑ m ∈ (Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊).filter (fun m : ℕ => P (m * n)),
            (k : ℝ) * tauK k m := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => ?_) (by norm_num)
        have hn_gt : u < (n : ℝ) :=
          (Nat.floor_lt hu_pos.le).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans hu_pos hn_gt
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun _ _ _ => mul_nonneg (Nat.cast_nonneg k) (tauK_nonneg k _))
        intro m hm
        obtain ⟨_, hmn_lo, hmn_hi, hP⟩ := Finset.mem_filter.mp hm
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hP⟩
        · rw [Nat.floor_lt (by positivity), div_lt_iff₀ hn_pos]
          exact_mod_cast hmn_lo
        · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hn_pos]
          exact_mod_cast hmn_hi

/-! ### Good-Set Discrepancy Bound for Large `x` -/

private noncomputable def dPrime (δ A x : ℝ) (B k : ℕ) (a : ℤ) (q ℓ r : ℕ) : ℝ :=
  (∑ m ∈ complFilter δ A x B ℓ r,
    ∑ _p ∈ primeSubFilter δ A x B ℓ r m (fun n => ((q : ℤ) ∣ ((n : ℤ) - a))),
      (k : ℝ) * tauK k m) -
  (1 / (Nat.totient q : ℝ)) *
    (∑ m ∈ complFilter δ A x B ℓ r,
      ∑ _p ∈ primeSubFilter δ A x B ℓ r m (fun n => Nat.Coprime n q),
        (k : ℝ) * tauK k m)

private noncomputable def dLog (δ A x : ℝ) (B k : ℕ) (a : ℤ) (q ℓ r : ℕ) : ℝ :=
  (∑ m ∈ complFilter δ A x B ℓ r,
    ∑ p ∈ primeSubFilter δ A x B ℓ r m (fun n => ((q : ℤ) ∣ ((n : ℤ) - a))),
      (k : ℝ) * tauK k m * (Real.log (p : ℝ) / Real.log (subPt δ A B x ℓ r))) -
  (1 / (Nat.totient q : ℝ)) *
    (∑ m ∈ complFilter δ A x B ℓ r,
      ∑ p ∈ primeSubFilter δ A x B ℓ r m (fun n => Nat.Coprime n q),
        (k : ℝ) * tauK k m * (Real.log (p : ℝ) / Real.log (subPt δ A B x ℓ r)))

private noncomputable def dVm (δ A x : ℝ) (B k : ℕ) (a : ℤ) (q ℓ r : ℕ) : ℝ :=
  letI := Classical.propDecidable
  (∑ m ∈ complFilter δ A x B ℓ r,
    ∑ n ∈ (Finset.Ioc ⌊subPt δ A B x ℓ r⌋₊ ⌊subPt δ A B x ℓ (r + 1)⌋₊).filter
      (fun n : ℕ => x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
        ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
      (k : ℝ) * tauK k m *
        (ArithmeticFunction.vonMangoldt n / Real.log (subPt δ A B x ℓ r))) -
  (1 / (Nat.totient q : ℝ)) *
    (∑ m ∈ complFilter δ A x B ℓ r,
      ∑ n ∈ (Finset.Ioc ⌊subPt δ A B x ℓ r⌋₊ ⌊subPt δ A B x ℓ (r + 1)⌋₊).filter
        (fun n : ℕ => x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
          Nat.Coprime (m * n) q),
        (k : ℝ) * tauK k m *
          (ArithmeticFunction.vonMangoldt n / Real.log (subPt δ A B x ℓ r)))

private lemma goodSet_log_approx_bound {k : ℕ} {δ A_good C_err x Q : ℝ} {a : ℤ}
    (hx : 12 ≤ x) (hAgood : 2 ≤ A_good) (hlogx_ge4 : 4 ≤ Real.log x)
    (hjLo_ge_e : Real.exp 1 ≤ jLo δ x)
    (herr : ∑ q ∈ compSet Q a,
      ((∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
          (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), tauK k n) +
       (1 / (Nat.totient q : ℝ)) *
         (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
           (fun n : ℕ => Nat.Coprime n q), tauK k n)) ≤
      C_err * x * (Real.log x) ^ (2 ^ (2 * k) + 4)) :
    let B := 2 ^ (2 * k) + 6
    ∑ q ∈ compSet Q a, ∑ ℓ ∈ Finset.range (numIntervals δ A_good x),
      ∑ r ∈ Finset.range (subCount B x),
        |dPrime δ A_good x B k a q ℓ r - dLog δ A_good x B k a q ℓ r| ≤
      C_err * x / (Real.log x) ^ 2 := by
  intro B
  have hx2 : 2 ≤ x := by linarith
  have hlogx_ge1 : 1 ≤ Real.log x := by linarith
  have hB_ge1 : 1 ≤ B := Nat.le_trans (by norm_num) (Nat.le_add_left 6 _)
  have hper_q : ∀ q ∈ compSet Q a,
      ∑ ℓ ∈ Finset.range (numIntervals δ A_good x), ∑ r ∈ Finset.range (subCount B x),
        |dPrime δ A_good x B k a q ℓ r - dLog δ A_good x B k a q ℓ r| ≤
        (1 / (Real.log x) ^ B) *
          ((∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
              (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), tauK k n) +
           (1 / (Nat.totient q : ℝ)) *
             (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
               (fun n : ℕ => Nat.Coprime n q), tauK k n)) := by
    intro q _
    have hterm_lr : ∀ ℓ ∈ Finset.range (numIntervals δ A_good x),
        ∀ r ∈ Finset.range (subCount B x),
        |dPrime δ A_good x B k a q ℓ r - dLog δ A_good x B k a q ℓ r| ≤
          (1 / (Real.log x) ^ B) *
            ((∑ m ∈ complFilter δ A_good x B ℓ r,
                ∑ _p ∈ primeSubFilter δ A_good x B ℓ r m (fun n => ((q : ℤ) ∣ ((n : ℤ) - a))),
                  (k : ℝ) * tauK k m) +
             (1 / (Nat.totient q : ℝ)) *
               (∑ m ∈ complFilter δ A_good x B ℓ r,
                 ∑ _p ∈ primeSubFilter δ A_good x B ℓ r m (fun n => Nat.Coprime n q),
                   (k : ℝ) * tauK k m)) := by
      intro ℓ _ r _
      have hu_ge_e : Real.exp 1 ≤ subPt δ A_good B x ℓ r := by
        have h0 : jLo δ x ≤ endpt δ A_good x ℓ := by
          rw [← endpt_zero δ A_good x]
          exact (endpt_strictMono hx2).monotone (Nat.zero_le ℓ)
        exact hjLo_ge_e.trans (h0.trans (subPt_ge_endpt hx2 ℓ r))
      have huv_le := subPt_step_le (δ := δ) (A := A_good) (B := B) hx2 (by linarith) hlogx_ge1 ℓ r
      have hdiff_side : ∀ (P : ℕ → Prop),
          |∑ m ∈ complFilter δ A_good x B ℓ r,
              ∑ _p ∈ primeSubFilter δ A_good x B ℓ r m P, (k : ℝ) * tauK k m -
           ∑ m ∈ complFilter δ A_good x B ℓ r,
              ∑ p ∈ primeSubFilter δ A_good x B ℓ r m P,
                (k : ℝ) * tauK k m * (Real.log (p : ℝ) / Real.log (subPt δ A_good B x ℓ r))| ≤
            (1 / (Real.log x) ^ B) *
              ∑ m ∈ complFilter δ A_good x B ℓ r,
                ∑ _p ∈ primeSubFilter δ A_good x B ℓ r m P, (k : ℝ) * tauK k m := by
        intro P
        rw [← Finset.sum_sub_distrib]
        calc
          |∑ m ∈ complFilter δ A_good x B ℓ r, _|
            ≤ ∑ m ∈ complFilter δ A_good x B ℓ r,
                |∑ _p ∈ primeSubFilter δ A_good x B ℓ r m P, (k : ℝ) * tauK k m -
                 ∑ p ∈ primeSubFilter δ A_good x B ℓ r m P,
                   (k : ℝ) * tauK k m * (Real.log (p : ℝ) / Real.log (subPt δ A_good B x ℓ r))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ complFilter δ A_good x B ℓ r,
                ∑ _p ∈ primeSubFilter δ A_good x B ℓ r m P,
                  (1 / (Real.log x) ^ B) * ((k : ℝ) * tauK k m) := by
              refine Finset.sum_le_sum fun m _ => ?_
              rw [← Finset.sum_sub_distrib]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
              have hfac : (k : ℝ) * tauK k m -
                  (k : ℝ) * tauK k m * (Real.log (p : ℝ) / Real.log (subPt δ A_good B x ℓ r)) =
                  ((k : ℝ) * tauK k m) *
                    (1 - Real.log (p : ℝ) / Real.log (subPt δ A_good B x ℓ r)) := by ring
              rw [hfac, abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (tauK_nonneg k m))]
              have hpI := (mem_primeSubFilter.mp hp).1
              have hp_gt : subPt δ A_good B x ℓ r < (p : ℝ) :=
                (Nat.floor_lt (subPt_pos hx2 ℓ r).le).mp (Finset.mem_Ioc.mp hpI).1
              have hp_le : (p : ℝ) ≤ subPt δ A_good B x ℓ (r + 1) :=
                (Nat.le_floor_iff (subPt_pos hx2 ℓ (r + 1)).le).mp (Finset.mem_Ioc.mp hpI).2
              have habs := abs_one_sub_log_div_le hu_ge_e huv_le hp_gt hp_le
              have hkm : 0 ≤ (k : ℝ) * tauK k m := mul_nonneg (Nat.cast_nonneg k) (tauK_nonneg k m)
              nlinarith
          _ = (1 / (Real.log x) ^ B) *
                ∑ m ∈ complFilter δ A_good x B ℓ r,
                  ∑ _p ∈ primeSubFilter δ A_good x B ℓ r m P, (k : ℝ) * tauK k m := by
              simp_rw [← Finset.mul_sum]
      have hrew : dPrime δ A_good x B k a q ℓ r - dLog δ A_good x B k a q ℓ r =
          ((∑ m ∈ complFilter δ A_good x B ℓ r,
              ∑ _p ∈ primeSubFilter δ A_good x B ℓ r m (fun n => ((q : ℤ) ∣ ((n : ℤ) - a))),
                (k : ℝ) * tauK k m) -
           (∑ m ∈ complFilter δ A_good x B ℓ r,
              ∑ p ∈ primeSubFilter δ A_good x B ℓ r m (fun n => ((q : ℤ) ∣ ((n : ℤ) - a))),
                (k : ℝ) * tauK k m * (Real.log (p : ℝ) / Real.log (subPt δ A_good B x ℓ r)))) -
          (1 / (Nat.totient q : ℝ)) *
            ((∑ m ∈ complFilter δ A_good x B ℓ r,
                ∑ _p ∈ primeSubFilter δ A_good x B ℓ r m (fun n => Nat.Coprime n q),
                  (k : ℝ) * tauK k m) -
             (∑ m ∈ complFilter δ A_good x B ℓ r,
                ∑ p ∈ primeSubFilter δ A_good x B ℓ r m (fun n => Nat.Coprime n q),
                  (k : ℝ) * tauK k m * (Real.log (p : ℝ) / Real.log (subPt δ A_good B x ℓ r)))) := by
        unfold dPrime dLog; ring
      rw [hrew]
      have h1 := hdiff_side (fun n => ((q : ℤ) ∣ ((n : ℤ) - a)))
      have h2 := hdiff_side (fun n => Nat.Coprime n q)
      have htot_nn : 0 ≤ 1 / (Nat.totient q : ℝ) := by positivity
      calc
        |_ - (1 / (Nat.totient q : ℝ)) * _|
          ≤ |_| + |(1 / (Nat.totient q : ℝ)) * _| := abs_sub _ _
        _ = |_| + (1 / (Nat.totient q : ℝ)) * |_| := by rw [abs_mul, abs_of_nonneg htot_nn]
        _ ≤ (1 / (Real.log x) ^ B) * _ + (1 / (Nat.totient q : ℝ)) * ((1 / (Real.log x) ^ B) * _) :=
            (add_le_add h1 (mul_le_mul_of_nonneg_left h2 htot_nn))
        _ = _ := by ring
    have hgood_sub : goodSet δ A_good x ⊆ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊ :=
      fun n hn => (mem_goodSet.mp hn).1
    calc
      ∑ ℓ ∈ Finset.range (numIntervals δ A_good x), ∑ r ∈ Finset.range (subCount B x),
          |dPrime δ A_good x B k a q ℓ r - dLog δ A_good x B k a q ℓ r|
        ≤ ∑ ℓ ∈ Finset.range (numIntervals δ A_good x), ∑ r ∈ Finset.range (subCount B x),
            (1 / (Real.log x) ^ B) *
              ((∑ m ∈ complFilter δ A_good x B ℓ r,
                  ∑ _p ∈ primeSubFilter δ A_good x B ℓ r m (fun n => ((q : ℤ) ∣ ((n : ℤ) - a))),
                    (k : ℝ) * tauK k m) +
               (1 / (Nat.totient q : ℝ)) *
                 (∑ m ∈ complFilter δ A_good x B ℓ r,
                   ∑ _p ∈ primeSubFilter δ A_good x B ℓ r m (fun n => Nat.Coprime n q),
                     (k : ℝ) * tauK k m)) :=
          Finset.sum_le_sum fun ℓ hℓ => Finset.sum_le_sum fun r hr => hterm_lr ℓ hℓ r hr
      _ = (1 / (Real.log x) ^ B) *
            ((∑ ℓ ∈ Finset.range (numIntervals δ A_good x), ∑ r ∈ Finset.range (subCount B x),
                ∑ m ∈ complFilter δ A_good x B ℓ r,
                  ∑ _p ∈ primeSubFilter δ A_good x B ℓ r m (fun n => ((q : ℤ) ∣ ((n : ℤ) - a))),
                    (k : ℝ) * tauK k m) +
             (1 / (Nat.totient q : ℝ)) *
               (∑ ℓ ∈ Finset.range (numIntervals δ A_good x), ∑ r ∈ Finset.range (subCount B x),
                 ∑ m ∈ complFilter δ A_good x B ℓ r,
                   ∑ _p ∈ primeSubFilter δ A_good x B ℓ r m (fun n => Nat.Coprime n q),
                     (k : ℝ) * tauK k m)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (1 / (Real.log x) ^ B) *
            ((∑ n ∈ (goodSet δ A_good x).filter
                (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), tauK k n) +
             (1 / (Nat.totient q : ℝ)) *
               (∑ n ∈ (goodSet δ A_good x).filter
                 (fun n : ℕ => Nat.Coprime n q), tauK k n)) := by
          rw [← sum_goodSet_eq_nested hx2 (by linarith) hB_ge1 hlogx_ge4,
            ← sum_goodSet_eq_nested hx2 (by linarith) hB_ge1 hlogx_ge4]
      _ ≤ (1 / (Real.log x) ^ B) *
            ((∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
                (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), tauK k n) +
             (1 / (Nat.totient q : ℝ)) *
               (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
                 (fun n : ℕ => Nat.Coprime n q), tauK k n)) := by
          refine mul_le_mul_of_nonneg_left
            (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by positivity)
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hgood_sub)
              fun _ _ _ => tauK_nonneg k _
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hgood_sub)
              fun _ _ _ => tauK_nonneg k _
  calc
    ∑ q ∈ compSet Q a, ∑ ℓ ∈ Finset.range (numIntervals δ A_good x),
        ∑ r ∈ Finset.range (subCount B x),
          |dPrime δ A_good x B k a q ℓ r - dLog δ A_good x B k a q ℓ r|
      ≤ (1 / (Real.log x) ^ B) *
          ∑ q ∈ compSet Q a,
            ((∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
                (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), tauK k n) +
             (1 / (Nat.totient q : ℝ)) *
               (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
                 (fun n : ℕ => Nat.Coprime n q), tauK k n)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hper_q
    _ ≤ (1 / (Real.log x) ^ B) * (C_err * x * (Real.log x) ^ (2 ^ (2 * k) + 4)) :=
        mul_le_mul_of_nonneg_left herr (by positivity)
    _ = C_err * x / (Real.log x) ^ 2 := by
        have hpow : (Real.log x) ^ B = (Real.log x) ^ (2 ^ (2 * k) + 4) * (Real.log x) ^ 2 := by
          dsimp [B]; rw [← pow_add]
        rw [hpow]
        have hne : (Real.log x) ^ (2 ^ (2 * k) + 4) ≠ 0 := by positivity
        field_simp [hne]

private lemma goodSet_prime_pow_bound {k B : ℕ} {δ A_good C_pp x Q : ℝ} {a : ℤ}
    (hx2 : 2 ≤ x) (hAgood : 2 ≤ A_good) (hB : 1 ≤ B) (hlogx_ge4 : 4 ≤ Real.log x)
    (hjLo_ge_e : Real.exp 1 ≤ jLo δ x)
    (hML_le : endpt δ A_good x (numIntervals δ A_good x) ≤ 4 * x ^ δ)
    (hpp_err : ∑ q ∈ compSet Q a,
      ∑ n ∈ (Finset.Ioc ⌊jLo δ x⌋₊ ⌊4 * x ^ δ⌋₊).filter
          (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime),
        ((∑ m ∈ (Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊).filter
            (fun m : ℕ => ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
            (k : ℝ) * tauK k m) +
         (1 / (Nat.totient q : ℝ)) *
           (∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊,
             (k : ℝ) * tauK k m)) ≤
      C_pp * x / (Real.log x) ^ 2) :
    ∑ q ∈ compSet Q a, ∑ ℓ ∈ Finset.range (numIntervals δ A_good x),
      ∑ r ∈ Finset.range (subCount B x),
        |dLog δ A_good x B k a q ℓ r - dVm δ A_good x B k a q ℓ r| ≤
      2 * C_pp * x / (Real.log x) ^ 2 := by
  classical
  have hper_q : ∀ q ∈ compSet Q a,
      ∑ ℓ ∈ Finset.range (numIntervals δ A_good x), ∑ r ∈ Finset.range (subCount B x),
        |dLog δ A_good x B k a q ℓ r - dVm δ A_good x B k a q ℓ r| ≤
        2 * ∑ n ∈ (Finset.Ioc ⌊jLo δ x⌋₊ ⌊4 * x ^ δ⌋₊).filter
            (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime),
          ((∑ m ∈ (Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊).filter
              (fun m : ℕ => ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
              (k : ℝ) * tauK k m) +
           (1 / (Nat.totient q : ℝ)) *
             (∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊,
               (k : ℝ) * tauK k m)) := by
    intro q _
    let G : ℕ → ℝ := fun n =>
      if IsPrimePow n ∧ ¬ n.Prime then
        (∑ m ∈ (Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊).filter
            (fun m : ℕ => ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
            (k : ℝ) * tauK k m) +
        (1 / (Nat.totient q : ℝ)) *
          (∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊,
            (k : ℝ) * tauK k m)
      else 0
    have hterm_lr : ∀ ℓ ∈ Finset.range (numIntervals δ A_good x),
        ∀ r ∈ Finset.range (subCount B x),
        |dLog δ A_good x B k a q ℓ r - dVm δ A_good x B k a q ℓ r| ≤
          2 * ∑ n ∈ Finset.Ioc ⌊subPt δ A_good B x ℓ r⌋₊ ⌊subPt δ A_good B x ℓ (r + 1)⌋₊, G n := by
      intro ℓ _ r _
      have hu_ge_e : Real.exp 1 ≤ subPt δ A_good B x ℓ r := by
        have h0 : jLo δ x ≤ endpt δ A_good x ℓ := by
          rw [← endpt_zero δ A_good x]
          exact (endpt_strictMono hx2).monotone (Nat.zero_le ℓ)
        exact hjLo_ge_e.trans (h0.trans (subPt_ge_endpt hx2 ℓ r))
      have h1 := diff_prime_log_vs_vm_sum hx2 (by linarith) hB hlogx_ge4 hu_ge_e
        (fun n => ((q : ℤ) ∣ ((n : ℤ) - a))) (k := k)
      have h2 := diff_prime_log_vs_vm_sum hx2 (by linarith) hB hlogx_ge4 hu_ge_e
        (fun n => Nat.Coprime n q) (k := k)
      have hVm_eq : dVm δ A_good x B k a q ℓ r =
          (∑ m ∈ complFilter δ A_good x B ℓ r,
            ∑ n ∈ (Finset.Ioc ⌊subPt δ A_good B x ℓ r⌋₊ ⌊subPt δ A_good B x ℓ (r + 1)⌋₊).filter
              (fun n : ℕ => x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
              (k : ℝ) * tauK k m *
                (ArithmeticFunction.vonMangoldt n / Real.log (subPt δ A_good B x ℓ r))) -
          (1 / (Nat.totient q : ℝ)) *
            (∑ m ∈ complFilter δ A_good x B ℓ r,
              ∑ n ∈ (Finset.Ioc ⌊subPt δ A_good B x ℓ r⌋₊ ⌊subPt δ A_good B x ℓ (r + 1)⌋₊).filter
                (fun n : ℕ => x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                  Nat.Coprime (m * n) q),
                (k : ℝ) * tauK k m *
                  (ArithmeticFunction.vonMangoldt n / Real.log (subPt δ A_good B x ℓ r))) := by
        unfold dVm
        congr 1
        · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr ?_ fun _ _ => rfl
          ext n; simp only [Finset.mem_filter]
        · congr 1
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr ?_ fun _ _ => rfl
          ext n; simp only [Finset.mem_filter]
      have hrew : dLog δ A_good x B k a q ℓ r - dVm δ A_good x B k a q ℓ r =
          ((∑ m ∈ complFilter δ A_good x B ℓ r,
              ∑ p ∈ primeSubFilter δ A_good x B ℓ r m (fun n => ((q : ℤ) ∣ ((n : ℤ) - a))),
                (k : ℝ) * tauK k m * (Real.log (p : ℝ) / Real.log (subPt δ A_good B x ℓ r))) -
           (∑ m ∈ complFilter δ A_good x B ℓ r,
              ∑ n ∈ (Finset.Ioc ⌊subPt δ A_good B x ℓ r⌋₊ ⌊subPt δ A_good B x ℓ (r + 1)⌋₊).filter
                (fun n : ℕ => x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                  ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
                (k : ℝ) * tauK k m *
                  (ArithmeticFunction.vonMangoldt n / Real.log (subPt δ A_good B x ℓ r)))) -
          (1 / (Nat.totient q : ℝ)) *
            ((∑ m ∈ complFilter δ A_good x B ℓ r,
                ∑ p ∈ primeSubFilter δ A_good x B ℓ r m (fun n => Nat.Coprime n q),
                  (k : ℝ) * tauK k m * (Real.log (p : ℝ) / Real.log (subPt δ A_good B x ℓ r))) -
             (∑ m ∈ complFilter δ A_good x B ℓ r,
                ∑ n ∈ (Finset.Ioc ⌊subPt δ A_good B x ℓ r⌋₊ ⌊subPt δ A_good B x ℓ (r + 1)⌋₊).filter
                  (fun n : ℕ => x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                    Nat.Coprime (m * n) q),
                  (k : ℝ) * tauK k m *
                    (ArithmeticFunction.vonMangoldt n / Real.log (subPt δ A_good B x ℓ r)))) := by
        rw [hVm_eq]; unfold dLog; ring
      rw [hrew]
      have htot_nn : 0 ≤ 1 / (Nat.totient q : ℝ) := by positivity
      have hdrop_cop : ∀ n : ℕ,
          ∑ m ∈ (Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊).filter
              (fun m : ℕ => Nat.Coprime (m * n) q), (k : ℝ) * tauK k m ≤
          ∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊, (k : ℝ) * tauK k m :=
        fun n => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => mul_nonneg (Nat.cast_nonneg k) (tauK_nonneg k _)
      set S_pp := (Finset.Ioc ⌊subPt δ A_good B x ℓ r⌋₊ ⌊subPt δ A_good B x ℓ (r + 1)⌋₊).filter
          (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime)
      calc
        |_ - (1 / (Nat.totient q : ℝ)) * _|
          ≤ |_| + |(1 / (Nat.totient q : ℝ)) * _| := abs_sub _ _
        _ = |_| + (1 / (Nat.totient q : ℝ)) * |_| := by rw [abs_mul, abs_of_nonneg htot_nn]
        _ ≤ 2 * (∑ n ∈ S_pp,
              ∑ m ∈ (Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊).filter
                (fun m : ℕ => ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))), (k : ℝ) * tauK k m) +
            (1 / (Nat.totient q : ℝ)) *
              (2 * ∑ n ∈ S_pp,
                ∑ m ∈ (Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊).filter
                  (fun m : ℕ => Nat.Coprime (m * n) q), (k : ℝ) * tauK k m) :=
            (add_le_add h1 (mul_le_mul_of_nonneg_left h2 htot_nn))
        _ ≤ 2 * ∑ n ∈ S_pp,
              ((∑ m ∈ (Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊).filter
                  (fun m : ℕ => ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))), (k : ℝ) * tauK k m) +
               (1 / (Nat.totient q : ℝ)) *
                 (∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊, (k : ℝ) * tauK k m)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
            refine add_le_add le_rfl ?_
            rw [mul_left_comm (1 / (Nat.totient q : ℝ)) 2]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun n _ => hdrop_cop n) htot_nn) (by norm_num)
        _ = 2 * ∑ n ∈ Finset.Ioc ⌊subPt δ A_good B x ℓ r⌋₊ ⌊subPt δ A_good B x ℓ (r + 1)⌋₊, G n := by
            congr 1; dsimp only [G, S_pp]; rw [Finset.sum_filter]
    have hG_nn : ∀ n : ℕ, 0 ≤ G n := by
      intro n; dsimp only [G]
      split_ifs
      · exact add_nonneg
          (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg k) (tauK_nonneg k _))
          (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg k) (tauK_nonneg k _)))
      · exact le_rfl
    have hsub_end : Finset.Ioc ⌊endpt δ A_good x 0⌋₊ ⌊endpt δ A_good x (numIntervals δ A_good x)⌋₊ ⊆
        Finset.Ioc ⌊jLo δ x⌋₊ ⌊4 * x ^ δ⌋₊ := by
      intro n hn
      rw [endpt_zero] at hn
      exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hn).1,
        (Finset.mem_Ioc.mp hn).2.trans (Nat.floor_mono hML_le)⟩
    calc
      ∑ ℓ ∈ Finset.range (numIntervals δ A_good x), ∑ r ∈ Finset.range (subCount B x),
          |dLog δ A_good x B k a q ℓ r - dVm δ A_good x B k a q ℓ r|
        ≤ ∑ ℓ ∈ Finset.range (numIntervals δ A_good x), ∑ r ∈ Finset.range (subCount B x),
            2 * ∑ n ∈ Finset.Ioc ⌊subPt δ A_good B x ℓ r⌋₊ ⌊subPt δ A_good B x ℓ (r + 1)⌋₊, G n :=
          Finset.sum_le_sum fun ℓ hℓ => Finset.sum_le_sum fun r hr => hterm_lr ℓ hℓ r hr
      _ = 2 * ∑ ℓ ∈ Finset.range (numIntervals δ A_good x), ∑ r ∈ Finset.range (subCount B x),
            ∑ n ∈ Finset.Ioc ⌊subPt δ A_good B x ℓ r⌋₊ ⌊subPt δ A_good B x ℓ (r + 1)⌋₊, G n := by
          simp_rw [← Finset.mul_sum]
      _ = 2 * ∑ n ∈ Finset.Ioc ⌊endpt δ A_good x 0⌋₊
            ⌊endpt δ A_good x (numIntervals δ A_good x)⌋₊, G n := by
          rw [sum_Ioc_partition_subPt hx2 G]
      _ ≤ 2 * ∑ n ∈ Finset.Ioc ⌊jLo δ x⌋₊ ⌊4 * x ^ δ⌋₊, G n :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_end fun n _ _ => hG_nn n) (by norm_num)
      _ = 2 * ∑ n ∈ (Finset.Ioc ⌊jLo δ x⌋₊ ⌊4 * x ^ δ⌋₊).filter
            (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime), _ := by
          congr 1; dsimp only [G]; rw [Finset.sum_filter]
  calc
    ∑ q ∈ compSet Q a, ∑ ℓ ∈ Finset.range (numIntervals δ A_good x),
        ∑ r ∈ Finset.range (subCount B x),
          |dLog δ A_good x B k a q ℓ r - dVm δ A_good x B k a q ℓ r|
      ≤ 2 * ∑ q ∈ compSet Q a,
          ∑ n ∈ (Finset.Ioc ⌊jLo δ x⌋₊ ⌊4 * x ^ δ⌋₊).filter
            (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime), _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hper_q
    _ ≤ 2 * (C_pp * x / (Real.log x) ^ 2) := mul_le_mul_of_nonneg_left hpp_err (by norm_num)
    _ = 2 * C_pp * x / (Real.log x) ^ 2 := by ring

private lemma goodSet_vm_comp_bound {k B : ℕ} {ε δ A_good C_cm x Q : ℝ} {a : ℤ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    (hAgood : 2 ≤ A_good) (hB : 1 ≤ B) (hCcm : 0 < C_cm)
    (hx3072 : 3072 ≤ x) (hlogx_ge4 : 4 ≤ Real.log x)
    (hQ1 : 1 ≤ Q) (hQ_le : Q ≤ x ^ (((17 : ℝ) / 33) - ε))
    (ha1 : 1 ≤ a.natAbs) (ha_le : (a.natAbs : ℝ) ≤ x / 12)
    (h8_le : 8 * x ^ δ ≤ x ^ (((11 : ℝ) / 12) * ε - δ))
    (hjLo_ge_e : Real.exp 1 ≤ jLo δ x)
    (hML_le : endpt δ A_good x (numIntervals δ A_good x) ≤ 4 * x ^ δ)
    (hcm : CompVmBound k δ (A_good + (B : ℝ) + 5) C_cm) :
    ∑ q ∈ compSet Q a, ∑ ℓ ∈ Finset.range (numIntervals δ A_good x),
      ∑ r ∈ Finset.range (subCount B x), |dVm δ A_good x B k a q ℓ r| ≤
      72 * (k : ℝ) * C_cm * x / (Real.log x) ^ 2 := by
  have hx2 : 2 ≤ x := by linarith
  have hlogx_ge1 : 1 ≤ Real.log x := by linarith
  set L₀ : ℕ := numIntervals δ A_good x
  set R : ℕ := subCount B x
  set A_cm : ℝ := A_good + (B : ℝ) + 5
  have hper_lr : ∀ ℓ ∈ Finset.range L₀, ∀ r ∈ Finset.range R,
      ∑ q ∈ compSet Q a, |dVm δ A_good x B k a q ℓ r| ≤
        6 * (k : ℝ) * C_cm * x / (Real.log x) ^ A_cm := by
    intro ℓ hℓ r hr
    classical
    set u : ℝ := subPt δ A_good B x ℓ r
    set v : ℝ := subPt δ A_good B x ℓ (r + 1)
    have hu_lo : jLo δ x ≤ u := by
      rw [← endpt_zero δ A_good x]
      exact ((endpt_strictMono hx2).monotone (Nat.zero_le ℓ)).trans (subPt_ge_endpt hx2 ℓ r)
    have huv : u < v := subPt_strictMono hx2 ℓ (Nat.lt_succ_self r)
    have hvu : v ≤ (5 / 4) * u := subPt_step_le_five_fourths hx2 (by linarith) hB hlogx_ge4 ℓ r
    have hv_hi : v ≤ 4 * x ^ δ := by
      have h1 : v ≤ endpt δ A_good x (ℓ + 1) :=
        subPt_le_endpt_succ hx2 (by have := Finset.mem_range.mp hr; omega)
      have h2 : endpt δ A_good x (ℓ + 1) ≤ endpt δ A_good x L₀ :=
        (endpt_strictMono hx2).monotone (by have := Finset.mem_range.mp hℓ; omega)
      exact (h1.trans h2).trans hML_le
    have hlogu_ge1 : 1 ≤ Real.log u := by
      have h := Real.log_le_log (Real.exp_pos 1) (hjLo_ge_e.trans hu_lo)
      rwa [Real.log_exp] at h
    have hcompl_eq : complFilter δ A_good x B ℓ r =
        (Finset.Ioc ⌊x / v⌋₊ ⌊4 * (x / v)⌋₊).filter (isComplFactor δ A_good x ℓ) := by
      ext m; rw [mem_complFilter, Finset.mem_filter]
    have h6 := short_interval_vm_bound (P_m := isComplFactor δ A_good x ℓ)
      (fun _ hm => hm.1) hδ0 hδ1 hx3072 hQ1 hQ_le ha1 ha_le
      h8_le hu_lo huv hvu hv_hi hcm
    have hscale : ∀ q ∈ compSet Q a,
        |dVm δ A_good x B k a q ℓ r| ≤ (k : ℝ) *
          |(∑ m ∈ (Finset.Ioc ⌊x / v⌋₊ ⌊4 * (x / v)⌋₊).filter (isComplFactor δ A_good x ℓ),
              ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter
                (fun n : ℕ => x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                  ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
                tauK k m * ArithmeticFunction.vonMangoldt n) -
           (1 / (Nat.totient q : ℝ)) *
             (∑ m ∈ (Finset.Ioc ⌊x / v⌋₊ ⌊4 * (x / v)⌋₊).filter (isComplFactor δ A_good x ℓ),
               ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter
                 (fun n : ℕ => x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                   Nat.Coprime (m * n) q),
                 tauK k m * ArithmeticFunction.vonMangoldt n)| := by
      intro q _
      have hfac : dVm δ A_good x B k a q ℓ r = ((k : ℝ) / Real.log u) *
          ((∑ m ∈ (Finset.Ioc ⌊x / v⌋₊ ⌊4 * (x / v)⌋₊).filter (isComplFactor δ A_good x ℓ),
              ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter
                (fun n : ℕ => x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                  ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
                tauK k m * ArithmeticFunction.vonMangoldt n) -
           (1 / (Nat.totient q : ℝ)) *
             (∑ m ∈ (Finset.Ioc ⌊x / v⌋₊ ⌊4 * (x / v)⌋₊).filter (isComplFactor δ A_good x ℓ),
               ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter
                 (fun n : ℕ => x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                   Nat.Coprime (m * n) q),
                 tauK k m * ArithmeticFunction.vonMangoldt n)) := by
        unfold dVm
        rw [mul_sub, mul_left_comm ((k : ℝ) / Real.log u) (1 / (Nat.totient q : ℝ))]
        congr 1
        · rw [hcompl_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr ?_ fun n _ => by ring
          ext n; simp only [Finset.mem_filter]; rfl
        · congr 1
          rw [hcompl_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr ?_ fun n _ => by ring
          ext n; simp only [Finset.mem_filter]; rfl
      rw [hfac, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg k) (by linarith))]
      have hkdiv : (k : ℝ) / Real.log u ≤ (k : ℝ) := div_le_self (Nat.cast_nonneg k) hlogu_ge1
      exact mul_le_mul_of_nonneg_right hkdiv (abs_nonneg _)
    calc
      ∑ q ∈ compSet Q a, |dVm δ A_good x B k a q ℓ r|
        ≤ (k : ℝ) * ∑ q ∈ compSet Q a, _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hscale
      _ ≤ (k : ℝ) * (6 * C_cm * x / (Real.log x) ^ A_cm) :=
          mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg k)
      _ = 6 * (k : ℝ) * C_cm * x / (Real.log x) ^ A_cm := by ring
  have hL_le : (L₀ : ℝ) ≤ 4 * (Real.log x) ^ (A_good + 1) :=
    numIntervals_le hx2 (by linarith) (by linarith) hlogx_ge1
  have hR_le : (R : ℝ) ≤ 3 * (Real.log x) ^ B := subCount_le hlogx_ge1
  have hLR_le : (L₀ : ℝ) * (R : ℝ) ≤ 12 * (Real.log x) ^ (A_good + (B : ℝ) + 1) := by
    have h1 := mul_le_mul hL_le hR_le (Nat.cast_nonneg R) (by positivity)
    have h2 : (4 * (Real.log x) ^ (A_good + 1)) * (3 * (Real.log x) ^ B) =
        12 * (Real.log x) ^ (A_good + (B : ℝ) + 1) := by
      rw [← Real.rpow_natCast (Real.log x) B]
      have hadd : (Real.log x) ^ (A_good + 1) * (Real.log x) ^ (B : ℝ) =
          (Real.log x) ^ (A_good + (B : ℝ) + 1) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; ring
      linarith
    linarith
  have hswap :
      ∑ q ∈ compSet Q a, ∑ ℓ ∈ Finset.range L₀, ∑ r ∈ Finset.range R,
        |dVm δ A_good x B k a q ℓ r| =
      ∑ ℓ ∈ Finset.range L₀, ∑ r ∈ Finset.range R, ∑ q ∈ compSet Q a,
        |dVm δ A_good x B k a q ℓ r| := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_comm
  rw [hswap]
  calc
    ∑ ℓ ∈ Finset.range L₀, ∑ r ∈ Finset.range R, ∑ q ∈ compSet Q a, |dVm δ A_good x B k a q ℓ r|
      ≤ ∑ _ℓ ∈ Finset.range L₀, ∑ _r ∈ Finset.range R,
          (6 * (k : ℝ) * C_cm * x / (Real.log x) ^ A_cm) :=
        Finset.sum_le_sum fun ℓ hℓ => Finset.sum_le_sum fun r hr => hper_lr ℓ hℓ r hr
    _ = ((L₀ : ℝ) * (R : ℝ)) * (6 * (k : ℝ) * C_cm * x / (Real.log x) ^ A_cm) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ (12 * (Real.log x) ^ (A_good + (B : ℝ) + 1)) *
          (6 * (k : ℝ) * C_cm * x / (Real.log x) ^ A_cm) :=
        mul_le_mul_of_nonneg_right hLR_le (by positivity)
    _ = 72 * (k : ℝ) * C_cm * x / (Real.log x) ^ 4 := by
        have hpow : (Real.log x) ^ A_cm =
            (Real.log x) ^ (A_good + (B : ℝ) + 1) * (Real.log x) ^ 4 := by
          dsimp [A_cm]
          rw [← Real.rpow_natCast (Real.log x) 4, ← Real.rpow_add (by linarith)]
          congr 1; norm_num; ring
        rw [hpow]
        have hne : (Real.log x) ^ (A_good + (B : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne]
        ring
    _ ≤ 72 * (k : ℝ) * C_cm * x / (Real.log x) ^ 2 := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact pow_le_pow_right₀ hlogx_ge1 (by norm_num)

private lemma goodSet_discrepancy_large_x
    (hComp : CompModuliProp)
    {k : ℕ} {ε δ A_good : ℝ}
    (hk : 1 ≤ k) (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hδ_def : δ = ε / (24 * (k : ℝ)))
    (hAgood : 2 ≤ A_good) :
    ∃ (C_good X_big : ℝ), 0 < C_good ∧ 3072 ≤ X_big ∧
      ∀ (x Q : ℝ) (a : ℤ),
        X_big ≤ x → 1 ≤ Q → Q ≤ x ^ (((17 : ℝ) / 33) - ε) →
        1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
        ∑ q ∈ compSet Q a,
          |(∑ n ∈ (goodSet δ A_good x).filter
              (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), tauK k n) -
           (1 / (Nat.totient q : ℝ)) *
             (∑ n ∈ (goodSet δ A_good x).filter
               (fun n : ℕ => Nat.Coprime n q), tauK k n)| ≤
          C_good * x / (Real.log x) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hδ0 : 0 < δ := by rw [hδ_def]; positivity
  have hδ_le_eps : δ ≤ ε / 24 := by
    rw [hδ_def]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : 24 ≤ 24 * (k : ℝ) := by linarith
    exact div_le_div_of_nonneg_left hε0.le (by norm_num) this
  have hδ1 : δ < 1 / 10 := by linarith
  set B : ℕ := 2 ^ (2 * k) + 6
  set A_cm : ℝ := A_good + (B : ℝ) + 5
  obtain ⟨C_cm, hCcm, hcm_full⟩ := hComp k δ A_cm hk hδ0 hδ1 (by positivity)
  obtain ⟨C_err, hCerr, herr⟩ := sum_compSet_tauK_ap_and_coprime_le k
  obtain ⟨C_pp, hCpp, hpp_err⟩ := prime_pow_error_bound k δ hk hδ0 hδ1
  set X_big : ℝ := max 3072 (max (Real.exp ((1 / δ) ^ 2)) (Real.exp (4 / ε)))
  set C_good : ℝ := C_err + 2 * C_pp + 72 * (k : ℝ) * C_cm
  refine ⟨C_good, X_big, by positivity, le_max_left _ _, fun x Q a hx hQ1 hQ_le ha1 ha_le => ?_⟩
  have hx3072 : 3072 ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := by linarith
  have hB_ge1 : 1 ≤ B := Nat.le_trans (by norm_num) (Nat.le_add_left 6 _)
  have hlogx_ge4 : 4 ≤ Real.log x := by
    have he4 : Real.exp 4 ≤ x := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      have hpow : (Real.exp 1) ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
      linarith [show (3 : ℝ) ^ 4 = 81 by norm_num]
    have h := Real.log_le_log (Real.exp_pos 4) he4
    rwa [Real.log_exp] at h
  have hlogx_ge1 : 1 ≤ Real.log x := by linarith
  have hdom : (Real.log x) ^ δ ≤ δ * Real.log x := by
    have hge : Real.exp ((1 / δ) ^ 2) ≤ x :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    have hlog_ge : (1 / δ) ^ 2 ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos _) hge
      rwa [Real.log_exp] at h
    have h1δ_ge1 : 1 ≤ 1 / δ := (one_le_div hδ0).mpr (by linarith)
    have h1mδ : 1 / 2 ≤ 1 - δ := by linarith
    have hpow : 1 / δ ≤ (Real.log x) ^ (1 - δ) := by
      calc
        1 / δ = ((1 / δ) ^ 2) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast (1 / δ) 2, ← Real.rpow_mul (by positivity)]
            norm_num
        _ ≤ ((1 / δ) ^ 2) ^ (1 - δ) :=
            Real.rpow_le_rpow_of_exponent_le (by nlinarith) h1mδ
        _ ≤ (Real.log x) ^ (1 - δ) := Real.rpow_le_rpow (by positivity) hlog_ge (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hpow
      (mul_pos hδ0 (Real.rpow_pos_of_pos (by linarith : 0 < Real.log x) δ)).le
    have hlhs : 1 / δ * (δ * (Real.log x) ^ δ) = (Real.log x) ^ δ := by
      field_simp [hδ0.ne']
    have hrhs : (Real.log x) ^ (1 - δ) * (δ * (Real.log x) ^ δ) = δ * Real.log x := by
      calc
        (Real.log x) ^ (1 - δ) * (δ * (Real.log x) ^ δ)
          = δ * ((Real.log x) ^ (1 - δ) * (Real.log x) ^ δ) := by ring
        _ = δ * Real.log x := by
            rw [← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one]
    linarith
  have h8_le : 8 * x ^ δ ≤ x ^ (((11 : ℝ) / 12) * ε - δ) := by
    have hge : Real.exp (4 / ε) ≤ x :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hx
    have hlog_ge : 4 / ε ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos _) hge
      rwa [Real.log_exp] at h
    have hexp_ge : 3 ≤ (((11 : ℝ) / 12) * ε - 2 * δ) * Real.log x := by
      have h56 : (5 / 6) * ε ≤ ((11 : ℝ) / 12) * ε - 2 * δ := by linarith
      have hmul : (5 / 6) * ε * (4 / ε) ≤ (((11 : ℝ) / 12) * ε - 2 * δ) * Real.log x :=
        mul_le_mul h56 hlog_ge (by positivity) (by linarith)
      have hsimp : (5 / 6) * ε * (4 / ε) = 10 / 3 := by field_simp [hε0.ne']; ring
      linarith
    have h8 : (8 : ℝ) ≤ x ^ (((11 : ℝ) / 12) * ε - 2 * δ) := by
      rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < x), mul_comm]
      calc
        (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp ((((11 : ℝ) / 12) * ε - 2 * δ) * Real.log x) := Real.exp_le_exp.mpr hexp_ge
    have hmul := mul_le_mul_of_nonneg_right h8 (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < x) δ).le
    rw [← Real.rpow_add (by linarith)] at hmul
    have hexp : ((11 : ℝ) / 12) * ε - 2 * δ + δ = ((11 : ℝ) / 12) * ε - δ := by ring
    rwa [hexp] at hmul
  have hjLo_ge_e : Real.exp 1 ≤ jLo δ x := by
    unfold jLo
    refine Real.exp_le_exp.mpr ?_
    calc
      (1 : ℝ) = (Real.log x) ^ (0 : ℝ) := by simp
      _ ≤ (Real.log x) ^ δ := Real.rpow_le_rpow_of_exponent_le hlogx_ge1 hδ0.le
  have hML_le : endpt δ A_good x (numIntervals δ A_good x) ≤ 4 * x ^ δ :=
    endpt_numIntervals_le hx2 (by linarith) hlogx_ge1 hdom
  have hcm_spec : CompVmBound k δ (A_good + (B : ℝ) + 5) C_cm :=
    fun M N x' Q' a' α h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      (hcm_full M N x' Q' a' α h1 h2 h3 h4 h5 h6 h7 (Or.inl h8) h9).1
  have hsum_err1 := goodSet_log_approx_bound (k := k) (δ := δ) (by linarith) hAgood hlogx_ge4
    hjLo_ge_e (herr x Q a (by linarith) hQ1 ha1 ha_le)
  have hsum_err2 := goodSet_prime_pow_bound (k := k) (B := B) hx2 hAgood hB_ge1 hlogx_ge4
    hjLo_ge_e hML_le (hpp_err x Q a hx3072 hQ1 ha1 ha_le)
  have hsum_vm := goodSet_vm_comp_bound (k := k) (B := B) hδ0 hδ1 hAgood
    hB_ge1 hCcm hx3072 hlogx_ge4 hQ1 hQ_le ha1 ha_le h8_le hjLo_ge_e hML_le hcm_spec
  set L₀ : ℕ := numIntervals δ A_good x
  set R : ℕ := subCount B x
  have htri : ∀ q ∈ compSet Q a,
      |(∑ n ∈ (goodSet δ A_good x).filter
          (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), tauK k n) -
       (1 / (Nat.totient q : ℝ)) *
         (∑ n ∈ (goodSet δ A_good x).filter
           (fun n : ℕ => Nat.Coprime n q), tauK k n)| ≤
      (∑ ℓ ∈ Finset.range L₀, ∑ r ∈ Finset.range R,
        |dPrime δ A_good x B k a q ℓ r - dLog δ A_good x B k a q ℓ r|) +
      (∑ ℓ ∈ Finset.range L₀, ∑ r ∈ Finset.range R,
        |dLog δ A_good x B k a q ℓ r - dVm δ A_good x B k a q ℓ r|) +
      (∑ ℓ ∈ Finset.range L₀, ∑ r ∈ Finset.range R, |dVm δ A_good x B k a q ℓ r|) := by
    intro q _
    have hrew :
        (∑ n ∈ (goodSet δ A_good x).filter
            (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), tauK k n) -
         (1 / (Nat.totient q : ℝ)) *
           (∑ n ∈ (goodSet δ A_good x).filter
             (fun n : ℕ => Nat.Coprime n q), tauK k n) =
        ∑ ℓ ∈ Finset.range L₀, ∑ r ∈ Finset.range R, dPrime δ A_good x B k a q ℓ r := by
      rw [sum_goodSet_eq_nested hx2 (by linarith) hB_ge1 hlogx_ge4,
        sum_goodSet_eq_nested hx2 (by linarith) hB_ge1 hlogx_ge4]
      unfold dPrime
      dsimp only [L₀, R]
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hrew]
    have hpt : ∀ ℓ r : ℕ, |dPrime δ A_good x B k a q ℓ r| ≤
        |dPrime δ A_good x B k a q ℓ r - dLog δ A_good x B k a q ℓ r| +
        |dLog δ A_good x B k a q ℓ r - dVm δ A_good x B k a q ℓ r| +
        |dVm δ A_good x B k a q ℓ r| := by
      intro ℓ r
      set dp := dPrime δ A_good x B k a q ℓ r
      set dl := dLog δ A_good x B k a q ℓ r
      set dv := dVm δ A_good x B k a q ℓ r
      have heq : dp = (dp - dl) + (dl - dv) + dv := by ring
      calc
        |dp| = |(dp - dl) + (dl - dv) + dv| := by rw [← heq]
        _ ≤ |(dp - dl) + (dl - dv)| + |dv| := abs_add_le _ _
        _ ≤ |dp - dl| + |dl - dv| + |dv| := add_le_add (abs_add_le _ _) le_rfl
    calc
      |∑ ℓ ∈ Finset.range L₀, ∑ r ∈ Finset.range R, dPrime δ A_good x B k a q ℓ r|
        ≤ ∑ ℓ ∈ Finset.range L₀, |∑ r ∈ Finset.range R, dPrime δ A_good x B k a q ℓ r| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ℓ ∈ Finset.range L₀, ∑ r ∈ Finset.range R, |dPrime δ A_good x B k a q ℓ r| :=
          Finset.sum_le_sum fun ℓ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ℓ ∈ Finset.range L₀, ∑ r ∈ Finset.range R,
            (|dPrime δ A_good x B k a q ℓ r - dLog δ A_good x B k a q ℓ r| +
             |dLog δ A_good x B k a q ℓ r - dVm δ A_good x B k a q ℓ r| +
             |dVm δ A_good x B k a q ℓ r|) :=
          Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun r _ => hpt ℓ r
      _ = _ := by simp only [Finset.sum_add_distrib]
  calc
    ∑ q ∈ compSet Q a, _
      ≤ (∑ q ∈ compSet Q a, ∑ ℓ ∈ Finset.range L₀, ∑ r ∈ Finset.range R,
          |dPrime δ A_good x B k a q ℓ r - dLog δ A_good x B k a q ℓ r|) +
        (∑ q ∈ compSet Q a, ∑ ℓ ∈ Finset.range L₀, ∑ r ∈ Finset.range R,
          |dLog δ A_good x B k a q ℓ r - dVm δ A_good x B k a q ℓ r|) +
        (∑ q ∈ compSet Q a, ∑ ℓ ∈ Finset.range L₀, ∑ r ∈ Finset.range R,
          |dVm δ A_good x B k a q ℓ r|) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum htri
    _ ≤ C_err * x / (Real.log x) ^ 2 + 2 * C_pp * x / (Real.log x) ^ 2 +
        72 * (k : ℝ) * C_cm * x / (Real.log x) ^ 2 :=
        (add_le_add (add_le_add hsum_err1 hsum_err2) hsum_vm)
    _ = C_good * x / (Real.log x) ^ 2 := by dsimp [C_good]; ring

/-! ### Trivial Small-`x` Bound -/

private lemma small_x_discrepancy_bound (k : ℕ) {ε X_lim : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 10) (hX : 12 ≤ X_lim) :
    ∃ C_small : ℝ, 0 < C_small ∧
      ∀ (x Q : ℝ) (a : ℤ),
        12 ≤ x → x ≤ X_lim → 1 ≤ Q → Q ≤ x ^ (((17 : ℝ) / 33) - ε) →
        ∑ q ∈ compSet Q a,
          |(∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
              (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), tauK k n) -
           (1 / (Nat.totient q : ℝ)) *
             (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
               (fun n : ℕ => Nat.Coprime n q), tauK k n)| ≤
          C_small * x / (Real.log x) ^ (1 - ε) := by
  have hlogX_pos : 0 < Real.log X_lim := Real.log_pos (by linarith)
  set C_small : ℝ := (8 * X_lim ^ 2 * (2 * X_lim) ^ k) * (Real.log X_lim) ^ (1 - ε) / 12
  refine ⟨C_small, by positivity, fun x Q a hx hxX hQ1 hQ_le => ?_⟩
  have hQ_le_x : Q ≤ x := by
    calc
      Q ≤ x ^ (((17 : ℝ) / 33) - ε) := hQ_le
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x := Real.rpow_one x
  have hcomp_card : ((compSet Q a).card : ℝ) ≤ 2 * X_lim := by
    have hsub : compSet Q a ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := by
      intro q hq
      obtain ⟨hqI, hq1, _⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_Icc.mpr ⟨hq1, (Finset.mem_Icc.mp hqI).2⟩
    have hc : (compSet Q a).card ≤ ⌊2 * Q⌋₊ := by
      calc
        (compSet Q a).card ≤ (Finset.Icc 1 ⌊2 * Q⌋₊).card := Finset.card_le_card hsub
        _ = ⌊2 * Q⌋₊ := by simp
    have hcR : ((compSet Q a).card : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by exact_mod_cast hc
    exact hcR.trans ((Nat.floor_le (by linarith)).trans (by linarith))
  have hIoc_card : ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).card : ℝ) ≤ 2 * X_lim := by
    have hc : (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).card ≤ ⌊2 * x⌋₊ := by
      rw [Nat.card_Ioc]; omega
    have hcR : ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).card : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast hc
    exact hcR.trans ((Nat.floor_le (by linarith)).trans (by linarith))
  have hsum_Ioc : ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, tauK k n ≤ (2 * X_lim) * (2 * X_lim) ^ k := by
    calc
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, tauK k n
        ≤ ∑ _n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, (2 * X_lim) ^ k := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn_le : (n : ℝ) ≤ 2 * X_lim :=
            ((Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hn).2).trans (by linarith)
          exact (tauK_le_pow k n).trans (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le k)
      _ = ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).card : ℝ) * (2 * X_lim) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * X_lim) * (2 * X_lim) ^ k :=
          mul_le_mul_of_nonneg_right hIoc_card (by positivity)
  have hterm_q : ∀ q ∈ compSet Q a,
      |(∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
          (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), tauK k n) -
       (1 / (Nat.totient q : ℝ)) *
         (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
           (fun n : ℕ => Nat.Coprime n q), tauK k n)| ≤
        2 * ((2 * X_lim) * (2 * X_lim) ^ k) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_filter.mp hq).2.1
    have htot_ge1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have htot_le1 : 1 / (Nat.totient q : ℝ) ≤ 1 := div_le_one_of_le₀ htot_ge1 (by linarith)
    have h1_nn : 0 ≤ ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
        (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), tauK k n :=
      Finset.sum_nonneg fun _ _ => tauK_nonneg k _
    have h2_nn : 0 ≤ ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
        (fun n : ℕ => Nat.Coprime n q), tauK k n :=
      Finset.sum_nonneg fun _ _ => tauK_nonneg k _
    have h1_le : ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
        (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), tauK k n ≤ (2 * X_lim) * (2 * X_lim) ^ k :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => tauK_nonneg k _).trans hsum_Ioc
    have h2_le : ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
        (fun n : ℕ => Nat.Coprime n q), tauK k n ≤ (2 * X_lim) * (2 * X_lim) ^ k :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => tauK_nonneg k _).trans hsum_Ioc
    calc
      |_ - (1 / (Nat.totient q : ℝ)) * _|
        ≤ |_| + |(1 / (Nat.totient q : ℝ)) * _| := abs_sub _ _
      _ = _ + (1 / (Nat.totient q : ℝ)) * _ := by
          rw [abs_of_nonneg h1_nn, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg h2_nn]
      _ ≤ (2 * X_lim) * (2 * X_lim) ^ k + 1 * ((2 * X_lim) * (2 * X_lim) ^ k) :=
          (add_le_add h1_le (mul_le_mul htot_le1 h2_le h2_nn zero_le_one))
      _ = 2 * ((2 * X_lim) * (2 * X_lim) ^ k) := by ring
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_le : (Real.log x) ^ (1 - ε) ≤ (Real.log X_lim) ^ (1 - ε) :=
    Real.rpow_le_rpow hlog_pos.le (Real.log_le_log (by linarith) hxX) (by linarith)
  calc
    ∑ q ∈ compSet Q a, _
      ≤ ∑ _q ∈ compSet Q a, (2 * ((2 * X_lim) * (2 * X_lim) ^ k)) := Finset.sum_le_sum hterm_q
    _ = ((compSet Q a).card : ℝ) * (2 * ((2 * X_lim) * (2 * X_lim) ^ k)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * X_lim) * (2 * ((2 * X_lim) * (2 * X_lim) ^ k)) :=
        mul_le_mul_of_nonneg_right hcomp_card (by positivity)
    _ = 8 * X_lim ^ 2 * (2 * X_lim) ^ k := by ring
    _ = C_small * 12 / (Real.log X_lim) ^ (1 - ε) := by
        dsimp [C_small]
        have hne : (Real.log X_lim) ^ (1 - ε) ≠ 0 := by positivity
        field_simp [hne]
    _ ≤ C_small * x / (Real.log x) ^ (1 - ε) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hx (by positivity))
          (Real.rpow_pos_of_pos hlog_pos (1 - ε)) hlog_le

/-! ### Main Theorem -/

theorem divisor_ap_17over33_of_parts
    (hComp : CompModuliProp)
    (hTriv : TrivialSBoundProp) :
    ∀ (k : ℕ) (ε : ℝ), 1 ≤ k → 0 < ε → ε < (1 : ℝ) / 10 →
      ∃ C_div : ℝ, 0 < C_div ∧
        ∀ (x Q : ℝ) (a : ℤ),
          12 ≤ x → 1 ≤ Q → Q ≤ (x ^ (((17 : ℝ) / 33) - ε)) →
          1 ≤ Int.natAbs a → (Int.natAbs a : ℝ) ≤ x / 12 →
          ∑ q ∈ compSet Q a,
            |(∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
                (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), tauK k n) -
             (1 / (Nat.totient q : ℝ)) *
               (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
                 (fun n : ℕ => Nat.Coprime n q), tauK k n)| ≤
            C_div * x / ((Real.log x) ^ (1 - ε)) := by
  intro k ε hk hε0 hε1
  set δ : ℝ := ε / (24 * (k : ℝ)) with hδ_def
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hδ0 : 0 < δ := by rw [hδ_def]; positivity
  have hδ_lt : δ < 1 / (20 * (k : ℝ)) := by
    rw [hδ_def]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨A_good, C_triv, X₀, hAgood, hCtriv, hX₀, htriv_bound⟩ := hTriv k δ hk hδ0 hδ_lt
  obtain ⟨C_good, X_big, hCgood, hXbig, hgood_bound⟩ :=
    goodSet_discrepancy_large_x hComp hk hε0 hε1 hδ_def hAgood
  set X_lim : ℝ := max X₀ X_big
  obtain ⟨C_small, hCsmall, hsmall_bound⟩ :=
    small_x_discrepancy_bound k hε0 hε1 (hX₀.trans (le_max_left X₀ X_big))
  refine ⟨max (C_good + C_triv) C_small, by positivity, fun x Q a hx hQ1 hQ_le ha1 ha_le => ?_⟩
  by_cases hbig : X_lim ≤ x
  · have hx₀ : X₀ ≤ x := (le_max_left X₀ X_big).trans hbig
    have hx_big : X_big ≤ x := (le_max_right X₀ X_big).trans hbig
    have hQ_1733 : Q ≤ x ^ ((17 : ℝ) / 33) :=
      hQ_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hlogx_ge1 : 1 ≤ Real.log x := by
      have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
      have h1 := Real.log_le_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at h1
    have hlogx_pos : 0 < Real.log x := by linarith
    -- Split each q-term into goodSet + non-goodSet
    have hsplit_q : ∀ q ∈ compSet Q a,
        |(∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
            (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), tauK k n) -
         (1 / (Nat.totient q : ℝ)) *
           (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
             (fun n : ℕ => Nat.Coprime n q), tauK k n)| ≤
        |(∑ n ∈ (goodSet δ A_good x).filter
            (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), tauK k n) -
         (1 / (Nat.totient q : ℝ)) *
           (∑ n ∈ (goodSet δ A_good x).filter
             (fun n : ℕ => Nat.Coprime n q), tauK k n)| +
        ((∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
            (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ n ∉ goodSet δ A_good x), tauK k n) +
         (1 / (Nat.totient q : ℝ)) *
           (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
             (fun n : ℕ => Nat.Coprime n q ∧ n ∉ goodSet δ A_good x), tauK k n)) := by
      intro q _
      have hsplit_sum : ∀ (P : ℕ → Prop) [DecidablePred P],
          ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter P, tauK k n =
            (∑ n ∈ (goodSet δ A_good x).filter P, tauK k n) +
            (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n => P n ∧ n ∉ goodSet δ A_good x),
              tauK k n) := by
        intro P _
        have hun : (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter P =
            (goodSet δ A_good x).filter P ∪
            (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n => P n ∧ n ∉ goodSet δ A_good x) := by
          ext n
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hnI, hP⟩
            by_cases hg : n ∈ goodSet δ A_good x
            · exact Or.inl ⟨hg, hP⟩
            · exact Or.inr ⟨hnI, hP, hg⟩
          · rintro (⟨hg, hP⟩ | ⟨hnI, hP, _⟩)
            · exact ⟨(mem_goodSet.mp hg).1, hP⟩
            · exact ⟨hnI, hP⟩
        have hdisj : Disjoint ((goodSet δ A_good x).filter P)
            ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n => P n ∧ n ∉ goodSet δ A_good x)) := by
          refine Finset.disjoint_left.mpr fun n h1 h2 => ?_
          exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).1
        rw [hun, Finset.sum_union hdisj]
      rw [hsplit_sum (fun n => ((q : ℤ) ∣ ((n : ℤ) - a))),
        hsplit_sum (fun n => Nat.Coprime n q)]
      set g1 := ∑ n ∈ (goodSet δ A_good x).filter
          (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), tauK k n
      set b1 := ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
          (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ n ∉ goodSet δ A_good x), tauK k n
      set g2 := ∑ n ∈ (goodSet δ A_good x).filter
          (fun n : ℕ => Nat.Coprime n q), tauK k n
      set b2 := ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
          (fun n : ℕ => Nat.Coprime n q ∧ n ∉ goodSet δ A_good x), tauK k n
      set c := 1 / (Nat.totient q : ℝ)
      have hb1 : 0 ≤ b1 := Finset.sum_nonneg fun _ _ => tauK_nonneg k _
      have hb2 : 0 ≤ b2 := Finset.sum_nonneg fun _ _ => tauK_nonneg k _
      have hc : 0 ≤ c := by positivity
      have hrew : (g1 + b1) - c * (g2 + b2) = (g1 - c * g2) + (b1 - c * b2) := by ring
      rw [hrew]
      calc
        |(g1 - c * g2) + (b1 - c * b2)|
          ≤ |g1 - c * g2| + |b1 - c * b2| := abs_add_le _ _
        _ ≤ |g1 - c * g2| + (|b1| + |c * b2|) := add_le_add le_rfl (abs_sub _ _)
        _ = |g1 - c * g2| + (b1 + c * b2) := by
            rw [abs_of_nonneg hb1, abs_of_nonneg (mul_nonneg hc hb2)]
    have hgood_final :
        ∑ q ∈ compSet Q a,
          |(∑ n ∈ (goodSet δ A_good x).filter
              (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), tauK k n) -
           (1 / (Nat.totient q : ℝ)) *
             (∑ n ∈ (goodSet δ A_good x).filter
               (fun n : ℕ => Nat.Coprime n q), tauK k n)| ≤
          C_good * x / (Real.log x) ^ (1 - ε) := by
      refine (hgood_bound x Q a hx_big hQ1 hQ_le ha1 ha_le).trans ?_
      refine div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogx_pos (1 - ε)) ?_
      rw [← Real.rpow_natCast (Real.log x) 2]
      exact Real.rpow_le_rpow_of_exponent_le hlogx_ge1 (by norm_num; linarith)
    have htriv_final :
        ∑ q ∈ compSet Q a,
          ((∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
              (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ n ∉ goodSet δ A_good x), tauK k n) +
           (1 / (Nat.totient q : ℝ)) *
             (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
               (fun n : ℕ => Nat.Coprime n q ∧ n ∉ goodSet δ A_good x), tauK k n)) ≤
          C_triv * x / (Real.log x) ^ (1 - ε) := by
      refine (htriv_bound x Q a hx₀ hQ1 hQ_1733 ha1 ha_le).trans ?_
      have hexp_le : -(1 : ℝ) + 2 * δ * (k : ℝ) ≤ -(1 - ε) := by
        have h2δk : 2 * δ * (k : ℝ) = ε / 12 := by
          rw [hδ_def]; field_simp [hk_pos.ne']; ring
        linarith
      have hpow_le : (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) ≤
          (Real.log x) ^ (-(1 - ε)) :=
        Real.rpow_le_rpow_of_exponent_le hlogx_ge1 hexp_le
      rw [Real.rpow_neg hlogx_pos.le] at hpow_le
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    calc
      ∑ q ∈ compSet Q a, _
        ≤ (∑ q ∈ compSet Q a,
            |(∑ n ∈ (goodSet δ A_good x).filter
                (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), tauK k n) -
             (1 / (Nat.totient q : ℝ)) *
               (∑ n ∈ (goodSet δ A_good x).filter
                 (fun n : ℕ => Nat.Coprime n q), tauK k n)|) +
          (∑ q ∈ compSet Q a,
            ((∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
                (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ n ∉ goodSet δ A_good x), tauK k n) +
             (1 / (Nat.totient q : ℝ)) *
               (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
                 (fun n : ℕ => Nat.Coprime n q ∧ n ∉ goodSet δ A_good x), tauK k n))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum hsplit_q
      _ ≤ C_good * x / (Real.log x) ^ (1 - ε) + C_triv * x / (Real.log x) ^ (1 - ε) :=
          (add_le_add hgood_final htriv_final)
      _ = (C_good + C_triv) * x / (Real.log x) ^ (1 - ε) := by ring
      _ ≤ max (C_good + C_triv) C_small * x / (Real.log x) ^ (1 - ε) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (by positivity)
  · push Not at hbig
    refine (hsmall_bound x Q a hx hbig.le hQ1 hQ_le).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
      (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) (1 - ε)).le

end FouvryRadziwillDiv
