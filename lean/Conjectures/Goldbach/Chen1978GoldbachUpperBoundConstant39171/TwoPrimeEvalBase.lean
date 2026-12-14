import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Defs
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.WeightedInequalities
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.MertensAndRough
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Prop1And2

/-!
# Base Helpers for Two-Prime Upper Bounds (Wu 2004 Lemma 5.2, Eqs. (5.15)–(5.18))

Provides:
1. Double cutoff insertion `FactorSpec.insertTwo`, `Phi`/`Theta` 2-prime unfolding,
   exact/upper `ThetaTerm` two-prime lemmas, and prime-bin weight bounds.
2. Inner-integral affine substitutions, continuity, and shift-stability bounds for both
   fixed-level (`s' * (1 - t - u)`) and variable-level (`(1 - t - u) / t`) two-prime kernels.
-/

open scoped BigOperators Classical
open Finset Filter Topology MeasureTheory

namespace Chen1978

/-! ### 1. Double Cutoff Insertion, Unfolding, and Two-Prime `ThetaTerm` Lemmas -/

/-- Insert two cutoffs `α, β` into `spec : FactorSpec k N`, producing `FactorSpec (k + 2) N`
whose cutoff list is a permutation of `β :: α :: spec.Vs`. -/
noncomputable def FactorSpec.insertTwo {k N : ℕ} (spec : FactorSpec k N) (α β : ℝ)
    (hN : 2 ≤ N) (hα_W : Wlevel (k + 1) N ≤ α) (hβ_W : Wlevel (k + 2) N ≤ β)
    (hα_prod : spec.Vs.prod * α * Wlevel (k + 1) N ≤ Qlevel N)
    (hαβ_prod : spec.Vs.prod * α * β * Wlevel (k + 2) N ≤ Qlevel N) :
    FactorSpec (k + 2) N :=
  (spec.insertOne α hN hα_W hα_prod).insertOne β hN hβ_W (by
    rw [(spec.insertOne_perm α hN hα_W hα_prod).prod_eq, List.prod_cons, mul_comm α spec.Vs.prod]
    exact hαβ_prod)

lemma FactorSpec.insertTwo_perm {k N : ℕ} (spec : FactorSpec k N) (α β : ℝ)
    (hN : 2 ≤ N) (hα_W : Wlevel (k + 1) N ≤ α) (hβ_W : Wlevel (k + 2) N ≤ β)
    (hα_prod : spec.Vs.prod * α * Wlevel (k + 1) N ≤ Qlevel N)
    (hαβ_prod : spec.Vs.prod * α * β * Wlevel (k + 2) N ≤ Qlevel N) :
    (spec.insertTwo α β hN hα_W hβ_W hα_prod hαβ_prod).Vs.Perm (β :: α :: spec.Vs) := by
  unfold FactorSpec.insertTwo
  exact (FactorSpec.insertOne_perm _ β hN hβ_W _).trans
    ((spec.insertOne_perm α hN hα_W hα_prod).cons β)

lemma FactorSpec.insertTwo_sigmaWeight {k N : ℕ} (spec : FactorSpec k N) (α β : ℝ)
    (hN : 2 ≤ N) (hα_W : Wlevel (k + 1) N ≤ α) (hβ_W : Wlevel (k + 2) N ≤ β)
    (hα_prod : spec.Vs.prod * α * Wlevel (k + 1) N ≤ Qlevel N)
    (hαβ_prod : spec.Vs.prod * α * β * Wlevel (k + 2) N ≤ Qlevel N) (d : ℕ) :
    sigmaWeight N (spec.insertTwo α β hN hα_W hβ_W hα_prod hαβ_prod).Vs d =
      sigmaWeight N (β :: α :: spec.Vs) d :=
  sigmaWeight_perm (spec.insertTwo_perm α β hN hα_W hβ_W hα_prod hαβ_prod) d

/-- Double convolution unfolding for `sigmaWeight N (β :: α :: rest)`. -/
lemma sum_sigmaWeight_cons2 {N : ℕ} (hN : 2 ≤ N) {α β : ℝ} {rest : List ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hrest : ∀ W ∈ rest, 0 < W)
    (hprod1 : α * rest.prod ≤ (N : ℝ)) (hprod2 : β * (α * rest.prod) ≤ (N : ℝ))
    (f : ℕ → ℝ) :
    ∑ d ∈ Finset.Icc 1 N, sigmaWeight N (β :: α :: rest) d * f d =
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N rest d *
        ∑ p₁ ∈ primeBand N (α / Δgrid N) α,
          ∑ p₂ ∈ primeBand N (β / Δgrid N) β, f (d * p₁ * p₂) := by
  have hrest_cons : ∀ W ∈ α :: rest, 0 < W := fun W hW => by
    rcases List.mem_cons.mp hW with rfl | h
    · exact hα
    · exact hrest W h
  have hprod2' : β * (α :: rest).prod ≤ (N : ℝ) := by simpa [List.prod_cons] using hprod2
  rw [sum_sigmaWeight_cons hN hβ hrest_cons hprod2' f]
  have hstep : ∀ p₂ ∈ primeBand N (β / Δgrid N) β,
      ∑ q ∈ Finset.Icc 1 N, sigmaWeight N (α :: rest) q * f (p₂ * q) =
      ∑ p₁ ∈ primeBand N (α / Δgrid N) α,
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N rest d * f (d * p₁ * p₂) := fun p₂ _ => by
    rw [sum_sigmaWeight_cons hN hα hrest hprod1 (fun q => f (p₂ * q))]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun d _ => ?_
    congr 2; ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  have hswap : ∀ p₁ ∈ primeBand N (α / Δgrid N) α,
      ∑ p₂ ∈ primeBand N (β / Δgrid N) β,
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N rest d * f (d * p₁ * p₂) =
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N rest d *
        ∑ p₂ ∈ primeBand N (β / Δgrid N) β, f (d * p₁ * p₂) := fun p₁ _ => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm

lemma Phi_cons2_unfold {k N : ℕ} (spec : FactorSpec k N) (α β s_val : ℝ)
    (hN : 2 ≤ N) (hα_W : Wlevel (k + 1) N ≤ α) (hβ_W : Wlevel (k + 2) N ≤ β)
    (hα_prod : spec.Vs.prod * α * Wlevel (k + 1) N ≤ Qlevel N)
    (hαβ_prod : spec.Vs.prod * α * β * Wlevel (k + 2) N ≤ Qlevel N) :
    Phi N (β :: α :: spec.Vs) s_val =
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p₁ ∈ primeBand N (α / Δgrid N) α,
          ∑ p₂ ∈ primeBand N (β / Δgrid N) β,
            siftCount N (d * p₁ * p₂) ((dBar N (d * p₁ * p₂)) ^ (1 / s_val)) := by
  have hN1 : 1 ≤ N := by omega
  have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
  have hprod_pos : 0 < spec.Vs.prod := List.prod_pos hVpos
  have hα_pos : 0 < α := (Wlevel_pos (k + 1) hN1).trans_le hα_W
  have hβ_pos : 0 < β := (Wlevel_pos (k + 2) hN1).trans_le hβ_W
  have hW1 : 1 ≤ Wlevel (k + 1) N := Wlevel_ge_one (k + 1) hN1
  have hW2 : 1 ≤ Wlevel (k + 2) N := Wlevel_ge_one (k + 2) hN1
  have hp1 : α * spec.Vs.prod ≤ (N : ℝ) := by
    have h1 : α * spec.Vs.prod ≤ spec.Vs.prod * α * Wlevel (k + 1) N := by
      rw [mul_comm α spec.Vs.prod]
      exact le_mul_of_one_le_right (mul_nonneg hprod_pos.le hα_pos.le) hW1
    exact (h1.trans hα_prod).trans (Qlevel_le_self hN1)
  have hp2 : β * (α * spec.Vs.prod) ≤ (N : ℝ) := by
    have h1 : β * (α * spec.Vs.prod) ≤ spec.Vs.prod * α * β * Wlevel (k + 2) N := by
      have heq : β * (α * spec.Vs.prod) = spec.Vs.prod * α * β := by ring
      rw [heq]
      exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg hprod_pos.le hα_pos.le) hβ_pos.le) hW2
    exact (h1.trans hαβ_prod).trans (Qlevel_le_self hN1)
  unfold Phi
  exact sum_sigmaWeight_cons2 hN hα_pos hβ_pos hVpos hp1 hp2 _

lemma Theta_cons2_unfold {k N : ℕ} (spec : FactorSpec k N) (α β : ℝ)
    (hN : 2 ≤ N) (hα_W : Wlevel (k + 1) N ≤ α) (hβ_W : Wlevel (k + 2) N ≤ β)
    (hα_prod : spec.Vs.prod * α * Wlevel (k + 1) N ≤ Qlevel N)
    (hαβ_prod : spec.Vs.prod * α * β * Wlevel (k + 2) N ≤ Qlevel N) :
    Theta N (β :: α :: spec.Vs) =
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p₁ ∈ primeBand N (α / Δgrid N) α,
          ∑ p₂ ∈ primeBand N (β / Δgrid N) β, ThetaTerm N (d * p₁ * p₂) := by
  have hN1 : 1 ≤ N := by omega
  have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
  have hprod_pos : 0 < spec.Vs.prod := List.prod_pos hVpos
  have hα_pos : 0 < α := (Wlevel_pos (k + 1) hN1).trans_le hα_W
  have hβ_pos : 0 < β := (Wlevel_pos (k + 2) hN1).trans_le hβ_W
  have hW1 : 1 ≤ Wlevel (k + 1) N := Wlevel_ge_one (k + 1) hN1
  have hW2 : 1 ≤ Wlevel (k + 2) N := Wlevel_ge_one (k + 2) hN1
  have hp1 : α * spec.Vs.prod ≤ (N : ℝ) := by
    have h1 : α * spec.Vs.prod ≤ spec.Vs.prod * α * Wlevel (k + 1) N := by
      rw [mul_comm α spec.Vs.prod]
      exact le_mul_of_one_le_right (mul_nonneg hprod_pos.le hα_pos.le) hW1
    exact (h1.trans hα_prod).trans (Qlevel_le_self hN1)
  have hp2 : β * (α * spec.Vs.prod) ≤ (N : ℝ) := by
    have h1 : β * (α * spec.Vs.prod) ≤ spec.Vs.prod * α * β * Wlevel (k + 2) N := by
      have heq : β * (α * spec.Vs.prod) = spec.Vs.prod * α * β := by ring
      rw [heq]
      exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg hprod_pos.le hα_pos.le) hβ_pos.le) hW2
    exact (h1.trans hαβ_prod).trans (Qlevel_le_self hN1)
  rw [Theta_eq_sum_ThetaTerm]
  exact sum_sigmaWeight_cons2 hN hα_pos hβ_pos hVpos hp1 hp2 _

lemma Phi_cons2_le_of_H_kN {k N₀ N : ℕ} {s_val α β : ℝ}
    (hs1 : 1 ≤ s_val) (hs10 : s_val ≤ 10) (hN2 : 2 ≤ N) (hN : N₀ ≤ N) (hEven : Even N)
    (spec : FactorSpec k N) (hα_W : Wlevel (k + 1) N ≤ α) (hβ_W : Wlevel (k + 2) N ≤ β)
    (hα_prod : spec.Vs.prod * α * Wlevel (k + 1) N ≤ Qlevel N)
    (hαβ_prod : spec.Vs.prod * α * β * Wlevel (k + 2) N ≤ Qlevel N)
    (hΘ : 0 < Theta N (β :: α :: spec.Vs)) :
    Phi N (β :: α :: spec.Vs) s_val ≤
      (A_sieve s_val - H_kN (k + 2) N₀ s_val) * Theta N (β :: α :: spec.Vs) := by
  let spec'' := spec.insertTwo α β hN2 hα_W hβ_W hα_prod hαβ_prod
  have hPhi : Phi N spec''.Vs s_val = Phi N (β :: α :: spec.Vs) s_val := by
    unfold Phi
    exact Finset.sum_congr rfl fun d _ => by
      rw [spec.insertTwo_sigmaWeight α β hN2 hα_W hβ_W hα_prod hαβ_prod d]
  have hTh : Theta N spec''.Vs = Theta N (β :: α :: spec.Vs) := by
    rw [Theta_eq_sum_ThetaTerm, Theta_eq_sum_ThetaTerm]
    exact Finset.sum_congr rfl fun d _ => by
      rw [spec.insertTwo_sigmaWeight α β hN2 hα_W hβ_W hα_prod hαβ_prod d]
  rw [← hPhi, ← hTh]
  exact Phi_le_of_H_kN hs1 hs10 hN hEven spec'' (hTh.symm ▸ hΘ)

lemma Theta_cons2_pos_of_insert {k N : ℕ} (hN2 : 2 ≤ N) (spec : FactorSpec k N) (α β : ℝ)
    (hα_W : Wlevel (k + 1) N ≤ α) (hβ_W : Wlevel (k + 2) N ≤ β)
    (hα_prod : spec.Vs.prod * α * Wlevel (k + 1) N ≤ Qlevel N)
    (hαβ_prod : spec.Vs.prod * α * β * Wlevel (k + 2) N ≤ Qlevel N)
    (hpos : ∀ spec'' : FactorSpec (k + 2) N, 0 < Theta N spec''.Vs) :
    0 < Theta N (β :: α :: spec.Vs) := by
  let spec'' := spec.insertTwo α β hN2 hα_W hβ_W hα_prod hαβ_prod
  have hTh : Theta N spec''.Vs = Theta N (β :: α :: spec.Vs) := by
    rw [Theta_eq_sum_ThetaTerm, Theta_eq_sum_ThetaTerm]
    exact Finset.sum_congr rfl fun d _ => by
      rw [spec.insertTwo_sigmaWeight α β hN2 hα_W hβ_W hα_prod hαβ_prod d]
  rw [← hTh]
  exact hpos spec''

/-- Exact `ThetaTerm` identity for multiplying `d` by two distinct odd primes coprime to `N * d`. -/
lemma ThetaTerm_mul_two_primes_eq {N d p₁ p₂ : ℕ} (hN : 2 ≤ N) (hd1 : 1 ≤ d)
    (hp₁ : p₁.Prime) (hp₁2 : 2 < p₁) (hp₁nd : ¬ p₁ ∣ N * d)
    (hp₂ : p₂.Prime) (hp₂2 : 2 < p₂) (hp₂nd : ¬ p₂ ∣ N * d) (hne : p₁ ≠ p₂)
    (hdBar12 : 1 < dBar N (d * p₁ * p₂)) :
    ThetaTerm N (d * p₁ * p₂) =
      ThetaTerm N d /
        (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2) *
          (1 - Real.log (p₁ : ℝ) / Real.log (dBar N d) -
            Real.log (p₂ : ℝ) / Real.log (dBar N d))) := by
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁.pos
  have hp₂_pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hp₂.pos
  have hp₁2R : (2 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁2
  have hp₂2R : (2 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hp₂2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hdp₁_eq : dBar N (d * p₁) = dBar N d / (p₁ : ℝ) := by
    unfold dBar; rw [Nat.cast_mul, div_div]
  have hdp₁₂_eq : dBar N (d * p₁ * p₂) = dBar N (d * p₁) / (p₂ : ℝ) := by
    unfold dBar; rw [Nat.cast_mul, div_div]
  have hdBar1_gt1 : 1 < dBar N (d * p₁) := by
    have hlt : dBar N (d * p₁ * p₂) < dBar N (d * p₁) := by
      rw [hdp₁₂_eq]
      exact div_lt_self (by unfold dBar; exact div_pos (Qlevel_pos (by omega)) (by positivity))
        (by linarith)
    linarith
  have hdBar_gt1 : 1 < dBar N d := by
    have hlt : dBar N (d * p₁) < dBar N d := by
      rw [hdp₁_eq]
      exact div_lt_self (by unfold dBar; exact div_pos (Qlevel_pos (by omega)) hd_pos) (by linarith)
    linarith
  have hp₂nd1 : ¬ p₂ ∣ N * (d * p₁) := by
    rw [← mul_assoc, hp₂.dvd_mul]
    rintro (h | h)
    · exact hp₂nd h
    · exact hne ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp h).symm
  have hT1 := ThetaTerm_mul_prime_eq hN hd1 hp₁ hp₁2 hp₁nd hdBar1_gt1
  have hT2 := ThetaTerm_mul_prime_eq hN (Nat.mul_pos hd1 hp₁.pos) hp₂ hp₂2 hp₂nd1 hdBar12
  have hlog_d_pos : 0 < Real.log (dBar N d) := Real.log_pos hdBar_gt1
  have hlog_dp₁ : Real.log (dBar N (d * p₁)) =
      Real.log (dBar N d) * (1 - Real.log (p₁ : ℝ) / Real.log (dBar N d)) := by
    rw [hdp₁_eq, Real.log_div (by linarith) hp₁_pos.ne']
    field_simp [hlog_d_pos.ne']
  have hlog_dp₁_pos : 0 < Real.log (dBar N (d * p₁)) := Real.log_pos hdBar1_gt1
  have hfac1_pos : 0 < 1 - Real.log (p₁ : ℝ) / Real.log (dBar N d) := by
    rw [hlog_dp₁] at hlog_dp₁_pos
    exact pos_of_mul_pos_right hlog_dp₁_pos hlog_d_pos.le
  have hlog_dp₁₂ : Real.log (dBar N (d * p₁ * p₂)) =
      Real.log (dBar N d) *
        (1 - Real.log (p₁ : ℝ) / Real.log (dBar N d) - Real.log (p₂ : ℝ) / Real.log (dBar N d)) := by
    rw [hdp₁₂_eq, Real.log_div (by linarith) hp₂_pos.ne', hlog_dp₁]
    field_simp [hlog_d_pos.ne']
  have hlog_dp₁₂_pos : 0 < Real.log (dBar N (d * p₁ * p₂)) := Real.log_pos hdBar12
  have hfac12_pos :
      0 < 1 - Real.log (p₁ : ℝ) / Real.log (dBar N d) - Real.log (p₂ : ℝ) / Real.log (dBar N d) := by
    rw [hlog_dp₁₂] at hlog_dp₁₂_pos
    exact pos_of_mul_pos_right hlog_dp₁₂_pos hlog_d_pos.le
  have hsub_ne : Real.log (dBar N d) - Real.log (p₁ : ℝ) ≠ 0 := by
    have h1 : Real.log (dBar N (d * p₁)) = Real.log (dBar N d) - Real.log (p₁ : ℝ) := by
      rw [hdp₁_eq, Real.log_div (by linarith) hp₁_pos.ne']
    linarith
  have hsub2_ne : Real.log (dBar N d) - Real.log (p₁ : ℝ) - Real.log (p₂ : ℝ) ≠ 0 := by
    have h1 : Real.log (dBar N (d * p₁ * p₂)) =
        Real.log (dBar N d) - Real.log (p₁ : ℝ) - Real.log (p₂ : ℝ) := by
      rw [hdp₁₂_eq, Real.log_div (by linarith) hp₂_pos.ne', hdp₁_eq,
        Real.log_div (by linarith) hp₁_pos.ne']
    linarith
  rw [hT2, hT1, hlog_dp₁]
  field_simp [hlog_d_pos.ne', hfac1_pos.ne', hfac12_pos.ne', hsub_ne, hsub2_ne,
    show (p₁ : ℝ) - 2 ≠ 0 by linarith, show (p₂ : ℝ) - 2 ≠ 0 by linarith]

private lemma singularFactor_mul_prime_le {N m p : ℕ} (hNm : N * m ≠ 0)
    (hp : p.Prime) (hp2 : 2 < p) :
    ChenCore.singularFactor N (m * p) ≤
      ChenCore.singularFactor N m * (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  by_cases hpd : p ∣ N * m
  · have hpf : (N * (m * p)).primeFactors = (N * m).primeFactors := by
      rw [← mul_assoc, Nat.primeFactors_mul hNm hp.ne_zero, hp.primeFactors]
      ext q; simp only [Finset.mem_union, Finset.mem_singleton, Nat.mem_primeFactors]
      constructor
      · rintro (h | rfl)
        · exact h
        · exact ⟨hp, hpd, hNm⟩
      · intro h; exact Or.inl h
    have hsf_eq : ChenCore.singularFactor N (m * p) = ChenCore.singularFactor N m := by
      unfold ChenCore.singularFactor; rw [hpf]
    rw [hsf_eq]
    have hge1 : (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      rw [one_le_div (by linarith)]; linarith
    exact le_mul_of_one_le_right (ChenCore.singularFactor_pos N m).le hge1
  · have hsf_eq : ChenCore.singularFactor N (m * p) =
        ChenCore.singularFactor N m * (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      unfold ChenCore.singularFactor
      have hpf : (N * (m * p)).primeFactors.filter (2 < ·) =
          insert p ((N * m).primeFactors.filter (2 < ·)) := by
        rw [← mul_assoc, Nat.primeFactors_mul hNm hp.ne_zero, hp.primeFactors, Finset.filter_union]
        ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (h | ⟨rfl, _⟩)
          · exact Or.inr h
          · exact Or.inl rfl
        · rintro (rfl | h)
          · exact Or.inr ⟨rfl, hp2⟩
          · exact Or.inl h
      have hp_not : p ∉ (N * m).primeFactors.filter (2 < ·) := by
        simp only [Finset.mem_filter, Nat.mem_primeFactors, not_and]
        intro h _; exact hpd h.2.1
      rw [hpf, Finset.prod_insert hp_not]; ring
    exact hsf_eq.le

/-- Universal two-prime `ThetaTerm` upper bound (valid whether or not `p₁ ∣ d`, `p₂ ∣ d`, or `p₁ = p₂`)
whenever `p₁, p₂ ≥ 4` and `p₁ * p₂ ≤ (dBar N d)^(4/5)`. -/
lemma ThetaTerm_mul_two_primes_le {N d p₁ p₂ : ℕ} (hN : 2 ≤ N) (hd1 : 1 ≤ d)
    (hp₁ : p₁.Prime) (hp₁4 : (4 : ℝ) ≤ (p₁ : ℝ))
    (hp₂ : p₂.Prime) (hp₂4 : (4 : ℝ) ≤ (p₂ : ℝ))
    (hdBar : 1 < dBar N d) (hprod : (p₁ : ℝ) * (p₂ : ℝ) ≤ (dBar N d) ^ (4 / 5 : ℝ)) :
    ThetaTerm N (d * p₁ * p₂) ≤ (20 / ((p₁ : ℝ) * (p₂ : ℝ))) * ThetaTerm N d := by
  have hp₁2 : 2 < p₁ := by exact_mod_cast (by linarith : (2 : ℝ) < (p₁ : ℝ))
  have hp₂2 : 2 < p₂ := by exact_mod_cast (by linarith : (2 : ℝ) < (p₂ : ℝ))
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := by linarith
  have hp₂_pos : (0 : ℝ) < (p₂ : ℝ) := by linarith
  have hlog_d_pos : 0 < Real.log (dBar N d) := Real.log_pos hdBar
  have hdp_eq : dBar N (d * p₁ * p₂) = dBar N d / ((p₁ : ℝ) * (p₂ : ℝ)) := by
    unfold dBar; rw [Nat.cast_mul, Nat.cast_mul, div_div, mul_assoc]
  have hlog_ge : (1 / 5 : ℝ) * Real.log (dBar N d) ≤ Real.log (dBar N (d * p₁ * p₂)) := by
    have h1 := Real.log_le_log (mul_pos hp₁_pos hp₂_pos) hprod
    rw [Real.log_rpow (by linarith)] at h1
    rw [hdp_eq, Real.log_div (by linarith) (mul_pos hp₁_pos hp₂_pos).ne']
    linarith
  have hsf1 : ChenCore.singularFactor N (d * p₁) ≤
      ChenCore.singularFactor N d * (((p₁ : ℝ) - 1) / ((p₁ : ℝ) - 2)) :=
    singularFactor_mul_prime_le (Nat.mul_ne_zero (by omega) (by omega)) hp₁ hp₁2
  have hsf2 : ChenCore.singularFactor N (d * p₁ * p₂) ≤
      ChenCore.singularFactor N (d * p₁) * (((p₂ : ℝ) - 1) / ((p₂ : ℝ) - 2)) :=
    singularFactor_mul_prime_le
      (Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (by omega) hp₁.ne_zero)) hp₂ hp₂2
  have hsf_le : ChenCore.singularFactor N (d * p₁ * p₂) ≤
      ChenCore.singularFactor N d *
        ((((p₁ : ℝ) - 1) / ((p₁ : ℝ) - 2)) * (((p₂ : ℝ) - 1) / ((p₂ : ℝ) - 2))) := by
    have hmul := mul_le_mul_of_nonneg_right hsf1
      (div_nonneg (by linarith : 0 ≤ (p₂ : ℝ) - 1) (by linarith : 0 ≤ (p₂ : ℝ) - 2))
    linarith [show ChenCore.singularFactor N d * (((p₁ : ℝ) - 1) / ((p₁ : ℝ) - 2)) *
        (((p₂ : ℝ) - 1) / ((p₂ : ℝ) - 2)) =
      ChenCore.singularFactor N d *
        ((((p₁ : ℝ) - 1) / ((p₁ : ℝ) - 2)) * (((p₂ : ℝ) - 1) / ((p₂ : ℝ) - 2))) by ring]
  have htot1 : (d.totient : ℝ) * ((p₁ : ℝ) - 1) ≤ ((d * p₁).totient : ℝ) := by
    have h1 := ExceptionalModuli.totient_mul_ge d p₁
    rw [Nat.totient_prime hp₁] at h1
    have h1R : ((d.totient * (p₁ - 1) : ℕ) : ℝ) ≤ ((d * p₁).totient : ℝ) := by exact_mod_cast h1
    rwa [Nat.cast_mul, Nat.cast_sub hp₁.one_le, Nat.cast_one] at h1R
  have htot2 : ((d * p₁).totient : ℝ) * ((p₂ : ℝ) - 1) ≤ ((d * p₁ * p₂).totient : ℝ) := by
    have h1 := ExceptionalModuli.totient_mul_ge (d * p₁) p₂
    rw [Nat.totient_prime hp₂] at h1
    have h1R : (((d * p₁).totient * (p₂ - 1) : ℕ) : ℝ) ≤ ((d * p₁ * p₂).totient : ℝ) := by
      exact_mod_cast h1
    rwa [Nat.cast_mul, Nat.cast_sub hp₂.one_le, Nat.cast_one] at h1R
  have htot_ge : (d.totient : ℝ) * (((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1)) ≤
      ((d * p₁ * p₂).totient : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right htot1 (by linarith : 0 ≤ (p₂ : ℝ) - 1)
    linarith [show (d.totient : ℝ) * ((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1) =
      (d.totient : ℝ) * (((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1)) by ring]
  have hdtot_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
  have hli_nn : 0 ≤ ChenCore.li2 (N : ℝ) := PrimeBV.li2_nonneg _
  have hsf_nn : 0 ≤ ChenCore.singularFactor N d := (ChenCore.singularFactor_pos N d).le
  have hT_nn : 0 ≤ ThetaTerm N d := by unfold ThetaTerm; positivity
  have h5_le : 5 / (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2)) ≤ 20 / ((p₁ : ℝ) * (p₂ : ℝ)) := by
    rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos hp₁_pos hp₂_pos)]
    nlinarith only [hp₁4, hp₂4]
  have hnum_nn : 0 ≤ 4 * ChenCore.li2 (N : ℝ) *
      (ChenCore.singularFactor N d *
        ((((p₁ : ℝ) - 1) / ((p₁ : ℝ) - 2)) * (((p₂ : ℝ) - 1) / ((p₂ : ℝ) - 2)))) :=
    mul_nonneg (mul_nonneg (by norm_num) hli_nn)
      (mul_nonneg hsf_nn (mul_nonneg (div_nonneg (by linarith) (by linarith))
        (div_nonneg (by linarith) (by linarith))))
  unfold ThetaTerm
  calc 4 * ChenCore.li2 (N : ℝ) * ChenCore.singularFactor N (d * p₁ * p₂) /
        (((d * p₁ * p₂).totient : ℝ) * Real.log (dBar N (d * p₁ * p₂)))
      ≤ 4 * ChenCore.li2 (N : ℝ) *
          (ChenCore.singularFactor N d *
            ((((p₁ : ℝ) - 1) / ((p₁ : ℝ) - 2)) * (((p₂ : ℝ) - 1) / ((p₂ : ℝ) - 2)))) /
        (((d.totient : ℝ) * (((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1))) *
          ((1 / 5 : ℝ) * Real.log (dBar N d))) := by
        refine div_le_div₀ hnum_nn
          (mul_le_mul_of_nonneg_left hsf_le (mul_nonneg (by norm_num) hli_nn))
          (mul_pos (mul_pos hdtot_pos (mul_pos (by linarith) (by linarith))) (by positivity))
          (mul_le_mul htot_ge hlog_ge (by positivity) (by positivity))
    _ = (5 / (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2))) *
          (4 * ChenCore.li2 (N : ℝ) * ChenCore.singularFactor N d /
            ((d.totient : ℝ) * Real.log (dBar N d))) := by
        field_simp [hdtot_pos.ne', hlog_d_pos.ne', show (p₁ : ℝ) - 1 ≠ 0 by linarith,
          show (p₂ : ℝ) - 1 ≠ 0 by linarith, show (p₁ : ℝ) - 2 ≠ 0 by linarith,
          show (p₂ : ℝ) - 2 ≠ 0 by linarith]
    _ ≤ (20 / ((p₁ : ℝ) * (p₂ : ℝ))) *
          (4 * ChenCore.li2 (N : ℝ) * ChenCore.singularFactor N d /
            ((d.totient : ℝ) * Real.log (dBar N d))) :=
        mul_le_mul_of_nonneg_right h5_le hT_nn

/-! ### 2. Prime-Bin Weight Bounds -/

lemma primeBinY_inv_sub_two_le {Y a b : ℝ}
    (hY : 1 < Y) (ha : 0 < a) (hab : a ≤ b) (hYa : 4 ≤ Y ^ a) :
    ∑ p ∈ primeBinY Y a b, (1 : ℝ) / ((p : ℝ) - 2) ≤
      (1 + 4 / Y ^ a) *
        (Real.log (b / a) + 2 * (ChenMertens.mertensC + 1) / (a * Real.log Y)) := by
  have h1 : ∑ p ∈ primeBinY Y a b, (1 : ℝ) / ((p : ℝ) - 2) ≤
      (1 + 4 / Y ^ a) * ∑ p ∈ primeBinY Y a b, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hlo : Y ^ a ≤ (p : ℝ) := (mem_primeBinY_iff.mp hp).2.1
    have hp4 : (4 : ℝ) ≤ (p : ℝ) := hYa.trans hlo
    have hdiff : (1 : ℝ) / ((p : ℝ) - 2) - 1 / (p : ℝ) ≤ (4 / Y ^ a) * (1 / (p : ℝ)) := by
      have heq : (1 : ℝ) / ((p : ℝ) - 2) - 1 / (p : ℝ) = 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]; ring
      rw [heq, show (4 / Y ^ a) * (1 / (p : ℝ)) = 4 / (Y ^ a * (p : ℝ)) by ring,
        div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
      nlinarith only [hlo, hp4, hYa]
    linarith
  have h2 := (abs_le.mp (primeBinY_recip_sub_log_bound hY ha hab (by linarith))).2
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

lemma log_four_lt_two : Real.log (4 : ℝ) < 2 := by
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h4 : (4 : ℝ) < Real.exp 2 := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      _ < (Real.exp 1) ^ (2 : ℕ) := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  calc Real.log (4 : ℝ) < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) h4
    _ = 2 := Real.log_exp 2

/-- Uniform `O(1)` bound `∑_{p ∈ primeBinY Y a b} 1/p ≤ 3` for `[a, b] ⊆ [1/5, 4/5]`. -/
lemma primeBinY_recip_le_three {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ Y a b : ℝ,
      (N : ℝ) ^ α ≤ Y → 1 / 5 ≤ a → a ≤ b → b ≤ 4 / 5 →
      ∑ p ∈ primeBinY Y a b, (1 : ℝ) / (p : ℝ) ≤ 3 := by
  have hα5 : 0 < α / 5 := by positivity
  set N_p : ℕ := max 4 (Nat.ceil ((2 : ℝ) ^ ((α / 5)⁻¹)))
  set N_l : ℕ := Nat.ceil (Real.exp (10 * (ChenMertens.mertensC + 1) / α + 1))
  refine ⟨max N_p N_l, le_trans (le_max_left 4 _) (le_max_left _ _), fun N hN Y a b hY ha hab hb => ?_⟩
  have hN4 : 4 ≤ N := (le_max_left 4 _).trans ((le_max_left _ _).trans hN)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hYgt1 : 1 < Y := lt_of_lt_of_le (Real.one_lt_rpow hNgt1 hα) hY
  have hlogY_ge : α * Real.log (N : ℝ) ≤ Real.log Y := by
    calc α * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ α) := (Real.log_rpow hNpos α).symm
      _ ≤ Real.log Y := Real.log_le_log (Real.rpow_pos_of_pos hNpos α) hY
  have hlogN_ge : 10 * (ChenMertens.mertensC + 1) / α + 1 ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp (10 * (ChenMertens.mertensC + 1) / α + 1) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
    calc _ = Real.log (Real.exp _) := (Real.log_exp _).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hlogY : 0 < Real.log Y := Real.log_pos hYgt1
  have hYa2 : 2 ≤ Y ^ a := by
    have h1 : (2 : ℝ) ^ ((α / 5)⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hN))
    calc (2 : ℝ) = ((2 : ℝ) ^ ((α / 5)⁻¹)) ^ (α / 5) := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hα5.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ (α / 5) := Real.rpow_le_rpow (by positivity) h1 hα5.le
      _ = ((N : ℝ) ^ α) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_mul hNpos.le]; congr 1; ring
      _ ≤ Y ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
      _ ≤ Y ^ a := Real.rpow_le_rpow_of_exponent_le hYgt1.le ha
  have hbd := (abs_le.mp (primeBinY_recip_sub_log_bound hYgt1 (by linarith) hab hYa2)).2
  have hlog_ba : Real.log (b / a) ≤ 2 := by
    have hdiv : b / a ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    exact (Real.log_le_log (div_pos (by linarith) (by linarith)) hdiv).trans log_four_lt_two.le
  have herr : 2 * (ChenMertens.mertensC + 1) / (a * Real.log Y) ≤ 1 := by
    rw [div_le_one (mul_pos (by linarith) hlogY)]
    have hCpos : 0 < ChenMertens.mertensC + 1 := by linarith [ChenMertens.mertensC_pos]
    have h1 : 10 * (ChenMertens.mertensC + 1) ≤ α * Real.log (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlogN_ge hα.le
      rw [mul_add, mul_div_cancel₀ _ hα.ne'] at this; linarith
    have h2 : 10 * (ChenMertens.mertensC + 1) ≤ Real.log Y := h1.trans hlogY_ge
    nlinarith only [ha, h2, hlogY]
  linarith

lemma siftBand_subset_primeBinY {N d : ℕ} {Y a b : ℝ} :
    siftBand N d (Y ^ a) (Y ^ b) ⊆ primeBinY Y a b := fun p hp => by
  rcases mem_siftBand.mp hp with ⟨hpP, _, _, hlo, hhi⟩
  exact mem_primeBinY_iff.mpr ⟨hpP, hlo, hhi⟩

lemma log_div_step_le {a h x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hh : 0 ≤ h) :
    Real.log ((x + h) / x) ≤ h / a := by
  have hx : 0 < x := lt_of_lt_of_le ha hax
  have hxh : 0 < x + h := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hxh hx)
  have h2 : (x + h) / x - 1 = h / x := by field_simp [hx.ne']; ring
  have h3 : h / x ≤ h / a := div_le_div_of_nonneg_left hh ha hax
  linarith

lemma sum_log_telescope {t : ℕ → ℝ} (ht_pos : ∀ j, 0 < t j) (L : ℕ) :
    ∑ j ∈ Finset.range L, Real.log (t (j + 1) / t j) = Real.log (t L / t 0) := by
  induction L with
  | zero => simp [div_self (ht_pos 0).ne']
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, ← Real.log_mul (div_pos (ht_pos m) (ht_pos 0)).ne'
      (div_pos (ht_pos (m + 1)) (ht_pos m)).ne']
    congr 1; field_simp [(ht_pos 0).ne', (ht_pos m).ne']

lemma exists_bin_weight_upper {α η : ℝ} (hα : 0 < α) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ Y : ℝ, (N : ℝ) ^ α ≤ Y →
      4 ≤ Y ^ (1 / 5 : ℝ) ∧
      ∀ c d : ℝ, 1 / 5 ≤ c → c ≤ d → d ≤ 4 / 5 →
        ∑ p ∈ primeBinY Y c d, (1 : ℝ) / ((p : ℝ) - 2) ≤ Real.log (d / c) + η := by
  have hα5 : 0 < α / 5 := by positivity
  set N_p : ℕ := max 4 (Nat.ceil ((max 4 (32 / η)) ^ ((α / 5)⁻¹)))
  set N_l : ℕ := Nat.ceil (Real.exp (40 * (ChenMertens.mertensC + 1) / (α * η) + 1))
  refine ⟨max N_p N_l, le_trans (le_max_left 4 _) (le_max_left _ _), fun N hN Y hY => ?_⟩
  have hN4 : 4 ≤ N := (le_max_left 4 _).trans ((le_max_left _ _).trans hN)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hYgt1 : 1 < Y := lt_of_lt_of_le (Real.one_lt_rpow hNgt1 hα) hY
  have hlogY_ge : α * Real.log (N : ℝ) ≤ Real.log Y := by
    calc α * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ α) := (Real.log_rpow hNpos α).symm
      _ ≤ Real.log Y := Real.log_le_log (Real.rpow_pos_of_pos hNpos α) hY
  have hlogY : 0 < Real.log Y := Real.log_pos hYgt1
  have hY5_ge : max 4 (32 / η) ≤ Y ^ (1 / 5 : ℝ) := by
    have hbase : 0 < max (4 : ℝ) (32 / η) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have h1 : (max 4 (32 / η)) ^ ((α / 5)⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hN))
    calc max 4 (32 / η) = ((max 4 (32 / η)) ^ ((α / 5)⁻¹)) ^ (α / 5) := by
          rw [← Real.rpow_mul hbase.le, inv_mul_cancel₀ hα5.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ (α / 5) := Real.rpow_le_rpow (by positivity) h1 hα5.le
      _ = ((N : ℝ) ^ α) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_mul hNpos.le]; congr 1; ring
      _ ≤ Y ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
  refine ⟨(le_max_left _ _).trans hY5_ge, fun c d hc hcd hd => ?_⟩
  have hYc_ge : max 4 (32 / η) ≤ Y ^ c :=
    hY5_ge.trans (Real.rpow_le_rpow_of_exponent_le hYgt1.le hc)
  have hYc4 : 4 ≤ Y ^ c := (le_max_left _ _).trans hYc_ge
  have h4div : 4 / Y ^ c ≤ η / 8 := by
    have h1 : 32 / η ≤ Y ^ c := (le_max_right _ _).trans hYc_ge
    rw [div_le_iff₀ (by linarith)]
    have h2 := (div_le_iff₀ hη0).mp h1
    linarith
  have hmert : 2 * (ChenMertens.mertensC + 1) / (c * Real.log Y) ≤ η / 4 := by
    have hNge : Real.exp (40 * (ChenMertens.mertensC + 1) / (α * η) + 1) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
    have hlogN : 40 * (ChenMertens.mertensC + 1) / (α * η) + 1 ≤ Real.log (N : ℝ) := by
      calc _ = Real.log (Real.exp _) := (Real.log_exp _).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hNge
    have h1 : 40 * (ChenMertens.mertensC + 1) / η ≤ α * Real.log (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlogN hα.le
      have hid : α * (40 * (ChenMertens.mertensC + 1) / (α * η)) =
          40 * (ChenMertens.mertensC + 1) / η := by field_simp [hα.ne', hη0.ne']
      linarith [mul_add α (40 * (ChenMertens.mertensC + 1) / (α * η)) 1]
    have h2 : 40 * (ChenMertens.mertensC + 1) ≤ Real.log Y * η :=
      (div_le_iff₀ hη0).mp (h1.trans hlogY_ge)
    have h3 : (1 / 5 : ℝ) * (Real.log Y * η) ≤ c * (Real.log Y * η) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hlogY.le hη0.le)
    rw [div_le_iff₀ (mul_pos (by linarith) hlogY)]
    linarith
  have hlog_le2 : Real.log (d / c) ≤ 2 := by
    have hdiv : d / c ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    exact (Real.log_le_log (div_pos (by linarith) (by linarith)) hdiv).trans log_four_lt_two.le
  have hlog_nn : 0 ≤ Real.log (d / c) := Real.log_nonneg ((one_le_div (by linarith)).mpr hcd)
  have hmain := primeBinY_inv_sub_two_le hYgt1 (by linarith) hcd hYc4
  have hprod : (1 + 4 / Y ^ c) *
      (Real.log (d / c) + 2 * (ChenMertens.mertensC + 1) / (c * Real.log Y)) ≤
      (1 + η / 8) * (Real.log (d / c) + η / 4) :=
    mul_le_mul (by linarith) (by linarith)
      (by
        have hCnn : 0 ≤ ChenMertens.mertensC + 1 := by linarith [ChenMertens.mertensC_pos]
        have hterm : 0 ≤ 2 * (ChenMertens.mertensC + 1) / (c * Real.log Y) :=
          div_nonneg (by linarith) (mul_nonneg (by linarith) hlogY.le)
        linarith)
      (by linarith)
  have hfin : (1 + η / 8) * (Real.log (d / c) + η / 4) ≤ Real.log (d / c) + η := by
    nlinarith only [hlog_le2, hη0, hη1]
  exact hmain.trans (hprod.trans hfin)

/-! ### 3. Inner-Integral Substitutions, Continuity, and Shift Stability -/

/-- Affine substitution `v = 1 - t - u` for fixed-level two-prime inner integrals. -/
lemma inner_fix_eq_sub (f : ℝ → ℝ) (s' δ t l b₂ : ℝ) :
    ∫ u in l..b₂, f (s' * (1 - t - u) + δ) / (u * (1 - t - u)) =
      ∫ v in (1 - t - b₂)..(1 - t - l), f (s' * v + δ) / ((1 - t - v) * v) := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun v : ℝ => f (s' * v + δ) / ((1 - t - v) * v)) (1 - t) (a := l) (b := b₂)
  rw [← h]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have h1 : 1 - t - (1 - t - u) = u := by ring
  rw [h1]

/-- Continuity of the fixed-level inner integral `t ↦ ∫ u in (l t)..b₂, ...` on `[a₁, b₁]`
for any `1`-Lipschitz lower limit `l` (covering both `l t = a₂` and `l t = t`). -/
lemma inner_fix_continuousOn {a₁ b₁ a₂ b₂ s' δ M : ℝ} {f l : ℝ → ℝ}
    (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ ≤ b₁) (ha₂ : 1 / 5 ≤ a₂) (hb12 : b₁ + b₂ ≤ 4 / 5)
    (hs'0 : 0 < s') (h1_lo : 1 ≤ s' * (1 - b₁ - b₂)) (h3_hi : s' * (1 - a₁ - a₂) ≤ 3)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) (hM : 0 < M)
    (hf_mono : MonotoneOn f (Set.Icc 1 10))
    (hf_bd : ∀ x ∈ Set.Icc (1 : ℝ) 10, 0 ≤ f x ∧ f x ≤ M)
    (hl_lip : ∀ t₁ t₂, |l t₁ - l t₂| ≤ |t₁ - t₂|)
    (hl_lo : ∀ t ∈ Set.Icc a₁ b₁, a₂ ≤ l t) (hl_hi : ∀ t ∈ Set.Icc a₁ b₁, l t ≤ b₂) :
    ContinuousOn
      (fun t => ∫ u in (l t)..b₂, f (s' * (1 - t - u) + δ) / (u * (1 - t - u))) (Set.Icc a₁ b₁) := by
  rw [Metric.continuousOn_iff]
  intro t₁ ht₁ ε hε
  refine ⟨min (1 / 10) (ε / (400 * M)), lt_min (by norm_num) (by positivity), fun t₂ ht₂ hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hd_10 : |t₂ - t₁| < 1 / 10 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hd_eps : |t₂ - t₁| < ε / (400 * M) := lt_of_lt_of_le hdist (min_le_right _ _)
  rw [inner_fix_eq_sub, inner_fix_eq_sub]
  set A₁ : ℝ := 1 - t₁ - b₂
  set B₁ : ℝ := 1 - t₁ - l t₁
  set A₂ : ℝ := 1 - t₂ - b₂
  set B₂ : ℝ := 1 - t₂ - l t₂
  set v_lo : ℝ := min A₁ A₂
  set v_hi : ℝ := max B₁ B₂
  have hA₁B₁ : A₁ ≤ B₁ := by dsimp [A₁, B₁]; linarith [hl_hi t₁ ht₁]
  have hA₂B₂ : A₂ ≤ B₂ := by dsimp [A₂, B₂]; linarith [hl_hi t₂ ht₂]
  have hv_lo_ge : 1 - b₁ - b₂ ≤ v_lo := le_min (by dsimp [A₁]; linarith [ht₁.2])
    (by dsimp [A₂]; linarith [ht₂.2])
  have hv_hi_le : v_hi ≤ 1 - a₁ - a₂ := max_le
    (by dsimp [B₁]; linarith [ht₁.1, hl_lo t₁ ht₁])
    (by dsimp [B₂]; linarith [ht₂.1, hl_lo t₂ ht₂])
  have hv_arg : ∀ v ∈ Set.Icc v_lo v_hi, s' * v + δ ∈ Set.Icc (1 : ℝ) 10 := fun v hv => by
    have h1 : s' * (1 - b₁ - b₂) ≤ s' * v :=
      mul_le_mul_of_nonneg_left (hv_lo_ge.trans hv.1) hs'0.le
    have h2 : s' * v ≤ s' * (1 - a₁ - a₂) :=
      mul_le_mul_of_nonneg_left (hv.2.trans hv_hi_le) hs'0.le
    exact ⟨by linarith, by linarith⟩
  have hden2 : ∀ v ∈ Set.Icc v_lo v_hi, 1 / 10 ≤ 1 - t₂ - v := fun v hv => by
    have hv_le : v ≤ B₁ ∨ v ≤ B₂ := by
      rcases le_total B₁ B₂ with h | h
      · right; rw [show v_hi = B₂ from max_eq_right h] at hv; exact hv.2
      · left; rw [show v_hi = B₁ from max_eq_left h] at hv; exact hv.2
    rcases hv_le with h1 | h2
    · have ht_diff := (abs_lt.mp hd_10).2
      have : 1 - t₁ - v ≥ 1 / 5 := by dsimp [B₁] at h1; linarith [ha₂, hl_lo t₁ ht₁]
      linarith
    · dsimp [B₂] at h2; linarith [ha₂, hl_lo t₂ ht₂]
  have hden1 : ∀ v ∈ Set.Icc A₁ B₁, 1 / 5 ≤ 1 - t₁ - v := fun v hv => by
    dsimp [B₁] at hv; linarith [hv.2, ha₂, hl_lo t₁ ht₁]
  have hv_pos : ∀ v ∈ Set.Icc v_lo v_hi, 1 / 5 ≤ v := fun v hv => by linarith [hv_lo_ge, hv.1, hb12]
  let h₁ : ℝ → ℝ := fun v => f (s' * v + δ) / ((1 - t₁ - v) * v)
  let h₂ : ℝ → ℝ := fun v => f (s' * v + δ) / ((1 - t₂ - v) * v)
  have hint_h₁ : IntervalIntegrable h₁ volume A₁ B₁ := by
    have hmono : MonotoneOn (fun v => f (s' * v + δ)) (Set.Icc A₁ B₁) := fun x hx y hy hxy =>
      hf_mono (hv_arg x ⟨(min_le_left _ _).trans hx.1, hx.2.trans (le_max_left _ _)⟩)
        (hv_arg y ⟨(min_le_left _ _).trans hy.1, hy.2.trans (le_max_left _ _)⟩)
        (by nlinarith only [hs'0, hxy])
    have hcont : ContinuousOn (fun v => ((1 - t₁ - v) * v)⁻¹) (Set.Icc A₁ B₁) :=
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_id).inv₀ fun v hv => by
        change (1 - t₁ - v) * v ≠ 0
        exact mul_ne_zero (by linarith [hden1 v hv])
          (by linarith [hv_pos v ⟨(min_le_left _ _).trans hv.1, hv.2.trans (le_max_left _ _)⟩])
    exact (intervalIntegrable_monotone_mul_continuousOn hA₁B₁ hmono hcont).congr
      fun v _ => (div_eq_mul_inv _ _).symm
  have hint_h₂_full : IntervalIntegrable h₂ volume v_lo v_hi := by
    have hlo_hi : v_lo ≤ v_hi := (min_le_left _ _).trans (hA₁B₁.trans (le_max_left _ _))
    have hmono : MonotoneOn (fun v => f (s' * v + δ)) (Set.Icc v_lo v_hi) := fun x hx y hy hxy =>
      hf_mono (hv_arg x hx) (hv_arg y hy) (by nlinarith only [hs'0, hxy])
    have hcont : ContinuousOn (fun v => ((1 - t₂ - v) * v)⁻¹) (Set.Icc v_lo v_hi) :=
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_id).inv₀ fun v hv => by
        change (1 - t₂ - v) * v ≠ 0
        exact mul_ne_zero (by linarith [hden2 v hv]) (by linarith [hv_pos v hv])
    exact (intervalIntegrable_monotone_mul_continuousOn hlo_hi hmono hcont).congr
      fun v _ => (div_eq_mul_inv _ _).symm
  have hint_h₂ : ∀ c d : ℝ, v_lo ≤ c → c ≤ v_hi → v_lo ≤ d → d ≤ v_hi →
      IntervalIntegrable h₂ volume c d := fun c d hc1 hc2 hd1 hd2 =>
    hint_h₂_full.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hc1 hc2)
      (Set.mem_uIcc_of_le hd1 hd2))
  have hpart1 : |(∫ v in A₁..B₁, h₂ v) - ∫ v in A₁..B₁, h₁ v| ≤ 250 * M * |t₂ - t₁| := by
    rw [← intervalIntegral.integral_sub
      (hint_h₂ A₁ B₁ (min_le_left _ _) (hA₁B₁.trans (le_max_left _ _))
        ((min_le_left _ _).trans hA₁B₁) (le_max_left _ _)) hint_h₁]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := 250 * M * |t₂ - t₁|)
      (f := fun v => h₂ v - h₁ v) (a := A₁) (b := B₁) (fun v hv => by
        rw [Set.uIoc_of_le hA₁B₁] at hv
        have hv_Icc : v ∈ Set.Icc A₁ B₁ := ⟨hv.1.le, hv.2⟩
        have hv_big : v ∈ Set.Icc v_lo v_hi :=
          ⟨(min_le_left _ _).trans hv_Icc.1, hv_Icc.2.trans (le_max_left _ _)⟩
        have hf_v := hf_bd _ (hv_arg v hv_big)
        have hd1 := hden1 v hv_Icc
        have hd2 := hden2 v hv_big
        have hv5 := hv_pos v hv_big
        have hd1p : 0 < 1 - t₁ - v := by linarith
        have hd2p : 0 < 1 - t₂ - v := by linarith
        have hrew : h₂ v - h₁ v =
            (f (s' * v + δ) / v) * ((t₂ - t₁) / ((1 - t₂ - v) * (1 - t₁ - v))) := by
          dsimp [h₁, h₂]
          field_simp [hd1p.ne', hd2p.ne', show v ≠ 0 by linarith]
          ring
        rw [Real.norm_eq_abs, hrew, abs_mul, abs_div, abs_div, abs_of_nonneg hf_v.1,
          abs_of_pos (by linarith : 0 < v), abs_of_pos (mul_pos hd2p hd1p)]
        have h1 : f (s' * v + δ) / v ≤ 5 * M := by
          calc _ ≤ M / (1 / 5) := div_le_div₀ hM.le hf_v.2 (by norm_num) hv5
            _ = 5 * M := by ring
        have h2 : |t₂ - t₁| / ((1 - t₂ - v) * (1 - t₁ - v)) ≤ 50 * |t₂ - t₁| := by
          calc _ ≤ |t₂ - t₁| / (1 / 50) :=
                div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by nlinarith)
            _ = 50 * |t₂ - t₁| := by ring
        calc (f (s' * v + δ) / v) * (|t₂ - t₁| / ((1 - t₂ - v) * (1 - t₁ - v)))
            ≤ (5 * M) * (50 * |t₂ - t₁|) := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = 250 * M * |t₂ - t₁| := by ring)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hA₁B₁)] at hnorm
    have hlen : B₁ - A₁ ≤ 1 := by dsimp [A₁, B₁]; linarith [hl_lo t₁ ht₁, hb12]
    exact hnorm.trans (mul_le_of_le_one_right (by positivity) hlen)
  have hpart2 : |(∫ v in A₂..B₂, h₂ v) - ∫ v in A₁..B₁, h₂ v| ≤ 150 * M * |t₂ - t₁| := by
    have hA₁_m : v_lo ≤ A₁ ∧ A₁ ≤ v_hi := ⟨min_le_left _ _, hA₁B₁.trans (le_max_left _ _)⟩
    have hB₁_m : v_lo ≤ B₁ ∧ B₁ ≤ v_hi := ⟨(min_le_left _ _).trans hA₁B₁, le_max_left _ _⟩
    have hA₂_m : v_lo ≤ A₂ ∧ A₂ ≤ v_hi := ⟨min_le_right _ _, hA₂B₂.trans (le_max_right _ _)⟩
    have hB₂_m : v_lo ≤ B₂ ∧ B₂ ≤ v_hi := ⟨(min_le_right _ _).trans hA₂B₂, le_max_right _ _⟩
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_h₂ A₂ A₁ hA₂_m.1 hA₂_m.2 hA₁_m.1 hA₁_m.2)
      (hint_h₂ A₁ B₂ hA₁_m.1 hA₁_m.2 hB₂_m.1 hB₂_m.2)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_h₂ A₁ B₁ hA₁_m.1 hA₁_m.2 hB₁_m.1 hB₁_m.2)
      (hint_h₂ B₁ B₂ hB₁_m.1 hB₁_m.2 hB₂_m.1 hB₂_m.2)
    have hdiff_eq : (∫ v in A₂..B₂, h₂ v) - ∫ v in A₁..B₁, h₂ v =
        (∫ v in A₂..A₁, h₂ v) + ∫ v in B₁..B₂, h₂ v := by linarith
    rw [hdiff_eq]
    have hbd_h₂ : ∀ v ∈ Set.Icc v_lo v_hi, ‖h₂ v‖ ≤ 50 * M := fun v hv => by
      have hf_v := hf_bd _ (hv_arg v hv)
      have hd2 := hden2 v hv
      have hv5 := hv_pos v hv
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hf_v.1 (mul_nonneg (by linarith) (by linarith)))]
      calc f (s' * v + δ) / ((1 - t₂ - v) * v)
          ≤ M / (1 / 50) := div_le_div₀ hM.le hf_v.2 (by norm_num) (by nlinarith)
        _ = 50 * M := by ring
    have hn1 : |∫ v in A₂..A₁, h₂ v| ≤ 50 * M * |A₁ - A₂| := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := A₂) (b := A₁) (f := h₂)
        (C := 50 * M) (fun v hv => hbd_h₂ v (Set.uIcc_subset_Icc hA₂_m hA₁_m (Set.uIoc_subset_uIcc hv)))
      rwa [Real.norm_eq_abs] at h
    have hn2 : |∫ v in B₁..B₂, h₂ v| ≤ 50 * M * |B₂ - B₁| := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := B₁) (b := B₂) (f := h₂)
        (C := 50 * M) (fun v hv => hbd_h₂ v (Set.uIcc_subset_Icc hB₁_m hB₂_m (Set.uIoc_subset_uIcc hv)))
      rwa [Real.norm_eq_abs] at h
    have hA_dist : |A₁ - A₂| = |t₂ - t₁| := by dsimp [A₁, A₂]; congr 1; ring
    have hB_dist : |B₂ - B₁| ≤ 2 * |t₂ - t₁| := by
      have hrew : B₂ - B₁ = -(t₂ - t₁) + -(l t₂ - l t₁) := by dsimp [B₁, B₂]; ring
      rw [hrew]
      have htri := abs_add_le (-(t₂ - t₁)) (-(l t₂ - l t₁))
      rw [abs_neg, abs_neg] at htri
      linarith [hl_lip t₂ t₁]
    rw [hA_dist] at hn1
    have htri := abs_add_le (∫ v in A₂..A₁, h₂ v) (∫ v in B₁..B₂, h₂ v)
    have h50b := mul_le_mul_of_nonneg_left hB_dist (by positivity : 0 ≤ 50 * M)
    have h150 : 50 * M * |t₂ - t₁| + 50 * M * (2 * |t₂ - t₁|) = 150 * M * |t₂ - t₁| := by ring
    linarith
  have htri : |(∫ v in A₂..B₂, h₂ v) - ∫ v in A₁..B₁, h₁ v| ≤
      |(∫ v in A₂..B₂, h₂ v) - ∫ v in A₁..B₁, h₂ v| +
      |(∫ v in A₁..B₁, h₂ v) - ∫ v in A₁..B₁, h₁ v| := by
    have h := abs_add_le ((∫ v in A₂..B₂, h₂ v) - ∫ v in A₁..B₁, h₂ v)
      ((∫ v in A₁..B₁, h₂ v) - ∫ v in A₁..B₁, h₁ v)
    rwa [sub_add_sub_cancel] at h
  have hlt : 400 * M * |t₂ - t₁| < ε := by
    have h1 := mul_lt_mul_of_pos_left hd_eps (by positivity : 0 < 400 * M)
    rwa [mul_div_cancel₀ _ (by positivity : 400 * M ≠ 0)] at h1
  linarith

/-- Pointwise shift stability for the fixed-level inner integral `f (s' * (1 - t - u) + δ)`. -/
lemma inner_fix_shift_le {a₁ b₁ a₂ b₂ s' δ M t l : ℝ} {f : ℝ → ℝ}
    (ha₁ : 1 / 5 ≤ a₁) (ha₂ : 1 / 5 ≤ a₂) (hb12 : b₁ + b₂ ≤ 4 / 5)
    (hs'2 : 2 < s') (h1_lo : 1 ≤ s' * (1 - b₁ - b₂)) (h3_hi : s' * (1 - a₁ - a₂) ≤ 3)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hM : 0 < M)
    (hf_mono : MonotoneOn f (Set.Icc 1 10))
    (hf_bd : ∀ x ∈ Set.Icc (1 : ℝ) 10, 0 ≤ f x ∧ f x ≤ M)
    (ht : t ∈ Set.Icc a₁ b₁) (hl_lo : a₂ ≤ l) (hl_hi : l ≤ b₂) :
    ∫ u in l..b₂, f (s' * (1 - t - u) + δ) / (u * (1 - t - u)) ≤
      (∫ u in l..b₂, f (s' * (1 - t - u)) / (u * (1 - t - u))) + 275 * M * δ := by
  have hsub0 := inner_fix_eq_sub f s' 0 t l b₂
  simp only [add_zero] at hsub0
  rw [inner_fix_eq_sub f s' δ t l b₂, hsub0]
  set A : ℝ := 1 - t - b₂
  set B : ℝ := 1 - t - l
  set δ' : ℝ := δ / s'
  have hAB : A ≤ B := by dsimp [A, B]; linarith
  have hA5 : 1 / 5 ≤ A := by dsimp [A]; linarith [ht.2, hb12]
  have hδ'0 : 0 < δ' := div_pos hδ0 (by linarith)
  have hδ'_le : δ' ≤ δ / 2 := by
    dsimp [δ']; exact div_le_div_of_nonneg_left hδ0.le (by norm_num) hs'2.le
  have hs'δ' : s' * δ' = δ := mul_div_cancel₀ δ (by linarith)
  have harg0 : ∀ v ∈ Set.Icc A (B + δ'), s' * v ∈ Set.Icc (1 : ℝ) 10 := fun v hv => by
    have h1 : s' * (1 - b₁ - b₂) ≤ s' * v :=
      mul_le_mul_of_nonneg_left (by dsimp [A] at hv; linarith [ht.2, hv.1]) (by linarith)
    have h2 : s' * v ≤ s' * (1 - a₁ - a₂) + δ := by
      have hB : B ≤ 1 - a₁ - a₂ := by dsimp [B]; linarith [ht.1, hl_lo]
      have h3 : s' * v ≤ s' * (B + δ') := mul_le_mul_of_nonneg_left hv.2 (by linarith)
      have h4 : s' * (B + δ') = s' * B + δ := by rw [mul_add, hs'δ']
      have h5 : s' * B ≤ s' * (1 - a₁ - a₂) := mul_le_mul_of_nonneg_left hB (by linarith)
      linarith
    exact ⟨by linarith, by linarith⟩
  have hint0 : ∀ c d : ℝ, A ≤ c → c ≤ d → d ≤ B →
      IntervalIntegrable (fun v => f (s' * v) / ((1 - t - v) * v)) volume c d := fun c d hc hcd hd => by
    have hmono : MonotoneOn (fun v => f (s' * v)) (Set.Icc c d) := fun x hx y hy hxy =>
      hf_mono (harg0 x ⟨hc.trans hx.1, (hx.2.trans hd).trans (by linarith)⟩)
        (harg0 y ⟨hc.trans hy.1, (hy.2.trans hd).trans (by linarith)⟩)
        (mul_le_mul_of_nonneg_left hxy (by linarith))
    have hcont : ContinuousOn (fun v => ((1 - t - v) * v)⁻¹) (Set.Icc c d) :=
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_id).inv₀ fun v hv => by
        change (1 - t - v) * v ≠ 0
        exact mul_ne_zero (by dsimp [B] at hd; linarith [hv.2, hd, hl_lo, ha₂])
          (by linarith [hc, hv.1, hA5])
    exact (intervalIntegrable_monotone_mul_continuousOn hcd hmono hcont).congr
      fun v _ => (div_eq_mul_inv _ _).symm
  have hRHS_nn : 0 ≤ ∫ v in A..B, f (s' * v) / ((1 - t - v) * v) :=
    intervalIntegral.integral_nonneg hAB fun v hv =>
      div_nonneg (hf_bd _ (harg0 v ⟨hv.1, hv.2.trans (by linarith)⟩)).1
        (mul_nonneg (by dsimp [B] at hv; linarith [hv.2, hl_lo, ha₂]) (by linarith [hv.1, hA5]))
  by_cases hshort : B - A ≤ δ'
  · have hint_δ : IntervalIntegrable (fun v => f (s' * v + δ) / ((1 - t - v) * v)) volume A B := by
      have hmono : MonotoneOn (fun v => f (s' * v + δ)) (Set.Icc A B) := fun x hx y hy hxy => by
        have hx' : s' * x + δ = s' * (x + δ') := by rw [mul_add, hs'δ']
        have hy' : s' * y + δ = s' * (y + δ') := by rw [mul_add, hs'δ']
        change f (s' * x + δ) ≤ f (s' * y + δ)
        rw [hx', hy']
        exact hf_mono (harg0 (x + δ') ⟨by linarith [hx.1], by linarith [hx.2]⟩)
          (harg0 (y + δ') ⟨by linarith [hy.1], by linarith [hy.2]⟩)
          (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      have hcont : ContinuousOn (fun v => ((1 - t - v) * v)⁻¹) (Set.Icc A B) :=
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_id).inv₀ fun v hv => by
          change (1 - t - v) * v ≠ 0
          exact mul_ne_zero (by dsimp [B] at hv; linarith [hv.2, hl_lo, ha₂])
            (by linarith [hv.1, hA5])
      exact (intervalIntegrable_monotone_mul_continuousOn hAB hmono hcont).congr
        fun v _ => (div_eq_mul_inv _ _).symm
    have hle : ∫ v in A..B, f (s' * v + δ) / ((1 - t - v) * v) ≤ ∫ _v in A..B, 25 * M :=
      intervalIntegral.integral_mono_on hAB hint_δ intervalIntegrable_const fun v hv => by
        have harg : s' * v + δ ∈ Set.Icc (1 : ℝ) 10 := by
          rw [show s' * v + δ = s' * (v + δ') by rw [mul_add, hs'δ']]
          exact harg0 (v + δ') ⟨by linarith [hv.1], by linarith [hv.2]⟩
        have hfv := hf_bd _ harg
        have h1 : 1 / 5 ≤ 1 - t - v := by dsimp [B] at hv; linarith [hv.2, hl_lo, ha₂]
        have h2 : 1 / 5 ≤ v := hA5.trans hv.1
        calc f (s' * v + δ) / ((1 - t - v) * v)
            ≤ M / (1 / 25) := div_le_div₀ hM.le hfv.2 (by norm_num) (by nlinarith)
          _ = 25 * M := by ring
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hmul : (B - A) * (25 * M) ≤ δ' * (25 * M) :=
      mul_le_mul_of_nonneg_right hshort (by positivity)
    linarith [show δ' * (25 * M) ≤ 275 * M * δ by nlinarith only [hδ'_le, hδ0, hM]]
  · push Not at hshort
    have hcomp : ∫ v in A..B, f (s' * v + δ) / ((1 - t - v) * v) =
        ∫ v in (A + δ')..(B + δ'), f (s' * v) / ((1 - t - v + δ') * (v - δ')) := by
      have h := intervalIntegral.integral_comp_add_right
        (fun v : ℝ => f (s' * v) / ((1 - t - v + δ') * (v - δ'))) δ' (a := A) (b := B)
      rw [← h]
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [mul_add, hs'δ']
      congr 1; ring
    rw [hcomp]
    have hint_sh : ∀ c d : ℝ, A + δ' ≤ c → c ≤ d → d ≤ B + δ' →
        IntervalIntegrable (fun v => f (s' * v) / ((1 - t - v + δ') * (v - δ'))) volume c d :=
      fun c d hc hcd hd => by
        have hmono : MonotoneOn (fun v => f (s' * v)) (Set.Icc c d) := fun x hx y hy hxy =>
          hf_mono (harg0 x ⟨by linarith [hc, hx.1], hx.2.trans hd⟩)
            (harg0 y ⟨by linarith [hc, hy.1], hy.2.trans hd⟩)
            (mul_le_mul_of_nonneg_left hxy (by linarith))
        have hcont : ContinuousOn (fun v => ((1 - t - v + δ') * (v - δ'))⁻¹) (Set.Icc c d) :=
          (((continuousOn_const.sub continuousOn_id).add continuousOn_const).mul
            (continuousOn_id.sub continuousOn_const)).inv₀ fun v hv => by
              change (1 - t - v + δ') * (v - δ') ≠ 0
              exact mul_ne_zero (by dsimp [B] at hd; linarith [hv.2, hd, hl_lo, ha₂])
                (by linarith [hc, hv.1, hA5])
        exact (intervalIntegrable_monotone_mul_continuousOn hcd hmono hcont).congr
          fun v _ => (div_eq_mul_inv _ _).symm
    have hsplit : (∫ v in (A + δ')..(B + δ'), f (s' * v) / ((1 - t - v + δ') * (v - δ'))) =
        (∫ v in (A + δ')..B, f (s' * v) / ((1 - t - v + δ') * (v - δ'))) +
        ∫ v in B..(B + δ'), f (s' * v) / ((1 - t - v + δ') * (v - δ')) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_sh (A + δ') B le_rfl (by linarith) (by linarith))
        (hint_sh B (B + δ') (by linarith) (by linarith) le_rfl)).symm
    have hpart1 : ∫ v in (A + δ')..B, f (s' * v) / ((1 - t - v + δ') * (v - δ')) ≤
        (∫ v in (A + δ')..B, f (s' * v) / ((1 - t - v) * v)) + 250 * M * δ' := by
      have hmono := intervalIntegral.integral_mono_on (by linarith : A + δ' ≤ B)
        (hint_sh (A + δ') B le_rfl (by linarith) (by linarith))
        ((hint0 (A + δ') B (by linarith) (by linarith) le_rfl).add intervalIntegrable_const)
        (fun v hv => by
          have hfv := hf_bd _ (harg0 v ⟨by linarith [hv.1], hv.2.trans (by linarith)⟩)
          have h1tv : 1 / 5 ≤ 1 - t - v := by dsimp [B] at hv; linarith [hv.2, hl_lo, ha₂]
          have hv5 : 1 / 5 ≤ v := by linarith [hv.1, hA5]
          have hvδ : 1 / 10 ≤ v - δ' := by linarith [hv.1, hA5]
          have hstep1 : f (s' * v) / ((1 - t - v + δ') * (v - δ')) ≤
              f (s' * v) / ((1 - t - v) * (v - δ')) :=
            div_le_div_of_nonneg_left hfv.1 (mul_pos (by linarith) (by linarith))
              (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
          have hdiff : 1 / (v - δ') - 1 / v ≤ 50 * δ' := by
            rw [show 1 / (v - δ') - 1 / v = δ' / ((v - δ') * v) by
              field_simp [show v - δ' ≠ 0 by linarith, show v ≠ 0 by linarith]; ring]
            calc δ' / ((v - δ') * v) ≤ δ' / (1 / 50) :=
                  div_le_div_of_nonneg_left hδ'0.le (by norm_num) (by nlinarith)
              _ = 50 * δ' := by ring
          have hstep2 : f (s' * v) / ((1 - t - v) * (v - δ')) - f (s' * v) / ((1 - t - v) * v) ≤
              250 * M * δ' := by
            have hrew : f (s' * v) / ((1 - t - v) * (v - δ')) - f (s' * v) / ((1 - t - v) * v) =
                (f (s' * v) / (1 - t - v)) * (1 / (v - δ') - 1 / v) := by
              simp only [div_eq_mul_inv, mul_inv]; ring
            rw [hrew]
            have hq : f (s' * v) / (1 - t - v) ≤ 5 * M := by
              calc _ ≤ M / (1 / 5) := div_le_div₀ hM.le hfv.2 (by norm_num) h1tv
                _ = 5 * M := by ring
            have hdn : 0 ≤ 1 / (v - δ') - 1 / v := by
              have : 1 / v ≤ 1 / (v - δ') := one_div_le_one_div_of_le (by linarith) (by linarith)
              linarith
            calc _ ≤ (5 * M) * (50 * δ') := mul_le_mul hq hdiff hdn (by positivity)
              _ = 250 * M * δ' := by ring
          change f (s' * v) / ((1 - t - v + δ') * (v - δ')) ≤
            f (s' * v) / ((1 - t - v) * v) + 250 * M * δ'
          linarith)
      rw [intervalIntegral.integral_add (hint0 (A + δ') B (by linarith) (by linarith) le_rfl)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlen : B - (A + δ') ≤ 1 := by dsimp [A, B]; linarith [ha₁, ht.1, ht.2, hl_lo, ha₂, hb12, hδ'0]
      have hmul : (B - (A + δ')) * (250 * M * δ') ≤ 1 * (250 * M * δ') :=
        mul_le_mul_of_nonneg_right hlen (by positivity)
      linarith
    have hpart1_ext : ∫ v in (A + δ')..B, f (s' * v) / ((1 - t - v) * v) ≤
        ∫ v in A..B, f (s' * v) / ((1 - t - v) * v) := by
      have hsp := (intervalIntegral.integral_add_adjacent_intervals
        (hint0 A (A + δ') le_rfl (by linarith) (by linarith))
        (hint0 (A + δ') B (by linarith) (by linarith) le_rfl)).symm
      have hnn : 0 ≤ ∫ v in A..(A + δ'), f (s' * v) / ((1 - t - v) * v) :=
        intervalIntegral.integral_nonneg (by linarith) fun v hv =>
          div_nonneg (hf_bd _ (harg0 v ⟨hv.1, by linarith [hv.2]⟩)).1
            (mul_nonneg (by dsimp [B] at hshort; linarith [hv.2, hl_lo, ha₂])
              (by linarith [hv.1, hA5]))
      linarith
    have hpart2 : ∫ v in B..(B + δ'), f (s' * v) / ((1 - t - v + δ') * (v - δ')) ≤
        25 * M * δ' := by
      have hmono := intervalIntegral.integral_mono_on (by linarith : B ≤ B + δ')
        (hint_sh B (B + δ') (by linarith) (by linarith) le_rfl) intervalIntegrable_const
        fun v hv => by
          have hfv := hf_bd _ (harg0 v ⟨by linarith [hv.1], hv.2⟩)
          have h1 : 1 / 5 ≤ 1 - t - v + δ' := by dsimp [B] at hv; linarith [hv.2, hl_lo, ha₂]
          have h2 : 1 / 5 ≤ v - δ' := by linarith [hv.1, hshort, hA5]
          calc f (s' * v) / ((1 - t - v + δ') * (v - δ'))
              ≤ M / (1 / 25) := div_le_div₀ hM.le hfv.2 (by norm_num) (by nlinarith)
            _ = 25 * M := by ring
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    have hbound : 275 * M * δ' ≤ 275 * M * δ := by nlinarith only [hδ'_le, hδ0, hM]
    linarith

/-- Affine substitution `w = (1 - t - u) / t` for variable-level two-prime inner integrals. -/
lemma inner_var_eq_sub (f : ℝ → ℝ) (δ : ℝ) {t : ℝ} (ht : 0 < t) (l b₂ : ℝ) :
    ∫ u in l..b₂, f ((1 - t - u) / t + δ) / (u * (1 - t - u)) =
      ∫ w in ((1 - t - b₂) / t)..((1 - t - l) / t), f (w + δ) / (w * (1 - t * (1 + w))) := by
  have h1 := intervalIntegral.integral_comp_sub_left
    (fun y : ℝ => f (y / t + δ) / ((1 - t - y) * y)) (1 - t) (a := l) (b := b₂)
  have hstep1 : ∫ u in l..b₂, f ((1 - t - u) / t + δ) / (u * (1 - t - u)) =
      ∫ y in (1 - t - b₂)..(1 - t - l), f (y / t + δ) / ((1 - t - y) * y) := by
    rw [← h1]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have heq : 1 - t - (1 - t - u) = u := by ring
    rw [heq]
  rw [hstep1]
  have h2 := intervalIntegral.integral_comp_mul_left
    (fun y : ℝ => f (y / t + δ) / ((1 - t - y) * y)) (c := t)
    (a := (1 - t - b₂) / t) (b := (1 - t - l) / t) ht.ne'
  rw [mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ ht.ne', smul_eq_mul] at h2
  have h3 : t * ∫ w in ((1 - t - b₂) / t)..((1 - t - l) / t),
      f (t * w / t + δ) / ((1 - t - t * w) * (t * w)) =
      ∫ y in (1 - t - b₂)..(1 - t - l), f (y / t + δ) / ((1 - t - y) * y) := by
    rw [h2, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  rw [← h3, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun w _ => ?_
  rw [mul_div_cancel_left₀ w ht.ne']
  have hden : 1 - t - t * w = 1 - t * (1 + w) := by ring
  rw [hden]
  field_simp [ht.ne']

/-- Continuity of the variable-level inner integral `t ↦ ∫ u in (l t)..b₂, ...` on `[a₁, b₁]`
for any `1`-Lipschitz lower limit `l` (covering both `l t = a₂` and `l t = t`). -/
lemma inner_var_continuousOn {a₁ b₁ a₂ b₂ δ M : ℝ} {f l : ℝ → ℝ}
    (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ ≤ b₁) (ha₂ : 1 / 5 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb12 : b₁ + b₂ ≤ 4 / 5)
    (h1_lo : 1 ≤ (1 - b₁ - b₂) / b₁) (h3_hi : (1 - a₁ - a₂) / a₁ ≤ 3)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) (hM : 0 < M)
    (hf_mono : MonotoneOn f (Set.Icc 1 10))
    (hf_bd : ∀ x ∈ Set.Icc (1 : ℝ) 10, 0 ≤ f x ∧ f x ≤ M)
    (hl_lip : ∀ t₁ t₂, |l t₁ - l t₂| ≤ |t₁ - t₂|)
    (hl_lo : ∀ t ∈ Set.Icc a₁ b₁, a₂ ≤ l t) (hl_hi : ∀ t ∈ Set.Icc a₁ b₁, l t ≤ b₂) :
    ContinuousOn
      (fun t => ∫ u in (l t)..b₂, f ((1 - t - u) / t + δ) / (u * (1 - t - u))) (Set.Icc a₁ b₁) := by
  rw [Metric.continuousOn_iff]
  intro t₁ ht₁ ε hε
  refine ⟨min (1 / 40) (ε / (2500 * M)), lt_min (by norm_num) (by positivity), fun t₂ ht₂ hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hd_40 : |t₂ - t₁| < 1 / 40 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hd_eps : |t₂ - t₁| < ε / (2500 * M) := lt_of_lt_of_le hdist (min_le_right _ _)
  have ht₁_pos : 0 < t₁ := by linarith [ha₁, ht₁.1]
  have ht₂_pos : 0 < t₂ := by linarith [ha₁, ht₂.1]
  rw [inner_var_eq_sub f δ ht₁_pos, inner_var_eq_sub f δ ht₂_pos]
  set A₁ : ℝ := (1 - t₁ - b₂) / t₁
  set B₁ : ℝ := (1 - t₁ - l t₁) / t₁
  set A₂ : ℝ := (1 - t₂ - b₂) / t₂
  set B₂ : ℝ := (1 - t₂ - l t₂) / t₂
  set w_lo : ℝ := min A₁ A₂
  set w_hi : ℝ := max B₁ B₂
  have hA₁B₁ : A₁ ≤ B₁ := div_le_div_of_nonneg_right (by linarith [hl_hi t₁ ht₁]) ht₁_pos.le
  have hA₂B₂ : A₂ ≤ B₂ := div_le_div_of_nonneg_right (by linarith [hl_hi t₂ ht₂]) ht₂_pos.le
  have hA_ge1 : ∀ t ∈ Set.Icc a₁ b₁, 1 ≤ (1 - t - b₂) / t := fun t ht => by
    have ht_p : 0 < t := by linarith [ha₁, ht.1]
    have h1 : (1 - b₁ - b₂) / b₁ ≤ (1 - t - b₂) / t := by
      rw [div_le_div_iff₀ (by linarith) ht_p]
      have hnb : 0 ≤ 1 - b₂ := by linarith [ha₁, hb12]
      nlinarith only [ht.2, hnb]
    exact h1_lo.trans h1
  have hB_le3 : ∀ t ∈ Set.Icc a₁ b₁, (1 - t - l t) / t ≤ 3 := fun t ht => by
    have ht_p : 0 < t := by linarith [ha₁, ht.1]
    have h1 : (1 - t - l t) / t ≤ (1 - a₁ - a₂) / a₁ := by
      rw [div_le_div_iff₀ ht_p (by linarith)]
      have hna : 0 ≤ 1 - a₂ := by linarith [ha₁, hab₁, hab₂, hb12]
      have hlt : a₂ ≤ l t := hl_lo t ht
      nlinarith only [ht.1, hna, hlt, ha₁]
    exact h1.trans h3_hi
  have hw_lo_ge1 : 1 ≤ w_lo := le_min (hA_ge1 t₁ ht₁) (hA_ge1 t₂ ht₂)
  have hw_hi_le3 : w_hi ≤ 3 := max_le (hB_le3 t₁ ht₁) (hB_le3 t₂ ht₂)
  have hw_arg : ∀ w ∈ Set.Icc w_lo w_hi, w + δ ∈ Set.Icc (1 : ℝ) 10 := fun w hw =>
    ⟨by linarith [hw_lo_ge1, hw.1], by linarith [hw_hi_le3, hw.2]⟩
  have hden1 : ∀ w ∈ Set.Icc A₁ B₁, 1 / 5 ≤ 1 - t₁ * (1 + w) := fun w hw => by
    have h1 : t₁ * w ≤ 1 - t₁ - l t₁ := by have := (le_div_iff₀ ht₁_pos).mp hw.2; linarith
    linarith [ha₂, hl_lo t₁ ht₁]
  have hden2 : ∀ w ∈ Set.Icc w_lo w_hi, 1 / 10 ≤ 1 - t₂ * (1 + w) := fun w hw => by
    have hw_le : w ≤ B₁ ∨ w ≤ B₂ := by
      rcases le_total B₁ B₂ with h | h
      · right; rw [show w_hi = B₂ from max_eq_right h] at hw; exact hw.2
      · left; rw [show w_hi = B₁ from max_eq_left h] at hw; exact hw.2
    rcases hw_le with h1 | h2
    · have ht1w : 1 / 5 ≤ 1 - t₁ * (1 + w) := by
        have : t₁ * w ≤ 1 - t₁ - l t₁ := by
          have := (le_div_iff₀ ht₁_pos).mp h1; linarith
        linarith [ha₂, hl_lo t₁ ht₁]
      have hw4 : 1 + w ≤ 4 := by linarith [hw.2, hw_hi_le3]
      have hw0 : 0 ≤ 1 + w := by linarith [hw.1, hw_lo_ge1]
      have htd := (abs_lt.mp hd_40).2
      nlinarith only [ht1w, hw4, hw0, htd]
    · have : t₂ * w ≤ 1 - t₂ - l t₂ := by
        have := (le_div_iff₀ ht₂_pos).mp h2; linarith
      linarith [ha₂, hl_lo t₂ ht₂]
  let h₁ : ℝ → ℝ := fun w => f (w + δ) / (w * (1 - t₁ * (1 + w)))
  let h₂ : ℝ → ℝ := fun w => f (w + δ) / (w * (1 - t₂ * (1 + w)))
  have hint_h₁ : IntervalIntegrable h₁ volume A₁ B₁ := by
    have hmono : MonotoneOn (fun w => f (w + δ)) (Set.Icc A₁ B₁) := fun x hx y hy hxy =>
      hf_mono (hw_arg x ⟨(min_le_left _ _).trans hx.1, hx.2.trans (le_max_left _ _)⟩)
        (hw_arg y ⟨(min_le_left _ _).trans hy.1, hy.2.trans (le_max_left _ _)⟩)
        (by linarith)
    have hcont : ContinuousOn (fun w => (w * (1 - t₁ * (1 + w)))⁻¹) (Set.Icc A₁ B₁) :=
      (continuousOn_id.mul (continuousOn_const.sub (continuousOn_const.mul
        (continuousOn_const.add continuousOn_id)))).inv₀ fun w hw => by
        change w * (1 - t₁ * (1 + w)) ≠ 0
        exact mul_ne_zero (by linarith [hw_lo_ge1, min_le_left A₁ A₂, hw.1])
          (by linarith [hden1 w hw])
    exact (intervalIntegrable_monotone_mul_continuousOn hA₁B₁ hmono hcont).congr
      fun w _ => (div_eq_mul_inv _ _).symm
  have hint_h₂_full : IntervalIntegrable h₂ volume w_lo w_hi := by
    have hlo_hi : w_lo ≤ w_hi := (min_le_left _ _).trans (hA₁B₁.trans (le_max_left _ _))
    have hmono : MonotoneOn (fun w => f (w + δ)) (Set.Icc w_lo w_hi) := fun x hx y hy hxy =>
      hf_mono (hw_arg x hx) (hw_arg y hy) (by linarith)
    have hcont : ContinuousOn (fun w => (w * (1 - t₂ * (1 + w)))⁻¹) (Set.Icc w_lo w_hi) :=
      (continuousOn_id.mul (continuousOn_const.sub (continuousOn_const.mul
        (continuousOn_const.add continuousOn_id)))).inv₀ fun w hw => by
        change w * (1 - t₂ * (1 + w)) ≠ 0
        exact mul_ne_zero (by linarith [hw_lo_ge1, hw.1]) (by linarith [hden2 w hw])
    exact (intervalIntegrable_monotone_mul_continuousOn hlo_hi hmono hcont).congr
      fun w _ => (div_eq_mul_inv _ _).symm
  have hint_h₂ : ∀ c d : ℝ, w_lo ≤ c → c ≤ w_hi → w_lo ≤ d → d ≤ w_hi →
      IntervalIntegrable h₂ volume c d := fun c d hc1 hc2 hd1 hd2 =>
    hint_h₂_full.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hc1 hc2)
      (Set.mem_uIcc_of_le hd1 hd2))
  have hpart1 : |(∫ w in A₁..B₁, h₂ w) - ∫ w in A₁..B₁, h₁ w| ≤ 400 * M * |t₂ - t₁| := by
    rw [← intervalIntegral.integral_sub
      (hint_h₂ A₁ B₁ (min_le_left _ _) (hA₁B₁.trans (le_max_left _ _))
        ((min_le_left _ _).trans hA₁B₁) (le_max_left _ _)) hint_h₁]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := 200 * M * |t₂ - t₁|)
      (f := fun w => h₂ w - h₁ w) (a := A₁) (b := B₁) (fun w hw => by
        rw [Set.uIoc_of_le hA₁B₁] at hw
        have hw_Icc : w ∈ Set.Icc A₁ B₁ := ⟨hw.1.le, hw.2⟩
        have hw_big : w ∈ Set.Icc w_lo w_hi :=
          ⟨(min_le_left _ _).trans hw_Icc.1, hw_Icc.2.trans (le_max_left _ _)⟩
        have hf_w := hf_bd _ (hw_arg w hw_big)
        have hd1 := hden1 w hw_Icc
        have hd2 := hden2 w hw_big
        have hd1p : 0 < 1 - t₁ * (1 + w) := by linarith
        have hd2p : 0 < 1 - t₂ * (1 + w) := by linarith
        have hw1 : 1 ≤ w := hw_lo_ge1.trans hw_big.1
        have hw4 : 1 + w ≤ 4 := by linarith [hw_big.2, hw_hi_le3]
        have hrew : h₂ w - h₁ w =
            (f (w + δ) / w) * (((t₂ - t₁) * (1 + w)) /
              ((1 - t₂ * (1 + w)) * (1 - t₁ * (1 + w)))) := by
          dsimp [h₁, h₂]
          rw [div_sub_div _ _ (mul_ne_zero (by linarith) hd2p.ne')
            (mul_ne_zero (by linarith) hd1p.ne')]
          field_simp [show w ≠ 0 by linarith, hd1p.ne', hd2p.ne']
          ring
        rw [Real.norm_eq_abs, hrew, abs_mul, abs_div, abs_div, abs_mul, abs_of_nonneg hf_w.1,
          abs_of_pos (by linarith : 0 < w), abs_of_pos (by linarith : 0 < 1 + w),
          abs_of_pos (mul_pos hd2p hd1p)]
        have h1 : f (w + δ) / w ≤ M := (div_le_self hf_w.1 hw1).trans hf_w.2
        have h2 : |t₂ - t₁| * (1 + w) / ((1 - t₂ * (1 + w)) * (1 - t₁ * (1 + w))) ≤
            200 * |t₂ - t₁| := by
          calc _ ≤ (|t₂ - t₁| * 4) / (1 / 50) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hw4 (abs_nonneg _))
                  (by norm_num) (by nlinarith)
            _ = 200 * |t₂ - t₁| := by ring
        calc (f (w + δ) / w) * (|t₂ - t₁| * (1 + w) / ((1 - t₂ * (1 + w)) * (1 - t₁ * (1 + w))))
            ≤ M * (200 * |t₂ - t₁|) := mul_le_mul h1 h2 (by positivity) hM.le
          _ = 200 * M * |t₂ - t₁| := by ring)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hA₁B₁)] at hnorm
    have hlen : B₁ - A₁ ≤ 2 := by
      have := hA_ge1 t₁ ht₁; have := hB_le3 t₁ ht₁; linarith
    have hmul := mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ 200 * M * |t₂ - t₁|)
    linarith
  have hpart2 : |(∫ w in A₂..B₂, h₂ w) - ∫ w in A₁..B₁, h₂ w| ≤ 1000 * M * |t₂ - t₁| := by
    have hA₁_m : w_lo ≤ A₁ ∧ A₁ ≤ w_hi := ⟨min_le_left _ _, hA₁B₁.trans (le_max_left _ _)⟩
    have hB₁_m : w_lo ≤ B₁ ∧ B₁ ≤ w_hi := ⟨(min_le_left _ _).trans hA₁B₁, le_max_left _ _⟩
    have hA₂_m : w_lo ≤ A₂ ∧ A₂ ≤ w_hi := ⟨min_le_right _ _, hA₂B₂.trans (le_max_right _ _)⟩
    have hB₂_m : w_lo ≤ B₂ ∧ B₂ ≤ w_hi := ⟨(min_le_right _ _).trans hA₂B₂, le_max_right _ _⟩
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_h₂ A₂ A₁ hA₂_m.1 hA₂_m.2 hA₁_m.1 hA₁_m.2)
      (hint_h₂ A₁ B₂ hA₁_m.1 hA₁_m.2 hB₂_m.1 hB₂_m.2)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_h₂ A₁ B₁ hA₁_m.1 hA₁_m.2 hB₁_m.1 hB₁_m.2)
      (hint_h₂ B₁ B₂ hB₁_m.1 hB₁_m.2 hB₂_m.1 hB₂_m.2)
    have hdiff_eq' : (∫ w in A₂..B₂, h₂ w) - ∫ w in A₁..B₁, h₂ w =
        (∫ w in A₂..A₁, h₂ w) + ∫ w in B₁..B₂, h₂ w := by linarith
    rw [hdiff_eq']
    have hbd_h₂ : ∀ w ∈ Set.Icc w_lo w_hi, ‖h₂ w‖ ≤ 10 * M := fun w hw => by
      have hf_w := hf_bd _ (hw_arg w hw)
      have hd2 := hden2 w hw
      have hw1 : 1 ≤ w := hw_lo_ge1.trans hw.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hf_w.1 (mul_nonneg (by linarith) (by linarith)))]
      calc f (w + δ) / (w * (1 - t₂ * (1 + w)))
          ≤ M / (1 / 10) := div_le_div₀ hM.le hf_w.2 (by norm_num) (by nlinarith)
        _ = 10 * M := by ring
    have hn1 : |∫ w in A₂..A₁, h₂ w| ≤ 10 * M * |A₁ - A₂| := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := A₂) (b := A₁) (f := h₂)
        (C := 10 * M) (fun w hw => hbd_h₂ w (Set.uIcc_subset_Icc hA₂_m hA₁_m (Set.uIoc_subset_uIcc hw)))
      rwa [Real.norm_eq_abs] at h
    have hn2 : |∫ w in B₁..B₂, h₂ w| ≤ 10 * M * |B₂ - B₁| := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := B₁) (b := B₂) (f := h₂)
        (C := 10 * M) (fun w hw => hbd_h₂ w (Set.uIcc_subset_Icc hB₁_m hB₂_m (Set.uIoc_subset_uIcc hw)))
      rwa [Real.norm_eq_abs] at h
    have ht12_ge : 1 / 25 ≤ t₁ * t₂ := by nlinarith [ha₁, ht₁.1, ht₂.1]
    have hA_dist : |A₁ - A₂| ≤ 25 * |t₂ - t₁| := by
      have hrew : A₁ - A₂ = (1 - b₂) * (t₂ - t₁) / (t₁ * t₂) := by
        dsimp [A₁, A₂]; field_simp [ht₁_pos.ne', ht₂_pos.ne']; ring
      rw [hrew, abs_div, abs_mul, abs_of_pos (mul_pos ht₁_pos ht₂_pos),
        abs_of_nonneg (by linarith [ha₁, hab₁, hb12] : 0 ≤ 1 - b₂)]
      calc (1 - b₂) * |t₂ - t₁| / (t₁ * t₂)
          ≤ (1 * |t₂ - t₁|) / (1 / 25) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right (by linarith [ha₂, hab₂]) (abs_nonneg _))
              (by norm_num) ht12_ge
        _ = 25 * |t₂ - t₁| := by ring
    have hB_dist : |B₂ - B₁| ≤ 50 * |t₂ - t₁| := by
      have hrew : B₂ - B₁ = ((1 - l t₁) * (t₁ - t₂) + t₁ * (l t₁ - l t₂)) / (t₁ * t₂) := by
        dsimp [B₁, B₂]; field_simp [ht₁_pos.ne', ht₂_pos.ne']; ring
      rw [hrew, abs_div, abs_of_pos (mul_pos ht₁_pos ht₂_pos)]
      have hnum : |(1 - l t₁) * (t₁ - t₂) + t₁ * (l t₁ - l t₂)| ≤ 2 * |t₂ - t₁| := by
        have htri := abs_add_le ((1 - l t₁) * (t₁ - t₂)) (t₁ * (l t₁ - l t₂))
        rw [abs_mul, abs_mul,
          abs_of_nonneg (by linarith [ha₁, hab₁, hb12, hl_hi t₁ ht₁] : 0 ≤ 1 - l t₁),
          abs_of_pos ht₁_pos, abs_sub_comm t₁ t₂, abs_sub_comm (l t₁) (l t₂)] at htri
        have h1 : (1 - l t₁) * |t₂ - t₁| ≤ 1 * |t₂ - t₁| :=
          mul_le_mul_of_nonneg_right (by linarith [ha₂, hl_lo t₁ ht₁]) (abs_nonneg _)
        have h2 : t₁ * |l t₂ - l t₁| ≤ 1 * |t₂ - t₁| :=
          mul_le_mul (by linarith [ht₁.2, ha₂, hab₂, hb12]) (hl_lip t₂ t₁) (abs_nonneg _) zero_le_one
        linarith
      calc _ ≤ (2 * |t₂ - t₁|) / (1 / 25) := div_le_div₀ (by positivity) hnum (by norm_num) ht12_ge
        _ = 50 * |t₂ - t₁| := by ring
    have htri := abs_add_le (∫ w in A₂..A₁, h₂ w) (∫ w in B₁..B₂, h₂ w)
    have h10a := mul_le_mul_of_nonneg_left hA_dist (by positivity : 0 ≤ 10 * M)
    have h10b := mul_le_mul_of_nonneg_left hB_dist (by positivity : 0 ≤ 10 * M)
    have h750 : 10 * M * (25 * |t₂ - t₁|) + 10 * M * (50 * |t₂ - t₁|) = 750 * M * |t₂ - t₁| := by ring
    have hnn : 0 ≤ M * |t₂ - t₁| := mul_nonneg hM.le (abs_nonneg _)
    linarith
  have htri : |(∫ w in A₂..B₂, h₂ w) - ∫ w in A₁..B₁, h₁ w| ≤
      |(∫ w in A₂..B₂, h₂ w) - ∫ w in A₁..B₁, h₂ w| +
      |(∫ w in A₁..B₁, h₂ w) - ∫ w in A₁..B₁, h₁ w| := by
    have h := abs_add_le ((∫ w in A₂..B₂, h₂ w) - ∫ w in A₁..B₁, h₂ w)
      ((∫ w in A₁..B₁, h₂ w) - ∫ w in A₁..B₁, h₁ w)
    rwa [sub_add_sub_cancel] at h
  have hlt : 2500 * M * |t₂ - t₁| < ε := by
    have h1 := mul_lt_mul_of_pos_left hd_eps (by positivity : 0 < 2500 * M)
    rwa [mul_div_cancel₀ _ (by positivity : 2500 * M ≠ 0)] at h1
  linarith [show 400 * M * |t₂ - t₁| + 1000 * M * |t₂ - t₁| ≤ 2500 * M * |t₂ - t₁| by
    have := mul_nonneg hM.le (abs_nonneg (t₂ - t₁)); linarith]

/-- Pointwise shift stability for the variable-level inner integral `f ((1 - t - u) / t + δ)`. -/
lemma inner_var_shift_le {a₁ b₁ a₂ b₂ δ M t l : ℝ} {f : ℝ → ℝ}
    (ha₁ : 1 / 5 ≤ a₁) (ha₂ : 1 / 5 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb12 : b₁ + b₂ ≤ 4 / 5)
    (h1_lo : 1 ≤ (1 - b₁ - b₂) / b₁) (h3_hi : (1 - a₁ - a₂) / a₁ ≤ 3)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hM : 0 < M)
    (hf_mono : MonotoneOn f (Set.Icc 1 10))
    (hf_bd : ∀ x ∈ Set.Icc (1 : ℝ) 10, 0 ≤ f x ∧ f x ≤ M)
    (ht : t ∈ Set.Icc a₁ b₁) (hl_lo : a₂ ≤ l) (hl_hi : l ≤ b₂) :
    ∫ u in l..b₂, f ((1 - t - u) / t + δ) / (u * (1 - t - u)) ≤
      (∫ u in l..b₂, f ((1 - t - u) / t) / (u * (1 - t - u))) + 15 * M * δ := by
  have ht_pos : 0 < t := by linarith [ha₁, ht.1]
  have hsub0 := inner_var_eq_sub f 0 ht_pos l b₂
  simp only [add_zero] at hsub0
  rw [inner_var_eq_sub f δ ht_pos l b₂, hsub0]
  set A : ℝ := (1 - t - b₂) / t
  set B : ℝ := (1 - t - l) / t
  have hAB : A ≤ B := div_le_div_of_nonneg_right (by linarith) ht_pos.le
  have hA1 : 1 ≤ A := by
    have h1 : (1 - b₁ - b₂) / b₁ ≤ A := by
      dsimp [A]; rw [div_le_div_iff₀ (by linarith [ht.1, ht.2, ha₁]) ht_pos]
      have hnb : 0 ≤ 1 - b₂ := by linarith [ha₁, ht.1, ht.2, hb12]
      nlinarith only [ht.2, hnb]
    exact h1_lo.trans h1
  have hB3 : B ≤ 3 := by
    have h1 : B ≤ (1 - a₁ - a₂) / a₁ := by
      dsimp [B]; rw [div_le_div_iff₀ ht_pos (by linarith)]
      have hna : 0 ≤ 1 - a₂ := by linarith [ha₁, ht.1, ht.2, hab₂, hb12]
      nlinarith only [ht.1, hna, hl_lo, ha₁]
    exact h1.trans h3_hi
  have hden0 : ∀ w ≤ B, 1 / 5 ≤ 1 - t * (1 + w) := fun w hw => by
    have : t * w ≤ 1 - t - l := by have := (le_div_iff₀ ht_pos).mp hw; linarith
    linarith [ha₂, hl_lo]
  have hint0 : ∀ c d : ℝ, A ≤ c → c ≤ d → d ≤ B →
      IntervalIntegrable (fun w => f w / (w * (1 - t * (1 + w)))) volume c d := fun c d hc hcd hd => by
    have hmono : MonotoneOn f (Set.Icc c d) :=
      hf_mono.mono fun w hw => ⟨by linarith [hA1, hc, hw.1], by linarith [hB3, hd, hw.2]⟩
    have hcont : ContinuousOn (fun w => (w * (1 - t * (1 + w)))⁻¹) (Set.Icc c d) :=
      (continuousOn_id.mul (continuousOn_const.sub (continuousOn_const.mul
        (continuousOn_const.add continuousOn_id)))).inv₀ fun w hw => by
        change w * (1 - t * (1 + w)) ≠ 0
        exact mul_ne_zero (by linarith [hA1, hc, hw.1]) (by linarith [hden0 w (hw.2.trans hd)])
    exact (intervalIntegrable_monotone_mul_continuousOn hcd hmono hcont).congr
      fun w _ => (div_eq_mul_inv _ _).symm
  have hRHS_nn : 0 ≤ ∫ w in A..B, f w / (w * (1 - t * (1 + w))) :=
    intervalIntegral.integral_nonneg hAB fun w hw =>
      div_nonneg (hf_bd w ⟨by linarith [hA1, hw.1], by linarith [hB3, hw.2]⟩).1
        (mul_nonneg (by linarith [hA1, hw.1]) (by linarith [hden0 w hw.2]))
  by_cases hshort : B - A ≤ δ
  · have hint_δ : IntervalIntegrable (fun w => f (w + δ) / (w * (1 - t * (1 + w)))) volume A B := by
      have hmono : MonotoneOn (fun w => f (w + δ)) (Set.Icc A B) := fun x hx y hy hxy =>
        hf_mono ⟨by linarith [hA1, hx.1], by linarith [hB3, hx.2]⟩
          ⟨by linarith [hA1, hy.1], by linarith [hB3, hy.2]⟩ (by linarith)
      have hcont : ContinuousOn (fun w => (w * (1 - t * (1 + w)))⁻¹) (Set.Icc A B) :=
        (continuousOn_id.mul (continuousOn_const.sub (continuousOn_const.mul
          (continuousOn_const.add continuousOn_id)))).inv₀ fun w hw => by
          change w * (1 - t * (1 + w)) ≠ 0
          exact mul_ne_zero (by linarith [hA1, hw.1]) (by linarith [hden0 w hw.2])
      exact (intervalIntegrable_monotone_mul_continuousOn hAB hmono hcont).congr
        fun w _ => (div_eq_mul_inv _ _).symm
    have hle : ∫ w in A..B, f (w + δ) / (w * (1 - t * (1 + w))) ≤ ∫ _w in A..B, 5 * M :=
      intervalIntegral.integral_mono_on hAB hint_δ intervalIntegrable_const fun w hw => by
        have hfw := hf_bd (w + δ) ⟨by linarith [hA1, hw.1], by linarith [hB3, hw.2]⟩
        calc f (w + δ) / (w * (1 - t * (1 + w)))
            ≤ M / (1 / 5) := div_le_div₀ hM.le hfw.2 (by norm_num)
              (by nlinarith [hA1, hw.1, hden0 w hw.2])
          _ = 5 * M := by ring
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hmul : (B - A) * (5 * M) ≤ δ * (5 * M) :=
      mul_le_mul_of_nonneg_right hshort (by positivity)
    linarith [show δ * (5 * M) ≤ 15 * M * δ by nlinarith only [hδ0, hM]]
  · push Not at hshort
    have hcomp : ∫ w in A..B, f (w + δ) / (w * (1 - t * (1 + w))) =
        ∫ w in (A + δ)..(B + δ), f w / ((w - δ) * (1 - t * (1 + (w - δ)))) := by
      have h := intervalIntegral.integral_comp_add_right
        (fun w : ℝ => f w / ((w - δ) * (1 - t * (1 + (w - δ))))) δ (a := A) (b := B)
      simpa [add_sub_cancel_right] using h
    rw [hcomp]
    have hint_sh : ∀ c d : ℝ, A + δ ≤ c → c ≤ d → d ≤ B + δ →
        IntervalIntegrable (fun w => f w / ((w - δ) * (1 - t * (1 + (w - δ))))) volume c d :=
      fun c d hc hcd hd => by
        have hmono : MonotoneOn f (Set.Icc c d) :=
          hf_mono.mono fun w hw => ⟨by linarith [hA1, hc, hw.1], by linarith [hB3, hd, hw.2]⟩
        have hcont : ContinuousOn (fun w => ((w - δ) * (1 - t * (1 + (w - δ))))⁻¹) (Set.Icc c d) :=
          ((continuousOn_id.sub continuousOn_const).mul
            (continuousOn_const.sub (continuousOn_const.mul
              (continuousOn_const.add (continuousOn_id.sub continuousOn_const))))).inv₀ fun w hw => by
            change (w - δ) * (1 - t * (1 + (w - δ))) ≠ 0
            exact mul_ne_zero (by linarith [hA1, hc, hw.1])
              (by linarith [hden0 (w - δ) (by linarith [hd, hw.2])])
        exact (intervalIntegrable_monotone_mul_continuousOn hcd hmono hcont).congr
          fun w _ => (div_eq_mul_inv _ _).symm
    have hsplit : (∫ w in (A + δ)..(B + δ), f w / ((w - δ) * (1 - t * (1 + (w - δ))))) =
        (∫ w in (A + δ)..B, f w / ((w - δ) * (1 - t * (1 + (w - δ))))) +
        ∫ w in B..(B + δ), f w / ((w - δ) * (1 - t * (1 + (w - δ)))) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_sh (A + δ) B le_rfl (by linarith) (by linarith))
        (hint_sh B (B + δ) (by linarith) (by linarith) le_rfl)).symm
    have hpart1 : ∫ w in (A + δ)..B, f w / ((w - δ) * (1 - t * (1 + (w - δ)))) ≤
        (∫ w in (A + δ)..B, f w / (w * (1 - t * (1 + w)))) + 10 * M * δ := by
      have hmono := intervalIntegral.integral_mono_on (by linarith : A + δ ≤ B)
        (hint_sh (A + δ) B le_rfl (by linarith) (by linarith))
        ((hint0 (A + δ) B (by linarith) (by linarith) le_rfl).add intervalIntegrable_const)
        (fun w hw => by
          have hfw := hf_bd w ⟨by linarith [hA1, hw.1], by linarith [hB3, hw.2]⟩
          have hd0 := hden0 w hw.2
          have hwδ1 : 1 ≤ w - δ := by linarith [hA1, hw.1]
          have hw1 : 1 ≤ w := by linarith [hA1, hw.1]
          have hstep1 : f w / ((w - δ) * (1 - t * (1 + (w - δ)))) ≤
              f w / ((w - δ) * (1 - t * (1 + w))) :=
            div_le_div_of_nonneg_left hfw.1 (mul_pos (by linarith) (by linarith))
              (mul_le_mul_of_nonneg_left (by nlinarith only [ht_pos, hδ0]) (by linarith))
          have hdiff : 1 / (w - δ) - 1 / w ≤ δ := by
            rw [show 1 / (w - δ) - 1 / w = δ / ((w - δ) * w) by
              field_simp [show w - δ ≠ 0 by linarith, show w ≠ 0 by linarith]; ring]
            exact div_le_self hδ0.le (by nlinarith)
          have hstep2 : f w / ((w - δ) * (1 - t * (1 + w))) - f w / (w * (1 - t * (1 + w))) ≤
              5 * M * δ := by
            have hrew : f w / ((w - δ) * (1 - t * (1 + w))) - f w / (w * (1 - t * (1 + w))) =
                (f w / (1 - t * (1 + w))) * (1 / (w - δ) - 1 / w) := by
              simp only [div_eq_mul_inv, mul_inv]; ring
            rw [hrew]
            have hq : f w / (1 - t * (1 + w)) ≤ 5 * M := by
              calc _ ≤ M / (1 / 5) := div_le_div₀ hM.le hfw.2 (by norm_num) hd0
                _ = 5 * M := by ring
            have hdn : 0 ≤ 1 / (w - δ) - 1 / w := by
              have : 1 / w ≤ 1 / (w - δ) := one_div_le_one_div_of_le (by linarith) (by linarith)
              linarith
            calc _ ≤ (5 * M) * δ := mul_le_mul hq hdiff hdn (by positivity)
              _ = 5 * M * δ := by ring
          change f w / ((w - δ) * (1 - t * (1 + (w - δ)))) ≤
            f w / (w * (1 - t * (1 + w))) + 5 * M * δ
          linarith)
      rw [intervalIntegral.integral_add (hint0 (A + δ) B (by linarith) (by linarith) le_rfl)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlen : B - (A + δ) ≤ 2 := by linarith
      have hmul : (B - (A + δ)) * (5 * M * δ) ≤ 2 * (5 * M * δ) :=
        mul_le_mul_of_nonneg_right hlen (by positivity)
      linarith
    have hpart1_ext : ∫ w in (A + δ)..B, f w / (w * (1 - t * (1 + w))) ≤
        ∫ w in A..B, f w / (w * (1 - t * (1 + w))) := by
      have hsp := (intervalIntegral.integral_add_adjacent_intervals
        (hint0 A (A + δ) le_rfl (by linarith) (by linarith))
        (hint0 (A + δ) B (by linarith) (by linarith) le_rfl)).symm
      have hnn : 0 ≤ ∫ w in A..(A + δ), f w / (w * (1 - t * (1 + w))) :=
        intervalIntegral.integral_nonneg (by linarith) fun w hw =>
          div_nonneg (hf_bd w ⟨by linarith [hA1, hw.1], by linarith [hB3, hw.2]⟩).1
            (mul_nonneg (by linarith [hA1, hw.1]) (by linarith [hden0 w (by linarith [hw.2])]))
      linarith
    have hpart2 : ∫ w in B..(B + δ), f w / ((w - δ) * (1 - t * (1 + (w - δ)))) ≤ 5 * M * δ := by
      have hmono := intervalIntegral.integral_mono_on (by linarith : B ≤ B + δ)
        (hint_sh B (B + δ) (by linarith) (by linarith) le_rfl) intervalIntegrable_const
        fun w hw => by
          have hfw := hf_bd w ⟨by linarith [hA1, hw.1], by linarith [hB3, hw.2]⟩
          have hd0 := hden0 (w - δ) (by linarith [hw.2])
          have hwδ1 : 1 ≤ w - δ := by linarith [hA1, hshort, hw.1]
          calc f w / ((w - δ) * (1 - t * (1 + (w - δ))))
              ≤ M / (1 / 5) := div_le_div₀ hM.le hfw.2 (by norm_num) (by nlinarith)
            _ = 5 * M := by ring
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    linarith

end Chen1978
