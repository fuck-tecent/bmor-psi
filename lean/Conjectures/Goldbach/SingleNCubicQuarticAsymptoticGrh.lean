import Mathlib
import Conjectures.Goldbach.SingleNGallagherMajorArcGrh
import Conjectures.Goldbach.SingleNMajorMainAndSieveL2
import Conjectures.Goldbach.SingleNCubicShiftFourGrh.WeylMinor
import Conjectures.Goldbach.SingleNCubicShiftFourGrh.MainAndSieve
import Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.WeylFourth
import Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.FourthRootSieveL2

namespace Conjectures.Goldbach.SingleNCubicQuarticAsymptoticGrhAux

open scoped BigOperators
open Complex Finset Filter Topology MeasureTheory
open Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux

noncomputable section

/-! ## Section 1: Circle orthogonality, smooth `F_phi`, Parseval, and major/minor split -/

def θw (n : ℕ) : ℝ :=
  if Nat.Prime n then Real.log (n : ℝ) else 0

def R_W_fn (W : ℝ → ℝ) (N v : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (v + 1),
    (W ((p : ℝ) / (N : ℝ)) * θw p) * (W (((v - p : ℕ) : ℝ) / (N : ℝ)) * θw (v - p))

def P_sum (W : ℝ → ℝ) (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((W ((n : ℝ) / (N : ℝ)) * θw n : ℝ) : ℂ) * e ((n : ℝ) * α)

def V_sum (W : ℝ → ℝ) (N : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β)

def M_arc_fn (W : ℝ → ℝ) (N q : ℕ) (β : ℝ) : ℂ :=
  ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * V_sum W N β

def F_pow (k M : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, e (2 * ((m : ℝ) ^ k) * α)

def F_phi (φ : ℝ → ℝ) (M k : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) * e (2 * ((m : ℝ) ^ k) * α)

def arcRad (Q q : ℕ) : ℝ := 1 / ((q : ℝ) * (Q : ℝ))

def arcSet (Q q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / (q : ℝ) - arcRad Q q) ((a : ℝ) / (q : ℝ) + arcRad Q q)

def arcIndex (R₀ : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 R₀).sigma (fun q => (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q))

lemma mem_arcIndex {R₀ : ℕ} {x : Σ _ : ℕ, ℕ} :
    x ∈ arcIndex R₀ ↔ (1 ≤ x.1 ∧ x.1 ≤ R₀) ∧ ((1 ≤ x.2 ∧ x.2 ≤ x.1) ∧ Nat.Coprime x.2 x.1) := by
  simp [arcIndex, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]

lemma conj_e_aux (x : ℝ) : starRingEnd ℂ (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma P_sum_continuous (W : ℝ → ℝ) (N : ℕ) : Continuous (P_sum W N) := by
  unfold P_sum
  exact continuous_sum_complex _ fun _ _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

lemma V_sum_continuous (W : ℝ → ℝ) (N : ℕ) : Continuous (V_sum W N) := by
  unfold V_sum
  exact continuous_sum_complex _ fun _ _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

lemma M_arc_continuous (W : ℝ → ℝ) (N q : ℕ) : Continuous (M_arc_fn W N q) :=
  continuous_const.mul (V_sum_continuous W N)

lemma F_phi_continuous (φ : ℝ → ℝ) (M k : ℕ) : Continuous (F_phi φ M k) := by
  unfold F_phi
  exact continuous_sum_complex _ fun _ _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

lemma P_sum_periodic (W : ℝ → ℝ) (N : ℕ) : Function.Periodic (P_sum W N) 1 := by
  intro α
  unfold P_sum
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : (n : ℝ) * (α + 1) = (n : ℝ) * α + ((n : ℤ) : ℝ) := by push_cast; ring
  rw [h, e_add, e_int, mul_one]

lemma V_sum_periodic (W : ℝ → ℝ) (N : ℕ) : Function.Periodic (V_sum W N) 1 := by
  intro β
  unfold V_sum
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : (n : ℝ) * (β + 1) = (n : ℝ) * β + ((n : ℤ) : ℝ) := by push_cast; ring
  rw [h, e_add, e_int, mul_one]

lemma F_phi_periodic (φ : ℝ → ℝ) (M k : ℕ) : Function.Periodic (F_phi φ M k) 1 := by
  intro α
  unfold F_phi
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : 2 * ((m : ℝ) ^ k) * (α + 1) = 2 * ((m : ℝ) ^ k) * α + (((2 * m ^ k : ℕ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [h, e_add, e_int, mul_one]

lemma norm_F_phi_le {φ : ℝ → ℝ} {Kφ0 : ℝ} (_hKφ0 : 0 ≤ Kφ0) (hφbdd : ∀ x, |φ x| ≤ Kφ0)
    (M k : ℕ) (α : ℝ) :
    ‖F_phi φ M k α‖ ≤ Kφ0 * (M : ℝ) := by
  unfold F_phi
  calc ‖∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) * e (2 * ((m : ℝ) ^ k) * α)‖
      ≤ ∑ m ∈ Finset.Icc 1 M, ‖(φ ((m : ℝ) / (M : ℝ)) : ℂ) * e (2 * ((m : ℝ) ^ k) * α)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 M, Kφ0 := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_e, mul_one]
        exact hφbdd _
    _ = Kφ0 * (M : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]

lemma integral_e_int_01 (k : ℤ) :
    intervalIntegral (fun α : ℝ => e ((k : ℝ) * α)) 0 1 volume =
      if k = 0 then (1 : ℂ) else 0 := by
  have hper : Function.Periodic (fun α : ℝ => e ((k : ℝ) * α)) 1 := by
    intro α
    dsimp only
    have h : (k : ℝ) * (α + 1) = (k : ℝ) * α + (k : ℝ) := by ring
    rw [h, e_add, e_int, mul_one]
  have hshift := hper.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
  norm_num at hshift
  rw [← hshift]
  exact integral_e_int k

lemma circle_orthogonality (W φ : ℝ → ℝ) (N M k : ℕ) (h2Mk : 2 * M ^ k < N) :
    intervalIntegral (fun α : ℝ =>
      P_sum W N α ^ 2 * F_phi φ M k α * e (-(N : ℝ) * α)) 0 1 volume =
      ((∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * R_W_fn W N (N - 2 * m ^ k) : ℝ) : ℂ) := by
  have hclean : ∀ α : ℝ,
      P_sum W N α ^ 2 * F_phi φ M k α * e (-(N : ℝ) * α) =
      ∑ m ∈ Finset.Icc 1 M, ∑ n1 ∈ Finset.Icc 1 N, ∑ n2 ∈ Finset.Icc 1 N,
        ((φ ((m : ℝ) / (M : ℝ)) * (W ((n1 : ℝ) / (N : ℝ)) * θw n1) *
          (W ((n2 : ℝ) / (N : ℝ)) * θw n2) : ℝ) : ℂ) *
          e ((((n1 : ℤ) + (n2 : ℤ) + 2 * (m : ℤ) ^ k - (N : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    have hreord : P_sum W N α ^ 2 * F_phi φ M k α * e (-(N : ℝ) * α) =
        F_phi φ M k α * (P_sum W N α * (P_sum W N α * e (-(N : ℝ) * α))) := by ring
    rw [hreord]
    unfold F_phi P_sum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n1 _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n2 _ => ?_
    have heq : 2 * (m : ℝ) ^ k * α + (n1 : ℝ) * α + (n2 : ℝ) * α + -(N : ℝ) * α =
        ((((n1 : ℤ) + (n2 : ℤ) + 2 * (m : ℤ) ^ k - (N : ℤ) : ℤ) : ℝ) * α) := by
      push_cast; ring
    calc (φ ((m : ℝ) / (M : ℝ)) : ℂ) * e (2 * (m : ℝ) ^ k * α) *
          (((W ((n1 : ℝ) / (N : ℝ)) * θw n1 : ℝ) : ℂ) * e ((n1 : ℝ) * α) *
          (((W ((n2 : ℝ) / (N : ℝ)) * θw n2 : ℝ) : ℂ) * e ((n2 : ℝ) * α) * e (-(N : ℝ) * α)))
        = ((φ ((m : ℝ) / (M : ℝ)) * (W ((n1 : ℝ) / (N : ℝ)) * θw n1) *
            (W ((n2 : ℝ) / (N : ℝ)) * θw n2) : ℝ) : ℂ) *
            (e (2 * (m : ℝ) ^ k * α) * e ((n1 : ℝ) * α) * e ((n2 : ℝ) * α) * e (-(N : ℝ) * α)) := by
            push_cast; ring
      _ = _ := by rw [← e_add, ← e_add, ← e_add, heq]
  rw [intervalIntegral.integral_congr fun α _ => hclean α]
  have hint_term : ∀ (m n1 n2 : ℕ),
      Continuous (fun α : ℝ =>
        ((φ ((m : ℝ) / (M : ℝ)) * (W ((n1 : ℝ) / (N : ℝ)) * θw n1) *
          (W ((n2 : ℝ) / (N : ℝ)) * θw n2) : ℝ) : ℂ) *
          e ((((n1 : ℤ) + (n2 : ℤ) + 2 * (m : ℤ) ^ k - (N : ℤ) : ℤ) : ℝ) * α)) := fun m n1 n2 =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
  rw [integral_finset_sum_complex]
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
    have h2mk_lt : 2 * m ^ k < N :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hmM k)) h2Mk
    set v : ℕ := N - 2 * m ^ k
    have hv_pos : 0 < v := by omega
    have hv_le : v ≤ N := Nat.sub_le N (2 * m ^ k)
    rw [integral_finset_sum_complex]
    · have hinner : ∀ n1 ∈ Finset.Icc 1 N,
          intervalIntegral (fun α : ℝ => ∑ n2 ∈ Finset.Icc 1 N,
            ((φ ((m : ℝ) / (M : ℝ)) * (W ((n1 : ℝ) / (N : ℝ)) * θw n1) *
              (W ((n2 : ℝ) / (N : ℝ)) * θw n2) : ℝ) : ℂ) *
              e ((((n1 : ℤ) + (n2 : ℤ) + 2 * (m : ℤ) ^ k - (N : ℤ) : ℤ) : ℝ) * α)) 0 1 volume =
          if n1 < v then
            ((φ ((m : ℝ) / (M : ℝ)) * ((W ((n1 : ℝ) / (N : ℝ)) * θw n1) *
              (W (((v - n1 : ℕ) : ℝ) / (N : ℝ)) * θw (v - n1))) : ℝ) : ℂ)
          else 0 := by
        intro n1 hn1
        obtain ⟨hn1_lo, hn1_hi⟩ := Finset.mem_Icc.mp hn1
        rw [integral_finset_sum_complex _ fun n2 _ => (hint_term m n1 n2).intervalIntegrable _ _]
        have hstep : ∀ n2 ∈ Finset.Icc 1 N,
            intervalIntegral (fun α : ℝ =>
              ((φ ((m : ℝ) / (M : ℝ)) * (W ((n1 : ℝ) / (N : ℝ)) * θw n1) *
                (W ((n2 : ℝ) / (N : ℝ)) * θw n2) : ℝ) : ℂ) *
                e ((((n1 : ℤ) + (n2 : ℤ) + 2 * (m : ℤ) ^ k - (N : ℤ) : ℤ) : ℝ) * α)) 0 1 volume =
            if n2 = v - n1 ∧ n1 < v then
              ((φ ((m : ℝ) / (M : ℝ)) * ((W ((n1 : ℝ) / (N : ℝ)) * θw n1) *
                (W ((n2 : ℝ) / (N : ℝ)) * θw n2)) : ℝ) : ℂ)
            else 0 := by
          intro n2 hn2
          obtain ⟨hn2_lo, _⟩ := Finset.mem_Icc.mp hn2
          rw [intervalIntegral.integral_const_mul, integral_e_int_01]
          have hiff : (n1 : ℤ) + (n2 : ℤ) + 2 * (m : ℤ) ^ k - (N : ℤ) = 0 ↔ n2 = v - n1 ∧ n1 < v := by
            have hcast : (2 * (m : ℤ) ^ k : ℤ) = ((2 * m ^ k : ℕ) : ℤ) := by push_cast; ring
            rw [hcast]
            omega
          by_cases hcond : n2 = v - n1 ∧ n1 < v
          · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond, mul_one]; push_cast; ring
          · rw [ite_eq_right (mt hiff.mp hcond), ite_eq_right hcond, mul_zero]
        rw [Finset.sum_congr rfl hstep]
        by_cases hlt : n1 < v
        · have hmem : v - n1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [ite_eq_left hlt]
          have hrew : ∑ n2 ∈ Finset.Icc 1 N, (if n2 = v - n1 ∧ n1 < v then
              ((φ ((m : ℝ) / (M : ℝ)) * ((W ((n1 : ℝ) / (N : ℝ)) * θw n1) *
                (W ((n2 : ℝ) / (N : ℝ)) * θw n2)) : ℝ) : ℂ) else 0) =
              ∑ n2 ∈ Finset.Icc 1 N, (if n2 = v - n1 then
              ((φ ((m : ℝ) / (M : ℝ)) * ((W ((n1 : ℝ) / (N : ℝ)) * θw n1) *
                (W ((n2 : ℝ) / (N : ℝ)) * θw n2)) : ℝ) : ℂ) else 0) :=
            Finset.sum_congr rfl fun n2 _ => by simp [hlt]
          rw [hrew, Finset.sum_ite_eq' (Finset.Icc 1 N) (v - n1), ite_eq_left hmem]
        · rw [ite_eq_right hlt]
          exact Finset.sum_eq_zero fun n2 _ => by simp [hlt]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 N).filter (· < v) = Finset.Icc 1 (v - 1) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt]
      have hRW : R_W_fn W N v = ∑ p ∈ Finset.Icc 1 (v - 1),
          (W ((p : ℝ) / (N : ℝ)) * θw p) * (W (((v - p : ℕ) : ℝ) / (N : ℝ)) * θw (v - p)) := by
        unfold R_W_fn
        symm
        refine Finset.sum_subset (fun p hp => Finset.mem_range.mpr (by
          have := Finset.mem_Icc.mp hp; omega)) fun p hp hpnot => ?_
        have hplt := Finset.mem_range.mp hp
        have hcases : p = 0 ∨ p = v := by
          simp only [Finset.mem_Icc, not_and_or, not_le] at hpnot
          omega
        rcases hcases with rfl | rfl
        · simp [θw]
        · simp [θw]
      rw [hRW, Finset.mul_sum, Complex.ofReal_sum]
    · intro n1 _
      exact (continuous_sum_complex _ fun n2 _ => hint_term m n1 n2).intervalIntegrable _ _
  · intro m _
    exact (continuous_sum_complex _ fun n1 _ =>
      continuous_sum_complex _ fun n2 _ => hint_term m n1 n2).intervalIntegrable _ _

lemma parseval_trig_sum (N : ℕ) (c : ℕ → ℝ) :
    intervalIntegral (fun α : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 N, (c n : ℂ) * e ((n : ℝ) * α)‖ ^ 2) 0 1 volume =
      ∑ n ∈ Finset.Icc 1 N, (c n) ^ 2 := by
  let S : ℝ → ℂ := fun α => ∑ n ∈ Finset.Icc 1 N, (c n : ℂ) * e ((n : ℝ) * α)
  have hnorm_eq : ∀ α : ℝ, ((‖S α‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        ((c n * c m : ℝ) : ℂ) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have hconj : starRingEnd ℂ (S α) = ∑ m ∈ Finset.Icc 1 N, (c m : ℂ) * e (-((m : ℝ) * α)) := by
      dsimp only [S]
      rw [map_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [map_mul, Complex.conj_ofReal, conj_e_aux]
    rw [hconj]
    dsimp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have heq : e ((n : ℝ) * α) * e (-((m : ℝ) * α)) = e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
      rw [← e_add]; congr 1; push_cast; ring
    calc (c n : ℂ) * e ((n : ℝ) * α) * ((c m : ℂ) * e (-((m : ℝ) * α)))
        = ((c n : ℂ) * (c m : ℂ)) * (e ((n : ℝ) * α) * e (-((m : ℝ) * α))) := by ring
      _ = ((c n * c m : ℝ) : ℂ) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
          rw [heq]; push_cast; ring
  have hC : ((intervalIntegral (fun α : ℝ => ‖S α‖ ^ 2) 0 1 volume : ℝ) : ℂ) =
      ((∑ n ∈ Finset.Icc 1 N, (c n) ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    rw [intervalIntegral.integral_congr fun α _ => hnorm_eq α, integral_finset_sum_complex]
    · trans ∑ n ∈ Finset.Icc 1 N, ((c n ^ 2 : ℝ) : ℂ)
      · refine Finset.sum_congr rfl fun n hn => ?_
        rw [integral_finset_sum_complex]
        · have hinner : ∑ m ∈ Finset.Icc 1 N,
              intervalIntegral (fun α : ℝ =>
                ((c n * c m : ℝ) : ℂ) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)) 0 1 volume =
              ∑ m ∈ Finset.Icc 1 N, if m = n then ((c n * c m : ℝ) : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [intervalIntegral.integral_const_mul, integral_e_int_01]
            by_cases hmn : m = n
            · subst hmn; simp
            · have hne : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
              simp [hmn, hne]
          rw [hinner, Finset.sum_ite_eq' (Finset.Icc 1 N) n]
          simp [hn, sq]
        · intro m _
          exact (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      · push_cast; rfl
    · intro n _
      exact (continuous_sum_complex _ fun m _ =>
        continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  exact Complex.ofReal_injective hC

lemma sum_log_primes_le (N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) ≤ 2 * (N : ℝ) := by
  have hsub : (Finset.Icc 1 N).filter Nat.Prime ⊆ (Finset.range (N + 1)).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp.2⟩
  have h1 : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) ≤
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
  have hprod : ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) =
      Real.log ((primorial N : ℕ) : ℝ) := by
    unfold primorial
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
  have hprim : ((primorial N : ℕ) : ℝ) ≤ (4 : ℝ) ^ N := by exact_mod_cast primorial_le_four_pow N
  have hpos : (0 : ℝ) < ((primorial N : ℕ) : ℝ) := by exact_mod_cast primorial_pos N
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ)
      ≤ Real.log ((primorial N : ℕ) : ℝ) := hprod ▸ h1
    _ ≤ Real.log ((4 : ℝ) ^ N) := Real.log_le_log hpos hprim
    _ = (N : ℝ) * Real.log 4 := Real.log_pow 4 N
    _ ≤ (N : ℝ) * 2 := mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg N)
    _ = 2 * (N : ℝ) := by ring

lemma parseval_P_le {W : ℝ → ℝ} {KW0 : ℝ} (_hKW0 : 0 ≤ KW0) (hWbdd : ∀ x, |W x| ≤ KW0)
    (N : ℕ) (hN : 2 ≤ N) :
    intervalIntegral (fun α : ℝ => ‖P_sum W N α‖ ^ 2) 0 1 volume ≤
      2 * KW0 ^ 2 * (N : ℝ) * Real.log (N : ℝ) := by
  have hpar := parseval_trig_sum N (fun n => W ((n : ℝ) / (N : ℝ)) * θw n)
  change intervalIntegral (fun α : ℝ => ‖P_sum W N α‖ ^ 2) 0 1 volume =
      ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) * θw n) ^ 2 at hpar
  rw [hpar]
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hterm : ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) * θw n) ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N, if Nat.Prime n then KW0 ^ 2 * (Real.log (N : ℝ) * Real.log (n : ℝ)) else 0 := by
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    unfold θw
    split_ifs with hp
    · have hWsq : (W ((n : ℝ) / (N : ℝ))) ^ 2 ≤ KW0 ^ 2 := by
        rw [← sq_abs (W ((n : ℝ) / (N : ℝ)))]
        exact pow_le_pow_left₀ (abs_nonneg _) (hWbdd _) 2
      have hln0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      have hlnN : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hn.2)
      have hmul : Real.log (n : ℝ) ^ 2 ≤ Real.log (N : ℝ) * Real.log (n : ℝ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hlnN hln0
      rw [mul_pow]
      exact mul_le_mul hWsq hmul (sq_nonneg _) (sq_nonneg _)
    · simp
  calc ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) * θw n) ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 N,
          if Nat.Prime n then KW0 ^ 2 * (Real.log (N : ℝ) * Real.log (n : ℝ)) else 0 := hterm
    _ = KW0 ^ 2 * Real.log (N : ℝ) * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> ring
    _ ≤ KW0 ^ 2 * Real.log (N : ℝ) * (2 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_log_primes_le N) (by positivity)
    _ = 2 * KW0 ^ 2 * (N : ℝ) * Real.log (N : ℝ) := by ring

lemma parseval_Marc_le {W : ℝ → ℝ} {KW0 : ℝ} (_hKW0 : 0 ≤ KW0) (hWbdd : ∀ x, |W x| ≤ KW0)
    (N q : ℕ) (hq : 1 ≤ q) (Δ : ℝ) (hΔ0 : 0 ≤ Δ) (hΔhalf : Δ ≤ 1 / 2) :
    intervalIntegral (fun β : ℝ => ‖M_arc_fn W N q β‖ ^ 2) (-Δ) Δ volume ≤
      KW0 ^ 2 * (N : ℝ) / ((Nat.totient q : ℝ) ^ 2) := by
  have hmu_le : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
    by_cases hsq : Squarefree q
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hpt : ∀ β : ℝ, ‖M_arc_fn W N q β‖ ^ 2 ≤
      (1 / ((Nat.totient q : ℝ) ^ 2)) * ‖V_sum W N β‖ ^ 2 := by
    intro β
    unfold M_arc_fn
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hphi_pos, div_pow]
    have hmsq : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg ((ArithmeticFunction.moebius q : ℤ) : ℝ)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmsq (sq_nonneg _)) (sq_nonneg _)
  have hVcont : Continuous (fun β : ℝ => ‖V_sum W N β‖ ^ 2) :=
    (continuous_norm.comp (V_sum_continuous W N)).pow 2
  have hMcont : Continuous (fun β : ℝ => ‖M_arc_fn W N q β‖ ^ 2) :=
    (continuous_norm.comp (M_arc_continuous W N q)).pow 2
  have hVper : Function.Periodic (fun β : ℝ => ‖V_sum W N β‖ ^ 2) 1 := fun β => by
    simp [V_sum_periodic W N β]
  have hmono : intervalIntegral (fun β : ℝ => ‖V_sum W N β‖ ^ 2) (-Δ) Δ volume ≤
      intervalIntegral (fun β : ℝ => ‖V_sum W N β‖ ^ 2) (-(1 / 2 : ℝ)) (1 / 2) volume :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hVcont.intervalIntegrable _ _)
  have hshift : intervalIntegral (fun β : ℝ => ‖V_sum W N β‖ ^ 2) (-(1 / 2 : ℝ)) (1 / 2) volume =
      intervalIntegral (fun β : ℝ => ‖V_sum W N β‖ ^ 2) 0 1 volume := by
    have h := hVper.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
    norm_num at h; exact h
  have hpar := parseval_trig_sum N (fun n => W ((n : ℝ) / (N : ℝ)))
  have hsumW : ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ))) ^ 2 ≤ KW0 ^ 2 * (N : ℝ) := by
    calc ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ))) ^ 2
        ≤ ∑ _n ∈ Finset.Icc 1 N, KW0 ^ 2 := Finset.sum_le_sum fun n _ => by
          rw [← sq_abs (W ((n : ℝ) / (N : ℝ)))]
          exact pow_le_pow_left₀ (abs_nonneg _) (hWbdd _) 2
      _ = KW0 ^ 2 * (N : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  calc intervalIntegral (fun β : ℝ => ‖M_arc_fn W N q β‖ ^ 2) (-Δ) Δ volume
      ≤ intervalIntegral (fun β : ℝ => (1 / (Nat.totient q : ℝ) ^ 2) * ‖V_sum W N β‖ ^ 2) (-Δ) Δ volume :=
        intervalIntegral.integral_mono_on (by linarith) (hMcont.intervalIntegrable _ _)
          ((continuous_const.mul hVcont).intervalIntegrable _ _) fun β _ => hpt β
    _ = (1 / (Nat.totient q : ℝ) ^ 2) * intervalIntegral (fun β : ℝ => ‖V_sum W N β‖ ^ 2) (-Δ) Δ volume :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (1 / (Nat.totient q : ℝ) ^ 2) * intervalIntegral (fun β : ℝ => ‖V_sum W N β‖ ^ 2) 0 1 volume := by
        rw [← hshift]; exact mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (1 / (Nat.totient q : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ))) ^ 2 := by
        rw [← hpar]; rfl
    _ ≤ (1 / (Nat.totient q : ℝ) ^ 2) * (KW0 ^ 2 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hsumW (by positivity)
    _ = KW0 ^ 2 * (N : ℝ) / (Nat.totient q : ℝ) ^ 2 := by ring

lemma integral_mul_le_sqrt_mul_sqrt {a b : ℝ} (hab : a ≤ b)
    (f g : ℝ → ℝ) (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) :
    intervalIntegral (fun x => f x * g x) a b volume ≤
      Real.sqrt (intervalIntegral (fun x => f x ^ 2) a b volume) *
      Real.sqrt (intervalIntegral (fun x => g x ^ 2) a b volume) := by
  set If : ℝ := intervalIntegral (fun x => f x ^ 2) a b volume
  set Ig : ℝ := intervalIntegral (fun x => g x ^ 2) a b volume
  set Ifg : ℝ := intervalIntegral (fun x => f x * g x) a b volume
  have hIf : 0 ≤ If := intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
  have hIg : 0 ≤ Ig := intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
  have hIfg : 0 ≤ Ifg := intervalIntegral.integral_nonneg hab fun x _ => mul_nonneg (hf_nn x) (hg_nn x)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * If - 2 * t * Ifg + Ig := by
    intro t
    have h1 : 0 ≤ intervalIntegral (fun x => (t * f x - g x) ^ 2) a b volume :=
      intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
    have h2 : (fun x => (t * f x - g x) ^ 2) =
        (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x) + g x ^ 2) := by ext x; ring
    rw [h2, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    · exact h1
    · exact (continuous_const.mul (hf_cont.pow 2)).intervalIntegrable a b
    · exact (continuous_const.mul (hf_cont.mul hg_cont)).intervalIntegrable a b
    · exact ((continuous_const.mul (hf_cont.pow 2)).sub
        (continuous_const.mul (hf_cont.mul hg_cont))).intervalIntegrable a b
    · exact (hg_cont.pow 2).intervalIntegrable a b
  have hsq : Ifg ^ 2 ≤ If * Ig := by
    by_cases hIf0 : If = 0
    · have hlin : ∀ t : ℝ, 0 ≤ -2 * t * Ifg + Ig := fun t => by simpa [hIf0] using hquad t
      have hIfg0 : Ifg = 0 := by
        by_contra hne
        have hpos : 0 < Ifg := lt_of_le_of_ne hIfg (Ne.symm hne)
        have := hlin ((Ig + 1) / (2 * Ifg))
        have hcancel : -2 * ((Ig + 1) / (2 * Ifg)) * Ifg + Ig = -1 := by field_simp [hpos.ne']; ring
        linarith
      simp [hIf0, hIfg0]
    · have hIfpos : 0 < If := lt_of_le_of_ne hIf (Ne.symm hIf0)
      have := hquad (Ifg / If)
      have hsimp : (Ifg / If) ^ 2 * If - 2 * (Ifg / If) * Ifg + Ig = (If * Ig - Ifg ^ 2) / If := by
        field_simp [hIfpos.ne']; ring
      rw [hsimp, div_nonneg_iff] at this
      rcases this with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
  calc Ifg = Real.sqrt (Ifg ^ 2) := (Real.sqrt_sq hIfg).symm
    _ ≤ Real.sqrt (If * Ig) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt If * Real.sqrt Ig := Real.sqrt_mul hIf Ig

lemma arcSet_disjoint {R₀ Q : ℕ} (_hR₀ : 1 ≤ R₀) (h2RQ : 2 * R₀ < Q)
    {x y : Σ _ : ℕ, ℕ} (hx : x ∈ arcIndex R₀) (hy : y ∈ arcIndex R₀) (hne : x ≠ y) :
    Disjoint (arcSet Q x.1 x.2) (arcSet Q y.1 y.2) := by
  obtain ⟨⟨hx1, hxR⟩, ⟨_, _⟩, hxcop⟩ := mem_arcIndex.mp hx
  obtain ⟨⟨hy1, hyR⟩, ⟨_, _⟩, hycop⟩ := mem_arcIndex.mp hy
  have hxpos : (0 : ℝ) < (x.1 : ℝ) := by positivity
  have hypos : (0 : ℝ) < (y.1 : ℝ) := by positivity
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hnum_ne : (x.2 : ℤ) * (y.1 : ℤ) ≠ (y.2 : ℤ) * (x.1 : ℤ) := by
    intro heq
    have hnat : x.2 * y.1 = y.2 * x.1 := by exact_mod_cast heq
    have hxy : x.1 ∣ y.1 := hxcop.symm.dvd_of_dvd_mul_left ⟨y.2, by linarith⟩
    have hyx : y.1 ∣ x.1 := hycop.symm.dvd_of_dvd_mul_left ⟨x.2, by linarith⟩
    have h1eq : x.1 = y.1 := Nat.dvd_antisymm hxy hyx
    have h2eq : x.2 = y.2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < y.1) (by rw [h1eq] at hnat; exact hnat)
    exact hne (Sigma.ext h1eq (heq_of_eq h2eq))
  have hdiff_ge : 1 / ((x.1 : ℝ) * (y.1 : ℝ)) ≤ |(x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ)| := by
    have hsub : (x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ) =
        (((x.2 : ℤ) * (y.1 : ℤ) - (y.2 : ℤ) * (x.1 : ℤ) : ℤ) : ℝ) / ((x.1 : ℝ) * (y.1 : ℝ)) := by
      push_cast; field_simp [hxpos.ne', hypos.ne']
    rw [hsub, abs_div, abs_of_pos (mul_pos hxpos hypos)]
    apply div_le_div_of_nonneg_right _ (mul_pos hxpos hypos).le
    have habs : (1 : ℤ) ≤ |(x.2 : ℤ) * (y.1 : ℤ) - (y.2 : ℤ) * (x.1 : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr hnum_ne)
    exact_mod_cast habs
  have hrad_lt : arcRad Q x.1 + arcRad Q y.1 < 1 / ((x.1 : ℝ) * (y.1 : ℝ)) := by
    dsimp only [arcRad]
    have hsum : 1 / ((x.1 : ℝ) * (Q : ℝ)) + 1 / ((y.1 : ℝ) * (Q : ℝ)) =
        ((x.1 : ℝ) + (y.1 : ℝ)) / ((x.1 : ℝ) * (y.1 : ℝ) * (Q : ℝ)) := by
      field_simp [hxpos.ne', hypos.ne', hQpos.ne']; ring
    rw [hsum, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hxyR : (x.1 : ℝ) + (y.1 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : x.1 + y.1 < Q)
    nlinarith [mul_pos hxpos hypos]
  rw [Set.disjoint_left]
  intro α hαx hαy
  have h1 : |α - (x.2 : ℝ) / (x.1 : ℝ)| ≤ arcRad Q x.1 := abs_le.mpr ⟨by linarith [hαx.1], by linarith [hαx.2]⟩
  have h2 : |α - (y.2 : ℝ) / (y.1 : ℝ)| ≤ arcRad Q y.1 := abs_le.mpr ⟨by linarith [hαy.1], by linarith [hαy.2]⟩
  have htri : |(x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ)| ≤
      |α - (x.2 : ℝ) / (x.1 : ℝ)| + |α - (y.2 : ℝ) / (y.1 : ℝ)| := by
    have heq : (x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ) =
        -(α - (x.2 : ℝ) / (x.1 : ℝ)) + (α - (y.2 : ℝ) / (y.1 : ℝ)) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  linarith

lemma arcSet_subset_Ioc {R₀ Q : ℕ} (hR₀ : 1 ≤ R₀) (h2RQ : 2 * R₀ < Q)
    {x : Σ _ : ℕ, ℕ} (hx : x ∈ arcIndex R₀) :
    arcSet Q x.1 x.2 ⊆ Set.Ioc (arcRad Q 1) (1 + arcRad Q 1) := by
  obtain ⟨⟨hx1, hxR⟩, ⟨ha1, haq⟩, _⟩ := mem_arcIndex.mp hx
  have hxpos : (0 : ℝ) < (x.1 : ℝ) := by positivity
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  intro α ⟨hlo, hhi⟩
  dsimp only [arcRad] at hlo hhi ⊢
  rw [Nat.cast_one, one_mul]
  refine ⟨?_, ?_⟩
  · have hstrict : 1 / (Q : ℝ) < (x.2 : ℝ) / (x.1 : ℝ) - 1 / ((x.1 : ℝ) * (Q : ℝ)) := by
      have hdiff : ((x.2 : ℝ) / (x.1 : ℝ) - 1 / ((x.1 : ℝ) * (Q : ℝ))) - 1 / (Q : ℝ) =
          ((x.2 : ℝ) * (Q : ℝ) - 1 - (x.1 : ℝ)) / ((x.1 : ℝ) * (Q : ℝ)) := by
        field_simp [hxpos.ne', hQpos.ne']
      have hnum : 0 < (x.2 : ℝ) * (Q : ℝ) - 1 - (x.1 : ℝ) := by
        have ha1R : (1 : ℝ) ≤ (x.2 : ℝ) := by exact_mod_cast ha1
        have hqQ : (x.1 : ℝ) + 1 < (Q : ℝ) := by exact_mod_cast (by omega : x.1 + 1 < Q)
        nlinarith
      have hpos : 0 < ((x.2 : ℝ) / (x.1 : ℝ) - 1 / ((x.1 : ℝ) * (Q : ℝ))) - 1 / (Q : ℝ) := by
        rw [hdiff]; exact div_pos hnum (mul_pos hxpos hQpos)
      linarith
    exact lt_of_lt_of_le hstrict hlo
  · have haqR : (x.2 : ℝ) / (x.1 : ℝ) ≤ 1 := (div_le_one hxpos).mpr (by exact_mod_cast haq)
    have hrad_le : 1 / ((x.1 : ℝ) * (Q : ℝ)) ≤ 1 / (Q : ℝ) :=
      one_div_le_one_div_of_le hQpos (le_mul_of_one_le_left hQpos.le (by exact_mod_cast hx1))
    linarith

lemma major_minor_integral_split {R₀ Q : ℕ} (hR₀ : 1 ≤ R₀) (h2RQ : 2 * R₀ < Q)
    (F : ℝ → ℂ) (hFcont : Continuous F) (hFper : Function.Periodic F 1) :
    let majorSet : Set ℝ := ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2
    let minorSet : Set ℝ := Set.Ioc (arcRad Q 1) (1 + arcRad Q 1) \ majorSet
    intervalIntegral F 0 1 volume =
      (∑ q ∈ Finset.Icc 1 R₀,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          intervalIntegral (fun β : ℝ => F ((a : ℝ) / (q : ℝ) + β))
            (-arcRad Q q) (arcRad Q q) volume) +
      ∫ α in minorSet, F α := by
  intro majorSet minorSet
  have hper_eq : intervalIntegral F 0 1 volume =
      intervalIntegral F (arcRad Q 1) (1 + arcRad Q 1) volume := by
    have h := hFper.intervalIntegral_add_eq (arcRad Q 1) 0
    have h1 : arcRad Q 1 + 1 = 1 + arcRad Q 1 := by ring
    rw [h1, zero_add] at h
    exact h.symm
  rw [hper_eq, intervalIntegral.integral_of_le (by linarith)]
  have hmaj_sub : majorSet ⊆ Set.Ioc (arcRad Q 1) (1 + arcRad Q 1) := by
    intro α hα
    rw [Set.mem_iUnion₂] at hα
    rcases hα with ⟨x, hx, hαx⟩
    exact arcSet_subset_Ioc hR₀ h2RQ hx hαx
  have hmaj_meas : MeasurableSet majorSet :=
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc
  have hmin_meas : MeasurableSet minorSet := measurableSet_Ioc.diff hmaj_meas
  have hunion : majorSet ∪ minorSet = Set.Ioc (arcRad Q 1) (1 + arcRad Q 1) :=
    Set.union_sdiff_cancel hmaj_sub
  have hint_Ioc : IntegrableOn F (Set.Ioc (arcRad Q 1) (1 + arcRad Q 1)) volume :=
    hFcont.integrableOn_Ioc
  rw [← hunion, MeasureTheory.setIntegral_union disjoint_sdiff_self_right hmin_meas
    (hint_Ioc.mono_set hmaj_sub) (hint_Ioc.mono_set Set.sdiff_subset)]
  congr 1
  have hbi : ∫ α in majorSet, F α =
      ∑ x ∈ arcIndex R₀, ∫ α in arcSet Q x.1 x.2, F α :=
    MeasureTheory.integral_biUnion_finset (arcIndex R₀)
      (fun _ _ => measurableSet_Icc)
      (fun x hx y hy hne => arcSet_disjoint hR₀ h2RQ hx hy hne)
      (fun x hx => hint_Ioc.mono_set (arcSet_subset_Ioc hR₀ h2RQ hx))
  rw [hbi, arcIndex, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
  unfold arcSet
  have hrad0 : 0 ≤ arcRad Q q := by unfold arcRad; positivity
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hcomp := intervalIntegral.integral_comp_add_left (f := F) (a := -arcRad Q q)
    (b := arcRad Q q) (d := (a : ℝ) / (q : ℝ))
  have ha : (a : ℝ) / (q : ℝ) + -arcRad Q q = (a : ℝ) / (q : ℝ) - arcRad Q q := by ring
  rw [ha] at hcomp
  exact hcomp.symm

/-! ## Section 2: Smooth Weyl minor-arc bound via Abel summation by parts -/

lemma abel_sum_Icc (M : ℕ) (hM : 1 ≤ M) (c a : ℕ → ℂ) :
    ∑ m ∈ Finset.Icc 1 M, c m * a m =
      c M * (∑ j ∈ Finset.Icc 1 M, a j) +
      ∑ m ∈ Finset.Icc 1 (M - 1), (c m - c (m + 1)) * (∑ j ∈ Finset.Icc 1 m, a j) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hsplit1 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : n + 1 ∉ Finset.Icc 1 n := by simp
    have hnot2 : n ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
    have hS : ∑ j ∈ insert (n + 1) (Finset.Icc 1 n), a j = a (n + 1) + ∑ j ∈ Finset.Icc 1 n, a j :=
      Finset.sum_insert hnot1
    have houter : ∑ m ∈ Finset.Icc 1 n, (c m - c (m + 1)) * (∑ j ∈ Finset.Icc 1 m, a j) =
        (c n - c (n + 1)) * (∑ j ∈ Finset.Icc 1 n, a j) +
        ∑ m ∈ Finset.Icc 1 (n - 1), (c m - c (m + 1)) * (∑ j ∈ Finset.Icc 1 m, a j) := by
      conv_lhs => rw [hsplit2]
      exact Finset.sum_insert hnot2
    have hsub : n + 1 - 1 = n := by omega
    rw [hsplit1, Finset.sum_insert hnot1, ih, hS, hsub, houter]
    ring

lemma norm_F_phi_le_of_sup_F_pow {φ : ℝ → ℝ} {Kφ0 Kφ1 B : ℝ}
    (hKφ0 : 0 ≤ Kφ0) (hKφ1 : 0 ≤ Kφ1) (hB : 0 ≤ B)
    (hφsupp : Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1)
    (hφbdd : ∀ x, |φ x| ≤ Kφ0) (hφlip : ∀ x y, |φ x - φ y| ≤ Kφ1 * |x - y|)
    {M k : ℕ} (hM : 6 ≤ M) {α : ℝ}
    (hF : ∀ m ∈ Finset.Icc (M / 3) M, ‖F_pow k m α‖ ≤ B) :
    ‖F_phi φ M k α‖ ≤ (Kφ0 + Kφ1) * B := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have habel := abel_sum_Icc M (by omega)
    (fun m => (φ ((m : ℝ) / (M : ℝ)) : ℂ))
    (fun m => e (2 * ((m : ℝ) ^ k) * α))
  change F_phi φ M k α =
      (φ ((M : ℝ) / (M : ℝ)) : ℂ) * F_pow k M α +
      ∑ m ∈ Finset.Icc 1 (M - 1),
        ((φ ((m : ℝ) / (M : ℝ)) : ℂ) - (φ (((m + 1 : ℕ) : ℝ) / (M : ℝ)) : ℂ)) * F_pow k m α at habel
  have hzero_small : ∀ m ∈ Finset.Icc 1 (M - 1), m < M / 3 →
      ((φ ((m : ℝ) / (M : ℝ)) : ℂ) - (φ (((m + 1 : ℕ) : ℝ) / (M : ℝ)) : ℂ)) * F_pow k m α = 0 := by
    intro m _ hlt
    have h1 : (m : ℝ) / (M : ℝ) < 1 / 2 := by
      rw [div_lt_iff₀ hMpos]
      have : 2 * m < M := by omega
      have : (2 * m : ℝ) < (M : ℝ) := by exact_mod_cast this
      linarith
    have h2 : ((m + 1 : ℕ) : ℝ) / (M : ℝ) < 1 / 2 := by
      rw [div_lt_iff₀ hMpos]
      have : 2 * (m + 1) < M := by omega
      have : (2 * (m + 1 : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast this
      linarith
    have hφ1 : φ ((m : ℝ) / (M : ℝ)) = 0 :=
      Function.notMem_support.mp fun hs => not_le.mpr h1 (hφsupp hs).1
    have hφ2 : φ (((m + 1 : ℕ) : ℝ) / (M : ℝ)) = 0 :=
      Function.notMem_support.mp fun hs => not_le.mpr h2 (hφsupp hs).1
    rw [hφ1, hφ2]; simp
  have hsum_restrict :
      ∑ m ∈ Finset.Icc 1 (M - 1),
        ((φ ((m : ℝ) / (M : ℝ)) : ℂ) - (φ (((m + 1 : ℕ) : ℝ) / (M : ℝ)) : ℂ)) * F_pow k m α =
      ∑ m ∈ Finset.Icc (M / 3) (M - 1),
        ((φ ((m : ℝ) / (M : ℝ)) : ℂ) - (φ (((m + 1 : ℕ) : ℝ) / (M : ℝ)) : ℂ)) * F_pow k m α := by
    symm
    refine Finset.sum_subset (fun m hm => Finset.mem_Icc.mpr (by
      have := Finset.mem_Icc.mp hm; omega)) fun m hm hmnot => ?_
    have hm' := Finset.mem_Icc.mp hm
    have hlt : m < M / 3 := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hmnot
      omega
    exact hzero_small m hm hlt
  rw [habel, hsum_restrict]
  have hterm1 : ‖(φ ((M : ℝ) / (M : ℝ)) : ℂ) * F_pow k M α‖ ≤ Kφ0 * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hφbdd _) (hF M (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) (norm_nonneg _) hKφ0
  have hterm2 : ‖∑ m ∈ Finset.Icc (M / 3) (M - 1),
      ((φ ((m : ℝ) / (M : ℝ)) : ℂ) - (φ (((m + 1 : ℕ) : ℝ) / (M : ℝ)) : ℂ)) * F_pow k m α‖ ≤
      Kφ1 * B := by
    calc _ ≤ ∑ m ∈ Finset.Icc (M / 3) (M - 1),
            ‖((φ ((m : ℝ) / (M : ℝ)) : ℂ) - (φ (((m + 1 : ℕ) : ℝ) / (M : ℝ)) : ℂ)) * F_pow k m α‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc (M / 3) (M - 1), (Kφ1 / (M : ℝ)) * B := by
          refine Finset.sum_le_sum fun m hm => ?_
          obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
          rw [← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hdiff : |φ ((m : ℝ) / (M : ℝ)) - φ (((m + 1 : ℕ) : ℝ) / (M : ℝ))| ≤ Kφ1 / (M : ℝ) := by
            refine (hφlip _ _).trans ?_
            have hsub : (m : ℝ) / (M : ℝ) - ((m + 1 : ℕ) : ℝ) / (M : ℝ) = -(1 / (M : ℝ)) := by
              push_cast; field_simp [hMpos.ne']; ring
            rw [hsub, abs_neg, abs_of_pos (by positivity)]; ring_nf; rfl
          exact mul_le_mul hdiff (hF m (Finset.mem_Icc.mpr ⟨hm_lo, by omega⟩))
            (norm_nonneg _) (by positivity)
      _ = ((Finset.Icc (M / 3) (M - 1)).card : ℝ) * ((Kφ1 / (M : ℝ)) * B) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * ((Kφ1 / (M : ℝ)) * B) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard : (Finset.Icc (M / 3) (M - 1)).card ≤ M := by
            rw [Nat.card_Icc]; omega
          exact_mod_cast hcard
      _ = Kφ1 * B := by field_simp [hMpos.ne']
  calc ‖(φ ((M : ℝ) / (M : ℝ)) : ℂ) * F_pow k M α + _‖
      ≤ ‖(φ ((M : ℝ) / (M : ℝ)) : ℂ) * F_pow k M α‖ + ‖_‖ := norm_add_le _ _
    _ ≤ Kφ0 * B + Kφ1 * B := add_le_add hterm1 hterm2
    _ = (Kφ0 + Kφ1) * B := by ring

lemma minor_dirichlet_Ioc {R₀ Q : ℕ} (hR₀ : 1 ≤ R₀) (h2RQ : 2 * R₀ < Q)
    {α : ℝ} (hα : α ∈ Set.Ioc (arcRad Q 1) (1 + arcRad Q 1) \ ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2) :
    ∃ q : ℕ, ∃ a : ℤ, R₀ < q ∧ q ≤ Q ∧ Int.gcd a q = 1 ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
  obtain ⟨⟨hα_lo, hα_hi⟩, hnot_maj⟩ := hα
  obtain ⟨q, a, hq1, hqQ, hcop, hlt⟩ :=
    Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.WeylFourth.dirichlet_approx α Q (by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have happrox_sq : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
    have hqQ_R : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
    have h1 : 1 / ((q : ℝ) * (Q : ℝ)) ≤ 1 / ((q : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (sq_pos_of_pos hqpos) (by nlinarith)
    exact hlt.le.trans h1
  refine ⟨q, a, ?_, hqQ, hcop, happrox_sq⟩
  by_contra hle
  push Not at hle
  have hqR : (q : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hle
  have h1Q : 1 / ((q : ℝ) * (Q : ℝ)) ≤ 1 / (Q : ℝ) :=
    one_div_le_one_div_of_le hQpos (le_mul_of_one_le_left hQpos.le (by exact_mod_cast hq1))
  dsimp only [arcRad] at hα_lo hα_hi
  rw [Nat.cast_one, one_mul] at hα_lo hα_hi
  have ha_ge1 : 1 ≤ a := by
    by_contra hle0
    have ha0 : (a : ℝ) ≤ 0 := by exact_mod_cast (by omega : a ≤ 0)
    have haq : (a : ℝ) / (q : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha0 hqpos.le
    have habs : α - (a : ℝ) / (q : ℝ) ≤ |α - (a : ℝ) / (q : ℝ)| := le_abs_self _
    linarith
  have ha_leq : a ≤ (q : ℤ) := by
    by_contra hgt
    have ha_ge : (q : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (by omega : (q : ℤ) + 1 ≤ a)
    have haq : 1 + 1 / (q : ℝ) ≤ (a : ℝ) / (q : ℝ) := by
      rw [show (1 : ℝ) + 1 / (q : ℝ) = ((q : ℝ) + 1) / (q : ℝ) by field_simp [hqpos.ne']]
      exact div_le_div_of_nonneg_right ha_ge hqpos.le
    have hgap : 1 / (Q : ℝ) + 1 / ((q : ℝ) * (Q : ℝ)) ≤ 1 / (q : ℝ) := by
      rw [show 1 / (Q : ℝ) + 1 / ((q : ℝ) * (Q : ℝ)) = ((q : ℝ) + 1) / ((q : ℝ) * (Q : ℝ)) by
        field_simp [hqpos.ne', hQpos.ne']]
      rw [div_le_div_iff₀ (mul_pos hqpos hQpos) hqpos]
      have hq1Q : (q : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast (by omega : q + 1 ≤ Q)
      nlinarith
    have habs : (a : ℝ) / (q : ℝ) - α ≤ |α - (a : ℝ) / (q : ℝ)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  set an : ℕ := a.toNat
  have han_eq : (an : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have han_1 : 1 ≤ an := by omega
  have han_q : an ≤ q := by omega
  have han_cop : Nat.Coprime an q := by
    unfold Nat.Coprime
    have h1 : Int.gcd (an : ℤ) (q : ℤ) = 1 := by rwa [han_eq]
    simpa [Int.gcd] using h1
  apply hnot_maj
  rw [Set.mem_iUnion₂]
  refine ⟨⟨q, an⟩, mem_arcIndex.mpr ⟨⟨hq1, hle⟩, ⟨han_1, han_q⟩, han_cop⟩, ?_⟩
  have hcast : (an : ℝ) = (a : ℝ) := by exact_mod_cast han_eq
  have hbounds := abs_le.mp hlt.le
  rw [← hcast] at hbounds
  exact ⟨by dsimp only [arcRad]; linarith [hbounds.1], by dsimp only [arcRad]; linarith [hbounds.2]⟩

lemma norm_F_phi_minor_cubic {φ : ℝ → ℝ} {Kφ0 Kφ1 : ℝ}
    (hKφ0 : 0 ≤ Kφ0) (hKφ1 : 0 ≤ Kφ1)
    (hφsupp : Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1)
    (hφbdd : ∀ x, |φ x| ≤ Kφ0) (hφlip : ∀ x y, |φ x - φ y| ≤ Kφ1 * |x - y|)
    (ηw : ℝ) (hηw : 0 < ηw) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M R₀ Q : ℕ) (α : ℝ),
      6 ≤ M → 2 ≤ R₀ → R₀ ≤ M / 3 → 2 * R₀ < Q → R₀ * Q ≤ (M / 3) ^ 3 →
      α ∈ Set.Ioc (arcRad Q 1) (1 + arcRad Q 1) \ ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2 →
      ‖F_phi φ M 3 α‖ ≤
        (Kφ0 + Kφ1) * C * (M : ℝ) ^ (1 + ηw) * (Real.log (M : ℝ) + 2) ^ (1 / 4 : ℝ) *
          (R₀ : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C, hC, hweyl⟩ :=
    Conjectures.Goldbach.SingleNCubicShiftFourGrh.WeylMinor.weyl_cubic_minor_bound ηw hηw
  refine ⟨C, hC, fun M R₀ Q α hM hR₀ hRM h2RQ hRQ hα => ?_⟩
  obtain ⟨⟨hα_lo, hα_hi⟩, hnot_maj⟩ := hα
  dsimp only [arcRad] at hα_lo hα_hi
  rw [Nat.cast_one, one_mul] at hα_lo hα_hi
  have hnot_arc : ∀ q ∈ Finset.Icc 1 R₀,
      ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        |α - (a : ℝ) / (q : ℝ)| > 1 / ((q : ℝ) * (Q : ℝ)) := by
    intro q hq a ha
    by_contra hle
    push Not at hle
    apply hnot_maj
    rw [Set.mem_iUnion₂]
    obtain ⟨haI, hacop⟩ := Finset.mem_filter.mp ha
    refine ⟨⟨q, a⟩, mem_arcIndex.mpr ⟨Finset.mem_Icc.mp hq, Finset.mem_Icc.mp haI, hacop⟩, ?_⟩
    have hb := abs_le.mp hle
    exact ⟨by dsimp only [arcRad]; linarith [hb.1], by dsimp only [arcRad]; linarith [hb.2]⟩
  set B : ℝ := C * (M : ℝ) ^ (1 + ηw) * (Real.log (M : ℝ) + 2) ^ (1 / 4 : ℝ) *
    (R₀ : ℝ) ^ (-(1 / 4 : ℝ))
  have hMpos : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hMpos
  have hB : 0 ≤ B := by positivity
  have hbound : ‖F_phi φ M 3 α‖ ≤ (Kφ0 + Kφ1) * B := by
    refine norm_F_phi_le_of_sup_F_pow hKφ0 hKφ1 hB hφsupp hφbdd hφlip hM fun m hm => ?_
    obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
    have hm2 : 2 ≤ m := by omega
    have hRm : R₀ ≤ m := hRM.trans hm_lo
    have hRQm : R₀ * Q ≤ m ^ 3 := hRQ.trans (Nat.pow_le_pow_left hm_lo 3)
    have hw := hweyl m R₀ Q α hm2 hR₀ hRm h2RQ hRQm hα_lo hα_hi hnot_arc
    change ‖F_pow 3 m α‖ ≤ _ at hw
    refine hw.trans ?_
    have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm_hi
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h1 : (m : ℝ) ^ (1 + ηw) ≤ (M : ℝ) ^ (1 + ηw) :=
      Real.rpow_le_rpow hm_pos.le hmM (by positivity)
    have h2 : (Real.log (m : ℝ) + 2) ^ (1 / 4 : ℝ) ≤ (Real.log (M : ℝ) + 2) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m) : (1 : ℝ) ≤ (m : ℝ))])
        (by linarith [Real.log_le_log hm_pos hmM]) (by norm_num)
    dsimp only [B]
    have hRnn : 0 ≤ (R₀ : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    have h12 : C * (m : ℝ) ^ (1 + ηw) * (Real.log (m : ℝ) + 2) ^ (1 / 4 : ℝ) ≤
        C * (M : ℝ) ^ (1 + ηw) * (Real.log (M : ℝ) + 2) ^ (1 / 4 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 hC.le) h2 (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right h12 hRnn
  simpa only [B, mul_assoc] using hbound

lemma norm_F_phi_minor_quartic {φ : ℝ → ℝ} {Kφ0 Kφ1 : ℝ}
    (hKφ0 : 0 ≤ Kφ0) (hKφ1 : 0 ≤ Kφ1)
    (hφsupp : Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1)
    (hφbdd : ∀ x, |φ x| ≤ Kφ0) (hφlip : ∀ x y, |φ x - φ y| ≤ Kφ1 * |x - y|)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M R₀ Q : ℕ) (α : ℝ),
      6 ≤ M → 2 ≤ R₀ → R₀ ≤ M / 3 → 2 * R₀ < Q → R₀ * Q ≤ (M / 3) ^ 4 →
      α ∈ Set.Ioc (arcRad Q 1) (1 + arcRad Q 1) \ ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2 →
      ‖F_phi φ M 4 α‖ ≤
        (Kφ0 + Kφ1) * C * (M : ℝ) ^ (1 + 3 * δ / 4) * (1 + Real.log (M : ℝ)) ^ (1 / 8 : ℝ) *
          (R₀ : ℝ) ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨C_div, hCdiv, hdiv⟩ :=
    Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.WeylFourth.card_divisors_le_rpow δ hδ
  set C8 : ℝ := 712 + 720000 * C_div ^ 2 * (48 : ℝ) ^ (2 * δ)
  have hC8 : 0 < C8 := by positivity
  refine ⟨C8 ^ (1 / 8 : ℝ), Real.rpow_pos_of_pos hC8 _, fun M R₀ Q α hM hR₀ hRM h2RQ hRQ hα => ?_⟩
  obtain ⟨q, a, hq_lo, hq_hi, hcop, happrox⟩ := minor_dirichlet_Ioc (by omega) h2RQ hα
  have hMpos : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hRpos : (0 : ℝ) < (R₀ : ℝ) := by positivity
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hMpos
  set B : ℝ := C8 ^ (1 / 8 : ℝ) * (M : ℝ) ^ (1 + 3 * δ / 4) *
    (1 + Real.log (M : ℝ)) ^ (1 / 8 : ℝ) * (R₀ : ℝ) ^ (-(1 / 8 : ℝ))
  have hB : 0 ≤ B := by positivity
  have hbound : ‖F_phi φ M 4 α‖ ≤ (Kφ0 + Kφ1) * B := by
    refine norm_F_phi_le_of_sup_F_pow hKφ0 hKφ1 hB hφsupp hφbdd hφlip hM fun m hm => ?_
    obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
    have hRm : R₀ ≤ m := hRM.trans hm_lo
    have hRQm : R₀ * Q ≤ m ^ 4 := hRQ.trans (Nat.pow_le_pow_left hm_lo 4)
    have hQM : (Q : ℝ) ≤ (m : ℝ) ^ 4 / (R₀ : ℝ) := by
      rw [le_div_iff₀ hRpos]
      have hcast : ((R₀ * Q : ℕ) : ℝ) ≤ ((m ^ 4 : ℕ) : ℝ) := by exact_mod_cast hRQm
      push_cast at hcast
      linarith
    have hw8 := Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.WeylFourth.weyl_minor_arc_pow8_bound
      hδ hCdiv hdiv (by omega : 1 ≤ R₀) hRm hq_lo hq_hi hQM hcop happrox
    change ‖F_pow 4 m α‖ ^ 8 ≤ C8 * ((m : ℝ) ^ (8 + 6 * δ) * (1 + Real.log (m : ℝ)) / (R₀ : ℝ)) at hw8
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm_hi
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hw8M : ‖F_pow 4 m α‖ ^ 8 ≤
        C8 * ((M : ℝ) ^ (8 + 6 * δ) * (1 + Real.log (M : ℝ)) / (R₀ : ℝ)) := by
      refine hw8.trans (mul_le_mul_of_nonneg_left ?_ hC8.le)
      apply div_le_div_of_nonneg_right _ hRpos.le
      exact mul_le_mul (Real.rpow_le_rpow hm_pos.le hmM (by positivity))
        (by linarith [Real.log_le_log hm_pos hmM]) (by linarith) (by positivity)
    have hB8 : B ^ 8 = C8 * ((M : ℝ) ^ (8 + 6 * δ) * (1 + Real.log (M : ℝ)) / (R₀ : ℝ)) := by
      dsimp only [B]
      rw [mul_pow, mul_pow, mul_pow]
      have h1 : (C8 ^ (1 / 8 : ℝ)) ^ 8 = C8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hC8.le]; norm_num
      have h2 : ((M : ℝ) ^ (1 + 3 * δ / 4)) ^ 8 = (M : ℝ) ^ (8 + 6 * δ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
      have h3 : ((1 + Real.log (M : ℝ)) ^ (1 / 8 : ℝ)) ^ 8 = 1 + Real.log (M : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      have h4 : ((R₀ : ℝ) ^ (-(1 / 8 : ℝ))) ^ 8 = (R₀ : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le]
        norm_num
        exact Real.rpow_neg_one (R₀ : ℝ)
      rw [h1, h2, h3, h4, div_eq_mul_inv]; ring
    rw [← hB8] at hw8M
    by_contra hlt
    push Not at hlt
    have hpow := pow_lt_pow_left₀ hlt hB (by norm_num : 8 ≠ 0)
    linarith
  simpa only [B, mul_assoc] using hbound

lemma minor_integral_bound {W φ : ℝ → ℝ} {KW0 B : ℝ}
    (hKW0 : 0 ≤ KW0) (hWbdd : ∀ x, |W x| ≤ KW0) (hB : 0 ≤ B)
    {N M k R₀ Q : ℕ} (hN : 2 ≤ N) (_hR₀ : 1 ≤ R₀) (_h2RQ : 2 * R₀ < Q)
    (hsup : ∀ α ∈ Set.Ioc (arcRad Q 1) (1 + arcRad Q 1) \ ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2,
      ‖F_phi φ M k α‖ ≤ B) :
    let minorSet : Set ℝ :=
      Set.Ioc (arcRad Q 1) (1 + arcRad Q 1) \ ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2
    ‖∫ α in minorSet, P_sum W N α ^ 2 * F_phi φ M k α * e (-(N : ℝ) * α)‖ ≤
      B * (2 * KW0 ^ 2 * (N : ℝ) * Real.log (N : ℝ)) := by
  intro minorSet
  have hPcont : Continuous (fun α : ℝ => ‖P_sum W N α‖ ^ 2) :=
    (continuous_norm.comp (P_sum_continuous W N)).pow 2
  have hFcont : Continuous (fun α : ℝ => P_sum W N α ^ 2 * F_phi φ M k α * e (-(N : ℝ) * α)) :=
    (((P_sum_continuous W N).pow 2).mul (F_phi_continuous φ M k)).mul
      (continuous_e.comp (continuous_const.mul continuous_id))
  have hint_P_Ioc : IntegrableOn (fun α : ℝ => ‖P_sum W N α‖ ^ 2)
      (Set.Ioc (arcRad Q 1) (1 + arcRad Q 1)) volume := hPcont.integrableOn_Ioc
  have hmin_sub : minorSet ⊆ Set.Ioc (arcRad Q 1) (1 + arcRad Q 1) := Set.sdiff_subset
  have hmin_meas : MeasurableSet minorSet :=
    measurableSet_Ioc.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc)
  have hint_norm : IntegrableOn (fun α : ℝ => ‖P_sum W N α ^ 2 * F_phi φ M k α * e (-(N : ℝ) * α)‖)
      minorSet volume := (continuous_norm.comp hFcont).integrableOn_Ioc.mono_set hmin_sub
  have hint_rhs : IntegrableOn (fun α : ℝ => B * ‖P_sum W N α‖ ^ 2) minorSet volume :=
    (hint_P_Ioc.mono_set hmin_sub).const_mul B
  have hPper : Function.Periodic (fun α : ℝ => ‖P_sum W N α‖ ^ 2) 1 := fun α => by
    simp [P_sum_periodic W N α]
  calc ‖∫ α in minorSet, P_sum W N α ^ 2 * F_phi φ M k α * e (-(N : ℝ) * α)‖
      ≤ ∫ α in minorSet, ‖P_sum W N α ^ 2 * F_phi φ M k α * e (-(N : ℝ) * α)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ α in minorSet, B * ‖P_sum W N α‖ ^ 2 := by
        refine MeasureTheory.setIntegral_mono_on hint_norm hint_rhs hmin_meas fun α hα => ?_
        rw [norm_mul, norm_mul, norm_pow, norm_e, mul_one, mul_comm]
        exact mul_le_mul_of_nonneg_right (hsup α hα) (sq_nonneg _)
    _ = B * ∫ α in minorSet, ‖P_sum W N α‖ ^ 2 := MeasureTheory.integral_const_mul B _
    _ ≤ B * ∫ α in Set.Ioc (arcRad Q 1) (1 + arcRad Q 1), ‖P_sum W N α‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (MeasureTheory.setIntegral_mono_set hint_P_Ioc
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            (Filter.Eventually.of_forall fun _ h => hmin_sub h)) hB
    _ = B * intervalIntegral (fun α : ℝ => ‖P_sum W N α‖ ^ 2) (arcRad Q 1) (1 + arcRad Q 1) volume := by
        rw [intervalIntegral.integral_of_le (by linarith)]
    _ = B * intervalIntegral (fun α : ℝ => ‖P_sum W N α‖ ^ 2) 0 1 volume := by
        have h := hPper.intervalIntegral_add_eq (arcRad Q 1) 0
        have h1 : arcRad Q 1 + 1 = 1 + arcRad Q 1 := by ring
        rw [h1, zero_add] at h; rw [h]
    _ ≤ B * (2 * KW0 ^ 2 * (N : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (parseval_P_le hKW0 hWbdd N hN) hB

/-! ## Section 3: Totient bounds and major-arc replacement error via Gallagher/GRH -/

lemma nat_pow_three_le_sixteen_mul_totient_pow_four (q : ℕ) (hq : 1 ≤ q) :
    q ^ 3 ≤ 16 * q.totient ^ 4 := by
  have hq0 : q ≠ 0 := by omega
  have hq_prod : q = ∏ p ∈ q.primeFactors, p ^ (q.factorization p) := by
    simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hq0).symm
  have hphi_prod : q.totient = ∏ p ∈ q.primeFactors, p ^ (q.factorization p - 1) * (p - 1) := by
    rw [Nat.totient_eq_prod_factorization hq0, Finsupp.prod, Nat.support_factorization]
  have hfactor : ∀ p ∈ q.primeFactors,
      (p ^ (q.factorization p)) ^ 3 ≤
        (if p = 2 then 8 else if p = 3 then 2 else 1) *
          (p ^ (q.factorization p - 1) * (p - 1)) ^ 4 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have he1 : 1 ≤ q.factorization p :=
      (hpr.dvd_iff_one_le_factorization hq0).mp (Nat.dvd_of_mem_primeFactors hp)
    have hpow_lhs : (p ^ (q.factorization p)) ^ 3 = p ^ (3 * (q.factorization p - 1)) * p ^ 3 := by
      have heq : q.factorization p = (q.factorization p - 1) + 1 := by omega
      calc (p ^ (q.factorization p)) ^ 3
          = (p ^ (q.factorization p - 1) * p) ^ 3 := by rw [← pow_succ, ← heq]
        _ = p ^ (3 * (q.factorization p - 1)) * p ^ 3 := by
            rw [mul_pow, ← pow_mul, mul_comm (q.factorization p - 1) 3]
    have hpow_rhs : (p ^ (q.factorization p - 1) * (p - 1)) ^ 4 =
        p ^ (3 * (q.factorization p - 1)) * p ^ (q.factorization p - 1) * (p - 1) ^ 4 := by
      rw [mul_pow, ← pow_mul]
      have h4 : (q.factorization p - 1) * 4 = 3 * (q.factorization p - 1) + (q.factorization p - 1) := by ring
      rw [h4, pow_add]
    have hp_ge1 : 1 ≤ p ^ (q.factorization p - 1) := Nat.one_le_pow _ _ hpr.pos
    have hcore : p ^ 3 ≤ (if p = 2 then 8 else if p = 3 then 2 else 1) * (p - 1) ^ 4 := by
      by_cases h2 : p = 2
      · subst h2; norm_num
      · by_cases h3 : p = 3
        · subst h3; norm_num
        · rw [ite_eq_right h2, ite_eq_right h3, one_mul]
          have hp5 : 5 ≤ p := by
            by_contra hlt
            have : p = 4 := by have := hpr.two_le; omega
            exact (by decide : ¬ Nat.Prime 4) (this ▸ hpr)
          set t := p - 5
          have hpeq : p = t + 5 := by omega
          have hpsub : p - 1 = t + 4 := by omega
          rw [hpsub, hpeq]
          nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
    rw [hpow_lhs, hpow_rhs]
    calc p ^ (3 * (q.factorization p - 1)) * p ^ 3
        ≤ p ^ (3 * (q.factorization p - 1)) *
            ((if p = 2 then 8 else if p = 3 then 2 else 1) * (p - 1) ^ 4) :=
          Nat.mul_le_mul_left _ hcore
      _ = (if p = 2 then 8 else if p = 3 then 2 else 1) *
            (p ^ (3 * (q.factorization p - 1)) * 1 * (p - 1) ^ 4) := by ring
      _ ≤ (if p = 2 then 8 else if p = 3 then 2 else 1) *
            (p ^ (3 * (q.factorization p - 1)) * p ^ (q.factorization p - 1) * (p - 1) ^ 4) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp_ge1))
  have hconst_le : ∏ p ∈ q.primeFactors, (if p = 2 then 8 else if p = 3 then 2 else 1) ≤ 16 := by
    have hrest_one : ∀ s : Finset ℕ, 2 ∉ s → 3 ∉ s →
        ∏ p ∈ s, (if p = 2 then 8 else if p = 3 then 2 else 1) = 1 := by
      intro s h2 h3
      refine Finset.prod_eq_one fun p hp => ?_
      have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hp)
      have hp3 : p ≠ 3 := fun heq => h3 (heq ▸ hp)
      simp [hp2, hp3]
    by_cases h2 : 2 ∈ q.primeFactors
    · rw [← Finset.mul_prod_erase _ _ h2]
      simp only [ite_true]
      by_cases h3 : 3 ∈ q.primeFactors.erase 2
      · rw [← Finset.mul_prod_erase _ _ h3]
        have h1 := hrest_one ((q.primeFactors.erase 2).erase 3)
          (fun h => (Finset.notMem_erase 2 _) (Finset.mem_of_mem_erase h)) (Finset.notMem_erase 3 _)
        rw [h1]; norm_num
      · rw [hrest_one (q.primeFactors.erase 2) (Finset.notMem_erase 2 _) h3]; norm_num
    · by_cases h3 : 3 ∈ q.primeFactors
      · rw [← Finset.mul_prod_erase _ _ h3]
        have h1 := hrest_one (q.primeFactors.erase 3)
          (fun h => h2 (Finset.mem_of_mem_erase h)) (Finset.notMem_erase 3 _)
        rw [h1]; norm_num
      · rw [hrest_one q.primeFactors h2 h3]; norm_num
  calc q ^ 3
      = ∏ p ∈ q.primeFactors, (p ^ (q.factorization p)) ^ 3 := by
        conv_lhs => rw [hq_prod]
        exact (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ p ∈ q.primeFactors,
          ((if p = 2 then 8 else if p = 3 then 2 else 1) *
            (p ^ (q.factorization p - 1) * (p - 1)) ^ 4) :=
        Finset.prod_le_prod hfactor
    _ = (∏ p ∈ q.primeFactors, (if p = 2 then 8 else if p = 3 then 2 else 1)) * q.totient ^ 4 := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow, ← hphi_prod]
    _ ≤ 16 * q.totient ^ 4 := Nat.mul_le_mul_right _ hconst_le

lemma totient_ge_half_rpow_three_fourths (q : ℕ) (hq : 1 ≤ q) :
    (1 / 2 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) ≤ (q.totient : ℝ) := by
  have h4 : ((1 / 2 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ)) ^ 4 ≤ (q.totient : ℝ) ^ 4 := by
    rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (3 / 4 : ℝ)) 4,
      ← Real.rpow_mul (Nat.cast_nonneg q)]
    have hexp : (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    have hnat : (q : ℝ) ^ 3 ≤ 16 * (q.totient : ℝ) ^ 4 := by
      exact_mod_cast nat_pow_three_le_sixteen_mul_totient_pow_four q hq
    linarith
  by_contra hlt
  push Not at hlt
  have hpow := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by norm_num : 4 ≠ 0)
  linarith

lemma inv_totient_sq_le_four_div_rpow (q : ℕ) (hq : 1 ≤ q) :
    (1 : ℝ) / ((q.totient : ℝ) ^ 2) ≤ 4 / ((q : ℝ) ^ (3 / 2 : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hsq : (1 / 4 : ℝ) * (q : ℝ) ^ (3 / 2 : ℝ) ≤ (q.totient : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) (totient_ge_half_rpow_three_fourths q hq) 2
    rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (3 / 4 : ℝ)) 2,
      ← Real.rpow_mul hqpos.le] at h1
    have hexp : (3 / 4 : ℝ) * ((2 : ℕ) : ℝ) = (3 / 2 : ℝ) := by norm_num
    rw [hexp] at h1
    linarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hphi_pos) (Real.rpow_pos_of_pos hqpos _)]
  linarith

lemma sum_inv_totient_le (R₀ : ℕ) :
    ∑ q ∈ Finset.Icc 1 R₀, (1 : ℝ) / (q.totient : ℝ) ≤ 8 * (R₀ : ℝ) ^ (1 / 4 : ℝ) := by
  have hstep : ∀ q : ℕ, 1 ≤ q →
      (1 : ℝ) / (q.totient : ℝ) ≤
        8 * ((q : ℝ) ^ (1 / 4 : ℝ) - ((q - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
    intro q hq
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have h1 : (1 : ℝ) / (q.totient : ℝ) ≤ 2 / ((q : ℝ) ^ (3 / 4 : ℝ)) := by
      rw [div_le_div_iff₀ hphi_pos (Real.rpow_pos_of_pos hqpos _)]
      linarith [totient_ge_half_rpow_three_fourths q hq]
    set a : ℝ := (q : ℝ) ^ (1 / 4 : ℝ)
    set b : ℝ := ((q - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hqpos _
    have hb_nn : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hba : b ≤ a := Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.sub_le q 1) (by norm_num)
    have ha4 : a ^ 4 = (q : ℝ) := by
      dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]; norm_num
    have hb4 : b ^ 4 = (q : ℝ) - 1 := by
      dsimp only [b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      have hsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub hq, Nat.cast_one]
      norm_num [hsub]
    have ha3 : a ^ 3 = (q : ℝ) ^ (3 / 4 : ℝ) := by
      dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]; norm_num
    have hfac : (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) = 1 := by
      have : (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) = a ^ 4 - b ^ 4 := by ring
      rw [this, ha4, hb4]; ring
    have hsum_le : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 * a ^ 3 := by
      have h1' : a ^ 2 * b ≤ a ^ 3 := by nlinarith [sq_nonneg a]
      have h2' : a * b ^ 2 ≤ a ^ 3 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have h3' : b ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hb_nn hba 3
      linarith
    have h2 : 2 / ((q : ℝ) ^ (3 / 4 : ℝ)) ≤ 8 * (a - b) := by
      rw [← ha3, div_le_iff₀ (pow_pos ha_pos 3)]
      nlinarith [sub_nonneg.mpr hba]
    exact h1.trans h2
  have htele : ∀ n : ℕ,
      ∑ q ∈ Finset.Icc 1 n, 8 * ((q : ℝ) ^ (1 / 4 : ℝ) - ((q - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) =
        8 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih]
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub]; ring
  calc ∑ q ∈ Finset.Icc 1 R₀, (1 : ℝ) / (q.totient : ℝ)
      ≤ ∑ q ∈ Finset.Icc 1 R₀, 8 * ((q : ℝ) ^ (1 / 4 : ℝ) - ((q - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) :=
        Finset.sum_le_sum fun q hq => hstep q (Finset.mem_Icc.mp hq).1
    _ = 8 * (R₀ : ℝ) ^ (1 / 4 : ℝ) := htele R₀

lemma sum_inv_totient_sq_tail (B L : ℕ) (hB : 1 ≤ B) :
    ∑ r ∈ Finset.Ioc B L, (1 : ℝ) / ((r.totient : ℝ) ^ 2) ≤ 8 / Real.sqrt (B : ℝ) := by
  calc ∑ r ∈ Finset.Ioc B L, (1 : ℝ) / ((r.totient : ℝ) ^ 2)
      ≤ ∑ r ∈ Finset.Ioc B L, 4 * ((1 : ℝ) / ((r : ℝ) ^ (3 / 2 : ℝ))) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
        refine (inv_totient_sq_le_four_div_rpow r hr1).trans_eq (by ring)
    _ = 4 * ∑ r ∈ Finset.Ioc B L, (1 : ℝ) / ((r : ℝ) ^ (3 / 2 : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ 4 * (2 / Real.sqrt (B : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_rpow_three_halves_tail B hB L) (by norm_num)
    _ = 8 / Real.sqrt (B : ℝ) := by ring

lemma sum_inv_totient_sq_Icc (L : ℕ) :
    ∑ r ∈ Finset.Icc 1 L, (1 : ℝ) / ((r.totient : ℝ) ^ 2) ≤ 9 := by
  by_cases hL : L = 0
  · subst hL; simp
  · have hsplit : Finset.Icc 1 L = insert 1 (Finset.Ioc 1 L) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail := sum_inv_totient_sq_tail 1 L le_rfl
    simp only [Nat.totient_one, Nat.cast_one, one_pow, div_one, Real.sqrt_one] at htail ⊢
    linarith

lemma card_coprime_Icc (q : ℕ) (hq : 1 ≤ q) :
    ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card = q.totient := by
  have hbij : ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card =
      ((Finset.range q).filter (fun a => Nat.Coprime a q)).card := by
    refine Finset.card_bij (fun c _ => c % q) ?_ ?_ ?_
    · intro c hc
      obtain ⟨_, hcop⟩ := Finset.mem_filter.mp hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt c (by omega)), ?_⟩
      unfold Nat.Coprime at hcop ⊢
      rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact hcop
    · intro a ha b hb hab
      obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      obtain ⟨hb1, hbq⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
      by_cases haq' : a = q <;> by_cases hbq' : b = q
      · rw [haq', hbq']
      · rw [haq', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
      · rw [hbq', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab; exact hab
    · intro a ha
      obtain ⟨haR, hcop⟩ := Finset.mem_filter.mp ha
      have halt : a < q := Finset.mem_range.mp haR
      by_cases ha0 : a = 0
      · subst ha0
        have hq1 : q = 1 := by simpa using hcop.gcd_eq_one
        refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq, le_rfl⟩, by rw [hq1]; simp⟩, Nat.mod_self q⟩
      · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, halt.le⟩, hcop⟩, Nat.mod_eq_of_lt halt⟩
  rw [hbij, Nat.totient_eq_card_coprime]
  congr 1; ext a; simp [Nat.coprime_comm]

lemma major_arc_replacement_bound
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {W φ : ℝ → ℝ} (hW : ∀ j : ℕ, ContDiff ℝ j W) (hW0 : ∀ x, 0 ≤ W x)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    {KW0 Kφ0 : ℝ} (hKW0 : 0 ≤ KW0) (hWbdd : ∀ x, |W x| ≤ KW0)
    (hKφ0 : 0 ≤ Kφ0) (hφbdd : ∀ x, |φ x| ≤ Kφ0) :
    ∃ C_gal : ℝ, 0 < C_gal ∧ ∃ N_gal : ℕ, 16 ≤ N_gal ∧
      ∀ (N M k R₀ Q : ℕ), N_gal ≤ N → 1 ≤ R₀ → R₀ ^ 4 ≤ N → 2 * R₀ < Q → R₀ * Q ≤ N →
        ‖∑ q ∈ Finset.Icc 1 R₀,
          ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
            intervalIntegral (fun β : ℝ =>
              (P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - M_arc_fn W N q β ^ 2) *
                F_phi φ M k ((a : ℝ) / (q : ℝ) + β) *
                e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
              (-arcRad Q q) (arcRad Q q) volume‖ ≤
        Kφ0 * (M : ℝ) * (N : ℝ) *
          (C_gal * (Real.log (N : ℝ)) ^ 2 * ((R₀ : ℝ) / (Q : ℝ)) +
            2 * Real.sqrt (8 * KW0 ^ 2 * (R₀ : ℝ) ^ (1 / 4 : ℝ)) *
              Real.sqrt (C_gal * (Real.log (N : ℝ)) ^ 2 * ((R₀ : ℝ) / (Q : ℝ)))) := by
  obtain ⟨C_gal, hCgal, N_gal, hNgal, hGal⟩ :=
    Conjectures.Goldbach.SingleNGallagherMajorArcGrh hGRH W hW hW0 hWsupp
  refine ⟨C_gal, hCgal, N_gal, hNgal, fun N M k R₀ Q hN hR₀ hR4N h2RQ hRQN => ?_⟩
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let A_arc : (Σ _ : ℕ, ℕ) → ℝ := fun x =>
    intervalIntegral (fun β : ℝ =>
      ‖P_sum W N ((x.2 : ℝ) / (x.1 : ℝ) + β) - M_arc_fn W N x.1 β‖ ^ 2)
      (-arcRad Q x.1) (arcRad Q x.1) volume
  let B_arc : (Σ _ : ℕ, ℕ) → ℝ := fun x =>
    intervalIntegral (fun β : ℝ => ‖M_arc_fn W N x.1 β‖ ^ 2)
      (-arcRad Q x.1) (arcRad Q x.1) volume
  have hA_nn : ∀ x ∈ arcIndex R₀, 0 ≤ A_arc x := fun x _ =>
    intervalIntegral.integral_nonneg (by dsimp only [arcRad]; linarith [show (0 : ℝ) ≤ 1 / ((x.1 : ℝ) * (Q : ℝ)) by positivity])
      fun _ _ => sq_nonneg _
  have hB_nn : ∀ x ∈ arcIndex R₀, 0 ≤ B_arc x := fun x _ =>
    intervalIntegral.integral_nonneg (by dsimp only [arcRad]; linarith [show (0 : ℝ) ≤ 1 / ((x.1 : ℝ) * (Q : ℝ)) by positivity])
      fun _ _ => sq_nonneg _
  have hper_arc : ∀ x ∈ arcIndex R₀,
      ‖intervalIntegral (fun β : ℝ =>
        (P_sum W N ((x.2 : ℝ) / (x.1 : ℝ) + β) ^ 2 - M_arc_fn W N x.1 β ^ 2) *
          F_phi φ M k ((x.2 : ℝ) / (x.1 : ℝ) + β) *
          e (-(N : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ) + β)))
        (-arcRad Q x.1) (arcRad Q x.1) volume‖ ≤
      Kφ0 * (M : ℝ) * (A_arc x + 2 * Real.sqrt (B_arc x) * Real.sqrt (A_arc x)) := by
    intro x _
    have hrad0 : 0 ≤ arcRad Q x.1 := by dsimp only [arcRad]; positivity
    have hPcont : Continuous (fun β : ℝ => P_sum W N ((x.2 : ℝ) / (x.1 : ℝ) + β)) :=
      (P_sum_continuous W N).comp (continuous_const.add continuous_id)
    have hMcont : Continuous (M_arc_fn W N x.1) := M_arc_continuous W N x.1
    have hcont_diff : Continuous (fun β : ℝ => ‖P_sum W N ((x.2 : ℝ) / (x.1 : ℝ) + β) - M_arc_fn W N x.1 β‖) :=
      continuous_norm.comp (hPcont.sub hMcont)
    have hcont_M : Continuous (fun β : ℝ => ‖M_arc_fn W N x.1 β‖) := continuous_norm.comp hMcont
    have hcont_lhs : Continuous (fun β : ℝ =>
        ‖(P_sum W N ((x.2 : ℝ) / (x.1 : ℝ) + β) ^ 2 - M_arc_fn W N x.1 β ^ 2) *
          F_phi φ M k ((x.2 : ℝ) / (x.1 : ℝ) + β) *
          e (-(N : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ) + β))‖) :=
      continuous_norm.comp ((((hPcont.pow 2).sub (hMcont.pow 2)).mul
        ((F_phi_continuous φ M k).comp (continuous_const.add continuous_id))).mul
        (continuous_e.comp (continuous_const.mul (continuous_const.add continuous_id))))
    have hpt : ∀ β : ℝ,
        ‖(P_sum W N ((x.2 : ℝ) / (x.1 : ℝ) + β) ^ 2 - M_arc_fn W N x.1 β ^ 2) *
          F_phi φ M k ((x.2 : ℝ) / (x.1 : ℝ) + β) *
          e (-(N : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ) + β))‖ ≤
        Kφ0 * (M : ℝ) *
          (‖P_sum W N ((x.2 : ℝ) / (x.1 : ℝ) + β) - M_arc_fn W N x.1 β‖ ^ 2 +
            2 * (‖M_arc_fn W N x.1 β‖ *
              ‖P_sum W N ((x.2 : ℝ) / (x.1 : ℝ) + β) - M_arc_fn W N x.1 β‖)) := by
      intro β
      set u := P_sum W N ((x.2 : ℝ) / (x.1 : ℝ) + β)
      set v := M_arc_fn W N x.1 β
      have hsq_id : u ^ 2 - v ^ 2 = (u - v) ^ 2 + 2 * v * (u - v) := by ring
      have hnorm_sq : ‖u ^ 2 - v ^ 2‖ ≤ ‖u - v‖ ^ 2 + 2 * (‖v‖ * ‖u - v‖) := by
        rw [hsq_id]
        calc ‖(u - v) ^ 2 + 2 * v * (u - v)‖
            ≤ ‖(u - v) ^ 2‖ + ‖2 * v * (u - v)‖ := norm_add_le _ _
          _ = ‖u - v‖ ^ 2 + 2 * (‖v‖ * ‖u - v‖) := by
              rw [norm_pow, norm_mul, norm_mul, Complex.norm_ofNat]; ring
      rw [norm_mul, norm_mul, norm_e, mul_one]
      calc ‖u ^ 2 - v ^ 2‖ * ‖F_phi φ M k ((x.2 : ℝ) / (x.1 : ℝ) + β)‖
          ≤ (‖u - v‖ ^ 2 + 2 * (‖v‖ * ‖u - v‖)) * (Kφ0 * (M : ℝ)) :=
            mul_le_mul hnorm_sq (norm_F_phi_le hKφ0 hφbdd M k _) (norm_nonneg _) (by positivity)
        _ = Kφ0 * (M : ℝ) * (‖u - v‖ ^ 2 + 2 * (‖v‖ * ‖u - v‖)) := mul_comm _ _
    calc ‖intervalIntegral _ (-arcRad Q x.1) (arcRad Q x.1) volume‖
        ≤ intervalIntegral (fun β =>
            ‖(P_sum W N ((x.2 : ℝ) / (x.1 : ℝ) + β) ^ 2 - M_arc_fn W N x.1 β ^ 2) *
              F_phi φ M k ((x.2 : ℝ) / (x.1 : ℝ) + β) *
              e (-(N : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ) + β))‖)
            (-arcRad Q x.1) (arcRad Q x.1) volume :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ intervalIntegral (fun β => Kφ0 * (M : ℝ) *
            (‖P_sum W N ((x.2 : ℝ) / (x.1 : ℝ) + β) - M_arc_fn W N x.1 β‖ ^ 2 +
              2 * (‖M_arc_fn W N x.1 β‖ *
                ‖P_sum W N ((x.2 : ℝ) / (x.1 : ℝ) + β) - M_arc_fn W N x.1 β‖)))
            (-arcRad Q x.1) (arcRad Q x.1) volume :=
          intervalIntegral.integral_mono_on (by linarith) (hcont_lhs.intervalIntegrable _ _)
            ((continuous_const.mul ((hcont_diff.pow 2).add
              (continuous_const.mul (hcont_M.mul hcont_diff)))).intervalIntegrable _ _)
            fun β _ => hpt β
      _ = Kφ0 * (M : ℝ) * (A_arc x + 2 * intervalIntegral (fun β =>
            ‖M_arc_fn W N x.1 β‖ * ‖P_sum W N ((x.2 : ℝ) / (x.1 : ℝ) + β) - M_arc_fn W N x.1 β‖)
            (-arcRad Q x.1) (arcRad Q x.1) volume) := by
          rw [intervalIntegral.integral_const_mul]
          have hadd := intervalIntegral.integral_add
            (f := fun β : ℝ => ‖P_sum W N ((x.2 : ℝ) / (x.1 : ℝ) + β) - M_arc_fn W N x.1 β‖ ^ 2)
            (g := fun β : ℝ => 2 * (‖M_arc_fn W N x.1 β‖ *
              ‖P_sum W N ((x.2 : ℝ) / (x.1 : ℝ) + β) - M_arc_fn W N x.1 β‖))
            (a := -arcRad Q x.1) (b := arcRad Q x.1) (μ := volume)
            ((hcont_diff.pow 2).intervalIntegrable _ _)
            ((continuous_const.mul (hcont_M.mul hcont_diff)).intervalIntegrable _ _)
          rw [hadd, intervalIntegral.integral_const_mul]
      _ ≤ Kφ0 * (M : ℝ) * (A_arc x + 2 * (Real.sqrt (B_arc x) * Real.sqrt (A_arc x))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply add_le_add le_rfl
          exact mul_le_mul_of_nonneg_left
            (integral_mul_le_sqrt_mul_sqrt (by linarith) _ _ hcont_M hcont_diff
              (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) (by norm_num)
      _ = Kφ0 * (M : ℝ) * (A_arc x + 2 * Real.sqrt (B_arc x) * Real.sqrt (A_arc x)) := by ring
  have hsumA : ∑ x ∈ arcIndex R₀, A_arc x ≤
      (N : ℝ) * (C_gal * (Real.log (N : ℝ)) ^ 2 * ((R₀ : ℝ) / (Q : ℝ))) := by
    rw [arcIndex, Finset.sum_sigma]
    calc ∑ q ∈ Finset.Icc 1 R₀, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), A_arc ⟨q, a⟩
        ≤ ∑ q ∈ Finset.Icc 1 R₀, (C_gal * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (Q : ℝ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨hq1, hqR⟩ := Finset.mem_Icc.mp hq
          have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
          have hswap : ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), A_arc ⟨q, a⟩ =
              intervalIntegral (fun β : ℝ =>
                ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
                  ‖P_sum W N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W N q β‖ ^ 2)
                (-arcRad Q q) (arcRad Q q) volume := by
            symm
            exact intervalIntegral.integral_finsetSum fun a _ =>
              ((continuous_norm.comp (((P_sum_continuous W N).comp
                (continuous_const.add continuous_id)).sub (M_arc_continuous W N q))).pow 2).intervalIntegrable _ _
          rw [hswap]
          have hq4N : q ^ 4 ≤ N := (Nat.pow_le_pow_left hqR 4).trans hR4N
          have hΔlo : 1 / (N : ℝ) ≤ arcRad Q q := by
            dsimp only [arcRad]
            apply one_div_le_one_div_of_le (mul_pos hqpos hQpos)
            have hmul : q * Q ≤ N := (Nat.mul_le_mul_right Q hqR).trans hRQN
            exact_mod_cast hmul
          have hΔhi : arcRad Q q ≤ 1 / (2 * (q : ℝ)) := by
            dsimp only [arcRad]
            apply one_div_le_one_div_of_le (by positivity)
            have h2Q : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 2 ≤ Q)
            nlinarith
          have hg : intervalIntegral (fun β : ℝ =>
                ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
                  ‖P_sum W N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W N q β‖ ^ 2)
                (-arcRad Q q) (arcRad Q q) volume ≤
              C_gal * (q : ℝ) * arcRad Q q * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
            hGal N q (arcRad Q q) hN hq1 hq4N hΔlo hΔhi
          have hcancel : C_gal * (q : ℝ) * arcRad Q q * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 =
              C_gal * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (Q : ℝ) := by
            dsimp only [arcRad]; field_simp [hqpos.ne', hQpos.ne']
          linarith
      _ = (N : ℝ) * (C_gal * (Real.log (N : ℝ)) ^ 2 * ((R₀ : ℝ) / (Q : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  have hsumB : ∑ x ∈ arcIndex R₀, B_arc x ≤
      (N : ℝ) * (8 * KW0 ^ 2 * (R₀ : ℝ) ^ (1 / 4 : ℝ)) := by
    rw [arcIndex, Finset.sum_sigma]
    calc ∑ q ∈ Finset.Icc 1 R₀, ∑ _a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), B_arc ⟨q, _a⟩
        ≤ ∑ q ∈ Finset.Icc 1 R₀, KW0 ^ 2 * (N : ℝ) * ((1 : ℝ) / (q.totient : ℝ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨hq1, _⟩ := Finset.mem_Icc.mp hq
          have hrad0 : 0 ≤ arcRad Q q := by dsimp only [arcRad]; positivity
          have hrad_half : arcRad Q q ≤ 1 / 2 := by
            dsimp only [arcRad]
            have hqQ2 : (2 : ℝ) ≤ (q : ℝ) * (Q : ℝ) := by
              have : 2 ≤ q * Q := by nlinarith
              exact_mod_cast this
            exact one_div_le_one_div_of_le (by norm_num) hqQ2
          have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by
            exact_mod_cast Nat.totient_pos.mpr (by omega)
          have hcard_a : (((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card : ℝ) =
              (q.totient : ℝ) := by exact_mod_cast card_coprime_Icc q hq1
          dsimp only [B_arc]
          rw [Finset.sum_const, nsmul_eq_mul, hcard_a]
          calc (q.totient : ℝ) * intervalIntegral (fun β => ‖M_arc_fn W N q β‖ ^ 2)
                (-arcRad Q q) (arcRad Q q) volume
              ≤ (q.totient : ℝ) * (KW0 ^ 2 * (N : ℝ) / ((q.totient : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left (parseval_Marc_le hKW0 hWbdd N q hq1 (arcRad Q q) hrad0 hrad_half) hphi_pos.le
            _ = KW0 ^ 2 * (N : ℝ) * ((1 : ℝ) / (q.totient : ℝ)) := by
                field_simp [hphi_pos.ne']
      _ = KW0 ^ 2 * (N : ℝ) * ∑ q ∈ Finset.Icc 1 R₀, (1 : ℝ) / (q.totient : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ KW0 ^ 2 * (N : ℝ) * (8 * (R₀ : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_totient_le R₀) (by positivity)
      _ = (N : ℝ) * (8 * KW0 ^ 2 * (R₀ : ℝ) ^ (1 / 4 : ℝ)) := by ring
  have hnested :
      ∑ q ∈ Finset.Icc 1 R₀, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        intervalIntegral (fun β : ℝ =>
          (P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - M_arc_fn W N q β ^ 2) *
            F_phi φ M k ((a : ℝ) / (q : ℝ) + β) *
            e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
          (-arcRad Q q) (arcRad Q q) volume =
      ∑ x ∈ arcIndex R₀,
        intervalIntegral (fun β : ℝ =>
          (P_sum W N ((x.2 : ℝ) / (x.1 : ℝ) + β) ^ 2 - M_arc_fn W N x.1 β ^ 2) *
            F_phi φ M k ((x.2 : ℝ) / (x.1 : ℝ) + β) *
            e (-(N : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ) + β)))
          (-arcRad Q x.1) (arcRad Q x.1) volume := by
    rw [arcIndex, Finset.sum_sigma]
  rw [hnested]
  set EA : ℝ := C_gal * (Real.log (N : ℝ)) ^ 2 * ((R₀ : ℝ) / (Q : ℝ))
  set EB : ℝ := 8 * KW0 ^ 2 * (R₀ : ℝ) ^ (1 / 4 : ℝ)
  have hEA : 0 ≤ EA := by positivity
  have hEB : 0 ≤ EB := by positivity
  have hCS : ∑ x ∈ arcIndex R₀, Real.sqrt (B_arc x) * Real.sqrt (A_arc x) ≤
      (N : ℝ) * (Real.sqrt EB * Real.sqrt EA) := by
    calc ∑ x ∈ arcIndex R₀, Real.sqrt (B_arc x) * Real.sqrt (A_arc x)
        ≤ Real.sqrt (∑ x ∈ arcIndex R₀, (Real.sqrt (B_arc x)) ^ 2) *
            Real.sqrt (∑ x ∈ arcIndex R₀, (Real.sqrt (A_arc x)) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt (arcIndex R₀) _ _
      _ = Real.sqrt (∑ x ∈ arcIndex R₀, B_arc x) * Real.sqrt (∑ x ∈ arcIndex R₀, A_arc x) := by
          congr 1
          · exact congrArg Real.sqrt (Finset.sum_congr rfl fun x hx => Real.sq_sqrt (hB_nn x hx))
          · exact congrArg Real.sqrt (Finset.sum_congr rfl fun x hx => Real.sq_sqrt (hA_nn x hx))
      _ ≤ Real.sqrt ((N : ℝ) * EB) * Real.sqrt ((N : ℝ) * EA) :=
          mul_le_mul (Real.sqrt_le_sqrt hsumB) (Real.sqrt_le_sqrt hsumA)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * (Real.sqrt EB * Real.sqrt EA) := by
          rw [Real.sqrt_mul hNpos.le, Real.sqrt_mul hNpos.le]; ring
      _ = (N : ℝ) * (Real.sqrt EB * Real.sqrt EA) := by rw [Real.mul_self_sqrt hNpos.le]
  calc ‖∑ x ∈ arcIndex R₀, _‖
      ≤ ∑ x ∈ arcIndex R₀, ‖intervalIntegral _ (-arcRad Q x.1) (arcRad Q x.1) volume‖ :=
        norm_sum_le _ _
    _ ≤ ∑ x ∈ arcIndex R₀, (Kφ0 * (M : ℝ) * (A_arc x + 2 * Real.sqrt (B_arc x) * Real.sqrt (A_arc x))) :=
        Finset.sum_le_sum hper_arc
    _ = Kφ0 * (M : ℝ) * ((∑ x ∈ arcIndex R₀, A_arc x) +
          2 * ∑ x ∈ arcIndex R₀, Real.sqrt (B_arc x) * Real.sqrt (A_arc x)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        congr 2
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
    _ ≤ Kφ0 * (M : ℝ) * ((N : ℝ) * EA + 2 * ((N : ℝ) * (Real.sqrt EB * Real.sqrt EA))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hsumA (mul_le_mul_of_nonneg_left hCS (by norm_num))) (by positivity)
    _ = Kφ0 * (M : ℝ) * (N : ℝ) * (EA + 2 * Real.sqrt EB * Real.sqrt EA) := by ring

/-! ## Section 4: Major-arc main term, β-tail, Riemann sum, and singular series -/

def ramanujan (q v : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) *
    (if d ∣ v then (d : ℝ) else 0)

def f_sing (v q : ℕ) : ℝ :=
  (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℝ) ^ 2)) * ramanujan q v

def S_trunc (R₀ v : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 R₀, f_sing v q

def I_W_fn (W : ℝ → ℝ) (N v : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 v,
    if n ≤ N ∧ v - n ≤ N ∧ 1 ≤ v - n then
      W ((n : ℝ) / (N : ℝ)) * W (((v - n : ℕ) : ℝ) / (N : ℝ))
    else 0

def c_W_fn (W : ℝ → ℝ) : ℝ :=
  intervalIntegral (fun u : ℝ => W u * W (1 - u)) 0 1 volume

def C2_factor (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

def C2_const : ℝ := ∏' p : ℕ, C2_factor p

def S_gold_fn (v : ℕ) : ℝ :=
  2 * C2_const * ∏ p ∈ v.primeFactors.filter (fun p => 2 < p), (((p : ℝ) - 1) / ((p : ℝ) - 2))

def Q_smooth (X : ℕ) : Finset ℕ :=
  ((Finset.Icc 2 X).filter Nat.Prime).powerset.image (fun s => ∏ p ∈ s, p)

def S_X_fn (X v : ℕ) : ℝ :=
  2 * (∏ p ∈ (Finset.Icc 3 X).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
    ∏ p ∈ v.primeFactors.filter (fun p => 2 < p), (((p : ℝ) - 1) / ((p : ℝ) - 2))

lemma abs_f_sing_le_one (v q : ℕ) (hq : 1 ≤ q) : |f_sing v q| ≤ 1 := by
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hphi_ge1 : (1 : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hram : |ramanujan q v| ≤ (q.totient : ℝ) := by
    have hC := ramanujan_sum_eq q v hq
    have hnorm : |ramanujan q v| =
        ‖∑ c ∈ (Finset.Icc 1 q).filter (fun c => Nat.Coprime c q),
          e (-((v : ℝ) * (c : ℝ) / (q : ℝ)))‖ := by
      rw [hC, Complex.norm_real, Real.norm_eq_abs]; rfl
    rw [hnorm]
    calc ‖∑ c ∈ (Finset.Icc 1 q).filter (fun c => Nat.Coprime c q),
            e (-((v : ℝ) * (c : ℝ) / (q : ℝ)))‖
        ≤ ∑ c ∈ (Finset.Icc 1 q).filter (fun c => Nat.Coprime c q),
            ‖e (-((v : ℝ) * (c : ℝ) / (q : ℝ)))‖ := norm_sum_le _ _
      _ = ∑ _c ∈ (Finset.Icc 1 q).filter (fun c => Nat.Coprime c q), (1 : ℝ) :=
          Finset.sum_congr rfl fun _ _ => norm_e _
      _ = (q.totient : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_coprime_Icc q hq
  have hmu2 : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 ≤ 1 := by
    by_cases hsq : Squarefree q
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
  unfold f_sing
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℝ) ^ 2) * |ramanujan q v|
      ≤ (1 / ((q.totient : ℝ) ^ 2)) * (q.totient : ℝ) :=
        mul_le_mul (div_le_div_of_nonneg_right hmu2 (sq_nonneg _)) hram (abs_nonneg _) (by positivity)
    _ = 1 / (q.totient : ℝ) := by field_simp [hphi_pos.ne']
    _ ≤ 1 := div_le_one_of_le₀ hphi_ge1 hphi_pos.le

lemma major_arc_main_sub_trunc_bound {W φ : ℝ → ℝ} {KW2 Kφ0 : ℝ}
    (hKW2 : 0 ≤ KW2) (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hW2nd : ∀ x h : ℝ, |W (x + 2 * h) - 2 * W (x + h) + W x| ≤ KW2 * h ^ 2)
    (hKφ0 : 0 ≤ Kφ0) (hφbdd : ∀ x, |φ x| ≤ Kφ0)
    {N M k R₀ Q : ℕ} (hN : 20 ≤ N) (h2Mk : 2 * M ^ k < N)
    (hR₀ : 1 ≤ R₀) (h2RQ : 2 * R₀ < Q) :
    ‖(∑ q ∈ Finset.Icc 1 R₀,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          intervalIntegral (fun β : ℝ =>
            M_arc_fn W N q β ^ 2 * F_phi φ M k ((a : ℝ) / (q : ℝ) + β) *
              e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
            (-arcRad Q q) (arcRad Q q) volume) -
      ((∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * I_W_fn W N (N - 2 * m ^ k) *
          S_trunc R₀ (N - 2 * m ^ k) : ℝ) : ℂ)‖ ≤
      Kφ0 * (M : ℝ) * (R₀ : ℝ) * (KW2 ^ 2 * ((R₀ : ℝ) * (Q : ℝ)) ^ 3 / (384 * (N : ℝ) ^ 2)) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  -- Rewrite the main-arc sum by expanding F_phi and evaluating the Ramanujan sum over a
  have hmain_eq :
      ∑ q ∈ Finset.Icc 1 R₀,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          intervalIntegral (fun β : ℝ =>
            M_arc_fn W N q β ^ 2 * F_phi φ M k ((a : ℝ) / (q : ℝ) + β) *
              e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
            (-arcRad Q q) (arcRad Q q) volume =
      ∑ m ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 R₀,
        ((φ ((m : ℝ) / (M : ℝ)) * f_sing (N - 2 * m ^ k) q : ℝ) : ℂ) *
          intervalIntegral (fun β : ℝ =>
            V_sum W N β ^ 2 * e (-((N - 2 * m ^ k : ℕ) : ℝ) * β))
            (-arcRad Q q) (arcRad Q q) volume := by
    have hinner_q : ∀ q ∈ Finset.Icc 1 R₀,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          intervalIntegral (fun β : ℝ =>
            M_arc_fn W N q β ^ 2 * F_phi φ M k ((a : ℝ) / (q : ℝ) + β) *
              e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
            (-arcRad Q q) (arcRad Q q) volume =
        ∑ m ∈ Finset.Icc 1 M,
          ((φ ((m : ℝ) / (M : ℝ)) * f_sing (N - 2 * m ^ k) q : ℝ) : ℂ) *
            intervalIntegral (fun β : ℝ =>
              V_sum W N β ^ 2 * e (-((N - 2 * m ^ k : ℕ) : ℝ) * β))
              (-arcRad Q q) (arcRad Q q) volume := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hper_a : ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          intervalIntegral (fun β : ℝ =>
            M_arc_fn W N q β ^ 2 * F_phi φ M k ((a : ℝ) / (q : ℝ) + β) *
              e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
            (-arcRad Q q) (arcRad Q q) volume =
          ∑ m ∈ Finset.Icc 1 M,
            (((φ ((m : ℝ) / (M : ℝ)) *
                (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℝ) ^ 2)) : ℝ) : ℂ) *
              e (-(((N - 2 * m ^ k : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)))) *
            intervalIntegral (fun β : ℝ =>
              V_sum W N β ^ 2 * e (-((N - 2 * m ^ k : ℕ) : ℝ) * β))
              (-arcRad Q q) (arcRad Q q) volume := by
        intro a _
        have hexp : ∀ β : ℝ,
            M_arc_fn W N q β ^ 2 * F_phi φ M k ((a : ℝ) / (q : ℝ) + β) *
              e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
            ∑ m ∈ Finset.Icc 1 M,
              (((φ ((m : ℝ) / (M : ℝ)) *
                  (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℝ) ^ 2)) : ℝ) : ℂ) *
                e (-(((N - 2 * m ^ k : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)))) *
              (V_sum W N β ^ 2 * e (-((N - 2 * m ^ k : ℕ) : ℝ) * β)) := by
          intro β
          unfold M_arc_fn F_phi
          rw [mul_pow, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
          have h2mk_le : 2 * m ^ k ≤ N :=
            le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hmM k)) h2Mk)
          have hv_cast : ((N - 2 * m ^ k : ℕ) : ℝ) = (N : ℝ) - 2 * (m : ℝ) ^ k := by
            rw [Nat.cast_sub h2mk_le]; push_cast; ring
          have he_eq : e (2 * (m : ℝ) ^ k * ((a : ℝ) / (q : ℝ) + β)) *
              e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
              e (-(((N - 2 * m ^ k : ℕ) : ℝ) * (a : ℝ) / (q : ℝ))) *
              e (-((N - 2 * m ^ k : ℕ) : ℝ) * β) := by
            rw [← e_add, ← e_add]; congr 1; rw [hv_cast]; ring
          calc (((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) ^ 2 * V_sum W N β ^ 2) *
                ((φ ((m : ℝ) / (M : ℝ)) : ℂ) * e (2 * (m : ℝ) ^ k * ((a : ℝ) / (q : ℝ) + β))) *
                e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))
              = ((φ ((m : ℝ) / (M : ℝ)) *
                    (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℝ) ^ 2)) : ℝ) : ℂ) *
                  (e (2 * (m : ℝ) ^ k * ((a : ℝ) / (q : ℝ) + β)) *
                    e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))) * V_sum W N β ^ 2 := by
                  push_cast; rw [div_pow]; ring
            _ = _ := by rw [he_eq]; ring
        rw [intervalIntegral.integral_congr fun β _ => hexp β, integral_finset_sum_complex]
        · refine Finset.sum_congr rfl fun m _ => intervalIntegral.integral_const_mul _ _
        · intro m _
          exact (continuous_const.mul (((V_sum_continuous W N).pow 2).mul
            (continuous_e.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
      rw [Finset.sum_congr rfl hper_a, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, ramanujan_sum_eq q (N - 2 * m ^ k) hq1]
      congr 1
      unfold f_sing ramanujan
      push_cast; ring
    rw [Finset.sum_congr rfl hinner_q, Finset.sum_comm]
  have htrunc_eq :
      ((∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * I_W_fn W N (N - 2 * m ^ k) *
          S_trunc R₀ (N - 2 * m ^ k) : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 R₀,
        ((φ ((m : ℝ) / (M : ℝ)) * f_sing (N - 2 * m ^ k) q : ℝ) : ℂ) *
          intervalIntegral (fun β : ℝ =>
            V_sum W N β ^ 2 * e (-((N - 2 * m ^ k : ℕ) : ℝ) * β))
            (-(1 / 2 : ℝ)) (1 / 2 : ℝ) volume := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hv_le : N - 2 * m ^ k ≤ N := Nat.sub_le N (2 * m ^ k)
    have hfull := full_integral_V_sq (W := W) N (N - 2 * m ^ k) hv_le
    dsimp only at hfull
    change intervalIntegral (fun β : ℝ =>
        V_sum W N β ^ 2 * e (-((N - 2 * m ^ k : ℕ) : ℝ) * β))
        (-(1 / 2 : ℝ)) (1 / 2 : ℝ) volume = ((I_W_fn W N (N - 2 * m ^ k) : ℝ) : ℂ) at hfull
    rw [← Finset.sum_mul, hfull]
    unfold S_trunc
    rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    push_cast; ring
  rw [hmain_eq, htrunc_eq, ← Finset.sum_sub_distrib]
  have hper_mq : ∀ m ∈ Finset.Icc 1 M, ∀ q ∈ Finset.Icc 1 R₀,
      ‖((φ ((m : ℝ) / (M : ℝ)) * f_sing (N - 2 * m ^ k) q : ℝ) : ℂ) *
          (intervalIntegral (fun β : ℝ => V_sum W N β ^ 2 * e (-((N - 2 * m ^ k : ℕ) : ℝ) * β))
            (-arcRad Q q) (arcRad Q q) volume -
           intervalIntegral (fun β : ℝ => V_sum W N β ^ 2 * e (-((N - 2 * m ^ k : ℕ) : ℝ) * β))
            (-(1 / 2 : ℝ)) (1 / 2 : ℝ) volume)‖ ≤
      Kφ0 * (KW2 ^ 2 * ((R₀ : ℝ) * (Q : ℝ)) ^ 3 / (384 * (N : ℝ) ^ 2)) := by
    intro m _ q hq
    obtain ⟨hq1, hqR⟩ := Finset.mem_Icc.mp hq
    have hrad0 : 0 < arcRad Q q := by unfold arcRad; positivity
    have hrad_half : arcRad Q q ≤ 1 / 2 := by
      unfold arcRad
      have h2 : (2 : ℝ) ≤ (q : ℝ) * (Q : ℝ) := by
        have : 2 ≤ q * Q := by nlinarith
        exact_mod_cast this
      exact one_div_le_one_div_of_le (by norm_num) h2
    set v : ℕ := N - 2 * m ^ k
    set g : ℝ → ℂ := fun β => V_sum W N β ^ 2 * e (-(v : ℝ) * β)
    have hg_cont : Continuous g :=
      ((V_sum_continuous W N).pow 2).mul (continuous_e.comp (continuous_const.mul continuous_id))
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable (-(1 / 2 : ℝ)) (-arcRad Q q))
      (hg_cont.intervalIntegrable (-arcRad Q q) (arcRad Q q))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable (-(1 / 2 : ℝ)) (arcRad Q q))
      (hg_cont.intervalIntegrable (arcRad Q q) (1 / 2 : ℝ))
    have hdiff_eq : intervalIntegral g (-arcRad Q q) (arcRad Q q) volume -
        intervalIntegral g (-(1 / 2 : ℝ)) (1 / 2 : ℝ) volume =
        -(intervalIntegral g (-(1 / 2 : ℝ)) (-arcRad Q q) volume +
          intervalIntegral g (arcRad Q q) (1 / 2 : ℝ) volume) := by
      rw [← hsplit2, ← hsplit1]; ring
    have hnorm_diff : ‖intervalIntegral g (-arcRad Q q) (arcRad Q q) volume -
        intervalIntegral g (-(1 / 2 : ℝ)) (1 / 2 : ℝ) volume‖ ≤
        KW2 ^ 2 / (384 * (N : ℝ) ^ 2 * (arcRad Q q) ^ 3) := by
      rw [hdiff_eq, norm_neg]
      have hnorm_g : ∀ β : ℝ, ‖g β‖ = ‖V_sum W N β‖ ^ 2 := fun β => by
        dsimp only [g]; rw [norm_mul, norm_pow, norm_e, mul_one]
      have h1 : ‖intervalIntegral g (-(1 / 2 : ℝ)) (-arcRad Q q) volume‖ ≤
          intervalIntegral (fun β => ‖V_sum W N β‖ ^ 2) (-(1 / 2 : ℝ)) (-arcRad Q q) volume := by
        simpa only [hnorm_g] using
          intervalIntegral.norm_integral_le_integral_norm (f := g) (by linarith : -(1 / 2 : ℝ) ≤ -arcRad Q q)
      have h2 : ‖intervalIntegral g (arcRad Q q) (1 / 2 : ℝ) volume‖ ≤
          intervalIntegral (fun β => ‖V_sum W N β‖ ^ 2) (arcRad Q q) (1 / 2 : ℝ) volume := by
        simpa only [hnorm_g] using
          intervalIntegral.norm_integral_le_integral_norm (f := g) hrad_half
      have htail := tail_integral_V_sq_le hKW2 hWsupp hW2nd hN hrad0 hrad_half
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans htail)
    have hrad_cub : KW2 ^ 2 / (384 * (N : ℝ) ^ 2 * (arcRad Q q) ^ 3) ≤
        KW2 ^ 2 * ((R₀ : ℝ) * (Q : ℝ)) ^ 3 / (384 * (N : ℝ) ^ 2) := by
      have heq : KW2 ^ 2 / (384 * (N : ℝ) ^ 2 * (arcRad Q q) ^ 3) =
          KW2 ^ 2 * ((q : ℝ) * (Q : ℝ)) ^ 3 / (384 * (N : ℝ) ^ 2) := by
        unfold arcRad
        have hqne : (q : ℝ) ≠ 0 := by positivity
        field_simp [hqne, hQpos.ne', hNpos.ne']
      rw [heq]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hqR) hQpos.le) 3
    have hcoeff : ‖((φ ((m : ℝ) / (M : ℝ)) * f_sing v q : ℝ) : ℂ)‖ ≤ Kφ0 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc |φ ((m : ℝ) / (M : ℝ))| * |f_sing v q|
          ≤ Kφ0 * 1 := mul_le_mul (hφbdd _) (abs_f_sing_le_one v q hq1) (abs_nonneg _) hKφ0
        _ = Kφ0 := mul_one Kφ0
    rw [norm_mul]
    exact mul_le_mul hcoeff (hnorm_diff.trans hrad_cub) (norm_nonneg _) hKφ0
  calc ‖∑ m ∈ Finset.Icc 1 M, ((∑ q ∈ Finset.Icc 1 R₀, _) - (∑ q ∈ Finset.Icc 1 R₀, _))‖
      ≤ ∑ m ∈ Finset.Icc 1 M, ‖(∑ q ∈ Finset.Icc 1 R₀, _) - (∑ q ∈ Finset.Icc 1 R₀, _)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 M,
          ∑ q ∈ Finset.Icc 1 R₀,
            Kφ0 * (KW2 ^ 2 * ((R₀ : ℝ) * (Q : ℝ)) ^ 3 / (384 * (N : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [← Finset.sum_sub_distrib]
        calc ‖∑ q ∈ Finset.Icc 1 R₀, _‖
            ≤ ∑ q ∈ Finset.Icc 1 R₀, ‖_‖ := norm_sum_le _ _
          _ ≤ _ := Finset.sum_le_sum fun q hq => by
              rw [← mul_sub]
              exact hper_mq m hm q hq
    _ = Kφ0 * (M : ℝ) * (R₀ : ℝ) * (KW2 ^ 2 * ((R₀ : ℝ) * (Q : ℝ)) ^ 3 / (384 * (N : ℝ) ^ 2)) := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        ring

lemma I_W_sub_cW_mul_N_le {W : ℝ → ℝ} {KW0 KW1 : ℝ}
    (hKW0 : 0 ≤ KW0) (hKW1 : 0 ≤ KW1) (hWcont : Continuous W)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hWbdd : ∀ x, |W x| ≤ KW0) (hWlip : ∀ x y, |W x - W y| ≤ KW1 * |x - y|)
    {N M k m : ℕ} (hN : 1 ≤ N) (h10Mk : 10 * M ^ k < N) (hm : m ∈ Finset.Icc 1 M) :
    |I_W_fn W N (N - 2 * m ^ k) - c_W_fn W * (N : ℝ)| ≤
      2 * KW0 * KW1 * (((M ^ k : ℕ) : ℝ) + 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
  have hmk_le : m ^ k ≤ M ^ k := Nat.pow_le_pow_left hmM k
  set v : ℕ := N - 2 * m ^ k
  have hv_le : v ≤ N := Nat.sub_le N (2 * m ^ k)
  have h2mk_lt : 2 * m ^ k < N := by omega
  have hv_ratio : (4 / 5 : ℝ) < (v : ℝ) / (N : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num) hNpos]
    have hnat : 4 * N < v * 5 := by omega
    exact_mod_cast hnat
  set S_N : ℝ := ∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) * W (1 - (n : ℝ) / (N : ℝ))
  have hstep1 : |I_W_fn W N v - S_N| ≤ 2 * KW0 * KW1 * ((M ^ k : ℕ) : ℝ) := by
    have hIW_ext : I_W_fn W N v =
        ∑ n ∈ Finset.Icc 1 N,
          if n < v then W ((n : ℝ) / (N : ℝ)) * W (((v - n : ℕ) : ℝ) / (N : ℝ)) else 0 := by
      unfold I_W_fn
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      congr 1
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hIW_ext]
    dsimp only [S_N]
    rw [← Finset.sum_sub_distrib]
    calc |∑ n ∈ Finset.Icc 1 N, _|
        ≤ ∑ n ∈ Finset.Icc 1 N, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, (2 * KW0 * KW1 * ((M ^ k : ℕ) : ℝ) / (N : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          by_cases hnv : n < v
          · rw [ite_eq_left hnv, ← mul_sub, abs_mul]
            have hsub : ((v - n : ℕ) : ℝ) / (N : ℝ) - (1 - (n : ℝ) / (N : ℝ)) =
                -(((2 * m ^ k : ℕ) : ℝ) / (N : ℝ)) := by
              rw [Nat.cast_sub hnv.le]
              have hvR : (v : ℝ) = (N : ℝ) - ((2 * m ^ k : ℕ) : ℝ) := by
                dsimp only [v]; rw [Nat.cast_sub h2mk_lt.le]
              rw [hvR]; field_simp [hNpos.ne']; ring
            have hlip : |W (((v - n : ℕ) : ℝ) / (N : ℝ)) - W (1 - (n : ℝ) / (N : ℝ))| ≤
                KW1 * (2 * ((M ^ k : ℕ) : ℝ) / (N : ℝ)) := by
              refine (hWlip _ _).trans ?_
              rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
              apply mul_le_mul_of_nonneg_left _ hKW1
              apply div_le_div_of_nonneg_right _ hNpos.le
              have : ((2 * m ^ k : ℕ) : ℝ) ≤ 2 * ((M ^ k : ℕ) : ℝ) := by
                push_cast; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmk_le) (by norm_num)
              exact this
            calc |W ((n : ℝ) / (N : ℝ))| * |W (((v - n : ℕ) : ℝ) / (N : ℝ)) - W (1 - (n : ℝ) / (N : ℝ))|
                ≤ KW0 * (KW1 * (2 * ((M ^ k : ℕ) : ℝ) / (N : ℝ))) :=
                  mul_le_mul (hWbdd _) hlip (abs_nonneg _) hKW0
              _ = 2 * KW0 * KW1 * ((M ^ k : ℕ) : ℝ) / (N : ℝ) := by ring
          · rw [ite_eq_right hnv]
            have hgt : (4 / 5 : ℝ) < (n : ℝ) / (N : ℝ) :=
              lt_of_lt_of_le hv_ratio (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : v ≤ n)) hNpos.le)
            have hW0 : W ((n : ℝ) / (N : ℝ)) = 0 :=
              Function.notMem_support.mp fun hs => not_le.mpr hgt (hWsupp hs).2
            rw [hW0, zero_mul, sub_self, abs_zero]
            positivity
      _ = 2 * KW0 * KW1 * ((M ^ k : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          field_simp [hNpos.ne']
  have hstep2 : |S_N - c_W_fn W * (N : ℝ)| ≤ 2 * KW0 * KW1 := by
    let g : ℝ → ℝ := fun u => W u * W (1 - u)
    have hg_cont : Continuous g := hWcont.mul (hWcont.comp (continuous_const.sub continuous_id))
    have hg_lip : ∀ u t : ℝ, |g u - g t| ≤ 2 * KW0 * KW1 * |u - t| := by
      intro u t
      have hsplit : g u - g t = W u * (W (1 - u) - W (1 - t)) + (W u - W t) * W (1 - t) := by
        dsimp only [g]; ring
      rw [hsplit]
      have h1 : |W u * (W (1 - u) - W (1 - t))| ≤ KW0 * KW1 * |u - t| := by
        rw [abs_mul]
        have hlip1 := hWlip (1 - u) (1 - t)
        have heq : |(1 - u) - (1 - t)| = |u - t| := by
          rw [show (1 - u) - (1 - t) = -(u - t) by ring, abs_neg]
        rw [heq] at hlip1
        calc |W u| * |W (1 - u) - W (1 - t)| ≤ KW0 * (KW1 * |u - t|) :=
              mul_le_mul (hWbdd u) hlip1 (abs_nonneg _) hKW0
          _ = KW0 * KW1 * |u - t| := by ring
      have h2 : |(W u - W t) * W (1 - t)| ≤ KW0 * KW1 * |u - t| := by
        rw [abs_mul]
        calc |W u - W t| * |W (1 - t)| ≤ (KW1 * |u - t|) * KW0 :=
              mul_le_mul (hWlip u t) (hWbdd (1 - t)) (abs_nonneg _) (by positivity)
          _ = KW0 * KW1 * |u - t| := by ring
      exact (abs_add_le _ _).trans (by linarith)
    have hint_split : ∀ r : ℕ,
        ∑ j ∈ Finset.range r, intervalIntegral g ((j : ℝ) / (N : ℝ)) (((j + 1 : ℕ) : ℝ) / (N : ℝ)) volume =
        intervalIntegral g 0 ((r : ℝ) / (N : ℝ)) volume := by
      intro r
      induction r with
      | zero => simp
      | succ s ih =>
        rw [Finset.sum_range_succ, ih]
        exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
    have hcW_eq : c_W_fn W =
        ∑ j ∈ Finset.range N, intervalIntegral g ((j : ℝ) / (N : ℝ)) (((j + 1 : ℕ) : ℝ) / (N : ℝ)) volume := by
      have h := hint_split N
      rw [div_self hNpos.ne'] at h
      exact h.symm
    have hSN_eq : S_N = ∑ j ∈ Finset.range N, g (((j + 1 : ℕ) : ℝ) / (N : ℝ)) := by
      dsimp only [S_N, g]
      refine (Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_).symm
      · intro j hj; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
      · intro a _ b _ hab; omega
      · intro n hn
        obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
        exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hSN_eq, hcW_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range N, _|
        ≤ ∑ j ∈ Finset.range N, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range N, (2 * KW0 * KW1 / (N : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          set a : ℝ := (j : ℝ) / (N : ℝ)
          set b : ℝ := ((j + 1 : ℕ) : ℝ) / (N : ℝ)
          have hba : b - a = 1 / (N : ℝ) := by
            dsimp only [a, b]; push_cast; field_simp [hNpos.ne']; ring
          have hab : a ≤ b := by linarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity]
          have hconst : g b = intervalIntegral (fun _ => g b) a b volume * (N : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hba]
            field_simp [hNpos.ne']
          have hrew : g b - intervalIntegral g a b volume * (N : ℝ) =
              intervalIntegral (fun u => g b - g u) a b volume * (N : ℝ) := by
            conv_lhs => rw [hconst]
            rw [← sub_mul, ← intervalIntegral.integral_sub
              (continuous_const.intervalIntegrable a b) (hg_cont.intervalIntegrable a b)]
          rw [hrew, abs_mul, abs_of_pos hNpos]
          have hint_le : |intervalIntegral (fun u => g b - g u) a b volume| ≤
              intervalIntegral (fun _ => 2 * KW0 * KW1 / (N : ℝ)) a b volume := by
            calc |intervalIntegral (fun u => g b - g u) a b volume|
                ≤ intervalIntegral (fun u => |g b - g u|) a b volume :=
                  intervalIntegral.abs_integral_le_integral_abs hab
              _ ≤ intervalIntegral (fun _ => 2 * KW0 * KW1 / (N : ℝ)) a b volume := by
                  refine intervalIntegral.integral_mono_on hab
                    ((continuous_abs.comp (continuous_const.sub hg_cont)).intervalIntegrable a b)
                    (continuous_const.intervalIntegrable a b) fun u hu => ?_
                  refine (hg_lip b u).trans ?_
                  have hbu : |b - u| ≤ 1 / (N : ℝ) := by
                    rw [abs_of_nonneg (by linarith [hu.2])]; linarith [hu.1]
                  calc 2 * KW0 * KW1 * |b - u|
                      ≤ 2 * KW0 * KW1 * (1 / (N : ℝ)) :=
                        mul_le_mul_of_nonneg_left hbu (by positivity)
                    _ = 2 * KW0 * KW1 / (N : ℝ) := by ring
          rw [intervalIntegral.integral_const, smul_eq_mul, hba] at hint_le
          calc |intervalIntegral (fun u => g b - g u) a b volume| * (N : ℝ)
              ≤ (1 / (N : ℝ) * (2 * KW0 * KW1 / (N : ℝ))) * (N : ℝ) :=
                mul_le_mul_of_nonneg_right hint_le hNpos.le
            _ = 2 * KW0 * KW1 / (N : ℝ) := by field_simp [hNpos.ne']
      _ = 2 * KW0 * KW1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hNpos.ne']
  have htri : I_W_fn W N v - c_W_fn W * (N : ℝ) = (I_W_fn W N v - S_N) + (S_N - c_W_fn W * (N : ℝ)) := by ring
  rw [htri]
  exact (abs_add_le _ _).trans (by linarith)

lemma C2_factor_pos (p : ℕ) : 0 < C2_factor p := by
  unfold C2_factor
  split_ifs with h
  · have hp3 : (2 : ℝ) ≤ (p : ℝ) - 1 := by
      have : 3 ≤ p := by omega
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
      linarith
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hle : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  · norm_num

lemma hasProd_C2_factor : HasProd C2_factor C2_const := by
  have hlog_bdd : ∀ p : ℕ, ‖Real.log (C2_factor p)‖ ≤ 8 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := by
    intro p
    rw [Real.norm_eq_abs]
    unfold C2_factor
    split_ifs with h
    · have hp3 : 3 ≤ p := by omega
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      set t : ℝ := 1 / ((p : ℝ) - 1) ^ 2
      have ht_pos : 0 < t := by positivity
      have ht_le : t ≤ 1 / 4 := by
        dsimp only [t]
        exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      have h1mt_pos : 0 < 1 - t := by linarith
      have hlog_nonpos : Real.log (1 - t) ≤ 0 := Real.log_nonpos h1mt_pos.le (by linarith)
      rw [abs_of_nonpos hlog_nonpos]
      have hinv : (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
        have h1 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
          rw [inv_eq_one_div, div_le_iff₀ h1mt_pos]
          nlinarith
        exact h1.trans (by linarith [Real.add_one_le_exp (2 * t)])
      have hlog_le : -Real.log (1 - t) ≤ 2 * t := by
        rw [← Real.log_inv]
        calc Real.log ((1 - t)⁻¹) ≤ Real.log (Real.exp (2 * t)) :=
              Real.log_le_log (inv_pos.mpr h1mt_pos) hinv
          _ = 2 * t := Real.log_exp (2 * t)
      have h2t : 2 * t ≤ 8 * (1 / (p : ℝ) ^ 2) := by
        dsimp only [t]
        rw [mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact hlog_le.trans h2t
    · rw [Real.log_one, abs_zero]; positivity
  have hdom : Summable (fun p : ℕ => 8 * ((1 : ℝ) / ((p : ℝ) ^ 2))) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 8
  have hsum : Summable (fun p : ℕ => Real.log (C2_factor p)) :=
    Summable.of_norm_bounded hdom hlog_bdd
  have hprod := Real.hasProd_of_hasSum_log C2_factor_pos hsum.hasSum
  have heq : C2_const = Real.exp (∑' p : ℕ, Real.log (C2_factor p)) := hprod.tprod_eq
  rwa [← heq] at hprod

lemma tendsto_C2_partial :
    Tendsto (fun X : ℕ => ∏ p ∈ (Finset.Icc 3 X).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2))
      atTop (𝓝 C2_const) := by
  have ht := hasProd_C2_factor.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  refine ht.congr fun X => ?_
  dsimp only [Function.comp_apply, C2_factor]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h3, by omega⟩

lemma half_le_C2_const : (1 / 2 : ℝ) ≤ C2_const := by
  refine ge_of_tendsto tendsto_C2_partial ?_
  rw [Filter.eventually_atTop]
  refine ⟨3, fun X hX => ?_⟩
  have hsub : (Finset.Icc 3 X).filter Nat.Prime ⊆ Finset.Icc 3 X := Finset.filter_subset _ _
  have hstep1 : ∏ n ∈ Finset.Icc 3 X, (1 - 1 / ((n : ℝ) - 1) ^ 2) ≤
      ∏ p ∈ (Finset.Icc 3 X).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    have hsplit : Finset.Icc 3 X = (Finset.Icc 3 X).filter Nat.Prime ∪ (Finset.Icc 3 X).filter (fun n => ¬ Nat.Prime n) :=
      (Finset.filter_union_filter_not_eq Nat.Prime (Finset.Icc 3 X)).symm
    have hdisj : Disjoint ((Finset.Icc 3 X).filter Nat.Prime) ((Finset.Icc 3 X).filter (fun n => ¬ Nat.Prime n)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    conv_lhs => rw [hsplit]
    rw [Finset.prod_union hdisj]
    have hnonneg : 0 ≤ ∏ p ∈ (Finset.Icc 3 X).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp3 : (2 : ℝ) ≤ (p : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        linarith
      have hle : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith
    have hle1 : ∏ n ∈ (Finset.Icc 3 X).filter (fun n => ¬ Nat.Prime n), (1 - 1 / ((n : ℝ) - 1) ^ 2) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun n hn => ?_) (fun n _ => ?_)
      · have hn3 : (2 : ℝ) ≤ (n : ℝ) - 1 := by
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
          linarith
        have hle : 1 / ((n : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        linarith
      · linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) - 1) ^ 2 by positivity]
    exact mul_le_of_le_one_right hnonneg hle1
  have hshift : ∏ n ∈ Finset.Icc 3 X, (1 - 1 / ((n : ℝ) - 1) ^ 2) =
      ∏ k ∈ Finset.Icc 2 (X - 1), (1 - 1 / ((k : ℝ) ^ 2)) := by
    refine Finset.prod_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha b hb hab
      have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
    · intro k hk
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      rw [Nat.cast_sub hn1, Nat.cast_one]
  exact (telescoping_one_sub_inv_sq (X - 1) (by omega)).trans (hshift.symm.trans_le hstep1)

lemma one_le_S_gold_fn (v : ℕ) : 1 ≤ S_gold_fn v := by
  unfold S_gold_fn
  have h2C : (1 : ℝ) ≤ 2 * C2_const := by linarith [half_le_C2_const]
  have hprod : (1 : ℝ) ≤ ∏ p ∈ v.primeFactors.filter (fun p => 2 < p), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    refine Finset.one_le_prod₀ fun p hp => ?_
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    rw [one_le_div (by linarith)]
    linarith
  nlinarith

lemma totient_eq_prod_primeFactors_sub_one {q : ℕ} (hsq : Squarefree q) :
    (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
  have hq0 : q ≠ 0 := hsq.ne_zero
  rw [Nat.totient_eq_prod_factorization hq0, Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hfac1 : q.factorization p = 1 := by
    have hge1 := (hpr.dvd_iff_one_le_factorization hq0).mp (Nat.dvd_of_mem_primeFactors hp)
    have hle1 : q.factorization p ≤ 1 := by
      by_contra hgt
      exact hpr.not_isUnit (hsq p (by
        rw [← sq]; exact (hpr.pow_dvd_iff_le_factorization hq0).mpr (by omega)))
    omega
  rw [hfac1, Nat.sub_self, pow_zero, one_mul, Nat.cast_sub hpr.one_le, Nat.cast_one]

lemma f_sing_eq_prod_primes (v q : ℕ) (hsq : Squarefree q) :
    f_sing v q =
      ∏ p ∈ q.primeFactors,
        (if p ∣ v then (1 : ℝ) / ((p : ℝ) - 1) else -(1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := by
  have hq0 : q ≠ 0 := hsq.ne_zero
  have hmu2 : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hphi := totient_eq_prod_primeFactors_sub_one hsq
  have hprod_eq : ∏ p ∈ q.primeFactors, p = q := Nat.prod_primeFactors_of_squarefree hsq
  have hram : ramanujan q v =
      ∏ p ∈ q.primeFactors, ((if p ∣ v then (p : ℝ) else 0) - 1) := by
    unfold ramanujan
    have hbij : ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) *
          (if d ∣ v then (d : ℝ) else 0) =
        ∑ s ∈ q.primeFactors.powerset,
          ((ArithmeticFunction.moebius (∏ p ∈ q.primeFactors \ s, p) : ℤ) : ℝ) *
            (if (∏ p ∈ s, p) ∣ v then ((∏ p ∈ s, p : ℕ) : ℝ) else 0) := by
      refine (Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_).symm
      · intro s hs
        rw [Nat.mem_divisors]
        refine ⟨?_, hq0⟩
        rw [← hprod_eq]
        exact Finset.prod_dvd_prod_of_subset s q.primeFactors (fun p => p) (Finset.mem_powerset.mp hs)
      · intro s1 hs1 s2 hs2 heq
        have h1 := Finset.mem_powerset.mp hs1
        have h2 := Finset.mem_powerset.mp hs2
        have hpf1 := primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (h1 hp)
        have hpf2 := primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (h2 hp)
        rw [← hpf1, ← hpf2, heq]
      · intro d hd
        obtain ⟨hdq, _⟩ := Nat.mem_divisors.mp hd
        refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdq hq0),
          Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hdq)⟩
      · intro s hs
        have hsub := Finset.mem_powerset.mp hs
        have hmul : (∏ p ∈ q.primeFactors \ s, p) * (∏ p ∈ s, p) = q := by
          rw [Finset.prod_sdiff hsub, hprod_eq]
        have hpos : 0 < ∏ p ∈ s, p :=
          Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).pos
        have hdiv : q / (∏ p ∈ s, p) = ∏ p ∈ q.primeFactors \ s, p := by
          conv_lhs => rw [← hmul]
          exact Nat.mul_div_cancel _ hpos
        rw [hdiv]
    rw [hbij]
    have hterm : ∀ s ∈ q.primeFactors.powerset,
        ((ArithmeticFunction.moebius (∏ p ∈ q.primeFactors \ s, p) : ℤ) : ℝ) *
          (if (∏ p ∈ s, p) ∣ v then ((∏ p ∈ s, p : ℕ) : ℝ) else 0) =
        (∏ _p ∈ q.primeFactors \ s, (-1 : ℝ)) *
          (∏ p ∈ s, if p ∣ v then (p : ℝ) else 0) := by
      intro s hs
      have hsub := Finset.mem_powerset.mp hs
      have hmu_t := moebius_prod_primes (s := q.primeFactors \ s) fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)
      have hdvd_prod : (if (∏ p ∈ s, p) ∣ v then ((∏ p ∈ s, p : ℕ) : ℝ) else 0) =
          ∏ p ∈ s, if p ∣ v then (p : ℝ) else 0 := by
        by_cases hall : ∀ p ∈ s, p ∣ v
        · have hdvd : (∏ p ∈ s, p) ∣ v :=
            Finset.prod_primes_dvd v (fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).prime) hall
          rw [ite_eq_left hdvd, Nat.cast_prod]
          exact Finset.prod_congr rfl fun p hp => (ite_eq_left (hall p hp)).symm
        · push Not at hall
          obtain ⟨p, hps, hpnd⟩ := hall
          have hndvd : ¬ (∏ r ∈ s, r) ∣ v := fun h => hpnd ((Finset.dvd_prod_of_mem _ hps).trans h)
          rw [ite_eq_right hndvd]
          symm
          exact Finset.prod_eq_zero hps (ite_eq_right hpnd)
      rw [hmu_t, hdvd_prod]
    rw [Finset.sum_congr rfl hterm]
    have hsub_add : ∏ p ∈ q.primeFactors, ((if p ∣ v then (p : ℝ) else 0) - 1) =
        ∏ p ∈ q.primeFactors, ((if p ∣ v then (p : ℝ) else 0) + (-1 : ℝ)) :=
      Finset.prod_congr rfl fun _ _ => by ring
    rw [hsub_add, Finset.prod_add]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  unfold f_sing
  rw [hmu2, hphi, hram, one_div, inv_mul_eq_div, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    linarith
  by_cases hpv : p ∣ v
  · rw [ite_eq_left hpv, ite_eq_left hpv]; field_simp [hp1]
  · rw [ite_eq_right hpv, ite_eq_right hpv]; ring

lemma sum_Q_smooth_f_sing_eq (X v : ℕ) (hv0 : 0 < v) (hveven : Even v) (hX2 : 2 ≤ X) (hvX : v ≤ X) :
    ∑ q ∈ Q_smooth X, f_sing v q = S_X_fn X v := by
  set P_X : Finset ℕ := (Finset.Icc 2 X).filter Nat.Prime
  have hP_prime : ∀ p ∈ P_X, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (P_X.powerset : Set (Finset ℕ)) := by
    intro s1 hs1 s2 hs2 heq
    have h1 := Finset.mem_powerset.mp (Finset.mem_coe.mp hs1)
    have h2 := Finset.mem_powerset.mp (Finset.mem_coe.mp hs2)
    have hpf1 := primeFactors_prod_primes fun p hp => hP_prime p (h1 hp)
    have hpf2 := primeFactors_prod_primes fun p hp => hP_prime p (h2 hp)
    dsimp only at heq
    rw [← hpf1, ← hpf2, heq]
  unfold Q_smooth
  rw [Finset.sum_image hinj]
  let g : ℕ → ℝ := fun p => if p ∣ v then (1 : ℝ) / ((p : ℝ) - 1) else -(1 : ℝ) / (((p : ℝ) - 1) ^ 2)
  have hterm : ∀ s ∈ P_X.powerset, f_sing v (∏ p ∈ s, p) = ∏ p ∈ s, g p := by
    intro s hs
    have hsub := Finset.mem_powerset.mp hs
    have hsq := squarefree_prod_primes fun p hp => hP_prime p (hsub hp)
    have hpf := primeFactors_prod_primes fun p hp => hP_prime p (hsub hp)
    rw [f_sing_eq_prod_primes v _ hsq, hpf]
  rw [Finset.sum_congr rfl hterm, ← Finset.prod_one_add]
  have h2mem : 2 ∈ P_X := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hX2⟩, Nat.prime_two⟩
  rw [← Finset.mul_prod_erase _ _ h2mem]
  have hg2 : 1 + g 2 = 2 := by
    have h2v : 2 ∣ v := even_iff_two_dvd.mp hveven
    dsimp only [g]; rw [ite_eq_left h2v]; norm_num
  have herase : P_X.erase 2 = (Finset.Icc 3 X).filter Nat.Prime := by
    ext p; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc, P_X]
    constructor
    · rintro ⟨hne, ⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨by omega, ⟨by omega, h2⟩, hp⟩
  rw [hg2, herase]
  have hfac : ∀ p ∈ (Finset.Icc 3 X).filter Nat.Prime,
      1 + g p = (1 - 1 / ((p : ℝ) - 1) ^ 2) * (if p ∣ v then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
    dsimp only [g]
    by_cases hpv : p ∣ v
    · rw [ite_eq_left hpv, ite_eq_left hpv]
      field_simp [hp1, hp2]; ring
    · rw [ite_eq_right hpv, ite_eq_right hpv]; ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, ← mul_assoc]
  unfold S_X_fn
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨⟨h3, _⟩, hp⟩, hpv⟩
    exact ⟨⟨hp, hpv, hv0.ne'⟩, by omega⟩
  · rintro ⟨⟨hp, hpv, _⟩, h2p⟩
    have hple : p ≤ v := Nat.le_of_dvd hv0 hpv
    exact ⟨⟨⟨by omega, hple.trans hvX⟩, hp⟩, hpv⟩

lemma S_X_sub_S_trunc_eq (X R₀ v : ℕ) (hv0 : 0 < v) (hveven : Even v)
    (hXR : R₀ ≤ X) (hX2 : 2 ≤ X) (hvX : v ≤ X) :
    S_X_fn X v - S_trunc R₀ v = ∑ q ∈ (Q_smooth X).filter (fun q => R₀ < q), f_sing v q := by
  rw [← sum_Q_smooth_f_sing_eq X v hv0 hveven hX2 hvX]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Q_smooth X) (fun q => q ≤ R₀) (f_sing v)
  have hnot : (Q_smooth X).filter (fun q => ¬ q ≤ R₀) = (Q_smooth X).filter (fun q => R₀ < q) := by
    ext q; simp only [Finset.mem_filter, not_le]
  rw [hnot] at hsplit
  have hle_eq : ∑ q ∈ (Q_smooth X).filter (fun q => q ≤ R₀), f_sing v q = S_trunc R₀ v := by
    unfold S_trunc
    refine Finset.sum_subset ?_ ?_
    · intro q hq
      obtain ⟨hqQ, hqR⟩ := Finset.mem_filter.mp hq
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hqQ
      have hs' := Finset.mem_powerset.mp hs
      have hpos : 0 < ∏ p ∈ s, p :=
        Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hs' hp)).2.pos
      exact Finset.mem_Icc.mpr ⟨hpos, hqR⟩
    · intro q hq hqnot
      obtain ⟨hq1, hqR⟩ := Finset.mem_Icc.mp hq
      have hnsq : ¬ Squarefree q := by
        intro hsq
        apply hqnot
        refine Finset.mem_filter.mpr ⟨?_, hqR⟩
        unfold Q_smooth
        refine Finset.mem_image.mpr ⟨q.primeFactors, Finset.mem_powerset.mpr fun p hp => ?_,
          Nat.prod_primeFactors_of_squarefree hsq⟩
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hple : p ≤ q := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hple.trans (hqR.trans hXR)⟩, hpr⟩
      unfold f_sing
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
      simp
  linarith

/-! ### Singular-series factorization and 4-piece tail bound -/

lemma abs_f_sing_factor (v q : ℕ) (hsq : Squarefree q) :
    |f_sing v q| =
      (1 / ((Nat.gcd q v).totient : ℝ)) * (1 / (((q / Nat.gcd q v).totient : ℝ) ^ 2)) := by
  set d : ℕ := Nat.gcd q v
  set r : ℕ := q / d
  have hq0 : q ≠ 0 := hsq.ne_zero
  have hdq : d ∣ q := Nat.gcd_dvd_left q v
  have hdv : d ∣ v := Nat.gcd_dvd_right q v
  have hsq_d : Squarefree d := hsq.squarefree_of_dvd hdq
  have hsq_r : Squarefree r := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdq)
  have hd0 : d ≠ 0 := hsq_d.ne_zero
  have hr0 : r ≠ 0 := hsq_r.ne_zero
  have hdr_mul : d * r = q := Nat.mul_div_cancel' hdq
  have hcop : Nat.Coprime d r := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hpr, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hpd : p ∣ d := hp_dvd.trans (Nat.gcd_dvd_left d r)
    have hpr_dvd : p ∣ r := hp_dvd.trans (Nat.gcd_dvd_right d r)
    have hpp : p * p ∣ q := by
      rw [← hdr_mul]; exact mul_dvd_mul hpd hpr_dvd
    exact hpr.not_isUnit (hsq p hpp)
  have hpf_d : d.primeFactors = q.primeFactors.filter (· ∣ v) := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter]
    constructor
    · rintro ⟨hpr, hpd, _⟩
      exact ⟨⟨hpr, hpd.trans hdq, hq0⟩, hpd.trans hdv⟩
    · rintro ⟨⟨hpr, hpq, _⟩, hpv⟩
      exact ⟨hpr, Nat.dvd_gcd hpq hpv, hd0⟩
  have hpf_r : r.primeFactors = q.primeFactors.filter (fun p => ¬ p ∣ v) := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter]
    constructor
    · rintro ⟨hpr, hp_r, _⟩
      refine ⟨⟨hpr, hp_r.trans (Nat.div_dvd_of_dvd hdq), hq0⟩, fun hpv => ?_⟩
      have hpd : p ∣ d := Nat.dvd_gcd (hp_r.trans (Nat.div_dvd_of_dvd hdq)) hpv
      have hp1 : p ∣ 1 := by
        rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpd hp_r
      exact hpr.not_dvd_one hp1
    · rintro ⟨⟨hpr, hpq, _⟩, hnpv⟩
      refine ⟨hpr, ?_, hr0⟩
      rw [← hdr_mul] at hpq
      rcases hpr.dvd_mul.mp hpq with hpd | hp_r
      · exact (hnpv (hpd.trans hdv)).elim
      · exact hp_r
  rw [f_sing_eq_prod_primes v q hsq, Finset.abs_prod]
  rw [← Finset.prod_filter_mul_prod_filter_not q.primeFactors (· ∣ v)]
  congr 1
  · rw [← hpf_d, totient_eq_prod_primeFactors_sub_one hsq_d, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpv : p ∣ v := (Nat.dvd_of_mem_primeFactors hp).trans hdv
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      linarith
    rw [ite_eq_left hpv, abs_of_pos (by positivity), one_div]
  · rw [← hpf_r, totient_eq_prod_primeFactors_sub_one hsq_r, one_div, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp' : p ∈ q.primeFactors.filter (fun p => ¬ p ∣ v) := hpf_r ▸ hp
    have hnpv : ¬ p ∣ v := (Finset.mem_filter.mp hp').2
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      linarith
    rw [ite_eq_right hnpv, neg_div, abs_neg, abs_of_pos (by positivity), one_div]

lemma sum_sqf_divisors_inv_totient_le (v : ℕ) (hv : 0 < v) :
    ∑ d ∈ v.divisors.filter Squarefree, (1 : ℝ) / (d.totient : ℝ) ≤
      2 * CentralSelberg.singular v := by
  have hbij : ∑ d ∈ v.divisors.filter Squarefree, (1 : ℝ) / (d.totient : ℝ) =
      ∑ s ∈ v.primeFactors.powerset, ∏ p ∈ s, ((1 : ℝ) / ((p : ℝ) - 1)) := by
    refine (Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_).symm
    · intro s hs
      have hsub := Finset.mem_powerset.mp hs
      have hpr : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hv.ne'⟩, squarefree_prod_primes hpr⟩
      exact Finset.prod_primes_dvd v (fun p hp => (hpr p hp).prime)
        fun p hp => Nat.dvd_of_mem_primeFactors (hsub hp)
    · intro s1 hs1 s2 hs2 heq
      have h1 := Finset.mem_powerset.mp hs1
      have h2 := Finset.mem_powerset.mp hs2
      have hpf1 := primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (h1 hp)
      have hpf2 := primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (h2 hp)
      rw [← hpf1, ← hpf2, heq]
    · intro d hd
      obtain ⟨hdv, hsq⟩ := Finset.mem_filter.mp hd
      refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hdv) hv.ne'),
        Nat.prod_primeFactors_of_squarefree hsq⟩
    · intro s hs
      have hsub := Finset.mem_powerset.mp hs
      have hpr : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
      rw [totient_eq_prod_primeFactors_sub_one (squarefree_prod_primes hpr),
        primeFactors_prod_primes hpr, one_div, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun _ _ => one_div _
  rw [hbij, ← Finset.prod_one_add]
  have hodd_le : ∏ p ∈ v.primeFactors.filter (fun p => 2 < p), (1 + (1 : ℝ) / ((p : ℝ) - 1)) ≤
      CentralSelberg.singular v := by
    unfold CentralSelberg.singular
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    · have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      have h1 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 / ((p : ℝ) - 2) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
  have herase : v.primeFactors.erase 2 = v.primeFactors.filter (fun p => 2 < p) := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hp⟩
      have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
      exact ⟨hp, by omega⟩
    · rintro ⟨hp, hgt⟩; exact ⟨by omega, hp⟩
  by_cases h2 : 2 ∈ v.primeFactors
  · rw [← Finset.mul_prod_erase _ _ h2, herase]
    have h2val : (1 : ℝ) + 1 / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
    rw [h2val]
    exact mul_le_mul_of_nonneg_left hodd_le (by norm_num)
  · have hfilt : v.primeFactors = v.primeFactors.filter (fun p => 2 < p) := by
      rw [← herase, Finset.erase_eq_of_notMem h2]
    rw [hfilt]
    have hpos : 0 ≤ CentralSelberg.singular v := le_trans zero_le_one (CentralSelberg.singular_one_le v)
    linarith

lemma abs_S_trunc_le_singular (R₀ v : ℕ) (hv : 0 < v) :
    |S_trunc R₀ v| ≤ 18 * CentralSelberg.singular v := by
  unfold S_trunc
  have h1 : |∑ q ∈ Finset.Icc 1 R₀, f_sing v q| ≤
      ∑ q ∈ (Finset.Icc 1 R₀).filter Squarefree, |f_sing v q| := by
    calc |∑ q ∈ Finset.Icc 1 R₀, f_sing v q|
        ≤ ∑ q ∈ Finset.Icc 1 R₀, |f_sing v q| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ q ∈ (Finset.Icc 1 R₀).filter Squarefree, |f_sing v q| := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => ?_
          have hnsq : ¬ Squarefree q := fun hsq => hnot (Finset.mem_filter.mpr ⟨hq, hsq⟩)
          unfold f_sing
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
  set S_pairs : Finset (Σ _ : ℕ, ℕ) :=
    (v.divisors.filter Squarefree).sigma (fun _ => Finset.Icc 1 R₀)
  let φ_map : ℕ → (Σ _ : ℕ, ℕ) := fun q => ⟨Nat.gcd q v, q / Nat.gcd q v⟩
  have hmaps : ∀ q ∈ (Finset.Icc 1 R₀).filter Squarefree, φ_map q ∈ S_pairs := by
    intro q hq
    obtain ⟨hqI, hsq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hqR⟩ := Finset.mem_Icc.mp hqI
    have hdq : Nat.gcd q v ∣ q := Nat.gcd_dvd_left q v
    have hdv : Nat.gcd q v ∣ v := Nat.gcd_dvd_right q v
    have hpos_r : 1 ≤ q / Nat.gcd q v :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hdq) (Nat.gcd_pos_of_pos_left v (by omega))
    have hle_r : q / Nat.gcd q v ≤ R₀ := (Nat.div_le_self q _).trans hqR
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdv, hv.ne'⟩,
      hsq.squarefree_of_dvd hdq⟩, Finset.mem_Icc.mpr ⟨hpos_r, hle_r⟩⟩
  have hinj : Set.InjOn φ_map (((Finset.Icc 1 R₀).filter Squarefree) : Set ℕ) := by
    intro q1 _ q2 _ heq
    have hd : Nat.gcd q1 v = Nat.gcd q2 v := congrArg Sigma.fst heq
    have hr : q1 / Nat.gcd q1 v = q2 / Nat.gcd q2 v := by
      have := (Sigma.mk.inj_iff.mp heq).2; exact eq_of_heq this
    rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left q1 v), ← Nat.mul_div_cancel' (Nat.gcd_dvd_left q2 v), hr, hd]
  have h2 : ∑ q ∈ (Finset.Icc 1 R₀).filter Squarefree, |f_sing v q| ≤
      ∑ x ∈ S_pairs, ((1 : ℝ) / (x.1.totient : ℝ)) * ((1 : ℝ) / ((x.2.totient : ℝ) ^ 2)) := by
    have heq_img : ∑ q ∈ (Finset.Icc 1 R₀).filter Squarefree, |f_sing v q| =
        ∑ x ∈ ((Finset.Icc 1 R₀).filter Squarefree).image φ_map,
          ((1 : ℝ) / (x.1.totient : ℝ)) * ((1 : ℝ) / ((x.2.totient : ℝ) ^ 2)) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun q hq => abs_f_sing_factor v q (Finset.mem_filter.mp hq).2
    rw [heq_img]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => by positivity
  have h3 : ∑ x ∈ S_pairs, ((1 : ℝ) / (x.1.totient : ℝ)) * ((1 : ℝ) / ((x.2.totient : ℝ) ^ 2)) ≤
      18 * CentralSelberg.singular v := by
    rw [Finset.sum_sigma]
    calc ∑ d ∈ v.divisors.filter Squarefree,
            ∑ r ∈ Finset.Icc 1 R₀, ((1 : ℝ) / (d.totient : ℝ)) * ((1 : ℝ) / ((r.totient : ℝ) ^ 2))
        = (∑ d ∈ v.divisors.filter Squarefree, (1 : ℝ) / (d.totient : ℝ)) *
            (∑ r ∈ Finset.Icc 1 R₀, (1 : ℝ) / ((r.totient : ℝ) ^ 2)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * CentralSelberg.singular v) * 9 :=
          mul_le_mul (sum_sqf_divisors_inv_totient_le v hv) (sum_inv_totient_sq_Icc R₀)
            (Finset.sum_nonneg fun _ _ => by positivity)
            (by linarith [CentralSelberg.singular_one_le v])
      _ = 18 * CentralSelberg.singular v := by ring
  exact h1.trans (h2.trans h3)

lemma sum_sqf_divisors_with_prime_le (v : ℕ) (hv : 0 < v) (P : ℕ → Prop) [DecidablePred P] :
    ∑ d ∈ (v.divisors.filter Squarefree).filter (fun d => ∃ p ∈ d.primeFactors, P p),
        (1 : ℝ) / (d.totient : ℝ) ≤
      (∑ p ∈ v.primeFactors.filter P, (1 : ℝ) / ((p : ℝ) - 1)) *
        (2 * CentralSelberg.singular v) := by
  set D_v : Finset ℕ := v.divisors.filter Squarefree
  have hsub : D_v.filter (fun d => ∃ p ∈ d.primeFactors, P p) ⊆
      (v.primeFactors.filter P).biUnion (fun p => D_v.filter (fun d => p ∣ d)) := by
    intro d hd
    obtain ⟨hdD, p, hpd, hPp⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdv, _⟩ := Finset.mem_filter.mp hdD
    have hpr := Nat.prime_of_mem_primeFactors hpd
    have hp_dvd_d : p ∣ d := Nat.dvd_of_mem_primeFactors hpd
    have hpv : p ∈ v.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpr, hp_dvd_d.trans (Nat.dvd_of_mem_divisors hdv), hv.ne'⟩
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpv, hPp⟩,
      Finset.mem_filter.mpr ⟨hdD, hp_dvd_d⟩⟩
  have hstep1 : ∑ d ∈ D_v.filter (fun d => ∃ p ∈ d.primeFactors, P p), (1 : ℝ) / (d.totient : ℝ) ≤
      ∑ p ∈ v.primeFactors.filter P, ∑ d ∈ D_v.filter (fun d => p ∣ d), (1 : ℝ) / (d.totient : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (sum_biUnion_le_of_nonneg fun _ => by positivity)
  have hper_p : ∀ p ∈ v.primeFactors.filter P,
      ∑ d ∈ D_v.filter (fun d => p ∣ d), (1 : ℝ) / (d.totient : ℝ) ≤
        ((1 : ℝ) / ((p : ℝ) - 1)) * (2 * CentralSelberg.singular v) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      linarith
    have hterm : ∀ d ∈ D_v.filter (fun d => p ∣ d),
        (1 : ℝ) / (d.totient : ℝ) = ((1 : ℝ) / ((p : ℝ) - 1)) * ((1 : ℝ) / ((d / p).totient : ℝ)) := by
      intro d hd
      obtain ⟨hdD, hpd⟩ := Finset.mem_filter.mp hd
      have hsq := (Finset.mem_filter.mp hdD).2
      have hcop : Nat.Coprime p (d / p) := by
        rw [hpr.coprime_iff_not_dvd]
        intro h2
        have hpp : p * p ∣ d := by
          conv_rhs => rw [← Nat.mul_div_cancel' hpd]
          exact mul_dvd_mul_left p h2
        exact hpr.not_isUnit (hsq p hpp)
      have htot : d.totient = (p - 1) * (d / p).totient := by
        conv_lhs => rw [← Nat.mul_div_cancel' hpd]
        rw [Nat.totient_mul hcop, Nat.totient_prime hpr]
      rw [htot, Nat.cast_mul, Nat.cast_sub hpr.one_le, Nat.cast_one, one_div_mul_one_div]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hdiv_le : ∑ d ∈ D_v.filter (fun d => p ∣ d), (1 : ℝ) / ((d / p).totient : ℝ) ≤
        ∑ d' ∈ D_v, (1 : ℝ) / (d'.totient : ℝ) := by
      have hinj : Set.InjOn (fun d => d / p) ((D_v.filter (fun d => p ∣ d)) : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        have hpa := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hpb := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        rw [← Nat.mul_div_cancel' hpa, ← Nat.mul_div_cancel' hpb, hab]
      have hmaps : ((D_v.filter (fun d => p ∣ d)).image (fun d => d / p)) ⊆ D_v := by
        rw [Finset.image_subset_iff]
        intro d hd
        obtain ⟨hdD, hpd⟩ := Finset.mem_filter.mp hd
        obtain ⟨hdv, hsq⟩ := Finset.mem_filter.mp hdD
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨(Nat.div_dvd_of_dvd hpd).trans (Nat.dvd_of_mem_divisors hdv), hv.ne'⟩,
          hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd)⟩
      have hsum_img : ∑ d' ∈ (D_v.filter (fun d => p ∣ d)).image (fun d => d / p), (1 : ℝ) / (d'.totient : ℝ) =
          ∑ d ∈ D_v.filter (fun d => p ∣ d), (1 : ℝ) / ((d / p).totient : ℝ) :=
        Finset.sum_image hinj
      rw [← hsum_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity
    exact hdiv_le.trans (sum_sqf_divisors_inv_totient_le v hv)
  calc _ ≤ ∑ p ∈ v.primeFactors.filter P,
            ((1 : ℝ) / ((p : ℝ) - 1)) * (2 * CentralSelberg.singular v) :=
        hstep1.trans (Finset.sum_le_sum hper_p)
    _ = (∑ p ∈ v.primeFactors.filter P, (1 : ℝ) / ((p : ℝ) - 1)) *
          (2 * CentralSelberg.singular v) := (Finset.sum_mul _ _ _).symm

lemma piece2_large_primes_sum_le (N v y : ℕ) (hv0 : 0 < v) (hvN : v ≤ N) (_hN : 2 ≤ N) (hy : 2 ≤ y) :
    ∑ p ∈ v.primeFactors.filter (fun p => y < p), (1 : ℝ) / ((p : ℝ) - 1) ≤
      2 * Real.log (N : ℝ) / (y : ℝ) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
  have hterm : ∑ p ∈ v.primeFactors.filter (fun p => y < p), (1 : ℝ) / ((p : ℝ) - 1) ≤
      ((v.primeFactors.filter (fun p => y < p)).card : ℝ) / (y : ℝ) := by
    calc ∑ p ∈ v.primeFactors.filter (fun p => y < p), (1 : ℝ) / ((p : ℝ) - 1)
        ≤ ∑ _p ∈ v.primeFactors.filter (fun p => y < p), (1 : ℝ) / (y : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpy : y < p := (Finset.mem_filter.mp hp).2
          have hle : (y : ℝ) ≤ (p : ℝ) - 1 := by
            have : y + 1 ≤ p := hpy
            have : (y : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast this
            linarith
          exact one_div_le_one_div_of_le hy_pos hle
      _ = ((v.primeFactors.filter (fun p => y < p)).card : ℝ) / (y : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hcard : ((v.primeFactors.filter (fun p => y < p)).card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    set S := v.primeFactors.filter (fun p => y < p)
    have hpow : 2 ^ S.card ≤ N := by
      have h1 : 2 ^ S.card ≤ ∏ p ∈ S, p := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod fun p hp =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
      have h2 : (∏ p ∈ S, p) ∣ v :=
        Finset.prod_primes_dvd v
          (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime)
          (fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      exact h1.trans ((Nat.le_of_dvd hv0 h2).trans hvN)
    have hpowR : (2 : ℝ) ^ S.card ≤ (N : ℝ) := by exact_mod_cast hpow
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ S.card) hpowR
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  exact hterm.trans (div_le_div_of_nonneg_right hcard hy_pos.le)

lemma piece4_smooth_rankin_le (v S_R z : ℕ) (_hv : 0 < v) (hSR : 1 ≤ S_R) (hz : 4 ≤ z) :
    ∑ d ∈ (v.divisors.filter Squarefree).filter (fun d => S_R < d ∧ ∀ p ∈ d.primeFactors, p ≤ z),
        (1 : ℝ) / (d.totient : ℝ) ≤
      Real.exp (2 * Real.exp 1 * (2 * Real.log (Real.log (z : ℝ)) + 6) -
        Real.log (S_R : ℝ) / Real.log (z : ℝ)) := by
  set P_z : Finset ℕ := (Finset.Icc 2 z).filter Nat.Prime
  set θ : ℝ := 1 / Real.log (z : ℝ)
  have hz_gt1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 1 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos hz_gt1
  have hθ_pos : 0 < θ := by positivity
  have hSR_pos : (0 : ℝ) < (S_R : ℝ) := by positivity
  set S_d := (v.divisors.filter Squarefree).filter (fun d => S_R < d ∧ ∀ p ∈ d.primeFactors, p ≤ z)
  have hstep1 : ∑ d ∈ S_d, (1 : ℝ) / (d.totient : ℝ) ≤
      (S_R : ℝ) ^ (-θ) * ∑ d ∈ S_d, ((d : ℝ) ^ θ / (d.totient : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_gt : S_R < d := (Finset.mem_filter.mp hd).2.1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hratio : 1 ≤ ((d : ℝ) / (S_R : ℝ)) ^ θ := by
      apply Real.one_le_rpow _ hθ_pos.le
      rw [one_le_div hSR_pos]
      exact_mod_cast hd_gt.le
    have hsplit : ((d : ℝ) / (S_R : ℝ)) ^ θ = (S_R : ℝ) ^ (-θ) * (d : ℝ) ^ θ := by
      rw [Real.div_rpow hd_pos.le hSR_pos.le, Real.rpow_neg hSR_pos.le, div_eq_mul_inv, mul_comm]
    rw [hsplit] at hratio
    calc (1 : ℝ) / (d.totient : ℝ)
        = 1 * ((1 : ℝ) / (d.totient : ℝ)) := (one_mul _).symm
      _ ≤ ((S_R : ℝ) ^ (-θ) * (d : ℝ) ^ θ) * ((1 : ℝ) / (d.totient : ℝ)) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = (S_R : ℝ) ^ (-θ) * ((d : ℝ) ^ θ / (d.totient : ℝ)) := by ring
  have hstep2 : ∑ d ∈ S_d, ((d : ℝ) ^ θ / (d.totient : ℝ)) ≤
      ∏ p ∈ P_z, (1 + (p : ℝ) ^ θ / ((p : ℝ) - 1)) := by
    rw [Finset.prod_one_add]
    have hmaps : ∀ d ∈ S_d, d.primeFactors ∈ P_z.powerset := by
      intro d hd
      have hle := (Finset.mem_filter.mp hd).2.2
      refine Finset.mem_powerset.mpr fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hle p hp⟩, hpr⟩
    have hinj : Set.InjOn Nat.primeFactors (S_d : Set ℕ) := by
      intro a ha b hb heq
      have hsqa := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).2
      have hsqb := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).2
      rw [← Nat.prod_primeFactors_of_squarefree hsqa, ← Nat.prod_primeFactors_of_squarefree hsqb, heq]
    have hterm : ∀ d ∈ S_d, (d : ℝ) ^ θ / (d.totient : ℝ) =
        ∏ p ∈ d.primeFactors, ((p : ℝ) ^ θ / ((p : ℝ) - 1)) := by
      intro d hd
      have hsq := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
      rw [totient_eq_prod_primeFactors_sub_one hsq, Finset.prod_div_distrib]
      congr 1
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.cast_prod]
      exact Conjectures.Goldbach.SingleNCubicShiftFourGrh.WeylMinor.prod_rpow_of_nonneg
        d.primeFactors (fun p => (p : ℝ)) θ (fun _ _ => Nat.cast_nonneg _)
    have heq_img : ∑ d ∈ S_d, ((d : ℝ) ^ θ / (d.totient : ℝ)) =
        ∑ s ∈ S_d.image Nat.primeFactors, ∏ p ∈ s, ((p : ℝ) ^ θ / ((p : ℝ) - 1)) := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl hterm
    rw [heq_img]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun s hs _ => ?_
    refine Finset.prod_nonneg fun p hp => ?_
    have hpr := (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hp)).2
    have : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      linarith
    positivity
  have hstep3 : ∏ p ∈ P_z, (1 + (p : ℝ) ^ θ / ((p : ℝ) - 1)) ≤
      Real.exp (2 * Real.exp 1 * (2 * Real.log (Real.log (z : ℝ)) + 6)) := by
    have hfac : ∀ p ∈ P_z,
        1 + (p : ℝ) ^ θ / ((p : ℝ) - 1) ≤ Real.exp (2 * Real.exp 1 * ((1 : ℝ) / (p : ℝ))) := by
      intro p hp
      obtain ⟨hpI, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp2, hpz⟩ := Finset.mem_Icc.mp hpI
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hprpow : (p : ℝ) ^ θ ≤ Real.exp 1 := by
        rw [Real.rpow_def_of_pos hp_pos]
        apply Real.exp_le_exp.mpr
        have hlogp : Real.log (p : ℝ) ≤ Real.log (z : ℝ) := Real.log_le_log hp_pos (by exact_mod_cast hpz)
        dsimp only [θ]
        rw [mul_one_div, div_le_one hlogz_pos]
        exact hlogp
      have hinv : (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
        rw [div_le_div_iff₀ hp1_pos hp_pos]; linarith
      have hle : (p : ℝ) ^ θ / ((p : ℝ) - 1) ≤ 2 * Real.exp 1 * ((1 : ℝ) / (p : ℝ)) := by
        calc (p : ℝ) ^ θ / ((p : ℝ) - 1)
            = (p : ℝ) ^ θ * (1 / ((p : ℝ) - 1)) := by ring
          _ ≤ Real.exp 1 * (2 / (p : ℝ)) :=
              mul_le_mul hprpow hinv (by positivity) (Real.exp_pos 1).le
          _ = 2 * Real.exp 1 * ((1 : ℝ) / (p : ℝ)) := by ring
      have hexp := Real.add_one_le_exp (2 * Real.exp 1 * ((1 : ℝ) / (p : ℝ)))
      linarith
    calc ∏ p ∈ P_z, (1 + (p : ℝ) ^ θ / ((p : ℝ) - 1))
        ≤ ∏ p ∈ P_z, Real.exp (2 * Real.exp 1 * ((1 : ℝ) / (p : ℝ))) :=
          Finset.prod_le_prod₀ (fun p hp => by
            have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
            have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity) hfac
      _ = Real.exp (∑ p ∈ P_z, 2 * Real.exp 1 * ((1 : ℝ) / (p : ℝ))) := (Real.exp_sum P_z _).symm
      _ = Real.exp (2 * Real.exp 1 * ∑ p ∈ P_z, (1 : ℝ) / (p : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ Real.exp (2 * Real.exp 1 * (2 * Real.log (Real.log (z : ℝ)) + 6)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_prime_inv_le z hz) (by positivity))
  have hSR_exp : (S_R : ℝ) ^ (-θ) = Real.exp (-(Real.log (S_R : ℝ) / Real.log (z : ℝ))) := by
    rw [Real.rpow_def_of_pos hSR_pos]
    congr 1; dsimp only [θ]; ring
  calc ∑ d ∈ S_d, (1 : ℝ) / (d.totient : ℝ)
      ≤ (S_R : ℝ) ^ (-θ) * Real.exp (2 * Real.exp 1 * (2 * Real.log (Real.log (z : ℝ)) + 6)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans hstep3) (by positivity))
    _ = Real.exp (-(Real.log (S_R : ℝ) / Real.log (z : ℝ))) *
          Real.exp (2 * Real.exp 1 * (2 * Real.log (Real.log (z : ℝ)) + 6)) := by rw [hSR_exp]
    _ = Real.exp (2 * Real.exp 1 * (2 * Real.log (Real.log (z : ℝ)) + 6) -
          Real.log (S_R : ℝ) / Real.log (z : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

lemma sum_Q_smooth_tail_pointwise (X N R₀ y z v : ℕ)
    (hv0 : 0 < v) (hvN : v ≤ N) (hN : 2 ≤ N) (hR₀ : 16 ≤ R₀) (hz : 4 ≤ z) (hzy : z ≤ y) :
    ∑ q ∈ (Q_smooth X).filter (fun q => R₀ < q), |f_sing v q| ≤
      (16 / Real.sqrt (Nat.sqrt R₀ : ℝ)) * CentralSelberg.singular v +
      (36 * Real.log (N : ℝ) / (y : ℝ)) * CentralSelberg.singular v +
      18 * (∑ p ∈ (Finset.Ioc z y).filter Nat.Prime, if p ∣ v then (2 : ℝ) / (p : ℝ) else 0) *
        CentralSelberg.singular v +
      9 * Real.exp (2 * Real.exp 1 * (2 * Real.log (Real.log (z : ℝ)) + 6) -
        Real.log (Nat.sqrt R₀ : ℝ) / Real.log (z : ℝ)) := by
  set S_R : ℕ := Nat.sqrt R₀
  have hSR4 : 4 ≤ S_R := by
    have : 4 ^ 2 ≤ R₀ := by omega
    exact (Nat.le_sqrt).mpr this
  set L_X : ℕ := ∏ p ∈ (Finset.Icc 2 X).filter Nat.Prime, p
  set D_v : Finset ℕ := v.divisors.filter Squarefree
  -- Inject q ∈ (Q_smooth X).filter (R₀ < ·) into Σ d ∈ D_v, (Icc 1 L_X).filter (R₀ < d * ·)
  set S_pairs : Finset (Σ _ : ℕ, ℕ) :=
    D_v.sigma (fun d => (Finset.Icc 1 L_X).filter (fun r => R₀ < d * r))
  let φ_map : ℕ → (Σ _ : ℕ, ℕ) := fun q => ⟨Nat.gcd q v, q / Nat.gcd q v⟩
  have hq_sqf : ∀ q ∈ Q_smooth X, Squarefree q ∧ 1 ≤ q ∧ q ≤ L_X := by
    intro q hq
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
    have hsub := Finset.mem_powerset.mp hs
    have hpr : ∀ p ∈ s, p.Prime := fun p hp => (Finset.mem_filter.mp (hsub hp)).2
    refine ⟨squarefree_prod_primes hpr, Finset.prod_pos fun p hp => (hpr p hp).pos, ?_⟩
    have hdvd : (∏ p ∈ s, p) ∣ L_X :=
      Finset.prod_dvd_prod_of_subset s ((Finset.Icc 2 X).filter Nat.Prime) (fun p => p) hsub
    have hLX_pos : 0 < L_X :=
      Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
    exact Nat.le_of_dvd hLX_pos hdvd
  have hmaps : ∀ q ∈ (Q_smooth X).filter (fun q => R₀ < q), φ_map q ∈ S_pairs := by
    intro q hq
    obtain ⟨hqQ, hqR⟩ := Finset.mem_filter.mp hq
    obtain ⟨hsq, hq1, hqL⟩ := hq_sqf q hqQ
    have hdq : Nat.gcd q v ∣ q := Nat.gcd_dvd_left q v
    have hdv : Nat.gcd q v ∣ v := Nat.gcd_dvd_right q v
    have hmul : Nat.gcd q v * (q / Nat.gcd q v) = q := Nat.mul_div_cancel' hdq
    have hr1 : 1 ≤ q / Nat.gcd q v :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hdq) (Nat.gcd_pos_of_pos_left v (by omega))
    have hrL : q / Nat.gcd q v ≤ L_X := (Nat.div_le_self q _).trans hqL
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdv, hv0.ne'⟩,
      hsq.squarefree_of_dvd hdq⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hrL⟩, by dsimp only [φ_map]; omega⟩⟩
  have hinj : Set.InjOn φ_map (((Q_smooth X).filter (fun q => R₀ < q)) : Set ℕ) := by
    intro q1 _ q2 _ heq
    have hd : Nat.gcd q1 v = Nat.gcd q2 v := congrArg Sigma.fst heq
    have hr : q1 / Nat.gcd q1 v = q2 / Nat.gcd q2 v := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left q1 v), ← Nat.mul_div_cancel' (Nat.gcd_dvd_left q2 v), hr, hd]
  have hsplit_pairs : ∑ q ∈ (Q_smooth X).filter (fun q => R₀ < q), |f_sing v q| ≤
      ∑ d ∈ D_v, ((1 : ℝ) / (d.totient : ℝ)) *
        ∑ r ∈ (Finset.Icc 1 L_X).filter (fun r => R₀ < d * r), (1 : ℝ) / ((r.totient : ℝ) ^ 2) := by
    have heq_img : ∑ q ∈ (Q_smooth X).filter (fun q => R₀ < q), |f_sing v q| =
        ∑ x ∈ ((Q_smooth X).filter (fun q => R₀ < q)).image φ_map,
          ((1 : ℝ) / (x.1.totient : ℝ)) * ((1 : ℝ) / ((x.2.totient : ℝ) ^ 2)) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun q hq =>
        abs_f_sing_factor v q (hq_sqf q (Finset.mem_filter.mp hq).1).1
    rw [heq_img]
    calc _ ≤ ∑ x ∈ S_pairs, ((1 : ℝ) / (x.1.totient : ℝ)) * ((1 : ℝ) / ((x.2.totient : ℝ) ^ 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => by positivity
      _ = _ := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun d _ => ?_
          dsimp only
          exact (Finset.mul_sum _ _ _).symm
  -- Define the 4 pieces on D_v
  let T : ℕ → ℝ := fun d => ((1 : ℝ) / (d.totient : ℝ)) *
    ∑ r ∈ (Finset.Icc 1 L_X).filter (fun r => R₀ < d * r), (1 : ℝ) / ((r.totient : ℝ) ^ 2)
  have hT_nn : ∀ d, 0 ≤ T d := fun d => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hT_le9 : ∀ d, T d ≤ 9 * ((1 : ℝ) / (d.totient : ℝ)) := fun d => by
    dsimp only [T]
    calc ((1 : ℝ) / (d.totient : ℝ)) *
            ∑ r ∈ (Finset.Icc 1 L_X).filter (fun r => R₀ < d * r), (1 : ℝ) / ((r.totient : ℝ) ^ 2)
        ≤ ((1 : ℝ) / (d.totient : ℝ)) *
            ∑ r ∈ Finset.Icc 1 L_X, (1 : ℝ) / ((r.totient : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
            (by positivity)
      _ ≤ ((1 : ℝ) / (d.totient : ℝ)) * 9 :=
          mul_le_mul_of_nonneg_left (sum_inv_totient_sq_Icc L_X) (by positivity)
      _ = 9 * ((1 : ℝ) / (d.totient : ℝ)) := mul_comm _ _
  have h4cover : ∑ d ∈ D_v, T d ≤
      (∑ d ∈ D_v.filter (fun d => d ≤ S_R), T d) +
      (∑ d ∈ D_v.filter (fun d => ∃ p ∈ d.primeFactors, y < p), T d) +
      (∑ d ∈ D_v.filter (fun d => ∃ p ∈ d.primeFactors, z < p ∧ p ≤ y), T d) +
      (∑ d ∈ D_v.filter (fun d => S_R < d ∧ ∀ p ∈ d.primeFactors, p ≤ z), T d) := by
    have hf : ∀ (P : ℕ → Prop) [DecidablePred P],
        ∑ d ∈ D_v.filter P, T d = ∑ d ∈ D_v, if P d then T d else 0 := fun P _ => Finset.sum_filter P T
    rw [hf, hf, hf, hf, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    have hite_nn : ∀ (P : Prop) [Decidable P], 0 ≤ if P then T d else 0 := fun P _ => by
      split_ifs
      · exact hT_nn d
      · exact le_rfl
    have hnn1 := hite_nn (d ≤ S_R)
    have hnn2 := hite_nn (∃ p ∈ d.primeFactors, y < p)
    have hnn3 := hite_nn (∃ p ∈ d.primeFactors, z < p ∧ p ≤ y)
    have hnn4 := hite_nn (S_R < d ∧ ∀ p ∈ d.primeFactors, p ≤ z)
    by_cases h1 : d ≤ S_R
    · rw [ite_eq_left h1]; linarith
    · have hgt : S_R < d := by omega
      by_cases h2 : ∃ p ∈ d.primeFactors, y < p
      · rw [ite_eq_left h2]; linarith
      · by_cases h3 : ∃ p ∈ d.primeFactors, z < p ∧ p ≤ y
        · rw [ite_eq_left h3]; linarith
        · have h4 : S_R < d ∧ ∀ p ∈ d.primeFactors, p ≤ z := by
            refine ⟨hgt, fun p hp => ?_⟩
            by_contra hpz
            push Not at hpz
            by_cases hpy : y < p
            · exact h2 ⟨p, hp, hpy⟩
            · exact h3 ⟨p, hp, hpz, by omega⟩
          rw [ite_eq_left h4]; linarith
  -- Piece 1: d ≤ S_R
  have hp1 : ∑ d ∈ D_v.filter (fun d => d ≤ S_R), T d ≤
      (16 / Real.sqrt (S_R : ℝ)) * CentralSelberg.singular v := by
    have hinner : ∀ d ∈ D_v.filter (fun d => d ≤ S_R),
        T d ≤ (8 / Real.sqrt (S_R : ℝ)) * ((1 : ℝ) / (d.totient : ℝ)) := by
      intro d hd
      have hdSR : d ≤ S_R := (Finset.mem_filter.mp hd).2
      have hsub_r : (Finset.Icc 1 L_X).filter (fun r => R₀ < d * r) ⊆ Finset.Ioc S_R L_X := by
        intro r hr
        obtain ⟨hrI, hdr⟩ := Finset.mem_filter.mp hr
        refine Finset.mem_Ioc.mpr ⟨?_, (Finset.mem_Icc.mp hrI).2⟩
        by_contra hle
        have hmul : d * r ≤ S_R * S_R := Nat.mul_le_mul hdSR (by omega)
        have hsq : S_R * S_R ≤ R₀ := Nat.sqrt_le R₀
        omega
      dsimp only [T]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun _ _ _ => by positivity).trans
          (sum_inv_totient_sq_tail S_R L_X (by omega))) (by positivity)
    calc ∑ d ∈ D_v.filter (fun d => d ≤ S_R), T d
        ≤ ∑ d ∈ D_v.filter (fun d => d ≤ S_R), (8 / Real.sqrt (S_R : ℝ)) * ((1 : ℝ) / (d.totient : ℝ)) :=
          Finset.sum_le_sum hinner
      _ = (8 / Real.sqrt (S_R : ℝ)) * ∑ d ∈ D_v.filter (fun d => d ≤ S_R), (1 : ℝ) / (d.totient : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (8 / Real.sqrt (S_R : ℝ)) * ∑ d ∈ D_v, (1 : ℝ) / (d.totient : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
            (by positivity)
      _ ≤ (8 / Real.sqrt (S_R : ℝ)) * (2 * CentralSelberg.singular v) :=
          mul_le_mul_of_nonneg_left (sum_sqf_divisors_inv_totient_le v hv0) (by positivity)
      _ = (16 / Real.sqrt (S_R : ℝ)) * CentralSelberg.singular v := by ring
  -- Piece 2: ∃ p ∣ d, y < p
  have hp2 : ∑ d ∈ D_v.filter (fun d => ∃ p ∈ d.primeFactors, y < p), T d ≤
      (36 * Real.log (N : ℝ) / (y : ℝ)) * CentralSelberg.singular v := by
    calc ∑ d ∈ D_v.filter (fun d => ∃ p ∈ d.primeFactors, y < p), T d
        ≤ 9 * ∑ d ∈ D_v.filter (fun d => ∃ p ∈ d.primeFactors, y < p), (1 : ℝ) / (d.totient : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun d _ => hT_le9 d
      _ ≤ 9 * ((∑ p ∈ v.primeFactors.filter (fun p => y < p), (1 : ℝ) / ((p : ℝ) - 1)) *
            (2 * CentralSelberg.singular v)) :=
          mul_le_mul_of_nonneg_left (sum_sqf_divisors_with_prime_le v hv0 (fun p => y < p)) (by norm_num)
      _ ≤ 9 * ((2 * Real.log (N : ℝ) / (y : ℝ)) * (2 * CentralSelberg.singular v)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right (piece2_large_primes_sum_le N v y hv0 hvN hN (by omega))
            (by linarith [CentralSelberg.singular_one_le v])
      _ = (36 * Real.log (N : ℝ) / (y : ℝ)) * CentralSelberg.singular v := by ring
  -- Piece 3: ∃ p ∣ d, z < p ≤ y
  have hp3 : ∑ d ∈ D_v.filter (fun d => ∃ p ∈ d.primeFactors, z < p ∧ p ≤ y), T d ≤
      18 * (∑ p ∈ (Finset.Ioc z y).filter Nat.Prime, if p ∣ v then (2 : ℝ) / (p : ℝ) else 0) *
        CentralSelberg.singular v := by
    have hmed : ∑ p ∈ v.primeFactors.filter (fun p => z < p ∧ p ≤ y), (1 : ℝ) / ((p : ℝ) - 1) ≤
        ∑ p ∈ (Finset.Ioc z y).filter Nat.Prime, if p ∣ v then (2 : ℝ) / (p : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      have hset : ((Finset.Ioc z y).filter Nat.Prime).filter (fun p => p ∣ v) =
          v.primeFactors.filter (fun p => z < p ∧ p ≤ y) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primeFactors]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h3, hv0.ne'⟩, h1⟩,
          fun ⟨⟨h2, h3, _⟩, h1⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [hset]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    calc ∑ d ∈ D_v.filter (fun d => ∃ p ∈ d.primeFactors, z < p ∧ p ≤ y), T d
        ≤ 9 * ∑ d ∈ D_v.filter (fun d => ∃ p ∈ d.primeFactors, z < p ∧ p ≤ y), (1 : ℝ) / (d.totient : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun d _ => hT_le9 d
      _ ≤ 9 * ((∑ p ∈ v.primeFactors.filter (fun p => z < p ∧ p ≤ y), (1 : ℝ) / ((p : ℝ) - 1)) *
            (2 * CentralSelberg.singular v)) :=
          mul_le_mul_of_nonneg_left (sum_sqf_divisors_with_prime_le v hv0 (fun p => z < p ∧ p ≤ y)) (by norm_num)
      _ ≤ 9 * ((∑ p ∈ (Finset.Ioc z y).filter Nat.Prime, if p ∣ v then (2 : ℝ) / (p : ℝ) else 0) *
            (2 * CentralSelberg.singular v)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hmed (by linarith [CentralSelberg.singular_one_le v])
      _ = 18 * (∑ p ∈ (Finset.Ioc z y).filter Nat.Prime, if p ∣ v then (2 : ℝ) / (p : ℝ) else 0) *
            CentralSelberg.singular v := by ring
  -- Piece 4: S_R < d and z-smooth
  have hp4 : ∑ d ∈ D_v.filter (fun d => S_R < d ∧ ∀ p ∈ d.primeFactors, p ≤ z), T d ≤
      9 * Real.exp (2 * Real.exp 1 * (2 * Real.log (Real.log (z : ℝ)) + 6) -
        Real.log (S_R : ℝ) / Real.log (z : ℝ)) := by
    calc ∑ d ∈ D_v.filter (fun d => S_R < d ∧ ∀ p ∈ d.primeFactors, p ≤ z), T d
        ≤ 9 * ∑ d ∈ D_v.filter (fun d => S_R < d ∧ ∀ p ∈ d.primeFactors, p ≤ z), (1 : ℝ) / (d.totient : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun d _ => hT_le9 d
      _ ≤ 9 * Real.exp (2 * Real.exp 1 * (2 * Real.log (Real.log (z : ℝ)) + 6) -
            Real.log (S_R : ℝ) / Real.log (z : ℝ)) :=
          mul_le_mul_of_nonneg_left (piece4_smooth_rankin_le v S_R z hv0 (by omega) hz) (by norm_num)
  exact hsplit_pairs.trans (h4cover.trans (by linarith))

lemma card_Icc_pow_dvd_le_real {k : ℕ} (hk : k = 3 ∨ k = 4) (M K d : ℕ)
    (hd : 0 < d) (hdM : d ≤ M) (hsq : Squarefree d) (hMk : M ^ k ≤ K) :
    (((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ k))).card : ℝ) ≤
      2 * (M : ℝ) * ((4 : ℝ) ^ d.primeFactors.card) / (d : ℝ) := by
  rcases hk with rfl | rfl
  · refine (Conjectures.Goldbach.SingleNCubicShiftFourGrh.MainAndSieve.card_Icc_cubic_dvd_le_real
      M K d hd hdM hsq hMk).trans ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · exact Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.FourthRootSieveL2.card_Icc_fourth_dvd_le_real
      M K d hd hdM hsq hMk

lemma piece3_medium_primes_L2_le {k : ℕ} (hk : k = 3 ∨ k = 4)
    {N M y z : ℕ} (hEven : Even N) (hz : 2 ≤ z) (hzy : z ≤ y) (hy2M : y ^ 2 ≤ M) (h2Mk : 2 * M ^ k < N) :
    ∑ m ∈ Finset.Icc 1 M,
      (∑ p ∈ (Finset.Ioc z y).filter Nat.Prime,
        if p ∣ (N - 2 * m ^ k) then (2 : ℝ) / (p : ℝ) else 0) ^ 2 ≤
      160 * (M : ℝ) / (z : ℝ) := by
  set P : Finset ℕ := (Finset.Ioc z y).filter Nat.Prime
  obtain ⟨K, hNK⟩ := hEven
  have hN2K : N = 2 * K := by omega
  have hMkK : M ^ k ≤ K := by omega
  have hexpand : ∑ m ∈ Finset.Icc 1 M,
      (∑ p ∈ P, if p ∣ (N - 2 * m ^ k) then (2 : ℝ) / (p : ℝ) else 0) ^ 2 =
      ∑ p1 ∈ P, ∑ p2 ∈ P,
        (4 / ((p1 : ℝ) * (p2 : ℝ))) *
          (((Finset.Icc 1 M).filter (fun m => p1 ∣ (K - m ^ k) ∧ p2 ∣ (K - m ^ k))).card : ℝ) := by
    have hsq_m : ∀ m ∈ Finset.Icc 1 M,
        (∑ p ∈ P, if p ∣ (N - 2 * m ^ k) then (2 : ℝ) / (p : ℝ) else 0) ^ 2 =
        ∑ p1 ∈ P, ∑ p2 ∈ P,
          if p1 ∣ (K - m ^ k) ∧ p2 ∣ (K - m ^ k) then 4 / ((p1 : ℝ) * (p2 : ℝ)) else 0 := by
      intro m _
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p1 hp1 => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p2 hp2 => ?_
      have hodd : ∀ p ∈ P, p ∣ (N - 2 * m ^ k) ↔ p ∣ (K - m ^ k) := by
        intro p hp
        have hpr := (Finset.mem_filter.mp hp).2
        have hp_gt2 : 2 < p := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; omega
        have hcop2 : Nat.Coprime p 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
          have h2p : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h
          omega).symm
        have hsub : N - 2 * m ^ k = 2 * (K - m ^ k) := by omega
        rw [hsub]
        exact ⟨fun h => hcop2.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h 2⟩
      simp only [hodd p1 hp1, hodd p2 hp2]
      by_cases h1 : p1 ∣ (K - m ^ k) <;> by_cases h2 : p2 ∣ (K - m ^ k)
      · simp only [h1, h2, and_self, ite_true]; ring
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [Finset.sum_congr rfl hsq_m, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p2 _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hexpand]
  have hsum_inv_sq : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / (z : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
      (sum_inv_sq_tail z y (by omega))
  have hterm : ∀ p1 ∈ P, ∀ p2 ∈ P,
      (4 / ((p1 : ℝ) * (p2 : ℝ))) *
        (((Finset.Icc 1 M).filter (fun m => p1 ∣ (K - m ^ k) ∧ p2 ∣ (K - m ^ k))).card : ℝ) ≤
      (if p1 = p2 then 32 * (M : ℝ) * ((1 : ℝ) / ((p1 : ℝ) ^ 2)) else 0) +
      128 * (M : ℝ) * (((1 : ℝ) / ((p1 : ℝ) ^ 2)) * ((1 : ℝ) / ((p2 : ℝ) ^ 2))) := by
    intro p1 hp1 p2 hp2
    have hpr1 := (Finset.mem_filter.mp hp1).2
    have hpr2 := (Finset.mem_filter.mp hp2).2
    have hp1y : p1 ≤ y := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
    have hp2y : p2 ≤ y := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).2
    have hp1_pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hpr1.pos
    have hp2_pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hpr2.pos
    by_cases heq : p1 = p2
    · subst heq
      rw [ite_eq_left rfl]
      have hfilt : (Finset.Icc 1 M).filter (fun m => p1 ∣ (K - m ^ k) ∧ p1 ∣ (K - m ^ k)) =
          (Finset.Icc 1 M).filter (fun m => p1 ∣ (K - m ^ k)) := by
        ext m; simp
      rw [hfilt]
      have hp1M : p1 ≤ M := by
        have hy_le : y ≤ y ^ 2 := by nlinarith
        exact hp1y.trans (hy_le.trans hy2M)
      have hcard := card_Icc_pow_dvd_le_real hk M K p1 hpr1.pos hp1M hpr1.squarefree hMkK
      rw [hpr1.primeFactors, Finset.card_singleton, pow_one] at hcard
      have hp1_ge1 : (1 : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast hpr1.one_le
      have hdiag : (4 / ((p1 : ℝ) * (p1 : ℝ))) *
          (((Finset.Icc 1 M).filter (fun m => p1 ∣ (K - m ^ k))).card : ℝ) ≤
          32 * (M : ℝ) * ((1 : ℝ) / ((p1 : ℝ) ^ 2)) := by
        calc _ ≤ (4 / ((p1 : ℝ) * (p1 : ℝ))) * (2 * (M : ℝ) * 4 / (p1 : ℝ)) :=
              mul_le_mul_of_nonneg_left hcard (by positivity)
          _ = 32 * (M : ℝ) * ((1 : ℝ) / ((p1 : ℝ) ^ 2)) / (p1 : ℝ) := by
              field_simp [hp1_pos.ne']; ring
          _ ≤ 32 * (M : ℝ) * ((1 : ℝ) / ((p1 : ℝ) ^ 2)) := div_le_self (by positivity) hp1_ge1
      linarith [show (0 : ℝ) ≤ 128 * (M : ℝ) * (((1 : ℝ) / ((p1 : ℝ) ^ 2)) * ((1 : ℝ) / ((p1 : ℝ) ^ 2))) by positivity]
    · rw [ite_eq_right heq, zero_add]
      have hcop : Nat.Coprime p1 p2 := (Nat.coprime_primes hpr1 hpr2).mpr heq
      have hfilt : (Finset.Icc 1 M).filter (fun m => p1 ∣ (K - m ^ k) ∧ p2 ∣ (K - m ^ k)) =
          (Finset.Icc 1 M).filter (fun m => p1 * p2 ∣ (K - m ^ k)) := by
        ext m; simp only [Finset.mem_filter]
        exact and_congr_right fun _ =>
          ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2,
           fun h => ⟨(dvd_mul_right p1 p2).trans h, (dvd_mul_left p2 p1).trans h⟩⟩
      rw [hfilt]
      have hdM : p1 * p2 ≤ M := (Nat.mul_le_mul hp1y hp2y).trans (by simpa [sq] using hy2M)
      have hsq : Squarefree (p1 * p2) := (Nat.squarefree_mul hcop).mpr ⟨hpr1.squarefree, hpr2.squarefree⟩
      have hpf : (p1 * p2).primeFactors.card = 2 := by
        rw [Nat.primeFactors_mul hpr1.ne_zero hpr2.ne_zero, hpr1.primeFactors, hpr2.primeFactors,
          Finset.card_union_of_disjoint (by simp [heq]), Finset.card_singleton, Finset.card_singleton]
      have hcard := card_Icc_pow_dvd_le_real hk M K (p1 * p2) (Nat.mul_pos hpr1.pos hpr2.pos) hdM hsq hMkK
      rw [hpf, Nat.cast_mul] at hcard
      calc (4 / ((p1 : ℝ) * (p2 : ℝ))) *
            (((Finset.Icc 1 M).filter (fun m => p1 * p2 ∣ (K - m ^ k))).card : ℝ)
          ≤ (4 / ((p1 : ℝ) * (p2 : ℝ))) * (2 * (M : ℝ) * ((4 : ℝ) ^ 2) / ((p1 : ℝ) * (p2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hcard (by positivity)
        _ = 128 * (M : ℝ) * (((1 : ℝ) / ((p1 : ℝ) ^ 2)) * ((1 : ℝ) / ((p2 : ℝ) ^ 2))) := by
            field_simp [hp1_pos.ne', hp2_pos.ne']; ring
  have hsum_le : ∑ p1 ∈ P, ∑ p2 ∈ P,
        (4 / ((p1 : ℝ) * (p2 : ℝ))) *
          (((Finset.Icc 1 M).filter (fun m => p1 ∣ (K - m ^ k) ∧ p2 ∣ (K - m ^ k))).card : ℝ) ≤
      32 * (M : ℝ) * (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2)) +
      128 * (M : ℝ) * (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2)) ^ 2 := by
    calc _ ≤ ∑ p1 ∈ P, ∑ p2 ∈ P,
            ((if p1 = p2 then 32 * (M : ℝ) * ((1 : ℝ) / ((p1 : ℝ) ^ 2)) else 0) +
              128 * (M : ℝ) * (((1 : ℝ) / ((p1 : ℝ) ^ 2)) * ((1 : ℝ) / ((p2 : ℝ) ^ 2)))) :=
          Finset.sum_le_sum fun p1 hp1 => Finset.sum_le_sum fun p2 hp2 => hterm p1 hp1 p2 hp2
      _ = (∑ p1 ∈ P, ∑ p2 ∈ P, if p1 = p2 then 32 * (M : ℝ) * ((1 : ℝ) / ((p1 : ℝ) ^ 2)) else 0) +
          (∑ p1 ∈ P, ∑ p2 ∈ P, 128 * (M : ℝ) * (((1 : ℝ) / ((p1 : ℝ) ^ 2)) * ((1 : ℝ) / ((p2 : ℝ) ^ 2)))) := by
          simp_rw [Finset.sum_add_distrib]
      _ = 32 * (M : ℝ) * (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2)) +
          128 * (M : ℝ) * (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2)) ^ 2 := by
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p1 hp1 => ?_
            rw [Finset.sum_ite_eq P p1, ite_eq_left hp1]
          · rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p1 _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
  have hz_ge1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have h1z_le1 : (1 : ℝ) / (z : ℝ) ≤ 1 := div_le_one_of_le₀ hz_ge1 (by positivity)
  have hsq_le : (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2)) ^ 2 ≤ 1 / (z : ℝ) := by
    calc (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2)) ^ 2
        ≤ (1 / (z : ℝ)) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum_inv_sq 2
      _ = (1 / (z : ℝ)) * (1 / (z : ℝ)) := sq _
      _ ≤ (1 / (z : ℝ)) * 1 := mul_le_mul_of_nonneg_left h1z_le1 (by positivity)
      _ = 1 / (z : ℝ) := mul_one _
  calc _ ≤ 32 * (M : ℝ) * (1 / (z : ℝ)) + 128 * (M : ℝ) * (1 / (z : ℝ)) :=
        hsum_le.trans (add_le_add
          (mul_le_mul_of_nonneg_left hsum_inv_sq (by positivity))
          (mul_le_mul_of_nonneg_left hsq_le (by positivity)))
    _ = 160 * (M : ℝ) / (z : ℝ) := by ring

lemma singular_series_tail_sum_bound {φ : ℝ → ℝ} {Kφ0 C_s : ℝ}
    (hKφ0 : 0 ≤ Kφ0) (hCs : 0 < C_s) (hφbdd : ∀ x, |φ x| ≤ Kφ0)
    {k N M R₀ y z : ℕ} (hk : k = 3 ∨ k = 4) (hN : 2 ≤ N) (hEven : Even N)
    (h2Mk : 2 * M ^ k < N) (hR₀ : 16 ≤ R₀) (hz : 4 ≤ z) (hzy : z ≤ y) (hy2M : y ^ 2 ≤ M)
    (hsing_L2 : ∑ m ∈ Finset.Icc 1 M, (CentralSelberg.singular (N - 2 * m ^ k)) ^ 2 ≤ C_s * (M : ℝ)) :
    |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_trunc R₀ (N - 2 * m ^ k) -
      ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ k)| ≤
      Kφ0 * (M : ℝ) *
        (16 * C_s / Real.sqrt (Nat.sqrt R₀ : ℝ) +
          36 * C_s * Real.log (N : ℝ) / (y : ℝ) +
          18 * Real.sqrt (160 * C_s / (z : ℝ)) +
          9 * Real.exp (2 * Real.exp 1 * (2 * Real.log (Real.log (z : ℝ)) + 6) -
            Real.log (Nat.sqrt R₀ : ℝ) / Real.log (z : ℝ))) := by
  -- First show ∑ m, singular(N - 2m^k) ≤ C_s * M using 1 ≤ singular
  have hsing_L1 : ∑ m ∈ Finset.Icc 1 M, CentralSelberg.singular (N - 2 * m ^ k) ≤ C_s * (M : ℝ) := by
    calc ∑ m ∈ Finset.Icc 1 M, CentralSelberg.singular (N - 2 * m ^ k)
        ≤ ∑ m ∈ Finset.Icc 1 M, (CentralSelberg.singular (N - 2 * m ^ k)) ^ 2 := by
          refine Finset.sum_le_sum fun m _ => ?_
          have h1 := CentralSelberg.singular_one_le (N - 2 * m ^ k)
          nlinarith
      _ ≤ C_s * (M : ℝ) := hsing_L2
  -- Show Tendsto of the finite-X sum to the S_gold sum
  have htend : Tendsto (fun X : ℕ =>
      |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_trunc R₀ (N - 2 * m ^ k) -
        ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_X_fn X (N - 2 * m ^ k)|)
      atTop (𝓝 |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_trunc R₀ (N - 2 * m ^ k) -
        ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ k)|) := by
    set W_sum : ℝ := ∑ m ∈ Finset.Icc 1 M,
      φ ((m : ℝ) / (M : ℝ)) * (2 * ∏ p ∈ (N - 2 * m ^ k).primeFactors.filter (fun p => 2 < p),
        (((p : ℝ) - 1) / ((p : ℝ) - 2)))
    have hX_fac : ∀ X : ℕ, ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_X_fn X (N - 2 * m ^ k) =
        (∏ p ∈ (Finset.Icc 3 X).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)) * W_sum := by
      intro X
      dsimp only [W_sum, S_X_fn]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hG_fac : ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ k) =
        C2_const * W_sum := by
      dsimp only [W_sum, S_gold_fn]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    simp_rw [hX_fac, hG_fac]
    exact (tendsto_const_nhds.sub (tendsto_C2_partial.mul tendsto_const_nhds)).abs
  refine le_of_tendsto htend ?_
  rw [Filter.eventually_atTop]
  refine ⟨max R₀ N, fun X hX => ?_⟩
  have hXR : R₀ ≤ X := (le_max_left R₀ N).trans hX
  have hXN : N ≤ X := (le_max_right R₀ N).trans hX
  have hdiff_X : |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_trunc R₀ (N - 2 * m ^ k) -
      ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_X_fn X (N - 2 * m ^ k)| ≤
      Kφ0 * ∑ m ∈ Finset.Icc 1 M, ∑ q ∈ (Q_smooth X).filter (fun q => R₀ < q),
        |f_sing (N - 2 * m ^ k) q| := by
    rw [abs_sub_comm, ← Finset.sum_sub_distrib, Finset.mul_sum]
    calc |∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) * S_X_fn X (N - 2 * m ^ k) -
            φ ((m : ℝ) / (M : ℝ)) * S_trunc R₀ (N - 2 * m ^ k))|
        ≤ ∑ m ∈ Finset.Icc 1 M, |φ ((m : ℝ) / (M : ℝ)) * (S_X_fn X (N - 2 * m ^ k) -
            S_trunc R₀ (N - 2 * m ^ k))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun m _ => by rw [mul_sub]
      _ ≤ ∑ m ∈ Finset.Icc 1 M, Kφ0 * ∑ q ∈ (Q_smooth X).filter (fun q => R₀ < q),
            |f_sing (N - 2 * m ^ k) q| := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
          have h2mk_lt : 2 * m ^ k < N :=
            lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hmM k)) h2Mk
          have hv0 : 0 < N - 2 * m ^ k := by omega
          have hv_even : Even (N - 2 * m ^ k) := by
            obtain ⟨K, rfl⟩ := hEven
            exact ⟨K - m ^ k, by omega⟩
          rw [abs_mul, S_X_sub_S_trunc_eq X R₀ (N - 2 * m ^ k) hv0 hv_even hXR (by omega)
            ((Nat.sub_le N _).trans hXN)]
          exact mul_le_mul (hφbdd _) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) hKφ0
  -- Sum the 4-piece pointwise bound over m ∈ Icc 1 M
  let B_med : ℕ → ℝ := fun m =>
    ∑ p ∈ (Finset.Ioc z y).filter Nat.Prime, if p ∣ (N - 2 * m ^ k) then (2 : ℝ) / (p : ℝ) else 0
  have hCS_med : ∑ m ∈ Finset.Icc 1 M, B_med m * CentralSelberg.singular (N - 2 * m ^ k) ≤
      Real.sqrt (160 * C_s / (z : ℝ)) * (M : ℝ) := by
    have hL2B : ∑ m ∈ Finset.Icc 1 M, (B_med m) ^ 2 ≤ 160 * (M : ℝ) / (z : ℝ) :=
      piece3_medium_primes_L2_le hk hEven (by omega) hzy hy2M h2Mk
    calc ∑ m ∈ Finset.Icc 1 M, B_med m * CentralSelberg.singular (N - 2 * m ^ k)
        ≤ Real.sqrt (∑ m ∈ Finset.Icc 1 M, (B_med m) ^ 2) *
            Real.sqrt (∑ m ∈ Finset.Icc 1 M, (CentralSelberg.singular (N - 2 * m ^ k)) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt (Finset.Icc 1 M) _ _
      _ ≤ Real.sqrt (160 * (M : ℝ) / (z : ℝ)) * Real.sqrt (C_s * (M : ℝ)) :=
          mul_le_mul (Real.sqrt_le_sqrt hL2B) (Real.sqrt_le_sqrt hsing_L2)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((160 * C_s / (z : ℝ)) * ((M : ℝ) * (M : ℝ))) := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1; ring
      _ = Real.sqrt (160 * C_s / (z : ℝ)) * (M : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul_self (Nat.cast_nonneg M)]
  have hsum_pt : ∑ m ∈ Finset.Icc 1 M, ∑ q ∈ (Q_smooth X).filter (fun q => R₀ < q),
        |f_sing (N - 2 * m ^ k) q| ≤
      (M : ℝ) * (16 * C_s / Real.sqrt (Nat.sqrt R₀ : ℝ) +
          36 * C_s * Real.log (N : ℝ) / (y : ℝ) +
          18 * Real.sqrt (160 * C_s / (z : ℝ)) +
          9 * Real.exp (2 * Real.exp 1 * (2 * Real.log (Real.log (z : ℝ)) + 6) -
            Real.log (Nat.sqrt R₀ : ℝ) / Real.log (z : ℝ))) := by
    calc ∑ m ∈ Finset.Icc 1 M, ∑ q ∈ (Q_smooth X).filter (fun q => R₀ < q),
            |f_sing (N - 2 * m ^ k) q|
        ≤ ∑ m ∈ Finset.Icc 1 M,
            ((16 / Real.sqrt (Nat.sqrt R₀ : ℝ)) * CentralSelberg.singular (N - 2 * m ^ k) +
              (36 * Real.log (N : ℝ) / (y : ℝ)) * CentralSelberg.singular (N - 2 * m ^ k) +
              18 * B_med m * CentralSelberg.singular (N - 2 * m ^ k) +
              9 * Real.exp (2 * Real.exp 1 * (2 * Real.log (Real.log (z : ℝ)) + 6) -
                Real.log (Nat.sqrt R₀ : ℝ) / Real.log (z : ℝ))) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
          have h2mk_lt : 2 * m ^ k < N :=
            lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hmM k)) h2Mk
          exact sum_Q_smooth_tail_pointwise X N R₀ y z (N - 2 * m ^ k) (by omega)
            (Nat.sub_le N _) hN hR₀ hz hzy
      _ = (16 / Real.sqrt (Nat.sqrt R₀ : ℝ)) * (∑ m ∈ Finset.Icc 1 M, CentralSelberg.singular (N - 2 * m ^ k)) +
          (36 * Real.log (N : ℝ) / (y : ℝ)) * (∑ m ∈ Finset.Icc 1 M, CentralSelberg.singular (N - 2 * m ^ k)) +
          18 * (∑ m ∈ Finset.Icc 1 M, B_med m * CentralSelberg.singular (N - 2 * m ^ k)) +
          (M : ℝ) * (9 * Real.exp (2 * Real.exp 1 * (2 * Real.log (Real.log (z : ℝ)) + 6) -
            Real.log (Nat.sqrt R₀ : ℝ) / Real.log (z : ℝ))) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc, ← Finset.mul_sum,
            Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring
      _ ≤ (16 / Real.sqrt (Nat.sqrt R₀ : ℝ)) * (C_s * (M : ℝ)) +
          (36 * Real.log (N : ℝ) / (y : ℝ)) * (C_s * (M : ℝ)) +
          18 * (Real.sqrt (160 * C_s / (z : ℝ)) * (M : ℝ)) +
          (M : ℝ) * (9 * Real.exp (2 * Real.exp 1 * (2 * Real.log (Real.log (z : ℝ)) + 6) -
            Real.log (Nat.sqrt R₀ : ℝ) / Real.log (z : ℝ))) := by
          have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
          gcongr
      _ = _ := by ring
  calc _ ≤ Kφ0 * _ := hdiff_X
    _ ≤ Kφ0 * ((M : ℝ) * _) := mul_le_mul_of_nonneg_left hsum_pt hKφ0
    _ = _ := by ring

/-! ## Section 5: Denominator lower bound, asymptotics, and final assembly -/

lemma c_W_pos {W : ℝ → ℝ} (hWcont : Continuous W) (hW0 : ∀ x, 0 ≤ W x)
    (hWhalf : 0 < W (1 / 2 : ℝ)) : 0 < c_W_fn W := by
  unfold c_W_fn
  refine intervalIntegral.integral_pos (by norm_num)
    (hWcont.mul (hWcont.comp (continuous_const.sub continuous_id))).continuousOn
    (fun u _ => mul_nonneg (hW0 u) (hW0 (1 - u)))
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1]
  exact mul_pos hWhalf hWhalf

lemma denom_lower_bound {W φ : ℝ → ℝ}
    (hWcont : Continuous W) (hW0 : ∀ x, 0 ≤ W x) (hWhalf : 0 < W (1 / 2 : ℝ))
    (hφcont : Continuous φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ34 : 0 < φ (3 / 4 : ℝ)) :
    ∃ c_denom : ℝ, 0 < c_denom ∧ ∃ M_den : ℕ, 1 ≤ M_den ∧
      ∀ (N M k : ℕ), M_den ≤ M →
        c_denom * (M : ℝ) * (N : ℝ) ≤
          c_W_fn W * (N : ℝ) *
            ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ k) := by
  have hcW := c_W_pos hWcont hW0 hWhalf
  obtain ⟨cφ, hcφ, M_den, hMden, hsumφ⟩ := sum_phi_lower hφcont hφ0 hφ34
  refine ⟨c_W_fn W * cφ, mul_pos hcW hcφ, M_den, hMden, fun N M k hM => ?_⟩
  have hsum_ge : cφ * (M : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ k) := by
    calc cφ * (M : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) := hsumφ M hM
      _ ≤ ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ k) :=
          Finset.sum_le_sum fun m _ => le_mul_of_one_le_right (hφ0 _) (one_le_S_gold_fn _)
  calc c_W_fn W * cφ * (M : ℝ) * (N : ℝ)
      = c_W_fn W * (N : ℝ) * (cφ * (M : ℝ)) := by ring
    _ ≤ c_W_fn W * (N : ℝ) *
          ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ k) :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)

lemma pow_sum_singular_sq_le {k : ℕ} (hk : k = 3 ∨ k = 4) :
    ∃ C_s : ℝ, 0 < C_s ∧ ∃ N_s : ℕ, 10000 ≤ N_s ∧
      ∀ N M : ℕ, N_s ≤ N → Even N → (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ) → 10 * M ^ 4 < N →
        ∑ m ∈ Finset.Icc 1 M, (CentralSelberg.singular (N - 2 * m ^ k)) ^ 2 ≤ C_s * (M : ℝ) := by
  rcases hk with rfl | rfl
  · obtain ⟨C_s, hCs, N_s, hNs, hbound⟩ :=
      Conjectures.Goldbach.SingleNCubicShiftFourGrh.MainAndSieve.cubic_sum_singular_sq_le
    refine ⟨C_s, hCs, N_s, hNs, fun N M hN hEven hMlo hMhi => ?_⟩
    have hM4N : (M : ℝ) ^ 4 ≤ (N : ℝ) := by
      have : M ^ 4 ≤ N := by omega
      exact_mod_cast this
    exact hbound N M hN hEven hMlo hM4N
  · obtain ⟨C_s, hCs, N_s, hNs, hbound⟩ :=
      Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.FourthRootSieveL2.sum_singular_fourth_sq_le
    refine ⟨C_s, hCs, N_s, hNs, fun N M hN hEven hMlo hMhi => ?_⟩
    exact hbound N M hN hEven hMlo (by omega)

lemma eventually_rpow_log_ge (p C : ℝ) (hp : 0 < p) :
    ∀ᶠ N : ℕ in atTop, C ≤ (Real.log (N : ℝ)) ^ p :=
  ((tendsto_rpow_atTop hp).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
    (eventually_ge_atTop C)

lemma eventually_log_rpow_le_rpow (A B C : ℝ) (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, C * (Real.log (N : ℝ)) ^ A ≤ (N : ℝ) ^ B := by
  set D : ℝ := max C 0 + 1
  have hD : 0 < D := by positivity
  have ht : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ A / (N : ℝ) ^ B) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop A hB).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hev := ht.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / D))
  filter_upwards [hev, eventually_ge_atTop 2] with N hlt hN2
  have hNpos : (0 : ℝ) < (N : ℝ) ^ B := Real.rpow_pos_of_pos (by positivity) B
  have hlog_nn : 0 ≤ (Real.log (N : ℝ)) ^ A :=
    Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) A
  have h1 : (Real.log (N : ℝ)) ^ A ≤ (1 / D) * (N : ℝ) ^ B := (div_le_iff₀ hNpos).mp hlt.le
  have hCD : C ≤ D := by dsimp only [D]; linarith [le_max_left C 0]
  calc C * (Real.log (N : ℝ)) ^ A
      ≤ D * (Real.log (N : ℝ)) ^ A := mul_le_mul_of_nonneg_right hCD hlog_nn
    _ ≤ D * ((1 / D) * (N : ℝ) ^ B) := mul_le_mul_of_nonneg_left h1 hD.le
    _ = (N : ℝ) ^ B := by field_simp [hD.ne']

lemma eventually_loglog_rpow_le_log_rpow (A B C : ℝ) (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, C * (Real.log (Real.log (N : ℝ)) + 2) ^ A ≤ (Real.log (N : ℝ)) ^ B := by
  have ht_log : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_ll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht_log
  set D : ℝ := (max C 0 + 1) * (3 : ℝ) ^ |A|
  have hD : 0 < D := by positivity
  have ht : Tendsto (fun N : ℕ => (Real.log (Real.log (N : ℝ))) ^ A / (Real.log (N : ℝ)) ^ B) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop A hB).tendsto_div_nhds_zero.comp ht_log
  have hev := ht.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / D))
  filter_upwards [hev, ht_log.eventually (eventually_ge_atTop (10 : ℝ)),
    ht_ll.eventually (eventually_ge_atTop (2 : ℝ))] with N hlt hL10 hLL2
  have hLpos : 0 < Real.log (N : ℝ) ^ B := Real.rpow_pos_of_pos (by linarith) B
  have hLLpos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have h3pow : (Real.log (Real.log (N : ℝ)) + 2) ^ A ≤
      (3 : ℝ) ^ |A| * (Real.log (Real.log (N : ℝ))) ^ A := by
    by_cases hA : 0 ≤ A
    · rw [abs_of_nonneg hA, ← Real.mul_rpow (by norm_num) hLLpos.le]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hA
    · have hAne : A ≤ 0 := le_of_not_ge hA
      have h1 : (Real.log (Real.log (N : ℝ)) + 2) ^ A ≤ (Real.log (Real.log (N : ℝ))) ^ A :=
        Real.rpow_le_rpow_of_nonpos hLLpos (by linarith) hAne
      have h3ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ |A| := Real.one_le_rpow (by norm_num) (abs_nonneg A)
      exact h1.trans (le_mul_of_one_le_left (Real.rpow_nonneg hLLpos.le A) h3ge1)
  have h1 : (Real.log (Real.log (N : ℝ))) ^ A ≤ (1 / D) * (Real.log (N : ℝ)) ^ B :=
    (div_le_iff₀ hLpos).mp hlt.le
  have hC : C ≤ max C 0 + 1 := by linarith [le_max_left C 0]
  calc C * (Real.log (Real.log (N : ℝ)) + 2) ^ A
      ≤ (max C 0 + 1) * ((3 : ℝ) ^ |A| * (Real.log (Real.log (N : ℝ))) ^ A) :=
        mul_le_mul hC h3pow (Real.rpow_nonneg (by linarith) A) (by positivity)
    _ = D * (Real.log (Real.log (N : ℝ))) ^ A := by dsimp only [D]; ring
    _ ≤ D * ((1 / D) * (Real.log (N : ℝ)) ^ B) := mul_le_mul_of_nonneg_left h1 hD.le
    _ = (Real.log (N : ℝ)) ^ B := by field_simp [hD.ne']

lemma floor_bounds_of_ge_two {x : ℝ} (hx : 2 ≤ x) :
    (1 / 2 : ℝ) * x ≤ (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x := by
  refine ⟨?_, Nat.floor_le (by linarith)⟩
  have hlt := Nat.sub_one_lt_floor x
  linarith

lemma minor_arc_asymptotic_bound {W φ : ℝ → ℝ} {KW0 Kφ0 Kφ1 : ℝ}
    (hKW0 : 0 ≤ KW0) (hWbdd : ∀ x, |W x| ≤ KW0)
    (hKφ0 : 0 ≤ Kφ0) (hKφ1 : 0 ≤ Kφ1)
    (hφsupp : Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1)
    (hφbdd : ∀ x, |φ x| ≤ Kφ0) (hφlip : ∀ x y, |φ x - φ y| ≤ Kφ1 * |x - y|)
    {k : ℕ} (hk : k = 3 ∨ k = 4) {ε : ℝ} (hε : 0 < ε) :
    let α : ℝ := if k = 3 then 4 else 8
    let ε₁ : ℝ := min (ε / 2) 1
    ∃ C_min : ℝ, 0 < C_min ∧ ∃ β_min γ_min : ℝ, 0 < β_min ∧ 0 < γ_min ∧
      ∀ (N M R₀ Q : ℕ),
        2 ≤ N → 6 ≤ M → 2 ≤ R₀ → R₀ ≤ M / 3 → 2 * R₀ < Q → R₀ * Q ≤ (M / 3) ^ k →
        (M : ℝ) ≤ (Real.log (N : ℝ)) ^ (α + ε) →
        (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (α + ε₁) ≤ (R₀ : ℝ) →
        (10 : ℝ) ≤ Real.log (N : ℝ) →
        (2 : ℝ) ≤ Real.log (Real.log (N : ℝ)) →
        let minorSet : Set ℝ :=
          Set.Ioc (arcRad Q 1) (1 + arcRad Q 1) \ ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2
        ‖∫ α_t in minorSet, P_sum W N α_t ^ 2 * F_phi φ M k α_t * e (-(N : ℝ) * α_t)‖ ≤
          (M : ℝ) * (N : ℝ) *
            (C_min * (Real.log (Real.log (N : ℝ)) + 2) ^ γ_min / (Real.log (N : ℝ)) ^ β_min) := by
  intro α ε₁
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε) zero_lt_one
  rcases hk with rfl | rfl
  · have hα4 : α = 4 := by dsimp only [α]; norm_num
    set ηw : ℝ := ε₁ / (8 * (4 + ε))
    have hηw : 0 < ηw := by positivity
    obtain ⟨C3, hC3, hWeyl3⟩ := norm_F_phi_minor_cubic hKφ0 hKφ1 hφsupp hφbdd hφlip ηw hηw
    set C_min : ℝ := 2 * KW0 ^ 2 * (Kφ0 + Kφ1) * C3 * (4 + ε + 1) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) + 1
    refine ⟨C_min, by positivity, ε₁ / 8, 1 / 4, by positivity, by norm_num,
      fun N M R₀ Q hN hM hR₀ hRM h2RQ hRQ hMhi hRlo hL10 hLL2 => ?_⟩
    intro minorSet
    have hLpos : 0 < Real.log (N : ℝ) := by linarith
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hRpos : (0 : ℝ) < (R₀ : ℝ) := by positivity
    set B : ℝ := (Kφ0 + Kφ1) * C3 * (M : ℝ) ^ (1 + ηw) *
      (Real.log (M : ℝ) + 2) ^ (1 / 4 : ℝ) * (R₀ : ℝ) ^ (-(1 / 4 : ℝ))
    have hB_nn : 0 ≤ B := by
      have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
      positivity
    have hmin_int := minor_integral_bound hKW0 hWbdd hB_nn hN (by omega) h2RQ
      (fun α_t hα_t => hWeyl3 M R₀ Q α_t hM hR₀ hRM h2RQ hRQ hα_t)
    have hM_split : (M : ℝ) ^ (1 + ηw) = (M : ℝ) * (M : ℝ) ^ ηw := by
      rw [Real.rpow_add hMpos, Real.rpow_one]
    have hM_eta : (M : ℝ) ^ ηw ≤ (Real.log (N : ℝ)) ^ (ε₁ / 8) := by
      calc (M : ℝ) ^ ηw ≤ ((Real.log (N : ℝ)) ^ (4 + ε)) ^ ηw := by
            rw [hα4] at hMhi; exact Real.rpow_le_rpow hMpos.le hMhi hηw.le
        _ = (Real.log (N : ℝ)) ^ ((4 + ε) * ηw) := (Real.rpow_mul hLpos.le _ _).symm
        _ = (Real.log (N : ℝ)) ^ (ε₁ / 8) := by
            congr 1; dsimp only [ηw]; field_simp [show (4 : ℝ) + ε ≠ 0 by linarith]
    have hlogM_le : (Real.log (M : ℝ) + 2) ^ (1 / 4 : ℝ) ≤
        (4 + ε + 1) ^ (1 / 4 : ℝ) * (Real.log (Real.log (N : ℝ)) + 2) ^ (1 / 4 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by linarith)]
      apply Real.rpow_le_rpow (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M) : (1 : ℝ) ≤ (M : ℝ))]) _ (by norm_num)
      have h1 : Real.log (M : ℝ) ≤ (4 + ε) * Real.log (Real.log (N : ℝ)) := by
        rw [hα4] at hMhi
        calc Real.log (M : ℝ) ≤ Real.log ((Real.log (N : ℝ)) ^ (4 + ε)) := Real.log_le_log hMpos hMhi
          _ = (4 + ε) * Real.log (Real.log (N : ℝ)) := Real.log_rpow hLpos _
      nlinarith
    have hR_neg : (R₀ : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        (2 : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (-(1 + ε₁ / 4)) := by
      rw [hα4] at hRlo
      have h1 : (R₀ : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (4 + ε₁)) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hRlo (by norm_num)
      refine h1.trans_eq ?_
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hLpos.le]
      have hhalf : (1 / 2 : ℝ) ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
      rw [hhalf]
      congr 2; ring
    have hpow_comb : (Real.log (N : ℝ)) ^ (ε₁ / 8) * (Real.log (N : ℝ)) ^ (-(1 + ε₁ / 4)) * Real.log (N : ℝ) =
        1 / (Real.log (N : ℝ)) ^ (ε₁ / 8) := by
      calc (Real.log (N : ℝ)) ^ (ε₁ / 8) * (Real.log (N : ℝ)) ^ (-(1 + ε₁ / 4)) * Real.log (N : ℝ)
          = (Real.log (N : ℝ)) ^ (ε₁ / 8 + -(1 + ε₁ / 4)) * (Real.log (N : ℝ)) ^ (1 : ℝ) := by
            rw [← Real.rpow_add hLpos, Real.rpow_one]
        _ = (Real.log (N : ℝ)) ^ (-(ε₁ / 8)) := by
            rw [← Real.rpow_add hLpos]; congr 1; ring
        _ = 1 / (Real.log (N : ℝ)) ^ (ε₁ / 8) := by rw [Real.rpow_neg hLpos.le, one_div]
    refine hmin_int.trans ?_
    have hrew : B * (2 * KW0 ^ 2 * (N : ℝ) * Real.log (N : ℝ)) =
        (M : ℝ) * (N : ℝ) *
          ((2 * KW0 ^ 2 * (Kφ0 + Kφ1) * C3) *
            ((M : ℝ) ^ ηw * (Real.log (M : ℝ) + 2) ^ (1 / 4 : ℝ) * (R₀ : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (N : ℝ))) := by
      dsimp only [B]; rw [hM_split]; ring
    rw [hrew]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hinner : (M : ℝ) ^ ηw * (Real.log (M : ℝ) + 2) ^ (1 / 4 : ℝ) * (R₀ : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (N : ℝ) ≤
        (4 + ε + 1) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
          ((Real.log (Real.log (N : ℝ)) + 2) ^ (1 / 4 : ℝ) / (Real.log (N : ℝ)) ^ (ε₁ / 8)) := by
      have h12 : (M : ℝ) ^ ηw * (Real.log (M : ℝ) + 2) ^ (1 / 4 : ℝ) * (R₀ : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          (Real.log (N : ℝ)) ^ (ε₁ / 8) *
            ((4 + ε + 1) ^ (1 / 4 : ℝ) * (Real.log (Real.log (N : ℝ)) + 2) ^ (1 / 4 : ℝ)) *
            ((2 : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (-(1 + ε₁ / 4))) :=
        mul_le_mul (mul_le_mul hM_eta hlogM_le (by positivity) (by positivity))
          hR_neg (by positivity) (by positivity)
      calc _ ≤ ((Real.log (N : ℝ)) ^ (ε₁ / 8) *
              ((4 + ε + 1) ^ (1 / 4 : ℝ) * (Real.log (Real.log (N : ℝ)) + 2) ^ (1 / 4 : ℝ)) *
              ((2 : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (-(1 + ε₁ / 4)))) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_right h12 hLpos.le
        _ = (4 + ε + 1) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
              (Real.log (Real.log (N : ℝ)) + 2) ^ (1 / 4 : ℝ) *
              ((Real.log (N : ℝ)) ^ (ε₁ / 8) * (Real.log (N : ℝ)) ^ (-(1 + ε₁ / 4)) * Real.log (N : ℝ)) := by ring
        _ = (4 + ε + 1) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
              ((Real.log (Real.log (N : ℝ)) + 2) ^ (1 / 4 : ℝ) / (Real.log (N : ℝ)) ^ (ε₁ / 8)) := by
            rw [hpow_comb]; ring
    calc (2 * KW0 ^ 2 * (Kφ0 + Kφ1) * C3) *
          ((M : ℝ) ^ ηw * (Real.log (M : ℝ) + 2) ^ (1 / 4 : ℝ) * (R₀ : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (N : ℝ))
        ≤ (2 * KW0 ^ 2 * (Kφ0 + Kφ1) * C3) *
            ((4 + ε + 1) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
              ((Real.log (Real.log (N : ℝ)) + 2) ^ (1 / 4 : ℝ) / (Real.log (N : ℝ)) ^ (ε₁ / 8))) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (2 * KW0 ^ 2 * (Kφ0 + Kφ1) * C3 * (4 + ε + 1) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) *
            (Real.log (Real.log (N : ℝ)) + 2) ^ (1 / 4 : ℝ) / (Real.log (N : ℝ)) ^ (ε₁ / 8) := by ring
      _ ≤ C_min * (Real.log (Real.log (N : ℝ)) + 2) ^ (1 / 4 : ℝ) / (Real.log (N : ℝ)) ^ (ε₁ / 8) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp only [C_min]; linarith
  · have hα8 : α = 8 := by dsimp only [α]; norm_num
    set δ : ℝ := ε₁ / (12 * (8 + ε))
    have hδ : 0 < δ := by positivity
    obtain ⟨C4, hC4, hWeyl4⟩ := norm_F_phi_minor_quartic hKφ0 hKφ1 hφsupp hφbdd hφlip δ hδ
    set C_min : ℝ := 2 * KW0 ^ 2 * (Kφ0 + Kφ1) * C4 * (8 + ε + 1) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) + 1
    refine ⟨C_min, by positivity, ε₁ / 16, 1 / 8, by positivity, by norm_num,
      fun N M R₀ Q hN hM hR₀ hRM h2RQ hRQ hMhi hRlo hL10 hLL2 => ?_⟩
    intro minorSet
    have hLpos : 0 < Real.log (N : ℝ) := by linarith
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hRpos : (0 : ℝ) < (R₀ : ℝ) := by positivity
    set B : ℝ := (Kφ0 + Kφ1) * C4 * (M : ℝ) ^ (1 + 3 * δ / 4) *
      (1 + Real.log (M : ℝ)) ^ (1 / 8 : ℝ) * (R₀ : ℝ) ^ (-(1 / 8 : ℝ))
    have hB_nn : 0 ≤ B := by
      have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
      positivity
    have hmin_int := minor_integral_bound hKW0 hWbdd hB_nn hN (by omega) h2RQ
      (fun α_t hα_t => hWeyl4 M R₀ Q α_t hM hR₀ hRM h2RQ hRQ hα_t)
    have hM_split : (M : ℝ) ^ (1 + 3 * δ / 4) = (M : ℝ) * (M : ℝ) ^ (3 * δ / 4) := by
      rw [Real.rpow_add hMpos, Real.rpow_one]
    have hM_delta : (M : ℝ) ^ (3 * δ / 4) ≤ (Real.log (N : ℝ)) ^ (ε₁ / 16) := by
      calc (M : ℝ) ^ (3 * δ / 4) ≤ ((Real.log (N : ℝ)) ^ (8 + ε)) ^ (3 * δ / 4) := by
            rw [hα8] at hMhi; exact Real.rpow_le_rpow hMpos.le hMhi (by positivity)
        _ = (Real.log (N : ℝ)) ^ ((8 + ε) * (3 * δ / 4)) := (Real.rpow_mul hLpos.le _ _).symm
        _ = (Real.log (N : ℝ)) ^ (ε₁ / 16) := by
            congr 1; dsimp only [δ]; field_simp [show (8 : ℝ) + ε ≠ 0 by linarith]; ring
    have hlogM_le : (1 + Real.log (M : ℝ)) ^ (1 / 8 : ℝ) ≤
        (8 + ε + 1) ^ (1 / 8 : ℝ) * (Real.log (Real.log (N : ℝ)) + 2) ^ (1 / 8 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by linarith)]
      apply Real.rpow_le_rpow (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M) : (1 : ℝ) ≤ (M : ℝ))]) _ (by norm_num)
      have h1 : Real.log (M : ℝ) ≤ (8 + ε) * Real.log (Real.log (N : ℝ)) := by
        rw [hα8] at hMhi
        calc Real.log (M : ℝ) ≤ Real.log ((Real.log (N : ℝ)) ^ (8 + ε)) := Real.log_le_log hMpos hMhi
          _ = (8 + ε) * Real.log (Real.log (N : ℝ)) := Real.log_rpow hLpos _
      nlinarith
    have hR_neg : (R₀ : ℝ) ^ (-(1 / 8 : ℝ)) ≤
        (2 : ℝ) ^ (1 / 8 : ℝ) * (Real.log (N : ℝ)) ^ (-(1 + ε₁ / 8)) := by
      rw [hα8] at hRlo
      have h1 : (R₀ : ℝ) ^ (-(1 / 8 : ℝ)) ≤
          ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (8 + ε₁)) ^ (-(1 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hRlo (by norm_num)
      refine h1.trans_eq ?_
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hLpos.le]
      have hhalf : (1 / 2 : ℝ) ^ (-(1 / 8 : ℝ)) = (2 : ℝ) ^ (1 / 8 : ℝ) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
      rw [hhalf]
      congr 2; ring
    have hpow_comb : (Real.log (N : ℝ)) ^ (ε₁ / 16) * (Real.log (N : ℝ)) ^ (-(1 + ε₁ / 8)) * Real.log (N : ℝ) =
        1 / (Real.log (N : ℝ)) ^ (ε₁ / 16) := by
      calc (Real.log (N : ℝ)) ^ (ε₁ / 16) * (Real.log (N : ℝ)) ^ (-(1 + ε₁ / 8)) * Real.log (N : ℝ)
          = (Real.log (N : ℝ)) ^ (ε₁ / 16 + -(1 + ε₁ / 8)) * (Real.log (N : ℝ)) ^ (1 : ℝ) := by
            rw [← Real.rpow_add hLpos, Real.rpow_one]
        _ = (Real.log (N : ℝ)) ^ (-(ε₁ / 16)) := by
            rw [← Real.rpow_add hLpos]; congr 1; ring
        _ = 1 / (Real.log (N : ℝ)) ^ (ε₁ / 16) := by rw [Real.rpow_neg hLpos.le, one_div]
    refine hmin_int.trans ?_
    have hrew : B * (2 * KW0 ^ 2 * (N : ℝ) * Real.log (N : ℝ)) =
        (M : ℝ) * (N : ℝ) *
          ((2 * KW0 ^ 2 * (Kφ0 + Kφ1) * C4) *
            ((M : ℝ) ^ (3 * δ / 4) * (1 + Real.log (M : ℝ)) ^ (1 / 8 : ℝ) * (R₀ : ℝ) ^ (-(1 / 8 : ℝ)) * Real.log (N : ℝ))) := by
      dsimp only [B]; rw [hM_split]; ring
    rw [hrew]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hinner : (M : ℝ) ^ (3 * δ / 4) * (1 + Real.log (M : ℝ)) ^ (1 / 8 : ℝ) * (R₀ : ℝ) ^ (-(1 / 8 : ℝ)) * Real.log (N : ℝ) ≤
        (8 + ε + 1) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) *
          ((Real.log (Real.log (N : ℝ)) + 2) ^ (1 / 8 : ℝ) / (Real.log (N : ℝ)) ^ (ε₁ / 16)) := by
      have h12 : (M : ℝ) ^ (3 * δ / 4) * (1 + Real.log (M : ℝ)) ^ (1 / 8 : ℝ) * (R₀ : ℝ) ^ (-(1 / 8 : ℝ)) ≤
          (Real.log (N : ℝ)) ^ (ε₁ / 16) *
            ((8 + ε + 1) ^ (1 / 8 : ℝ) * (Real.log (Real.log (N : ℝ)) + 2) ^ (1 / 8 : ℝ)) *
            ((2 : ℝ) ^ (1 / 8 : ℝ) * (Real.log (N : ℝ)) ^ (-(1 + ε₁ / 8))) :=
        mul_le_mul (mul_le_mul hM_delta hlogM_le (by positivity) (by positivity))
          hR_neg (by positivity) (by positivity)
      calc _ ≤ ((Real.log (N : ℝ)) ^ (ε₁ / 16) *
              ((8 + ε + 1) ^ (1 / 8 : ℝ) * (Real.log (Real.log (N : ℝ)) + 2) ^ (1 / 8 : ℝ)) *
              ((2 : ℝ) ^ (1 / 8 : ℝ) * (Real.log (N : ℝ)) ^ (-(1 + ε₁ / 8)))) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_right h12 hLpos.le
        _ = (8 + ε + 1) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) *
              (Real.log (Real.log (N : ℝ)) + 2) ^ (1 / 8 : ℝ) *
              ((Real.log (N : ℝ)) ^ (ε₁ / 16) * (Real.log (N : ℝ)) ^ (-(1 + ε₁ / 8)) * Real.log (N : ℝ)) := by ring
        _ = (8 + ε + 1) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) *
              ((Real.log (Real.log (N : ℝ)) + 2) ^ (1 / 8 : ℝ) / (Real.log (N : ℝ)) ^ (ε₁ / 16)) := by
            rw [hpow_comb]; ring
    calc (2 * KW0 ^ 2 * (Kφ0 + Kφ1) * C4) *
          ((M : ℝ) ^ (3 * δ / 4) * (1 + Real.log (M : ℝ)) ^ (1 / 8 : ℝ) * (R₀ : ℝ) ^ (-(1 / 8 : ℝ)) * Real.log (N : ℝ))
        ≤ (2 * KW0 ^ 2 * (Kφ0 + Kφ1) * C4) *
            ((8 + ε + 1) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) *
              ((Real.log (Real.log (N : ℝ)) + 2) ^ (1 / 8 : ℝ) / (Real.log (N : ℝ)) ^ (ε₁ / 16))) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (2 * KW0 ^ 2 * (Kφ0 + Kφ1) * C4 * (8 + ε + 1) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ)) *
            (Real.log (Real.log (N : ℝ)) + 2) ^ (1 / 8 : ℝ) / (Real.log (N : ℝ)) ^ (ε₁ / 16) := by ring
      _ ≤ C_min * (Real.log (Real.log (N : ℝ)) + 2) ^ (1 / 8 : ℝ) / (Real.log (N : ℝ)) ^ (ε₁ / 16) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp only [C_min]; linarith

lemma repl_factor_bound {k M R₀ Q : ℕ} {L α ε ε₁ KW0 Kφ0 C_gal τ : ℝ}
    (hk : k = 3 ∨ k = 4) (hα : α = if k = 3 then 4 else 8)
    (hε : 0 < ε) (hε₁ : ε₁ ≤ ε / 2)
    (_hKW0 : 0 ≤ KW0) (hKφ0 : 0 ≤ Kφ0) (hCgal : 0 < C_gal)
    (hL10 : 10 ≤ L) (hR_hi : (R₀ : ℝ) ≤ L ^ (α + ε₁))
    (hM3k_ge : (1 / (8 : ℝ) ^ k) * L ^ ((k : ℝ) * (α + ε)) ≤ ((M / 3 : ℕ) : ℝ) ^ k)
    (hQ_pos : 0 < Q) (hR0_pos : 0 < R₀)
    (hQ_ge_half : ((M / 3 : ℕ) : ℝ) ^ k / (2 * (R₀ : ℝ)) ≤ (Q : ℝ))
    (hE2a : (8192 * C_gal * (Kφ0 + 1) + 1) / L ≤ τ / 2)
    (hE2b : 2 * Real.sqrt ((8 * KW0 ^ 2 * (8192 * C_gal) * (Kφ0 + 1) ^ 2 + 1) / L) ≤ τ / 2) :
    Kφ0 * (C_gal * L ^ 2 * ((R₀ : ℝ) / (Q : ℝ)) +
      2 * Real.sqrt (8 * KW0 ^ 2 * (R₀ : ℝ) ^ (1 / 4 : ℝ)) *
        Real.sqrt (C_gal * L ^ 2 * ((R₀ : ℝ) / (Q : ℝ)))) ≤ τ := by
  have hLpos : 0 < L := by linarith only [hL10]
  have h8k : (8 : ℝ) ^ k ≤ 4096 := by rcases hk with rfl | rfl <;> norm_num
  have hRQ_bound : (R₀ : ℝ) / (Q : ℝ) ≤ 8192 * L ^ ((2 - (k : ℝ)) * α + 2 * ε₁ - (k : ℝ) * ε) := by
    have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
    have hRposR : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast hR0_pos
    have hM3k_pos : (0 : ℝ) < ((M / 3 : ℕ) : ℝ) ^ k :=
      lt_of_lt_of_le (by positivity) hM3k_ge
    have h1 : (R₀ : ℝ) / (Q : ℝ) ≤ 2 * (R₀ : ℝ) ^ 2 / ((M / 3 : ℕ) : ℝ) ^ k := by
      rw [div_le_div_iff₀ hQposR hM3k_pos]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (R₀ : ℝ))).mp hQ_ge_half
      nlinarith only [this]
    have h2 : (R₀ : ℝ) ^ 2 ≤ L ^ (2 * (α + ε₁)) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg R₀) hR_hi 2
      rw [← Real.rpow_natCast (L ^ (α + ε₁)) 2, ← Real.rpow_mul hLpos.le] at hsq
      simpa only [Nat.cast_ofNat, mul_comm (α + ε₁) (2 : ℝ)] using hsq
    have h3 : 2 * (R₀ : ℝ) ^ 2 / ((M / 3 : ℕ) : ℝ) ^ k ≤
        2 * (8 : ℝ) ^ k * L ^ ((2 - (k : ℝ)) * α + 2 * ε₁ - (k : ℝ) * ε) := by
      calc 2 * (R₀ : ℝ) ^ 2 / ((M / 3 : ℕ) : ℝ) ^ k
          ≤ 2 * L ^ (2 * (α + ε₁)) / ((1 / (8 : ℝ) ^ k) * L ^ ((k : ℝ) * (α + ε))) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2 (by norm_num))
              (by positivity) hM3k_ge
        _ = 2 * (8 : ℝ) ^ k * (L ^ (2 * (α + ε₁)) / L ^ ((k : ℝ) * (α + ε))) := by
            have h8p : (8 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [h8p]
        _ = 2 * (8 : ℝ) ^ k * L ^ ((2 - (k : ℝ)) * α + 2 * ε₁ - (k : ℝ) * ε) := by
            rw [← Real.rpow_sub hLpos]; congr 2; ring
    exact h1.trans (h3.trans (mul_le_mul_of_nonneg_right (by linarith only [h8k]) (by positivity)))
  set EA : ℝ := C_gal * L ^ 2 * ((R₀ : ℝ) / (Q : ℝ))
  set EB : ℝ := 8 * KW0 ^ 2 * (R₀ : ℝ) ^ (1 / 4 : ℝ)
  have hEA_le : Kφ0 * EA ≤ (8192 * C_gal * (Kφ0 + 1) + 1) / L := by
    have hexp : (2 : ℝ) + ((2 - (k : ℝ)) * α + 2 * ε₁ - (k : ℝ) * ε) ≤ -1 := by
      rcases hk with rfl | rfl
      · have hα4 : α = 4 := by simpa using hα
        push_cast; linarith only [hα4, hε₁, hε]
      · have hα8 : α = 8 := by simpa using hα
        push_cast; linarith only [hα8, hε₁, hε]
    have hEA_1 : EA ≤ 8192 * C_gal / L := by
      calc EA ≤ C_gal * L ^ 2 * (8192 * L ^ ((2 - (k : ℝ)) * α + 2 * ε₁ - (k : ℝ) * ε)) :=
            mul_le_mul_of_nonneg_left hRQ_bound (by positivity)
        _ = 8192 * C_gal * (L ^ (2 : ℝ) * L ^ ((2 - (k : ℝ)) * α + 2 * ε₁ - (k : ℝ) * ε)) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ = 8192 * C_gal * L ^ ((2 : ℝ) + ((2 - (k : ℝ)) * α + 2 * ε₁ - (k : ℝ) * ε)) := by
            rw [← Real.rpow_add hLpos]
        _ ≤ 8192 * C_gal * L ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL10]) hexp) (by positivity)
        _ = 8192 * C_gal / L := by rw [Real.rpow_neg_one, div_eq_mul_inv]
    calc Kφ0 * EA ≤ Kφ0 * (8192 * C_gal / L) := mul_le_mul_of_nonneg_left hEA_1 hKφ0
      _ = (8192 * C_gal * Kφ0) / L := by ring
      _ ≤ (8192 * C_gal * (Kφ0 + 1) + 1) / L := by
          apply div_le_div_of_nonneg_right _ hLpos.le
          nlinarith only [hCgal, hKφ0]
  have hEBEA_le : Kφ0 ^ 2 * (EB * EA) ≤ (8 * KW0 ^ 2 * (8192 * C_gal) * (Kφ0 + 1) ^ 2 + 1) / L := by
    have hR14 : (R₀ : ℝ) ^ (1 / 4 : ℝ) ≤ L ^ ((α + ε₁) / 4) := by
      calc (R₀ : ℝ) ^ (1 / 4 : ℝ) ≤ (L ^ (α + ε₁)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg R₀) hR_hi (by norm_num)
        _ = L ^ ((α + ε₁) / 4) := by rw [← Real.rpow_mul hLpos.le]; congr 1; ring
    have hexp : (α + ε₁) / 4 + 2 + ((2 - (k : ℝ)) * α + 2 * ε₁ - (k : ℝ) * ε) ≤ -1 := by
      rcases hk with rfl | rfl
      · have hα4 : α = 4 := by simpa using hα
        push_cast; linarith only [hα4, hε₁, hε]
      · have hα8 : α = 8 := by simpa using hα
        push_cast; linarith only [hα8, hε₁, hε]
    have h1 : EB * EA ≤ 8 * KW0 ^ 2 * (8192 * C_gal) / L := by
      calc EB * EA
          ≤ (8 * KW0 ^ 2 * L ^ ((α + ε₁) / 4)) *
              (C_gal * L ^ 2 * (8192 * L ^ ((2 - (k : ℝ)) * α + 2 * ε₁ - (k : ℝ) * ε))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hR14 (by positivity))
              (mul_le_mul_of_nonneg_left hRQ_bound (by positivity)) (by positivity) (by positivity)
        _ = 8 * KW0 ^ 2 * (8192 * C_gal) *
              (L ^ ((α + ε₁) / 4) * L ^ (2 : ℝ) * L ^ ((2 - (k : ℝ)) * α + 2 * ε₁ - (k : ℝ) * ε)) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ = 8 * KW0 ^ 2 * (8192 * C_gal) *
              L ^ ((α + ε₁) / 4 + 2 + ((2 - (k : ℝ)) * α + 2 * ε₁ - (k : ℝ) * ε)) := by
            rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
        _ ≤ 8 * KW0 ^ 2 * (8192 * C_gal) * L ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL10]) hexp) (by positivity)
        _ = 8 * KW0 ^ 2 * (8192 * C_gal) / L := by rw [Real.rpow_neg_one, div_eq_mul_inv]
    calc Kφ0 ^ 2 * (EB * EA) ≤ Kφ0 ^ 2 * (8 * KW0 ^ 2 * (8192 * C_gal) / L) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (8 * KW0 ^ 2 * (8192 * C_gal) * Kφ0 ^ 2) / L := by ring
      _ ≤ (8 * KW0 ^ 2 * (8192 * C_gal) * (Kφ0 + 1) ^ 2 + 1) / L := by
          apply div_le_div_of_nonneg_right _ hLpos.le
          have hsq : Kφ0 ^ 2 ≤ (Kφ0 + 1) ^ 2 := pow_le_pow_left₀ hKφ0 (by linarith) 2
          nlinarith only [hsq, show (0 : ℝ) ≤ 8 * KW0 ^ 2 * (8192 * C_gal) by positivity]
  have hrt : Kφ0 * (Real.sqrt EB * Real.sqrt EA) ≤
      Real.sqrt ((8 * KW0 ^ 2 * (8192 * C_gal) * (Kφ0 + 1) ^ 2 + 1) / L) := by
    calc Kφ0 * (Real.sqrt EB * Real.sqrt EA)
        = Real.sqrt (Kφ0 ^ 2) * Real.sqrt (EB * EA) := by
          rw [Real.sqrt_sq hKφ0, ← Real.sqrt_mul (by positivity : 0 ≤ EB)]
      _ = Real.sqrt (Kφ0 ^ 2 * (EB * EA)) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ ≤ Real.sqrt ((8 * KW0 ^ 2 * (8192 * C_gal) * (Kφ0 + 1) ^ 2 + 1) / L) :=
          Real.sqrt_le_sqrt hEBEA_le
  calc Kφ0 * (EA + 2 * Real.sqrt EB * Real.sqrt EA)
      = Kφ0 * EA + 2 * (Kφ0 * (Real.sqrt EB * Real.sqrt EA)) := by ring
    _ ≤ (8192 * C_gal * (Kφ0 + 1) + 1) / L +
          2 * Real.sqrt ((8 * KW0 ^ 2 * (8192 * C_gal) * (Kφ0 + 1) ^ 2 + 1) / L) := by
        exact add_le_add hEA_le (mul_le_mul_of_nonneg_left hrt (by norm_num))
    _ ≤ τ / 2 + τ / 2 := add_le_add hE2a hE2b
    _ = τ := by ring

lemma singular_tail_four_terms_bound {R₀ y z : ℕ} {L C_s τ_s B_rankin : ℝ}
    (hCs : 0 < C_s) (hτs : 0 < τ_s) (hB_pos : 0 < B_rankin) (hB_log : Real.log (9 / τ_s) ≤ B_rankin)
    (hL10 : 10 ≤ L) (hLL4 : 4 ≤ Real.log L) (hLLL1 : 1 ≤ Real.log (Real.log L))
    (hz4 : 4 ≤ z) (hL_le_sqrtR : L ≤ (Nat.sqrt R₀ : ℝ))
    (hy_lo : (1 / 2 : ℝ) * L ^ (3 / 2 : ℝ) ≤ (y : ℝ))
    (hz_lo : (1 / 2 : ℝ) * (Real.log L) ^ 20 ≤ (z : ℝ))
    (hz_hi : (z : ℝ) ≤ (Real.log L) ^ 20)
    (hE5a : 16 * C_s / Real.sqrt L ≤ τ_s)
    (hE5b : 72 * C_s / Real.sqrt L ≤ τ_s)
    (hE5c : 18 * Real.sqrt (320 * C_s / (Real.log L) ^ 20) ≤ τ_s)
    (hE5d : (Real.log (Real.log L) + (7 + B_rankin / 12)) ^ 2 * 240 ≤ Real.log L) :
    16 * C_s / Real.sqrt (Nat.sqrt R₀ : ℝ) +
      36 * C_s * L / (y : ℝ) +
      18 * Real.sqrt (160 * C_s / (z : ℝ)) +
      9 * Real.exp (2 * Real.exp 1 * (2 * Real.log (Real.log (z : ℝ)) + 6) -
        Real.log (Nat.sqrt R₀ : ℝ) / Real.log (z : ℝ)) ≤ 4 * τ_s := by
  set LL : ℝ := Real.log L
  set LLL : ℝ := Real.log LL
  have hLpos : 0 < L := by linarith only [hL10]
  have hLLpos : 0 < LL := by linarith only [hLL4]
  have hLLLpos : 0 < LLL := by linarith only [hLLL1]
  have hT1 : 16 * C_s / Real.sqrt (Nat.sqrt R₀ : ℝ) ≤ τ_s :=
    (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hLpos)
      (Real.sqrt_le_sqrt hL_le_sqrtR)).trans hE5a
  have hT2 : 36 * C_s * L / (y : ℝ) ≤ τ_s := by
    have hL32 : L ^ (3 / 2 : ℝ) = L * Real.sqrt L := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hLpos.le (by norm_num)]; norm_num
    calc 36 * C_s * L / (y : ℝ)
        ≤ 36 * C_s * L / ((1 / 2 : ℝ) * (L * Real.sqrt L)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (hL32 ▸ hy_lo)
      _ = 72 * C_s / Real.sqrt L := by
          have hrt_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hLpos).ne'
          field_simp [hLpos.ne', hrt_ne]; ring
      _ ≤ τ_s := hE5b
  have hT3 : 18 * Real.sqrt (160 * C_s / (z : ℝ)) ≤ τ_s := by
    have h1 : 160 * C_s / (z : ℝ) ≤ 320 * C_s / LL ^ 20 := by
      calc 160 * C_s / (z : ℝ) ≤ 160 * C_s / ((1 / 2 : ℝ) * LL ^ 20) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hz_lo
        _ = 320 * C_s / LL ^ 20 := by field_simp [show LL ^ 20 ≠ 0 by positivity]; ring
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (by norm_num)).trans hE5c
  have hT4 : 9 * Real.exp (2 * Real.exp 1 * (2 * Real.log (Real.log (z : ℝ)) + 6) -
      Real.log (Nat.sqrt R₀ : ℝ) / Real.log (z : ℝ)) ≤ τ_s := by
    have hz_gt1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 1 < z)
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos hz_gt1
    have hlogz_le : Real.log (z : ℝ) ≤ 20 * LLL := by
      calc Real.log (z : ℝ) ≤ Real.log (LL ^ 20) := Real.log_le_log (by positivity) hz_hi
        _ = 20 * LLL := by rw [Real.log_pow]; push_cast; rfl
    have hloglogz_le : Real.log (Real.log (z : ℝ)) ≤ 4 + LLL := by
      have h20 : Real.log 20 ≤ 4 := by
        have hexp4 : (20 : ℝ) ≤ Real.exp 4 := by
          have he25 : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h4 : (2.5 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he25 4
          rw [← Real.exp_nat_mul] at h4
          norm_num at h4; linarith only [h4]
        calc Real.log 20 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) hexp4
          _ = 4 := Real.log_exp 4
      have hlogLLL : Real.log LLL ≤ LLL := by linarith [Real.log_le_sub_one_of_pos hLLLpos]
      calc Real.log (Real.log (z : ℝ))
          ≤ Real.log (20 * LLL) := Real.log_le_log hlogz_pos hlogz_le
        _ = Real.log 20 + Real.log LLL := Real.log_mul (by norm_num) hLLLpos.ne'
        _ ≤ 4 + LLL := add_le_add h20 hlogLLL
    have hlogSR_ge : LL ≤ Real.log (Nat.sqrt R₀ : ℝ) := Real.log_le_log hLpos hL_le_sqrtR
    have hratio_ge : LL / (20 * LLL) ≤ Real.log (Nat.sqrt R₀ : ℝ) / Real.log (z : ℝ) := by
      calc LL / (20 * LLL) ≤ LL / Real.log (z : ℝ) :=
            div_le_div_of_nonneg_left hLLpos.le hlogz_pos hlogz_le
        _ ≤ Real.log (Nat.sqrt R₀ : ℝ) / Real.log (z : ℝ) :=
            div_le_div_of_nonneg_right hlogSR_ge hlogz_pos.le
    have he_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hpos_part : 2 * Real.exp 1 * (2 * Real.log (Real.log (z : ℝ)) + 6) ≤ 12 * LLL + 84 := by
      have h1 : 2 * Real.log (Real.log (z : ℝ)) + 6 ≤ 2 * LLL + 14 := by linarith only [hloglogz_le]
      have h2 : 0 ≤ 2 * Real.log (Real.log (z : ℝ)) + 6 := by
        have : 0 ≤ Real.log (Real.log (z : ℝ)) := by
          apply Real.log_nonneg
          have h4 : Real.exp 1 ≤ (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
          have hz4R : (4 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz4
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log (z : ℝ) := Real.log_le_log (Real.exp_pos 1) (h4.trans hz4R)
        linarith
      nlinarith only [he_le3, h1, h2]
    have hB_bound : 12 * LLL + 84 + B_rankin ≤ LL / (20 * LLL) := by
      rw [le_div_iff₀ (by positivity : 0 < 20 * LLL)]
      have h1 : (12 * LLL + 84 + B_rankin) * (20 * LLL) =
          240 * LLL * (LLL + (7 + B_rankin / 12)) := by ring
      have h2 : 240 * LLL * (LLL + (7 + B_rankin / 12)) ≤
          (LLL + (7 + B_rankin / 12)) ^ 2 * 240 := by
        nlinarith only [hLLLpos, hB_pos]
      linarith only [h1, h2, hE5d]
    have hexp_le : 2 * Real.exp 1 * (2 * Real.log (Real.log (z : ℝ)) + 6) -
        Real.log (Nat.sqrt R₀ : ℝ) / Real.log (z : ℝ) ≤ -B_rankin := by
      linarith only [hpos_part, hratio_ge, hB_bound]
    have h9exp : 9 * Real.exp (-B_rankin) ≤ τ_s := by
      have h2 : Real.exp (-B_rankin) ≤ τ_s / 9 := by
        calc Real.exp (-B_rankin)
            ≤ Real.exp (-Real.log (9 / τ_s)) := Real.exp_le_exp.mpr (neg_le_neg hB_log)
          _ = (Real.exp (Real.log (9 / τ_s)))⁻¹ := Real.exp_neg _
          _ = τ_s / 9 := by rw [Real.exp_log (by positivity : (0 : ℝ) < 9 / τ_s), inv_div]
      calc 9 * Real.exp (-B_rankin) ≤ 9 * (τ_s / 9) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = τ_s := by ring
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)).trans h9exp
  linarith only [hT1, hT2, hT3, hT4]

lemma beta_tail_asymptotic_bound {W φ : ℝ → ℝ} {KW2 Kφ0 α ε ε₁ τ : ℝ}
    (hKW2 : 0 ≤ KW2) (hKφ0 : 0 ≤ Kφ0)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hW2nd : ∀ x h : ℝ, |W (x + 2 * h) - 2 * W (x + h) + W x| ≤ KW2 * h ^ 2)
    (hφbdd : ∀ x, |φ x| ≤ Kφ0)
    (hε : 0 < ε) (hε₁ : ε₁ ≤ ε / 2)
    {k N M R₀ Q : ℕ} (hk : k = 3 ∨ k = 4)
    (hN20 : 20 ≤ N) (hM16 : 16 ≤ M) (hR16 : 16 ≤ R₀)
    (h2RQ : 2 * R₀ < Q) (hRQ_le_M3k : R₀ * Q ≤ (M / 3) ^ k) (h10Mk_N : 10 * M ^ k < N)
    (hL10 : 10 ≤ Real.log (N : ℝ))
    (hR_hi : (R₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ (α + ε₁))
    (hM4_le_L : (M : ℝ) ^ 4 ≤ (Real.log (N : ℝ)) ^ (4 * (α + ε)))
    (hE3_asymp : (Kφ0 * KW2 ^ 2 + 1) * (Real.log (N : ℝ)) ^ (13 * (α + ε)) ≤ τ * (N : ℝ)) :
    ‖(∑ q ∈ Finset.Icc 1 R₀,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          intervalIntegral (fun β : ℝ =>
            M_arc_fn W N q β ^ 2 * F_phi φ M k ((a : ℝ) / (q : ℝ) + β) *
              e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
            (-arcRad Q q) (arcRad Q q) volume) -
      ((∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
          I_W_fn W N (N - 2 * m ^ k) * S_trunc R₀ (N - 2 * m ^ k) : ℝ) : ℂ)‖ ≤
    τ * (M : ℝ) * (N : ℝ) := by
  have hLpos : 0 < Real.log (N : ℝ) := by linarith only [hL10]
  have hk_le4 : k ≤ 4 := by rcases hk with rfl | rfl <;> omega
  have hbt := major_arc_main_sub_trunc_bound hKW2 hWsupp hW2nd hKφ0 hφbdd
    (N := N) (M := M) (k := k) (R₀ := R₀) (Q := Q)
    hN20 (by omega : 2 * M ^ k < N) (by omega : 1 ≤ R₀) h2RQ
  have hR_le : (R₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ (α + ε) :=
    hR_hi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL10]) (by linarith only [hε₁, hε]))
  have hRQ_le : (R₀ : ℝ) * (Q : ℝ) ≤ (Real.log (N : ℝ)) ^ (4 * (α + ε)) := by
    have h1 : R₀ * Q ≤ M ^ 4 := hRQ_le_M3k.trans
      ((Nat.pow_le_pow_left (Nat.div_le_self M 3) k).trans (Nat.pow_le_pow_right (by omega) hk_le4))
    exact (by exact_mod_cast h1 : (R₀ : ℝ) * (Q : ℝ) ≤ (M : ℝ) ^ 4).trans hM4_le_L
  have hprod_le : (R₀ : ℝ) * ((R₀ : ℝ) * (Q : ℝ)) ^ 3 ≤ (Real.log (N : ℝ)) ^ (13 * (α + ε)) := by
    have h3 : ((R₀ : ℝ) * (Q : ℝ)) ^ 3 ≤ (Real.log (N : ℝ)) ^ (12 * (α + ε)) := by
      have h1 := pow_le_pow_left₀ (by positivity) hRQ_le 3
      rw [← Real.rpow_natCast ((Real.log (N : ℝ)) ^ (4 * (α + ε))) 3, ← Real.rpow_mul hLpos.le] at h1
      refine h1.trans_eq ?_; congr 1; push_cast; ring
    calc (R₀ : ℝ) * ((R₀ : ℝ) * (Q : ℝ)) ^ 3
        ≤ (Real.log (N : ℝ)) ^ (α + ε) * (Real.log (N : ℝ)) ^ (12 * (α + ε)) :=
          mul_le_mul hR_le h3 (by positivity) (by positivity)
      _ = (Real.log (N : ℝ)) ^ (13 * (α + ε)) := by rw [← Real.rpow_add hLpos]; congr 1; ring
  have hden_ge : (1 : ℝ) ≤ 384 * (N : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    nlinarith only [this]
  refine hbt.trans ?_
  calc Kφ0 * (M : ℝ) * (R₀ : ℝ) * (KW2 ^ 2 * ((R₀ : ℝ) * (Q : ℝ)) ^ 3 / (384 * (N : ℝ) ^ 2))
      = (M : ℝ) * ((Kφ0 * KW2 ^ 2 * ((R₀ : ℝ) * ((R₀ : ℝ) * (Q : ℝ)) ^ 3)) / (384 * (N : ℝ) ^ 2)) := by ring
    _ ≤ (M : ℝ) * (Kφ0 * KW2 ^ 2 * ((R₀ : ℝ) * ((R₀ : ℝ) * (Q : ℝ)) ^ 3)) :=
        mul_le_mul_of_nonneg_left (div_le_self (by positivity) hden_ge) (by positivity)
    _ ≤ (M : ℝ) * ((Kφ0 * KW2 ^ 2 + 1) * (Real.log (N : ℝ)) ^ (13 * (α + ε))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only []) hprod_le (by positivity) (by positivity)) (by positivity)
    _ ≤ (M : ℝ) * (τ * (N : ℝ)) := mul_le_mul_of_nonneg_left hE3_asymp (by positivity)
    _ = τ * (M : ℝ) * (N : ℝ) := by ring

lemma riemann_sum_asymptotic_bound {W φ : ℝ → ℝ} {KW0 KW1 Kφ0 C_s α ε τ : ℝ}
    (hKW0 : 0 ≤ KW0) (hKW1 : 0 ≤ KW1) (hKφ0 : 0 ≤ Kφ0)
    (hWcont : Continuous W)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hWbdd : ∀ x, |W x| ≤ KW0) (hWlip : ∀ x y, |W x - W y| ≤ KW1 * |x - y|)
    (hφbdd : ∀ x, |φ x| ≤ Kφ0)
    (hε : 0 < ε) (hα_nn : 0 ≤ α)
    {k N M R₀ : ℕ} (hk : k = 3 ∨ k = 4)
    (hN1 : 1 ≤ N) (hM1 : 1 ≤ M) (h10Mk_N : 10 * M ^ k < N)
    (hL10 : 10 ≤ Real.log (N : ℝ))
    (hM4_le_L : (M : ℝ) ^ 4 ≤ (Real.log (N : ℝ)) ^ (4 * (α + ε)))
    (hE4_asymp : (72 * Kφ0 * KW0 * KW1 * C_s + 1) * (Real.log (N : ℝ)) ^ (4 * (α + ε)) ≤ τ * (N : ℝ))
    (hsing_L1 : ∑ m ∈ Finset.Icc 1 M, CentralSelberg.singular (N - 2 * m ^ k) ≤ C_s * (M : ℝ)) :
    |(∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        I_W_fn W N (N - 2 * m ^ k) * S_trunc R₀ (N - 2 * m ^ k)) -
      (c_W_fn W * (N : ℝ) *
        ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_trunc R₀ (N - 2 * m ^ k))| ≤
    τ * (M : ℝ) * (N : ℝ) := by
  have hk_le4 : k ≤ 4 := by rcases hk with rfl | rfl <;> omega
  have hdiff : (∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        I_W_fn W N (N - 2 * m ^ k) * S_trunc R₀ (N - 2 * m ^ k)) -
      (c_W_fn W * (N : ℝ) *
        ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_trunc R₀ (N - 2 * m ^ k)) =
      ∑ m ∈ Finset.Icc 1 M,
        φ ((m : ℝ) / (M : ℝ)) * (I_W_fn W N (N - 2 * m ^ k) - c_W_fn W * (N : ℝ)) *
          S_trunc R₀ (N - 2 * m ^ k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hdiff]
  have hMk1 : (((M ^ k : ℕ) : ℝ) + 1) ≤ 2 * (Real.log (N : ℝ)) ^ (4 * (α + ε)) := by
    have h1 : (M ^ k : ℕ) ≤ M ^ 4 := Nat.pow_le_pow_right hM1 hk_le4
    have h2 : ((M ^ k : ℕ) : ℝ) ≤ (M : ℝ) ^ 4 := by exact_mod_cast h1
    have h4 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (4 * (α + ε)) :=
      Real.one_le_rpow (by linarith only [hL10]) (by positivity)
    linarith only [h2, hM4_le_L, h4]
  calc |∑ m ∈ Finset.Icc 1 M, _|
      ≤ ∑ m ∈ Finset.Icc 1 M, |φ ((m : ℝ) / (M : ℝ)) * (I_W_fn W N (N - 2 * m ^ k) - c_W_fn W * (N : ℝ)) *
          S_trunc R₀ (N - 2 * m ^ k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 M,
          (Kφ0 * (2 * KW0 * KW1 * (((M ^ k : ℕ) : ℝ) + 1)) * (18 * CentralSelberg.singular (N - 2 * m ^ k))) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
        have h2mk_lt : 2 * m ^ k < N := by
          have := Nat.pow_le_pow_left hmM k; omega
        rw [abs_mul, abs_mul]
        exact mul_le_mul
          (mul_le_mul (hφbdd _) (I_W_sub_cW_mul_N_le hKW0 hKW1 hWcont hWsupp hWbdd hWlip
            hN1 h10Mk_N hm) (abs_nonneg _) hKφ0)
          (abs_S_trunc_le_singular R₀ (N - 2 * m ^ k) (by omega)) (abs_nonneg _) (by positivity)
    _ = 36 * Kφ0 * KW0 * KW1 * (((M ^ k : ℕ) : ℝ) + 1) *
          ∑ m ∈ Finset.Icc 1 M, CentralSelberg.singular (N - 2 * m ^ k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ 36 * Kφ0 * KW0 * KW1 * (2 * (Real.log (N : ℝ)) ^ (4 * (α + ε))) * (C_s * (M : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMk1 (by positivity)) hsing_L1
          (Finset.sum_nonneg fun _ _ => le_trans zero_le_one (CentralSelberg.singular_one_le _))
          (by positivity)
    _ = (M : ℝ) * (72 * Kφ0 * KW0 * KW1 * C_s * (Real.log (N : ℝ)) ^ (4 * (α + ε))) := by ring
    _ ≤ (M : ℝ) * ((72 * Kφ0 * KW0 * KW1 * C_s + 1) * (Real.log (N : ℝ)) ^ (4 * (α + ε))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only []) (by positivity)) (by positivity)
    _ ≤ (M : ℝ) * (τ * (N : ℝ)) := mul_le_mul_of_nonneg_left hE4_asymp (by positivity)
    _ = τ * (M : ℝ) * (N : ℝ) := by ring

lemma major_arc_sum_split (W φ : ℝ → ℝ) (N M k R₀ Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 R₀,
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        intervalIntegral (fun β : ℝ =>
          P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 *
            F_phi φ M k ((a : ℝ) / (q : ℝ) + β) *
            e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
          (-arcRad Q q) (arcRad Q q) volume) =
    (∑ q ∈ Finset.Icc 1 R₀,
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        intervalIntegral (fun β : ℝ =>
          (P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - M_arc_fn W N q β ^ 2) *
            F_phi φ M k ((a : ℝ) / (q : ℝ) + β) *
            e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
          (-arcRad Q q) (arcRad Q q) volume) +
    (∑ q ∈ Finset.Icc 1 R₀,
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        intervalIntegral (fun β : ℝ =>
          M_arc_fn W N q β ^ 2 *
            F_phi φ M k ((a : ℝ) / (q : ℝ) + β) *
            e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
          (-arcRad Q q) (arcRad Q q) volume) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hPcont : Continuous (fun β : ℝ => P_sum W N ((a : ℝ) / (q : ℝ) + β)) :=
    (P_sum_continuous W N).comp (continuous_const.add continuous_id)
  have hMcont : Continuous (M_arc_fn W N q) := M_arc_continuous W N q
  have hFphicont : Continuous (fun β : ℝ => F_phi φ M k ((a : ℝ) / (q : ℝ) + β)) :=
    (F_phi_continuous φ M k).comp (continuous_const.add continuous_id)
  have hecont : Continuous (fun β : ℝ => e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))) :=
    continuous_e.comp (continuous_const.mul (continuous_const.add continuous_id))
  have hcont1 : Continuous (fun β : ℝ =>
      (P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - M_arc_fn W N q β ^ 2) *
        F_phi φ M k ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))) := by
    have h := (((hPcont.pow 2).sub (hMcont.pow 2)).mul hFphicont).mul hecont
    have heq : ((((fun β : ℝ => P_sum W N ((a : ℝ) / (q : ℝ) + β)) ^ 2 - M_arc_fn W N q ^ 2) *
        (fun β : ℝ => F_phi φ M k ((a : ℝ) / (q : ℝ) + β))) *
        (fun β : ℝ => e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))) =
        fun β : ℝ => (P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - M_arc_fn W N q β ^ 2) *
          F_phi φ M k ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)) := by
      ext β; simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
    rwa [heq] at h
  have hcont2 : Continuous (fun β : ℝ =>
      M_arc_fn W N q β ^ 2 *
        F_phi φ M k ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))) := by
    have h := ((hMcont.pow 2).mul hFphicont).mul hecont
    have heq : ((M_arc_fn W N q ^ 2 *
        (fun β : ℝ => F_phi φ M k ((a : ℝ) / (q : ℝ) + β))) *
        (fun β : ℝ => e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))) =
        fun β : ℝ => M_arc_fn W N q β ^ 2 *
          F_phi φ M k ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)) := by
      ext β; simp only [Pi.mul_apply, Pi.pow_apply]
    rwa [heq] at h
  have hadd := intervalIntegral.integral_add
    (a := -arcRad Q q) (b := arcRad Q q) (μ := volume)
    (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)
  rw [← hadd]
  refine intervalIntegral.integral_congr fun β _ => by ring

lemma singular_tail_asymptotic_bound
    {W φ : ℝ → ℝ} {Kφ0 C_s τ τ_s B_rankin : ℝ}
    (hKφ0 : 0 ≤ Kφ0) (hφbdd : ∀ x, |φ x| ≤ Kφ0)
    (hcW_pos : 0 < c_W_fn W) (hCs : 0 < C_s)
    (hτs_def : τ_s = τ / (4 * (c_W_fn W * Kφ0 + 1))) (hτs_pos : 0 < τ_s)
    (hB_pos : 0 < B_rankin) (hB_log : Real.log (9 / τ_s) ≤ B_rankin)
    {k N M R₀ y z : ℕ} (hk : k = 3 ∨ k = 4)
    (hN2 : 2 ≤ N) (hEven : Even N) (h2Mk_N : 2 * M ^ k < N)
    (hR16 : 16 ≤ R₀) (hz4 : 4 ≤ z) (hzy : z ≤ y) (hy2M : y ^ 2 ≤ M)
    (hL10 : 10 ≤ Real.log (N : ℝ)) (hLL4 : 4 ≤ Real.log (Real.log (N : ℝ)))
    (hLLL1 : 1 ≤ Real.log (Real.log (Real.log (N : ℝ))))
    (hL_le_sqrtR : Real.log (N : ℝ) ≤ (Nat.sqrt R₀ : ℝ))
    (hy_lo : (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) ≤ (y : ℝ))
    (hz_lo : (1 / 2 : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 20 ≤ (z : ℝ))
    (hz_hi : (z : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 20)
    (hE5a : 16 * C_s / Real.sqrt (Real.log (N : ℝ)) ≤ τ_s)
    (hE5b : 72 * C_s / Real.sqrt (Real.log (N : ℝ)) ≤ τ_s)
    (hE5c : 18 * Real.sqrt (320 * C_s / (Real.log (Real.log (N : ℝ))) ^ 20) ≤ τ_s)
    (hE5d : (Real.log (Real.log (Real.log (N : ℝ))) + (7 + B_rankin / 12)) ^ 2 * 240 ≤
      Real.log (Real.log (N : ℝ)))
    (hsing_L2 : ∑ m ∈ Finset.Icc 1 M, (CentralSelberg.singular (N - 2 * m ^ k)) ^ 2 ≤ C_s * (M : ℝ)) :
    |c_W_fn W * (N : ℝ) * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_trunc R₀ (N - 2 * m ^ k) -
      c_W_fn W * (N : ℝ) * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ k)| ≤
    τ * (M : ℝ) * (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have htail := singular_series_tail_sum_bound hKφ0 hCs hφbdd hk hN2 hEven h2Mk_N hR16 hz4 hzy hy2M hsing_L2
  have h4t := singular_tail_four_terms_bound hCs hτs_pos hB_pos hB_log
    hL10 hLL4 hLLL1 hz4 hL_le_sqrtR hy_lo hz_lo hz_hi hE5a hE5b hE5c hE5d
  have hsum_4τ :
      c_W_fn W * Kφ0 *
        (16 * C_s / Real.sqrt (Nat.sqrt R₀ : ℝ) +
          36 * C_s * Real.log (N : ℝ) / (y : ℝ) +
          18 * Real.sqrt (160 * C_s / (z : ℝ)) +
          9 * Real.exp (2 * Real.exp 1 * (2 * Real.log (Real.log (z : ℝ)) + 6) -
            Real.log (Nat.sqrt R₀ : ℝ) / Real.log (z : ℝ))) ≤ τ := by
    calc _ ≤ c_W_fn W * Kφ0 * (4 * τ_s) := mul_le_mul_of_nonneg_left h4t (by positivity)
      _ ≤ (c_W_fn W * Kφ0 + 1) * (4 * τ_s) :=
        mul_le_mul_of_nonneg_right (by linarith only []) (by positivity)
      _ = τ := by rw [hτs_def]; field_simp [show (c_W_fn W * Kφ0 + 1 : ℝ) ≠ 0 by positivity]
  rw [← mul_sub, abs_mul, abs_of_pos (mul_pos hcW_pos hNpos)]
  calc c_W_fn W * (N : ℝ) *
        |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_trunc R₀ (N - 2 * m ^ k) -
          ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ k)|
      ≤ c_W_fn W * (N : ℝ) * (Kφ0 * (M : ℝ) * _) := mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (M : ℝ) * (N : ℝ) * (c_W_fn W * Kφ0 * _) := by ring
    _ ≤ (M : ℝ) * (N : ℝ) * τ := mul_le_mul_of_nonneg_left hsum_4τ (by positivity)
    _ = τ * (M : ℝ) * (N : ℝ) := by ring

lemma combine_five_errors
    {MinInt ReplErr MainArc : ℂ}
    {LHS_real TruncReal MidReal RHS_real τ η c_denom M_r N_r : ℝ}
    (hη : 0 < η) (hτ_def : τ = (η / 5) * c_denom)
    (hL_C : ((LHS_real : ℝ) : ℂ) = ReplErr + MainArc + MinInt)
    (hErr1 : ‖MinInt‖ ≤ τ * M_r * N_r)
    (hErr2 : ‖ReplErr‖ ≤ τ * M_r * N_r)
    (hErr3 : ‖MainArc - ((TruncReal : ℝ) : ℂ)‖ ≤ τ * M_r * N_r)
    (hErr4 : |TruncReal - MidReal| ≤ τ * M_r * N_r)
    (hErr5 : |MidReal - RHS_real| ≤ τ * M_r * N_r)
    (hden : c_denom * M_r * N_r ≤ RHS_real) :
    |LHS_real - RHS_real| ≤ η * RHS_real := by
  have hC_eq : ((LHS_real - TruncReal : ℝ) : ℂ) =
      MinInt + ReplErr + (MainArc - ((TruncReal : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sub, hL_C]; ring
  have hLHS_Trunc : |LHS_real - TruncReal| ≤ 3 * (τ * M_r * N_r) := by
    have hnorm : |LHS_real - TruncReal| = ‖((LHS_real - TruncReal : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, hC_eq]
    have h1 := norm_add_le (MinInt + ReplErr) (MainArc - ((TruncReal : ℝ) : ℂ))
    have h2 := norm_add_le MinInt ReplErr
    linarith only [h1, h2, hErr1, hErr2, hErr3]
  have htot : |LHS_real - RHS_real| ≤ 5 * (τ * M_r * N_r) := by
    have hsplit : LHS_real - RHS_real =
        (LHS_real - TruncReal) + (TruncReal - MidReal) + (MidReal - RHS_real) := by ring
    rw [hsplit]
    have h1 := abs_add_le ((LHS_real - TruncReal) + (TruncReal - MidReal)) (MidReal - RHS_real)
    have h2 := abs_add_le (LHS_real - TruncReal) (TruncReal - MidReal)
    linarith only [h1, h2, hLHS_Trunc, hErr4, hErr5]
  have h5τ : 5 * (τ * M_r * N_r) = η * (c_denom * M_r * N_r) := by
    rw [hτ_def]; ring
  rw [h5τ] at htot
  exact htot.trans (mul_le_mul_of_nonneg_left hden hη.le)

lemma circle_method_assemble
    {W φ : ℝ → ℝ} {KW0 KW1 KW2 Kφ0 c_denom C_s C_gal C_min β_min γ_min α ε ε₁ τ τ_s B_rankin η : ℝ}
    (hKW0 : 0 ≤ KW0) (hKW1 : 0 ≤ KW1) (hKW2 : 0 ≤ KW2) (hKφ0 : 0 ≤ Kφ0)
    (hWcont : Continuous W)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hWbdd : ∀ x, |W x| ≤ KW0) (hWlip : ∀ x y, |W x - W y| ≤ KW1 * |x - y|)
    (hW2nd : ∀ x h : ℝ, |W (x + 2 * h) - 2 * W (x + h) + W x| ≤ KW2 * h ^ 2)
    (hφbdd : ∀ x, |φ x| ≤ Kφ0)
    (hcW_pos : 0 < c_W_fn W)
    (hCs : 0 < C_s) (hCgal : 0 < C_gal) (hε : 0 < ε) (hε₁ : ε₁ ≤ ε / 2)
    (hη : 0 < η) (hτ_def : τ = (η / 5) * c_denom)
    (hτs_def : τ_s = τ / (4 * (c_W_fn W * Kφ0 + 1))) (hτs_pos : 0 < τ_s)
    (hB_pos : 0 < B_rankin) (hB_log : Real.log (9 / τ_s) ≤ B_rankin)
    {k N M R₀ Q y z : ℕ} (hk : k = 3 ∨ k = 4) (hα : α = if k = 3 then 4 else 8)
    (hN100 : 100 ≤ N) (hEven : Even N) (hM16 : 16 ≤ M) (hR16 : 16 ≤ R₀)
    (hz4 : 4 ≤ z) (hzy : z ≤ y) (hy2M : y ^ 2 ≤ M)
    (h2RQ : 2 * R₀ < Q) (hRQ_le_M3k : R₀ * Q ≤ (M / 3) ^ k)
    (h10Mk_N : 10 * M ^ k < N)
    (hL10 : 10 ≤ Real.log (N : ℝ)) (hLL4 : 4 ≤ Real.log (Real.log (N : ℝ)))
    (hLLL1 : 1 ≤ Real.log (Real.log (Real.log (N : ℝ))))
    (_hM_hi : (M : ℝ) ≤ (Real.log (N : ℝ)) ^ (α + ε))
    (hR_hi : (R₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ (α + ε₁))
    (hM3k_ge : (1 / (8 : ℝ) ^ k) * (Real.log (N : ℝ)) ^ ((k : ℝ) * (α + ε)) ≤ ((M / 3 : ℕ) : ℝ) ^ k)
    (hQ_ge_half : ((M / 3 : ℕ) : ℝ) ^ k / (2 * (R₀ : ℝ)) ≤ (Q : ℝ))
    (hM4_le_L : (M : ℝ) ^ 4 ≤ (Real.log (N : ℝ)) ^ (4 * (α + ε)))
    (hL_le_sqrtR : Real.log (N : ℝ) ≤ (Nat.sqrt R₀ : ℝ))
    (hy_lo : (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) ≤ (y : ℝ))
    (hz_lo : (1 / 2 : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 20 ≤ (z : ℝ))
    (hz_hi : (z : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 20)
    (hE1_asymp : C_min * (Real.log (Real.log (N : ℝ)) + 2) ^ γ_min ≤ τ * (Real.log (N : ℝ)) ^ β_min)
    (hE2a_asymp : (8192 * C_gal * (Kφ0 + 1) + 1) / Real.log (N : ℝ) ≤ τ / 2)
    (hE2b_asymp : 2 * Real.sqrt ((8 * KW0 ^ 2 * (8192 * C_gal) * (Kφ0 + 1) ^ 2 + 1) / Real.log (N : ℝ)) ≤ τ / 2)
    (hE3_asymp : (Kφ0 * KW2 ^ 2 + 1) * (Real.log (N : ℝ)) ^ (13 * (α + ε)) ≤ τ * (N : ℝ))
    (hE4_asymp : (72 * Kφ0 * KW0 * KW1 * C_s + 1) * (Real.log (N : ℝ)) ^ (4 * (α + ε)) ≤ τ * (N : ℝ))
    (hE5a_asymp : 16 * C_s / Real.sqrt (Real.log (N : ℝ)) ≤ τ_s)
    (hE5b_asymp : 72 * C_s / Real.sqrt (Real.log (N : ℝ)) ≤ τ_s)
    (hE5c_asymp : 18 * Real.sqrt (320 * C_s / (Real.log (Real.log (N : ℝ))) ^ 20) ≤ τ_s)
    (hE5d_asymp : (Real.log (Real.log (Real.log (N : ℝ))) + (7 + B_rankin / 12)) ^ 2 * 240 ≤ Real.log (Real.log (N : ℝ)))
    (hsing_L2 : ∑ m ∈ Finset.Icc 1 M, (CentralSelberg.singular (N - 2 * m ^ k)) ^ 2 ≤ C_s * (M : ℝ))
    (hden : c_denom * (M : ℝ) * (N : ℝ) ≤
      c_W_fn W * (N : ℝ) * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ k))
    (hminor_pt :
      let minorSet : Set ℝ :=
        Set.Ioc (arcRad Q 1) (1 + arcRad Q 1) \ ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2
      ‖∫ α_t in minorSet, P_sum W N α_t ^ 2 * F_phi φ M k α_t * e (-(N : ℝ) * α_t)‖ ≤
        (M : ℝ) * (N : ℝ) *
          (C_min * (Real.log (Real.log (N : ℝ)) + 2) ^ γ_min / (Real.log (N : ℝ)) ^ β_min))
    (hgal_pt :
      ‖∑ q ∈ Finset.Icc 1 R₀,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          intervalIntegral (fun β : ℝ =>
            (P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - M_arc_fn W N q β ^ 2) *
              F_phi φ M k ((a : ℝ) / (q : ℝ) + β) *
              e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
            (-arcRad Q q) (arcRad Q q) volume‖ ≤
      Kφ0 * (M : ℝ) * (N : ℝ) *
        (C_gal * (Real.log (N : ℝ)) ^ 2 * ((R₀ : ℝ) / (Q : ℝ)) +
          2 * Real.sqrt (8 * KW0 ^ 2 * (R₀ : ℝ) ^ (1 / 4 : ℝ)) *
            Real.sqrt (C_gal * (Real.log (N : ℝ)) ^ 2 * ((R₀ : ℝ) / (Q : ℝ))))) :
    |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * R_W_fn W N (N - 2 * m ^ k) -
      c_W_fn W * (N : ℝ) * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ k)| ≤
    η * (c_W_fn W * (N : ℝ) * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ k)) := by
  have hLpos : 0 < Real.log (N : ℝ) := by linarith only [hL10]
  have hα_nn : 0 ≤ α := by rw [hα]; split_ifs <;> norm_num
  have hsing_L1 : ∑ m ∈ Finset.Icc 1 M, CentralSelberg.singular (N - 2 * m ^ k) ≤ C_s * (M : ℝ) := by
    calc ∑ m ∈ Finset.Icc 1 M, CentralSelberg.singular (N - 2 * m ^ k)
        ≤ ∑ m ∈ Finset.Icc 1 M, (CentralSelberg.singular (N - 2 * m ^ k)) ^ 2 :=
          Finset.sum_le_sum fun m _ => by
            have h1 := CentralSelberg.singular_one_le (N - 2 * m ^ k)
            nlinarith only [h1]
      _ ≤ C_s * (M : ℝ) := hsing_L2
  have hF_cont : Continuous (fun α_t : ℝ => P_sum W N α_t ^ 2 * F_phi φ M k α_t * e (-(N : ℝ) * α_t)) :=
    (((P_sum_continuous W N).pow 2).mul (F_phi_continuous φ M k)).mul
      (continuous_e.comp (continuous_const.mul continuous_id))
  have hF_per : Function.Periodic (fun α_t : ℝ => P_sum W N α_t ^ 2 * F_phi φ M k α_t * e (-(N : ℝ) * α_t)) 1 :=
    fun α_t => by
      dsimp only
      rw [P_sum_periodic W N α_t, F_phi_periodic φ M k α_t]
      congr 1
      have h : -(N : ℝ) * (α_t + 1) = -(N : ℝ) * α_t + ((-(N : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [h, e_add, e_int, mul_one]
  have hsplit := major_minor_integral_split (by omega : 1 ≤ R₀) h2RQ _ hF_cont hF_per
  have horth := circle_orthogonality W φ N M k (by omega)
  have hmaj_split := major_arc_sum_split W φ N M k R₀ Q
  have hL_C : ((∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * R_W_fn W N (N - 2 * m ^ k) : ℝ) : ℂ) =
      (∑ q ∈ Finset.Icc 1 R₀, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        intervalIntegral (fun β : ℝ =>
          (P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - M_arc_fn W N q β ^ 2) *
            F_phi φ M k ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
          (-arcRad Q q) (arcRad Q q) volume) +
      (∑ q ∈ Finset.Icc 1 R₀, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        intervalIntegral (fun β : ℝ =>
          M_arc_fn W N q β ^ 2 * F_phi φ M k ((a : ℝ) / (q : ℝ) + β) *
            e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
          (-arcRad Q q) (arcRad Q q) volume) +
      ∫ α_t in Set.Ioc (arcRad Q 1) (1 + arcRad Q 1) \ ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2,
        P_sum W N α_t ^ 2 * F_phi φ M k α_t * e (-(N : ℝ) * α_t) := by
    rw [← horth, hsplit, hmaj_split]
  have hErr1 : ‖∫ α_t in Set.Ioc (arcRad Q 1) (1 + arcRad Q 1) \ ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2,
      P_sum W N α_t ^ 2 * F_phi φ M k α_t * e (-(N : ℝ) * α_t)‖ ≤ τ * (M : ℝ) * (N : ℝ) := by
    have hratio : C_min * (Real.log (Real.log (N : ℝ)) + 2) ^ γ_min / (Real.log (N : ℝ)) ^ β_min ≤ τ :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hLpos β_min)).mpr hE1_asymp
    calc _ ≤ (M : ℝ) * (N : ℝ) *
          (C_min * (Real.log (Real.log (N : ℝ)) + 2) ^ γ_min / (Real.log (N : ℝ)) ^ β_min) := hminor_pt
      _ ≤ (M : ℝ) * (N : ℝ) * τ := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = τ * (M : ℝ) * (N : ℝ) := by ring
  have hErr2 : ‖∑ q ∈ Finset.Icc 1 R₀, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
      intervalIntegral (fun β : ℝ =>
        (P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - M_arc_fn W N q β ^ 2) *
          F_phi φ M k ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
        (-arcRad Q q) (arcRad Q q) volume‖ ≤ τ * (M : ℝ) * (N : ℝ) := by
    have hcomb := repl_factor_bound hk hα hε hε₁ hKW0 hKφ0 hCgal hL10 hR_hi
      hM3k_ge (by omega) (by omega) hQ_ge_half hE2a_asymp hE2b_asymp
    calc _ ≤ (M : ℝ) * (N : ℝ) * (Kφ0 * _) := hgal_pt.trans_eq (by ring)
      _ ≤ (M : ℝ) * (N : ℝ) * τ := mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = τ * (M : ℝ) * (N : ℝ) := by ring
  have hErr3 := beta_tail_asymptotic_bound (N := N) (M := M) (R₀ := R₀) (Q := Q)
    hKW2 hKφ0 hWsupp hW2nd hφbdd hε hε₁ hk (by omega) hM16 hR16
    h2RQ hRQ_le_M3k h10Mk_N hL10 hR_hi hM4_le_L hE3_asymp
  have hErr4 := riemann_sum_asymptotic_bound (N := N) (M := M) (R₀ := R₀)
    hKW0 hKW1 hKφ0 hWcont hWsupp hWbdd hWlip hφbdd hε hα_nn hk
    (by omega) (by omega) h10Mk_N hL10 hM4_le_L hE4_asymp hsing_L1
  have hErr5 := singular_tail_asymptotic_bound (N := N) (M := M) (R₀ := R₀) (y := y) (z := z)
    hKφ0 hφbdd hcW_pos hCs hτs_def hτs_pos hB_pos hB_log
    hk (by omega) hEven (by omega) hR16 hz4 hzy hy2M hL10 hLL4 hLLL1 hL_le_sqrtR hy_lo hz_lo hz_hi
    hE5a_asymp hE5b_asymp hE5c_asymp hE5d_asymp hsing_L2
  exact combine_five_errors hη hτ_def hL_C hErr1 hErr2 hErr3 hErr4 hErr5 hden

lemma main_asymptotic_grh
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (k : ℕ) (hk : k = 3 ∨ k = 4)
    (W φ : ℝ → ℝ)
    (hW : ∀ j : ℕ, ContDiff ℝ j W) (hW0 : ∀ x : ℝ, 0 ≤ W x)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (hWhalf : 0 < W (1 / 2))
    (hφ : ∀ j : ℕ, ContDiff ℝ j φ) (hφ0 : ∀ x : ℝ, 0 ≤ φ x)
    (hφsupp : Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1) (hφ34 : 0 < φ (3 / 4))
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    let α : ℝ := if k = 3 then 4 else 8
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let M : ℕ := ⌊(Real.log (N : ℝ)) ^ (α + ε)⌋₊
      |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * R_W_fn W N (N - 2 * m ^ k) -
        c_W_fn W * (N : ℝ) * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ k)| ≤
      η * (c_W_fn W * (N : ℝ) * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ k)) := by
  intro α
  have hWsupp01 : Function.support W ⊆ Set.Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [(hWsupp hx).1], by linarith [(hWsupp hx).2]⟩
  have hφsupp01 : Function.support φ ⊆ Set.Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [(hφsupp hx).1], by linarith [(hφsupp hx).2]⟩
  obtain ⟨KW0, KW1, KW2, hKW0, hKW1, hKW2, hWbdd, hWlip, hW2nd⟩ := bump_bounds hW hWsupp01
  obtain ⟨Kφ0, Kφ1, _, hKφ0, hKφ1, _, hφbdd, hφlip, _⟩ := bump_bounds hφ hφsupp01
  obtain ⟨c_denom, hc_denom, M_den, hMden, hdenom⟩ :=
    denom_lower_bound (hW 0).continuous hW0 hWhalf (hφ 0).continuous hφ0 hφ34
  obtain ⟨C_s, hCs, N_s, hNs, hsing_sq⟩ := pow_sum_singular_sq_le hk
  obtain ⟨C_gal, hCgal, N_gal, hNgal, hGal_repl⟩ :=
    major_arc_replacement_bound hGRH hW hW0 hWsupp hKW0 hWbdd hKφ0 hφbdd
  obtain ⟨C_min, hCmin, β_min, γ_min, hβ_min, hγ_min, hminor_all⟩ :=
    minor_arc_asymptotic_bound hKW0 hWbdd hKφ0 hKφ1 hφsupp hφbdd hφlip hk hε
  have hcW_pos : 0 < c_W_fn W := c_W_pos (hW 0).continuous hW0 hWhalf
  set ε₁ : ℝ := min (ε / 2) 1
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε) zero_lt_one
  have hε₁_le_half : ε₁ ≤ ε / 2 := min_le_left _ _
  have hα_ge4 : (4 : ℝ) ≤ α := by dsimp only [α]; split_ifs <;> norm_num
  have hk_le4 : k ≤ 4 := by rcases hk with rfl | rfl <;> omega
  set τ : ℝ := (η / 5) * c_denom
  have hτ_pos : 0 < τ := by positivity
  have ht_log : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_ll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht_log
  have ht_lll : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log (N : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht_ll
  set τ_s : ℝ := τ / (4 * (c_W_fn W * Kφ0 + 1))
  have hτs_pos : 0 < τ_s := by positivity
  set B_rankin : ℝ := max 1 (Real.log (9 / τ_s))
  have hB_rankin_pos : 0 < B_rankin := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C_rep : ℝ := 8192 * C_gal * (Kφ0 + 1) + 1
  set C_rep2 : ℝ := 8 * KW0 ^ 2 * (8192 * C_gal) * (Kφ0 + 1) ^ 2 + 1
  have hev_base : ∀ᶠ N : ℕ in atTop,
      (max 100 (max N_gal N_s) ≤ N) ∧
      ((10 : ℝ) ≤ Real.log (N : ℝ)) ∧
      ((4 : ℝ) ≤ Real.log (Real.log (N : ℝ))) ∧
      ((1 : ℝ) ≤ Real.log (Real.log (Real.log (N : ℝ)))) ∧
      ((2 : ℝ) * (max 16 M_den : ℝ) ≤ (Real.log (N : ℝ)) ^ (α + ε)) ∧
      ((32 : ℝ) ≤ (Real.log (N : ℝ)) ^ (α + ε₁)) ∧
      ((16 : ℝ) ≤ (Real.log (N : ℝ)) ^ (ε - ε₁)) ∧
      ((24576 : ℝ) ≤ (Real.log (N : ℝ)) ^ (4 : ℝ)) ∧
      ((Real.log (Real.log (N : ℝ))) ^ 20 ≤ (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) / 2) ∧
      ((10 : ℝ) * (Real.log (N : ℝ)) ^ (4 * (α + ε)) ≤ (N : ℝ) / 2) := by
    have h1 : ∀ᶠ N : ℕ in atTop, max 100 (max N_gal N_s) ≤ N := eventually_ge_atTop _
    have h2 : ∀ᶠ N : ℕ in atTop, (10 : ℝ) ≤ Real.log (N : ℝ) := ht_log.eventually (eventually_ge_atTop 10)
    have h3 : ∀ᶠ N : ℕ in atTop, (4 : ℝ) ≤ Real.log (Real.log (N : ℝ)) := ht_ll.eventually (eventually_ge_atTop 4)
    have h4 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ Real.log (Real.log (Real.log (N : ℝ))) :=
      ht_lll.eventually (eventually_ge_atTop 1)
    have h5 := eventually_rpow_log_ge (α + ε) (2 * (max 16 M_den : ℝ)) (by linarith)
    have h6 := eventually_rpow_log_ge (α + ε₁) 32 (by linarith)
    have h7 := eventually_rpow_log_ge (ε - ε₁) 16 (by linarith)
    have h8 := eventually_rpow_log_ge 4 24576 (by norm_num)
    have h9 : ∀ᶠ N : ℕ in atTop, (Real.log (Real.log (N : ℝ))) ^ 20 ≤ (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) / 2 := by
      filter_upwards [eventually_loglog_rpow_le_log_rpow 20 (3 / 2) 2 (by norm_num), h3] with N hle hLL4
      have hpow : (Real.log (Real.log (N : ℝ))) ^ 20 ≤ (Real.log (Real.log (N : ℝ)) + 2) ^ (20 : ℝ) := by
        rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact pow_le_pow_left₀ (by linarith) (by linarith) 20
      linarith
    have h10 : ∀ᶠ N : ℕ in atTop, (10 : ℝ) * (Real.log (N : ℝ)) ^ (4 * (α + ε)) ≤ (N : ℝ) / 2 := by
      filter_upwards [eventually_log_rpow_le_rpow (4 * (α + ε)) 1 20 (by norm_num)] with N hN
      rw [Real.rpow_one] at hN; linarith
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] with N a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  have hev_err : ∀ᶠ N : ℕ in atTop,
      (C_min * (Real.log (Real.log (N : ℝ)) + 2) ^ γ_min ≤ τ * (Real.log (N : ℝ)) ^ β_min) ∧
      (C_rep / Real.log (N : ℝ) ≤ τ / 2) ∧
      (2 * Real.sqrt (C_rep2 / Real.log (N : ℝ)) ≤ τ / 2) ∧
      ((Kφ0 * KW2 ^ 2 + 1) * (Real.log (N : ℝ)) ^ (13 * (α + ε)) ≤ τ * (N : ℝ)) ∧
      ((72 * Kφ0 * KW0 * KW1 * C_s + 1) * (Real.log (N : ℝ)) ^ (4 * (α + ε)) ≤ τ * (N : ℝ)) ∧
      (16 * C_s / Real.sqrt (Real.log (N : ℝ)) ≤ τ_s) ∧
      (72 * C_s / Real.sqrt (Real.log (N : ℝ)) ≤ τ_s) ∧
      (18 * Real.sqrt (320 * C_s / (Real.log (Real.log (N : ℝ))) ^ 20) ≤ τ_s) ∧
      ((Real.log (Real.log (Real.log (N : ℝ))) + (7 + B_rankin / 12)) ^ 2 * 240 ≤
        Real.log (Real.log (N : ℝ))) := by
    have h11 : ∀ᶠ N : ℕ in atTop, C_min * (Real.log (Real.log (N : ℝ)) + 2) ^ γ_min ≤
        τ * (Real.log (N : ℝ)) ^ β_min := by
      filter_upwards [eventually_loglog_rpow_le_log_rpow γ_min β_min (C_min / τ) hβ_min] with N hN
      have := mul_le_mul_of_nonneg_left hN hτ_pos.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hτ_pos.ne'] at this
    have h12 : ∀ᶠ N : ℕ in atTop, C_rep / Real.log (N : ℝ) ≤ τ / 2 := by
      filter_upwards [ht_log.eventually (eventually_ge_atTop (max 1 (2 * C_rep / τ)))] with N hL
      have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hL)
      rw [div_le_iff₀ hLpos]
      have := (div_le_iff₀ hτ_pos).mp (le_trans (le_max_right _ _) hL)
      linarith
    have h13 : ∀ᶠ N : ℕ in atTop, 2 * Real.sqrt (C_rep2 / Real.log (N : ℝ)) ≤ τ / 2 := by
      filter_upwards [ht_log.eventually (eventually_ge_atTop (max 1 (16 * C_rep2 / τ ^ 2)))] with N hL
      have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hL)
      have hsq : C_rep2 / Real.log (N : ℝ) ≤ (τ / 4) ^ 2 := by
        rw [div_le_iff₀ hLpos]
        have := (div_le_iff₀ (sq_pos_of_pos hτ_pos)).mp (le_trans (le_max_right _ _) hL)
        linarith
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity)] at hrt; linarith
    have h14 : ∀ᶠ N : ℕ in atTop, (Kφ0 * KW2 ^ 2 + 1) * (Real.log (N : ℝ)) ^ (13 * (α + ε)) ≤ τ * (N : ℝ) := by
      filter_upwards [eventually_log_rpow_le_rpow (13 * (α + ε)) 1 ((Kφ0 * KW2 ^ 2 + 1) / τ) (by norm_num)] with N hN
      rw [Real.rpow_one] at hN
      have := mul_le_mul_of_nonneg_left hN hτ_pos.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hτ_pos.ne'] at this
    have h15 : ∀ᶠ N : ℕ in atTop, (72 * Kφ0 * KW0 * KW1 * C_s + 1) * (Real.log (N : ℝ)) ^ (4 * (α + ε)) ≤ τ * (N : ℝ) := by
      filter_upwards [eventually_log_rpow_le_rpow (4 * (α + ε)) 1 ((72 * Kφ0 * KW0 * KW1 * C_s + 1) / τ) (by norm_num)] with N hN
      rw [Real.rpow_one] at hN
      have := mul_le_mul_of_nonneg_left hN hτ_pos.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hτ_pos.ne'] at this
    have h16 : ∀ᶠ N : ℕ in atTop, 16 * C_s / Real.sqrt (Real.log (N : ℝ)) ≤ τ_s := by
      filter_upwards [ht_log.eventually (eventually_ge_atTop (max 1 ((16 * C_s / τ_s) ^ 2)))] with N hL
      have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hL)
      have hrt : 16 * C_s / τ_s ≤ Real.sqrt (Real.log (N : ℝ)) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 16 * C_s / τ_s)]
        exact Real.sqrt_le_sqrt (le_trans (le_max_right _ _) hL)
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hLpos)]
      have := (div_le_iff₀ hτs_pos).mp hrt; linarith
    have h17 : ∀ᶠ N : ℕ in atTop, 72 * C_s / Real.sqrt (Real.log (N : ℝ)) ≤ τ_s := by
      filter_upwards [ht_log.eventually (eventually_ge_atTop (max 1 ((72 * C_s / τ_s) ^ 2)))] with N hL
      have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hL)
      have hrt : 72 * C_s / τ_s ≤ Real.sqrt (Real.log (N : ℝ)) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 72 * C_s / τ_s)]
        exact Real.sqrt_le_sqrt (le_trans (le_max_right _ _) hL)
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hLpos)]
      have := (div_le_iff₀ hτs_pos).mp hrt; linarith
    have h18 : ∀ᶠ N : ℕ in atTop, 18 * Real.sqrt (320 * C_s / (Real.log (Real.log (N : ℝ))) ^ 20) ≤ τ_s := by
      have hpow_atTop : Tendsto (fun N : ℕ => (Real.log (Real.log (N : ℝ))) ^ 20) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 20 ≠ 0)).comp ht_ll
      filter_upwards [hpow_atTop.eventually (eventually_ge_atTop (max 1 (320 * C_s / (τ_s / 18) ^ 2)))] with N hP
      have hPpos : 0 < (Real.log (Real.log (N : ℝ))) ^ 20 := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hP)
      have hsq : 320 * C_s / (Real.log (Real.log (N : ℝ))) ^ 20 ≤ (τ_s / 18) ^ 2 := by
        rw [div_le_iff₀ hPpos]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (τ_s / 18) ^ 2)).mp (le_trans (le_max_right _ _) hP)
        linarith
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity)] at hrt; linarith
    have h19 := log_log_poly_lt_log (7 + B_rankin / 12) 240 (by positivity) (by norm_num)
    filter_upwards [h11, h12, h13, h14, h15, h16, h17, h18, h19] with N a11 a12 a13 a14 a15 a16 a17 a18 a19
    exact ⟨a11, a12, a13, a14, a15, a16, a17, a18, a19⟩
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hev_base
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hev_err
  refine ⟨max N1 N2, fun N hN hEven => ?_⟩
  obtain ⟨hN_big, hL10, hLL4, hLLL1, hL_Mden, hL_R32, hL_gap, hL4_big, hLL20_y, hL4M_N⟩ :=
    hN1 N ((le_max_left N1 N2).trans hN)
  obtain ⟨hE1_asymp, hE2a_asymp, hE2b_asymp, hE3_asymp, hE4_asymp,
    hE5a_asymp, hE5b_asymp, hE5c_asymp, hE5d_asymp⟩ :=
    hN2 N ((le_max_right N1 N2).trans hN)
  set L : ℝ := Real.log (N : ℝ)
  set LL : ℝ := Real.log L
  set M : ℕ := ⌊L ^ (α + ε)⌋₊
  set R₀ : ℕ := ⌊L ^ (α + ε₁)⌋₊
  set Q : ℕ := (M / 3) ^ k / R₀
  set y : ℕ := ⌊L ^ (3 / 2 : ℝ)⌋₊
  set z : ℕ := ⌊LL ^ 20⌋₊
  have hLpos : 0 < L := by linarith only [hL10]
  have hN100 : 100 ≤ N := le_trans (le_max_left _ _) hN_big
  have hNgal_le : N_gal ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_big
  have hNs_le : N_s ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_big
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hM_ge2_real : 2 ≤ L ^ (α + ε) := by
    have : (16 : ℝ) ≤ (max 16 M_den : ℝ) := by exact_mod_cast le_max_left 16 M_den
    linarith only [hL_Mden, this]
  obtain ⟨hM_lo, hM_hi⟩ := floor_bounds_of_ge_two hM_ge2_real
  obtain ⟨hR_lo, hR_hi⟩ := floor_bounds_of_ge_two (by linarith only [hL_R32] : 2 ≤ L ^ (α + ε₁))
  have hy_ge2_real : 2 ≤ L ^ (3 / 2 : ℝ) := by
    have h1 : (2 : ℝ) ≤ L ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith only [hL10]
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL10]) (by norm_num))
  obtain ⟨hy_lo, hy_hi⟩ := floor_bounds_of_ge_two hy_ge2_real
  have hz_ge2_real : 2 ≤ LL ^ 20 := by
    have : (4 : ℝ) ^ 20 ≤ LL ^ 20 := pow_le_pow_left₀ (by norm_num) hLL4 20
    norm_num at this; linarith only [this]
  obtain ⟨hz_lo, hz_hi⟩ := floor_bounds_of_ge_two hz_ge2_real
  have hM_ge_max : max 16 M_den ≤ M := by
    have : (max 16 M_den : ℝ) ≤ (M : ℝ) := by linarith only [hL_Mden, hM_lo]
    exact_mod_cast this
  have hM16 : 16 ≤ M := (le_max_left 16 M_den).trans hM_ge_max
  have hMden_le : M_den ≤ M := (le_max_right 16 M_den).trans hM_ge_max
  have hR16 : 16 ≤ R₀ := by
    have : (16 : ℝ) ≤ (R₀ : ℝ) := by linarith only [hL_R32, hR_lo]
    exact_mod_cast this
  have hz4 : 4 ≤ z := by
    have h1 : (4 : ℝ) ^ 20 ≤ LL ^ 20 := pow_le_pow_left₀ (by norm_num) hLL4 20
    have : (4 : ℝ) ≤ (z : ℝ) := by norm_num at h1; linarith only [h1, hz_lo]
    exact_mod_cast this
  have hzy : z ≤ y := by
    have : (z : ℝ) ≤ (y : ℝ) := by linarith only [hz_hi, hLL20_y, hy_lo]
    exact_mod_cast this
  have hy2M : y ^ 2 ≤ M := by
    have h1 : (y : ℝ) ^ 2 ≤ L ^ (3 : ℝ) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg y) hy_hi 2
      rw [← Real.rpow_natCast (L ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hLpos.le] at hsq
      have h3 : (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
      rwa [h3] at hsq
    have h2 : L ^ (3 : ℝ) * 2 ≤ L ^ (α + ε) := by
      have hL1 : (2 : ℝ) ≤ L ^ ((α + ε) - 3) := by
        have h1' : (2 : ℝ) ≤ L ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith only [hL10]
        exact h1'.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL10]) (by linarith only [hα_ge4, hε]))
      calc L ^ (3 : ℝ) * 2 ≤ L ^ (3 : ℝ) * L ^ ((α + ε) - 3) :=
            mul_le_mul_of_nonneg_left hL1 (by positivity)
        _ = L ^ (3 + ((α + ε) - 3)) := (Real.rpow_add hLpos _ _).symm
        _ = L ^ (α + ε) := by ring_nf
    have hcast : ((y ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) := by push_cast; linarith only [h1, h2, hM_lo]
    exact_mod_cast hcast
  have hRM3 : R₀ ≤ M / 3 := by
    have hR_mul : (R₀ : ℝ) * 8 ≤ (M : ℝ) := by
      calc (R₀ : ℝ) * 8 ≤ L ^ (α + ε₁) * 8 := mul_le_mul_of_nonneg_right hR_hi (by norm_num)
        _ = (1 / 2 : ℝ) * (L ^ (α + ε₁) * 16) := by ring
        _ ≤ (1 / 2 : ℝ) * (L ^ (α + ε₁) * L ^ (ε - ε₁)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_gap (by positivity)) (by norm_num)
        _ = (1 / 2 : ℝ) * L ^ (α + ε) := by rw [← Real.rpow_add hLpos]; congr 2; ring
        _ ≤ (M : ℝ) := hM_lo
    have hnat : 8 * R₀ ≤ M := by
      have : ((8 * R₀ : ℕ) : ℝ) ≤ (M : ℝ) := by push_cast; linarith only [hR_mul]
      exact_mod_cast this
    omega
  have hM3_ge : (M : ℝ) / 4 ≤ ((M / 3 : ℕ) : ℝ) := by
    have hnat : M ≤ 4 * (M / 3) := by omega
    have hcast : (M : ℝ) ≤ 4 * ((M / 3 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith only [hcast]
  have hM3k_ge : (1 / (8 : ℝ) ^ k) * L ^ ((k : ℝ) * (α + ε)) ≤ ((M / 3 : ℕ) : ℝ) ^ k := by
    have h1 : (1 / 8 : ℝ) * L ^ (α + ε) ≤ ((M / 3 : ℕ) : ℝ) := by linarith only [hM_lo, hM3_ge]
    have h2 := pow_le_pow_left₀ (by positivity) h1 k
    rw [mul_pow, one_div_pow, ← Real.rpow_natCast (L ^ (α + ε)) k, ← Real.rpow_mul hLpos.le] at h2
    rwa [mul_comm (α + ε) (k : ℝ)] at h2
  have hRQ_le_M3k : R₀ * Q ≤ (M / 3) ^ k := Nat.mul_div_le ((M / 3) ^ k) R₀
  have hM3k_over_R2 : 3 * (R₀ : ℝ) ^ 2 ≤ ((M / 3 : ℕ) : ℝ) ^ k := by
    have hpow_gap : (k : ℝ) * (α + ε) - 2 * (α + ε₁) ≥ 4 := by
      rcases hk with rfl | rfl
      · have : α = 4 := by dsimp only [α]; norm_num
        push_cast; linarith only [this, hε₁_le_half, hε]
      · have : α = 8 := by dsimp only [α]; norm_num
        push_cast; linarith only [this, hε₁_le_half, hε]
    have h8k : (8 : ℝ) ^ k ≤ 4096 := by rcases hk with rfl | rfl <;> norm_num
    have hL_ge : 3 * (8 : ℝ) ^ k ≤ L ^ ((k : ℝ) * (α + ε) - 2 * (α + ε₁)) := by
      calc 3 * (8 : ℝ) ^ k ≤ 24576 := by linarith only [h8k]
        _ ≤ L ^ (4 : ℝ) := hL4_big
        _ ≤ L ^ ((k : ℝ) * (α + ε) - 2 * (α + ε₁)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hL10]) hpow_gap
    have hR2 : (R₀ : ℝ) ^ 2 ≤ L ^ (2 * (α + ε₁)) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg R₀) hR_hi 2
      rw [← Real.rpow_natCast (L ^ (α + ε₁)) 2, ← Real.rpow_mul hLpos.le] at h1
      simpa only [Nat.cast_ofNat, mul_comm (α + ε₁) (2 : ℝ)] using h1
    have h8k_pos : (0 : ℝ) < (8 : ℝ) ^ k := by positivity
    calc 3 * (R₀ : ℝ) ^ 2
        ≤ 3 * L ^ (2 * (α + ε₁)) := mul_le_mul_of_nonneg_left hR2 (by norm_num)
      _ = (1 / (8 : ℝ) ^ k) * (3 * (8 : ℝ) ^ k * L ^ (2 * (α + ε₁))) := by field_simp [h8k_pos.ne']
      _ ≤ (1 / (8 : ℝ) ^ k) * (L ^ ((k : ℝ) * (α + ε) - 2 * (α + ε₁)) * L ^ (2 * (α + ε₁))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL_ge (by positivity)) (by positivity)
      _ = (1 / (8 : ℝ) ^ k) * L ^ ((k : ℝ) * (α + ε)) := by
          rw [← Real.rpow_add hLpos]; congr 2; ring
      _ ≤ ((M / 3 : ℕ) : ℝ) ^ k := hM3k_ge
  have h2RQ : 2 * R₀ < Q := by
    have hnat : 3 * R₀ ^ 2 ≤ (M / 3) ^ k := by exact_mod_cast hM3k_over_R2
    have hmul : (2 * R₀ + 1) * R₀ ≤ (M / 3) ^ k := by nlinarith only [hnat, hR16]
    exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by omega : 0 < R₀)).mpr hmul)
  have hQ_ge_half : ((M / 3 : ℕ) : ℝ) ^ k / (2 * (R₀ : ℝ)) ≤ (Q : ℝ) := by
    have hmod : (M / 3) ^ k = R₀ * Q + (M / 3) ^ k % R₀ := (Nat.div_add_mod ((M / 3) ^ k) R₀).symm
    have hrem : (M / 3) ^ k % R₀ < R₀ := Nat.mod_lt _ (by omega)
    have hnat : (M / 3) ^ k ≤ 2 * R₀ * Q := by
      have h1 : R₀ ≤ R₀ * Q := by nlinarith only [h2RQ, hR16]
      have h2 : 2 * R₀ * Q = R₀ * Q + R₀ * Q := by ring
      omega
    have hcast : ((M / 3 : ℕ) : ℝ) ^ k ≤ 2 * (R₀ : ℝ) * (Q : ℝ) := by exact_mod_cast hnat
    rw [div_le_iff₀ (by positivity)]
    linarith only [hcast]
  have hM4_le_L : (M : ℝ) ^ 4 ≤ L ^ (4 * (α + ε)) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_hi 4
    rw [← Real.rpow_natCast (L ^ (α + ε)) 4, ← Real.rpow_mul hLpos.le] at h1
    simpa only [Nat.cast_ofNat, mul_comm (α + ε) (4 : ℝ)] using h1
  have h10M4_N : 10 * M ^ 4 < N := by
    have hcast : (10 : ℝ) * (M : ℝ) ^ 4 < (N : ℝ) := by linarith only [hM4_le_L, hL4M_N, hNpos]
    exact_mod_cast hcast
  have h10Mk_N : 10 * M ^ k < N := by
    have hpow : M ^ k ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) hk_le4
    omega
  have hR4N : R₀ ^ 4 ≤ N := by
    have hRM : R₀ ≤ M := by omega
    have h1 : R₀ ^ 4 ≤ M ^ 4 := Nat.pow_le_pow_left hRM 4
    omega
  have hRQN : R₀ * Q ≤ N := by
    have h1 : (M / 3) ^ k ≤ M ^ k := Nat.pow_le_pow_left (Nat.div_le_self M 3) k
    omega
  have hL2M : L ^ 2 ≤ (M : ℝ) := by
    have h1 : 2 * L ^ 2 ≤ L ^ (α + ε) := by
      have h2 : (2 : ℝ) ≤ L ^ ((α + ε) - 2) := by
        have h1' : (2 : ℝ) ≤ L ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith only [hL10]
        exact h1'.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL10]) (by linarith only [hα_ge4, hε]))
      calc 2 * L ^ 2 = L ^ (2 : ℝ) * 2 := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ ≤ L ^ (2 : ℝ) * L ^ ((α + ε) - 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = L ^ (α + ε) := by rw [← Real.rpow_add hLpos]; congr 1; ring
    linarith only [h1, hM_lo]
  have hL_le_sqrtR : L ≤ (Nat.sqrt R₀ : ℝ) := by
    have hceil_lt : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one hLpos.le
    have hsq_le : (⌈L⌉₊ : ℝ) ^ 2 ≤ (R₀ : ℝ) := by
      have hL2_ge : 100 ≤ L ^ 2 := by nlinarith only [hL10]
      have hL4_sq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
      have hL2 : (L + 1) ^ 2 ≤ (1 / 2 : ℝ) * L ^ 4 := by nlinarith only [hL10, hL2_ge, hL4_sq]
      have hL4_le : L ^ (4 : ℝ) ≤ L ^ (α + ε₁) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hL10]) (by linarith only [hα_ge4, hε₁_pos])
      have hL4_eq : L ^ (4 : ℝ) = L ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hL4_eq] at hL4_le
      have hsq : (⌈L⌉₊ : ℝ) ^ 2 ≤ (L + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hceil_lt.le 2
      linarith only [hsq, hL2, hL4_le, hR_lo]
    have hnat : ⌈L⌉₊ * ⌈L⌉₊ ≤ R₀ := by
      have : ((⌈L⌉₊ * ⌈L⌉₊ : ℕ) : ℝ) ≤ (R₀ : ℝ) := by push_cast; rw [← sq]; exact hsq_le
      exact_mod_cast this
    have hle : ⌈L⌉₊ ≤ Nat.sqrt R₀ := Nat.le_sqrt.mpr hnat
    exact (Nat.le_ceil L).trans (by exact_mod_cast hle)
  exact circle_method_assemble hKW0 hKW1 hKW2 hKφ0 (hW 0).continuous hWsupp hWbdd hWlip hW2nd
    hφbdd hcW_pos hCs hCgal hε hε₁_le_half hη rfl rfl hτs_pos hB_rankin_pos (le_max_right _ _)
    hk rfl hN100 hEven hM16 hR16 hz4 hzy hy2M h2RQ hRQ_le_M3k h10Mk_N
    hL10 hLL4 hLLL1 hM_hi hR_hi hM3k_ge hQ_ge_half hM4_le_L hL_le_sqrtR hy_lo hz_lo hz_hi
    hE1_asymp hE2a_asymp hE2b_asymp hE3_asymp hE4_asymp hE5a_asymp hE5b_asymp hE5c_asymp hE5d_asymp
    (hsing_sq N M hNs_le hEven hL2M h10M4_N)
    (hdenom N M k hMden_le)
    (hminor_all N M R₀ Q (by omega) (by omega) (by omega) hRM3 h2RQ hRQ_le_M3k
      hM_hi hR_lo hL10 (by linarith only [hLL4]))
    (hGal_repl N M k R₀ Q hNgal_le (by omega) hR4N h2RQ hRQN)

end

end Conjectures.Goldbach.SingleNCubicQuarticAsymptoticGrhAux

theorem Conjectures.Goldbach.SingleNCubicQuarticAsymptoticGrh : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ k : ℕ, (k = 3 ∨ k = 4) → ∀ W φ : ℝ → ℝ, (∀ j : ℕ, ContDiff ℝ j W) → (∀ x : ℝ, 0 ≤ W x) → Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5) → 0 < W (1 / 2) → (∀ j : ℕ, ContDiff ℝ j φ) → (∀ x : ℝ, 0 ≤ φ x) → Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1 → 0 < φ (3 / 4) → ∀ ε η : ℝ, 0 < ε → 0 < η → let α : ℝ := if k = 3 then 4 else 8; ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → let M : ℕ := ⌊(Real.log (N : ℝ)) ^ (α + ε)⌋₊; let θw : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let R_W : ℕ → ℝ := fun v => Finset.sum (Finset.range (v + 1)) (fun p => (W ((p : ℝ) / (N : ℝ)) * θw p) * (W (((v - p : ℕ) : ℝ) / (N : ℝ)) * θw (v - p))); let c_W : ℝ := intervalIntegral (fun u : ℝ => W u * W (1 - u)) 0 1 MeasureTheory.volume; let C₂ : ℝ := tprod (fun p : ℕ => if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1); let S_gold : ℕ → ℝ := fun v => 2 * C₂ * Finset.prod (v.primeFactors.filter (fun p => 2 < p)) (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)); |Finset.sum (Finset.Icc 1 M) (fun m => φ ((m : ℝ) / (M : ℝ)) * R_W (N - 2 * m ^ k)) - c_W * (N : ℝ) * Finset.sum (Finset.Icc 1 M) (fun m => φ ((m : ℝ) / (M : ℝ)) * S_gold (N - 2 * m ^ k))| ≤ η * (c_W * (N : ℝ) * Finset.sum (Finset.Icc 1 M) (fun m => φ ((m : ℝ) / (M : ℝ)) * S_gold (N - 2 * m ^ k)))) := by
  intro hGRH k hk W φ hW hW0 hWsupp hWhalf hφ hφ0 hφsupp hφ34 ε η hε hη
  exact Conjectures.Goldbach.SingleNCubicQuarticAsymptoticGrhAux.main_asymptotic_grh
    hGRH k hk W φ hW hW0 hWsupp hWhalf hφ hφ0 hφsupp hφ34 ε η hε hη
