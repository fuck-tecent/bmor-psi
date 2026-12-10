import Mathlib
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Wrap.PerronS
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Assemble

/-!
General Type II bilinear bound for fixed nonzero shift `N` (even or odd) and arbitrary 1-bounded
cofactor weight `c : ℕ → ℝ` with L² density bound `ς` on `[x^(1/2), ∞)`, using `Cor62SigmaSharpStmt`.
-/

noncomputable section

open scoped BigOperators
open Finset Complex

namespace KcOmegaShiftEven

open KcShiftTII KcShiftTII.HA KcShiftTII.F KcShiftP71 KcShiftP71.T2 KcShiftSharp KcShiftSharp.Wrap

/-- Normalized shift function `F` for arbitrary real cofactor weight `c : ℕ → ℝ`. -/
def FcShift (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (c : ℕ → ℝ) (u0 v0 : ℝ) (n : ℕ) : ℝ :=
  (1 / Vmass71 k lam) *
    ∑ a ∈ Aset71 k lam,
      if 0 < (n : ℤ) - N ∧ a ∣ ((n : ℤ) - N).toNat ∧ u0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ v0
      then c (((n : ℤ) - N).toNat / a) else 0

/-- Unnormalized shift function `V * FcShift`. -/
def FcShiftRaw (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (c : ℕ → ℝ) (u0 v0 : ℝ) (n : ℕ) : ℝ :=
  ∑ a ∈ Aset71 k lam,
    if 0 < (n : ℤ) - N ∧ a ∣ ((n : ℤ) - N).toNat ∧ u0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ v0
    then c (((n : ℤ) - N).toNat / a) else 0

lemma FcShift_zero_of_lt {x u0 v0 : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {c : ℕ → ℝ}
    (hv : v0 ≤ x) {n : ℕ} (hn : x < (n : ℝ)) :
    FcShift N k lam c u0 v0 n = 0 := by
  unfold FcShift
  rw [Finset.sum_eq_zero, mul_zero]
  intro a _
  rw [if_neg]
  rintro ⟨_, _, _, h⟩
  linarith

lemma FcShift_zero_of_small {x u0 v0 : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {c : ℕ → ℝ}
    (hu : 4 * x ^ (3 / 4 : ℝ) ≤ u0) {n : ℕ} (hn : (n : ℝ) < 4 * x ^ (3 / 4 : ℝ)) :
    FcShift N k lam c u0 v0 n = 0 := by
  unfold FcShift
  rw [Finset.sum_eq_zero, mul_zero]
  intro a _
  rw [if_neg]
  rintro ⟨_, _, h, _⟩
  linarith

lemma FcShift_cplx {x u0 v0 : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {c : ℕ → ℝ}
    (hAset : KcShiftTII.Aset x N k lam = Aset71 k lam)
    (hV : KcShiftTII.Vmass x N k lam = Vmass71 k lam) (n : ℕ) :
    ((FcShift N k lam c u0 v0 n : ℝ) : ℂ) = (1 / (KcShiftTII.Vmass x N k lam : ℂ)) *
      ∑ a' ∈ (KcShiftTII.Aset x N k lam).filter (fun a' => 0 < (n : ℤ) - N ∧
          a' ∣ ((n : ℤ) - N).toNat ∧ u0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ v0),
        ((c (((n : ℤ) - N).toNat / a') : ℝ) : ℂ) := by
  classical
  unfold FcShift
  rw [hV, hAset, Finset.sum_filter]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

lemma block_eq_c {x u0 v0 : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {c : ℕ → ℝ}
    (hN : N ≠ 0) (hx0 : 0 ≤ x) (hv : v0 ≤ x)
    (hAset : KcShiftTII.Aset x N k lam = Aset71 k lam)
    (hV : KcShiftTII.Vmass x N k lam = Vmass71 k lam)
    {z Vc L C : ℝ} (hz : (N.natAbs : ℝ) < z) (M₂ a b : ℕ) :
    (∑ m ∈ Finset.Ioc a b, (if m = 1 ∨ z < (m.minFac : ℝ)
        then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
      ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
        betaR x N z Vc L C M₂ n * (1 / (KcShiftTII.Vmass x N k lam : ℂ)) *
          ∑ a' ∈ (KcShiftTII.Aset x N k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
              a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧ u0 ≤ ((m * n : ℕ) : ℝ) ∧
              ((m * n : ℕ) : ℝ) ≤ v0),
            ((c ((((m * n : ℕ) : ℤ) - N).toNat / a') : ℝ) : ℂ)) =
      ((L ^ (C - 1) * ∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
        nuz z d * cV Vc r * Rz z r * FcShift N k lam c u0 v0 (d * r) : ℝ) : ℂ) := by
  classical
  have key : ∀ m ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc M₂ (2 * M₂),
      (if Nat.Coprime n N.natAbs then betaR x N z Vc L C M₂ n *
        (1 / (KcShiftTII.Vmass x N k lam : ℂ)) *
          ∑ a' ∈ (KcShiftTII.Aset x N k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
              a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧ u0 ≤ ((m * n : ℕ) : ℝ) ∧
              ((m * n : ℕ) : ℝ) ≤ v0),
            ((c ((((m * n : ℕ) : ℤ) - N).toNat / a') : ℝ) : ℂ) else 0) =
      ((L ^ (C - 1) * (cV Vc n * Rz z n * FcShift N k lam c u0 v0 (m * n)) : ℝ) : ℂ) := by
    intro m hm n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    by_cases hr : (n = 1 ∨ z < (n.minFac : ℝ)) ∧ n ≤ Nat.floor x
    · have hcop := rough_coprime hN hz hr.1
      rw [if_pos hcop]
      have hb : betaR x N z Vc L C M₂ n = ((L ^ (C - 1) * cV Vc n : ℝ) : ℂ) := by
        unfold betaR; rw [if_pos ⟨hn1, hn2, hcop, hr.1, hr.2⟩]
      have hRz : Rz z n = 1 := by unfold Rz; rw [if_pos hr.1]
      rw [hb, hRz, mul_assoc, ← FcShift_cplx hAset hV (m * n)]
      push_cast; ring
    · have hb : betaR x N z Vc L C M₂ n = 0 := by
        unfold betaR; rw [if_neg]; intro h; exact hr ⟨h.2.2.2.1, h.2.2.2.2⟩
      have hR0 : cV Vc n * Rz z n * FcShift N k lam c u0 v0 (m * n) = 0 := by
        by_cases hro : n = 1 ∨ z < (n.minFac : ℝ)
        · have hgt : Nat.floor x < n := by
            by_contra h; exact hr ⟨hro, by omega⟩
          have hxn : x < (n : ℝ) := (Nat.floor_lt hx0).mp hgt
          have hmn : (n : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
            push_cast; have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
            nlinarith
          rw [FcShift_zero_of_lt hv (lt_of_lt_of_le hxn hmn), mul_zero]
        · have : Rz z n = 0 := by unfold Rz; rw [if_neg hro]
          rw [this, mul_zero, zero_mul]
      rw [hR0, mul_zero, Complex.ofReal_zero, hb]
      split_ifs <;> simp
  have hRHS : ((L ^ (C - 1) * ∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
        nuz z d * cV Vc r * Rz z r * FcShift N k lam c u0 v0 (d * r) : ℝ) : ℂ) =
      ∑ m ∈ Finset.Ioc a b, ((nuz z m : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        ((L ^ (C - 1) * (cV Vc n * Rz z n * FcShift N k lam c u0 v0 (m * n)) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hRHS]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hν : (if m = 1 ∨ z < (m.minFac : ℝ)
      then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) = ((nuz z m : ℝ) : ℂ) := by
    unfold nuz Rz
    split_ifs <;> simp
  rw [hν, Finset.sum_filter]
  congr 1
  exact Finset.sum_congr rfl fun n hn => key m hm n hn

lemma T3_scale (X : ℕ) (z U V s : ℝ) (F : ℕ → ℝ) :
    T3 X z U V (fun n => s * F n) = s * T3 X z U V F := by
  unfold T3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

set_option maxHeartbeats 4000000 in
/-- General Type II bound for `FcShiftRaw` (unnormalized by `Vmass71`) for any fixed `N ≠ 0`,
    any sharp parameters `(θ₂, ζ, ι, ϱ, C, E, ζ', k)`, and any 1-bounded real weight `c` with
    L²-density bound `ς`. -/
theorem typeII_weight_bound (θ₂ ζ ι ϱ C E ζ' : ℝ) (k : ℕ)
    (hH : Hyp71S θ₂ ζ ι ϱ C E k)
    (hζ' : max (1 / 2) (max θ₂ ζ) < ζ') (hζ'1 : ζ' < 1) (hF' : 0 < E + 4 * C - 2 * ζ')
    (N : ℤ) (hN : N ≠ 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      let L := Real.log x
      ∀ lam : ℕ → ℝ, Fam71 x k lam (B071S θ₂ ζ ι ϱ C E k) θ₂ →
      ∀ u0 v0 : ℝ, 4 * x ^ (3 / 4 : ℝ) ≤ u0 → u0 ≤ v0 → v0 ≤ x →
      ∀ c : ℕ → ℝ, (∀ w, |c w| ≤ 1) →
      ∀ ς : ℝ, 0 ≤ ς →
      (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), (c q) ^ 2 ≤ ς ^ 2 * Q) →
        |T3 (Nat.floor x) (Real.exp (L ^ ζ')) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ))
          (FcShiftRaw N k lam c u0 v0)| ≤
          C₀ * Vmass71 k lam * Scl71 k lam * x * L ^ (2 - C - E / 2) * (ς + 1 / L) * Real.log L := by
  classical
  have hC62 : Cor62SigmaSharpStmt :=
    perronSigmaS (thm23hSigmaS_assemble squareSigma prop33hS prop34hS)
  obtain ⟨hθ, hθ2, hθζ, hζ1, hι, hϱ1, hϱ2, hC, hE, hF, hk, h2F, hFϱ⟩ := hH
  have h12 : 1 / 2 < ζ' := lt_of_le_of_lt (le_max_left _ _) hζ'
  have hθζ' : θ₂ < ζ' := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hζ'
  have hζζ' : ζ < ζ' := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hζ'
  have hP : ParamHypS θ₂ ζ' ι ϱ (1 / 11) C E ζ' k :=
    ⟨hθ, hθ2, hθζ', hζ'1, h12, hι, hϱ1, hϱ2, by norm_num, by norm_num, hC, hE, Or.inr rfl,
      by unfold Fpar; linarith, hk, by unfold Fpar; linarith, by unfold Fpar; linarith⟩
  have hB0 := (paramHypS_facts hP).2.2.2.2.2.2.2.2.2.2
  obtain ⟨C₀, hC₀, x₀, _, hmain⟩ := hC62 θ₂ ζ' ι ϱ (1 / 11) C E ζ' k hP N hN
  have hBlk : ∀ x : ℝ, x₀ ≤ x → ∀ lam : ℕ → ℝ,
      Family x k lam (B0parS (1 / 11) C E ζ' ζ' ι ϱ k) θ₂ →
      ∀ M₁ M₂ : ℕ, x ^ (1 / 11 : ℝ) ≤ (M₁ : ℝ) → x ^ (1 / 11 : ℝ) ≤ (M₂ : ℝ) →
      x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ x →
      ∀ u v : ℕ → ℝ, (∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x) →
      ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
      (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
        (ζ' = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ') < (n.minFac : ℝ))) → β n = 0) →
      ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) → ∀ ς : ℝ, 0 ≤ ς →
      (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
      ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), (if m = 1 ∨ Real.exp (Real.log x ^ ζ') < (m.minFac : ℝ)
          then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
          β n * (1 / (KcShiftTII.Vmass x N k lam : ℂ)) *
            ∑ a' ∈ (AsetI x N k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
                a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧ u a' ≤ ((m * n : ℕ) : ℝ) ∧
                ((m * n : ℕ) : ℝ) ≤ v a'),
              c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖ ≤
        C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) *
          (ς + 1 / Real.log x) * Real.log (Real.log x) := by
    intro x hx lam hFl M₁ M₂ h1 h2 h3 h4 u v huv β hβ hβs c hc ς hς hcς
    have key := hmain x hx lam hFl M₁ M₂ ⟨h1, h2, h3, h4, le_rfl, le_rfl, le_rfl, le_rfl⟩
      M₁ (2 * M₁) le_rfl le_rfl u v huv β hβ hβs c hc ς hς hcς
    simpa only [AsetI_eq] using key
  obtain ⟨x₁, hx₁, hx₁'⟩ := x_large (ζ := ζ') N hθ (by linarith) hθζ' hk
  refine ⟨6 * C₀, by positivity,
    max (max x₀ x₁) (max (Real.exp 110) (Real.exp (((N.natAbs : ℝ) + 1) ^ 2))),
    le_trans hx₁ (le_trans (le_max_right _ _) (le_max_left _ _)), fun x hx => ?_⟩
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxx110 : Real.exp 110 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxx₃ : Real.exp (((N.natAbs : ℝ) + 1) ^ 2) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hxpos, hL20, _, _, hLk⟩ := hx₁' x hxx₁
  have hL110 : 110 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; exact hxx110
  intro L lam hFam u0 v0 hu0 huv hv0 c hc ς hς hcς
  have hLdef : L = Real.log x := rfl
  have hL1 : 1 < L := by linarith
  have hLpos : 0 < L := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1.le
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp L; rw [hLdef, Real.exp_log hxpos] at this; linarith
  have hLN2 : ((N.natAbs : ℝ) + 1) ^ 2 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hxpos]; exact hxx₃
  have hFl : Family x k lam (B0parS (1 / 11) C E ζ' ζ' ι ϱ k) θ₂ :=
    ⟨le_trans (mul_le_mul_of_nonneg_right (B0S_le hζζ'.le) hlogL0) hFam.1, hFam.2.1, hFam.2.2⟩
  have hBp : 0 < B0parS (1 / 11) C E ζ' ζ' ι ϱ k := by linarith
  have hθ0 : 0 ≤ L ^ θ₂ := by positivity
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlamk : lam k ≤ L ^ θ₂ := hFam.2.1
  have h5 : Real.exp (2 * lam k) ≤ 5 * x := by
    have : 2 * lam k ≤ L := by
      have := le_mul_of_one_le_left hθ0 hkR; linarith
    calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.mpr this
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hsuml : ∑ i ∈ Finset.Icc 1 k, lam i ≤ (k : ℝ) * L ^ θ₂ := by
    calc ∑ i ∈ Finset.Icc 1 k, lam i ≤ ∑ _i ∈ Finset.Icc 1 k, L ^ θ₂ :=
          Finset.sum_le_sum fun i hi => le_trans (lam_mono hFl hBp hL1 i k
            (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 le_rfl) hlamk
      _ = (k : ℝ) * L ^ θ₂ := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hsuml0 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := Finset.sum_nonneg fun i hi =>
    le_trans (lam_one_pos hFl hBp hL1).le (lam_one_le hFl hBp hL1 i (Finset.mem_Icc.mp hi).1
      (Finset.mem_Icc.mp hi).2)
  have h5' : Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ≤ 5 * x := by
    have : 2 * ∑ i ∈ Finset.Icc 1 k, lam i ≤ L := by
      have := mul_nonneg (show (0 : ℝ) ≤ k by positivity) hθ0; linarith
    calc Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ≤ Real.exp L := Real.exp_le_exp.mpr this
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hAset := Aset_eq (N := N) hFl hBp hL1 hk h5 h5'
  have hVeq := Vmass_eq (N := N) hFl hBp hL1 h5
  set S := Sbound k lam with hSdef
  have hS0 : 0 ≤ S := by
    rw [hSdef]; unfold Sbound
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have := div_nonneg hsuml0 this.le
    linarith
  have hV0 : 0 ≤ Vmass71 k lam :=
    Finset.prod_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
  -- Handle Vmass71 = 0 trivially
  by_cases hVz : Vmass71 k lam = 0
  · have hAempty : Aset71 k lam = ∅ := KcShiftP71.Aset_empty_of_V_zero k lam hVz
    have hRaw0 : FcShiftRaw N k lam c u0 v0 = fun _ => 0 := by
      funext n; unfold FcShiftRaw; rw [hAempty]; simp
    rw [hRaw0]
    have hT30 : T3 (Nat.floor x) (Real.exp (L ^ ζ')) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ)) (fun _ => 0) = 0 := by
      unfold T3; simp
    rw [hT30, abs_zero, hVz]; simp
  -- Positive Vmass71: relate FcShiftRaw = Vmass71 * FcShift
  have hRaw_eq : FcShiftRaw N k lam c u0 v0 = fun n => Vmass71 k lam * FcShift N k lam c u0 v0 n := by
    funext n; unfold FcShiftRaw FcShift
    rw [← mul_assoc, mul_one_div_cancel hVz, one_mul]
  rw [hRaw_eq, T3_scale, abs_mul, abs_of_nonneg hV0]
  have hgoal_mul : |T3 (Nat.floor x) (Real.exp (L ^ ζ')) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ))
        (FcShift N k lam c u0 v0)| ≤
      6 * C₀ * Scl71 k lam * x * L ^ (2 - C - E / 2) * (ς + 1 / L) * Real.log L →
      Vmass71 k lam * |T3 (Nat.floor x) (Real.exp (L ^ ζ')) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ))
        (FcShift N k lam c u0 v0)| ≤
      6 * C₀ * Vmass71 k lam * Scl71 k lam * x * L ^ (2 - C - E / 2) * (ς + 1 / L) * Real.log L := by
    intro h
    calc Vmass71 k lam * _ ≤ Vmass71 k lam * (6 * C₀ * Scl71 k lam * x * L ^ (2 - C - E / 2) * (ς + 1 / L) * Real.log L) :=
          mul_le_mul_of_nonneg_left h hV0
      _ = _ := by ring
  apply hgoal_mul
  set z := Real.exp (L ^ ζ') with hzdef
  have hzN : (N.natAbs : ℝ) < z := by
    have h1 : L ^ (1 / 2 : ℝ) ≤ L ^ ζ' := Real.rpow_le_rpow_of_exponent_le hL1.le h12.le
    have h2 : (N.natAbs : ℝ) + 1 ≤ L ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le hLN2
    have h3 := Real.add_one_le_exp (L ^ ζ')
    linarith
  set Vc : ℝ := x ^ (1 / 10 : ℝ) with hVc
  set M0 := Nat.floor Vc with hM0
  have h11 : 1 ≤ x ^ (1 / 11 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hM0R : x ^ (1 / 11 : ℝ) ≤ (M0 : ℝ) := by
    have e : x ^ (1 / 10 : ℝ) = x ^ (1 / 11 : ℝ) * x ^ (1 / 110 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have h110 : 2 ≤ x ^ (1 / 110 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]
      have := Real.add_one_le_exp (Real.log x * (1 / 110)); linarith [hL110]
    have hfl := Nat.sub_one_lt_floor Vc
    have : 2 * x ^ (1 / 11 : ℝ) ≤ Vc := by
      rw [hVc, e]
      have := mul_le_mul_of_nonneg_left h110 (show (0 : ℝ) ≤ x ^ (1 / 11 : ℝ) by positivity)
      linarith
    linarith
  have hM01 : 1 ≤ M0 := by
    have : (0 : ℝ) < (M0 : ℝ) := by linarith
    exact_mod_cast this
  set X := Nat.floor x with hX
  have hXI : X ≤ M0 * 2 ^ X :=
    le_trans (Nat.lt_two_pow_self).le (Nat.le_mul_of_pos_left _ (by omega))
  set F := FcShift N k lam c u0 v0 with hFdef
  have hFbig : ∀ n : ℕ, x < (n : ℝ) → F n = 0 := fun n h => FcShift_zero_of_lt hv0 h
  have hFsmall : ∀ n : ℕ, (n : ℝ) < 4 * x ^ (3 / 4 : ℝ) → F n = 0 :=
    fun n h => FcShift_zero_of_small hu0 h
  have hfil : (Finset.Icc 1 X).filter (fun d : ℕ => Vc < (d : ℝ)) = Finset.Ioc M0 X := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    rw [show Vc < (d : ℝ) ↔ M0 < d from (Nat.floor_lt (by positivity)).symm]
    omega
  have hzero : ∀ d r : ℕ, 1 ≤ d → 1 ≤ r → (X < d ∨ X < r) →
      nuz z d * cV Vc r * Rz z r * F (d * r) = 0 := by
    intro d r hd hr h
    rw [hFbig _ (prod_gt hxpos.le hX hd hr h), mul_zero]
  have hT3 : T3 X z Vc Vc F = ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
      ∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
        ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV Vc r * Rz z r * F (d * r) := by
    unfold T3
    rw [hfil]
    have hsub : Finset.Ioc M0 X ⊆ Finset.Ioc M0 (M0 * 2 ^ X) := Finset.Ioc_subset_Ioc_right hXI
    have e1 : ∑ d ∈ Finset.Ioc M0 X, ∑ r ∈ Finset.Ioc M0 X,
        nuz z d * cV Vc r * Rz z r * F (d * r) =
        ∑ d ∈ Finset.Ioc M0 (M0 * 2 ^ X), ∑ r ∈ Finset.Ioc M0 (M0 * 2 ^ X),
        nuz z d * cV Vc r * Rz z r * F (d * r) := by
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun d hd => ?_
        refine Finset.sum_subset hsub fun r hr hnr => ?_
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
        have : X < r := by
          by_contra h; exact hnr (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hr).1, by omega⟩)
        exact hzero d r hd1 hr1 (Or.inr this)
      · intro d hd hnd
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have : X < d := by
          by_contra h; exact hnd (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hd).1, by omega⟩)
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
        exact hzero d r hd1 hr1 (Or.inl this)
    rw [e1, dyadic_sum M0 _ X]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hin : ∀ d, ∑ r ∈ Finset.Ioc M0 (M0 * 2 ^ X), nuz z d * cV Vc r * Rz z r * F (d * r) =
        ∑ j ∈ Finset.range X, ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV Vc r * Rz z r * F (d * r) :=
      fun d => dyadic_sum M0 (fun r => nuz z d * cV Vc r * Rz z r * F (d * r)) X
    simp only [hin]
    exact Finset.sum_comm
  set Kc : ℝ := C₀ * S * L ^ (1 - C - E / 2) * (ς + 1 / L) * Real.log L with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hpair : ∀ i j : ℕ, |∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
        ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV Vc r * Rz z r * F (d * r)| ≤
      Kc * (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
        then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) := by
    intro i j
    set M₁ := M0 * 2 ^ i with hM₁
    set M₂ := M0 * 2 ^ j with hM₂
    have hM₁R : ((M₁ : ℕ) : ℝ) = (M0 : ℝ) * 2 ^ i := by rw [hM₁]; push_cast; ring
    have hM₂R : ((M₂ : ℕ) : ℝ) = (M0 : ℝ) * 2 ^ j := by rw [hM₂]; push_cast; ring
    rw [← hM₁R, ← hM₂R]
    have hM₁ge : (M0 : ℝ) ≤ (M₁ : ℝ) := by rw [hM₁R]; exact M_ge M0 i
    have hM₂ge : (M0 : ℝ) ≤ (M₂ : ℝ) := by rw [hM₂R]; exact M_ge M0 j
    have hbox : ∀ d ∈ Finset.Ioc M₁ (2 * M₁), ∀ r ∈ Finset.Ioc M₂ (2 * M₂),
        (M₁ : ℝ) * (M₂ : ℝ) < ((d * r : ℕ) : ℝ) ∧
          ((d * r : ℕ) : ℝ) ≤ 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := fun d hd r hr => box_bounds hd hr
    by_cases hbig : (M₁ : ℝ) * (M₂ : ℝ) ≤ x
    swap
    · rw [if_neg hbig, mul_zero]
      refine le_of_eq ?_
      rw [abs_eq_zero]
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
      rw [hFbig _ (lt_trans (not_le.mp hbig) (hbox d hd r hr).1), mul_zero]
    rw [if_pos hbig]
    by_cases hsmall : x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ)
    swap
    · refine le_trans (le_of_eq ?_) (by positivity)
      rw [abs_eq_zero]
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
      rw [hFsmall _ (by linarith [(hbox d hd r hr).2, not_le.mp hsmall]), mul_zero]
    have hx34 : 0 < x ^ (3 / 4 : ℝ) := by positivity
    have huv_all : ∀ a' : ℕ, 0 < u0 ∧ u0 ≤ v0 ∧ v0 ≤ 5 * x := fun _ => ⟨by linarith, huv, by linarith⟩
    have hβ : ∀ n, ‖betaR x N z Vc L C M₂ n‖ ≤ L ^ C := by
      intro n
      unfold betaR
      split_ifs with hn
      · rw [Complex.norm_real, Real.norm_eq_abs]
        have hn1 : 1 ≤ n := by omega
        have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.2.2.2.2) (Nat.floor_le hxpos.le)
        have hcv0 := cV_nonneg Vc n
        have hcv : cV Vc n ≤ L := le_trans (cV_le_log Vc n)
          (Real.log_le_log (by exact_mod_cast hn1) hnx)
        have hLC : 0 ≤ L ^ (C - 1) := by positivity
        rw [abs_of_nonneg (mul_nonneg hLC hcv0)]
        calc L ^ (C - 1) * cV Vc n ≤ L ^ (C - 1) * L := mul_le_mul_of_nonneg_left hcv hLC
          _ = L ^ C := by rw [Real.rpow_sub_one hLpos.ne']; field_simp
      · simp; positivity
    have hβs : ∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
        (ζ' = 0 ∨ n = 1 ∨ z < (n.minFac : ℝ))) → betaR x N z Vc L C M₂ n = 0 := by
      intro n hn
      unfold betaR
      rw [if_neg]
      intro h
      exact hn ⟨h.1, h.2.1, h.2.2.1, Or.inr h.2.2.2.1⟩
    have hc_cplx : ∀ w, ‖((c w : ℝ) : ℂ)‖ ≤ 1 := fun w => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hc w
    have hcς_cplx : ∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q →
        ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖((c q : ℝ) : ℂ)‖ ^ 2 ≤ ς ^ 2 * Q := fun Q hQ => by
      have heq : ∀ q, ‖((c q : ℝ) : ℂ)‖ ^ 2 = (c q) ^ 2 := fun q => by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [heq]
      exact hcς Q hQ
    have hb := hBlk x hxx₀ lam hFl M₁ M₂ (le_trans hM0R hM₁ge) (le_trans hM0R hM₂ge) hsmall hbig
      (fun _ => u0) (fun _ => v0) huv_all (betaR x N z Vc L C M₂) hβ hβs
      (fun w => ((c w : ℝ) : ℂ)) hc_cplx ς hς hcς_cplx
    rw [AsetI_eq, block_eq_c hN hxpos.le hv0 hAset hVeq hzN M₂ M₁ (2 * M₁), Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hLpos _)] at hb
    have hR : C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * (ς + 1 / L) * Real.log L =
        L ^ (C - 1) * (Kc * ((M₁ : ℝ) * (M₂ : ℝ))) := by
      have e : L ^ (C - 1) * L ^ (1 - C - E / 2) = L ^ (-(E / 2)) := by
        rw [← Real.rpow_add hLpos]; congr 1; ring
      rw [hKc]
      calc C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * (ς + 1 / L) * Real.log L
          = C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * (L ^ (C - 1) * L ^ (1 - C - E / 2)) * (ς + 1 / L) * Real.log L := by
              rw [e]
        _ = L ^ (C - 1) * (C₀ * S * L ^ (1 - C - E / 2) * (ς + 1 / L) * Real.log L * ((M₁ : ℝ) * (M₂ : ℝ))) := by
              ring
    rw [hR] at hb
    exact le_of_mul_le_mul_left hb (Real.rpow_pos_of_pos hLpos _)
  rw [hT3]
  have hsum := double_le (M0 : ℝ) x (by exact_mod_cast hM01) hx1 X
  calc |∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
        ∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
          ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
            nuz z d * cV Vc r * Rz z r * F (d * r)|
      ≤ ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X, Kc *
          (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
            then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
        exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => hpair i j)
    _ = Kc * ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
          (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
            then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ ≤ Kc * (2 * x * (2 * L + 1)) := mul_le_mul_of_nonneg_left hsum hKc0
    _ ≤ Kc * (6 * x * L) := by
        apply mul_le_mul_of_nonneg_left _ hKc0
        have : 2 * x * (2 * L + 1) ≤ 2 * x * (3 * L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
    _ = 6 * C₀ * Scl71 k lam * x * L ^ (2 - C - E / 2) * (ς + 1 / L) * Real.log L := by
        have e : L ^ (1 - C - E / 2) * L = L ^ (2 - C - E / 2) := by
          rw [← Real.rpow_add_one hLpos.ne']; congr 1; ring
        rw [hKc]
        have hre : C₀ * S * L ^ (1 - C - E / 2) * (ς + 1 / L) * Real.log L * (6 * x * L) =
            6 * C₀ * S * x * (L ^ (1 - C - E / 2) * L) * (ς + 1 / L) * Real.log L := by ring
        rw [hre, e, hSdef]
        unfold Sbound Scl71
        ring

end KcOmegaShiftEven
