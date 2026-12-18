import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Conjectures.TriangleLogSaving.Ir6.Scan

/- Adapted for IR6 from SI10V3 by yxydw98, goldbach-proofs
9959581cb24288677a08c394bed8693e57f2c22e.
Allow the lower frequency X/2, double the upper curvature constant,
and remove the restriction T ≤ X. -/
open TriangleLogSavingSI10V3

open Finset Filter MeasureTheory
open scoped Topology ContDiff

noncomputable section

namespace FullWindow

/-! Section 3: Non-stationary phase via arbitrary-order integration by parts -/

private noncomputable def iterIBP (φ : ℝ → ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | n + 1, f => deriv (fun y => iterIBP φ n f y / deriv φ y)

private lemma contDiff_deriv_nat {f : ℝ → ℝ} {m : ℕ}
    (hf : ContDiff ℝ (m + 1 : ℕ) f) : ContDiff ℝ m (deriv f) := by
  have h1 : ContDiff ℝ ((m : WithTop ℕ∞) + 1) f := by
    simpa only [Nat.cast_add, Nat.cast_one] using hf
  exact ((contDiff_succ_iff_deriv (n := (m : WithTop ℕ∞))).mp h1).2.2

private lemma iteratedDeriv_eq_of_eventuallyEq {f g : ℝ → ℝ} :
    ∀ (k : ℕ) {x : ℝ}, f =ᶠ[𝓝 x] g → iteratedDeriv k f x = iteratedDeriv k g x
  | 0, x, h => by simp only [iteratedDeriv_zero]; exact h.eq_of_nhds
  | k + 1, x, h => by
      obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp h
      have h_ih : iteratedDeriv k f =ᶠ[𝓝 x] iteratedDeriv k g :=
        Filter.eventually_of_mem (hU_open.mem_nhds hxU) fun y hy =>
          iteratedDeriv_eq_of_eventuallyEq k
            (Filter.eventually_of_mem (hU_open.mem_nhds hy) hU_sub)
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      exact h_ih.deriv_eq

private lemma iteratedDeriv_const_pos (c x : ℝ) :
    ∀ k : ℕ, 1 ≤ k → iteratedDeriv k (fun _ : ℝ => c) x = 0
  | 0, h => by omega
  | 1, _ => by
      rw [iteratedDeriv_one]
      exact deriv_const x c
  | k + 2, _ => by
      have hd0 : (deriv fun _ : ℝ => c) = 0 := funext fun y => deriv_const y c
      rw [iteratedDeriv_succ', hd0]
      simp

private lemma iterIBP_smoothOn (φ f : ℝ → ℝ)
    (hφ : ∀ n : ℕ, ContDiff ℝ n φ) (hf : ∀ n : ℕ, ContDiff ℝ n f) :
    let U : Set ℝ := {x : ℝ | deriv φ x ≠ 0}
    IsOpen U ∧ ∀ n m : ℕ, ContDiffOn ℝ m (iterIBP φ n f) U := by
  intro U
  have hU : IsOpen U :=
    (isOpen_compl_singleton (x := (0 : ℝ))).preimage (contDiff_deriv_nat (hφ 2)).continuous
  refine ⟨hU, fun n => ?_⟩
  induction n with
  | zero => intro m; exact (hf m).contDiffOn
  | succ n ih =>
      intro m
      have hg : ContDiffOn ℝ (m + 1 : ℕ) (iterIBP φ n f) U := ih (m + 1)
      have hφ1 : ContDiffOn ℝ (m + 1 : ℕ) (deriv φ) U :=
        (contDiff_deriv_nat (hφ (m + 2))).contDiffOn
      have hdiv : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) (fun y => iterIBP φ n f y / deriv φ y) U :=
        ContDiffOn.div (by simpa only [Nat.cast_add, Nat.cast_one] using hg)
          (by simpa only [Nat.cast_add, Nat.cast_one] using hφ1) fun y hy => hy
      exact hdiv.deriv_of_isOpen hU le_rfl

private lemma inv_deriv_iteratedDeriv_bound (A : ℕ → ℝ) (hA : ∀ r : ℕ, 0 < A r) :
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (φ : ℝ → ℝ) (y lam Δ : ℝ),
        (∀ n : ℕ, ContDiff ℝ n φ) → 0 < lam → 0 < Δ →
        lam ≤ |deriv φ y| →
        (∀ r : ℕ, 2 ≤ r → |iteratedDeriv r φ y| ≤ A r * lam / Δ ^ (r - 1)) →
        |iteratedDeriv k (fun x => (deriv φ x)⁻¹) y| ≤ C / (lam * Δ ^ k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      cases k with
      | zero =>
          refine ⟨1, one_pos, fun φ y lam Δ _ hlam hΔ hd_lo _ => ?_⟩
          rw [iteratedDeriv_zero, abs_inv, pow_zero, mul_one, ← one_div]
          exact one_div_le_one_div_of_le hlam hd_lo
      | succ m =>
          let Cj : ℕ → ℝ := fun j => if hj : j < m + 1 then Classical.choose (ih j hj) else 1
          have hCj_pos : ∀ j, 0 < Cj j := fun j => by
            dsimp only [Cj]
            split_ifs with hj
            · exact (Classical.choose_spec (ih j hj)).1
            · exact one_pos
          have hCj_bd : ∀ j (hj : j < m + 1) (φ : ℝ → ℝ) (y lam Δ : ℝ),
              (∀ n : ℕ, ContDiff ℝ n φ) → 0 < lam → 0 < Δ → lam ≤ |deriv φ y| →
              (∀ r : ℕ, 2 ≤ r → |iteratedDeriv r φ y| ≤ A r * lam / Δ ^ (r - 1)) →
              |iteratedDeriv j (fun x => (deriv φ x)⁻¹) y| ≤ Cj j / (lam * Δ ^ j) := by
            intro j hj φ y lam Δ hφ hlam hΔ hd_lo hbd
            dsimp only [Cj]; rw [dite_eq_left hj]
            exact (Classical.choose_spec (ih j hj)).2 φ y lam Δ hφ hlam hΔ hd_lo hbd
          let C : ℝ := ∑ i ∈ Finset.range (m + 1), (m + 1).choose i * Cj i * A (m + 2 - i) + 1
          have hC_pos : 0 < C := by
            have h0 : 0 ≤ ∑ i ∈ Finset.range (m + 1), (m + 1).choose i * Cj i * A (m + 2 - i) :=
              Finset.sum_nonneg fun i _ => by
                have hc1 := hCj_pos i
                have ha1 := hA (m + 2 - i)
                positivity
            linarith
          refine ⟨C, hC_pos, fun φ y lam Δ hφ hlam hΔ hd_lo hbd => ?_⟩
          have hne : deriv φ y ≠ 0 := abs_pos.mp (hlam.trans_le hd_lo)
          have hU_open : IsOpen {x : ℝ | deriv φ x ≠ 0} :=
            (isOpen_compl_singleton (x := (0 : ℝ))).preimage (contDiff_deriv_nat (hφ 2)).continuous
          have hU_nhds : {x : ℝ | deriv φ x ≠ 0} ∈ 𝓝 y := hU_open.mem_nhds hne
          have hprod_eq : (fun x => (deriv φ x)⁻¹ * deriv φ x) =ᶠ[𝓝 y] (fun _ => (1 : ℝ)) :=
            Filter.eventually_of_mem hU_nhds fun x hx => inv_mul_cancel₀ hx
          have hprod_zero : iteratedDeriv (m + 1) (fun x => (deriv φ x)⁻¹ * deriv φ x) y = 0 := by
            rw [iteratedDeriv_eq_of_eventuallyEq (m + 1) hprod_eq]
            exact iteratedDeriv_const_pos 1 y (m + 1) (by omega)
          have h_inv_cd : ContDiffAt ℝ (m + 1 : ℕ) (fun x => (deriv φ x)⁻¹) y :=
            (contDiff_deriv_nat (hφ (m + 2))).contDiffAt.inv hne
          have h_d_cd : ContDiffAt ℝ (m + 1 : ℕ) (deriv φ) y :=
            (contDiff_deriv_nat (hφ (m + 2))).contDiffAt
          have hmul := iteratedDeriv_fun_mul (n := m + 1) h_inv_cd h_d_cd
          rw [hprod_zero, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
            Nat.sub_self, iteratedDeriv_zero] at hmul
          have h_isol : iteratedDeriv (m + 1) (fun x => (deriv φ x)⁻¹) y * deriv φ y =
              -(∑ i ∈ Finset.range (m + 1),
                ↑((m + 1).choose i) * iteratedDeriv i (fun x => (deriv φ x)⁻¹) y *
                  iteratedDeriv (m + 1 - i) (deriv φ) y) := by
            linarith [hmul]
          have h_abs_eq : |deriv φ y| * |iteratedDeriv (m + 1) (fun x => (deriv φ x)⁻¹) y| =
              |∑ i ∈ Finset.range (m + 1),
                ↑((m + 1).choose i) * iteratedDeriv i (fun x => (deriv φ x)⁻¹) y *
                  iteratedDeriv (m + 1 - i) (deriv φ) y| := by
            rw [mul_comm, ← abs_mul, h_isol, abs_neg]
          have h_sum_bd : |∑ i ∈ Finset.range (m + 1),
              ↑((m + 1).choose i) * iteratedDeriv i (fun x => (deriv φ x)⁻¹) y *
                iteratedDeriv (m + 1 - i) (deriv φ) y| ≤
              ∑ i ∈ Finset.range (m + 1),
                (↑((m + 1).choose i) * Cj i * A (m + 2 - i)) / Δ ^ (m + 1) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
            have him : i < m + 1 := Finset.mem_range.mp hi
            have hr2 : 2 ≤ m + 2 - i := by omega
            have hi_bd := hCj_bd i him φ y lam Δ hφ hlam hΔ hd_lo hbd
            have hφ_i : |iteratedDeriv (m + 1 - i) (deriv φ) y| ≤
                A (m + 2 - i) * lam / Δ ^ (m + 1 - i) := by
              have hsucc : iteratedDeriv (m + 1 - i) (deriv φ) y = iteratedDeriv (m + 2 - i) φ y := by
                rw [← iteratedDeriv_succ', show m + 1 - i + 1 = m + 2 - i by omega]
              rw [hsucc]
              have h2 := hbd (m + 2 - i) hr2
              rwa [show m + 2 - i - 1 = m + 1 - i by omega] at h2
            rw [abs_mul, abs_mul, Nat.abs_cast]
            have hterm : (↑((m + 1).choose i) * |iteratedDeriv i (fun x => (deriv φ x)⁻¹) y|) *
                |iteratedDeriv (m + 1 - i) (deriv φ) y| ≤
                (↑((m + 1).choose i) * (Cj i / (lam * Δ ^ i))) *
                  (A (m + 2 - i) * lam / Δ ^ (m + 1 - i)) := by
              have hc1 := hCj_pos i
              exact mul_le_mul (mul_le_mul_of_nonneg_left hi_bd (Nat.cast_nonneg _))
                hφ_i (abs_nonneg _) (by positivity)
            have hexp : Δ ^ i * Δ ^ (m + 1 - i) = Δ ^ (m + 1) := by
              rw [← pow_add, show i + (m + 1 - i) = m + 1 by omega]
            refine hterm.trans_eq ?_
            field_simp [hlam.ne', hΔ.ne']
            rw [← hexp]; ring
          have h_sum_eq : ∑ i ∈ Finset.range (m + 1),
              (↑((m + 1).choose i) * Cj i * A (m + 2 - i)) / Δ ^ (m + 1) ≤
              C / Δ ^ (m + 1) := by
            rw [← Finset.sum_div]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            dsimp only [C]; linarith
          have h_mul_bd : lam * |iteratedDeriv (m + 1) (fun x => (deriv φ x)⁻¹) y| ≤ C / Δ ^ (m + 1) := by
            have h0 : lam * |iteratedDeriv (m + 1) (fun x => (deriv φ x)⁻¹) y| ≤
                |deriv φ y| * |iteratedDeriv (m + 1) (fun x => (deriv φ x)⁻¹) y| :=
              mul_le_mul_of_nonneg_right hd_lo (abs_nonneg _)
            exact h0.trans (h_abs_eq ▸ h_sum_bd.trans h_sum_eq)
          calc |iteratedDeriv (m + 1) (fun x => (deriv φ x)⁻¹) y|
              ≤ (C / Δ ^ (m + 1)) / lam := (le_div_iff₀' hlam).mpr h_mul_bd
            _ = C / (lam * Δ ^ (m + 1)) := by ring

private lemma iterIBP_pointwise_bound (A C_f : ℕ → ℝ) (hA : ∀ r : ℕ, 0 < A r)
    (hCf : ∀ j : ℕ, 0 < C_f j) :
    ∀ n k : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ (φ f : ℝ → ℝ) (y lam Δ F_scale : ℝ),
        (∀ r : ℕ, ContDiff ℝ r φ) → (∀ r : ℕ, ContDiff ℝ r f) →
        0 < lam → 0 < Δ → 0 ≤ F_scale →
        lam ≤ |deriv φ y| →
        (∀ r : ℕ, 2 ≤ r → |iteratedDeriv r φ y| ≤ A r * lam / Δ ^ (r - 1)) →
        (∀ j : ℕ, j ≤ n + k → |iteratedDeriv j f y| ≤ C_f j * F_scale / Δ ^ j) →
        |iteratedDeriv k (iterIBP φ n f) y| ≤ K * F_scale / (lam ^ n * Δ ^ (n + k)) := by
  intro n
  induction n with
  | zero =>
      intro k
      refine ⟨C_f k, hCf k, fun φ f y lam Δ F_scale _ _ _ _ _ _ _ hf_bd => ?_⟩
      simpa only [iterIBP, pow_zero, one_mul, zero_add] using hf_bd k (by omega)
  | succ n ih =>
      intro k
      let Ki : ℕ → ℝ := fun i => Classical.choose (ih i)
      let Cψ : ℕ → ℝ := fun i => Classical.choose (inv_deriv_iteratedDeriv_bound A hA i)
      have hKi_pos : ∀ i, 0 < Ki i := fun i => (Classical.choose_spec (ih i)).1
      have hCψ_pos : ∀ i, 0 < Cψ i := fun i =>
        (Classical.choose_spec (inv_deriv_iteratedDeriv_bound A hA i)).1
      let K : ℝ := ∑ i ∈ Finset.range (k + 2), (k + 1).choose i * Ki i * Cψ (k + 1 - i) + 1
      have hK_pos : 0 < K := by
        have h0 : 0 ≤ ∑ i ∈ Finset.range (k + 2), (k + 1).choose i * Ki i * Cψ (k + 1 - i) :=
          Finset.sum_nonneg fun i _ => by have := hKi_pos i; have := hCψ_pos (k + 1 - i); positivity
        linarith
      refine ⟨K, hK_pos, fun φ f y lam Δ F_scale hφ hf hlam hΔ hF hd_lo hφ_bd hf_bd => ?_⟩
      have hne : deriv φ y ≠ 0 := abs_pos.mp (hlam.trans_le hd_lo)
      obtain ⟨hU_open, h_sm⟩ := iterIBP_smoothOn φ f hφ hf
      have hyU : y ∈ {x : ℝ | deriv φ x ≠ 0} := hne
      have hg_cd : ContDiffAt ℝ (k + 1 : ℕ) (iterIBP φ n f) y :=
        (h_sm n (k + 1)).contDiffAt (hU_open.mem_nhds hyU)
      have hψ_cd : ContDiffAt ℝ (k + 1 : ℕ) (fun x => (deriv φ x)⁻¹) y :=
        (contDiff_deriv_nat (hφ (k + 2))).contDiffAt.inv hne
      have heq : (fun x => iterIBP φ n f x / deriv φ x) =
          (fun x => iterIBP φ n f x * (deriv φ x)⁻¹) := by
        ext x; exact div_eq_mul_inv _ _
      dsimp only [iterIBP]
      rw [heq, ← iteratedDeriv_succ', iteratedDeriv_fun_mul (n := k + 1) hg_cd hψ_cd]
      have h_sum : |∑ i ∈ Finset.range (k + 2),
          ↑((k + 1).choose i) * iteratedDeriv i (iterIBP φ n f) y *
            iteratedDeriv (k + 1 - i) (fun x => (deriv φ x)⁻¹) y| ≤
          ∑ i ∈ Finset.range (k + 2),
            (↑((k + 1).choose i) * Ki i * Cψ (k + 1 - i)) * F_scale /
              (lam ^ (n + 1) * Δ ^ (n + 1 + k)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hg_bd := (Classical.choose_spec (ih i)).2 φ f y lam Δ F_scale hφ hf hlam hΔ hF
          hd_lo hφ_bd (fun j hj => hf_bd j (by omega))
        have hψ_bd := (Classical.choose_spec (inv_deriv_iteratedDeriv_bound A hA (k + 1 - i))).2
          φ y lam Δ hφ hlam hΔ hd_lo hφ_bd
        change |iteratedDeriv i (iterIBP φ n f) y| ≤ Ki i * F_scale / (lam ^ n * Δ ^ (n + i)) at hg_bd
        change |iteratedDeriv (k + 1 - i) (fun x => (deriv φ x)⁻¹) y| ≤
          Cψ (k + 1 - i) / (lam * Δ ^ (k + 1 - i)) at hψ_bd
        rw [abs_mul, abs_mul, Nat.abs_cast]
        have hKi := hKi_pos i
        have hCψ := hCψ_pos (k + 1 - i)
        have hterm : (↑((k + 1).choose i) * |iteratedDeriv i (iterIBP φ n f) y|) *
            |iteratedDeriv (k + 1 - i) (fun x => (deriv φ x)⁻¹) y| ≤
            (↑((k + 1).choose i) * (Ki i * F_scale / (lam ^ n * Δ ^ (n + i)))) *
              (Cψ (k + 1 - i) / (lam * Δ ^ (k + 1 - i))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hg_bd (Nat.cast_nonneg _)) hψ_bd (abs_nonneg _)
            (by positivity)
        have hexp : Δ ^ (n + i) * Δ ^ (k + 1 - i) = Δ ^ (n + 1 + k) := by
          rw [← pow_add, show n + i + (k + 1 - i) = n + 1 + k by omega]
        refine hterm.trans_eq ?_
        field_simp [hlam.ne', hΔ.ne']
        rw [pow_succ, ← hexp]; ring
      refine h_sum.trans ?_
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h_fact : (∑ i ∈ Finset.range (k + 2), ↑((k + 1).choose i) * Ki i * Cψ (k + 1 - i) * F_scale) =
          (∑ i ∈ Finset.range (k + 2), ↑((k + 1).choose i) * Ki i * Cψ (k + 1 - i)) * F_scale := by
        rw [← Finset.sum_mul]
      rw [h_fact]
      refine mul_le_mul_of_nonneg_right ?_ hF
      dsimp only [K]; linarith

private lemma nonstationary_ibp_step {φ g : ℝ → ℝ} {a b lam : ℝ}
    (hφ : ∀ n : ℕ, ContDiff ℝ n φ) (hlam : 0 < lam) (hab : a ≤ b)
    (hd_lo : ∀ y ∈ Set.Icc a b, lam ≤ |deriv φ y|)
    (_hg_c : ContinuousOn g (Set.Icc a b))
    (hg_d : ∀ y ∈ Set.Icc a b, HasDerivAt g (deriv g y) y)
    (hderiv_cont : ContinuousOn (deriv (fun x => g x / deriv φ x)) (Set.Icc a b)) :
    ‖∫ y in a..b, (g y : ℂ) * Complex.exp (Complex.I * (φ y : ℂ))‖ ≤
      (|g b| + |g a|) / lam +
      ‖∫ y in a..b, ((deriv (fun x => g x / deriv φ x) y : ℝ) : ℂ) * Complex.exp (Complex.I * (φ y : ℂ))‖ := by
  let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
  let u : ℝ → ℂ := fun y => ((g y / deriv φ y : ℝ) : ℂ)
  let u' : ℝ → ℂ := fun y => ((deriv (fun x => g x / deriv φ x) y : ℝ) : ℂ)
  let v : ℝ → ℂ := fun y => -Complex.I * e (φ y)
  let v' : ℝ → ℂ := fun y => ((deriv φ y : ℝ) : ℂ) * e (φ y)
  have hne : ∀ y ∈ Set.Icc a b, deriv φ y ≠ 0 := fun y hy => abs_pos.mp (hlam.trans_le (hd_lo y hy))
  have hφ_d : ∀ y : ℝ, HasDerivAt (deriv φ) (iteratedDeriv 2 φ y) y := fun y => by
    have h1 := iteratedDeriv_succ_hasDerivAt (f := φ) (n := 1) (hφ 2) y
    simpa only [iteratedDeriv_one, show (1 + 1 : ℕ) = 2 from rfl] using h1
  have hφ0_d : ∀ y : ℝ, HasDerivAt φ (deriv φ y) y := fun y =>
    ((hφ 1).differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hu_d : ∀ y ∈ Set.uIcc a b, HasDerivAt u (u' y) y := fun y hy => by
    rw [Set.uIcc_of_le hab] at hy
    have hd0 := (hg_d y hy).fun_div (hφ_d y) (hne y hy)
    exact (hd0.congr_deriv hd0.deriv.symm).ofReal_comp
  have hv_d : ∀ y ∈ Set.uIcc a b, HasDerivAt v (v' y) y := fun y _ => by
    have hcomp : HasDerivAt (fun x : ℝ => Complex.I * (φ x : ℂ))
        (Complex.I * ((deriv φ y : ℝ) : ℂ)) y :=
      ((hφ0_d y).ofReal_comp).const_mul Complex.I
    have hexp : HasDerivAt (fun x => Complex.exp (Complex.I * (φ x : ℂ)))
        (Complex.exp (Complex.I * (φ y : ℂ)) * (Complex.I * ((deriv φ y : ℝ) : ℂ))) y :=
      hcomp.cexp
    have hmul : HasDerivAt v (-Complex.I * (Complex.exp (Complex.I * (φ y : ℂ)) *
        (Complex.I * ((deriv φ y : ℝ) : ℂ)))) y := hexp.const_mul (-Complex.I)
    refine hmul.congr_deriv ?_
    dsimp only [v', e]
    calc -Complex.I * (Complex.exp (Complex.I * (φ y : ℂ)) * (Complex.I * ((deriv φ y : ℝ) : ℂ)))
        = (-Complex.I * Complex.I) * ((deriv φ y : ℝ) : ℂ) * Complex.exp (Complex.I * (φ y : ℂ)) := by ring
      _ = ((deriv φ y : ℝ) : ℂ) * Complex.exp (Complex.I * (φ y : ℂ)) := by
          rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hu'_int : IntervalIntegrable u' volume a b := by
    rw [← Set.uIcc_of_le hab] at hderiv_cont
    exact (Complex.continuous_ofReal.comp_continuousOn hderiv_cont).intervalIntegrable
  have hv'_cont : ContinuousOn v' (Set.uIcc a b) := by
    refine (Complex.continuous_ofReal.comp (contDiff_deriv_nat (hφ 2)).continuous).continuousOn.mul ?_
    exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (hφ 0).continuous))).continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_d hv_d hu'_int hv'_cont.intervalIntegrable
  have hlhs : ∫ y in a..b, u y * v' y = ∫ y in a..b, (g y : ℂ) * e (φ y) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hab] at hy
    dsimp only [u, v']
    push_cast
    field_simp [hne y hy]
  have hrhs : ∫ y in a..b, u' y * v y = -Complex.I * ∫ y in a..b, u' y * e (φ y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    dsimp only [v]; ring
  rw [hlhs, hrhs] at hibp
  have he_norm : ∀ x : ℝ, ‖e x‖ = 1 := fun x => by
    dsimp only [e]
    rw [show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hv_norm : ∀ y : ℝ, ‖v y‖ = 1 := fun y => by
    dsimp only [v]; rw [norm_mul, norm_neg, Complex.norm_I, he_norm, mul_one]
  have hub_bd : ‖u b * v b‖ ≤ |g b| / lam := by
    rw [norm_mul, hv_norm, mul_one]
    dsimp only [u]; rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hlam (hd_lo b ⟨hab, le_rfl⟩)
  have hua_bd : ‖u a * v a‖ ≤ |g a| / lam := by
    rw [norm_mul, hv_norm, mul_one]
    dsimp only [u]; rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hlam (hd_lo a ⟨le_rfl, hab⟩)
  have hnegI_int : ‖-Complex.I * ∫ y in a..b, u' y * e (φ y)‖ =
      ‖∫ y in a..b, u' y * e (φ y)‖ := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  rw [hibp]
  calc ‖u b * v b - u a * v a - -Complex.I * ∫ y in a..b, u' y * e (φ y)‖
      ≤ ‖u b * v b - u a * v a‖ + ‖-Complex.I * ∫ y in a..b, u' y * e (φ y)‖ := norm_sub_le _ _
    _ ≤ (‖u b * v b‖ + ‖u a * v a‖) + ‖∫ y in a..b, u' y * e (φ y)‖ := by
        rw [hnegI_int]; exact add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (|g b| / lam + |g a| / lam) + ‖∫ y in a..b, u' y * e (φ y)‖ := add_le_add (add_le_add hub_bd hua_bd) le_rfl
    _ = (|g b| + |g a|) / lam + ‖∫ y in a..b, ((deriv (fun x => g x / deriv φ x) y : ℝ) : ℂ) * e (φ y)‖ := by
        rw [add_div]

private lemma nonstationary_ibp_N {φ f : ℝ → ℝ} {a b lam M_rem : ℝ}
    (hφ : ∀ n : ℕ, ContDiff ℝ n φ) (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (hlam : 0 < lam) (hab : a ≤ b)
    (hd_lo : ∀ y ∈ Set.Icc a b, lam ≤ |deriv φ y|) :
    ∀ N : ℕ, (∀ y ∈ Set.Icc a b, |iterIBP φ N f y| ≤ M_rem) →
      ‖∫ y in a..b, (f y : ℂ) * Complex.exp (Complex.I * (φ y : ℂ))‖ ≤
        (∑ n ∈ Finset.range N, (|iterIBP φ n f b| + |iterIBP φ n f a|) / lam) +
          (b - a) * M_rem := by
  intro N hM
  have hsub : Set.Icc a b ⊆ {x : ℝ | deriv φ x ≠ 0} := fun y hy =>
    abs_pos.mp (hlam.trans_le (hd_lo y hy))
  obtain ⟨hU_open, h_sm⟩ := iterIBP_smoothOn φ f hφ hf
  have h_claim : ∀ n : ℕ, ‖∫ y in a..b, (f y : ℂ) * Complex.exp (Complex.I * (φ y : ℂ))‖ ≤
      (∑ j ∈ Finset.range n, (|iterIBP φ j f b| + |iterIBP φ j f a|) / lam) +
        ‖∫ y in a..b, (iterIBP φ n f y : ℂ) * Complex.exp (Complex.I * (φ y : ℂ))‖ := by
    intro n
    induction n with
    | zero => simp [iterIBP]
    | succ n ih =>
        have hg_sm : ContDiffOn ℝ (1 : ℕ) (iterIBP φ n f) {x : ℝ | deriv φ x ≠ 0} := h_sm n 1
        have hg1_sm : ContDiffOn ℝ (0 : ℕ) (iterIBP φ (n + 1) f) {x : ℝ | deriv φ x ≠ 0} := h_sm (n + 1) 0
        have hstep := nonstationary_ibp_step hφ hlam hab hd_lo
          (hg_sm.continuousOn.mono hsub)
          (fun y hy => ((hg_sm.contDiffAt (hU_open.mem_nhds (hsub hy))).differentiableAt (by norm_num)).hasDerivAt)
          (hg1_sm.continuousOn.mono hsub)
        calc ‖∫ y in a..b, (f y : ℂ) * Complex.exp (Complex.I * (φ y : ℂ))‖
            ≤ (∑ j ∈ Finset.range n, (|iterIBP φ j f b| + |iterIBP φ j f a|) / lam) +
                ‖∫ y in a..b, (iterIBP φ n f y : ℂ) * Complex.exp (Complex.I * (φ y : ℂ))‖ := ih
          _ ≤ (∑ j ∈ Finset.range n, (|iterIBP φ j f b| + |iterIBP φ j f a|) / lam) +
                ((|iterIBP φ n f b| + |iterIBP φ n f a|) / lam +
                  ‖∫ y in a..b, (iterIBP φ (n + 1) f y : ℂ) * Complex.exp (Complex.I * (φ y : ℂ))‖) := add_le_add le_rfl hstep
          _ = (∑ j ∈ Finset.range (n + 1), (|iterIBP φ j f b| + |iterIBP φ j f a|) / lam) +
                ‖∫ y in a..b, (iterIBP φ (n + 1) f y : ℂ) * Complex.exp (Complex.I * (φ y : ℂ))‖ := by
              rw [Finset.sum_range_succ]; ring
  have hrem_int : ‖∫ y in a..b, (iterIBP φ N f y : ℂ) * Complex.exp (Complex.I * (φ y : ℂ))‖ ≤
      (b - a) * M_rem := by
    have hnorm : ‖∫ y in a..b, (iterIBP φ N f y : ℂ) * Complex.exp (Complex.I * (φ y : ℂ))‖ ≤
        ∫ y in a..b, ‖(iterIBP φ N f y : ℂ) * Complex.exp (Complex.I * (φ y : ℂ))‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have hc_fn : ContinuousOn (fun y => (iterIBP φ N f y : ℂ) * Complex.exp (Complex.I * (φ y : ℂ)))
        (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine (Complex.continuous_ofReal.comp_continuousOn ((h_sm N 0).continuousOn.mono hsub)).mul ?_
      exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (hφ 0).continuous))).continuousOn
    have hmono : ∫ y in a..b, ‖(iterIBP φ N f y : ℂ) * Complex.exp (Complex.I * (φ y : ℂ))‖ ≤
        ∫ _ in a..b, M_rem :=
      intervalIntegral.integral_mono_on hab hc_fn.norm.intervalIntegrable
        (intervalIntegrable_const (μ := volume)) fun y hy => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            show Complex.I * (φ y : ℂ) = (φ y : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hM y hy
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hnorm.trans hmono
  exact (h_claim N).trans (add_le_add le_rfl hrem_int)

private lemma linear_iteratedDeriv_zero (c y : ℝ) :
    ∀ r : ℕ, 2 ≤ r → iteratedDeriv r (fun x : ℝ => x * c) y = 0
  | 0, h => by omega
  | 1, h => by omega
  | k + 2, _ => by
      have hd1 : (deriv fun x : ℝ => x * c) = fun _ => c := funext fun x => by
        simp
      rw [show k + 2 = (k + 1) + 1 from rfl, iteratedDeriv_succ', hd1]
      exact iteratedDeriv_const_pos c y (k + 1) (by omega)

private lemma W_iteratedDeriv_eq (u T : ℝ) (_hTp : 0 < T) (w : ℝ → ℝ)
    (hw : ∀ n : ℕ, ContDiff ℝ n w) :
    ∀ (j : ℕ) (y : ℝ),
      iteratedDeriv j (fun x => w ((x - u) / T)) y = iteratedDeriv j w ((y - u) / T) / T ^ j := by
  intro j
  induction j with
  | zero => intro y; simp [iteratedDeriv_zero]
  | succ j ih =>
      intro y
      have hfn : iteratedDeriv j (fun x => w ((x - u) / T)) =
          fun x => iteratedDeriv j w ((x - u) / T) / T ^ j := funext ih
      rw [iteratedDeriv_succ, hfn]
      have hd1 : HasDerivAt (iteratedDeriv j w) (iteratedDeriv (j + 1) w ((y - u) / T)) ((y - u) / T) :=
        iteratedDeriv_succ_hasDerivAt (hw (j + 1)) ((y - u) / T)
      have hd2 : HasDerivAt (fun x => (x - u) / T) (1 / T) y := by
        simpa using ((hasDerivAt_id y).sub_const u).div_const T
      have hcomp := (hd1.comp y hd2).div_const (T ^ j)
      refine hcomp.deriv.trans ?_
      rw [pow_succ]; ring

private lemma nonstationary_sub_ibp
    (N m : ℕ) (P ε X u T Δ c₀ : ℝ) (w φ : ℝ → ℝ)
    (A C_f K_bd : ℕ → ℝ) (_hA : ∀ r : ℕ, 0 < A r) (hCf_pos : ∀ j : ℕ, 0 < C_f j)
    (hKbd_spec : ∀ n : ℕ, 0 < K_bd n ∧
      ∀ (φ' f' : ℝ → ℝ) (y lam Δ' Fs : ℝ),
        (∀ r : ℕ, ContDiff ℝ r φ') → (∀ r : ℕ, ContDiff ℝ r f') →
        0 < lam → 0 < Δ' → 0 ≤ Fs → lam ≤ |deriv φ' y| →
        (∀ r : ℕ, 2 ≤ r → |iteratedDeriv r φ' y| ≤ A r * lam / Δ' ^ (r - 1)) →
        (∀ j : ℕ, j ≤ n → |iteratedDeriv j f' y| ≤ C_f j * Fs / Δ' ^ j) →
        |iterIBP φ' n f' y| ≤ K_bd n * Fs / (lam ^ n * Δ' ^ n))
    (hw_smooth : ∀ n : ℕ, ContDiff ℝ n w)
    (hφ_sm : ∀ n : ℕ, ContDiff ℝ n φ)
    (hCw_le : ∀ j : ℕ, ∀ x : ℝ, |iteratedDeriv j w x| ≤ C_f j)
    (hXp : 0 < X) (_hX1 : 1 ≤ X) (hTp : 0 < T) (hΔp : 0 < Δ) (hΔT : Δ ≤ T) (hc₀p : 0 < c₀)
    (h_inv_lam_le : 1 / (c₀ * Δ / X) ≤ (2 / c₀) * T)
    (h_inv_lamΔ : 1 / ((c₀ * Δ / X) * Δ) = (4 / c₀) * X ^ (-ε))
    (hXeps_le1 : X ^ (-ε) ≤ 1)
    (hΔTm_bd : (Δ / T) ^ m ≤ X ^ (-(P + 1)))
    (hXN_bd : X ^ (-((N : ℝ) * ε)) ≤ X ^ (-(P + 1)))
    (hφ_high : ∀ y ∈ Set.Icc u (u + T), ∀ r : ℕ, 2 ≤ r →
      |iteratedDeriv r φ y| ≤ A r * (c₀ * Δ / X) / Δ ^ (r - 1))
    (a b z_in z_out : ℝ) (hab : a ≤ b) (hbT : b - a ≤ T)
    (hzs : (z_in = a ∧ z_out = b) ∨ (z_in = b ∧ z_out = a))
    (hsub : Set.Icc a b ⊆ Set.Icc u (u + T))
    (hd_lo : ∀ y ∈ Set.Icc a b, c₀ * Δ / X ≤ |deriv φ y|)
    (hz_out : ∀ j : ℕ, j ≤ N → |iteratedDeriv j (fun y => w ((y - u) / T)) z_out| ≤ C_f j * 0 / Δ ^ j)
    (hz_in : ∀ j : ℕ, j ≤ N →
      |iteratedDeriv j (fun y => w ((y - u) / T)) z_in| ≤ C_f j * ((Δ / T) ^ m) / Δ ^ j) :
    ‖∫ y in a..b, (w ((y - u) / T) : ℂ) * Complex.exp (Complex.I * (φ y : ℂ))‖ ≤
      ((∑ n ∈ Finset.range N, K_bd n * (2 / c₀) * (4 / c₀) ^ n) + K_bd N * (4 / c₀) ^ N) *
        T * X ^ (-(P + 1)) := by
  let W : ℝ → ℝ := fun y => w ((y - u) / T)
  let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
  let K_rem : ℝ := K_bd N * (4 / c₀) ^ N
  let K_sum : ℝ := ∑ n ∈ Finset.range N, K_bd n * (2 / c₀) * (4 / c₀) ^ n
  have hKbd_pos : ∀ n : ℕ, 0 < K_bd n := fun n => (hKbd_spec n).1
  have hW_sm : ∀ n : ℕ, ContDiff ℝ n W := fun n =>
    (hw_smooth n).comp ((contDiff_id.sub contDiff_const).div_const T)
  have hW_ibp_eval : ∀ (y F_scale : ℝ), 0 ≤ F_scale →
      (c₀ * Δ / X ≤ |deriv φ y|) → y ∈ Set.Icc u (u + T) →
      (∀ j : ℕ, j ≤ N → |iteratedDeriv j W y| ≤ C_f j * F_scale / Δ ^ j) →
      ∀ n : ℕ, n ≤ N →
        |iterIBP φ n W y| ≤ K_bd n * F_scale / ((c₀ * Δ / X) ^ n * Δ ^ n) := fun y Fs hFs hd_y hy hf_bd n hn =>
    (hKbd_spec n).2 φ W y (c₀ * Δ / X) Δ Fs hφ_sm hW_sm (by positivity) hΔp hFs hd_y
      (hφ_high y hy) (fun j hj => hf_bd j (by omega))
  have h_main_bd : ∀ y ∈ Set.Icc a b, ∀ j : ℕ, j ≤ N →
      |iteratedDeriv j W y| ≤ C_f j * 1 / Δ ^ j := fun y _ j _ => by
    dsimp only [W]
    rw [W_iteratedDeriv_eq u T hTp w hw_smooth]
    have h0 := hCw_le j ((y - u) / T)
    calc |iteratedDeriv j w ((y - u) / T) / T ^ j|
        = |iteratedDeriv j w ((y - u) / T)| / T ^ j := by rw [abs_div, abs_of_pos (pow_pos hTp j)]
      _ ≤ C_f j / T ^ j := div_le_div_of_nonneg_right h0 (by positivity)
      _ ≤ C_f j * 1 / Δ ^ j := by
          rw [mul_one]
          exact div_le_div_of_nonneg_left (hCf_pos j).le (by positivity) (pow_le_pow_left₀ hΔp.le hΔT j)
  have hN_rem_bd : ∀ y ∈ Set.Icc a b, |iterIBP φ N W y| ≤ K_rem * X ^ (-(P + 1)) := fun y hy => by
    have h0 := hW_ibp_eval y 1 zero_le_one (hd_lo y hy) (hsub hy) (h_main_bd y hy) N le_rfl
    have hexp : ((c₀ * Δ / X) ^ N * Δ ^ N)⁻¹ = ((4 / c₀) * X ^ (-ε)) ^ N := by
      rw [← mul_pow, inv_eq_one_div, ← one_div_pow, h_inv_lamΔ]
    have hpow_bd : (X ^ (-ε)) ^ N ≤ X ^ (-(P + 1)) := by
      have heq : (X ^ (-ε)) ^ N = X ^ (-((N : ℝ) * ε)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXp.le]; ring_nf
      exact heq ▸ hXN_bd
    calc |iterIBP φ N W y| ≤ K_bd N * 1 / ((c₀ * Δ / X) ^ N * Δ ^ N) := h0
      _ = K_bd N * (((c₀ * Δ / X) ^ N * Δ ^ N)⁻¹) := by rw [mul_one, div_eq_mul_inv]
      _ = K_bd N * ((4 / c₀) * X ^ (-ε)) ^ N := by rw [hexp]
      _ = K_bd N * (4 / c₀) ^ N * (X ^ (-ε)) ^ N := by rw [mul_pow]; ring
      _ ≤ (K_bd N * (4 / c₀) ^ N) * X ^ (-(P + 1)) :=
          mul_le_mul_of_nonneg_left hpow_bd (by have := hKbd_pos N; positivity)
  have hz_in_mem : z_in ∈ Set.Icc a b := by
    rcases hzs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact ⟨le_rfl, hab⟩; exact ⟨hab, le_rfl⟩]
  have hz_out_mem : z_out ∈ Set.Icc a b := by
    rcases hzs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact ⟨hab, le_rfl⟩; exact ⟨le_rfl, hab⟩]
  have h_bd_terms : ∀ n : ℕ, n < N →
      (|iterIBP φ n W b| + |iterIBP φ n W a|) / (c₀ * Δ / X) ≤
        K_bd n * (2 / c₀) * (4 / c₀) ^ n * T * X ^ (-(P + 1)) := fun n hn => by
    have hout := hW_ibp_eval z_out 0 le_rfl (hd_lo z_out hz_out_mem) (hsub hz_out_mem) hz_out n hn.le
    rw [mul_zero, zero_div] at hout
    have hout0 : |iterIBP φ n W z_out| = 0 := le_antisymm hout (abs_nonneg _)
    have hin := hW_ibp_eval z_in ((Δ / T) ^ m) (by positivity) (hd_lo z_in hz_in_mem)
      (hsub hz_in_mem) hz_in n hn.le
    have hexp : ((c₀ * Δ / X) ^ n * Δ ^ n)⁻¹ = ((4 / c₀) * X ^ (-ε)) ^ n := by
      rw [← mul_pow, inv_eq_one_div, ← one_div_pow, h_inv_lamΔ]
    have hpow_le1 : (X ^ (-ε)) ^ n ≤ 1 := pow_le_one₀ (Real.rpow_nonneg hXp.le _) hXeps_le1
    have hin_bd : |iterIBP φ n W z_in| / (c₀ * Δ / X) ≤
        K_bd n * (2 / c₀) * (4 / c₀) ^ n * T * X ^ (-(P + 1)) := by
      have h1 : |iterIBP φ n W z_in| ≤ K_bd n * (4 / c₀) ^ n * X ^ (-(P + 1)) := by
        calc |iterIBP φ n W z_in|
            ≤ K_bd n * (Δ / T) ^ m / ((c₀ * Δ / X) ^ n * Δ ^ n) := hin
          _ = K_bd n * (Δ / T) ^ m * (((c₀ * Δ / X) ^ n * Δ ^ n)⁻¹) := div_eq_mul_inv _ _
          _ = K_bd n * (Δ / T) ^ m * ((4 / c₀) * X ^ (-ε)) ^ n := by rw [hexp]
          _ = K_bd n * (4 / c₀) ^ n * ((X ^ (-ε)) ^ n * (Δ / T) ^ m) := by rw [mul_pow]; ring
          _ ≤ K_bd n * (4 / c₀) ^ n * (1 * X ^ (-(P + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hpow_le1 hΔTm_bd (by positivity) zero_le_one)
                (by have := hKbd_pos n; positivity)
          _ = K_bd n * (4 / c₀) ^ n * X ^ (-(P + 1)) := by rw [one_mul]
      calc |iterIBP φ n W z_in| / (c₀ * Δ / X)
          = |iterIBP φ n W z_in| * (1 / (c₀ * Δ / X)) := div_eq_mul_one_div _ _
        _ ≤ (K_bd n * (4 / c₀) ^ n * X ^ (-(P + 1))) * ((2 / c₀) * T) :=
            mul_le_mul h1 h_inv_lam_le (by positivity) (by have := hKbd_pos n; positivity)
        _ = K_bd n * (2 / c₀) * (4 / c₀) ^ n * T * X ^ (-(P + 1)) := by ring
    have hsum_ab : |iterIBP φ n W b| + |iterIBP φ n W a| = |iterIBP φ n W z_in| := by
      rcases hzs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rw [hout0, zero_add]; rw [hout0, add_zero]]
    rw [hsum_ab]; exact hin_bd
  have hibp := nonstationary_ibp_N hφ_sm hW_sm (by positivity : 0 < c₀ * Δ / X) hab hd_lo N hN_rem_bd
  have hsum_le : (∑ n ∈ Finset.range N, (|iterIBP φ n W b| + |iterIBP φ n W a|) / (c₀ * Δ / X)) ≤
      K_sum * T * X ^ (-(P + 1)) := by
    have h1 := Finset.sum_le_sum fun n hn => h_bd_terms n (Finset.mem_range.mp hn)
    have h2 : (∑ n ∈ Finset.range N, K_bd n * (2 / c₀) * (4 / c₀) ^ n * T * X ^ (-(P + 1))) =
        K_sum * T * X ^ (-(P + 1)) := by
      dsimp only [K_sum]; rw [← Finset.sum_mul, ← Finset.sum_mul]
    exact h1.trans_eq h2
  have hrem_le : (b - a) * (K_rem * X ^ (-(P + 1))) ≤ K_rem * T * X ^ (-(P + 1)) := by
    calc (b - a) * (K_rem * X ^ (-(P + 1))) ≤ T * (K_rem * X ^ (-(P + 1))) :=
          mul_le_mul_of_nonneg_right hbT (mul_nonneg (by have := hKbd_pos N; positivity)
            (Real.rpow_nonneg hXp.le _))
      _ = K_rem * T * X ^ (-(P + 1)) := by ring
  exact hibp.trans ((add_le_add hsum_le hrem_le).trans_eq (by dsimp only [K_sum, K_rem]; ring))

lemma nonstationary_integral_bound
    (P : ℝ) (hP : 1 < P)
    (w : ℝ → ℝ) (D : ℕ → ℝ)
    (hw_smooth : ∀ order : ℕ, ContDiff ℝ order w)
    (hw_supp : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → w x = 0)
    (hD : ∀ j, 0 < D j)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ C_ns : ℝ, 0 < C_ns ∧
      ∀ (X u T : ℝ) (B : ℝ → ℝ) (k : ℕ),
        2 ≤ X → X ^ ((1 / 2 : ℝ) + ε) ≤ T →
        (∀ order : ℕ, ContDiff ℝ order B) →
        (∀ y ∈ Set.Icc u (u + T),
          5 / 7 ≤ 2 * Real.pi * deriv (fun t => Real.exp (-deriv B t)) y ∧
          2 * Real.pi * deriv (fun t => Real.exp (-deriv B t)) y ≤ 5 / 3) →
        (∀ j : ℕ, 2 ≤ j → ∀ y ∈ Set.Icc u (u + T),
          |iteratedDeriv j B y| ≤ D j * X ^ ((1 : ℤ) - (j : ℤ))) →
        X / 2 ≤ Real.exp (-deriv B u) →
        Real.exp (-deriv B (u + T)) ≤ 2 * X →
        1 ≤ k →
        ((k : ℝ) < Real.exp (-deriv B u) ∨ Real.exp (-deriv B (u + T)) < (k : ℝ)) →
        let W : ℝ → ℝ := fun y => w ((y - u) / T)
        let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
        ‖∫ y : ℝ, (W y : ℂ) * e (B y + y * Real.log k)‖ ≤
          C_ns * T * X ^ (-(P + 1)) := by
  let N : ℕ := Nat.ceil ((P + 1) / ε) + 1
  let m : ℕ := Nat.ceil (2 * (P + 1) / ε) + N + 1
  let c₀ : ℝ := 5 / (28 * Real.pi)
  have hc₀p : 0 < c₀ := by positivity
  let A : ℕ → ℝ := fun r => (D r + 1) / c₀
  have hA : ∀ r : ℕ, 0 < A r := fun r => by have := hD r; positivity
  have hC_w_ex : ∀ j : ℕ, ∃ C > 0, ∀ x : ℝ, |iteratedDeriv j w x| ≤ C :=
    fun j => w_deriv_bound hw_smooth hw_supp j
  let C_w : ℕ → ℝ := fun j => Classical.choose (hC_w_ex j)
  let K_0m : ℕ → ℝ := fun j =>
    if hj : j ≤ m then Classical.choose (w_taylor_zero hw_smooth hw_supp m j hj) else 1
  let K_1m : ℕ → ℝ := fun j =>
    if hj : j ≤ m then Classical.choose (w_taylor_one hw_smooth hw_supp m j hj) else 1
  let C_f : ℕ → ℝ := fun j => max (C_w j) (max (K_0m j) (K_1m j)) + 1
  have hCf_pos : ∀ j, 0 < C_f j := fun j => by
    have h1 := (Classical.choose_spec (hC_w_ex j)).1
    have h2 : 0 ≤ max (C_w j) (max (K_0m j) (K_1m j)) := le_max_of_le_left h1.le
    linarith
  have hCw_le : ∀ j : ℕ, ∀ x : ℝ, |iteratedDeriv j w x| ≤ C_f j := fun j x => by
    have h1 := (Classical.choose_spec (hC_w_ex j)).2 x
    have h2 : C_w j ≤ C_f j := by dsimp only [C_f]; linarith [le_max_left (C_w j) (max (K_0m j) (K_1m j))]
    exact h1.trans h2
  have hK0_le : ∀ j (hj : j ≤ m), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv j w x| ≤ C_f j * x ^ (m - j) := fun j hj x hx => by
    have h1 := (Classical.choose_spec (w_taylor_zero hw_smooth hw_supp m j hj)).2 x hx
    have h2 : K_0m j ≤ C_f j := by
      dsimp only [C_f, K_0m]; rw [dite_eq_left hj]
      have hl : K_0m j ≤ max (K_0m j) (K_1m j) := le_max_left (K_0m j) (K_1m j)
      have hr : max (K_0m j) (K_1m j) ≤ max (C_w j) (max (K_0m j) (K_1m j)) :=
        le_max_right (C_w j) (max (K_0m j) (K_1m j))
      dsimp only [K_0m] at hl hr
      rw [dite_eq_left hj] at hl hr
      linarith [hl.trans hr]
    calc |iteratedDeriv j w x| ≤ _ := h1
      _ ≤ C_f j * x ^ (m - j) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx.1 _)
          dsimp only [K_0m] at h2; rwa [dite_eq_left hj] at h2
  have hK1_le : ∀ j (hj : j ≤ m), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv j w x| ≤ C_f j * (1 - x) ^ (m - j) := fun j hj x hx => by
    have h1 := (Classical.choose_spec (w_taylor_one hw_smooth hw_supp m j hj)).2 x hx
    have h2 : K_1m j ≤ C_f j := by
      dsimp only [C_f, K_1m]; rw [dite_eq_left hj]
      have hl : K_1m j ≤ max (K_0m j) (K_1m j) := le_max_right (K_0m j) (K_1m j)
      have hr : max (K_0m j) (K_1m j) ≤ max (C_w j) (max (K_0m j) (K_1m j)) :=
        le_max_right (C_w j) (max (K_0m j) (K_1m j))
      dsimp only [K_1m] at hl hr
      rw [dite_eq_left hj] at hl hr
      linarith [hl.trans hr]
    calc |iteratedDeriv j w x| ≤ _ := h1
      _ ≤ C_f j * (1 - x) ^ (m - j) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sub_nonneg.mpr hx.2) _)
          dsimp only [K_1m] at h2; rwa [dite_eq_left hj] at h2
  let K_bd : ℕ → ℝ := fun n => Classical.choose (iterIBP_pointwise_bound A C_f hA hCf_pos n 0)
  have hKbd_spec : ∀ n : ℕ, 0 < K_bd n ∧
      ∀ (φ' f' : ℝ → ℝ) (y lam Δ' Fs : ℝ),
        (∀ r : ℕ, ContDiff ℝ r φ') → (∀ r : ℕ, ContDiff ℝ r f') →
        0 < lam → 0 < Δ' → 0 ≤ Fs → lam ≤ |deriv φ' y| →
        (∀ r : ℕ, 2 ≤ r → |iteratedDeriv r φ' y| ≤ A r * lam / Δ' ^ (r - 1)) →
        (∀ j : ℕ, j ≤ n → |iteratedDeriv j f' y| ≤ C_f j * Fs / Δ' ^ j) →
        |iterIBP φ' n f' y| ≤ K_bd n * Fs / (lam ^ n * Δ' ^ n) := fun n => by
    have hs := Classical.choose_spec (iterIBP_pointwise_bound A C_f hA hCf_pos n 0)
    refine ⟨hs.1, fun φ' f' y lam Δ' Fs hφ' hf' hlam hΔ' hFs hd_lo hbd hf_bd => ?_⟩
    dsimp only [K_bd]
    simpa only [add_zero, iteratedDeriv_zero] using
      hs.2 φ' f' y lam Δ' Fs hφ' hf' hlam hΔ' hFs hd_lo hbd hf_bd
  have hKbd_pos : ∀ n : ℕ, 0 < K_bd n := fun n => (hKbd_spec n).1
  let K_rem : ℝ := K_bd N * (4 / c₀) ^ N
  let K_sum : ℝ := ∑ n ∈ Finset.range N, K_bd n * (2 / c₀) * (4 / c₀) ^ n
  let C_ns : ℝ := C_f 0 + K_sum + K_rem + 1
  have hKsum_nn : 0 ≤ K_sum := Finset.sum_nonneg fun n _ => by have := hKbd_pos n; positivity
  have hKrem_nn : 0 ≤ K_rem := by have := hKbd_pos N; positivity
  have hCns_pos : 0 < C_ns := by have := hCf_pos 0; dsimp only [C_ns]; linarith
  refine ⟨C_ns, hCns_pos, ?_⟩
  intro X u T B k hX2 hTX_lo hB hs hB_bd hYu hYuT hk1 hk_out W e
  have hXp : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hTp : 0 < T := lt_of_lt_of_le (Real.rpow_pos_of_pos hXp _) hTX_lo
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let Δ : ℝ := (1 / 2) * X ^ ((1 / 2 : ℝ) + ε / 2)
  have hΔp : 0 < Δ := by positivity
  have hΔ_half : Δ ≤ T / 2 := by
    have hxp : X ^ ((1 / 2 : ℝ) + ε / 2) ≤ X ^ ((1 / 2 : ℝ) + ε) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    dsimp only [Δ]
    linarith [hTX_lo]
  have hΔT : Δ ≤ T := by linarith
  have hΔX : Δ ≤ X := by
    have hpow : X ^ ((1 / 2 : ℝ) + ε / 2) ≤ X ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rw [Real.rpow_one] at hpow
    unfold Δ
    linarith
  have h_inv_lam_le : (1 / (c₀ * Δ / X)) ≤ (2 / c₀) * T := by
    have h1 : X / Δ = 2 * X ^ ((1 / 2 : ℝ) - ε / 2) := by
      have h11 : ((1 / 2 : ℝ) + ε / 2) + ((1 / 2 : ℝ) - ε / 2) = 1 := by ring
      calc X / Δ = (X ^ ((1 / 2 : ℝ) + ε / 2) * X ^ ((1 / 2 : ℝ) - ε / 2)) /
            ((1 / 2) * X ^ ((1 / 2 : ℝ) + ε / 2)) := by
            rw [← Real.rpow_add hXp, h11, Real.rpow_one]
        _ = 2 * X ^ ((1 / 2 : ℝ) - ε / 2) := by
            field_simp [(Real.rpow_pos_of_pos hXp _).ne']
    have h2 : X ^ ((1 / 2 : ℝ) - ε / 2) ≤ T :=
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans hTX_lo
    calc 1 / (c₀ * Δ / X) = (1 / c₀) * (X / Δ) := by field_simp [hc₀p.ne', hΔp.ne', hXp.ne']
      _ = (2 / c₀) * X ^ ((1 / 2 : ℝ) - ε / 2) := by rw [h1]; ring
      _ ≤ (2 / c₀) * T := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h_inv_lamΔ : (1 / ((c₀ * Δ / X) * Δ)) = (4 / c₀) * X ^ (-ε) := by
    have hsp : Δ ^ 2 / X = (1 / 4) * X ^ ε := by
      dsimp only [Δ]
      rw [mul_pow, ← Real.rpow_natCast (X ^ _), ← Real.rpow_mul hXp.le]
      have hexp : ((1 / 2 : ℝ) + ε / 2) * (2 : ℕ) = 1 + ε := by norm_num; ring
      rw [hexp, Real.rpow_add hXp, Real.rpow_one]
      field_simp [hXp.ne']; ring
    rw [show (c₀ * Δ / X) * Δ = c₀ * (Δ ^ 2 / X) by ring, hsp,
      show 1 / (c₀ * ((1 / 4) * X ^ ε)) = (4 / c₀) * (X ^ ε)⁻¹ by ring, ← Real.rpow_neg hXp.le]
  have hXeps_le1 : X ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
  have hΔTm_bd : (Δ / T) ^ m ≤ X ^ (-(P + 1)) := by
    have h1 : Δ / T ≤ X ^ (-ε / 2) := by
      have hdiv : Δ / T ≤ ((1 / 2) * X ^ ((1 / 2 : ℝ) + ε / 2)) / X ^ ((1 / 2 : ℝ) + ε) :=
        div_le_div_of_nonneg_left hΔp.le (Real.rpow_pos_of_pos hXp _) hTX_lo
      have hpow : X ^ ((1 / 2 : ℝ) + ε / 2) / X ^ ((1 / 2 : ℝ) + ε) = X ^ (-ε / 2) := by
        rw [← Real.rpow_sub hXp]; congr 1; ring
      rw [show ((1 / 2 : ℝ) * X ^ ((1 / 2 : ℝ) + ε / 2)) / X ^ ((1 / 2 : ℝ) + ε) =
          (1 / 2) * (X ^ ((1 / 2 : ℝ) + ε / 2) / X ^ ((1 / 2 : ℝ) + ε)) by ring, hpow] at hdiv
      linarith [hdiv, Real.rpow_pos_of_pos hXp (-ε / 2)]
    have h2 : (Δ / T) ^ m ≤ (X ^ (-ε / 2)) ^ m := pow_le_pow_left₀ (by positivity) h1 m
    have h3 : (X ^ (-ε / 2)) ^ m = X ^ (-(m : ℝ) * (ε / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXp.le]; ring_nf
    have hm_ge : P + 1 ≤ (m : ℝ) * (ε / 2) := by
      have hc : 2 * (P + 1) / ε ≤ (m : ℝ) := by
        have hceil := Nat.le_ceil (2 * (P + 1) / ε)
        have hmn : (Nat.ceil (2 * (P + 1) / ε) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : Nat.ceil _ ≤ m)
        exact hceil.trans hmn
      have := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ ε / 2)
      rw [show 2 * (P + 1) / ε * (ε / 2) = P + 1 by field_simp [hε0.ne']] at this
      exact this
    exact (h2.trans_eq h3).trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  have hXN_bd : X ^ (-((N : ℝ) * ε)) ≤ X ^ (-(P + 1)) := by
    have hN_ge : P + 1 ≤ (N : ℝ) * ε := by
      have hc : (P + 1) / ε ≤ (N : ℝ) := by
        have hceil := Nat.le_ceil ((P + 1) / ε)
        have hNn : (Nat.ceil ((P + 1) / ε) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil _ ≤ N)
        exact hceil.trans hNn
      exact (div_le_iff₀ hε0).mp hc
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  let φ : ℝ → ℝ := fun y => B y + y * Real.log k
  have hφ_sm : ∀ n : ℕ, ContDiff ℝ n φ := fun n =>
    (hB n).add (contDiff_id.mul contDiff_const)
  have hW_sm : ∀ n : ℕ, ContDiff ℝ n W := fun n =>
    (hw_smooth n).comp ((contDiff_id.sub contDiff_const).div_const T)
  have hφ_high : ∀ y ∈ Set.Icc u (u + T), ∀ r : ℕ, 2 ≤ r →
      |iteratedDeriv r φ y| ≤ A r * (c₀ * Δ / X) / Δ ^ (r - 1) := fun y hy r hr => by
    have hlin : iteratedDeriv r (fun x => x * Real.log k) y = 0 := linear_iteratedDeriv_zero (Real.log k) y r hr
    have heq : iteratedDeriv r φ y = iteratedDeriv r B y + iteratedDeriv r (fun x => x * Real.log k) y :=
      iteratedDeriv_fun_add ((hB r).contDiffAt) (contDiff_id.mul contDiff_const).contDiffAt
    rw [heq, hlin, add_zero]
    have hB_r := hB_bd r hr y hy
    have hxp : X ^ ((1 : ℤ) - (r : ℤ)) = 1 / X ^ (r - 1) := by
      rw [show (1 : ℤ) - (r : ℤ) = -((r - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
    rw [hxp, mul_one_div] at hB_r
    have hpow_le : Δ ^ (r - 2) ≤ X ^ (r - 2) := pow_le_pow_left₀ hΔp.le hΔX (r - 2)
    have hX_split : X ^ (r - 1) = X * X ^ (r - 2) := by
      conv_lhs => rw [show r - 1 = 1 + (r - 2) by omega, pow_add, pow_one]
    have hden_le : X * Δ ^ (r - 2) ≤ X ^ (r - 1) := by
      rw [hX_split]; exact mul_le_mul_of_nonneg_left hpow_le hXp.le
    calc |iteratedDeriv r B y| ≤ D r / X ^ (r - 1) := hB_r
      _ ≤ (D r + 1) / X ^ (r - 1) := div_le_div_of_nonneg_right (by linarith [hD r]) (by positivity)
      _ ≤ (D r + 1) / (X * Δ ^ (r - 2)) :=
          div_le_div_of_nonneg_left (by have := hD r; positivity) (by positivity) hden_le
      _ = A r * (c₀ * Δ / X) / Δ ^ (r - 1) := by
          dsimp only [A]
          have hpow1 : Δ ^ (r - 1) = Δ * Δ ^ (r - 2) := by
            conv_lhs => rw [show r - 1 = 1 + (r - 2) by omega, pow_add, pow_one]
          rw [hpow1]
          field_simp [hc₀p.ne', hΔp.ne', hXp.ne']
  have h_sub_ibp := nonstationary_sub_ibp N m P ε X u T Δ c₀ w φ A C_f K_bd hA hCf_pos hKbd_spec
    hw_smooth hφ_sm hCw_le hXp hX1 hTp hΔp hΔT hc₀p h_inv_lam_le h_inv_lamΔ hXeps_le1
    hΔTm_bd hXN_bd hφ_high
  have hint_full : (∫ y : ℝ, (W y : ℂ) * e (φ y)) =
      ∫ y in u..(u + T), (W y : ℂ) * e (φ y) := by
    have hset : (∫ y : ℝ, (W y : ℂ) * e (φ y)) =
        ∫ y in Set.Ioc u (u + T), (W y : ℂ) * e (φ y) := by
      rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro y hy
      have hx_not : (y - u) / T ∉ Set.Ioo (0 : ℝ) 1 := fun hx => by
        rw [Set.mem_Ioo, lt_div_iff₀ hTp, div_lt_one hTp] at hx
        exact hy ⟨by linarith, by linarith⟩
      dsimp only [W]; rw [hw_supp _ hx_not, Complex.ofReal_zero, zero_mul]
    rw [hset, ← intervalIntegral.integral_of_le (by linarith : u ≤ u + T)]
  have hc_int : ∀ a b : ℝ, IntervalIntegrable (fun y => (W y : ℂ) * e (φ y)) volume a b := fun a b => by
    refine ((Complex.continuous_ofReal.comp (hW_sm 0).continuous).mul ?_).continuousOn.intervalIntegrable
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (hφ_sm 0).continuous))
  have hB_bds := scan_deriv_bounds hB hXp hTp hs hYu hYuT
  have hderiv_φ_at : ∀ y : ℝ, deriv φ y = deriv B y + Real.log k := fun y => by
    have h1 := ((hB 1).differentiable (by norm_num)).differentiableAt (x := y).hasDerivAt
    have h2 : HasDerivAt (fun x => x * Real.log k) (Real.log k) y := by
      simpa using (hasDerivAt_id y).mul_const (Real.log k)
    exact (h1.fun_add h2).deriv
  rcases hk_out with hk_lt | hk_gt
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hc_int u (u + Δ)) (hc_int (u + Δ) (u + T))
    rw [hint_full, ← hsplit]
    have hcap_bd : ‖∫ y in u..(u + Δ), (W y : ℂ) * e (φ y)‖ ≤ C_f 0 * T * X ^ (-(P + 1)) := by
      have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun y => (W y : ℂ) * e (φ y)) (by linarith : u ≤ u + Δ)
      have hm := intervalIntegral.integral_mono_on (by linarith : u ≤ u + Δ)
        ((hc_int u (u + Δ)).norm) (intervalIntegrable_const (μ := volume) (c := C_f 0 * X ^ (-(P + 1))))
        fun y hy => by
          dsimp only [e]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            show Complex.I * (φ y : ℂ) = (φ y : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          have hx_in : (y - u) / T ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (sub_nonneg.mpr hy.1) hTp.le, (div_le_one hTp).mpr (by linarith [hy.2, hΔT])⟩
          have hx_le : (y - u) / T ≤ Δ / T := div_le_div_of_nonneg_right (by linarith [hy.2]) hTp.le
          have h0 := hK0_le 0 (by omega) ((y - u) / T) hx_in
          rw [iteratedDeriv_zero, Nat.sub_zero] at h0
          have hm_le : ((y - u) / T) ^ m ≤ (Δ / T) ^ m := pow_le_pow_left₀ hx_in.1 hx_le m
          calc |W y| ≤ C_f 0 * ((y - u) / T) ^ m := h0
            _ ≤ C_f 0 * (Δ / T) ^ m := mul_le_mul_of_nonneg_left hm_le (hCf_pos 0).le
            _ ≤ C_f 0 * X ^ (-(P + 1)) := mul_le_mul_of_nonneg_left hΔTm_bd (hCf_pos 0).le
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hm
      calc ‖∫ y in u..(u + Δ), (W y : ℂ) * e (φ y)‖ ≤ Δ * (C_f 0 * X ^ (-(P + 1))) := hnorm.trans hm
        _ ≤ T * (C_f 0 * X ^ (-(P + 1))) :=
            mul_le_mul_of_nonneg_right hΔT (mul_nonneg (hCf_pos 0).le (Real.rpow_nonneg hXp.le _))
        _ = C_f 0 * T * X ^ (-(P + 1)) := by ring
    have hd_lo : ∀ y ∈ Set.Icc (u + Δ) (u + T), c₀ * Δ / X ≤ |deriv φ y| := fun y hy => by
      have hyJ : y ∈ Set.Icc u (u + T) := ⟨by linarith [hy.1], hy.2⟩
      have huJ : u ∈ Set.Icc u (u + T) := ⟨le_rfl, by linarith⟩
      have hdiff := (hB_bds.2.2.2 u huJ y hyJ hyJ.1).1
      have hlog : Real.log k < -deriv B u := by
        have := Real.log_lt_log hk_pos hk_lt
        rwa [Real.log_exp] at this
      have hneg : c₀ * Δ / X ≤ -deriv φ y := by
        rw [hderiv_φ_at y]
        have h5 : (5 / (28 * Real.pi * X)) * (y - u) = c₀ * (y - u) / X := by dsimp only [c₀]; ring
        rw [h5] at hdiff
        have hDelta : c₀ * Δ / X ≤ c₀ * (y - u) / X :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hy.1]) hc₀p.le) hXp.le
        linarith
      exact hneg.trans (neg_le_abs _)
    have h_uT_0 : ∀ j : ℕ, j ≤ N → |iteratedDeriv j W (u + T)| ≤ C_f j * 0 / Δ ^ j := fun j _ => by
      dsimp only [W]
      rw [W_iteratedDeriv_eq u T hTp w hw_smooth, add_sub_cancel_left, div_self hTp.ne',
        w_iteratedDeriv_eq_zero_of_not_mem hw_smooth hw_supp j 1 (fun h => h.2.ne rfl),
        zero_div, abs_zero, mul_zero, zero_div]
    have h_uΔ_bd : ∀ j : ℕ, j ≤ N → |iteratedDeriv j W (u + Δ)| ≤ C_f j * ((Δ / T) ^ m) / Δ ^ j := by
      intro j hj
      dsimp only [W]
      rw [W_iteratedDeriv_eq u T hTp w hw_smooth, add_sub_cancel_left]
      have hx_in : Δ / T ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hTp).mpr hΔT⟩
      have h0 := hK0_le j (by omega) (Δ / T) hx_in
      have hj_le_T : T ^ (m - j) * T ^ j = T ^ m := by rw [← pow_add, show m - j + j = m by omega]
      calc |iteratedDeriv j w (Δ / T) / T ^ j|
          = |iteratedDeriv j w (Δ / T)| / T ^ j := by rw [abs_div, abs_of_pos (pow_pos hTp j)]
        _ ≤ (C_f j * (Δ / T) ^ (m - j)) / T ^ j := div_le_div_of_nonneg_right h0 (by positivity)
        _ = C_f j * (Δ ^ (m - j) / (T ^ (m - j) * T ^ j)) := by rw [div_pow]; ring
        _ = C_f j * (Δ ^ (m - j) / T ^ m) := by rw [hj_le_T]
        _ = C_f j * ((Δ / T) ^ m) / Δ ^ j := by
            rw [div_pow]
            have hΔ_sp : Δ ^ m = Δ ^ (m - j) * Δ ^ j := by rw [← pow_add, show m - j + j = m by omega]
            rw [hΔ_sp]
            field_simp [hΔp.ne', hTp.ne']
    have hmain_bd := h_sub_ibp (u + Δ) (u + T) (u + Δ) (u + T) (by linarith) (by linarith)
      (Or.inl ⟨rfl, rfl⟩) (fun y hy => ⟨by linarith [hy.1], hy.2⟩) hd_lo h_uT_0 h_uΔ_bd
    calc ‖(∫ y in u..(u + Δ), (W y : ℂ) * e (φ y)) + ∫ y in (u + Δ)..(u + T), (W y : ℂ) * e (φ y)‖
        ≤ ‖∫ y in u..(u + Δ), (W y : ℂ) * e (φ y)‖ +
            ‖∫ y in (u + Δ)..(u + T), (W y : ℂ) * e (φ y)‖ := norm_add_le _ _
      _ ≤ C_f 0 * T * X ^ (-(P + 1)) + (K_sum + K_rem) * T * X ^ (-(P + 1)) := add_le_add hcap_bd hmain_bd
      _ ≤ C_ns * T * X ^ (-(P + 1)) := by
          have hC : C_f 0 + (K_sum + K_rem) ≤ C_ns := by dsimp only [C_ns]; linarith
          calc C_f 0 * T * X ^ (-(P + 1)) + (K_sum + K_rem) * T * X ^ (-(P + 1))
              = (C_f 0 + (K_sum + K_rem)) * (T * X ^ (-(P + 1))) := by ring
            _ ≤ C_ns * (T * X ^ (-(P + 1))) := mul_le_mul_of_nonneg_right hC (by positivity)
            _ = C_ns * T * X ^ (-(P + 1)) := by ring
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hc_int u (u + T - Δ)) (hc_int (u + T - Δ) (u + T))
    rw [hint_full, ← hsplit]
    have hcap_bd : ‖∫ y in (u + T - Δ)..(u + T), (W y : ℂ) * e (φ y)‖ ≤
        C_f 0 * T * X ^ (-(P + 1)) := by
      have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun y => (W y : ℂ) * e (φ y)) (by linarith : u + T - Δ ≤ u + T)
      have hm := intervalIntegral.integral_mono_on (by linarith : u + T - Δ ≤ u + T)
        ((hc_int (u + T - Δ) (u + T)).norm)
        (intervalIntegrable_const (μ := volume) (c := C_f 0 * X ^ (-(P + 1))))
        fun y hy => by
          dsimp only [e]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            show Complex.I * (φ y : ℂ) = (φ y : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          have hx_in : (y - u) / T ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith [hy.1, hΔT]) hTp.le, (div_le_one hTp).mpr (by linarith [hy.2])⟩
          have h1x_le : 1 - (y - u) / T ≤ Δ / T := by
            have : 1 - (y - u) / T = (u + T - y) / T := by field_simp [hTp.ne']; ring
            rw [this]
            exact div_le_div_of_nonneg_right (by linarith [hy.1]) hTp.le
          have h0 := hK1_le 0 (by omega) ((y - u) / T) hx_in
          rw [iteratedDeriv_zero, Nat.sub_zero] at h0
          have hm_le : (1 - (y - u) / T) ^ m ≤ (Δ / T) ^ m :=
            pow_le_pow_left₀ (sub_nonneg.mpr hx_in.2) h1x_le m
          calc |W y| ≤ C_f 0 * (1 - (y - u) / T) ^ m := h0
            _ ≤ C_f 0 * (Δ / T) ^ m := mul_le_mul_of_nonneg_left hm_le (hCf_pos 0).le
            _ ≤ C_f 0 * X ^ (-(P + 1)) := mul_le_mul_of_nonneg_left hΔTm_bd (hCf_pos 0).le
      rw [intervalIntegral.integral_const, show u + T - (u + T - Δ) = Δ by ring, smul_eq_mul] at hm
      calc ‖∫ y in (u + T - Δ)..(u + T), (W y : ℂ) * e (φ y)‖ ≤ Δ * (C_f 0 * X ^ (-(P + 1))) := hnorm.trans hm
        _ ≤ T * (C_f 0 * X ^ (-(P + 1))) :=
            mul_le_mul_of_nonneg_right hΔT (mul_nonneg (hCf_pos 0).le (Real.rpow_nonneg hXp.le _))
        _ = C_f 0 * T * X ^ (-(P + 1)) := by ring
    have hd_lo : ∀ y ∈ Set.Icc u (u + T - Δ), c₀ * Δ / X ≤ |deriv φ y| := fun y hy => by
      have hyJ : y ∈ Set.Icc u (u + T) := ⟨hy.1, by linarith [hy.2]⟩
      have huTJ : u + T ∈ Set.Icc u (u + T) := ⟨by linarith, le_rfl⟩
      have hdiff := (hB_bds.2.2.2 y hyJ (u + T) huTJ hyJ.2).1
      have hlog : -deriv B (u + T) < Real.log k := by
        have := Real.log_lt_log (Real.exp_pos _) hk_gt
        rwa [Real.log_exp] at this
      have hpos : c₀ * Δ / X ≤ deriv φ y := by
        rw [hderiv_φ_at y]
        have h5 : (5 / (28 * Real.pi * X)) * (u + T - y) = c₀ * (u + T - y) / X := by dsimp only [c₀]; ring
        rw [h5] at hdiff
        have hDelta : c₀ * Δ / X ≤ c₀ * (u + T - y) / X :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hy.2]) hc₀p.le) hXp.le
        linarith
      exact hpos.trans (le_abs_self _)
    have h_u_0 : ∀ j : ℕ, j ≤ N → |iteratedDeriv j W u| ≤ C_f j * 0 / Δ ^ j := fun j _ => by
      dsimp only [W]
      rw [W_iteratedDeriv_eq u T hTp w hw_smooth, sub_self, zero_div,
        w_iteratedDeriv_eq_zero_of_not_mem hw_smooth hw_supp j 0 (fun h => h.1.false),
        zero_div, abs_zero, mul_zero, zero_div]
    have h_uTΔ_bd : ∀ j : ℕ, j ≤ N → |iteratedDeriv j W (u + T - Δ)| ≤ C_f j * ((Δ / T) ^ m) / Δ ^ j := by
      intro j hj
      dsimp only [W]
      rw [W_iteratedDeriv_eq u T hTp w hw_smooth]
      have hx_eq : (u + T - Δ - u) / T = 1 - Δ / T := by field_simp [hTp.ne']; ring
      have hx_in : 1 - Δ / T ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr ((div_le_one hTp).mpr hΔT), by linarith [div_nonneg hΔp.le hTp.le]⟩
      have h0 := hK1_le j (by omega) (1 - Δ / T) hx_in
      rw [hx_eq]
      rw [show 1 - (1 - Δ / T) = Δ / T by ring] at h0
      have hj_le_T : T ^ (m - j) * T ^ j = T ^ m := by rw [← pow_add, show m - j + j = m by omega]
      calc |iteratedDeriv j w (1 - Δ / T) / T ^ j|
          = |iteratedDeriv j w (1 - Δ / T)| / T ^ j := by rw [abs_div, abs_of_pos (pow_pos hTp j)]
        _ ≤ (C_f j * (Δ / T) ^ (m - j)) / T ^ j := div_le_div_of_nonneg_right h0 (by positivity)
        _ = C_f j * (Δ ^ (m - j) / (T ^ (m - j) * T ^ j)) := by rw [div_pow]; ring
        _ = C_f j * (Δ ^ (m - j) / T ^ m) := by rw [hj_le_T]
        _ = C_f j * ((Δ / T) ^ m) / Δ ^ j := by
            rw [div_pow]
            have hΔ_sp : Δ ^ m = Δ ^ (m - j) * Δ ^ j := by rw [← pow_add, show m - j + j = m by omega]
            rw [hΔ_sp]
            field_simp [hΔp.ne', hTp.ne']
    have hmain_bd := h_sub_ibp u (u + T - Δ) (u + T - Δ) u (by linarith) (by linarith)
      (Or.inr ⟨rfl, rfl⟩) (fun y hy => ⟨hy.1, by linarith [hy.2]⟩) hd_lo h_u_0 h_uTΔ_bd
    calc ‖(∫ y in u..(u + T - Δ), (W y : ℂ) * e (φ y)) +
            ∫ y in (u + T - Δ)..(u + T), (W y : ℂ) * e (φ y)‖
        ≤ ‖∫ y in u..(u + T - Δ), (W y : ℂ) * e (φ y)‖ +
            ‖∫ y in (u + T - Δ)..(u + T), (W y : ℂ) * e (φ y)‖ := norm_add_le _ _
      _ ≤ (K_sum + K_rem) * T * X ^ (-(P + 1)) + C_f 0 * T * X ^ (-(P + 1)) := add_le_add hmain_bd hcap_bd
      _ ≤ C_ns * T * X ^ (-(P + 1)) := by
          have hC : C_f 0 + (K_sum + K_rem) ≤ C_ns := by dsimp only [C_ns]; linarith
          have hnn : 0 ≤ T * X ^ (-(P + 1)) := mul_nonneg hTp.le (Real.rpow_nonneg hXp.le _)
          calc (K_sum + K_rem) * T * X ^ (-(P + 1)) + C_f 0 * T * X ^ (-(P + 1))
              = (C_f 0 + (K_sum + K_rem)) * (T * X ^ (-(P + 1))) := by ring
            _ ≤ C_ns * (T * X ^ (-(P + 1))) := mul_le_mul_of_nonneg_right hC hnn
            _ = C_ns * T * X ^ (-(P + 1)) := by ring

end FullWindow
