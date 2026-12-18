import Mathlib
import Conjectures.BenGreen.U4Reflection
import Conjectures.BenGreen.U4Transfer.QuadLift
import Conjectures.BenGreen.U4Transfer.U4Transfer
import Conjectures.BenGreen.U4Transfer.U4ParamBounds
import Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge

/-!
# Step 2 Reflection Identities, Quadruple Bounds & Symmetrization (R01-R04)

Implements Blueprint Section 5.3 (R01-R04) in full:
- Wigner reality, Parseval bound, and Eq. (9) correlation-squared average (R01),
- Reflection-matrix triple and quadruple trace bounds (R02),
- Hermitian Cauchy-Schwarz power chain and quadruple density lower bound (R03),
- Skew-rank bound via `Conjectures.BenGreen.U4Reflection` yielding symmetric affine graphs (R04).
-/

open scoped BigOperators ComplexConjugate
open Finset

namespace Conjectures.BenGreen.U4Transfer.Steps1to3Reflect

noncomputable section

open Conjectures.BenGreen.U4Transfer
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.U4ParamBounds
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
open Conjectures.BenGreen.U4Transfer.MatrixExact (MatSpace)

/-! ## Section 2: Step 2 — Wigner Bounds, Reflection Quadruples & Symmetrization (R01-R04) -/

set_option maxHeartbeats 1000000 in
/-- R01: Wigner transform is real-valued (`star (wigner g m ξ) = wigner g m ξ`). -/
lemma wigner_star {p n : ℕ} [Fact p.Prime] (g : VSpace p n → ℂ) (m ξ : VSpace p n) :
    star (wigner g m ξ) = wigner g m ξ := by
  unfold wigner
  rw [star_mul', star_inv₀, star_pow, star_natCast, star_sum]
  congr 1
  let e : VSpace p n ≃ VSpace p n :=
    { toFun := fun x => 2 • m - x
      invFun := fun x => 2 • m - x
      left_inv := fun x => by simp [two_smul]
      right_inv := fun x => by simp [two_smul] }
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : 2 • m - e x = x := by simp [e, two_smul]
  have h2 : -(2 * dotV ξ (x - m)) = 2 * dotV ξ (e x - m) := by
    have hsub : e x - m = -(x - m) := by simp [e, two_smul]; abel
    rw [hsub, ← neg_one_smul (ZMod p) (x - m), dotV_smul_right]
    ring
  rw [star_mul', star_mul', star_star, ← eChar_neg, h1, h2]
  rw [mul_comm (star (g (2 • m - x))) (g x)]
  rfl

lemma wigner_eq_re {p n : ℕ} [Fact p.Prime] (g : VSpace p n → ℂ) (m ξ : VSpace p n) :
    wigner g m ξ = ((wigner g m ξ).re : ℂ) := by
  have h := wigner_star g m ξ
  rw [Complex.star_def, Complex.conj_eq_iff_re] at h
  exact h.symm

lemma wigner_norm_le_one {p n : ℕ} [Fact p.Prime] {g : VSpace p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (m ξ : VSpace p n) : ‖wigner g m ξ‖ ≤ 1 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hNpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp_pos) n
  unfold wigner
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hsum : ‖∑ x : VSpace p n, g (2 • m - x) * star (g x) * eChar p (2 * dotV ξ (x - m))‖ ≤
      (p : ℝ) ^ n := by
    refine le_trans (norm_sum_le _ _) ?_
    calc
      ∑ x : VSpace p n, ‖g (2 • m - x) * star (g x) * eChar p (2 * dotV ξ (x - m))‖
          ≤ ∑ _x : VSpace p n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [norm_mul, norm_mul, norm_star, eChar_norm, mul_one]
            exact mul_le_one₀ (hg _) (norm_nonneg _) (hg _)
      _ = (p : ℝ) ^ n := by simp [VSpace, ZMod.card]
  calc
    ((p : ℝ) ^ n)⁻¹ * ‖∑ x : VSpace p n, g (2 • m - x) * star (g x) * eChar p (2 * dotV ξ (x - m))‖
        ≤ ((p : ℝ) ^ n)⁻¹ * (p : ℝ) ^ n := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hNpos)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- R01 Parseval bound: `∑ ξ, ‖wigner g m ξ‖ ^ 2 <= 1` whenever `‖g‖ <= 1`. -/
lemma wigner_parseval_le_one {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {g : VSpace p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) (m : VSpace p n) :
    ∑ ξ : VSpace p n, ‖wigner g m ξ‖ ^ 2 ≤ 1 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hNpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp_pos) n
  have h2ne : (2 : ZMod p) ≠ 0 := Reflection.two_ne hp
  have hC : ((∑ ξ : VSpace p n, ‖wigner g m ξ‖ ^ 2 : ℝ) : ℂ) =
      ((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, (‖g (2 • m - x)‖ ^ 2 * ‖g x‖ ^ 2 : ℂ) := by
    push_cast
    have hterm : ∀ ξ : VSpace p n,
        (‖wigner g m ξ‖ : ℂ) ^ 2 =
          ((p : ℂ) ^ n)⁻¹ ^ 2 *
            ∑ x : VSpace p n, ∑ y : VSpace p n,
              (g (2 • m - x) * star (g x) * star (g (2 • m - y)) * g y) *
                eChar p (dotV ξ ((2 : ZMod p) • (x - y))) := by
      intro ξ
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      change wigner g m ξ * star (wigner g m ξ) = _
      unfold wigner
      rw [star_mul', star_inv₀, star_pow, star_natCast, star_sum]
      rw [mul_mul_mul_comm, ← sq, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [star_mul', star_mul', star_star, ← eChar_neg]
      have hph : eChar p (2 * dotV ξ (x - m)) * eChar p (-(2 * dotV ξ (y - m))) =
          eChar p (dotV ξ ((2 : ZMod p) • (x - y))) := by
        rw [← eChar_add]
        congr 1
        rw [dotV_smul_right, dotV_sub_right, dotV_sub_right, dotV_sub_right]
        ring
      calc
        g (2 • m - x) * star (g x) * eChar p (2 * dotV ξ (x - m)) *
            (star (g (2 • m - y)) * g y * eChar p (-(2 * dotV ξ (y - m))))
            = (g (2 • m - x) * star (g x) * star (g (2 • m - y)) * g y) *
                (eChar p (2 * dotV ξ (x - m)) * eChar p (-(2 * dotV ξ (y - m)))) := by ring
        _ = _ := by rw [hph]
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hswap :
        ∑ x : VSpace p n, ∑ ξ : VSpace p n, ∑ y : VSpace p n,
          (g (2 • m - x) * star (g x) * star (g (2 • m - y)) * g y) *
            eChar p (dotV ξ ((2 : ZMod p) • (x - y))) =
        ∑ x : VSpace p n, ∑ y : VSpace p n,
          (g (2 • m - x) * star (g x) * star (g (2 • m - y)) * g y) *
            ∑ ξ : VSpace p n, eChar p (dotV ξ ((2 : ZMod p) • (x - y))) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    rw [hswap]
    have hdiag : ∀ x : VSpace p n,
        ∑ y : VSpace p n,
          (g (2 • m - x) * star (g x) * star (g (2 • m - y)) * g y) *
            ∑ ξ : VSpace p n, eChar p (dotV ξ ((2 : ZMod p) • (x - y))) =
        (p : ℂ) ^ n * (‖g (2 • m - x)‖ ^ 2 * ‖g x‖ ^ 2 : ℂ) := by
      intro x
      simp_rw [sum_eChar_dotV]
      have hiff : ∀ y : VSpace p n, (2 : ZMod p) • (x - y) = 0 ↔ y = x := by
        intro y; constructor
        · intro h0
          have : x - y = 0 := by
            ext i
            have hi := congrFun h0 i
            simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
            exact (mul_eq_zero.mp hi).resolve_left h2ne
          exact (sub_eq_zero.mp this).symm
        · rintro rfl; simp
      simp_rw [hiff]
      rw [Finset.sum_eq_single x]
      · simp only [ite_true]
        have hn1 : g (2 • m - x) * star (g (2 • m - x)) = (‖g (2 • m - x)‖ : ℂ) ^ 2 := by
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
        have hn2 : g x * star (g x) = (‖g x‖ : ℂ) ^ 2 := by
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
        calc
          g (2 • m - x) * star (g x) * star (g (2 • m - x)) * g x * (p : ℂ) ^ n
              = (p : ℂ) ^ n * ((g (2 • m - x) * star (g (2 • m - x))) * (g x * star (g x))) := by ring
          _ = (p : ℂ) ^ n * ((‖g (2 • m - x)‖ : ℂ) ^ 2 * (‖g x‖ : ℂ) ^ 2) := by rw [hn1, hn2]
      · intro y _ hyx; simp [hyx]
      · intro hm; exact absurd (Finset.mem_univ x) hm
    simp_rw [hdiag]
    rw [← Finset.mul_sum]
    have hNc : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp_pos.ne')
    field_simp [hNc]
  have hR : ∑ ξ : VSpace p n, ‖wigner g m ξ‖ ^ 2 =
      ((p : ℝ) ^ n)⁻¹ * ∑ x : VSpace p n, ‖g (2 • m - x)‖ ^ 2 * ‖g x‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    push_cast at hC
    exact hC
  rw [hR]
  have hsum : ∑ x : VSpace p n, ‖g (2 • m - x)‖ ^ 2 * ‖g x‖ ^ 2 ≤ (p : ℝ) ^ n := by
    calc
      ∑ x : VSpace p n, ‖g (2 • m - x)‖ ^ 2 * ‖g x‖ ^ 2
          ≤ ∑ _x : VSpace p n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have h1 : ‖g (2 • m - x)‖ ^ 2 ≤ 1 := by
              simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hg (2 • m - x)) 2
            have h2 : ‖g x‖ ^ 2 ≤ 1 := by
              simpa using pow_le_pow_left₀ (norm_nonneg _) (hg x) 2
            exact mul_le_one₀ h1 (sq_nonneg _) h2
      _ = (p : ℝ) ^ n := by simp [VSpace, ZMod.card]
  calc
    ((p : ℝ) ^ n)⁻¹ * ∑ x : VSpace p n, ‖g (2 • m - x)‖ ^ 2 * ‖g x‖ ^ 2
        ≤ ((p : ℝ) ^ n)⁻¹ * (p : ℝ) ^ n := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hNpos)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- Eq. (9): Average of `wigner g m (M m + b)` over `m` equals squared quadratic correlation. -/
lemma avg_wigner_eq_corr_sq {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (g : VSpace p n → ℂ) (M : MatSpace p n)
    (hM : ∀ x y, dotV (M x) y = dotV (M y) x) (b : VSpace p n) :
    ((p : ℝ) ^ n)⁻¹ * ∑ m : VSpace p n, (wigner g m (M m + b)).re =
      ‖((p : ℂ) ^ n)⁻¹ *
        ∑ x : VSpace p n, g x * eChar p (-(dotV (M x) x / 2 + dotV b x))‖ ^ 2 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have h2ne : (2 : ZMod p) ≠ 0 := Reflection.two_ne hp
  let v : VSpace p n → ℂ := quadMod g M
  have hsum_C :
      ((p : ℂ) ^ n)⁻¹ * ∑ m : VSpace p n, wigner g m (M m + b) =
        (((‖((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, v x * eChar p (-dotV b x)‖ : ℝ) : ℂ) ^ 2) := by
    have hstep : ∀ m : VSpace p n, wigner g m (M m + b) = wigner v m b := fun m => by
      rw [add_comm]; exact (wigner_quadMod hp g M hM m b).symm
    simp_rw [hstep]
    unfold wigner
    rw [← Finset.mul_sum, ← mul_assoc, ← sq]
    let e : VSpace p n × VSpace p n ≃ VSpace p n × VSpace p n :=
      { toFun := fun mx => (2 • mx.1 - mx.2, mx.2)
        invFun := fun yx => ((2 : ZMod p)⁻¹ • (yx.1 + yx.2), yx.2)
        left_inv := fun ⟨m, x⟩ => by
          ext i
          · simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, two_smul, smul_eq_mul]
            have : m i + m i - x i + x i = 2 * m i := by ring
            rw [this, inv_mul_cancel_left₀ h2ne]
          · rfl
        right_inv := fun ⟨y, x⟩ => by
          ext i
          · simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, two_smul, smul_eq_mul]
            have : (2 : ZMod p)⁻¹ * (y i + x i) + (2 : ZMod p)⁻¹ * (y i + x i) =
                (2 : ZMod p) * ((2 : ZMod p)⁻¹ * (y i + x i)) := by ring
            rw [this, mul_inv_cancel_left₀ h2ne]; ring
          · rfl }
    have hbij :
        ∑ m : VSpace p n, ∑ x : VSpace p n,
          v (2 • m - x) * star (v x) * eChar p (2 * dotV b (x - m)) =
        ∑ y : VSpace p n, ∑ x : VSpace p n,
          (v y * eChar p (-dotV b y)) * star (v x * eChar p (-dotV b x)) := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun ⟨y, x⟩ _ => ?_
      have h1 : 2 • (e.symm (y, x)).1 - (e.symm (y, x)).2 = y := by
        simpa [e] using congrArg Prod.fst (e.right_inv (y, x))
      have h2 : 2 * dotV b ((e.symm (y, x)).2 - (e.symm (y, x)).1) = dotV b x - dotV b y := by
        simp only [e, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk]
        rw [dotV_sub_right, dotV_smul_right, dotV_add_right]
        field_simp [h2ne]; ring
      rw [h1, h2]
      change v y * star (v x) * eChar p (dotV b x - dotV b y) =
        v y * eChar p (-dotV b y) * star (v x * eChar p (-dotV b x))
      rw [star_mul', ← eChar_neg, neg_neg, sub_eq_add_neg, eChar_add]
      ring
    rw [hbij]
    have hfact :
        ∑ y : VSpace p n, ∑ x : VSpace p n,
          (v y * eChar p (-dotV b y)) * star (v x * eChar p (-dotV b x)) =
        (∑ y : VSpace p n, v y * eChar p (-dotV b y)) *
          star (∑ x : VSpace p n, v x * eChar p (-dotV b x)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by rw [star_sum, Finset.mul_sum]
    rw [hfact, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    change (((p : ℂ) ^ n)⁻¹ ^ 2) * _ =
      (((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, v x * eChar p (-dotV b x)) *
      star (((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, v x * eChar p (-dotV b x))
    rw [star_mul', star_inv₀, star_pow, Complex.star_def, Complex.conj_natCast]
    ring
  have hre := congrArg Complex.re hsum_C
  have hrew : ∀ x : VSpace p n,
      v x * eChar p (-dotV b x) = g x * eChar p (-(dotV (M x) x / 2 + dotV b x)) := fun x => by
    unfold v quadMod
    rw [mul_assoc, ← eChar_add]
    congr 2; ring
  simp_rw [hrew] at hre
  have hlhs : ((((p : ℂ) ^ n)⁻¹ * ∑ m : VSpace p n, wigner g m (M m + b)).re) =
      ((p : ℝ) ^ n)⁻¹ * ∑ m : VSpace p n, (wigner g m (M m + b)).re := by
    have hcast : ((p : ℂ) ^ n)⁻¹ = ((((p : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
  rw [← hlhs, hre]
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- R02: Explicit trace of a triple of reflection matrices `Reflection.R`. -/
lemma trace_triple_R {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (z x y : Reflection.P p n) :
    Matrix.trace (Reflection.R z * Reflection.R x * Reflection.R y) =
      eChar p (2 * (dotV z.2 (y.1 - x.1) + dotV x.2 (z.1 - y.1) + dotV y.2 (x.1 - z.1))) := by
  have h2ne : (2 : ZMod p) ≠ 0 := Reflection.two_ne hp
  rw [Matrix.trace, Matrix.mul_assoc]
  simp only [Matrix.diag_apply, Reflection.rowmul, Reflection.entry]
  let i0 : VSpace p n := z.1 - x.1 + y.1
  have hiff : ∀ i : VSpace p n,
      i = y.1 + y.1 - (x.1 + x.1 - (z.1 + z.1 - i)) ↔ i = i0 := by
    intro i; constructor
    · intro h
      have h2 : i + i = i0 + i0 := by
        have h' : i + (x.1 + x.1 - (z.1 + z.1 - i)) = y.1 + y.1 := eq_sub_iff_add_eq.mp h
        simp only [i0]
        abel_nf at h' ⊢
        linear_combination h'
      exact Reflection.dbl_inj hp h2
    · rintro rfl; simp only [i0]; abel
  simp_rw [hiff]
  rw [Finset.sum_eq_single i0]
  · simp only [ite_true]
    have hchi : ∀ (a v : VSpace p n), Reflection.chi a v = eChar p (dotV a v) := fun _ _ => by rw [eChar_std]; rfl
    rw [hchi, hchi, hchi, ← eChar_add, ← eChar_add]
    congr 1
    have h1 : i0 - (z.1 + z.1 - i0) = (2 : ZMod p) • (y.1 - x.1) := by
      ext k; simp [i0, two_mul]; ring
    have h2 : (z.1 + z.1 - i0) - (x.1 + x.1 - (z.1 + z.1 - i0)) = (2 : ZMod p) • (z.1 - y.1) := by
      ext k; simp [i0, two_mul]; ring
    have h3 : (x.1 + x.1 - (z.1 + z.1 - i0)) - i0 = (2 : ZMod p) • (x.1 - z.1) := by
      ext k; simp [i0, two_mul]; ring
    rw [h1, h2, h3, dotV_smul_right, dotV_smul_right, dotV_smul_right]
    ring
  · intro i _ hi; simp [hi]
  · intro hm; exact absurd (Finset.mem_univ i0) hm

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- R02: Norm bound on trace of 4 reflection matrices. -/
lemma trace_quad_R_norm_le {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (z1 z2 z3 z4 : Reflection.P p n) :
    ‖Matrix.trace (Reflection.R z1 * Reflection.R z2 * Reflection.R z3 * Reflection.R z4)‖ ≤
      if z1 + z3 = z2 + z4 then (p : ℝ) ^ n else 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨w, hw⟩ := Reflection.triple z1 z2 z3
  -- Notice `‖w‖ = 1` because `R z1 * R z2 * R z3 = w • R (z1 - z2 + z3)` and both sides have energy `N`.
  have hw_norm : ‖w‖ = 1 := by
    have hR_unit : ∀ a : Reflection.P p n, Reflection.R a * Reflection.R a = 1 := by
      intro a; ext i j
      rw [Reflection.rowmul, Reflection.entry, Matrix.one_apply]
      have hsub : a.1 + a.1 - (a.1 + a.1 - i) = i := by abel
      rw [hsub]
      by_cases hij : j = i
      · subst j; simp only [ite_true]
        rw [Reflection.chi, Reflection.chi, ← AddChar.map_add_eq_mul]
        have h0 : (∑ k, a.2 k * (i - (a.1 + a.1 - i)) k) +
            (∑ k, a.2 k * ((a.1 + a.1 - i) - i) k) = 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun k _ => by simp only [Pi.sub_apply, Pi.add_apply]; ring
        rw [h0, AddChar.map_zero_eq_one]
      · simp [hij, Ne.symm hij]
    have htr1 : Matrix.trace ((Reflection.R z1 * Reflection.R z2 * Reflection.R z3) *
        (Reflection.R z3 * Reflection.R z2 * Reflection.R z1)) = (p : ℂ) ^ n := by
      have hmul : (Reflection.R z1 * Reflection.R z2 * Reflection.R z3) *
          (Reflection.R z3 * Reflection.R z2 * Reflection.R z1) = 1 := by
        calc
          _ = Reflection.R z1 * Reflection.R z2 * (Reflection.R z3 * Reflection.R z3) *
                Reflection.R z2 * Reflection.R z1 := by simp [Matrix.mul_assoc]
          _ = Reflection.R z1 * (Reflection.R z2 * Reflection.R z2) * Reflection.R z1 := by
                rw [hR_unit, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = Reflection.R z1 * Reflection.R z1 := by rw [hR_unit, Matrix.mul_one]
          _ = 1 := hR_unit z1
      rw [hmul, Matrix.trace_one]; simp [VSpace, ZMod.card]
    have htr2 : Matrix.trace ((Reflection.R z1 * Reflection.R z2 * Reflection.R z3) *
        (Reflection.R z3 * Reflection.R z2 * Reflection.R z1)) = (‖w‖ ^ 2 : ℝ) * (p : ℂ) ^ n := by
      have hct : Reflection.R z3 * Reflection.R z2 * Reflection.R z1 =
          star w • Reflection.R (z1 - z2 + z3) := by
        have hr : ∀ z : Reflection.P p n, Matrix.conjTranspose (Reflection.R z) = Reflection.R z := by
          intro z; ext i j
          exact (Reflection.herm z j i).symm
        have he := congrArg Matrix.conjTranspose hw
        simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hr, Matrix.mul_assoc] using he
      rw [hw, hct, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        hR_unit, Matrix.trace_one]
      simp only [smul_eq_mul, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.cast_pow]
      rw [← mul_assoc, ← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
    have hEq := htr1.symm.trans htr2
    have hNc : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp_pos.ne')
    have hsq1 : ((‖w‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have : ((‖w‖ ^ 2 : ℝ) : ℂ) * (p : ℂ) ^ n = 1 * (p : ℂ) ^ n := by simpa using hEq.symm
      exact mul_right_cancel₀ hNc this
    have hsqR : ‖w‖ ^ 2 = 1 := by exact_mod_cast hsq1
    nlinarith [norm_nonneg w]
  rw [hw, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Reflection.trace_pair hp]
  have hiff : (z1 - z2 + z3 = z4) ↔ (z1 + z3 = z2 + z4) := by
    constructor <;> intro h <;> abel_nf at h ⊢ <;> linear_combination h
  simp only [hiff]
  split_ifs
  · rw [norm_mul, hw_norm, one_mul, norm_pow, Complex.norm_natCast]
  · simp

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- Elementary Cauchy-Schwarz chain for Hermitian matrix `A` and bounded vector `g` (`‖g‖ <= 1`):
    gives BOTH `u^4 * (|S|/N)^4 <= energy (A^2)` and `u^8 * (|S|/N)^8 <= energy (A^4)`. -/
lemma hermitian_power_chain {p n : ℕ} [Fact p.Prime]
    (A : Reflection.M p n) (hAherm : ∀ i j, A j i = star (A i j))
    (g : VSpace p n → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
    {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t * (p : ℝ) ^ n ≤ (∑ x : VSpace p n, ∑ y : VSpace p n, star (g x) * A x y * g y).re) :
    t ^ 4 ≤ Reflection.energy (A * A) ∧
    t ^ 8 ≤ Reflection.energy ((A * A) * (A * A)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hNpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp_pos) n
  have hg2 : ∑ x : VSpace p n, ‖g x‖ ^ 2 ≤ (p : ℝ) ^ n := by
    calc
      ∑ x : VSpace p n, ‖g x‖ ^ 2 ≤ ∑ _x : VSpace p n, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hg x) 2
      _ = (p : ℝ) ^ n := by simp [VSpace, ZMod.card]
  -- Step lemma: for any Hermitian `B`, `(⟨g, B g⟩.re)^2 <= N * ⟨g, B^2 g⟩.re`.
  have hquad_step : ∀ (B : Reflection.M p n), (∀ i j, B j i = star (B i j)) →
      ((∑ x : VSpace p n, ∑ y : VSpace p n, star (g x) * B x y * g y).re) ^ 2 ≤
        (p : ℝ) ^ n * (∑ x : VSpace p n, ‖∑ y : VSpace p n, B x y * g y‖ ^ 2) := by
    intro B _
    have hre_le :
        ((∑ x : VSpace p n, ∑ y : VSpace p n, star (g x) * B x y * g y).re) ^ 2 ≤
          ‖∑ x : VSpace p n, star (g x) * (∑ y : VSpace p n, B x y * g y)‖ ^ 2 := by
      have heq : (∑ x : VSpace p n, ∑ y : VSpace p n, star (g x) * B x y * g y) =
          ∑ x : VSpace p n, star (g x) * (∑ y : VSpace p n, B x y * g y) := by
        refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [heq]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    refine le_trans hre_le ?_
    calc
      ‖∑ x : VSpace p n, star (g x) * (∑ y : VSpace p n, B x y * g y)‖ ^ 2
          ≤ (∑ x : VSpace p n, ‖g x‖ * ‖∑ y : VSpace p n, B x y * g y‖) ^ 2 := by
            apply pow_le_pow_left₀ (norm_nonneg _)
            refine le_trans (norm_sum_le _ _) ?_
            exact Finset.sum_le_sum fun x _ => by rw [norm_mul, norm_star]
      _ ≤ (∑ x : VSpace p n, ‖g x‖ ^ 2) *
            (∑ x : VSpace p n, ‖∑ y : VSpace p n, B x y * g y‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (p : ℝ) ^ n * (∑ x : VSpace p n, ‖∑ y : VSpace p n, B x y * g y‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hg2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Step lemma: for Hermitian `B`, `∑ x, ‖(B g) x‖^2 = ⟨g, B^2 g⟩.re`.
  have hnorm_eq : ∀ (B : Reflection.M p n), (∀ i j, B j i = star (B i j)) →
      (∑ x : VSpace p n, ‖∑ y : VSpace p n, B x y * g y‖ ^ 2) =
        (∑ x : VSpace p n, ∑ y : VSpace p n, star (g x) * (B * B) x y * g y).re := by
    intro B hBherm
    have hC : ((∑ x : VSpace p n, ‖∑ y : VSpace p n, B x y * g y‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : VSpace p n, ∑ y : VSpace p n, star (g x) * (B * B) x y * g y := by
      push_cast
      have hterm : ∀ k : VSpace p n,
          (‖∑ y : VSpace p n, B k y * g y‖ : ℂ) ^ 2 =
            ∑ x : VSpace p n, ∑ y : VSpace p n, star (g x) * (B x k * B k y) * g y := by
        intro k
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        change (∑ y : VSpace p n, B k y * g y) * star (∑ x : VSpace p n, B k x * g x) = _
        rw [star_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [star_mul', ← hBherm]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    have := congrArg Complex.re hC
    exact this
  -- Step lemma: for any `B`, `∑ x, ‖(B g) x‖^2 <= N * energy B`.
  have hvec_energy : ∀ (B : Reflection.M p n),
      (∑ x : VSpace p n, ‖∑ y : VSpace p n, B x y * g y‖ ^ 2) ≤
        (p : ℝ) ^ n * Reflection.energy B := by
    intro B
    unfold Reflection.energy
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    calc
      ‖∑ y : VSpace p n, B x y * g y‖ ^ 2
          ≤ (∑ y : VSpace p n, ‖B x y‖ * ‖g y‖) ^ 2 := by
            apply pow_le_pow_left₀ (norm_nonneg _)
            refine le_trans (norm_sum_le _ _) ?_
            exact Finset.sum_le_sum fun y _ => by rw [norm_mul]
      _ ≤ (∑ y : VSpace p n, ‖B x y‖ ^ 2) * (∑ y : VSpace p n, ‖g y‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑ y : VSpace p n, ‖B x y‖ ^ 2) * (p : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left hg2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (p : ℝ) ^ n * ∑ y : VSpace p n, ‖B x y‖ ^ 2 := mul_comm _ _
  have hA2herm : ∀ i j, (A * A) j i = star ((A * A) i j) := by
    intro i j; rw [Matrix.mul_apply, Matrix.mul_apply, star_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [star_mul', ← hAherm, ← hAherm, mul_comm]
  have hA4herm : ∀ i j, ((A * A) * (A * A)) j i = star (((A * A) * (A * A)) i j) := by
    intro i j; rw [Matrix.mul_apply, Matrix.mul_apply, star_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [star_mul', ← hA2herm, ← hA2herm, mul_comm]
  let q2 : ℝ := ∑ x : VSpace p n, ‖∑ y : VSpace p n, A x y * g y‖ ^ 2
  let q4 : ℝ := ∑ x : VSpace p n, ‖∑ y : VSpace p n, (A * A) x y * g y‖ ^ 2
  have hq2_nn : 0 ≤ q2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq4_nn : 0 ≤ q4 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (t * (p : ℝ) ^ n) ^ 2 ≤ (p : ℝ) ^ n * q2 :=
    le_trans (pow_le_pow_left₀ (by positivity) ht 2) (hquad_step A hAherm)
  have h2 : q2 ^ 2 ≤ (p : ℝ) ^ n * q4 := by
    have := hquad_step (A * A) hA2herm
    rwa [← hnorm_eq A hAherm] at this
  have h3 : q4 ≤ (p : ℝ) ^ n * Reflection.energy (A * A) := hvec_energy (A * A)
  have hpow4 : t ^ 4 ≤ Reflection.energy (A * A) := by
    have hstep1 : (t * (p : ℝ) ^ n) ^ 4 ≤ ((p : ℝ) ^ n) ^ 2 * q2 ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h1 2
      simpa [← pow_mul, mul_pow, Nat.mul_assoc, Nat.reduceMul] using this
    have hstep2 : (t * (p : ℝ) ^ n) ^ 4 ≤ ((p : ℝ) ^ n) ^ 4 * Reflection.energy (A * A) := by
      calc
        (t * (p : ℝ) ^ n) ^ 4 ≤ ((p : ℝ) ^ n) ^ 2 * q2 ^ 2 := hstep1
        _ ≤ ((p : ℝ) ^ n) ^ 2 * ((p : ℝ) ^ n * q4) :=
              mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ ≤ ((p : ℝ) ^ n) ^ 2 * ((p : ℝ) ^ n * ((p : ℝ) ^ n * Reflection.energy (A * A))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (le_of_lt hNpos)) (sq_nonneg _)
        _ = ((p : ℝ) ^ n) ^ 4 * Reflection.energy (A * A) := by ring
    have hN4pos : 0 < ((p : ℝ) ^ n) ^ 4 := pow_pos hNpos 4
    nlinarith [show (t * (p : ℝ) ^ n) ^ 4 = ((p : ℝ) ^ n) ^ 4 * t ^ 4 by ring]
  have h4 : q4 ^ 2 ≤ (p : ℝ) ^ n * ((p : ℝ) ^ n * Reflection.energy ((A * A) * (A * A))) := by
    have ha := hquad_step ((A * A) * (A * A)) hA4herm
    rw [← hnorm_eq (A * A) hA2herm] at ha
    exact le_trans ha (mul_le_mul_of_nonneg_left (hvec_energy ((A * A) * (A * A))) (le_of_lt hNpos))
  have hpow8 : t ^ 8 ≤ Reflection.energy ((A * A) * (A * A)) := by
    have hstep1 : (t * (p : ℝ) ^ n) ^ 4 ≤ ((p : ℝ) ^ n) ^ 3 * q4 := by
      have hs := pow_le_pow_left₀ (by positivity) h1 2
      have : (t * (p : ℝ) ^ n) ^ 4 ≤ ((p : ℝ) ^ n) ^ 2 * q2 ^ 2 := by simpa [← pow_mul, mul_pow, Nat.mul_assoc, Nat.reduceMul] using hs
      calc
        (t * (p : ℝ) ^ n) ^ 4 ≤ ((p : ℝ) ^ n) ^ 2 * q2 ^ 2 := this
        _ ≤ ((p : ℝ) ^ n) ^ 2 * ((p : ℝ) ^ n * q4) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = ((p : ℝ) ^ n) ^ 3 * q4 := by ring
    have hstep2 : (t * (p : ℝ) ^ n) ^ 8 ≤ ((p : ℝ) ^ n) ^ 6 * q4 ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hstep1 2
      simpa [← pow_mul, mul_pow, Nat.mul_assoc, Nat.reduceMul] using this
    have hstep3 : (t * (p : ℝ) ^ n) ^ 8 ≤ ((p : ℝ) ^ n) ^ 8 * Reflection.energy ((A * A) * (A * A)) := by
      calc
        (t * (p : ℝ) ^ n) ^ 8 ≤ ((p : ℝ) ^ n) ^ 6 * q4 ^ 2 := hstep2
        _ ≤ ((p : ℝ) ^ n) ^ 6 * ((p : ℝ) ^ n * ((p : ℝ) ^ n * Reflection.energy ((A * A) * (A * A)))) :=
              mul_le_mul_of_nonneg_left h4 (pow_nonneg (le_of_lt hNpos) 6)
        _ = ((p : ℝ) ^ n) ^ 8 * Reflection.energy ((A * A) * (A * A)) := by ring
    have hN8pos : 0 < ((p : ℝ) ^ n) ^ 8 := pow_pos hNpos 8
    nlinarith [show (t * (p : ℝ) ^ n) ^ 8 = ((p : ℝ) ^ n) ^ 8 * t ^ 8 by ring]
  exact ⟨hpow4, hpow8⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- Sign-aligned reflection operator `A_S = blend S a` pairing with `g` gives `u * |S|`. -/
lemma blend_pairing_ge {p n : ℕ} [Fact p.Prime]
    (g : VSpace p n → ℂ) (S : Finset (Reflection.P p n))
    {u : ℝ} (hS : ∀ z ∈ S, u ≤ ‖wigner g z.1 z.2‖) :
    let a : Reflection.P p n → ℝ := fun z => if 0 ≤ (wigner g z.1 z.2).re then 1 else -1
    (∀ z ∈ S, |a z| ≤ 1) ∧
    (∀ i j, (Reflection.blend S a) j i = star ((Reflection.blend S a) i j)) ∧
    u * (S.card : ℝ) ≤
      (∑ x : VSpace p n, ∑ y : VSpace p n,
        star (g x) * (Reflection.blend S a) x y * g y).re := by
  intro a
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hNne : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp_pos.ne')
  refine ⟨?_, ?_, ?_⟩
  · intro z _; simp only [a]; split_ifs <;> norm_num
  · intro i j
    simp only [Reflection.blend, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      star_mul', star_inv₀, star_pow, Complex.star_def, Complex.conj_natCast, map_sum,
      map_mul, Complex.conj_ofReal, ← Reflection.herm]
  · have hpair :
        (∑ x : VSpace p n, ∑ y : VSpace p n,
          star (g x) * (Reflection.blend S a) x y * g y) =
        ∑ z ∈ S, (a z : ℂ) * wigner g z.1 z.2 := by
      simp only [Reflection.blend, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      have h1 : ∀ z : Reflection.P p n,
          ((p : ℂ) ^ n)⁻¹ * (∑ x : VSpace p n, ∑ y : VSpace p n,
            star (g x) * Reflection.R z x y * g y) = wigner g z.1 z.2 := by
        intro z
        unfold wigner
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (2 • z.1 - x)]
        · simp only [Reflection.R, Matrix.of_apply, ite_true]
          rw [eChar_std]
          unfold dotV
          ring
        · intro y _ hy; simp only [Reflection.R, Matrix.of_apply, if_neg hy, mul_zero, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      calc
        ∑ x : VSpace p n, ∑ y : VSpace p n,
            star (g x) * (((p : ℂ) ^ n)⁻¹ * ∑ z ∈ S, (a z : ℂ) * Reflection.R z x y) * g y
            = ((p : ℂ) ^ n)⁻¹ * ∑ z ∈ S, (a z : ℂ) *
                ∑ x : VSpace p n, ∑ y : VSpace p n, star (g x) * Reflection.R z x y * g y := by
              simp only [Finset.mul_sum, Finset.sum_mul]
              conv_lhs =>
                arg 2; ext x
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              refine Finset.sum_congr rfl fun x _ => ?_
              refine Finset.sum_congr rfl fun y _ => by ring
        _ = ∑ z ∈ S, (a z : ℂ) * wigner g z.1 z.2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [← h1 z]; ring
    rw [hpair, Complex.re_sum]
    calc
      u * (S.card : ℝ) = ∑ _z ∈ S, u := by simp [mul_comm]
      _ ≤ ∑ z ∈ S, ((a z : ℂ) * wigner g z.1 z.2).re := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hw := wigner_eq_re g z.1 z.2
            have hnorm : ‖wigner g z.1 z.2‖ = |(wigner g z.1 z.2).re| := by
              conv_lhs => rw [hw]
              simp [Complex.norm_real]
            have hre_eq : ((a z : ℂ) * wigner g z.1 z.2).re = |(wigner g z.1 z.2).re| := by
              rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
              simp only [a]
              split_ifs with hpos
              · rw [one_mul, abs_of_nonneg hpos]
              · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hpos)]
            rw [hre_eq, ← hnorm]
            exact hS z hz

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- R03: Any graph `{(h, Φ h) | h ∈ D}` with `‖wigner g h (Φ h)‖ >= u` has
    `exactQuadDensity D Φ >= (u * |D| / N) ^ 4`. -/
lemma reflection_quad_density_of_graph {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {g : VSpace p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (D : Finset (VSpace p n)) (Φ : VSpace p n → VSpace p n)
    {u : ℝ} (hu0 : 0 ≤ u)
    (hD : ∀ h ∈ D, u ≤ ‖wigner g h (Φ h)‖) :
    (u * ((D.card : ℝ) / (p : ℝ) ^ n)) ^ 4 ≤ exactQuadDensity D Φ := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hNpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp_pos) n
  let S : Finset (Reflection.P p n) := D.image (fun h => (h, Φ h))
  have hScard : S.card = D.card := by
    apply Finset.card_image_of_injOn
    intro x _ y _ hEq; exact congrArg Prod.fst hEq
  have hS : ∀ z ∈ S, u ≤ ‖wigner g z.1 z.2‖ := by
    intro z hz
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hz
    exact hD h hh
  obtain ⟨ha, hAherm, hpair⟩ := blend_pairing_ge g S hS
  let a : Reflection.P p n → ℝ := fun z => if 0 ≤ (wigner g z.1 z.2).re then 1 else -1
  let A : Reflection.M p n := Reflection.blend S a
  have ht : (u * ((D.card : ℝ) / (p : ℝ) ^ n)) * (p : ℝ) ^ n ≤
      (∑ x : VSpace p n, ∑ y : VSpace p n, star (g x) * A x y * g y).re := by
    have hmul : (u * ((D.card : ℝ) / (p : ℝ) ^ n)) * (p : ℝ) ^ n = u * (S.card : ℝ) := by
      rw [hScard, mul_assoc, div_mul_cancel₀ _ hNpos.ne']
    rw [hmul]; exact hpair
  have hE := (hermitian_power_chain A hAherm g hg (mul_nonneg hu0 (div_nonneg (Nat.cast_nonneg _) hNpos.le)) ht).1
  -- `energy (A * A) = (Matrix.trace (A * A * A * A)).re`.
  have hE_eq_tr : Reflection.energy (A * A) = (Matrix.trace (A * A * A * A)).re := by
    have hA2herm : ∀ i j, (A * A) j i = star ((A * A) i j) := by
      intro i j; rw [Matrix.mul_apply, Matrix.mul_apply, star_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [star_mul', ← hAherm, ← hAherm, mul_comm]
    have hC : (Reflection.energy (A * A) : ℂ) = Matrix.trace ((A * A) * (A * A)) := by
      unfold Reflection.energy
      push_cast
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hA2herm i j, Complex.star_def]
    have hre := congrArg Complex.re hC
    simpa [Complex.ofReal_re, Matrix.mul_assoc] using hre
  -- Bound `‖Matrix.trace (A * A * A * A)‖` by `exactQuadDensity D Φ`.
  have htr_le : (Matrix.trace (A * A * A * A)).re ≤ exactQuadDensity D Φ := by
    refine le_trans (Complex.re_le_norm _) ?_
    have hexpand :
        Matrix.trace (A * A * A * A) =
          (((p : ℂ) ^ n)⁻¹ ^ 4) *
            ∑ z1 ∈ S, ∑ z2 ∈ S, ∑ z3 ∈ S, ∑ z4 ∈ S,
              ((a z1 : ℂ) * (a z2 : ℂ) * (a z3 : ℂ) * (a z4 : ℂ)) *
                Matrix.trace (Reflection.R z1 * Reflection.R z2 * Reflection.R z3 * Reflection.R z4) := by
      simp only [A, Reflection.blend, Matrix.smul_mul, Matrix.sum_mul]
      simp only [Matrix.mul_smul, Matrix.mul_sum, Matrix.smul_mul, Matrix.sum_mul,
        Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z1 _ => ?_
      conv_lhs =>
        rw [Finset.sum_comm]
        arg 2; ext
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z2 _ => ?_
      refine Finset.sum_congr rfl fun z3 _ => ?_
      refine Finset.sum_congr rfl fun z4 _ => by ring
    rw [hexpand, norm_mul, norm_pow, norm_inv, norm_pow, Complex.norm_natCast]
    have hsum_le :
        ‖∑ z1 ∈ S, ∑ z2 ∈ S, ∑ z3 ∈ S, ∑ z4 ∈ S,
          ((a z1 : ℂ) * (a z2 : ℂ) * (a z3 : ℂ) * (a z4 : ℂ)) *
            Matrix.trace (Reflection.R z1 * Reflection.R z2 * Reflection.R z3 * Reflection.R z4)‖ ≤
        (p : ℝ) ^ n * (exactQuadCount D Φ : ℝ) := by
      have h1 :
          ‖∑ z1 ∈ S, ∑ z2 ∈ S, ∑ z3 ∈ S, ∑ z4 ∈ S,
            ((a z1 : ℂ) * (a z2 : ℂ) * (a z3 : ℂ) * (a z4 : ℂ)) *
              Matrix.trace (Reflection.R z1 * Reflection.R z2 * Reflection.R z3 * Reflection.R z4)‖ ≤
          ∑ z1 ∈ S, ∑ z2 ∈ S, ∑ z3 ∈ S, ∑ z4 ∈ S,
            (if z1 + z3 = z2 + z4 then (p : ℝ) ^ n else 0) := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun z1 hz1 => ?_)
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun z2 hz2 => ?_)
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun z3 hz3 => ?_)
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun z4 hz4 => ?_)
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Complex.norm_real, Complex.norm_real]
        have ha4 : ‖a z1‖ * ‖a z2‖ * ‖a z3‖ * ‖a z4‖ ≤ 1 := by
          simp only [Real.norm_eq_abs]
          exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (ha z1 hz1) (abs_nonneg _) (ha z2 hz2))
            (abs_nonneg _) (ha z3 hz3)) (abs_nonneg _) (ha z4 hz4)
        have htr := trace_quad_R_norm_le hp z1 z2 z3 z4
        calc
          ‖a z1‖ * ‖a z2‖ * ‖a z3‖ * ‖a z4‖ *
              ‖Matrix.trace (Reflection.R z1 * Reflection.R z2 * Reflection.R z3 * Reflection.R z4)‖
              ≤ 1 * ‖Matrix.trace (Reflection.R z1 * Reflection.R z2 * Reflection.R z3 * Reflection.R z4)‖ :=
                mul_le_mul_of_nonneg_right ha4 (norm_nonneg _)
          _ ≤ if z1 + z3 = z2 + z4 then (p : ℝ) ^ n else 0 := by simpa using htr
      refine le_trans h1 ?_
      -- Count additive quadruples in `S` = `exactQuadCount D Φ`.
      have hcount :
          (∑ z1 ∈ S, ∑ z2 ∈ S, ∑ z3 ∈ S, ∑ z4 ∈ S,
            if z1 + z3 = z2 + z4 then (1 : ℕ) else 0) = exactQuadCount D Φ := by
        let Q4 : Finset (Reflection.P p n × Reflection.P p n × Reflection.P p n × Reflection.P p n) :=
          (S ×ˢ S ×ˢ S ×ˢ S).filter (fun z => z.1 + z.2.2.1 = z.2.1 + z.2.2.2)
        have hlhs :
            (∑ z1 ∈ S, ∑ z2 ∈ S, ∑ z3 ∈ S, ∑ z4 ∈ S,
              if z1 + z3 = z2 + z4 then (1 : ℕ) else 0) = Q4.card := by
          rw [Finset.card_filter]
          simp only [Finset.sum_product]
        rw [hlhs]
        simp only [exactQuadCount, dif_pos (inferInstance : NeZero p)]
        refine Finset.card_bij (s := Q4) (fun z _ => (z.2.1.1, z.1.1 - z.2.1.1, z.2.2.1.1 - z.2.1.1))
          ?_ ?_ ?_
        · intro z hz
          simp only [Q4, Finset.mem_filter, Finset.mem_product] at hz
          rcases hz with ⟨⟨hz1, hz2, hz3, hz4⟩, hsum⟩
          obtain ⟨h1, hh1, heq1⟩ := Finset.mem_image.mp hz1
          obtain ⟨h2, hh2, heq2⟩ := Finset.mem_image.mp hz2
          obtain ⟨h3, hh3, heq3⟩ := Finset.mem_image.mp hz3
          obtain ⟨h4, hh4, heq4⟩ := Finset.mem_image.mp hz4
          have h1fst : z.1.1 = h1 := by rw [← heq1]
          have h2fst : z.2.1.1 = h2 := by rw [← heq2]
          have h3fst : z.2.2.1.1 = h3 := by rw [← heq3]
          have h4fst : z.2.2.2.1 = h4 := by rw [← heq4]
          have h1snd : z.1.2 = Φ h1 := by rw [← heq1]
          have h2snd : z.2.1.2 = Φ h2 := by rw [← heq2]
          have h3snd : z.2.2.1.2 = Φ h3 := by rw [← heq3]
          have h4snd : z.2.2.2.2 = Φ h4 := by rw [← heq4]
          have hpos : h1 + h3 = h2 + h4 := by
            have := congrArg Prod.fst hsum
            simpa [h1fst, h2fst, h3fst, h4fst] using this
          have hval : Φ h1 + Φ h3 = Φ h2 + Φ h4 := by
            have := congrArg Prod.snd hsum
            simpa [h1snd, h2snd, h3snd, h4snd] using this
          have h4eq : h2 + (h1 - h2) + (h3 - h2) = h4 := by
            abel_nf at hpos ⊢; linear_combination hpos
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1fst, h2fst, h3fst]
          refine ⟨hh2, ?_, ?_, ?_, ?_⟩
          · simpa [add_sub_cancel] using hh1
          · simpa [add_sub_cancel] using hh3
          · rw [h4eq]; exact hh4
          · rw [h4eq, add_sub_cancel, add_sub_cancel]; exact hval.symm
        · intro z hz z' hz' hEq
          simp only [Q4, Finset.mem_filter, Finset.mem_product] at hz hz'
          simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨h2, h1sub, h3sub⟩
          have h1 : z.1.1 = z'.1.1 := by
            have := congrArg (fun v => v + z.2.1.1) h1sub
            simpa [h2, sub_add_cancel] using this
          have h3 : z.2.2.1.1 = z'.2.2.1.1 := by
            have := congrArg (fun v => v + z.2.1.1) h3sub
            simpa [h2, sub_add_cancel] using this
          have h4 : z.2.2.2.1 = z'.2.2.2.1 := by
            have ha := congrArg Prod.fst hz.2
            have hb := congrArg Prod.fst hz'.2
            simp only [Prod.fst_add] at ha hb
            rw [h1, h2, h3] at ha
            exact add_left_cancel (ha.symm.trans hb)
          have hEqS : ∀ u v : Reflection.P p n, u ∈ S → v ∈ S → u.1 = v.1 → u = v := by
            intro u v hu hv h1eq
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv
            simp only at h1eq; subst h1eq; rfl
          exact Prod.ext (hEqS _ _ hz.1.1 hz'.1.1 h1)
            (Prod.ext (hEqS _ _ hz.1.2.1 hz'.1.2.1 h2)
              (Prod.ext (hEqS _ _ hz.1.2.2.1 hz'.1.2.2.1 h3)
                (hEqS _ _ hz.1.2.2.2 hz'.1.2.2.2 h4)))
        · intro xab hxab
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxab
          rcases hxab with ⟨hx, hxa, hxb, hxabD, hΦeq⟩
          let z1 : Reflection.P p n := (xab.1 + xab.2.1, Φ (xab.1 + xab.2.1))
          let z2 : Reflection.P p n := (xab.1, Φ xab.1)
          let z3 : Reflection.P p n := (xab.1 + xab.2.2, Φ (xab.1 + xab.2.2))
          let z4 : Reflection.P p n := (xab.1 + xab.2.1 + xab.2.2, Φ (xab.1 + xab.2.1 + xab.2.2))
          refine ⟨(z1, z2, z3, z4), ?_, ?_⟩
          · simp only [Q4, Finset.mem_filter, Finset.mem_product]
            refine ⟨⟨Finset.mem_image_of_mem _ hxa, Finset.mem_image_of_mem _ hx,
              Finset.mem_image_of_mem _ hxb, Finset.mem_image_of_mem _ hxabD⟩, ?_⟩
            apply Prod.ext
            · simp [z1, z2, z3, z4]; abel
            · simp [z1, z2, z3, z4]; exact hΦeq.symm
          · simp [z1, z2, z3]
      have hcast :
          (∑ z1 ∈ S, ∑ z2 ∈ S, ∑ z3 ∈ S, ∑ z4 ∈ S,
            if z1 + z3 = z2 + z4 then (p : ℝ) ^ n else 0) =
          (p : ℝ) ^ n * (exactQuadCount D Φ : ℝ) := by
        rw [← hcount]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z2 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z3 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z4 _ => by split_ifs <;> ring
      rw [hcast]
    unfold exactQuadDensity
    rw [le_div_iff₀ (pow_pos hNpos 3)]
    calc
      (((p : ℝ) ^ n)⁻¹ ^ 4 *
          ‖∑ z1 ∈ S, ∑ z2 ∈ S, ∑ z3 ∈ S, ∑ z4 ∈ S,
            ((a z1 : ℂ) * (a z2 : ℂ) * (a z3 : ℂ) * (a z4 : ℂ)) *
              Matrix.trace (Reflection.R z1 * Reflection.R z2 * Reflection.R z3 * Reflection.R z4)‖) *
          ((p : ℝ) ^ n) ^ 3
          ≤ (((p : ℝ) ^ n)⁻¹ ^ 4 * ((p : ℝ) ^ n * (exactQuadCount D Φ : ℝ))) * ((p : ℝ) ^ n) ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)
      _ = (exactQuadCount D Φ : ℝ) := by field_simp [ne_of_gt hNpos]
  exact le_trans hE (hE_eq_tr ▸ htr_le)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- R04: Any affine graph `{(h, L' h + a') | h ∈ D}` of density `>= α` with `‖wigner g‖ >= u`
    contains a SYMMETRIC affine subgraph `{(h, Q h + a) | h ∈ D'}` of density `>= u^8 * α^9`,
    proved via `Conjectures.BenGreen.U4Reflection`. -/
lemma symmetrize_affine_graph {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {g : VSpace p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (D : Finset (VSpace p n)) (L' : MatSpace p n) (a' : VSpace p n)
    {u α : ℝ} (hu0 : 0 < u) (hα0 : 0 < α)
    (hDcard : α * (p : ℝ) ^ n ≤ (D.card : ℝ))
    (hD : ∀ h ∈ D, u ≤ ‖wigner g h (L' h + a')‖) :
    ∃ (Q : MatSpace p n) (a : VSpace p n) (D' : Finset (VSpace p n)),
      (∀ x y, dotV (Q x) y = dotV (Q y) x) ∧
      D' ⊆ D ∧
      (∀ h ∈ D', L' h + a' = Q h + a) ∧
      u ^ 8 * α ^ 9 * (p : ℝ) ^ n ≤ (D'.card : ℝ) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hNpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp_pos) n
  have h2ne : (2 : ZMod p) ≠ 0 := Reflection.two_ne hp
  let S : Finset (Reflection.P p n) := D.image (fun h => (h, L' h + a'))
  have hScard : S.card = D.card := by
    apply Finset.card_image_of_injOn
    intro x _ y _ hEq; exact congrArg Prod.fst hEq
  have hS_nonempty : S.Nonempty := by
    have hDpos : 0 < D.card := by
      have : (0 : ℝ) < (D.card : ℝ) := lt_of_lt_of_le (by positivity) hDcard
      exact_mod_cast this
    exact (Finset.card_pos.mp hDpos).image _
  have hS_le_N : (S.card : ℝ) ≤ (p : ℝ) ^ n := by
    rw [hScard]
    have hle : D.card ≤ (Finset.univ : Finset (VSpace p n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    have hcard : ((Finset.univ : Finset (VSpace p n)).card : ℝ) = (p : ℝ) ^ n := by
      simp [VSpace, ZMod.card]
    rw [← hcard]; exact_mod_cast hle
  have hSS_le_N : (((S ×ˢ S).image (fun z => z.1 + z.2)).card : ℝ) ≤ 1 * (p : ℝ) ^ n := by
    rw [one_mul]
    have hsub : (S ×ˢ S).image (fun z => z.1 + z.2) ⊆
        Finset.univ.image (fun h : VSpace p n => (h, L' h + (a' + a'))) := by
      intro w hw
      obtain ⟨⟨z1, z2⟩, hz12, rfl⟩ := Finset.mem_image.mp hw
      rcases Finset.mem_product.mp hz12 with ⟨hz1, hz2⟩
      obtain ⟨h1, _, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨h2, _, rfl⟩ := Finset.mem_image.mp hz2
      refine Finset.mem_image.mpr ⟨h1 + h2, Finset.mem_univ _, ?_⟩
      apply Prod.ext
      · rfl
      · simp [map_add]; abel
    have hle : ((S ×ˢ S).image (fun z => z.1 + z.2)).card ≤
        (Finset.univ : Finset (VSpace p n)).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hcard : ((Finset.univ : Finset (VSpace p n)).card : ℝ) = (p : ℝ) ^ n := by
      simp [VSpace, ZMod.card]
    rw [← hcard]; exact_mod_cast hle
  have hS_wig : ∀ z ∈ S, u ≤ ‖wigner g z.1 z.2‖ := by
    intro z hz
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hz
    exact hD h hh
  obtain ⟨ha, hAherm, hpair⟩ := blend_pairing_ge g S hS_wig
  let a : Reflection.P p n → ℝ := fun z => if 0 ≤ (wigner g z.1 z.2).re then 1 else -1
  let A : Reflection.M p n := Reflection.blend S a
  have ht : (u * α) * (p : ℝ) ^ n ≤
      (∑ x : VSpace p n, ∑ y : VSpace p n, star (g x) * A x y * g y).re := by
    refine le_trans ?_ hpair
    rw [hScard]
    nlinarith [hDcard, hu0]
  have hA4_ge : (u * α) ^ 8 ≤ Reflection.energy ((A * A) * (A * A)) :=
    (hermitian_power_chain A hAherm g hg (by positivity) ht).2
  -- Skew-symmetric part `B = L' - transposeLinear L'`, rank `r' = finrank (range B)`.
  let B : MatSpace p n := L' - transposeLinear L'
  let r' : ℕ := Module.finrank (ZMod p) (LinearMap.range B)
  -- Bound `‖Matrix.trace (Reflection.R z * (A * A))‖ <= (p : ℝ) ^ (-(r' : ℝ) / 2)`.
  have htr_bound : ∀ z : Reflection.P p n,
      ‖Matrix.trace (Reflection.R z * (A * A))‖ ≤ (p : ℝ) ^ (-(r' : ℝ) / 2) := by
    intro z
    have htr_eq :
        Matrix.trace (Reflection.R z * (A * A)) =
          ((p : ℂ) ^ n)⁻¹ ^ 2 *
            ∑ h ∈ D, ∑ k ∈ D,
              ((a (h, L' h + a') : ℂ) * (a (k, L' k + a') : ℂ)) *
                Matrix.trace (Reflection.R z * Reflection.R (h, L' h + a') * Reflection.R (k, L' k + a')) := by
      simp only [A, Reflection.blend, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul,
        Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
      have himg : ∀ (F : Reflection.P p n → ℂ),
          ∑ w ∈ S, F w = ∑ h ∈ D, F (h, L' h + a') := fun F =>
        Finset.sum_image (fun x _ y _ hEq => congrArg Prod.fst hEq)
      rw [himg]
      simp_rw [himg]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      refine Finset.sum_congr rfl fun k _ => by simp only [Matrix.mul_assoc]; ring
    -- Factor `trace_triple_R` into `az h * bz k * eChar p (2 * dotV h (B k))`.
    let az : VSpace p n → ℂ := fun h =>
      if h ∈ D then
        (a (h, L' h + a') : ℂ) *
          eChar p (2 * (dotV (L' h + a') z.1 - dotV z.2 h + dotV a' h))
      else 0
    let bz : VSpace p n → ℂ := fun k =>
      if k ∈ D then
        (a (k, L' k + a') : ℂ) *
          eChar p (2 * (dotV z.2 k - dotV (L' k + a') z.1 - dotV a' k))
      else 0
    have haz_le : ∀ h, ‖az h‖ ≤ 1 := by
      intro h; simp only [az]
      split_ifs with hh
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, eChar_norm, mul_one]
        exact ha _ (Finset.mem_image_of_mem _ hh)
      · simp
    have hbz_le : ∀ k, ‖bz k‖ ≤ 1 := by
      intro k; simp only [bz]
      split_ifs with hk
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, eChar_norm, mul_one]
        exact ha _ (Finset.mem_image_of_mem _ hk)
      · simp
    have htr_fact :
        Matrix.trace (Reflection.R z * (A * A)) =
          ((p : ℂ) ^ n)⁻¹ ^ 2 *
            ∑ h : VSpace p n, az h * ∑ k : VSpace p n, bz k * eChar p (dotV h ((2 : ZMod p) • B k)) := by
      rw [htr_eq]
      congr 1
      have hterm : ∀ h k : VSpace p n,
          az h * (bz k * eChar p (dotV h ((2 : ZMod p) • B k))) =
            if h ∈ D ∧ k ∈ D then
              ((a (h, L' h + a') : ℂ) * (a (k, L' k + a') : ℂ)) *
                Matrix.trace (Reflection.R z * Reflection.R (h, L' h + a') * Reflection.R (k, L' k + a'))
            else 0 := by
        intro h k
        by_cases hh : h ∈ D <;> by_cases hk : k ∈ D
        · simp only [hh, hk, and_self, ite_true, az, bz, trace_triple_R hp]
          have hph :
              2 * (dotV (L' h + a') z.1 - dotV z.2 h + dotV a' h) +
              2 * (dotV z.2 k - dotV (L' k + a') z.1 - dotV a' k) +
              dotV h ((2 : ZMod p) • B k) =
              2 * (dotV z.2 (k - h) + dotV (L' h + a') (z.1 - k) + dotV (L' k + a') (h - z.1)) := by
            have hBk : dotV h (B k) = dotV (L' k) h - dotV (L' h) k := by
              simp only [B, LinearMap.sub_apply, dotV_sub_right, dotV_comm h (L' k),
                dotV_comm h (transposeLinear L' k), dotV_transposeLinear]
            rw [dotV_smul_right, hBk, dotV_sub_right, dotV_sub_right, dotV_sub_right,
              dotV_add_left, dotV_add_left, dotV_add_left, dotV_add_left,
              dotV_comm a' h, dotV_comm a' k]
            ring
          calc
            (a (h, L' h + a') : ℂ) * eChar p (2 * (dotV (L' h + a') z.1 - dotV z.2 h + dotV a' h)) *
                ((a (k, L' k + a') : ℂ) * eChar p (2 * (dotV z.2 k - dotV (L' k + a') z.1 - dotV a' k)) *
                  eChar p (dotV h ((2 : ZMod p) • B k)))
                = (a (h, L' h + a') : ℂ) * (a (k, L' k + a') : ℂ) *
                    (eChar p (2 * (dotV (L' h + a') z.1 - dotV z.2 h + dotV a' h)) *
                     eChar p (2 * (dotV z.2 k - dotV (L' k + a') z.1 - dotV a' k)) *
                     eChar p (dotV h ((2 : ZMod p) • B k))) := by ring
            _ = _ := by rw [← eChar_add, ← eChar_add, hph]
        · simp [hh, hk, az, bz]
        · simp [hh, hk, az, bz]
        · simp [hh, hk, az, bz]
      simp_rw [Finset.mul_sum, hterm]
      trans ∑ h ∈ D, ∑ k : VSpace p n, if h ∈ D ∧ k ∈ D then
          (a (h, L' h + a') : ℂ) * (a (k, L' k + a') : ℂ) *
          Matrix.trace (Reflection.R z * Reflection.R (h, L' h + a') * Reflection.R (k, L' k + a')) else 0
      · refine Finset.sum_congr rfl fun h hh => ?_
        simp only [hh, true_and, ← Finset.sum_filter]
        rw [show Finset.univ.filter (fun h : VSpace p n => h ∈ D) = D by ext; simp]
      · exact Finset.sum_subset (Finset.subset_univ D) (fun h _ hh => by simp [hh])
    -- Apply Cauchy-Schwarz in `h`, then character orthogonality!
    have hsq : ‖Matrix.trace (Reflection.R z * (A * A))‖ ^ 2 ≤ (p : ℝ) ^ (-(r' : ℝ)) := by
      rw [htr_fact, norm_mul, norm_pow, norm_inv, norm_pow, Complex.norm_natCast, mul_pow]
      have hcs :
          ‖∑ h : VSpace p n, az h * ∑ k : VSpace p n, bz k * eChar p (dotV h ((2 : ZMod p) • B k))‖ ^ 2 ≤
          (p : ℝ) ^ n * ∑ h : VSpace p n, ‖∑ k : VSpace p n, bz k * eChar p (dotV h ((2 : ZMod p) • B k))‖ ^ 2 := by
        calc
          _ ≤ (∑ h : VSpace p n, ‖az h‖ * ‖∑ k : VSpace p n, bz k * eChar p (dotV h ((2 : ZMod p) • B k))‖) ^ 2 := by
                apply pow_le_pow_left₀ (norm_nonneg _)
                refine le_trans (norm_sum_le _ _) ?_
                exact Finset.sum_le_sum fun h _ => by rw [norm_mul]
          _ ≤ (∑ h : VSpace p n, ‖az h‖ ^ 2) *
                (∑ h : VSpace p n, ‖∑ k : VSpace p n, bz k * eChar p (dotV h ((2 : ZMod p) • B k))‖ ^ 2) :=
                Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ ≤ (p : ℝ) ^ n * _ := by
                apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                calc
                  ∑ h : VSpace p n, ‖az h‖ ^ 2 ≤ ∑ _h : VSpace p n, (1 : ℝ) :=
                    Finset.sum_le_sum fun h _ => by simpa using pow_le_pow_left₀ (norm_nonneg _) (haz_le h) 2
                  _ = (p : ℝ) ^ n := by simp [VSpace, ZMod.card]
      -- Evaluate `∑ h, ‖∑ k, bz k * eChar p (dotV h (2 • B k))‖ ^ 2` via `sum_eChar_dotV`.
      have horth :
          ∑ h : VSpace p n, ‖∑ k : VSpace p n, bz k * eChar p (dotV h ((2 : ZMod p) • B k))‖ ^ 2 ≤
            ((p : ℝ) ^ n) ^ 3 * (p : ℝ) ^ (-(r' : ℝ)) := by
        have hC :
            ((∑ h : VSpace p n, ‖∑ k : VSpace p n, bz k * eChar p (dotV h ((2 : ZMod p) • B k))‖ ^ 2 : ℝ) : ℂ) =
            (p : ℂ) ^ n * ∑ k1 : VSpace p n, ∑ k2 : VSpace p n,
              if B (k1 - k2) = 0 then bz k1 * star (bz k2) else 0 := by
          push_cast
          have hterm : ∀ h : VSpace p n,
              (‖∑ k : VSpace p n, bz k * eChar p (dotV h ((2 : ZMod p) • B k))‖ : ℂ) ^ 2 =
              ∑ k1 : VSpace p n, ∑ k2 : VSpace p n,
                (bz k1 * star (bz k2)) * eChar p (dotV h ((2 : ZMod p) • B (k1 - k2))) := by
            intro h
            rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
            change (∑ k1, bz k1 * eChar p (dotV h ((2 : ZMod p) • B k1))) *
              star (∑ k2, bz k2 * eChar p (dotV h ((2 : ZMod p) • B k2))) = _
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k1 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k2 _ => ?_
            rw [star_mul', ← eChar_neg]
            have hph : eChar p (dotV h ((2 : ZMod p) • B k1)) * eChar p (-dotV h ((2 : ZMod p) • B k2)) =
                eChar p (dotV h ((2 : ZMod p) • B (k1 - k2))) := by
              rw [← eChar_add]; congr 1
              rw [map_sub, smul_sub, dotV_sub_right]; ring
            calc
              bz k1 * eChar p (dotV h ((2 : ZMod p) • B k1)) *
                  (star (bz k2) * eChar p (-dotV h ((2 : ZMod p) • B k2)))
                  = (bz k1 * star (bz k2)) *
                      (eChar p (dotV h ((2 : ZMod p) • B k1)) * eChar p (-dotV h ((2 : ZMod p) • B k2))) := by ring
              _ = _ := by rw [hph]
          simp_rw [hterm]
          rw [Finset.sum_comm]
          have hswap :
              ∑ k1 : VSpace p n, ∑ h : VSpace p n, ∑ k2 : VSpace p n,
                (bz k1 * star (bz k2)) * eChar p (dotV h ((2 : ZMod p) • B (k1 - k2))) =
              ∑ k1 : VSpace p n, ∑ k2 : VSpace p n,
                (bz k1 * star (bz k2)) * ∑ h : VSpace p n, eChar p (dotV h ((2 : ZMod p) • B (k1 - k2))) := by
            refine Finset.sum_congr rfl fun k1 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k2 _ => by rw [Finset.mul_sum]
          rw [hswap, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k2 _ => ?_
          rw [sum_eChar_dotV]
          have hiff : (2 : ZMod p) • B (k1 - k2) = 0 ↔ B (k1 - k2) = 0 := by
            constructor
            · intro h0; ext i
              have hi := congrFun h0 i
              simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
              exact (mul_eq_zero.mp hi).resolve_left h2ne
            · intro h0; rw [h0, smul_zero]
          simp only [hiff]
          split_ifs <;> ring
        have hre :
            ∑ h : VSpace p n, ‖∑ k : VSpace p n, bz k * eChar p (dotV h ((2 : ZMod p) • B k))‖ ^ 2 ≤
            (p : ℝ) ^ n * ∑ k1 : VSpace p n, ∑ k2 : VSpace p n,
              if B (k1 - k2) = 0 then (1 : ℝ) else 0 := by
          have h1 :
              ∑ h : VSpace p n, ‖∑ k : VSpace p n, bz k * eChar p (dotV h ((2 : ZMod p) • B k))‖ ^ 2 =
              ((p : ℝ) ^ n) * (∑ k1 : VSpace p n, ∑ k2 : VSpace p n,
                if B (k1 - k2) = 0 then bz k1 * star (bz k2) else 0).re := by
            have := congrArg Complex.re hC
            rw [Complex.ofReal_re, ← Complex.ofReal_natCast p, ← Complex.ofReal_pow, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
            exact this
          rw [h1]
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hNpos)
          refine le_trans (Complex.re_le_norm _) ?_
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k1 _ => ?_)
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k2 _ => ?_)
          split_ifs
          · rw [norm_mul, norm_star]
            exact mul_le_one₀ (hbz_le k1) (norm_nonneg _) (hbz_le k2)
          · simp
        -- Count pairs `(k1, k2)` with `B (k1 - k2) = 0` = `N * |ker B| = N^2 * p ^ (-r')`.
        have hker :
            (∑ k1 : VSpace p n, ∑ k2 : VSpace p n, if B (k1 - k2) = 0 then (1 : ℝ) else 0) =
              ((p : ℝ) ^ n) ^ 2 * (p : ℝ) ^ (-(r' : ℝ)) := by
          have hshift : ∀ k2 : VSpace p n,
              (∑ k1 : VSpace p n, if B (k1 - k2) = 0 then (1 : ℕ) else 0) =
                Fintype.card (LinearMap.ker B) := by
            intro k2
            rw [← Equiv.sum_comp (Equiv.addRight k2)]
            change (∑ k1 : VSpace p n, if B (k1 + k2 - k2) = 0 then (1 : ℕ) else 0) = _
            simp only [add_sub_cancel_right]
            rw [← Finset.card_filter]
            rw [Fintype.card_subtype]
            congr 1; ext d; simp [LinearMap.mem_ker]
          have hnat :
              (∑ k1 : VSpace p n, ∑ k2 : VSpace p n, if B (k1 - k2) = 0 then (1 : ℕ) else 0) =
                (p ^ n) * Fintype.card (LinearMap.ker B) := by
            rw [Finset.sum_comm]
            simp_rw [hshift]
            simp [VSpace, ZMod.card]
          have hcard_ker : Fintype.card (LinearMap.ker B) = p ^ Module.finrank (ZMod p) (LinearMap.ker B) := by
            have := Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker B)
            simpa [ZMod.card] using this
          have hrn : Module.finrank (ZMod p) (LinearMap.ker B) + r' = n := by
            have := LinearMap.finrank_range_add_finrank_ker B
            have hdim : Module.finrank (ZMod p) (VSpace p n) = n := by
              simp [VSpace, Module.finrank_fin_fun]
            omega
          have hreal :
              (∑ k1 : VSpace p n, ∑ k2 : VSpace p n, if B (k1 - k2) = 0 then (1 : ℝ) else 0) =
                ((p : ℝ) ^ n) * (p : ℝ) ^ Module.finrank (ZMod p) (LinearMap.ker B) := by
            have : ((∑ k1 : VSpace p n, ∑ k2 : VSpace p n, if B (k1 - k2) = 0 then (1 : ℕ) else 0 : ℕ) : ℝ) =
                ((p ^ n * Fintype.card (LinearMap.ker B) : ℕ) : ℝ) := by exact_mod_cast hnat
            rw [hcard_ker] at this
            push_cast at this
            exact this
          rw [hreal]
          have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
          have hpow : (p : ℝ) ^ Module.finrank (ZMod p) (LinearMap.ker B) =
              (p : ℝ) ^ n * (p : ℝ) ^ (-(r' : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hp0]
            congr 1
            have : (Module.finrank (ZMod p) (LinearMap.ker B) : ℝ) + (r' : ℝ) = (n : ℝ) := by
              exact_mod_cast hrn
            linarith
          rw [hpow]; ring
        refine le_trans hre ?_
        rw [hker]; ring_nf; exact le_rfl
      calc
        (((p : ℝ) ^ n)⁻¹ ^ 2) ^ 2 *
            ‖∑ h : VSpace p n, az h * ∑ k : VSpace p n, bz k * eChar p (dotV h ((2 : ZMod p) • B k))‖ ^ 2
            ≤ (((p : ℝ) ^ n)⁻¹ ^ 2) ^ 2 * ((p : ℝ) ^ n * (((p : ℝ) ^ n) ^ 3 * (p : ℝ) ^ (-(r' : ℝ)))) :=
              mul_le_mul_of_nonneg_left (le_trans hcs (mul_le_mul_of_nonneg_left horth (le_of_lt hNpos)))
                (by positivity)
        _ = (p : ℝ) ^ (-(r' : ℝ)) := by field_simp [ne_of_gt hNpos]
    have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
    have hsq_rhs : ((p : ℝ) ^ (-(r' : ℝ) / 2)) ^ 2 = (p : ℝ) ^ (-(r' : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp0)]
      congr 1; push_cast; ring
    have hnonneg : 0 ≤ (p : ℝ) ^ (-(r' : ℝ) / 2) := Real.rpow_nonneg (le_of_lt hp0) _
    nlinarith [sq_nonneg (‖Matrix.trace (Reflection.R z * (A * A))‖ - (p : ℝ) ^ (-(r' : ℝ) / 2)),
      norm_nonneg (Matrix.trace (Reflection.R z * (A * A)))]
  -- Invoke `Conjectures.BenGreen.U4Reflection` with `K = 1`, `Z = A * A`, `ε = p ^ (-r'/2)`.
  have hRefl := Conjectures.BenGreen.U4Reflection p hp n S 1 hS_nonempty hS_le_N le_rfl hSS_le_N
    a ha (A * A) ((p : ℝ) ^ (-(r' : ℝ) / 2))
    (Real.rpow_nonneg (by positivity) _) htr_bound
  have hA4_le : Reflection.energy ((A * A) * (A * A)) ≤ (p : ℝ) ^ (-(r' : ℝ)) := by
    have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
    have hsq_rhs : 1 * ((p : ℝ) ^ (-(r' : ℝ) / 2)) ^ 2 = (p : ℝ) ^ (-(r' : ℝ)) := by
      rw [one_mul, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp0)]
      congr 1; push_cast; ring
    change Reflection.energy (A * (A * A) * A) ≤ 1 * ((p : ℝ) ^ (-(r' : ℝ) / 2)) ^ 2 at hRefl
    simpa only [Matrix.mul_assoc, hsq_rhs] using hRefl
  have hpr'_ge : (u * α) ^ 8 ≤ (p : ℝ) ^ (-(r' : ℝ)) := le_trans hA4_ge hA4_le
  -- Symmetrize `L'` to `Q = symmetrizeLinear L'`; then `L' - Q = 2⁻¹ • B` has range size `p ^ r'`.
  let Q : MatSpace p n := symmetrizeLinear L'
  have hQ_symm : ∀ x y, dotV (Q x) y = dotV (Q y) x := symmetrizeLinear_symm L'
  have hLQ_eq : ∀ h : VSpace p n, L' h - Q h = (2 : ZMod p)⁻¹ • B h := by
    intro h; ext i
    simp only [Q, B, symmetrizeLinear, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp [h2ne]; ring
  let diffImg : Finset (VSpace p n) := D.image (fun h => L' h - Q h)
  have hdiffImg_card : (diffImg.card : ℝ) ≤ (p : ℝ) ^ r' := by
    have hsub : diffImg ⊆ (Finset.univ : Finset (LinearMap.range B)).image (fun v : LinearMap.range B => (2 : ZMod p)⁻¹ • (v : VSpace p n)) := by
      intro w hw
      obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_image.mpr ⟨⟨B h, ⟨h, rfl⟩⟩, Finset.mem_univ _, (hLQ_eq h).symm⟩
    have hle : diffImg.card ≤ Fintype.card (LinearMap.range B) :=
      le_trans (Finset.card_le_card hsub) (Finset.card_image_le.trans_eq Finset.card_univ)
    have hcard_range : Fintype.card (LinearMap.range B) = p ^ r' := by
      have := Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.range B)
      simpa [ZMod.card, r'] using this
    rw [hcard_range] at hle
    exact_mod_cast hle
  have hdiffImg_ne : diffImg.Nonempty := by
    have hDpos : 0 < D.card := by
      have : (0 : ℝ) < (D.card : ℝ) := lt_of_lt_of_le (by positivity) hDcard
      exact_mod_cast this
    exact (Finset.card_pos.mp hDpos).image _
  -- Pigeonhole over `v ∈ diffImg` to pick the largest fiber `D'`.
  have hsum_fib : (∑ v ∈ diffImg, ((D.filter (fun h => L' h - Q h = v)).card : ℝ)) = (D.card : ℝ) := by
    have hnat : (∑ v ∈ diffImg, (D.filter (fun h => L' h - Q h = v)).card) = D.card := by
      exact (Finset.card_eq_sum_card_fiberwise (f := fun h => L' h - Q h) (s := D) (t := diffImg)
        (fun h hh => Finset.mem_image_of_mem _ hh)).symm
    exact_mod_cast hnat
  obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image diffImg
    (fun v => ((D.filter (fun h => L' h - Q h = v)).card : ℝ)) hdiffImg_ne
  let D' : Finset (VSpace p n) := D.filter (fun h => L' h - Q h = v)
  have hD'_ge : (D.card : ℝ) ≤ (diffImg.card : ℝ) * (D'.card : ℝ) := by
    rw [← hsum_fib]
    calc
      ∑ w ∈ diffImg, ((D.filter (fun h => L' h - Q h = w)).card : ℝ)
          ≤ ∑ _w ∈ diffImg, (D'.card : ℝ) := Finset.sum_le_sum fun w hw => hv_max w hw
      _ = (diffImg.card : ℝ) * (D'.card : ℝ) := by simp
  refine ⟨Q, a' + v, D', hQ_symm, Finset.filter_subset _ _, ?_, ?_⟩
  · intro h hh
    have hv : L' h - Q h = v := (Finset.mem_filter.mp hh).2
    abel_nf at hv ⊢
    linear_combination hv
  · have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
    have hpr'_pos : (0 : ℝ) < (p : ℝ) ^ r' := pow_pos hp0 r'
    have hpr'_inv : ((p : ℝ) ^ r')⁻¹ = (p : ℝ) ^ (-(r' : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hp0), Real.rpow_natCast]
    have h1 : (D.card : ℝ) ≤ (p : ℝ) ^ r' * (D'.card : ℝ) :=
      le_trans hD'_ge (mul_le_mul_of_nonneg_right hdiffImg_card (Nat.cast_nonneg _))
    have h2 : (p : ℝ) ^ (-(r' : ℝ)) * (D.card : ℝ) ≤ (D'.card : ℝ) := by
      rw [← hpr'_inv]
      have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hpr'_pos))
      rwa [inv_mul_cancel_left₀ (ne_of_gt hpr'_pos)] at this
    calc
      u ^ 8 * α ^ 9 * (p : ℝ) ^ n
          = (u * α) ^ 8 * (α * (p : ℝ) ^ n) := by ring
      _ ≤ (p : ℝ) ^ (-(r' : ℝ)) * (D.card : ℝ) :=
            mul_le_mul hpr'_ge hDcard (by positivity) (Real.rpow_nonneg (le_of_lt hp0) _)
      _ ≤ (D'.card : ℝ) := h2


end

end Conjectures.BenGreen.U4Transfer.Steps1to3Reflect
