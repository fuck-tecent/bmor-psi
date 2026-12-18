import Mathlib
import Conjectures.ArxivProblems.CrossingPower.CrossingPowerGeometry
import Conjectures.ArxivProblems.CrossingPower.CharPPlanePrice

/-!
# General `2k`-Way Border Crossing Polygon Theorem (`CrossingPowerPolygonBorder`)

Milestone 3B downstream proof for `L-arxiv-problems-crossing-power-polygon-border`,
reusing the cached `Conjectures.ArxivProblems.CrossingPower.*` engine.
-/

noncomputable section
open scoped BigOperators Classical
open Filter Polynomial
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

namespace CharPTensorPrice.PolygonBorderTask
open CharPTensorPrice

/-- Exact square-root upper bound via `(1 - c δ + δ²/2)² - (1 - 2 c δ + δ²) = δ² (c - δ/2)² ≥ 0`. -/
lemma sqrt_wire_le {c δ : ℝ} (hc : c ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.sqrt (1 - 2 * c * δ + δ ^ 2) ≤ 1 - c * δ + δ ^ 2 / 2 := by
  have hrhs : 0 ≤ 1 - c * δ + δ ^ 2 / 2 := by nlinarith
  rw [Real.sqrt_le_left hrhs]
  have hdiff : (1 - c * δ + δ ^ 2 / 2) ^ 2 - (1 - 2 * c * δ + δ ^ 2) =
      δ ^ 2 * (c - δ / 2) ^ 2 := by ring
  nlinarith [sq_nonneg (δ * (c - δ / 2)), hdiff]

/-! ## 1. Infinite Field Extension and Elementary Log Growth Bound -/

/-- `RatFunc F` is infinite for every field `F` (including finite fields `GF(p)`). -/
lemma infinite_ratFunc (F : Type) [Field F] : Infinite (RatFunc F) := by
  have hpoly : Infinite (Polynomial F) := by
    refine Infinite.of_injective (fun n : ℕ => (Polynomial.X : Polynomial F) ^ n) ?_
    intro a b hab
    have hdeg := congrArg Polynomial.natDegree hab
    simpa [Polynomial.natDegree_X_pow] using hdeg
  exact Infinite.of_injective (algebraMap (Polynomial F) (RatFunc F))
    (IsFractionRing.injective (Polynomial F) (RatFunc F))

/-- Elementary bound `log(m * D + 1) ≤ 2 * √(D + 1) * √m` for `m ≥ 1`. -/
lemma log_linear_le_sqrt (D : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Real.log ((m * D + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((D : ℝ) + 1) * Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpos : (0 : ℝ) < ((m * D + 1 : ℕ) : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((m * D + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hpos
  have hlog_sqrt : Real.log (Real.sqrt ((m * D + 1 : ℕ) : ℝ)) ≤
      Real.sqrt ((m * D + 1 : ℕ) : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hsqrt_pos
  have hhalf : Real.log ((m * D + 1 : ℕ) : ℝ) =
      2 * Real.log (Real.sqrt ((m * D + 1 : ℕ) : ℝ)) := by
    rw [Real.log_sqrt hpos.le]
    ring
  have hle : ((m * D + 1 : ℕ) : ℝ) ≤ ((D : ℝ) + 1) * (m : ℝ) := by
    push_cast
    nlinarith
  have hsq : Real.sqrt ((m * D + 1 : ℕ) : ℝ) ≤
      Real.sqrt ((D : ℝ) + 1) * Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hle
  linarith

/-- If `a ≤ b + c * logb 2 (m * D + 1) / m` for all `m ≥ 1` with `c ≥ 0`, then `a ≤ b`. -/
lemma le_of_forall_logb_div_nat {a b c : ℝ} (hc : 0 ≤ c) (D : ℕ)
    (h : ∀ m : ℕ, 1 ≤ m → a ≤ b + c * Real.logb 2 ((m * D + 1 : ℕ) : ℝ) / (m : ℝ)) :
    a ≤ b := by
  by_contra hlt
  push Not at hlt
  set ε : ℝ := a - b
  have hε : 0 < ε := sub_pos.mpr hlt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := 2 * c * Real.sqrt ((D : ℝ) + 1) / Real.log 2
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  let m : ℕ := max 1 (Nat.ceil ((K / ε + 1) ^ 2))
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hstep := h m hm1
  have hlog := log_linear_le_sqrt D hm1
  have hlogb : Real.logb 2 ((m * D + 1 : ℕ) : ℝ) ≤
      (2 * Real.sqrt ((D : ℝ) + 1) * Real.sqrt (m : ℝ)) / Real.log 2 := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_right hlog hlog2.le
  have hbound : c * Real.logb 2 ((m * D + 1 : ℕ) : ℝ) / (m : ℝ) ≤ K / Real.sqrt (m : ℝ) := by
    have h1 : c * Real.logb 2 ((m * D + 1 : ℕ) : ℝ) ≤
        c * ((2 * Real.sqrt ((D : ℝ) + 1) * Real.sqrt (m : ℝ)) / Real.log 2) :=
      mul_le_mul_of_nonneg_left hlogb hc
    have h2 : c * ((2 * Real.sqrt ((D : ℝ) + 1) * Real.sqrt (m : ℝ)) / Real.log 2) / (m : ℝ) =
        K / Real.sqrt (m : ℝ) := by
      dsimp [K]
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      field_simp [hlog2.ne', hm_pos.ne', hsqrtm_pos.ne']
      nlinarith [hsq]
    exact (div_le_div_of_nonneg_right h1 hm_pos.le).trans_eq h2
  have hm_ge : (K / ε + 1) ^ 2 ≤ (m : ℝ) := by
    have hceil : (Nat.ceil ((K / ε + 1) ^ 2) : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 (Nat.ceil ((K / ε + 1) ^ 2)))
    exact (Nat.le_ceil _).trans hceil
  have hsqrtm_gt : K / ε < Real.sqrt (m : ℝ) := by
    have hnn : 0 ≤ K / ε + 1 := by positivity
    have hge : K / ε + 1 ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hm_ge
    linarith
  have hsmall : K / Real.sqrt (m : ℝ) < ε := by
    rw [div_lt_iff₀ hsqrtm_pos]
    have := (div_lt_iff₀ hε).mp hsqrtm_gt
    linarith
  linarith

/-! ## 2. Strassen–Lagrange Degeneration Elimination for `Price` -/

/-- For a product of `m` polynomials `X^d * C(t_i) + X^(d+1) * e_i`, the coefficient of
`X^(m * d)` equals `∏ i, t_i`. -/
lemma coeff_prod_degeneration {K : Type*} [CommRing K] {m d : ℕ}
    (t : Fin m → K) (e : Fin m → Polynomial K) :
    (∏ i : Fin m, (Polynomial.X ^ d * Polynomial.C (t i) + Polynomial.X ^ (d + 1) * e i)).coeff
        (m * d) = ∏ i : Fin m, t i := by
  have hfac : ∀ i : Fin m,
      Polynomial.X ^ d * Polynomial.C (t i) + Polynomial.X ^ (d + 1) * e i =
        Polynomial.X ^ d * (Polynomial.C (t i) + Polynomial.X * e i) := by
    intro i
    rw [pow_succ, mul_assoc, mul_add]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, mul_comm d m]
  have hcoeff := Polynomial.coeff_X_pow_mul
    (∏ i : Fin m, (Polynomial.C (t i) + Polynomial.X * e i)) (m * d) 0
  rw [zero_add] at hcoeff
  rw [hcoeff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- **Strassen–Lagrange Degeneration Elimination Theorem**:
If `P(X) = X^d · T + X^(d+1) · E(X)` over `Polynomial F`, and over an infinite extension
`K` (with `ι : F →+* K`) every specialized tensor `U(c) = P(c)` has `Price` at most `B`,
then `T` itself (base-changed to `K`) has `Price` at most `B` — with **zero** extra loss. -/
theorem price_le_of_poly_degeneration
    {F K S X I : Type} [Field F] [Field K] [Infinite K]
    [Fintype X] [Finite I]
    (ι : F →+* K) (q : Price K S)
    (L : Layout S X) (g : I → S) (hg : L.supp ⊆ Set.range g)
    (T : X → F) (E P : X → Polynomial F) (d : ℕ)
    (hdeg : ∀ x, Polynomial.X ^ d * Polynomial.C (T x) + Polynomial.X ^ (d + 1) * E x = P x)
    (B : ℝ)
    (hB : ∀ c : K, q (Raw.of L (fun x => (P x).eval₂ ι c)).obj ≤ B) :
    q (Raw.of L (fun x => ι (T x))).obj ≤ B := by
  let D : ℕ := Finset.univ.sup (fun x : X => (P x).natDegree)
  refine le_of_forall_logb_div_nat (q.width_nonneg g) D ?_
  intro m hm
  let M : ℕ := m * D + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
  -- Choose `M` distinct evaluation points in the infinite field `K`
  let c : Fin M ↪ K :=
    (⟨Fin.val, Fin.val_injective⟩ : Fin M ↪ ℕ).trans (Infinite.natEmbedding K)
  let T_K : X → K := fun x => ι (T x)
  let U_K : K → X → K := fun a x => (P x).eval₂ ι a
  let coeffLag : Fin M → K := fun α =>
    (Lagrange.basis (Finset.univ : Finset (Fin M)) c α).coeff (m * d)
  let term : Fin M → (Fin m → X) → K := fun α y =>
    coeffLag α * tpi (fun _ : Fin m => U_K (c α)) y
  -- Pointwise identity: `T_K^(⊗ m) = ∑ α, coeffLag α • (U_K (c α))^(⊗ m)`
  have hsum : (∑ α : Fin M, term α) = tpi (fun _ : Fin m => T_K) := by
    funext y
    let f : Polynomial K := ∏ i : Fin m, (P (y i)).map ι
    have hf_deg_nat : f.natDegree ≤ m * D := by
      refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
      have hle : ∑ i : Fin m, ((P (y i)).map ι).natDegree ≤ ∑ _i : Fin m, D := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Polynomial.natDegree_map_le.trans
          (Finset.le_sup (f := fun x : X => (P x).natDegree) (Finset.mem_univ (y i)))
      simpa using hle
    have hf_deg : f.degree < ((Finset.univ : Finset (Fin M)).card : WithBot ℕ) := by
      have hcard : (Finset.univ : Finset (Fin M)).card = M := Fintype.card_fin M
      rw [hcard]
      refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hf_deg_nat)
    have hinterp := Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin M)))
      (v := c) (f := f) (c.injective.injOn) hf_deg
    have hcoeff_eq := congrArg (fun p : Polynomial K => p.coeff (m * d)) hinterp
    rw [Lagrange.interpolate_apply] at hcoeff_eq
    have hsum_coeff :
        (∑ i : Fin M, Polynomial.C (Polynomial.eval (c i) f) *
            Lagrange.basis (Finset.univ : Finset (Fin M)) c i).coeff (m * d) =
          ∑ i : Fin M, (Polynomial.C (Polynomial.eval (c i) f) *
            Lagrange.basis (Finset.univ : Finset (Fin M)) c i).coeff (m * d) := by
      simpa only [Polynomial.lcoeff_apply] using
        (map_sum (Polynomial.lcoeff K (m * d))
          (fun i : Fin M => Polynomial.C (Polynomial.eval (c i) f) *
            Lagrange.basis (Finset.univ : Finset (Fin M)) c i) Finset.univ)
    rw [hsum_coeff] at hcoeff_eq
    have hcoeff_lhs : f.coeff (m * d) = tpi (fun _ : Fin m => T_K) y := by
      have hmap : ∀ i : Fin m,
          (P (y i)).map ι =
            Polynomial.X ^ d * Polynomial.C (T_K (y i)) +
              Polynomial.X ^ (d + 1) * (E (y i)).map ι := by
        intro i
        rw [← hdeg (y i)]
        simp [T_K, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C]
      change (∏ i : Fin m, (P (y i)).map ι).coeff (m * d) = ∏ i : Fin m, T_K (y i)
      simp_rw [hmap]
      exact coeff_prod_degeneration (fun i => T_K (y i)) (fun i => (E (y i)).map ι)
    rw [hcoeff_lhs] at hcoeff_eq
    rw [Finset.sum_apply, hcoeff_eq]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Polynomial.coeff_C_mul]
    have heval : Polynomial.eval (c α) f = tpi (fun _ : Fin m => U_K (c α)) y := by
      change Polynomial.eval (c α) (∏ i : Fin m, (P (y i)).map ι) =
        ∏ i : Fin m, (P (y i)).eval₂ ι (c α)
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Polynomial.eval_map]
    rw [heval, mul_comm]
  -- Apply `q.summation` on `L.pow m`
  have hsupp_pow : (L.pow m).supp ⊆ Set.range g := (L.supp_pow m).trans hg
  obtain ⟨α, hα⟩ := q.summation (L.pow m) term g hsupp_pow
  rw [hsum] at hα
  -- Relate LHS to `m * q(T_K)`
  have hlhs_pow : q (Raw.of (L.pow m) (tpi (fun _ : Fin m => T_K))).obj =
      (m : ℝ) * q (Raw.of L T_K).obj := by
    have hraw : Raw.of (L.pow m) (tpi (fun _ : Fin m => T_K)) = (Raw.of L T_K).power m := rfl
    rw [hraw, Raw.power_obj, q.pow]
  -- Drop scalar `coeffLag α` via `res_scalar` and relate RHS to `m * q(U_K (c α))`
  have hterm_le : q (Raw.of (L.pow m) (term α)).obj ≤ (m : ℝ) * B := by
    have hres : (Raw.of (L.pow m) (tpi (fun _ : Fin m => U_K (c α)))).obj.Res
        (Raw.of (L.pow m) (term α)).obj :=
      res_scalar (L.pow m) (tpi (fun _ : Fin m => U_K (c α))) (coeffLag α)
    have h1 := q.res hres
    have hraw : Raw.of (L.pow m) (tpi (fun _ : Fin m => U_K (c α))) =
        (Raw.of L (U_K (c α))).power m := rfl
    rw [hraw, Raw.power_obj, q.pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hB (c α)) (Nat.cast_nonneg m))
  rw [hlhs_pow] at hα
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hbitsM : bits (Fin M) = Real.logb 2 ((m * D + 1 : ℕ) : ℝ) := by
    simp [bits, M]
  rw [hbitsM] at hα
  have hcomb : (m : ℝ) * q (Raw.of L T_K).obj ≤
      (m : ℝ) * B + q.width g * Real.logb 2 ((m * D + 1 : ℕ) : ℝ) :=
    hα.trans (add_le_add hterm_le le_rfl)
  have hdiv := div_le_div_of_nonneg_right hcomb hm_pos.le
  rw [mul_div_cancel_left₀ _ hm_pos.ne', add_div, mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv
  exact hdiv

/-! ## 1. Regular `2k`-gon Geometry and Trigonometric Telescoping -/

/-- Vertex `j` of the regular `2k`-gon inscribed in the unit circle of `Tensor.Plane`. -/
def reg2kSites (k : ℕ) (j : Fin (2 * k)) : Tensor.Plane :=
  !₂[Real.cos ((j.1 : ℝ) * Real.pi / (k : ℝ)), Real.sin ((j.1 : ℝ) * Real.pi / (k : ℝ))]

/-- Relay point at radius `δ` and angle `ψ`. -/
def polarPoint (δ ψ : ℝ) : Tensor.Plane :=
  !₂[δ * Real.cos ψ, δ * Real.sin ψ]

/-- Exact chord length between two points on the unit circle. -/
lemma dist_unit_circle (θ φ : ℝ) :
    dist (!₂[Real.cos θ, Real.sin θ] : Tensor.Plane) !₂[Real.cos φ, Real.sin φ] =
      2 * |Real.sin ((θ - φ) / 2)| := by
  rw [dist_plane]
  have h1 : (Real.cos θ - Real.cos φ) ^ 2 + (Real.sin θ - Real.sin φ) ^ 2 =
      (2 * Real.sin ((θ - φ) / 2)) ^ 2 := by
    have hc1 := Real.cos_sq_add_sin_sq θ
    have hc2 := Real.cos_sq_add_sin_sq φ
    have hsub := Real.cos_sub θ φ
    have hdbl : Real.cos (θ - φ) = 1 - 2 * Real.sin ((θ - φ) / 2) ^ 2 := by
      have h2 := Real.cos_two_mul ((θ - φ) / 2)
      have hsc := Real.cos_sq_add_sin_sq ((θ - φ) / 2)
      have harg : 2 * ((θ - φ) / 2) = θ - φ := by ring
      rw [harg] at h2
      linarith
    nlinarith [hc1, hc2, hsub, hdbl]
  rw [h1, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Distance from a unit-circle point `e^{iθ}` to `δ e^{iψ}`. -/
lemma dist_unit_to_polar (θ δ ψ : ℝ) :
    dist (!₂[Real.cos θ, Real.sin θ] : Tensor.Plane) (polarPoint δ ψ) =
      Real.sqrt (1 - 2 * Real.cos (θ - ψ) * δ + δ ^ 2) := by
  rw [polarPoint, dist_plane]
  congr 1
  have hc1 := Real.cos_sq_add_sin_sq θ
  have hc2 := Real.cos_sq_add_sin_sq ψ
  have hsub := Real.cos_sub θ ψ
  calc (Real.cos θ - δ * Real.cos ψ) ^ 2 + (Real.sin θ - δ * Real.sin ψ) ^ 2
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) -
          2 * (Real.cos θ * Real.cos ψ + Real.sin θ * Real.sin ψ) * δ +
          δ ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
    _ = 1 - 2 * Real.cos (θ - ψ) * δ + δ ^ 2 := by rw [hc1, hc2, ← hsub]; ring

/-- Distance between antipodal relays `δ e^{iψ}` and `-δ e^{iψ}` equals `2 δ` for `δ ≥ 0`. -/
lemma dist_polar_antipodal {δ : ℝ} (hδ : 0 ≤ δ) (ψ : ℝ) :
    dist (polarPoint δ ψ) (polarPoint (-δ) ψ) = 2 * δ := by
  rw [polarPoint, polarPoint, dist_plane]
  have hsq : (δ * Real.cos ψ - -δ * Real.cos ψ) ^ 2 +
      (δ * Real.sin ψ - -δ * Real.sin ψ) ^ 2 = (2 * δ) ^ 2 := by
    have hc := Real.cos_sq_add_sin_sq ψ
    nlinarith
  rw [hsq, Real.sqrt_sq (by linarith)]

/-- Consecutive side length of the regular `2k`-gon equals `2 sin(π / (2k))`. -/
lemma dist_reg2k_succ {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 * k)) :
    dist (reg2kSites k j) (reg2kSites k ⟨(j.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) =
      2 * Real.sin (Real.pi / (2 * (k : ℝ))) := by
  unfold reg2kSites
  rw [dist_unit_circle]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have harg_pos : 0 < Real.pi / (2 * (k : ℝ)) := by positivity
  have harg_le : Real.pi / (2 * (k : ℝ)) ≤ Real.pi / 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hsin_nn : 0 ≤ Real.sin (Real.pi / (2 * (k : ℝ))) :=
    Real.sin_nonneg_of_nonneg_of_le_pi harg_pos.le (by linarith [Real.pi_pos])
  by_cases hlast : j.1 + 1 < 2 * k
  · dsimp only
    rw [Nat.mod_eq_of_lt hlast]
    have hdiff : ((j.1 : ℝ) * Real.pi / (k : ℝ) - ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (k : ℝ)) / 2 =
        -(Real.pi / (2 * (k : ℝ))) := by
      push_cast
      field_simp [hk_pos.ne']
      ring
    rw [hdiff, Real.sin_neg, abs_neg, abs_of_nonneg hsin_nn]
  · have hj : j.1 + 1 = 2 * k := by omega
    dsimp only
    rw [hj, Nat.mod_self]
    have hdiff : ((j.1 : ℝ) * Real.pi / (k : ℝ) - ((0 : ℕ) : ℝ) * Real.pi / (k : ℝ)) / 2 =
        Real.pi - Real.pi / (2 * (k : ℝ)) := by
      have hjR : (j.1 : ℝ) = 2 * (k : ℝ) - 1 := by
        have : (j.1 : ℝ) + 1 = 2 * (k : ℝ) := by exact_mod_cast hj
        linarith
      rw [hjR]
      push_cast
      field_simp [hk_pos.ne']
      ring
    rw [hdiff, Real.sin_pi_sub, abs_of_nonneg hsin_nn]

/-- Diameter length of the regular `2k`-gon equals `2`. -/
lemma dist_reg2k_diag {k : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    dist (reg2kSites k ⟨j.1, by omega⟩) (reg2kSites k ⟨j.1 + k, by omega⟩) = 2 := by
  unfold reg2kSites
  rw [dist_unit_circle]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hdiff : ((j.1 : ℝ) * Real.pi / (k : ℝ) - ((j.1 + k : ℕ) : ℝ) * Real.pi / (k : ℝ)) / 2 =
      -(Real.pi / 2) := by
    push_cast
    field_simp [hk_pos.ne']
    ring
  rw [hdiff, Real.sin_neg, abs_neg, Real.sin_pi_div_two]
  norm_num

/-- Exact trigonometric telescoping sum:
`∑ m : Fin k, sin((2m + 1) π / (2k)) = 1 / sin(π / (2k))`. -/
lemma sum_sin_half_circle {k : ℕ} (hk : 1 ≤ k) :
    (∑ m : Fin k, Real.sin ((2 * (m.1 : ℝ) + 1) * Real.pi / (2 * (k : ℝ)))) =
      1 / Real.sin (Real.pi / (2 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have harg_pos : 0 < Real.pi / (2 * (k : ℝ)) := by positivity
  have harg_lt_pi : Real.pi / (2 * (k : ℝ)) < Real.pi := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (k : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt_pi
  have hprod : 2 * Real.sin (Real.pi / (2 * (k : ℝ))) *
      (∑ m : Fin k, Real.sin ((2 * (m.1 : ℝ) + 1) * Real.pi / (2 * (k : ℝ)))) = 2 := by
    rw [Finset.mul_sum]
    have hterm : ∀ m : Fin k,
        2 * Real.sin (Real.pi / (2 * (k : ℝ))) *
          Real.sin ((2 * (m.1 : ℝ) + 1) * Real.pi / (2 * (k : ℝ))) =
        Real.cos ((m.1 : ℝ) * Real.pi / (k : ℝ)) -
          Real.cos (((m.1 + 1 : ℕ) : ℝ) * Real.pi / (k : ℝ)) := by
      intro m
      have h1 := Real.cos_sub ((2 * (m.1 : ℝ) + 1) * Real.pi / (2 * (k : ℝ)))
        (Real.pi / (2 * (k : ℝ)))
      have h2 := Real.cos_add ((2 * (m.1 : ℝ) + 1) * Real.pi / (2 * (k : ℝ)))
        (Real.pi / (2 * (k : ℝ)))
      have ha1 : (2 * (m.1 : ℝ) + 1) * Real.pi / (2 * (k : ℝ)) - Real.pi / (2 * (k : ℝ)) =
          (m.1 : ℝ) * Real.pi / (k : ℝ) := by
        field_simp [hk_pos.ne']; ring
      have ha2 : (2 * (m.1 : ℝ) + 1) * Real.pi / (2 * (k : ℝ)) + Real.pi / (2 * (k : ℝ)) =
          ((m.1 + 1 : ℕ) : ℝ) * Real.pi / (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']; ring
      rw [ha1] at h1
      rw [ha2] at h2
      linarith
    simp_rw [hterm]
    have htele :
        (∑ m : Fin k, (Real.cos ((m.1 : ℝ) * Real.pi / (k : ℝ)) -
            Real.cos (((m.1 + 1 : ℕ) : ℝ) * Real.pi / (k : ℝ)))) =
          Real.cos ((0 : ℝ) * Real.pi / (k : ℝ)) -
            Real.cos ((k : ℝ) * Real.pi / (k : ℝ)) := by
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        Real.cos ((i : ℝ) * Real.pi / (k : ℝ)) -
          Real.cos (((i + 1 : ℕ) : ℝ) * Real.pi / (k : ℝ)))]
      simpa using Finset.sum_range_sub' (fun i : ℕ => Real.cos ((i : ℝ) * Real.pi / (k : ℝ))) k
    rw [htele]
    have hk_cancel : (k : ℝ) * Real.pi / (k : ℝ) = Real.pi := mul_div_cancel_left₀ _ hk_pos.ne'
    rw [zero_mul, zero_div, hk_cancel, Real.cos_zero, Real.cos_pi]
    norm_num
  rw [eq_div_iff hsin_pos.ne']
  linarith

/-- Lower bound `1 / k ≤ sin(π / (2k))` for `k ≥ 1` (Jordan's inequality). -/
lemma inv_le_sin_pi_div_two_mul {k : ℕ} (hk : 1 ≤ k) :
    1 / (k : ℝ) ≤ Real.sin (Real.pi / (2 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have harg_nn : 0 ≤ Real.pi / (2 * (k : ℝ)) := by positivity
  have harg_le : Real.pi / (2 * (k : ℝ)) ≤ Real.pi / 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hjordan := Real.mul_le_sin harg_nn harg_le
  have heq : 2 / Real.pi * (Real.pi / (2 * (k : ℝ))) = 1 / (k : ℝ) := by
    field_simp [Real.pi_ne_zero, hk_pos.ne']
  rwa [heq] at hjordan

/-! ## 2. Universal `m`-gon Half-Perimeter Width Bound -/

/-- Prefix set `{0, 1, ..., t}` inside `Fin m`. -/
private def prefixFinset {m : ℕ} (t : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun j : Fin m => j.1 ≤ t)

/-- Width of `{0, 1, ..., t}` is at most half the perimeter of the `(t + 1)`-gon
`(P 0, P 1, ..., P t)`. -/
private lemma prefix_width_le_half_perim {F : Type} [Field F]
    (q : Price F Tensor.Plane) (hq : q.d = dist)
    {m : ℕ} (P : Fin m → Tensor.Plane) :
    ∀ t : ℕ, 2 ≤ t → (ht : t < m) →
      let r : Rates F Tensor.Plane := ⟨q.1, Full.rates q⟩
      r.wid P (prefixFinset t) ≤
        (1 / 2) * ((∑ j ∈ Finset.range t,
            if hj : j + 1 < m then dist (P ⟨j, by omega⟩) (P ⟨j + 1, hj⟩) else 0) +
          dist (P ⟨t, ht⟩) (P ⟨0, by omega⟩)) := by
  intro t ht2 ht
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hbase : t = 1
    · subst hbase
      intro r
      have hset : Set.range (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, ht⟩] : Fin 3 → Fin m) =
          ↑(prefixFinset (m := m) 2) := by
        ext j
        simp only [Set.mem_range, Finset.mem_coe, prefixFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩
          fin_cases a <;> simp
        · intro hj
          rcases Nat.le_succ_iff.mp hj with h1 | h2
          · rcases Nat.le_succ_iff.mp h1 with h0 | h1'
            · exact ⟨0, Fin.ext (by simp; omega)⟩
            · exact ⟨1, Fin.ext (by simp; omega)⟩
          · exact ⟨2, Fin.ext (by simp; omega)⟩
      rw [r.wid_eq P ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, ht⟩] hset]
      have htri := Triple.tri q (P ∘ ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, ht⟩])
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hq] at htri
      have hsum2 : (∑ j ∈ Finset.range 2,
          if hj : j + 1 < m then dist (P ⟨j, by omega⟩) (P ⟨j + 1, hj⟩) else 0) =
          dist (P ⟨0, by omega⟩) (P ⟨1, by omega⟩) + dist (P ⟨1, by omega⟩) (P ⟨2, ht⟩) := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        have h0 : (0 : ℕ) + 1 < m := by omega
        have h1 : (1 : ℕ) + 1 < m := by omega
        simp [h0, h1]
      rw [hsum2]
      change q.width (P ∘ ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, ht⟩]) ≤ _
      linarith
    · have ht_ge2 : 2 ≤ t := by omega
      have ht_lt : t < m := by omega
      intro r
      have hih := ih ht_ge2 ht_lt
      let A : Finset (Fin m) := prefixFinset t
      let B : Finset (Fin m) := {⟨0, by omega⟩, ⟨t, ht_lt⟩, ⟨t + 1, ht⟩}
      have hsub := @Rates.wid_submodular _ _ _ _ labelCopyBound r P A B
        ⟨⟨0, by omega⟩, (@Finset.mem_inter (Fin m) (fun a b => Classical.propDecidable (a = b))
          ⟨0, by omega⟩ A B).mpr ⟨by simp [A, prefixFinset], by simp [B]⟩⟩
      have hunion_eq : (letI := fun a b : Fin m => Classical.propDecidable (a = b); A ∪ B) =
          prefixFinset (t + 1) := by
        ext j
        simp only [Finset.mem_union, A, B, prefixFinset, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (hj | rfl | rfl | rfl)
          · omega
          · simp
          · simp
          · simp
        · intro hj
          by_cases hle : j.1 ≤ t
          · exact Or.inl hle
          · exact Or.inr (Or.inr (Or.inr (Fin.ext (show j.1 = t + 1 by omega))))
      have hinter_eq : ∀ j : Fin m,
          (j ∈ (letI := fun a b : Fin m => Classical.propDecidable (a = b); A ∩ B)) ↔
            j = ⟨0, by omega⟩ ∨ j = ⟨t, ht_lt⟩ := by
        intro j
        simp only [Finset.mem_inter, A, B, prefixFinset, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hj, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso; dsimp at hj; omega
        · rintro (rfl | rfl)
          · exact ⟨by simp, Or.inl rfl⟩
          · exact ⟨le_rfl, Or.inr (Or.inl rfl)⟩
      have hwid_inter : r.wid P (letI := fun a b : Fin m => Classical.propDecidable (a = b); A ∩ B) =
          dist (P ⟨0, by omega⟩) (P ⟨t, ht_lt⟩) := by
        have hrange : Set.range (fun b : Bool => cond b (⟨0, by omega⟩ : Fin m) ⟨t, ht_lt⟩) =
            ↑(letI := fun a b : Fin m => Classical.propDecidable (a = b); A ∩ B) := by
          ext j
          simp only [Set.mem_range, Finset.mem_coe, hinter_eq]
          constructor
          · rintro ⟨b, rfl⟩; cases b <;> simp
          · rintro (rfl | rfl)
            · exact ⟨true, rfl⟩
            · exact ⟨false, rfl⟩
        rw [r.wid_eq P (fun b : Bool => cond b (⟨0, by omega⟩ : Fin m) ⟨t, ht_lt⟩) hrange]
        have hcomp : P ∘ (fun b : Bool => cond b (⟨0, by omega⟩ : Fin m) ⟨t, ht_lt⟩) =
            fun b : Bool => cond b (P ⟨0, by omega⟩) (P ⟨t, ht_lt⟩) := by
          funext b; cases b <;> rfl
        change q.width (P ∘ (fun b : Bool => cond b (⟨0, by omega⟩ : Fin m) ⟨t, ht_lt⟩)) = _
        rw [hcomp, PlacementMetric.pair, hq]
      have hwid_B : r.wid P B ≤
          (1 / 2) * (dist (P ⟨0, by omega⟩) (P ⟨t, ht_lt⟩) +
            dist (P ⟨t, ht_lt⟩) (P ⟨t + 1, ht⟩) +
            dist (P ⟨t + 1, ht⟩) (P ⟨0, by omega⟩)) := by
        have hB : Set.range (![⟨0, by omega⟩, ⟨t, ht_lt⟩, ⟨t + 1, ht⟩] : Fin 3 → Fin m) = ↑B := by
          ext j
          simp only [Set.mem_range, Finset.mem_coe, B, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨a, rfl⟩; fin_cases a <;> simp
          · rintro (rfl | rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
        rw [r.wid_eq P ![⟨0, by omega⟩, ⟨t, ht_lt⟩, ⟨t + 1, ht⟩] hB]
        have htri := Triple.tri q (P ∘ ![⟨0, by omega⟩, ⟨t, ht_lt⟩, ⟨t + 1, ht⟩])
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hq] at htri
        change q.width (P ∘ ![⟨0, by omega⟩, ⟨t, ht_lt⟩, ⟨t + 1, ht⟩]) ≤ _
        linarith
      rw [hunion_eq, hwid_inter] at hsub
      rw [Finset.sum_range_succ]
      simp only [ht, ↓reduceDIte]
      have hcomm : dist (P ⟨0, by omega⟩) (P ⟨t, ht_lt⟩) = dist (P ⟨t, ht_lt⟩) (P ⟨0, by omega⟩) :=
        dist_comm _ _
      dsimp only at hih
      linarith

/-- **Universal `m`-gon half-perimeter width bound**:
For every `m ≥ 3`, every `P : Fin m → Tensor.Plane`, and every `q : Price F Tensor.Plane`
with `q.d = dist`, `q.width P` is at most half the cyclic perimeter of `P`. -/
theorem polygon_width_le_half_perimeter {F : Type} [Field F]
    (q : Price F Tensor.Plane) (hq : q.d = dist)
    {m : ℕ} (hm : 3 ≤ m) (P : Fin m → Tensor.Plane) :
    q.width P ≤ (1 / 2) * ∑ j : Fin m, dist (P j) (P ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
  let r : Rates F Tensor.Plane := ⟨q.1, Full.rates q⟩
  have hpre := prefix_width_le_half_perim q hq P (m - 1) (by omega) (by omega)
  dsimp only at hpre
  have hfull : prefixFinset (m := m) (m - 1) = Finset.univ := by
    ext j
    simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := j.2
    omega
  have hwid_eq : r.wid P (prefixFinset (m - 1)) = q.width P := by
    rw [hfull, r.wid_eq P id (by ext j; simp)]
    rfl
  rw [hwid_eq] at hpre
  have hsum_eq :
      (∑ j ∈ Finset.range (m - 1),
          if hj : j + 1 < m then dist (P ⟨j, by omega⟩) (P ⟨j + 1, hj⟩) else 0) +
        dist (P ⟨m - 1, by omega⟩) (P ⟨0, by omega⟩) =
      ∑ j : Fin m, dist (P j) (P ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    have hrhs : (∑ j : Fin m, dist (P j) (P ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)) =
        ∑ i ∈ Finset.range m,
          if hi : i < m then dist (P ⟨i, hi⟩) (P ⟨(i + 1) % m, Nat.mod_lt _ (by omega)⟩) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.2]
    rw [hrhs]
    have hstep_sum := Finset.sum_range_succ
      (fun i => if hi : i < m then dist (P ⟨i, hi⟩) (P ⟨(i + 1) % m, Nat.mod_lt _ (by omega)⟩) else 0)
      (m - 1)
    rw [show m - 1 + 1 = m by omega] at hstep_sum
    rw [hstep_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < m - 1 := Finset.mem_range.mp hj
      have hj1 : j + 1 < m := by omega
      have hj0 : j < m := by omega
      simp only [hj1, hj0, ↓reduceDIte]
      congr 2
      exact Fin.ext (Nat.mod_eq_of_lt hj1).symm
    · have hlt : m - 1 < m := by omega
      simp only [hlt, ↓reduceDIte]
      congr 2
      exact Fin.ext (Nat.mod_self m).symm
  rwa [hsum_eq] at hpre

/-- Regular `2k`-gon width bound: `q.width (reg2kSites k) ≤ 2 k sin(π / (2k))`. -/
theorem reg2kSites_width_le {F : Type} [Field F]
    (q : Price F Tensor.Plane) (hq : q.d = dist) {k : ℕ} (hk : 2 ≤ k) :
    q.width (reg2kSites k) ≤ 2 * (k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))) := by
  have h := polygon_width_le_half_perimeter q hq (by omega : 3 ≤ 2 * k) (reg2kSites k)
  have hsum : (∑ j : Fin (2 * k),
      dist (reg2kSites k j) (reg2kSites k ⟨(j.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)) =
      (2 * k : ℕ) * (2 * Real.sin (Real.pi / (2 * (k : ℝ)))) := by
    simp_rw [dist_reg2k_succ (by omega : 1 ≤ k)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at h
  push_cast at h
  linarith

/-! ## 3. Multi-Site Layout, Exact `2k`-Crossing Price, and General Cut Charge Calculus -/

/-- `2k`-site layout placing the `j`-th `Fin n` register at `reg2kSites k j`. -/
abbrev polyLayout (k n : ℕ) : Layout Tensor.Plane (Fin (2 * k) → Fin n) :=
  Layout.pi fun j : Fin (2 * k) => Layout.atom (reg2kSites k j) (Fin n)

lemma polyLayout_supp (k n : ℕ) : (polyLayout k n).supp ⊆ Set.range (reg2kSites k) := by
  refine (Layout.supp_pi _).trans (Set.iUnion_subset fun j => ?_)
  exact (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr ⟨j, rfl⟩)

/-- The `2k`-way crossing tensor on `(Fin (2 * k) → Fin n)`:
`T(x) = ∏_{j < k} δ_{x(j) = x(j + k)}`. -/
def polyCrossingTensor (F : Type) [Field F] (k n : ℕ) (x : Fin (2 * k) → Fin n) : F :=
  ∏ j : Fin k, if x ⟨j.1, by omega⟩ = x ⟨j.1 + k, by omega⟩ then (1 : F) else 0

/-- Exact price of the `2k`-way crossing tensor on `polyLayout k n`: `2 k * bits (Fin n)`. -/
theorem polyCrossing_price {F : Type} [Field F]
    (q : Price F Tensor.Plane) (hq : q.d = dist) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    q (Raw.of (polyLayout k n) (polyCrossingTensor F k n)).obj =
      2 * (k : ℝ) * bits (Fin n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let edges : Fin k → Raw F Tensor.Plane := fun j =>
    Raw.edge F (reg2kSites k ⟨j.1, by omega⟩) (reg2kSites k ⟨j.1 + k, by omega⟩) (Fin n)
  let e : (Fin (2 * k) → Fin n) ≃ (Fin k → Fin n × Fin n) :=
    { toFun := fun x j => (x ⟨j.1, by omega⟩, x ⟨j.1 + k, by omega⟩)
      invFun := fun y i =>
        if hi : i.1 < k then (y ⟨i.1, hi⟩).1 else (y ⟨i.1 - k, by omega⟩).2
      left_inv := by
        intro x; funext i
        by_cases hi : i.1 < k
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
      right_inv := by
        intro y; funext j
        have h1 : j.1 < k := j.2
        have h2 : ¬ j.1 + k < k := by omega
        ext
        · simp [h1]
        · simp only [h2, ↓reduceDIte]
          have hfin : (⟨j.1 + k - k, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
          exact congrArg (fun a : Fin k => ((y a).2 : ℕ)) hfin }
  have hiso : (Raw.of (polyLayout k n) (polyCrossingTensor F k n)).Iso (Raw.pi edges) := by
    refine ⟨e, ?_, ?_⟩
    · intro s x y hxy j
      constructor
      · intro hs
        exact hxy ⟨j.1, by omega⟩ hs
      · intro hs
        exact hxy ⟨j.1 + k, by omega⟩ hs
    · intro x
      dsimp [polyCrossingTensor, Raw.pi, tpi, edges, Raw.edge, wire, e]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases heq : x ⟨j.1, by omega⟩ = x ⟨j.1 + k, by omega⟩ <;> simp [heq]
  have hobj : (Raw.of (polyLayout k n) (polyCrossingTensor F k n)).obj = (Raw.pi edges).obj :=
    Raw.obj_eq.mpr (.inl hiso)
  rw [hobj, Raw.pi_obj, q.prod Finset.univ (fun j => (edges j).obj)
    (fun j _ => Raw.edge_ne F _ _ (Fin n))]
  have hterm : ∀ j : Fin k, q (edges j).obj = 2 * bits (Fin n) := by
    intro j
    dsimp [edges]
    rw [q.edge, hq, dist_reg2k_diag hk j]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Multi-site relay charge lemma: any function depending only on indices in `S` and an
auxiliary register at `p` can be realized with charge `(∑ j ∈ S, dist (P j) p) * bits (Fin n)`. -/
lemma charge_local_subset {F : Type} [Field F]
    (q : Price F Tensor.Plane) (hq : q.d = dist)
    {m n : ℕ} (hn : 1 ≤ n) (P : Fin m → Tensor.Plane) (p : Tensor.Plane)
    (S : Finset (Fin m)) :
    ∀ {I R : Type} [Finite I] [Finite R] {L : Layout Tensor.Plane I}
      (x_of : I → Fin m → Fin n)
      (_hx : ∀ j : Fin m, L.At (P j) (fun a => x_of a j))
      (r_of : I → R) (_hr : L.At p r_of)
      (f : (Fin m → Fin n) → R → F)
      (_hf : ∀ x y r, (∀ j ∈ S, x j = y j) → f x r = f y r),
      Crossing.Charge q L (fun a => f (x_of a) (r_of a))
        ((∑ j ∈ S, dist (P j) p) * bits (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  induction S using Finset.induction_on with
  | empty =>
    intro I R _ _ L x_of _ r_of hr f hf
    rw [Finset.sum_empty, zero_mul]
    apply Crossing.at_charge q (a := p)
    intro a b hab
    dsimp only
    have hreq : r_of a = r_of b := hr a b hab
    rw [hreq]
    exact hf (x_of a) (x_of b) (r_of b) (fun _ hmem => (Finset.notMem_empty _ hmem).elim)
  | @insert j₀ S' hj₀ ih =>
    intro I R _ _ L x_of hx r_of hr f hf
    let L' := L.prod (.atom p (Fin n))
    let f' : (Fin m → Fin n) → (R × Fin n) → F := fun x rv => f (Function.update x j₀ rv.2) rv.1
    have hf' : ∀ x y rv, (∀ j ∈ S', x j = y j) → f' x rv = f' y rv := by
      intro x y rv hxy
      apply hf
      intro j hj
      by_cases hjj0 : j = j₀
      · subst hjj0; simp
      · simp [Function.update_of_ne hjj0, hxy j (Finset.mem_of_mem_insert_of_ne hj hjj0)]
    have hx' : ∀ j : Fin m, L'.At (P j) (fun a : I × Fin n => x_of a.1 j) :=
      fun j => (hx j).pull (L.local_fst _)
    have hr' : L'.At p (fun a : I × Fin n => (r_of a.1, a.2)) := by
      intro a b hab
      exact Prod.ext (hr a.1 b.1 hab.1) (hab.2 rfl)
    have hrec := ih (L := L') (x_of := fun a => x_of a.1) hx'
      (r_of := fun a => (r_of a.1, a.2)) hr' f' hf'
    have hsent := Crossing.Charge.send hrec (hx j₀)
    have heq_fun : (fun a : I => f' (x_of a) (r_of a, x_of a j₀)) =
        fun a : I => f (x_of a) (r_of a) := by
      funext a
      dsimp [f']
      rw [Function.update_eq_self]
    rw [heq_fun, hq] at hsent
    refine hsent.trans_eq ?_
    rw [Finset.sum_insert hj₀]
    ring

/-- General bipartition cut charge bound: any rank-`R` cut across `(S | Sᶜ)` routed through
relays `(pL, pR)` has charge at most
`((∑ j ∈ S, dist (P j) pL) + (∑ j ∈ Sᶜ, dist (P j) pR)) * bits (Fin n) + dist pL pR * bits (Fin R)`. -/
theorem bipartition_cut_charge_le {F : Type} [Field F]
    (q : Price F Tensor.Plane) (hq : q.d = dist)
    {k n R : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (S : Finset (Fin (2 * k))) (pL pR : Tensor.Plane)
    (a : Fin R → ({j : Fin (2 * k) // j ∈ S} → Fin n) → F)
    (b : Fin R → ({j : Fin (2 * k) // j ∉ S} → Fin n) → F) :
    Crossing.Charge q (polyLayout k n)
      (fun x => ∑ t : Fin R, a t (fun j => x j.1) * b t (fun j => x j.1))
      (((∑ j ∈ S, dist (reg2kSites k j) pL) + (∑ j ∈ Sᶜ, dist (reg2kSites k j) pR)) *
          bits (Fin n) + dist pL pR * bits (Fin R)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin R) := ⟨⟨0, by omega⟩⟩
  let L := (polyLayout k n).prod (.atom pL (Fin R))
  have hxL : ∀ j : Fin (2 * k), L.At (reg2kSites k j) (fun z : (Fin (2 * k) → Fin n) × Fin R => z.1 j) :=
    fun j z w hzw => hzw.1 j rfl
  have hrL : L.At pL Prod.snd := fun _ _ h => h.2 rfl
  let fL : (Fin (2 * k) → Fin n) → Fin R → F := fun x t => a t (fun j => x j.1)
  have hfL : ∀ x y t, (∀ j ∈ S, x j = y j) → fL x t = fL y t := by
    intro x y t hxy
    dsimp [fL]
    congr 1; funext ⟨j, hj⟩; exact hxy j hj
  have hchargeL := charge_local_subset q hq hn (reg2kSites k) pL S
    (L := L) (x_of := Prod.fst) hxL Prod.snd hrL fL hfL
  let L2 := L.prod (.atom pR (Fin R))
  have hxR : ∀ j : Fin (2 * k),
      L2.At (reg2kSites k j) (fun z : ((Fin (2 * k) → Fin n) × Fin R) × Fin R => z.1.1 j) :=
    fun j z w hzw => hzw.1.1 j rfl
  have hrR : L2.At pR Prod.snd := fun _ _ h => h.2 rfl
  let fR : (Fin (2 * k) → Fin n) → Fin R → F := fun x t => b t (fun j => x j.1)
  have hfR : ∀ x y t, (∀ j ∈ Sᶜ, x j = y j) → fR x t = fR y t := by
    intro x y t hxy
    dsimp [fR]
    congr 1; funext ⟨j, hj⟩; exact hxy j (Finset.mem_compl.mpr hj)
  have hchargeR := charge_local_subset q hq hn (reg2kSites k) pR Sᶜ
    (L := L2) (x_of := fun z => z.1.1) hxR Prod.snd hrR fR hfR
  have hchargeR' := Crossing.Charge.send hchargeR hrL
  have hcomb := (hchargeL.mul hchargeR').contract
  rw [hq] at hcomb
  refine hcomb.trans_eq ?_
  ring

/-! ## 4. Half-Circle Cuts and Exact Relay Distance Sums -/

/-- The `c`-th contiguous half-circle of `k` vertices in `Fin (2 * k)`. -/
def halfCircle (k : ℕ) (c : Fin k) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun j : Fin (2 * k) => c.1 ≤ j.1 ∧ j.1 < c.1 + k)

/-- Bisector angle `ψ_c = (c + (k - 1) / 2) * π / k` pointing to the midpoint of `halfCircle k c`. -/
def halfCircleAngle (k : ℕ) (c : Fin k) : ℝ :=
  ((c.1 : ℝ) + ((k : ℝ) - 1) / 2) * Real.pi / (k : ℝ)

/-- Sum of relay distances from all `2k` vertices to the optimal antipodal relays `±δ e_c`
is at most `2 k - (2 / sin(π / (2k))) δ + k δ²` for every `δ ∈ [0, 1]`. -/
lemma halfCircle_relay_dist_sum_le {k : ℕ} (hk : 1 ≤ k) (c : Fin k)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (∑ j ∈ halfCircle k c, dist (reg2kSites k j) (polarPoint δ (halfCircleAngle k c))) +
      (∑ j ∈ (halfCircle k c)ᶜ, dist (reg2kSites k j) (polarPoint (-δ) (halfCircleAngle k c))) ≤
    2 * (k : ℝ) - (2 / Real.sin (Real.pi / (2 * (k : ℝ)))) * δ + (k : ℝ) * δ ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let ψ := halfCircleAngle k c
  -- Bijection `m : Fin k ↦ ⟨c.1 + m.1, _⟩` onto `halfCircle k c`
  let φL : Fin k → Fin (2 * k) := fun m => ⟨c.1 + m.1, by omega⟩
  have hsumL :
      (∑ j ∈ halfCircle k c, dist (reg2kSites k j) (polarPoint δ ψ)) =
        ∑ m : Fin k, dist (reg2kSites k (φL m)) (polarPoint δ ψ) := by
    symm
    refine Finset.sum_nbij φL ?_ ?_ ?_ ?_
    · intro m _
      simp only [halfCircle, Finset.mem_filter, Finset.mem_univ, true_and, φL]
      omega
    · intro m₁ _ m₂ _ hEq
      have hval := congrArg Fin.val hEq
      dsimp [φL] at hval
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_coe, halfCircle, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1 - c.1, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext; change c.1 + (j.1 - c.1) = j.1; omega
    · intro _ _; rfl
  -- Bijection `m : Fin k ↦ ⟨(c.1 + m.1 + k) % (2 * k), _⟩` onto `(halfCircle k c)ᶜ`
  let φR : Fin k → Fin (2 * k) := fun m => ⟨(c.1 + m.1 + k) % (2 * k), Nat.mod_lt _ (by omega)⟩
  have hsumR :
      (∑ j ∈ (halfCircle k c)ᶜ, dist (reg2kSites k j) (polarPoint (-δ) ψ)) =
        ∑ m : Fin k, dist (reg2kSites k (φR m)) (polarPoint (-δ) ψ) := by
    symm
    refine Finset.sum_nbij φR ?_ ?_ ?_ ?_
    · intro m _
      simp only [Finset.mem_compl, halfCircle, Finset.mem_filter, Finset.mem_univ, true_and, φR]
      by_cases hlt : c.1 + m.1 + k < 2 * k
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hmod : (c.1 + m.1 + k) % (2 * k) = c.1 + m.1 - k := by
          have : c.1 + m.1 + k = 2 * k + (c.1 + m.1 - k) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
    · intro m₁ _ m₂ _ hEq
      have hval := congrArg Fin.val hEq
      dsimp [φR] at hval
      by_cases h1 : c.1 + m₁.1 + k < 2 * k <;> by_cases h2 : c.1 + m₂.1 + k < 2 * k
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt h1] at hval
        have hm2 : (c.1 + m₂.1 + k) % (2 * k) = c.1 + m₂.1 - k := by
          have : c.1 + m₂.1 + k = 2 * k + (c.1 + m₂.1 - k) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hm2] at hval; omega
      · rw [Nat.mod_eq_of_lt h2] at hval
        have hm1 : (c.1 + m₁.1 + k) % (2 * k) = c.1 + m₁.1 - k := by
          have : c.1 + m₁.1 + k = 2 * k + (c.1 + m₁.1 - k) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hm1] at hval; omega
      · have hm1 : (c.1 + m₁.1 + k) % (2 * k) = c.1 + m₁.1 - k := by
          have : c.1 + m₁.1 + k = 2 * k + (c.1 + m₁.1 - k) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hm2 : (c.1 + m₂.1 + k) % (2 * k) = c.1 + m₂.1 - k := by
          have : c.1 + m₂.1 + k = 2 * k + (c.1 + m₂.1 - k) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hm1, hm2] at hval; exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_compl, halfCircle, Finset.mem_filter,
        Finset.mem_univ, true_and] at hj
      by_cases hlt : j.1 < c.1
      · refine ⟨⟨j.1 + k - c.1, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext; change (c.1 + (j.1 + k - c.1) + k) % (2 * k) = j.1
        have : c.1 + (j.1 + k - c.1) + k = 2 * k + j.1 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
      · refine ⟨⟨j.1 - c.1 - k, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext; change (c.1 + (j.1 - c.1 - k) + k) % (2 * k) = j.1
        have : c.1 + (j.1 - c.1 - k) + k = j.1 := by omega
        rw [this, Nat.mod_eq_of_lt j.2]
    · intro _ _; rfl
  -- Antipodal symmetry: `dist (reg2kSites k (φR m)) (polarPoint (-δ) ψ) = dist (reg2kSites k (φL m)) (polarPoint δ ψ)`
  have hanti : ∀ m : Fin k,
      dist (reg2kSites k (φR m)) (polarPoint (-δ) ψ) =
        dist (reg2kSites k (φL m)) (polarPoint δ ψ) := by
    intro m
    unfold reg2kSites
    rw [dist_unit_to_polar, dist_unit_to_polar]
    apply congrArg Real.sqrt
    have hcos_neg : Real.cos (((φR m).1 : ℝ) * Real.pi / (k : ℝ) - ψ) =
        -Real.cos (((φL m).1 : ℝ) * Real.pi / (k : ℝ) - ψ) := by
      have hφR_val : (φR m).1 = (c.1 + m.1 + k) % (2 * k) := rfl
      have hφL_val : (φL m).1 = c.1 + m.1 := rfl
      by_cases hlt : c.1 + m.1 + k < 2 * k
      · have hval : ((φR m).1 : ℝ) = ((φL m).1 : ℝ) + (k : ℝ) := by
          rw [hφR_val, hφL_val, Nat.mod_eq_of_lt hlt]; push_cast; ring
        rw [hval, add_mul, add_div, mul_div_cancel_left₀ _ hk_pos.ne', add_sub_right_comm,
          Real.cos_add_pi]
      · have hmod : (c.1 + m.1 + k) % (2 * k) = c.1 + m.1 - k := by
          have : c.1 + m.1 + k = 2 * k + (c.1 + m.1 - k) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hval : ((φR m).1 : ℝ) = ((φL m).1 : ℝ) - (k : ℝ) := by
          rw [hφR_val, hφL_val, hmod]
          have hge : k ≤ c.1 + m.1 := by omega
          rw [Nat.cast_sub hge]
        rw [hval, sub_mul, sub_div, mul_div_cancel_left₀ _ hk_pos.ne', sub_right_comm,
          Real.cos_sub_pi]
    rw [hcos_neg]
    ring
  -- Bound each term `m : Fin k` using `sqrt_wire_le`
  have hterm_le : ∀ m : Fin k,
      dist (reg2kSites k (φL m)) (polarPoint δ ψ) ≤
        1 - Real.sin ((2 * (m.1 : ℝ) + 1) * Real.pi / (2 * (k : ℝ))) * δ + δ ^ 2 / 2 := by
    intro m
    unfold reg2kSites
    rw [dist_unit_to_polar]
    have hcos_eq : Real.cos (((φL m).1 : ℝ) * Real.pi / (k : ℝ) - ψ) =
        Real.sin ((2 * (m.1 : ℝ) + 1) * Real.pi / (2 * (k : ℝ))) := by
      dsimp [φL, ψ, halfCircleAngle]
      have harg : ((c.1 + m.1 : ℕ) : ℝ) * Real.pi / (k : ℝ) -
          ((c.1 : ℝ) + ((k : ℝ) - 1) / 2) * Real.pi / (k : ℝ) =
          (2 * (m.1 : ℝ) + 1) * Real.pi / (2 * (k : ℝ)) - Real.pi / 2 := by
        push_cast; field_simp [hk_pos.ne']; ring
      rw [harg, Real.cos_sub_pi_div_two]
    rw [hcos_eq]
    exact sqrt_wire_le (Real.sin_le_one _) hδ0 hδ1
  rw [hsumL, hsumR]
  simp_rw [hanti]
  have hsum_le :
      (∑ m : Fin k, dist (reg2kSites k (φL m)) (polarPoint δ ψ)) ≤
        ∑ m : Fin k, (1 - Real.sin ((2 * (m.1 : ℝ) + 1) * Real.pi / (2 * (k : ℝ))) * δ + δ ^ 2 / 2) :=
    Finset.sum_le_sum fun m _ => hterm_le m
  have hsum_eval :
      (∑ m : Fin k, (1 - Real.sin ((2 * (m.1 : ℝ) + 1) * Real.pi / (2 * (k : ℝ))) * δ + δ ^ 2 / 2)) =
        (k : ℝ) - (1 / Real.sin (Real.pi / (2 * (k : ℝ)))) * δ + (k : ℝ) * (δ ^ 2 / 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_mul,
      sum_sin_half_circle hk]
  have hdiv2 : 2 / Real.sin (Real.pi / (2 * (k : ℝ))) =
      2 * (1 / Real.sin (Real.pi / (2 * (k : ℝ)))) := by ring
  rw [hdiv2]
  linarith

/-! ## 5. Milestone 3B — General `2k`-Crossing Polygon Theorem (Border & Exact) -/

/-- Any border `2k`-crossing decomposition (`n ≥ 1`, `k ≥ 1`) must have positive total rank `0 < ∑ c, r c`. -/
lemma border_polygon_rank_sum_pos {F : Type} [Field F] {k n d : ℕ} (hn : 1 ≤ n)
    (r : Fin k → ℕ)
    (a : ∀ c : Fin k, Fin (r c) → ({j : Fin (2 * k) // j ∈ halfCircle k c} → Fin n) → Polynomial F)
    (b : ∀ c : Fin k, Fin (r c) → ({j : Fin (2 * k) // j ∉ halfCircle k c} → Fin n) → Polynomial F)
    (E : (Fin (2 * k) → Fin n) → Polynomial F)
    (h : ∀ x : Fin (2 * k) → Fin n,
      Polynomial.X ^ d * Polynomial.C (polyCrossingTensor F k n x) +
        Polynomial.X ^ (d + 1) * E x =
      ∑ c : Fin k, ∑ t : Fin (r c),
        a c t (fun j => x j.1) * b c t (fun j => x j.1)) :
    0 < ∑ c : Fin k, r c := by
  by_contra hle
  have hall : ∀ c : Fin k, r c = 0 := by
    intro c
    have h0 : ∑ c' : Fin k, r c' = 0 := by omega
    exact (Finset.sum_eq_zero_iff.mp h0) c (Finset.mem_univ c)
  let x₀ : Fin (2 * k) → Fin n := fun _ => ⟨0, by omega⟩
  have hx := h x₀
  have hT : polyCrossingTensor F k n x₀ = 1 := by
    unfold polyCrossingTensor
    refine Finset.prod_eq_one fun j _ => ?_
    simp [x₀]
  have hR : (∑ c : Fin k, ∑ t : Fin (r c),
      a c t (fun j => x₀ j.1) * b c t (fun j => x₀ j.1)) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    have hrc := hall c
    have : IsEmpty (Fin (r c)) := by rw [hrc]; infer_instance
    exact Finset.sum_of_isEmpty _
  rw [hT, map_one, mul_one, hR] at hx
  have hc := congrArg (fun p : Polynomial F => p.coeff d) hx
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self, Polynomial.coeff_X_pow_mul',
    Polynomial.coeff_zero] at hc
  have hlt : ¬ d + 1 ≤ d := by omega
  simp [hlt] at hc

/-- **Milestone 3B (Border General `2k`-Crossing Polygon Theorem, `∀ k ≥ 2`, `∀ n ≥ 2`,
arbitrary field `F`, arbitrary degeneration order `d`)**:
Every border decomposition of the `2k`-way crossing tensor across the `k` contiguous
half-circle cuts satisfies
`n ^ (1 / sin(π / (2k))) · 2 ^ (-k · √(2 sin(π / (2k)) · log₂ k · log₂ n)) ≤ ∑ c, r c`. -/
theorem border_polygon_crossing_bound
    (F : Type) [Field F] {k n d : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (r : Fin k → ℕ)
    (a : ∀ c : Fin k, Fin (r c) → ({j : Fin (2 * k) // j ∈ halfCircle k c} → Fin n) → Polynomial F)
    (b : ∀ c : Fin k, Fin (r c) → ({j : Fin (2 * k) // j ∉ halfCircle k c} → Fin n) → Polynomial F)
    (E : (Fin (2 * k) → Fin n) → Polynomial F)
    (h : ∀ x : Fin (2 * k) → Fin n,
      Polynomial.X ^ d * Polynomial.C (polyCrossingTensor F k n x) +
        Polynomial.X ^ (d + 1) * E x =
      ∑ c : Fin k, ∑ t : Fin (r c),
        a c t (fun j => x j.1) * b c t (fun j => x j.1)) :
    (n : ℝ) ^ (1 / Real.sin (Real.pi / (2 * (k : ℝ)))) *
      (2 : ℝ) ^ (-((k : ℝ) * Real.sqrt (2 * Real.sin (Real.pi / (2 * (k : ℝ))) *
        Real.logb 2 (k : ℝ) * Real.logb 2 (n : ℝ)))) ≤
    ∑ c : Fin k, (r c : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hn1 : 1 ≤ n := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hR_pos_nat : 0 < ∑ c : Fin k, r c := border_polygon_rank_sum_pos hn1 r a b E h
  let Rtot : ℕ := ∑ c : Fin k, r c
  have hRtot_pos : (0 : ℝ) < (Rtot : ℝ) := by exact_mod_cast hR_pos_nat
  have hRtot_ge1 : 1 ≤ Rtot := by omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_pos : 0 < bits (Fin n) := by
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    simp only [bits, Real.logb, Nat.card_fin]
    exact div_pos hlogn hlog2
  have hLk_pos : 0 < bits (Fin k) := by
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
    simp only [bits, Real.logb, Nat.card_fin]
    exact div_pos hlogk hlog2
  have harg_pos : 0 < Real.pi / (2 * (k : ℝ)) := by positivity
  have harg_lt_pi : Real.pi / (2 * (k : ℝ)) < Real.pi := by
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (k : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt_pi
  have hbits_n : bits (Fin n) = Real.logb 2 (n : ℝ) := by simp [bits]
  have hbits_k : bits (Fin k) = Real.logb 2 (k : ℝ) := by simp [bits]
  have hbits_R : bits (Fin Rtot) = Real.logb 2 (Rtot : ℝ) := by simp [bits]
  -- Core base-2 bit inequality: `(1/sin) * L - k * √(2 * sin * L_k * L) ≤ bits (Fin Rtot)`
  have hbits_main :
      (1 / Real.sin (Real.pi / (2 * (k : ℝ)))) * bits (Fin n) -
        (k : ℝ) * Real.sqrt (2 * Real.sin (Real.pi / (2 * (k : ℝ))) * bits (Fin k) * bits (Fin n)) ≤
      bits (Fin Rtot) := by
    by_cases hδ_case : 2 * Real.sin (Real.pi / (2 * (k : ℝ))) * bits (Fin k) ≤ bits (Fin n)
    · -- Main geometric regime: `δ = √(2 sin(π/(2k)) * log₂ k / log₂ n) ∈ (0, 1]`
      let K : Type := RatFunc F
      have : Infinite K := infinite_ratFunc F
      let ι : F →+* K := algebraMap F K
      obtain ⟨q, hq⟩ := plane_all_fields K
      have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have : Nonempty (Fin Rtot) := ⟨⟨0, hR_pos_nat⟩⟩
      let δ : ℝ := Real.sqrt (2 * Real.sin (Real.pi / (2 * (k : ℝ))) * bits (Fin k) / bits (Fin n))
      have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
      have hδ_le1 : δ ≤ 1 := by
        dsimp [δ]
        rw [Real.sqrt_le_one]
        exact (div_le_one hL_pos).mpr hδ_case
      have hδ_sq : δ ^ 2 = 2 * Real.sin (Real.pi / (2 * (k : ℝ))) * bits (Fin k) / bits (Fin n) :=
        Real.sq_sqrt (by positivity)
      let B : ℝ :=
        (2 * (k : ℝ) - (2 / Real.sin (Real.pi / (2 * (k : ℝ)))) * δ + (k : ℝ) * δ ^ 2) *
          bits (Fin n) + 2 * δ * bits (Fin Rtot) +
          2 * (k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))) * bits (Fin k)
      let P_F : (Fin (2 * k) → Fin n) → Polynomial F := fun x =>
        ∑ c : Fin k, ∑ t : Fin (r c), a c t (fun j => x j.1) * b c t (fun j => x j.1)
      have hwid : q.width (reg2kSites k) ≤ 2 * (k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))) :=
        reg2kSites_width_le q hq hk
      -- Uniform specialization bound for every `z : K`
      have hB : ∀ z : K, q (Raw.of (polyLayout k n) (fun x => (P_F x).eval₂ ι z)).obj ≤ B := by
        intro z
        -- Pad each cut `c` from `Fin (r c)` to `Fin Rtot`
        let aPad : ∀ c : Fin k, Fin Rtot → ({j : Fin (2 * k) // j ∈ halfCircle k c} → Fin n) → K :=
          fun c t x => if ht : t.1 < r c then (a c ⟨t.1, ht⟩ x).eval₂ ι z else 0
        let bPad : ∀ c : Fin k, Fin Rtot → ({j : Fin (2 * k) // j ∉ halfCircle k c} → Fin n) → K :=
          fun c t x => if ht : t.1 < r c then (b c ⟨t.1, ht⟩ x).eval₂ ι z else 0
        let term : Fin k → (Fin (2 * k) → Fin n) → K := fun c x =>
          ∑ t : Fin Rtot, aPad c t (fun j => x j.1) * bPad c t (fun j => x j.1)
        have hsum_eq : (∑ c : Fin k, term c) = fun x => (P_F x).eval₂ ι z := by
          funext x
          rw [Finset.sum_apply]
          change (∑ c : Fin k, ∑ t : Fin Rtot,
              aPad c t (fun j => x j.1) * bPad c t (fun j => x j.1)) =
            Polynomial.eval₂RingHom ι z (∑ c : Fin k, ∑ t : Fin (r c),
              a c t (fun j => x j.1) * b c t (fun j => x j.1))
          simp only [map_sum, map_mul, Polynomial.coe_eval₂RingHom]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hle_rc : r c ≤ Rtot := Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ c)
          have hite : ∀ t : Fin Rtot,
              aPad c t (fun j => x j.1) * bPad c t (fun j => x j.1) =
                if ht : t.1 < r c then
                  (a c ⟨t.1, ht⟩ (fun j => x j.1)).eval₂ ι z *
                    (b c ⟨t.1, ht⟩ (fun j => x j.1)).eval₂ ι z
                else 0 := by
            intro t
            dsimp [aPad, bPad]
            by_cases ht : t.1 < r c <;> simp [ht]
          simp_rw [hite]
          exact padded_sum_eq_of_le hle_rc (fun t =>
            (a c t (fun j => x j.1)).eval₂ ι z * (b c t (fun j => x j.1)).eval₂ ι z)
        obtain ⟨c₀, hc₀⟩ := q.summation (polyLayout k n) term (reg2kSites k) (polyLayout_supp k n)
        rw [hsum_eq] at hc₀
        have hcut := bipartition_cut_charge_le q hq hn1 hRtot_ge1 (halfCircle k c₀)
          (polarPoint δ (halfCircleAngle k c₀)) (polarPoint (-δ) (halfCircleAngle k c₀))
          (aPad c₀) (bPad c₀)
        change q (Raw.of (polyLayout k n) (term c₀)).obj ≤ _ at hcut
        have hdist := halfCircle_relay_dist_sum_le hk1 c₀ hδ_pos.le hδ_le1
        have hanti := dist_polar_antipodal hδ_pos.le (halfCircleAngle k c₀)
        rw [hanti] at hcut
        have hcut_le : q (Raw.of (polyLayout k n) (term c₀)).obj ≤
            (2 * (k : ℝ) - (2 / Real.sin (Real.pi / (2 * (k : ℝ)))) * δ + (k : ℝ) * δ ^ 2) *
              bits (Fin n) + 2 * δ * bits (Fin Rtot) := by
          have hmul := mul_le_mul_of_nonneg_right hdist hL_pos.le
          linarith
        have hwid_mul : q.width (reg2kSites k) * bits (Fin k) ≤
            2 * (k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))) * bits (Fin k) :=
          mul_le_mul_of_nonneg_right hwid hLk_pos.le
        dsimp [B]
        linarith
      -- Apply Strassen–Lagrange degeneration elimination
      have hT_le := price_le_of_poly_degeneration ι q (polyLayout k n) (reg2kSites k)
        (polyLayout_supp k n) (polyCrossingTensor F k n) E P_F d h B hB
      have hTK_eq : (fun x => ι (polyCrossingTensor F k n x)) = polyCrossingTensor K k n := by
        funext x
        unfold polyCrossingTensor
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases heq : x ⟨j.1, by omega⟩ = x ⟨j.1 + k, by omega⟩ <;> simp [heq]
      rw [hTK_eq, polyCrossing_price q hq hk1 hn1] at hT_le
      -- Divide by `2 * δ` and simplify the balanced error term
      have h2δ : 0 < 2 * δ := by linarith
      have hbal : (k : ℝ) * δ * bits (Fin n) =
          (k : ℝ) * Real.sqrt (2 * Real.sin (Real.pi / (2 * (k : ℝ))) * bits (Fin k) * bits (Fin n)) := by
        have hsq_eq : (δ * bits (Fin n)) ^ 2 =
            (Real.sqrt (2 * Real.sin (Real.pi / (2 * (k : ℝ))) * bits (Fin k) * bits (Fin n))) ^ 2 := by
          rw [mul_pow, hδ_sq, Real.sq_sqrt (by positivity)]
          field_simp [hL_pos.ne']
        have hbase : δ * bits (Fin n) =
            Real.sqrt (2 * Real.sin (Real.pi / (2 * (k : ℝ))) * bits (Fin k) * bits (Fin n)) :=
          (sq_eq_sq₀ (mul_nonneg hδ_pos.le hL_pos.le) (Real.sqrt_nonneg _)).mp hsq_eq
        rw [mul_assoc, hbase]
      have hstep : 2 * δ * ((1 / Real.sin (Real.pi / (2 * (k : ℝ)))) * bits (Fin n) -
          (k : ℝ) * δ * bits (Fin n)) ≤ 2 * δ * bits (Fin Rtot) := by
        dsimp [B] at hT_le
        have hsimp : (k : ℝ) * δ ^ 2 * bits (Fin n) =
            2 * (k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))) * bits (Fin k) := by
          rw [hδ_sq]
          field_simp [hL_pos.ne']
        have hdiv2 : 2 / Real.sin (Real.pi / (2 * (k : ℝ))) =
            2 * (1 / Real.sin (Real.pi / (2 * (k : ℝ)))) := by ring
        rw [hdiv2] at hT_le
        nlinarith [hT_le, hsimp]
      have hdiv := le_of_mul_le_mul_left hstep h2δ
      rwa [hbal] at hdiv
    · -- Trivial small-`n` regime: `bits (Fin n) < 2 * sin * bits (Fin k)` implies LHS ≤ 0 ≤ bits (Fin Rtot)
      push Not at hδ_case
      have hjordan : 1 / Real.sin (Real.pi / (2 * (k : ℝ))) ≤ (k : ℝ) := by
        have hj := inv_le_sin_pi_div_two_mul hk1
        rw [div_le_iff₀ hsin_pos]
        have := (div_le_iff₀ hk_pos).mp hj
        linarith
      have hsqrt_ge : bits (Fin n) ≤
          Real.sqrt (2 * Real.sin (Real.pi / (2 * (k : ℝ))) * bits (Fin k) * bits (Fin n)) := by
        calc bits (Fin n) = Real.sqrt (bits (Fin n) ^ 2) := (Real.sqrt_sq hL_pos.le).symm
          _ ≤ Real.sqrt (2 * Real.sin (Real.pi / (2 * (k : ℝ))) * bits (Fin k) * bits (Fin n)) :=
            Real.sqrt_le_sqrt (by nlinarith [hδ_case, hL_pos])
      have hneg : (1 / Real.sin (Real.pi / (2 * (k : ℝ)))) * bits (Fin n) -
          (k : ℝ) * Real.sqrt (2 * Real.sin (Real.pi / (2 * (k : ℝ))) * bits (Fin k) * bits (Fin n)) ≤ 0 := by
        nlinarith [hjordan, hsqrt_ge, hL_pos, hk_pos]
      exact hneg.trans (bits_nonneg _)
  -- Convert base-2 bit inequality to real power inequality
  rw [hbits_n, hbits_k, hbits_R] at hbits_main
  have hlog_ineq :
      Real.log ((n : ℝ) ^ (1 / Real.sin (Real.pi / (2 * (k : ℝ)))) *
        (2 : ℝ) ^ (-((k : ℝ) * Real.sqrt (2 * Real.sin (Real.pi / (2 * (k : ℝ))) *
          Real.logb 2 (k : ℝ) * Real.logb 2 (n : ℝ))))) ≤
      Real.log (Rtot : ℝ) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hn_pos _).ne'
        (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_rpow hn_pos, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    have hmul := mul_le_mul_of_nonneg_right hbits_main hlog2.le
    simp only [Real.logb] at hmul ⊢
    have hc1 : 1 / Real.sin (Real.pi / (2 * (k : ℝ))) * (Real.log (n : ℝ) / Real.log 2) * Real.log 2 =
        1 / Real.sin (Real.pi / (2 * (k : ℝ))) * Real.log (n : ℝ) := by
      rw [mul_assoc, div_mul_cancel₀ _ hlog2.ne']
    have hc2 : Real.log (Rtot : ℝ) / Real.log 2 * Real.log 2 = Real.log (Rtot : ℝ) :=
      div_mul_cancel₀ _ hlog2.ne'
    linarith [hmul, hc1, hc2]
  have hpow := (Real.log_le_log_iff (by positivity) hRtot_pos).mp hlog_ineq
  simpa [Rtot, Nat.cast_sum] using hpow

end CharPTensorPrice.PolygonBorderTask

theorem Conjectures.ArxivProblems.CrossingPowerPolygonBorder : (by
  classical
  exact
    ∀ (F : Type) [Field F] (k n d : ℕ), 2 ≤ k → 2 ≤ n →
      ∀ (r : Fin k → ℕ)
        (a : ∀ c : Fin k, Fin (r c) →
          ({j : Fin (2 * k) // c.1 ≤ j.1 ∧ j.1 < c.1 + k} → Fin n) → Polynomial F)
        (b : ∀ c : Fin k, Fin (r c) →
          ({j : Fin (2 * k) // ¬ (c.1 ≤ j.1 ∧ j.1 < c.1 + k)} → Fin n) → Polynomial F)
        (E : (Fin (2 * k) → Fin n) → Polynomial F),
        (∀ x : Fin (2 * k) → Fin n,
          Polynomial.X ^ d *
            (∏ j : Fin k, if x ⟨j.1, by omega⟩ = x ⟨j.1 + k, by omega⟩ then (1 : Polynomial F) else 0) +
            Polynomial.X ^ (d + 1) * E x =
          ∑ c : Fin k, ∑ t : Fin (r c),
            a c t (fun j => x j.1) * b c t (fun j => x j.1)) →
        (n : ℝ) ^ (1 / Real.sin (Real.pi / (2 * (k : ℝ)))) *
          (2 : ℝ) ^ (-((k : ℝ) * Real.sqrt (2 * Real.sin (Real.pi / (2 * (k : ℝ))) *
            Real.logb 2 (k : ℝ) * Real.logb 2 (n : ℝ)))) ≤
        ∑ c : Fin k, (r c : ℝ)) := by
  intro F _ k n d hk hn r a b E h
  let a' : ∀ c : Fin k, Fin (r c) →
      ({j : Fin (2 * k) // j ∈ CharPTensorPrice.PolygonBorderTask.halfCircle k c} → Fin n) →
      Polynomial F :=
    fun c t x => a c t (fun j => x ⟨j.1, by
      simp only [CharPTensorPrice.PolygonBorderTask.halfCircle, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact j.2⟩)
  let b' : ∀ c : Fin k, Fin (r c) →
      ({j : Fin (2 * k) // j ∉ CharPTensorPrice.PolygonBorderTask.halfCircle k c} → Fin n) →
      Polynomial F :=
    fun c t x => b c t (fun j => x ⟨j.1, by
      simp only [CharPTensorPrice.PolygonBorderTask.halfCircle, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact j.2⟩)
  refine CharPTensorPrice.PolygonBorderTask.border_polygon_crossing_bound F (d := d) hk hn r a' b' E ?_
  intro x
  have hT : Polynomial.C (CharPTensorPrice.PolygonBorderTask.polyCrossingTensor F k n x) =
      ∏ j : Fin k,
        if x ⟨j.1, by omega⟩ = x ⟨j.1 + k, by omega⟩ then (1 : Polynomial F) else 0 := by
    unfold CharPTensorPrice.PolygonBorderTask.polyCrossingTensor
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases heq : x ⟨j.1, by omega⟩ = x ⟨j.1 + k, by omega⟩ <;> simp [heq]
  rw [hT]
  exact h x
