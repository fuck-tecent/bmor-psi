import Mathlib
import Conjectures.BenGreen.U4Reflection
import Conjectures.BenGreen.U4Modes
import Conjectures.BenGreen.U4Transfer.QuadLift
import Conjectures.BenGreen.U4Transfer.SubspaceSelect
import Conjectures.BenGreen.U4Transfer.MatrixExact
import Conjectures.BenGreen.U4Transfer.InterCoverAndSchedule
import Conjectures.BenGreen.U4Transfer.U4Transfer
import Conjectures.BenGreen.U4Transfer.U4ParamBounds

/-!
# Steps 1 to 5 Bridge Discharging `U4Transfer.U4Steps1to4Hyp`

Connects:
- Step 1 (D01-D02): centered derivative `g_h(x) = f(x + h) * star (f(x - h))` and `hQuad`,
- Step 2 (R01-R04, C01): exact Wigner midpoint-swap identity, quadratic modulation identity,
  `Conjectures.BenGreen.U4Reflection`, and `QuadLift.quad_lift_linearize`,
- Step 3 (C02-C03): Markov bad-pair filtering and low-rank quadruple extraction,
- Step 4 (MatrixExact + InterCoverAndSchedule + TripleExact): symmetric affine approximation
  `P_h = S0 + T0 h` on dense `H''` with `finrank (range (M_h - P_h)) <= 8 * Dstar R`,
- Step 5 (T01-T02): direct invocation of `Conjectures.BenGreen.U4Modes`, union bound removing
  `3 * (beta / 6)` bad triples, pigeonhole averaging over `(m, j) in V^3 x (Fin J)^3`,
  `2⁻¹ • h` rescaling into `u4IntCoeff`, and Section 9 parameter bounds from `U4ParamBounds`.
-/

open scoped BigOperators
open Finset

namespace Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge

noncomputable section

open Conjectures.BenGreen.U4Transfer
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.SubspaceSelect
open Conjectures.BenGreen.U4Transfer.MatrixExact
open Conjectures.BenGreen.U4Transfer.InterCoverAndSchedule
open Conjectures.BenGreen.U4Transfer.U4ParamBounds

/-! ## Section 1: Centered Derivative, Wigner Function, and Exact Algebraic Identities -/

/-- Centered derivative `g_h(x) = f(x + h) * star (f(x - h))`. -/
def centeredDeriv {p n : ℕ} (f : VSpace p n → ℂ) (h x : VSpace p n) : ℂ :=
  f (x + h) * star (f (x - h))

lemma centeredDeriv_norm_le {p n : ℕ} {f : VSpace p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (h x : VSpace p n) : ‖centeredDeriv f h x‖ ≤ 1 := by
  unfold centeredDeriv
  rw [norm_mul, norm_star]
  exact (mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _)).trans (by rw [one_mul]; apply hf)

/-- Midpoint pair product `F_m(y) = f(m + y) * f(m - y)`. -/
def midProd {p n : ℕ} (f : VSpace p n → ℂ) (m y : VSpace p n) : ℂ :=
  f (m + y) * f (m - y)

lemma midProd_norm_le {p n : ℕ} {f : VSpace p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (m y : VSpace p n) : ‖midProd f m y‖ ≤ 1 := by
  unfold midProd
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _)).trans (by rw [one_mul]; apply hf)

/-- Wigner transform matching `Conjectures.BenGreen.U4Modes` character-for-character. -/
noncomputable def wigner {p n : ℕ} [Fact p.Prime]
    (g : VSpace p n → ℂ) (m ξ : VSpace p n) : ℂ :=
  ((p : ℂ) ^ n)⁻¹ *
    ∑ x : VSpace p n, g (2 • m - x) * star (g x) * eChar p (2 * dotV ξ (x - m))

/-- Fourier coefficient matching `Conjectures.BenGreen.U4Modes` character-for-character. -/
noncomputable def fourierCoeff {p n : ℕ} [Fact p.Prime]
    (g : VSpace p n → ℂ) (ξ : VSpace p n) : ℂ :=
  ((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, g x * eChar p (-dotV ξ x)

/-- Quadratic modulation `v_h(x) = g_h(x) * e(-dot(P x, x) / 2)`. -/
noncomputable def quadMod {p n : ℕ} [Fact p.Prime]
    (g : VSpace p n → ℂ) (P : MatSpace p n) (x : VSpace p n) : ℂ :=
  g x * eChar p (-(dotV (P x) x / 2))

lemma quadMod_norm_le {p n : ℕ} [Fact p.Prime] {g : VSpace p n → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ 1) (P : MatSpace p n) (x : VSpace p n) :
    ‖quadMod g P x‖ ≤ 1 := by
  unfold quadMod
  rw [norm_mul, eChar_norm, mul_one]
  exact hg x

/-- R01 Exact Swap Identity: `wigner (centeredDeriv f h) m xi = wigner (midProd f m) h xi`. -/
theorem wigner_centeredDeriv_eq_wigner_midProd {p n : ℕ} [Fact p.Prime]
    (f : VSpace p n → ℂ) (h m ξ : VSpace p n) :
    wigner (centeredDeriv f h) m ξ = wigner (midProd f m) h ξ := by
  unfold wigner centeredDeriv midProd
  apply congrArg (((p : ℂ) ^ n)⁻¹ * ·)
  -- Bijection `x = m + s` on LHS and `y = h + s` on RHS, i.e. `y = x - m + h`.
  let e : VSpace p n ≃ VSpace p n := Equiv.addRight (h - m)
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : 2 • m - x + h = m + (2 • h - e x) := by
    simp only [show e x = x + (h - m) from rfl, two_smul]
    abel
  have h2 : 2 • m - x - h = m - e x := by
    simp only [show e x = x + (h - m) from rfl, two_smul]
    abel
  have h3 : x + h = m + e x := by
    simp only [show e x = x + (h - m) from rfl]
    abel
  have h4 : x - h = m - (2 • h - e x) := by
    simp only [show e x = x + (h - m) from rfl, two_smul]
    abel
  have h5 : e x - h = x - m := by
    simp only [show e x = x + (h - m) from rfl]
    abel
  rw [h1, h2, h3, h4, h5]
  simp only [star_mul', star_star]
  ring

/-- R01 Quadratic Modulation Identity: for symmetric `P`,
    `wigner (quadMod g P) m xi = wigner g m (xi + P m)`. -/
theorem wigner_quadMod {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (g : VSpace p n → ℂ) (P : MatSpace p n)
    (hP : ∀ x y, dotV (P x) y = dotV (P y) x) (m ξ : VSpace p n) :
    wigner (quadMod g P) m ξ = wigner g m (ξ + P m) := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  unfold wigner quadMod
  apply congrArg (((p : ℂ) ^ n)⁻¹ * ·)
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul', ← eChar_neg, neg_neg]
  have hphase :
      eChar p (-(dotV (P (2 • m - x)) (2 • m - x) / 2)) *
        eChar p (dotV (P x) x / 2) *
        eChar p (2 * dotV ξ (x - m)) =
      eChar p (2 * dotV (ξ + P m) (x - m)) := by
    rw [← eChar_add, ← eChar_add]
    congr 1
    have hquad :
        dotV (P x) x - dotV (P (2 • m - x)) (2 • m - x) =
          4 * dotV (P m) (x - m) := by
      simp only [two_smul, map_sub, map_add, dotV_sub_left, dotV_add_left,
        dotV_sub_right, dotV_add_right, hP x m]
      ring
    rw [dotV_add_left]
    have hdiv : -(dotV (P (2 • m - x)) (2 • m - x) / 2) + dotV (P x) x / 2 =
        (dotV (P x) x - dotV (P (2 • m - x)) (2 • m - x)) / 2 := by ring
    rw [hdiv, hquad]
    field_simp [h2ne]
    ring
  calc
    g (2 • m - x) * eChar p (-(dotV (P (2 • m - x)) (2 • m - x) / 2)) *
        (star (g x) * eChar p (dotV (P x) x / 2)) * eChar p (2 * dotV ξ (x - m))
        = g (2 • m - x) * star (g x) *
            (eChar p (-(dotV (P (2 • m - x)) (2 • m - x) / 2)) *
              eChar p (dotV (P x) x / 2) * eChar p (2 * dotV ξ (x - m))) := by ring
    _ = g (2 • m - x) * star (g x) * eChar p (2 * dotV (ξ + P m) (x - m)) := by rw [hphase]

/-- Exact rescaling identity matching `fourierCoeff (quadMod (centeredDeriv f (2⁻¹ • h)) P) (b + L h)`
    with `u4IntCoeff p n f S T b L h`. -/
lemma fourierCoeff_quadMod_eq_u4IntCoeff {p n : ℕ} [Fact p.Prime]
    (f : VSpace p n → ℂ) (S : MatSpace p n) (T : VSpace p n →ₗ[ZMod p] MatSpace p n)
    (b : VSpace p n) (L : MatSpace p n) (h : VSpace p n) :
    fourierCoeff (quadMod (centeredDeriv f ((2 : ZMod p)⁻¹ • h)) (S + T h)) (b + L h) =
      u4IntCoeff p n f S T b L h := by
  unfold fourierCoeff quadMod centeredDeriv u4IntCoeff
  apply congrArg (((p : ℂ) ^ n)⁻¹ * ·)
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_assoc, ← eChar_add, eChar_std]
  congr 2
  ring

/-! ## Section 2: Step 5 Mode Extraction via `Conjectures.BenGreen.U4Modes` (T01-T02) -/

/-- Exact data handed from Steps 1-4 into Step 5 (`U4Modes` + tuple averaging). -/
structure Steps1to4Output (p n : ℕ) [Fact p.Prime] (A c δ : ℝ) (f : VSpace p n → ℂ) where
  J : ℕ
  hJ : J = J_param A c δ
  Q : VSpace p n → Fin J → MatSpace p n
  a : VSpace p n → Fin J → VSpace p n
  M : VSpace p n → MatSpace p n
  b_vec : VSpace p n → VSpace p n
  M_symm : ∀ h x y, dotV (M h x) y = dotV (M h y) x
  S0 : MatSpace p n
  T0 : VSpace p n →ₗ[ZMod p] MatSpace p n
  P_symm : ∀ h x y, dotV ((S0 + T0 h) x) y = dotV ((S0 + T0 h) y) x
  H'' : Finset (VSpace p n)
  H''_card : (p : ℝ) ^ n * theta4_param p A c δ ≤ (H''.card : ℝ)
  H''_corr : ∀ h ∈ H'',
    t1_param A c δ ≤
      ‖((p : ℂ) ^ n)⁻¹ *
        ∑ x : VSpace p n,
          centeredDeriv f h x *
            eChar p (-(dotV (M h x) x / 2 + dotV (b_vec h) x))‖
  H''_rank : ∀ h ∈ H'',
    (Module.finrank (ZMod p) (LinearMap.range (M h - (S0 + T0 h))) : ℝ) ≤
      8 * Dstar (R_param p A c δ)
  bad : VSpace p n → VSpace p n → Prop
  bad_dec : ∀ h m, Decidable (bad h m)
  H''_bad : ∀ h ∈ H'',
    ((Finset.univ.filter (fun m : VSpace p n => bad h m)).card : ℝ) ≤
      (beta_param A c δ / 6) * (p : ℝ) ^ n
  good_cover : ∀ h m ξ, ¬bad h m →
    u_param A c δ ≤ ‖wigner (midProd f m) h ξ‖ →
    ∃ j : Fin J, ξ = Q m j h + a m j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Complete formalization of Blueprint Section 7 (T01-T02):
    Invokes `Conjectures.BenGreen.U4Modes` directly on `v_h = quadMod (centeredDeriv f h) (S0 + T0 h)`,
    subtracts the `3 * (beta / 6)` bad triples, averages over `V^3 x (Fin J)^3`,
    rescales by `h -> 2⁻¹ • h`, and applies `U4ParamBounds` to establish the exact
    `U4Transfer.U4Steps1to4Hyp` conclusion. -/
theorem step5_mode_extraction {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {A c δ : ℝ} (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (f : VSpace p n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (out : Steps1to4Output p n A c δ f) :
    ∃ (S : MatSpace p n) (T : VSpace p n →ₗ[ZMod p] MatSpace p n)
      (b : VSpace p n) (L : MatSpace p n)
      (H5 : Finset (VSpace p n)),
      (∀ h x y, dotV ((S + T h) x) y = dotV ((S + T h) y) x) ∧
      (p : ℝ) ^ n * (p : ℝ) ^ (-((4 * CD + 58000) * Y_param p A c δ)) ≤ (H5.card : ℝ) ∧
      (∀ h ∈ H5,
        (p : ℝ) ^ (-((34 + 4 * CD) * X_param p A c δ)) ≤ ‖u4IntCoeff p n f S T b L h‖) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hNpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp_pos) n
  have ht1_pos : 0 < t1_param A c δ := t1_pos hc0 hδ0
  have hb_pos : 0 < b_param A c δ := b_pos hc0 hδ0
  have hβ_pos : 0 < beta_param A c δ := beta_pos hc0 hδ0
  have hJ_pos_nat : 1 ≤ out.J := by rw [out.hJ]; exact J_pos hc0 hδ0
  have hJ_pos : (0 : ℝ) < (out.J : ℝ) := by exact_mod_cast hJ_pos_nat
  -- Helper linear map for a fixed tuple `(m, j) : (Fin 3 -> V) x (Fin 3 -> Fin out.J)`.
  let c0_of : (Fin 3 → VSpace p n) → (Fin 3 → Fin out.J) → VSpace p n := fun m j =>
    (out.a (m 0) (j 0) - out.S0 (m 0)) +
    (out.a (m 1) (j 1) - out.S0 (m 1)) -
    (out.a (m 2) (j 2) - out.S0 (m 2))
  let L0_of : (Fin 3 → VSpace p n) → (Fin 3 → Fin out.J) → MatSpace p n := fun m j =>
    { toFun := fun h =>
        (out.Q (m 0) (j 0) h - out.T0 h (m 0)) +
        (out.Q (m 1) (j 1) h - out.T0 h (m 1)) -
        (out.Q (m 2) (j 2) h - out.T0 h (m 2))
      map_add' := fun h1 h2 => by
        simp only [map_add, LinearMap.add_apply]
        abel
      map_smul' := fun r h => by
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]
        rw [smul_sub, smul_add, smul_sub, smul_sub, smul_sub] }
  -- For each `h in H''`, count successful `(m, j)` tuples giving `eta_mode <= ‖fourierCoeff v_h (c0 + L0 h)‖`.
  let okTuple : VSpace p n → (Fin 3 → VSpace p n) × (Fin 3 → Fin out.J) → Prop :=
    fun h mj =>
      eta_mode_param p A c δ ≤
        ‖fourierCoeff (quadMod (centeredDeriv f h) (out.S0 + out.T0 h))
            (c0_of mj.1 mj.2 + L0_of mj.1 mj.2 h)‖
  -- Step T01 + T02 per `h in H''`: at least `(beta / 2) * N^3` tuples `(m, j)` satisfy `okTuple h (m, j)`.
  have hcount_h : ∀ h ∈ out.H'',
      (beta_param A c δ / 2) * ((p : ℝ) ^ n) ^ 3 ≤
        ((Finset.univ.filter (fun mj : (Fin 3 → VSpace p n) × (Fin 3 → Fin out.J) =>
            okTuple h mj)).card : ℝ) := by
    intro h hh
    let P_h : MatSpace p n := out.S0 + out.T0 h
    let D_h : MatSpace p n := out.M h - P_h
    let v_h : VSpace p n → ℂ := quadMod (centeredDeriv f h) P_h
    have hv_bdd : ∀ x, ‖v_h x‖ ≤ 1 := fun x =>
      quadMod_norm_le (centeredDeriv_norm_le hf h) P_h x
    have hD_symm : ∀ x y, dotV (D_h x) y = dotV (D_h y) x := by
      intro x y
      simp only [D_h, LinearMap.sub_apply, dotV_sub_left]
      rw [out.M_symm h x y, out.P_symm h x y]
    have hv_corr :
        t1_param A c δ ≤
          ‖((p : ℂ) ^ n)⁻¹ *
            ∑ x : VSpace p n,
              v_h x * ZMod.stdAddChar (-(dotV (D_h x) x / 2 + dotV (out.b_vec h) x))‖ := by
      have heq :
          (∑ x : VSpace p n,
            v_h x * ZMod.stdAddChar (-(dotV (D_h x) x / 2 + dotV (out.b_vec h) x))) =
          (∑ x : VSpace p n,
            centeredDeriv f h x *
              eChar p (-(dotV (out.M h x) x / 2 + dotV (out.b_vec h) x))) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [v_h, quadMod, D_h, eChar_std, LinearMap.sub_apply, dotV_sub_left]
        rw [mul_assoc, ← AddChar.map_add_eq_mul]
        congr 2
        ring
      rw [heq]
      exact out.H''_corr h hh
    -- Call `Conjectures.BenGreen.U4Modes` directly!
    have hModes := Conjectures.BenGreen.U4Modes p hp n v_h hv_bdd
      (t1_param A c δ) ht1_pos D_h (out.b_vec h) hD_symm hv_corr
    let goodM : (Fin 3 → VSpace p n) → Prop := fun m =>
      ∃ ξ : Fin 3 → VSpace p n,
        (∀ i, u_param A c δ ≤ ‖wigner v_h (m i) (ξ i)‖) ∧
        b_param A c δ ≤
          Real.sqrt ((p : ℝ) ^ (Module.finrank (ZMod p) (LinearMap.range D_h))) *
            ‖fourierCoeff v_h (ξ 0 + ξ 1 - ξ 2)‖
    have hModes_card :
        beta_param A c δ * ((p : ℝ) ^ n) ^ 3 ≤
          ((Finset.univ.filter goodM).card : ℝ) := by
      simpa [goodM, beta_param, rho_param, u_param, b_param, wigner, fourierCoeff, eChar_std, dotV]
        using hModes
    -- Subtract triples where any `m i` is bad for `h`.
    let : DecidablePred (out.bad h) := out.bad_dec h
    let badTriple : (Fin 3 → VSpace p n) → Prop := fun m => ∃ i : Fin 3, out.bad h (m i)
    have hbadTriple_card :
        ((Finset.univ.filter badTriple).card : ℝ) ≤
          (beta_param A c δ / 2) * ((p : ℝ) ^ n) ^ 3 := by
      let B_h := Finset.univ.filter (out.bad h)
      have hsub_union :
          Finset.univ.filter badTriple ⊆
            (Finset.univ.filter (fun m : Fin 3 → VSpace p n => m 0 ∈ B_h)) ∪
            (Finset.univ.filter (fun m : Fin 3 → VSpace p n => m 1 ∈ B_h)) ∪
            (Finset.univ.filter (fun m : Fin 3 → VSpace p n => m 2 ∈ B_h)) := by
        intro m hm
        rcases (Finset.mem_filter.mp hm).2 with ⟨i, hi⟩
        fin_cases i
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
      have hcoord_card : ∀ i0 : Fin 3,
          ((Finset.univ.filter (fun m : Fin 3 → VSpace p n => m i0 ∈ B_h)).card : ℝ) =
            (B_h.card : ℝ) * ((p : ℝ) ^ n) ^ 2 := by
        intro i0
        let eqv : (Fin 3 → VSpace p n) ≃ VSpace p n × (Fin 2 → VSpace p n) :=
          { toFun := fun m =>
              if i0 = 0 then (m 0, fun k => if k = 0 then m 1 else m 2)
              else if i0 = 1 then (m 1, fun k => if k = 0 then m 0 else m 2)
              else (m 2, fun k => if k = 0 then m 0 else m 1)
            invFun := fun p0 =>
              if i0 = 0 then fun r => if r = 0 then p0.1 else if r = 1 then p0.2 0 else p0.2 1
              else if i0 = 1 then fun r => if r = 0 then p0.2 0 else if r = 1 then p0.1 else p0.2 1
              else fun r => if r = 0 then p0.2 0 else if r = 1 then p0.2 1 else p0.1
            left_inv := fun m => by
              fin_cases i0 <;> ext r <;> fin_cases r <;> simp
            right_inv := fun p0 => by
              fin_cases i0 <;> apply Prod.ext <;> first | rfl | (funext k; fin_cases k <;> rfl) }
        have hbij :
            (Finset.univ.filter (fun m : Fin 3 → VSpace p n => m i0 ∈ B_h)).card =
              (B_h ×ˢ (Finset.univ : Finset (Fin 2 → VSpace p n))).card := by
          refine Finset.card_bij (fun m _ => eqv m) ?_ ?_ ?_
          · intro m hm
            have hm' : m i0 ∈ B_h := (Finset.mem_filter.mp hm).2
            refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
            fin_cases i0 <;> simpa [eqv] using hm'
          · intro m1 _ m2 _ heq; exact eqv.injective heq
          · intro w hw
            refine ⟨eqv.symm w, ?_, eqv.apply_symm_apply w⟩
            have hw1 : w.1 ∈ B_h := (Finset.mem_product.mp hw).1
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            fin_cases i0 <;> simpa [eqv] using hw1
        rw [hbij, Finset.card_product, Finset.card_univ]
        simp [VSpace, ZMod.card, pow_two]
      have hcard_le :
          ((Finset.univ.filter badTriple).card : ℝ) ≤
            3 * ((B_h.card : ℝ) * ((p : ℝ) ^ n) ^ 2) := by
        have hnat :
            (Finset.univ.filter badTriple).card ≤
              (Finset.univ.filter (fun m : Fin 3 → VSpace p n => m 0 ∈ B_h)).card +
              (Finset.univ.filter (fun m : Fin 3 → VSpace p n => m 1 ∈ B_h)).card +
              (Finset.univ.filter (fun m : Fin 3 → VSpace p n => m 2 ∈ B_h)).card := by
          calc
            (Finset.univ.filter badTriple).card
                ≤ (((Finset.univ.filter (fun m : Fin 3 → VSpace p n => m 0 ∈ B_h)) ∪
                    (Finset.univ.filter (fun m : Fin 3 → VSpace p n => m 1 ∈ B_h))) ∪
                    (Finset.univ.filter (fun m : Fin 3 → VSpace p n => m 2 ∈ B_h))).card :=
                  Finset.card_le_card hsub_union
            _ ≤ ((Finset.univ.filter (fun m : Fin 3 → VSpace p n => m 0 ∈ B_h)) ∪
                    (Finset.univ.filter (fun m : Fin 3 → VSpace p n => m 1 ∈ B_h))).card +
                  (Finset.univ.filter (fun m : Fin 3 → VSpace p n => m 2 ∈ B_h)).card :=
                  Finset.card_union_le _ _
            _ ≤ (Finset.univ.filter (fun m : Fin 3 → VSpace p n => m 0 ∈ B_h)).card +
                  (Finset.univ.filter (fun m : Fin 3 → VSpace p n => m 1 ∈ B_h)).card +
                  (Finset.univ.filter (fun m : Fin 3 → VSpace p n => m 2 ∈ B_h)).card :=
                  Nat.add_le_add_right (Finset.card_union_le _ _) _
        have hcast : ((Finset.univ.filter badTriple).card : ℝ) ≤
            ((Finset.univ.filter (fun m : Fin 3 → VSpace p n => m 0 ∈ B_h)).card : ℝ) +
            ((Finset.univ.filter (fun m : Fin 3 → VSpace p n => m 1 ∈ B_h)).card : ℝ) +
            ((Finset.univ.filter (fun m : Fin 3 → VSpace p n => m 2 ∈ B_h)).card : ℝ) := by
          exact_mod_cast hnat
        rw [hcoord_card 0, hcoord_card 1, hcoord_card 2] at hcast
        linarith
      have hBh : (B_h.card : ℝ) ≤ (beta_param A c δ / 6) * (p : ℝ) ^ n := out.H''_bad h hh
      refine hcard_le.trans ?_
      linarith only [mul_le_mul_of_nonneg_right hBh (sq_nonneg ((p : ℝ) ^ n))]
    -- Surviving triples `S_good = {m | goodM m ∧ ¬badTriple m}` have cardinality `>= (beta / 2) * N^3`.
    let S_good : Finset (Fin 3 → VSpace p n) :=
      Finset.univ.filter (fun m => goodM m ∧ ¬badTriple m)
    have hSgood_card : (beta_param A c δ / 2) * ((p : ℝ) ^ n) ^ 3 ≤ (S_good.card : ℝ) := by
      have hsub : Finset.univ.filter goodM ⊆ S_good ∪ Finset.univ.filter badTriple := by
        intro m hm
        have hgm : goodM m := (Finset.mem_filter.mp hm).2
        by_cases hb : badTriple m
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgm, hb⟩)
      have hnat : (Finset.univ.filter goodM).card ≤ S_good.card + (Finset.univ.filter badTriple).card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hcast : ((Finset.univ.filter goodM).card : ℝ) ≤
          (S_good.card : ℝ) + ((Finset.univ.filter badTriple).card : ℝ) := by exact_mod_cast hnat
      linarith
    -- Every `m in S_good` yields at least one `j : Fin 3 -> Fin out.J` with `okTuple h (m, j)`.
    have hwit : ∀ m ∈ S_good, ∃ j : Fin 3 → Fin out.J, okTuple h (m, j) := by
      intro m hm
      rcases (Finset.mem_filter.mp hm).2 with ⟨⟨ξ, hξu, hξb⟩, hnbad⟩
      have hnbad_i : ∀ i : Fin 3, ¬out.bad h (m i) := fun i hi => hnbad ⟨i, hi⟩
      have hji : ∀ i : Fin 3, ∃ j : Fin out.J, ξ i + P_h (m i) = out.Q (m i) j h + out.a (m i) j := by
        intro i
        have hw : u_param A c δ ≤ ‖wigner (midProd f (m i)) h (ξ i + P_h (m i))‖ := by
          have h1 := hξu i
          rw [wigner_quadMod hp (centeredDeriv f h) P_h (out.P_symm h) (m i) (ξ i),
              wigner_centeredDeriv_eq_wigner_midProd] at h1
          exact h1
        exact out.good_cover h (m i) (ξ i + P_h (m i)) (hnbad_i i) hw
      let j : Fin 3 → Fin out.J := fun i => (hji i).choose
      have hj_eq : ∀ i : Fin 3, ξ i = out.Q (m i) (j i) h + out.a (m i) (j i) - P_h (m i) := by
        intro i
        have := (hji i).choose_spec
        exact eq_sub_of_add_eq this
      have hsum_eq : ξ 0 + ξ 1 - ξ 2 = c0_of m j + L0_of m j h := by
        rw [hj_eq 0, hj_eq 1, hj_eq 2]
        simp only [c0_of, L0_of, P_h, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        abel
      -- Convert `b <= sqrt(p^rk) * ‖F‖` into `eta_mode <= ‖F‖` using `rk <= 8 * Dstar R`.
      refine ⟨j, ?_⟩
      change eta_mode_param p A c δ ≤ ‖fourierCoeff v_h (c0_of m j + L0_of m j h)‖
      rw [← hsum_eq]
      have hrk : (Module.finrank (ZMod p) (LinearMap.range D_h) : ℝ) ≤ 8 * Dstar (R_param p A c δ) :=
        out.H''_rank h hh
      have hsqrt_le : Real.sqrt ((p : ℝ) ^ (Module.finrank (ZMod p) (LinearMap.range D_h))) ≤
          (p : ℝ) ^ (4 * Dstar (R_param p A c δ)) := by
        have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp0)]
        apply Real.rpow_le_rpow_of_exponent_le hp1
        linarith
      have hpow_pos : 0 < (p : ℝ) ^ (4 * Dstar (R_param p A c δ)) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp_pos) _
      have hmul : b_param A c δ ≤
          (p : ℝ) ^ (4 * Dstar (R_param p A c δ)) * ‖fourierCoeff v_h (ξ 0 + ξ 1 - ξ 2)‖ :=
        le_trans hξb (mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg _))
      have heq_neg :
          eta_mode_param p A c δ =
            b_param A c δ / (p : ℝ) ^ (4 * Dstar (R_param p A c δ)) := by
        unfold eta_mode_param
        have h1 : (p : ℝ) ^ (-4 * Dstar (R_param p A c δ)) =
            ((p : ℝ) ^ (4 * Dstar (R_param p A c δ)))⁻¹ := by
          rw [← Real.rpow_neg (by exact_mod_cast le_of_lt hp_pos)]
          congr 1; ring
        rw [h1, div_eq_mul_inv]
      rw [heq_neg, div_le_iff₀ hpow_pos]
      linarith
    -- Inject `S_good` into `Finset.univ.filter (okTuple h)` via `m ↦ (m, (hwit m hm).choose)`.
    have hinj :
        S_good.card ≤
          (Finset.univ.filter (fun mj : (Fin 3 → VSpace p n) × (Fin 3 → Fin out.J) =>
            okTuple h mj)).card := by
      let f_inj : (Fin 3 → VSpace p n) → (Fin 3 → VSpace p n) × (Fin 3 → Fin out.J) :=
        fun m => if hm : m ∈ S_good then (m, (hwit m hm).choose) else (m, fun _ => ⟨0, hJ_pos_nat⟩)
      have hmap : S_good.image f_inj ⊆
          Finset.univ.filter (fun mj : (Fin 3 → VSpace p n) × (Fin 3 → Fin out.J) => okTuple h mj) := by
        intro mj hmj
        rcases Finset.mem_image.mp hmj with ⟨m, hm, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [f_inj, dite_eq_left hm]
        exact (hwit m hm).choose_spec
      have hf_inj : Set.InjOn f_inj (S_good : Set (Fin 3 → VSpace p n)) := by
        intro m1 hm1 m2 hm2 heq
        change m1 ∈ S_good at hm1
        change m2 ∈ S_good at hm2
        have h1 := congrArg Prod.fst heq
        simpa [f_inj, dite_eq_left hm1, dite_eq_left hm2] using h1
      rw [← Finset.card_image_of_injOn hf_inj]
      exact Finset.card_le_card hmap
    exact le_trans hSgood_card (by exact_mod_cast hinj)
  -- Double-count over `h in H''` and `(m, j) in V^3 x (Fin out.J)^3` to fix one winning `(m*, j*)`.
  let Tspace := (Fin 3 → VSpace p n) × (Fin 3 → Fin out.J)
  have hTcard : (Fintype.card Tspace : ℝ) = ((p : ℝ) ^ n) ^ 3 * (out.J : ℝ) ^ 3 := by
    simp [Tspace, VSpace, Fintype.card_prod, ZMod.card, pow_succ]
  have hTpos : (0 : ℝ) < (Fintype.card Tspace : ℝ) := by
    rw [hTcard]; positivity
  have hdouble :
      (out.H''.card : ℝ) * ((beta_param A c δ / 2) * ((p : ℝ) ^ n) ^ 3) ≤
        ∑ mj : Tspace, ((out.H''.filter (fun h => okTuple h mj)).card : ℝ) := by
    have hsum_h :
        (out.H''.card : ℝ) * ((beta_param A c δ / 2) * ((p : ℝ) ^ n) ^ 3) ≤
          ∑ h ∈ out.H'', ((Finset.univ.filter (fun mj : Tspace => okTuple h mj)).card : ℝ) := by
      calc
        (out.H''.card : ℝ) * ((beta_param A c δ / 2) * ((p : ℝ) ^ n) ^ 3)
            = ∑ _h ∈ out.H'', ((beta_param A c δ / 2) * ((p : ℝ) ^ n) ^ 3) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ h ∈ out.H'', ((Finset.univ.filter (fun mj : Tspace => okTuple h mj)).card : ℝ) :=
              Finset.sum_le_sum hcount_h
    have hswap :
        ∑ h ∈ out.H'', ((Finset.univ.filter (fun mj : Tspace => okTuple h mj)).card : ℝ) =
          ∑ mj : Tspace, ((out.H''.filter (fun h => okTuple h mj)).card : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_comm
    linarith
  -- Pigeonhole: exists `mj*` with `|H''_mj*| >= (|H''| * (beta/2) * N^3) / (N^3 * J^3) >= theta * N`.
  have hex_mj : ∃ mj : Tspace,
      (p : ℝ) ^ n * theta_param p A c δ ≤
        ((out.H''.filter (fun h => okTuple h mj)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_lt :
        ∑ mj : Tspace, ((out.H''.filter (fun h => okTuple h mj)).card : ℝ) <
          (Fintype.card Tspace : ℝ) * ((p : ℝ) ^ n * theta_param p A c δ) := by
      have hne : (Finset.univ : Finset Tspace).Nonempty := by
        exact ⟨(fun _ => 0, fun _ => ⟨0, hJ_pos_nat⟩), Finset.mem_univ _⟩
      calc
        ∑ mj : Tspace, ((out.H''.filter (fun h => okTuple h mj)).card : ℝ)
            < ∑ _mj ∈ (Finset.univ : Finset Tspace), ((p : ℝ) ^ n * theta_param p A c δ) :=
              Finset.sum_lt_sum_of_nonempty hne (fun mj _ => hall mj)
        _ = (Fintype.card Tspace : ℝ) * ((p : ℝ) ^ n * theta_param p A c δ) := by
              simp [Finset.sum_const, nsmul_eq_mul]
    have hlow :
        (Fintype.card Tspace : ℝ) * ((p : ℝ) ^ n * theta_param p A c δ) ≤
          (out.H''.card : ℝ) * ((beta_param A c δ / 2) * ((p : ℝ) ^ n) ^ 3) := by
      rw [hTcard]
      have hJeq : (out.J : ℝ) = (J_param A c δ : ℝ) := by exact_mod_cast out.hJ
      have hJne : (J_param A c δ : ℝ) ≠ 0 := by
        have := J_pos (A := A) hc0 hδ0
        positivity
      have hrhs :
          ((p : ℝ) ^ n) ^ 3 * (out.J : ℝ) ^ 3 * ((p : ℝ) ^ n * theta_param p A c δ) =
            ((p : ℝ) ^ n * theta4_param p A c δ) * ((beta_param A c δ / 2) * ((p : ℝ) ^ n) ^ 3) := by
        rw [hJeq]
        unfold theta_param
        field_simp [hJne]
      rw [hrhs]
      exact mul_le_mul_of_nonneg_right out.H''_card (by positivity)
    linarith
  obtain ⟨mj, hmj_card⟩ := hex_mj
  -- Rescale `h -> 2⁻¹ • h` to match `u4IntCoeff` verbatim!
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  let H5_raw : Finset (VSpace p n) := out.H''.filter (fun h => okTuple h mj)
  let e2 : VSpace p n ≃ VSpace p n :=
    { toFun := fun h => (2 : ZMod p) • h
      invFun := fun h => (2 : ZMod p)⁻¹ • h
      left_inv := fun h => by dsimp only; rw [smul_smul, inv_mul_cancel₀ h2ne, one_smul]
      right_inv := fun h => by dsimp only; rw [smul_smul, mul_inv_cancel₀ h2ne, one_smul] }
  let H5 : Finset (VSpace p n) := H5_raw.map e2.toEmbedding
  let S : MatSpace p n := out.S0
  let T : VSpace p n →ₗ[ZMod p] MatSpace p n :=
    { toFun := fun h => out.T0 ((2 : ZMod p)⁻¹ • h)
      map_add' := fun h1 h2 => by rw [smul_add, map_add]
      map_smul' := fun r h => by
        simp only [RingHom.id_apply]
        rw [smul_comm, map_smul] }
  let b_out : VSpace p n := c0_of mj.1 mj.2
  let L_out : MatSpace p n :=
    { toFun := fun h => L0_of mj.1 mj.2 ((2 : ZMod p)⁻¹ • h)
      map_add' := fun h1 h2 => by rw [smul_add, map_add]
      map_smul' := fun r h => by
        simp only [RingHom.id_apply]
        rw [smul_comm, map_smul] }
  refine ⟨S, T, b_out, L_out, H5, ?_, ?_, ?_⟩
  · intro h x y
    exact out.P_symm ((2 : ZMod p)⁻¹ • h) x y
  · rw [Finset.card_map]
    exact le_trans
      (mul_le_mul_of_nonneg_left (theta_param_ge_target hp hA hc0 hc1 hδ0 hδ1) (le_of_lt hNpos))
      hmj_card
  · intro h hh
    rcases Finset.mem_map.mp hh with ⟨h0, hh0, rfl⟩
    have hok : okTuple h0 mj := (Finset.mem_filter.mp hh0).2
    have hinv : (2 : ZMod p)⁻¹ • e2 h0 = h0 := e2.left_inv h0
    have hcoeff :
        u4IntCoeff p n f S T b_out L_out (e2 h0) =
          fourierCoeff (quadMod (centeredDeriv f h0) (out.S0 + out.T0 h0))
            (c0_of mj.1 mj.2 + L0_of mj.1 mj.2 h0) := by
      rw [← fourierCoeff_quadMod_eq_u4IntCoeff]
      simp only [S, T, b_out, L_out, LinearMap.coe_mk, AddHom.coe_mk, hinv]
    rw [Equiv.toEmbedding_apply, hcoeff]
    exact le_trans (eta_mode_param_ge_target hp hA hc0 hc1 hδ0 hδ1) hok

/-! ## Section 3: Wiring Steps 1-3 + Step 4 (`MatrixExact` + `InterCoverAndSchedule`) -/

/-- Steps 1-3 output data before Step 4 (`MatrixExact`), containing the dense set `H'`
    of centered derivatives with low-rank quadruples and the `J`-graph reflection cover
    obtained from `U4Reflection` + `QuadLift.quad_lift_linearize`. -/
structure Steps1to3Output (p n : ℕ) [Fact p.Prime] (A c δ : ℝ) (f : VSpace p n → ℂ) where
  J : ℕ
  hJ : J = J_param A c δ
  Q : VSpace p n → Fin J → MatSpace p n
  a : VSpace p n → Fin J → VSpace p n
  M : VSpace p n → MatSpace p n
  b_vec : VSpace p n → VSpace p n
  M_symm : ∀ h x y, dotV (M h x) y = dotV (M h y) x
  H' : Finset (VSpace p n)
  H'_corr : ∀ h ∈ H',
    t1_param A c δ ≤
      ‖((p : ℂ) ^ n)⁻¹ *
        ∑ x : VSpace p n,
          centeredDeriv f h x *
            eChar p (-(dotV (M h x) x / 2 + dotV (b_vec h) x))‖
  bad : VSpace p n → VSpace p n → Prop
  bad_dec : ∀ h m, Decidable (bad h m)
  H'_bad : ∀ h ∈ H',
    ((Finset.univ.filter (fun m : VSpace p n => bad h m)).card : ℝ) ≤
      (beta_param A c δ / 6) * (p : ℝ) ^ n
  good_cover : ∀ h m ξ, ¬bad h m →
    u_param A c δ ≤ ‖wigner (midProd f m) h ξ‖ →
    ∃ j : Fin J, ξ = Q m j h + a m j
  low_rank_quads :
    eta0_param A c δ * ((p : ℝ) ^ n) ^ 3 ≤
      ((Finset.univ.filter (fun q : VSpace p n × VSpace p n × VSpace p n =>
        q.1 ∈ H' ∧ q.2.1 ∈ H' ∧ q.2.2 ∈ H' ∧ (q.1 + q.2.1 - q.2.2) ∈ H' ∧
        Module.finrank (ZMod p)
          (LinearMap.range (M q.1 + M q.2.1 - M q.2.2 - M (q.1 + q.2.1 - q.2.2))) ≤
          r0_param p A c δ)).card : ℝ)

/-- Contract for the upstream `TripleExact` + 162-step sequential nesting fold bridge:
    given `SingleCoverHyp p` and a symmetric map `M` on `H'` with `>= eta0 * N^3` low-rank
    (`<= r0`) additive quadruples, produces an odd symmetric total map `M0`, a low-rank
    correction `F`, a global subspace `V1` of dimension `<= floor(Dstar R)`, a dense triangle
    set `Omega_final subseteq A_wit x A_wit` on which `triDefect (M0 - F) x y` lies in `inS V1 V1`,
    and witness density `rho0 >= p^(-Dstar R)` relating `M (u + a)` to `M u - M0 a` with rank `<= r1`. -/
def TripleExactUpstreamHyp (p : ℕ) [Fact p.Prime] : Prop :=
  SingleCoverHyp p →
  ∀ (n : ℕ) (R : ℝ), 1 ≤ R →
  ∀ (r0 : ℕ) (η0 : ℝ), (r0 : ℝ) ≤ R → (p : ℝ) ^ (-R) ≤ η0 → η0 ≤ 1 →
  ∀ (H' : Finset (VSpace p n)) (M : VSpace p n → MatSpace p n),
    (∀ h x y, dotV (M h x) y = dotV (M h y) x) →
    η0 * ((p : ℝ) ^ n) ^ 3 ≤
      ((Finset.univ.filter (fun q : VSpace p n × VSpace p n × VSpace p n =>
        q.1 ∈ H' ∧ q.2.1 ∈ H' ∧ q.2.2 ∈ H' ∧ (q.1 + q.2.1 - q.2.2) ∈ H' ∧
        Module.finrank (ZMod p)
          (LinearMap.range (M q.1 + M q.2.1 - M q.2.2 - M (q.1 + q.2.1 - q.2.2))) ≤ r0)).card : ℝ) →
    ∃ (M0 F : VSpace p n → MatSpace p n)
      (V1 : Submodule (ZMod p) (VSpace p n))
      (Ω_final : Finset (VSpace p n × VSpace p n))
      (A_wit : Finset (VSpace p n))
      (r1 : ℕ) (ρ0 : ℝ),
      Module.finrank (ZMod p) V1 ≤ Nat.floor (Dstar R) ∧
      r1 ≤ Nat.floor (Dstar R) ∧
      (∀ a, Module.finrank (ZMod p) (LinearMap.range (F a)) ≤ Nat.floor (Dstar R)) ∧
      (p : ℝ) ^ (-Dstar R) ≤ ρ0 ∧
      Ω_final ⊆ A_wit ×ˢ A_wit ∧
      ((p : ℝ) ^ n) ^ 2 * (p : ℝ) ^ (-Dstar R) ≤ (Ω_final.card : ℝ) ∧
      (∀ x y, (x, y) ∈ Ω_final →
        inS V1 V1 ((M0 x - F x) + (M0 y - F y) + (M0 (-x - y) - F (-x - y)))) ∧
      (∀ a ∈ A_wit, ρ0 * (p : ℝ) ^ n ≤
        ((Finset.univ.filter (fun u : VSpace p n =>
          u ∈ H' ∧ u + a ∈ H' ∧
          Module.finrank (ZMod p) (LinearMap.range (M u - M (u + a) - M0 a)) ≤ r1)).card : ℝ))

/-- Contract for the Steps 1-3 extractor (D01-D02, R01-R04 via `U4Reflection` + `QuadLift`, C01-C03). -/
def Steps1to3Hyp (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (A c : ℝ), 1 ≤ A → 0 < c → c ≤ 1 →
  HQuadHyp p A c →
  ∀ (n : ℕ) (f : VSpace p n → ℂ), (∀ x, ‖f x‖ ≤ 1) →
  ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
  let D := fun h : Fin (3+1) → VSpace p n => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
  δ^(2^(3+1) : ℕ) ≤ ((((p : ℂ)^(n))^(3+2 : ℕ))⁻¹ * ∑ x : VSpace p n, ∑ h : Fin (3+1) → VSpace p n, D h x).re →
  Nonempty (Steps1to3Output p n A c δ f)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Domain-scoped triangle-to-parallelogram Cauchy-Schwarz bound:
    if `Ω ⊆ D ×ˢ D` has density `>= ζ` and `Φ x + Φ y + Φ (-x - y) = 0` on `Ω`,
    then `exactQuadDensity D Φ >= ζ ^ 2`. -/
lemma exactQuadDensity_ge_sq_of_triangles_on_domain {p n m : ℕ} [Fact p.Prime]
    (D : Finset (VSpace p n)) (Φ : VSpace p n → VSpace p m)
    (Ω : Finset (VSpace p n × VSpace p n))
    (hΩ_sub : Ω ⊆ D ×ˢ D)
    (hΩ_tri : ∀ x y, (x, y) ∈ Ω → Φ x + Φ y + Φ (-x - y) = 0)
    {ζ : ℝ} (hζ0 : 0 ≤ ζ)
    (hΩ_card : ((p : ℝ) ^ n) ^ 2 * ζ ≤ (Ω.card : ℝ)) :
    ζ ^ 2 ≤ exactQuadDensity D Φ := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hNpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp_pos) n
  let fiber : VSpace p n → Finset (VSpace p n × VSpace p n) :=
    fun s => Ω.filter (fun z => z.1 + z.2 = s)
  have hsum_card : (∑ s : VSpace p n, ((fiber s).card : ℝ)) = (Ω.card : ℝ) := by
    have hnat : (∑ s : VSpace p n, (fiber s).card) = Ω.card := by
      simpa [fiber] using
        (Finset.card_eq_sum_card_fiberwise (f := fun z : VSpace p n × VSpace p n => z.1 + z.2)
          (s := Ω) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    exact_mod_cast hnat
  have hcs : ((Ω.card : ℝ)) ^ 2 ≤ (p : ℝ) ^ n * ∑ s : VSpace p n, ((fiber s).card : ℝ) ^ 2 := by
    rw [← hsum_card]
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (VSpace p n)))
      (f := fun s => ((fiber s).card : ℝ))
    have hcard : ((Finset.univ : Finset (VSpace p n)).card : ℝ) = (p : ℝ) ^ n := by
      simp [VSpace, ZMod.card]
    rwa [hcard] at h1
  let pairSet : Finset ((VSpace p n × VSpace p n) × (VSpace p n × VSpace p n)) :=
    (Ω ×ˢ Ω).filter (fun z => z.1.1 + z.1.2 = z.2.1 + z.2.2)
  have hpair_card : (∑ s : VSpace p n, (fiber s).card ^ 2) = pairSet.card := by
    have hnat : pairSet.card =
        ∑ s : VSpace p n, (pairSet.filter (fun z => z.1.1 + z.1.2 = s)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun z : (VSpace p n × VSpace p n) × (VSpace p n × VSpace p n) => z.1.1 + z.1.2)
        (s := pairSet) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [hnat]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hEq : pairSet.filter (fun z => z.1.1 + z.1.2 = s) = fiber s ×ˢ fiber s := by
      ext ⟨z1, z2⟩
      simp only [pairSet, fiber, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, heq⟩, hs⟩
        exact ⟨⟨h1, hs⟩, ⟨h2, heq.symm.trans hs⟩⟩
      · rintro ⟨⟨h1, hs1⟩, ⟨h2, hs2⟩⟩
        exact ⟨⟨⟨h1, h2⟩, hs1.trans hs2.symm⟩, hs1⟩
    rw [hEq, Finset.card_product, sq]
  let quadSet : Finset (VSpace p n × VSpace p n × VSpace p n) :=
    Finset.univ.filter (fun xab =>
      let x := xab.1; let a := xab.2.1; let b := xab.2.2
      x ∈ D ∧ x + a ∈ D ∧ x + b ∈ D ∧ x + a + b ∈ D ∧
      Φ x + Φ (x + a + b) = Φ (x + a) + Φ (x + b))
  have hpair_le_quad : pairSet.card ≤ exactQuadCount D Φ := by
    rw [exactQuadCount_eq]
    change pairSet.card ≤ quadSet.card
    let φ : (VSpace p n × VSpace p n) × (VSpace p n × VSpace p n) →
        VSpace p n × VSpace p n × VSpace p n :=
      fun z => (z.1.1, z.2.1 - z.1.1, z.2.2 - z.1.1)
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro z hz
      simp only [Finset.mem_coe, pairSet, Finset.mem_filter, Finset.mem_product] at hz
      rcases hz with ⟨⟨hz1, hz2⟩, hsum⟩
      have h1D := Finset.mem_product.mp (hΩ_sub hz1)
      have h2D := Finset.mem_product.mp (hΩ_sub hz2)
      have htri1 := hΩ_tri z.1.1 z.1.2 hz1
      have htri2 := hΩ_tri z.2.1 z.2.2 hz2
      have hsum_neg : -z.1.1 - z.1.2 = -z.2.1 - z.2.2 := by
        calc
          _ = -(z.1.1 + z.1.2) := by abel
          _ = -(z.2.1 + z.2.2) := congrArg Neg.neg hsum
          _ = _ := by abel
      have hΦeq : Φ z.1.1 + Φ z.1.2 = Φ z.2.1 + Φ z.2.2 := by
        rw [hsum_neg] at htri1
        exact add_right_cancel (htri1.trans htri2.symm)
      have h4eq : z.1.1 + (z.2.1 - z.1.1) + (z.2.2 - z.1.1) = z.1.2 := by
        calc
          _ = z.2.1 + z.2.2 - z.1.1 := by abel
          _ = z.1.2 := by rw [← hsum]; abel
      have ha : z.1.1 + (z.2.1 - z.1.1) = z.2.1 := by abel
      have hb : z.1.1 + (z.2.2 - z.1.1) = z.2.2 := by abel
      change φ z ∈ quadSet
      simp only [quadSet, φ, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨h1D.1, ha.symm ▸ h2D.1, hb.symm ▸ h2D.2, h4eq.symm ▸ h1D.2, ?_⟩
      rw [h4eq, ha, hb]
      exact hΦeq
    · intro z1 hz1 z2 hz2 hEq
      simp only [Finset.mem_coe, pairSet, Finset.mem_filter, Finset.mem_product] at hz1 hz2
      simp only [φ, Prod.mk.injEq] at hEq
      rcases hEq with ⟨h11, h21, h22⟩
      have hz21 : z1.2.1 = z2.2.1 := by
        have := congrArg (fun v => v + z1.1.1) h21
        simpa [h11, sub_add_cancel] using this
      have hz22 : z1.2.2 = z2.2.2 := by
        have := congrArg (fun v => v + z1.1.1) h22
        simpa [h11, sub_add_cancel] using this
      have hz12 : z1.1.2 = z2.1.2 := by
        have h1 : z1.1.1 + z1.1.2 = z2.1.1 + z2.1.2 := by
          rw [hz1.2, hz2.2, hz21, hz22]
        rw [h11] at h1
        exact add_left_cancel h1
      ext <;> simp [h11, hz12, hz21, hz22]
  have hsum_le : (∑ s : VSpace p n, ((fiber s).card : ℝ) ^ 2) ≤ (exactQuadCount D Φ : ℝ) := by
    have hcast : (∑ s : VSpace p n, ((fiber s).card : ℝ) ^ 2) = (pairSet.card : ℝ) := by
      exact_mod_cast hpair_card
    rw [hcast]
    exact_mod_cast hpair_le_quad
  have hsq : (((p : ℝ) ^ n) ^ 2 * ζ) ^ 2 ≤ ((Ω.card : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hΩ_card 2
  have hbound : (((p : ℝ) ^ n) ^ 2 * ζ) ^ 2 ≤ (p : ℝ) ^ n * (exactQuadCount D Φ : ℝ) :=
    le_trans hsq (le_trans hcs (mul_le_mul_of_nonneg_left hsum_le (le_of_lt hNpos)))
  unfold exactQuadDensity
  rw [le_div_iff₀ (pow_pos hNpos 3)]
  have hlhs : ζ ^ 2 * ((p : ℝ) ^ n) ^ 3 * (p : ℝ) ^ n = (((p : ℝ) ^ n) ^ 2 * ζ) ^ 2 := by ring
  nlinarith [hbound, hlhs, hNpos]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Master assembly discharging `U4Transfer.U4Steps1to4Hyp` from:
    - `SingleCoverHyp p` (from `DilationPFR.lean`),
    - `TripleExactUpstreamHyp p` (from `TripleExact.lean`),
    - `Steps1to3Hyp p` (Steps 1-3 via `U4Reflection` and `QuadLift`). -/
theorem u4_steps1to4_bridge
    (hSingle : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → SingleCoverHyp p)
    (hTriple : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → TripleExactUpstreamHyp p)
    (hSteps1to3 : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → Steps1to3Hyp p) :
    U4Steps1to4Hyp := by
  intro p _ hp A c hA hc0 hc1 hU3 n f hf δ hδ0 hδ1 D hU4
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hNpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp_pos) n
  -- Step 1-3: obtain `s13 : Steps1to3Output p n A c δ f`.
  obtain ⟨s13⟩ := hSteps1to3 p hp A c hA hc0 hc1 hU3 n f hf δ hδ0 hδ1 hU4
  let R : ℝ := R_param p A c δ
  have hR1 : 1 ≤ R := R_param_ge_one hp hA hc0 hc1 hδ0 hδ1
  have hη0_le1 : eta0_param A c δ ≤ 1 := by
    unfold eta0_param eps0_param kappa_param
    have ht1 : t1_param A c δ ≤ 1 := t1_le_one hA hc0 hc1 hδ0 hδ1
    have ht0 := t1_pos (A := A) hc0 hδ0
    have hδ16 : δ ^ (16 : ℕ) ≤ 1 := pow_le_one₀ (le_of_lt hδ0) hδ1
    have ht2 : (t1_param A c δ) ^ (2 : ℕ) ≤ 1 := pow_le_one₀ (le_of_lt ht0) ht1
    have hk : δ ^ (16 : ℕ) * (t1_param A c δ) ^ (2 : ℕ) / 10 ≤ 1 := by nlinarith
    have hu := u_le_one hA hc0 hc1 hδ0 hδ1
    have hu0 := u_pos (A := A) hc0 hδ0
    have hk0 : 0 ≤ δ ^ (16 : ℕ) * (t1_param A c δ) ^ (2 : ℕ) / 10 := by positivity
    have huk : u_param A c δ * (δ ^ (16 : ℕ) * (t1_param A c δ) ^ (2 : ℕ) / 10) ≤ 1 := by nlinarith
    have h4 : (u_param A c δ * (δ ^ (16 : ℕ) * (t1_param A c δ) ^ (2 : ℕ) / 10)) ^ (4 : ℕ) ≤ 1 :=
      pow_le_one₀ (by positivity) huk
    linarith
  have hr0_le : (r0_param p A c δ : ℝ) ≤ R := by
    unfold R R_param
    have hell := ellp_nonneg (by omega : 2 ≤ p) (eta0_pos hc0 hδ0) hη0_le1
    linarith
  have hη0_ge : (p : ℝ) ^ (-R) ≤ eta0_param A c δ := by
    apply rpow_neg_le_of_ellp_le (by omega) (eta0_pos hc0 hδ0)
    unfold R R_param
    have : (0 : ℝ) ≤ (r0_param p A c δ : ℝ) := Nat.cast_nonneg _
    linarith
  -- Step 4A (`TripleExactBridge`): obtain folded `(M0, F, V1, Ω_final, A_wit, r1, ρ0)`.
  obtain ⟨M0, F, V1, Ω_final, A_wit, r1, ρ0, hV1_dim, hr1_le, hF_dim, hρ0_ge,
      hΩ_sub, hΩ_card, hΩ_tri, hA_wit⟩ :=
    hTriple p hp (hSingle p hp) n R hR1 (r0_param p A c δ) (eta0_param A c δ)
      hr0_le hη0_ge hη0_le1 s13.H' s13.M s13.M_symm s13.low_rank_quads
  -- Step 4B (`QuadLift` on `A_wit` + witness-shift pigeonhole into `s13.H'`).
  have hD0 : 0 ≤ Dstar R := Dstar_nonneg (by linarith)
  let q := orthoDim V1
  let Φ : VSpace p n → VSpace p (q * q) := fun a => matToVec V1 (M0 a - F a)
  have hΦ_tri : ∀ x y, (x, y) ∈ Ω_final → Φ x + Φ y + Φ (-x - y) = 0 := by
    intro x y hxy
    have hinS := hΩ_tri x y hxy
    have h0 := (matToVec_eq_zero_iff_inS V1 _).mpr hinS
    simpa [Φ, map_add] using h0
  let ζ : ℝ := (p : ℝ) ^ (-Dstar R)
  have hζ_pos : 0 < ζ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp_pos) _
  have hquad : ζ ^ 2 ≤ exactQuadDensity A_wit Φ :=
    exactQuadDensity_ge_sq_of_triangles_on_domain A_wit Φ Ω_final
      hΩ_sub hΦ_tri (le_of_lt hζ_pos) hΩ_card
  have hζ2_pos : 0 < ζ ^ 2 := sq_pos_of_pos hζ_pos
  have hζ2_le1 : ζ ^ 2 ≤ 1 := by
    have h1 : ζ ≤ 1 := by
      simpa [ζ] using Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith : -Dstar R ≤ 0)
    exact pow_le_one₀ (le_of_lt hζ_pos) h1
  obtain ⟨Tq, Sq, hHcard⟩ :=
    quad_lift_linearize hA hc0 hc1 hU3 A_wit Φ hζ2_pos hζ2_le1 hquad
  let A_lin : Finset (VSpace p n) := A_wit.filter (fun a => Φ a = Sq + Tq a)
  -- Double-counting over `u0 ∈ V` to fix a single witness basepoint with `u0 + a ∈ s13.H'`.
  let goodWit (u a : VSpace p n) : Prop :=
    u ∈ s13.H' ∧ u + a ∈ s13.H' ∧
      Module.finrank (ZMod p) (LinearMap.range (s13.M u - s13.M (u + a) - M0 a)) ≤ r1
  have hsum_wit : (A_lin.card : ℝ) * (ρ0 * (p : ℝ) ^ n) ≤
      ∑ u : VSpace p n, ((A_lin.filter (fun a => goodWit u a)).card : ℝ) := by
    have hswap :
        ∑ u : VSpace p n, ((A_lin.filter (fun a => goodWit u a)).card : ℝ) =
          ∑ a ∈ A_lin, ((Finset.univ.filter (fun u : VSpace p n => goodWit u a)).card : ℝ) := by
      simp only [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_comm
    rw [hswap]
    calc
      (A_lin.card : ℝ) * (ρ0 * (p : ℝ) ^ n)
          = ∑ _a ∈ A_lin, (ρ0 * (p : ℝ) ^ n) := by simp
      _ ≤ ∑ a ∈ A_lin, ((Finset.univ.filter (fun u : VSpace p n => goodWit u a)).card : ℝ) :=
          Finset.sum_le_sum fun a ha => hA_wit a (Finset.mem_filter.mp ha).1
  have hpick_u0 : ∃ u0 : VSpace p n,
      ρ0 * (A_lin.card : ℝ) ≤ ((A_lin.filter (fun a => goodWit u0 a)).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ u : VSpace p n, ((A_lin.filter (fun a => goodWit u a)).card : ℝ) <
        ∑ _u : VSpace p n, (ρ0 * (A_lin.card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun u _ => hnone u)
    have hrhs : (∑ _u : VSpace p n, (ρ0 * (A_lin.card : ℝ))) = (A_lin.card : ℝ) * (ρ0 * (p : ℝ) ^ n) := by
      simp [VSpace, ZMod.card]; ring
    linarith
  obtain ⟨u0, hu0_card⟩ := hpick_u0
  let A_shift : Finset (VSpace p n) := A_lin.filter (fun a => goodWit u0 a)
  let H_lin : Finset (VSpace p n) := A_shift.image (fun a => u0 + a)
  have hHlin_sub : H_lin ⊆ s13.H' := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨a, ha, rfl⟩
    exact (Finset.mem_filter.mp ha).2.2.1
  have hHlin_eq_card : H_lin.card = A_shift.card := by
    apply Finset.card_image_of_injective
    intro a1 a2 heq
    exact add_left_cancel heq
  let S0_raw : MatSpace p n := s13.M u0 - liftVec V1 Sq + liftVec V1 (Tq u0)
  let T0_raw : VSpace p n →ₗ[ZMod p] MatSpace p n := -((liftVec V1).comp Tq)
  let sym : MatSpace p n →ₗ[ZMod p] MatSpace p n :=
    { toFun := symmetrizeLinear
      map_add' := by
        intro X Y
        apply LinearMap.ext; intro x; funext i
        simp [symmetrizeLinear,transposeLinear,dotV_add_left]
        ring
      map_smul' := by
        intro a X
        apply LinearMap.ext; intro x; funext i
        simp [symmetrizeLinear,transposeLinear,dotV_smul_left]
        ring }
  let S0 := sym S0_raw
  let T0 := sym.comp T0_raw
  have hsym (h : VSpace p n) : S0 + T0 h = sym (S0_raw + T0_raw h) := (map_add sym _ _).symm
  have hP_symm : ∀ h x y, dotV ((S0 + T0 h) x) y = dotV ((S0 + T0 h) y) x := by
    intro h x y
    rw [hsym]
    exact symmetrizeLinear_symm _ x y
  have hHlin_card : (p : ℝ) ^ n * theta4_param p A c δ ≤ (H_lin.card : ℝ) := by
    rw [hHlin_eq_card]
    refine le_trans ?_ hu0_card
    have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
    have hρ0_nn : 0 ≤ ρ0 := le_trans (Real.rpow_nonneg (le_of_lt hp0) _) hρ0_ge
    have hstep1 : ρ0 * (c ^ 2 * (64 : ℝ) ^ (-(A / 4)) * (ζ ^ 2) ^ A * (p : ℝ) ^ n) ≤
        ρ0 * (A_lin.card : ℝ) := mul_le_mul_of_nonneg_left hHcard hρ0_nn
    refine le_trans ?_ hstep1
    have hζ2_eq : (ζ ^ 2) ^ A = (p : ℝ) ^ (-2 * A * Dstar R) := by
      simp only [ζ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp0), ← Real.rpow_mul (le_of_lt hp0)]
      congr 1; push_cast; ring
    have h64_ge : (p : ℝ) ^ (-A) ≤ (64 : ℝ) ^ (-(A / 4)) := by
      have h64le : (64 : ℝ) ≤ (p : ℝ) ^ (4 : ℕ) := by
        have : 64 ≤ p ^ 4 := by
          have : 5 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp 4
          omega
        exact_mod_cast this
      rw [Real.rpow_neg hp0.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 64)]
      apply inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
      calc
        (64 : ℝ) ^ (A / 4) ≤ ((p : ℝ) ^ (4 : ℕ)) ^ (A / 4) :=
          Real.rpow_le_rpow (by norm_num) h64le (by linarith)
        _ = (p : ℝ) ^ A := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp0)]
          congr 1; push_cast; ring
    have hD1 : 1 ≤ Dstar R := by
      unfold Dstar
      have hC := one_le_C1
      have hpow : (1 : ℝ) ≤ C1 ^ (170 : ℕ) := one_le_pow₀ hC
      nlinarith [hR1]
    have hprod_ge : (p : ℝ) ^ (-4 * A * Dstar R) ≤
        ρ0 * ((64 : ℝ) ^ (-(A / 4)) * (ζ ^ 2) ^ A) := by
      rw [hζ2_eq]
      calc
        (p : ℝ) ^ (-4 * A * Dstar R)
            ≤ (p : ℝ) ^ (-Dstar R + (-A + (-2 * A * Dstar R))) := by
              apply Real.rpow_le_rpow_of_exponent_le hp1
              nlinarith
        _ = (p : ℝ) ^ (-Dstar R) * ((p : ℝ) ^ (-A) * (p : ℝ) ^ (-2 * A * Dstar R)) := by
              rw [Real.rpow_add hp0, Real.rpow_add hp0]
        _ ≤ ρ0 * ((64 : ℝ) ^ (-(A / 4)) * (p : ℝ) ^ (-2 * A * Dstar R)) :=
              mul_le_mul hρ0_ge
                (mul_le_mul_of_nonneg_right h64_ge (Real.rpow_nonneg (le_of_lt hp0) _))
                (by positivity) hρ0_nn
    unfold theta4_param
    have hmul : (p : ℝ) ^ n * (c ^ 2 * (p : ℝ) ^ (-4 * A * Dstar R)) ≤
        ρ0 * (c ^ 2 * (64 : ℝ) ^ (-(A / 4)) * (ζ ^ 2) ^ A * (p : ℝ) ^ n) := by
      have h1 : c ^ 2 * (p : ℝ) ^ (-4 * A * Dstar R) ≤
          c ^ 2 * (ρ0 * ((64 : ℝ) ^ (-(A / 4)) * (ζ ^ 2) ^ A)) :=
        mul_le_mul_of_nonneg_left hprod_ge (sq_nonneg c)
      nlinarith [hNpos]
    exact hmul
  have hHlin_rank : ∀ h ∈ H_lin,
      (Module.finrank (ZMod p) (LinearMap.range (s13.M h - (S0 + T0 h))) : ℝ) ≤ 8 * Dstar R := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨a, ha, rfl⟩
    have ha_lin : a ∈ A_lin := (Finset.mem_filter.mp ha).1
    have ha_wit : goodWit u0 a := (Finset.mem_filter.mp ha).2
    have hmatch : Φ a = Sq + Tq a := (Finset.mem_filter.mp ha_lin).2
    -- Raw difference decomposition: `M (u0 + a) - (S0_raw + T0_raw (u0 + a))`.
    have hraw_eq : s13.M (u0 + a) - (S0_raw + T0_raw (u0 + a)) =
        -(s13.M u0 - s13.M (u0 + a) - M0 a) - F a -
          ((M0 a - F a) - (liftVec V1 Sq + liftVec V1 (Tq a))) := by
      ext x i
      simp only [S0_raw, T0_raw, LinearMap.neg_apply, LinearMap.comp_apply, map_add,
        LinearMap.sub_apply, LinearMap.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.add_apply]
      ring
    have hmat0 : matToVec V1 ((M0 a - F a) - (liftVec V1 Sq + liftVec V1 (Tq a))) = 0 := by
      rw [map_sub, map_add]
      change Φ a - (matToVec V1 (liftVec V1 Sq) + matToVec V1 (liftVec V1 (Tq a))) = 0
      rw [matToVec_liftVec, matToVec_liftVec, hmatch, sub_self]
    have hrk3 : Module.finrank (ZMod p)
        (LinearMap.range ((M0 a - F a) - (liftVec V1 Sq + liftVec V1 (Tq a)))) ≤
          2 * Nat.floor (Dstar R) := by
      have hinS0 := (matToVec_eq_zero_iff_inS V1 _).mp hmat0
      have h1 := finrank_range_le_of_inS hinS0
      omega
    have hrk_raw : Module.finrank (ZMod p)
        (LinearMap.range (s13.M (u0 + a) - (S0_raw + T0_raw (u0 + a)))) ≤
          r1 + Nat.floor (Dstar R) + 2 * Nat.floor (Dstar R) := by
      have hsub_rk : ∀ (X Y : MatSpace p n),
          Module.finrank (ZMod p) (LinearMap.range (X - Y)) ≤
            Module.finrank (ZMod p) (LinearMap.range X) +
            Module.finrank (ZMod p) (LinearMap.range Y) := by
        intro X Y
        have hle : LinearMap.range (X - Y) ≤ LinearMap.range X ⊔ LinearMap.range Y := by
          rintro _ ⟨v, rfl⟩
          rw [LinearMap.sub_apply, sub_eq_add_neg]
          exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨-v, by simp⟩
        exact le_trans (Submodule.finrank_mono hle) (finrank_sup_le_add _ _)
      have hneg_rk : ∀ (X : MatSpace p n),
          Module.finrank (ZMod p) (LinearMap.range (-X)) =
            Module.finrank (ZMod p) (LinearMap.range X) := by
        intro X
        rw [LinearMap.range_neg]
      rw [hraw_eq]
      have h1 := hsub_rk (-(s13.M u0 - s13.M (u0 + a) - M0 a) - F a)
        ((M0 a - F a) - (liftVec V1 Sq + liftVec V1 (Tq a)))
      have h2 := hsub_rk (-(s13.M u0 - s13.M (u0 + a) - M0 a)) (F a)
      rw [hneg_rk] at h2
      have h3 := ha_wit.2.2
      have h4 := hF_dim a
      omega
    -- Symmetrization at most doubles the rank since `s13.M (u0 + a)` is symmetric.
    rw [hsym]
    have hr := finrank_sub_symmetrize_le hp (s13.M (u0 + a))
      (S0_raw + T0_raw (u0 + a)) (s13.M_symm _)
    have hnat : Module.finrank (ZMod p)
        (LinearMap.range (s13.M (u0 + a) - sym (S0_raw + T0_raw (u0 + a)))) ≤
        8 * Nat.floor (Dstar R) := hr.trans (by omega)
    exact (Nat.cast_le.mpr hnat).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.floor_le hD0) (by norm_num))
  exact step5_mode_extraction hp hA hc0 hc1 hδ0 hδ1 f hf {
    J := s13.J
    hJ := s13.hJ
    Q := s13.Q
    a := s13.a
    M := s13.M
    b_vec := s13.b_vec
    M_symm := s13.M_symm
    S0 := S0
    T0 := T0
    P_symm := hP_symm
    H'' := H_lin
    H''_card := hHlin_card
    H''_corr := fun h hh => s13.H'_corr h (hHlin_sub hh)
    H''_rank := hHlin_rank
    bad := s13.bad
    bad_dec := s13.bad_dec
    H''_bad := fun h hh => s13.H'_bad h (hHlin_sub hh)
    good_cover := s13.good_cover
  }

end

end Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
