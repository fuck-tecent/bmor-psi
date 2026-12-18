import Mathlib
import Conjectures.BenGreen.U4Quadratic
import Conjectures.BenGreen.U4Transfer.DilationPFRBridge
import Conjectures.BenGreen.U4Transfer.U4TransferRoot
import Conjectures.BenGreen.U4Transfer.TripleExactBridge
import Conjectures.BenGreen.U4Mixture.BoxNorm

/-!
# Affine Matrix Fitting for `Conjectures.BenGreen.U4Mixture`

Proves Steps 2 and 3 of `U4Mixture`:
1. `exists_hQuad_log`: adapts `Conjectures.BenGreen.U4Quadratic` into `QuadLift.HQuadHyp`.
2. `det_symm_rank_fit`: deterministic symmetric matrix rank-metric linearization using
   `DilationPFRBridge`, `U4TransferRoot.single_cover_of_dilation_pfr`,
   `TripleExactBridge.triple_exact_bridge`, and `QuadLift.quad_lift_linearize`.
3. `det_rect_rank_fit`: deterministic rectangular `j × k` matrix rank-metric linearization via
   symmetric block embedding `T ↦ upperMat T + transposeLinear (upperMat T)` into `m = max i (j + k)`.
4. `mixture_rank_fit`: subprobability matrix mixture reduction via finite product sampling and
   elementary Hoeffding concentration + union bound over all affine matrix maps.
-/

namespace Conjectures.BenGreen.U4Mixture.AffineFit

noncomputable section

open scoped BigOperators
open Finset Classical
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.SubspaceSelect
open Conjectures.BenGreen.U4Transfer.MatrixExact
  hiding inS_add inS_neg inS_sub dotV_comm
open Conjectures.BenGreen.U4Transfer.InterCoverAndSchedule
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
open Conjectures.BenGreen.U4Transfer.TripleExactBridge
open Conjectures.BenGreen.U4Transfer.DilationPFRBridge
open Conjectures.BenGreen.U4TransferRoot
open Conjectures.BenGreen.U4Mixture.BoxNorm

/-! ## Section 1: Adapting `U4Quadratic` into `QuadLift.HQuadHyp` -/

lemma one_le_log_of_five_le {p : ℕ} (hp : 5 ≤ p) : (1 : ℝ) ≤ Real.log (p : ℝ) := by
  have hexp : Real.exp 1 ≤ (p : ℝ) := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp

lemma exists_hQuad_log :
    ∃ K_q : ℝ, 1 ≤ K_q ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        HQuadHyp p (K_q * Real.log (p : ℝ)) ((2 : ℝ) ^ (-(K_q * Real.log (p : ℝ)))) := by
  obtain ⟨K0, hK0_pos, hU4Q⟩ := Conjectures.BenGreen.U4Quadratic
  refine ⟨max K0 1, le_max_right _ _, ?_⟩
  intro p _ hp n V f hf δ hδ0 hδ1 D hU3
  obtain ⟨ψ, hdeg, hcorr⟩ := hU4Q p hp n f hf δ hδ0 hδ1 hU3
  refine ⟨ψ, hdeg, ?_⟩
  set K_q : ℝ := max K0 1
  set A : ℝ := K_q * Real.log (p : ℝ)
  have hlog_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_log_of_five_le hp)
  have hK0_le : K0 * Real.log (p : ℝ) ≤ A :=
    mul_le_mul_of_nonneg_right (le_max_left K0 1) hlog_pos.le
  have hhalf_pos : 0 < δ / 2 := by linarith
  have hhalf_le : δ / 2 ≤ 1 := by linarith
  have hpow_eq : (2 : ℝ) ^ (-A) * δ ^ A = (δ / 2) ^ A := by
    rw [Real.div_rpow hδ0.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_eq_mul_inv, mul_comm]
  rw [hpow_eq]
  exact (Real.rpow_le_rpow_of_exponent_ge hhalf_pos hhalf_le hK0_le).trans hcorr

/-! ## Section 2: Deterministic Symmetric Matrix Rank-Metric Linearization -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Deterministic symmetric matrix rank-metric fit on `VSpace p m`. -/
theorem det_symm_rank_fit {p m : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {A c : ℝ} (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hU3 : HQuadHyp p A c)
    {R : ℝ} (hR1 : 1 ≤ R)
    {r0 : ℕ} {η0 : ℝ} (hr0_le : (r0 : ℝ) ≤ R) (hη0_ge : (p : ℝ) ^ (-R) ≤ η0) (hη0_le1 : η0 ≤ 1)
    (H' : Finset (VSpace p m)) (M : VSpace p m → MatSpace p m)
    (hMsym : ∀ h x y, dotV (M h x) y = dotV (M h y) x)
    (hquads : η0 * ((p : ℝ) ^ m) ^ 3 ≤
      ((Finset.univ.filter (fun q : VSpace p m × VSpace p m × VSpace p m =>
        q.1 ∈ H' ∧ q.2.1 ∈ H' ∧ q.2.2 ∈ H' ∧ (q.1 + q.2.1 - q.2.2) ∈ H' ∧
        Module.finrank (ZMod p)
          (LinearMap.range (M q.1 + M q.2.1 - M q.2.2 - M (q.1 + q.2.1 - q.2.2))) ≤ r0)).card : ℝ)) :
    ∃ (S0 : MatSpace p m) (T0 : VSpace p m →ₗ[ZMod p] MatSpace p m) (H_lin : Finset (VSpace p m)),
      H_lin ⊆ H' ∧
      (p : ℝ) ^ m * (c ^ 2 * (p : ℝ) ^ (-4 * A * Dstar R)) ≤ (H_lin.card : ℝ) ∧
      (∀ h ∈ H_lin,
        Module.finrank (ZMod p) (LinearMap.range (M h - (S0 + T0 h))) ≤ 8 * Nat.floor (Dstar R)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hNpos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hp_pos) m
  have hSingle : SingleCoverHyp p := single_cover_of_dilation_pfr hp (dilation_pfr_hyp p)
  obtain ⟨M0, F, V1, Ω_final, A_wit, r1, ρ0, hV1_dim, hr1_le, hF_dim, hρ0_ge,
      hΩ_sub, hΩ_card, hΩ_tri, hA_wit⟩ :=
    triple_exact_bridge hp hSingle m R hR1 r0 η0 hr0_le hη0_ge hη0_le1 H' M hMsym hquads
  have hD0 : 0 ≤ Dstar R := Dstar_nonneg (by linarith)
  let q := orthoDim V1
  let Φ : VSpace p m → VSpace p (q * q) := fun a => matToVec V1 (M0 a - F a)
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
  let A_lin : Finset (VSpace p m) := A_wit.filter (fun a => Φ a = Sq + Tq a)
  let goodWit (u a : VSpace p m) : Prop :=
    u ∈ H' ∧ u + a ∈ H' ∧
      Module.finrank (ZMod p) (LinearMap.range (M u - M (u + a) - M0 a)) ≤ r1
  have hsum_wit : (A_lin.card : ℝ) * (ρ0 * (p : ℝ) ^ m) ≤
      ∑ u : VSpace p m, ((A_lin.filter (fun a => goodWit u a)).card : ℝ) := by
    have hswap :
        ∑ u : VSpace p m, ((A_lin.filter (fun a => goodWit u a)).card : ℝ) =
          ∑ a ∈ A_lin, ((Finset.univ.filter (fun u : VSpace p m => goodWit u a)).card : ℝ) := by
      simp only [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_comm
    rw [hswap]
    calc
      (A_lin.card : ℝ) * (ρ0 * (p : ℝ) ^ m)
          = ∑ _a ∈ A_lin, (ρ0 * (p : ℝ) ^ m) := by simp
      _ ≤ ∑ a ∈ A_lin, ((Finset.univ.filter (fun u : VSpace p m => goodWit u a)).card : ℝ) :=
          Finset.sum_le_sum fun a ha => hA_wit a (Finset.mem_filter.mp ha).1
  have hpick_u0 : ∃ u0 : VSpace p m,
      ρ0 * (A_lin.card : ℝ) ≤ ((A_lin.filter (fun a => goodWit u0 a)).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ u : VSpace p m, ((A_lin.filter (fun a => goodWit u a)).card : ℝ) <
        ∑ _u : VSpace p m, (ρ0 * (A_lin.card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun u _ => hnone u)
    have hrhs : (∑ _u : VSpace p m, (ρ0 * (A_lin.card : ℝ))) = (A_lin.card : ℝ) * (ρ0 * (p : ℝ) ^ m) := by
      simp [VSpace, ZMod.card]; ring
    linarith
  obtain ⟨u0, hu0_card⟩ := hpick_u0
  let A_shift : Finset (VSpace p m) := A_lin.filter (fun a => goodWit u0 a)
  let H_lin : Finset (VSpace p m) := A_shift.image (fun a => u0 + a)
  have hHlin_sub : H_lin ⊆ H' := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨a, ha, rfl⟩
    exact (Finset.mem_filter.mp ha).2.2.1
  have hHlin_eq_card : H_lin.card = A_shift.card :=
    Finset.card_image_of_injective _ (fun _ _ heq => add_left_cancel heq)
  let S0_raw : MatSpace p m := M u0 - liftVec V1 Sq + liftVec V1 (Tq u0)
  let T0_raw : VSpace p m →ₗ[ZMod p] MatSpace p m := -((liftVec V1).comp Tq)
  let sym : MatSpace p m →ₗ[ZMod p] MatSpace p m :=
    { toFun := symmetrizeLinear
      map_add' := by
        intro X Y; apply LinearMap.ext; intro x; funext i
        simp [symmetrizeLinear, transposeLinear, dotV_add_left]; ring
      map_smul' := by
        intro a X; apply LinearMap.ext; intro x; funext i
        simp [symmetrizeLinear, transposeLinear, dotV_smul_left]; ring }
  let S0 := sym S0_raw
  let T0 := sym.comp T0_raw
  have hsym (h : VSpace p m) : S0 + T0 h = sym (S0_raw + T0_raw h) := (map_add sym _ _).symm
  refine ⟨S0, T0, H_lin, hHlin_sub, ?_, ?_⟩
  · rw [hHlin_eq_card]
    refine le_trans ?_ hu0_card
    have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
    have hρ0_nn : 0 ≤ ρ0 := le_trans (Real.rpow_nonneg (le_of_lt hp0) _) hρ0_ge
    have hstep1 : ρ0 * (c ^ 2 * (64 : ℝ) ^ (-(A / 4)) * (ζ ^ 2) ^ A * (p : ℝ) ^ m) ≤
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
      calc (64 : ℝ) ^ (A / 4) ≤ ((p : ℝ) ^ (4 : ℕ)) ^ (A / 4) :=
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
      calc (p : ℝ) ^ (-4 * A * Dstar R)
          ≤ (p : ℝ) ^ (-Dstar R + (-A + (-2 * A * Dstar R))) := by
            apply Real.rpow_le_rpow_of_exponent_le hp1
            nlinarith
        _ = (p : ℝ) ^ (-Dstar R) * ((p : ℝ) ^ (-A) * (p : ℝ) ^ (-2 * A * Dstar R)) := by
            rw [Real.rpow_add hp0, Real.rpow_add hp0]
        _ ≤ ρ0 * ((64 : ℝ) ^ (-(A / 4)) * (p : ℝ) ^ (-2 * A * Dstar R)) :=
            mul_le_mul hρ0_ge
              (mul_le_mul_of_nonneg_right h64_ge (Real.rpow_nonneg (le_of_lt hp0) _))
              (by positivity) hρ0_nn
    have h1 : c ^ 2 * (p : ℝ) ^ (-4 * A * Dstar R) ≤
        c ^ 2 * (ρ0 * ((64 : ℝ) ^ (-(A / 4)) * (ζ ^ 2) ^ A)) :=
      mul_le_mul_of_nonneg_left hprod_ge (sq_nonneg c)
    nlinarith [hNpos]
  · intro h hh
    rcases Finset.mem_image.mp hh with ⟨a, ha, rfl⟩
    have ha_lin : a ∈ A_lin := (Finset.mem_filter.mp ha).1
    have ha_wit : goodWit u0 a := (Finset.mem_filter.mp ha).2
    have hmatch : Φ a = Sq + Tq a := (Finset.mem_filter.mp ha_lin).2
    have hraw_eq : M (u0 + a) - (S0_raw + T0_raw (u0 + a)) =
        -(M u0 - M (u0 + a) - M0 a) - F a -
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
        (LinearMap.range (M (u0 + a) - (S0_raw + T0_raw (u0 + a)))) ≤
          r1 + Nat.floor (Dstar R) + 2 * Nat.floor (Dstar R) := by
      have hsub_rk : ∀ (X Y : MatSpace p m),
          Module.finrank (ZMod p) (LinearMap.range (X - Y)) ≤
            Module.finrank (ZMod p) (LinearMap.range X) +
            Module.finrank (ZMod p) (LinearMap.range Y) := by
        intro X Y
        have hle : LinearMap.range (X - Y) ≤ LinearMap.range X ⊔ LinearMap.range Y := by
          rintro _ ⟨v, rfl⟩
          rw [LinearMap.sub_apply, sub_eq_add_neg]
          exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨-v, by simp⟩
        exact le_trans (Submodule.finrank_mono hle) (finrank_sup_le_add _ _)
      have hneg_rk : ∀ (X : MatSpace p m),
          Module.finrank (ZMod p) (LinearMap.range (-X)) =
            Module.finrank (ZMod p) (LinearMap.range X) := fun X => by rw [LinearMap.range_neg]
      rw [hraw_eq]
      have h1 := hsub_rk (-(M u0 - M (u0 + a) - M0 a) - F a)
        ((M0 a - F a) - (liftVec V1 Sq + liftVec V1 (Tq a)))
      have h2 := hsub_rk (-(M u0 - M (u0 + a) - M0 a)) (F a)
      rw [hneg_rk] at h2
      have h3 := ha_wit.2.2
      have h4 := hF_dim a
      omega
    rw [hsym]
    have hr := finrank_sub_symmetrize_le hp (M (u0 + a))
      (S0_raw + T0_raw (u0 + a)) (hMsym _)
    exact hr.trans (by omega)

/-! ## Section 3: Deterministic Rectangular Matrix Rank-Metric Linearization -/

/-- Upper-right block linear embedding `(Fin j → Fin k → ZMod p) →ₗ MatSpace p m` for `j + k ≤ m`. -/
def upperMat {p j k m : ℕ} (hjk : j + k ≤ m) :
    (Fin j → Fin k → ZMod p) →ₗ[ZMod p] MatSpace p m where
  toFun T :=
    { toFun := fun v t =>
        if ht : t.1 < j then ∑ b : Fin k, T ⟨t.1, ht⟩ b * v ⟨j + b.1, by omega⟩ else 0
      map_add' := fun v₁ v₂ => by
        ext t; by_cases ht : t.1 < j
        · simp [ht, mul_add, Finset.sum_add_distrib]
        · simp [ht]
      map_smul' := fun c v => by
        ext t; by_cases ht : t.1 < j
        · simp [ht, Finset.mul_sum, mul_left_comm]
        · simp [ht] }
  map_add' T₁ T₂ := by
    apply LinearMap.ext; intro v; ext t
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
    by_cases ht : t.1 < j
    · simp [ht, add_mul, Finset.sum_add_distrib]
    · simp [ht]
  map_smul' c T := by
    apply LinearMap.ext; intro v; ext t
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul]
    by_cases ht : t.1 < j
    · simp [ht, Finset.mul_sum, mul_assoc]
    · simp [ht]

/-- Symmetric block embedding `embMat T = upperMat T + (upperMat T)ᵀ`. -/
def embMat {p j k m : ℕ} (hjk : j + k ≤ m) :
    (Fin j → Fin k → ZMod p) →ₗ[ZMod p] MatSpace p m where
  toFun T := upperMat hjk T + transposeLinear (upperMat hjk T)
  map_add' T₁ T₂ := by
    apply LinearMap.ext; intro v; ext t
    simp [map_add, transposeLinear, dotV_add_left]; ring
  map_smul' c T := by
    apply LinearMap.ext; intro v; ext t
    simp [map_smul, transposeLinear, dotV_smul_left]

lemma embMat_symm {p j k m : ℕ} (hjk : j + k ≤ m) (T : Fin j → Fin k → ZMod p)
    (x y : VSpace p m) : dotV (embMat hjk T x) y = dotV (embMat hjk T y) x := by
  simp only [embMat, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    dotV_add_left, dotV_transposeLinear]
  exact add_comm _ _

lemma finrank_upperMat_le {p j k m : ℕ} [Fact p.Prime] (hjk : j + k ≤ m)
    (T : Fin j → Fin k → ZMod p) :
    Module.finrank (ZMod p) (LinearMap.range (upperMat hjk T)) ≤ matRank T := by
  -- Factor `upperMat hjk T = ι_Y ∘ (Matrix.toLin' T) ∘ π_W`
  let π_W : VSpace p m →ₗ[ZMod p] (Fin k → ZMod p) :=
    { toFun := fun v b => v ⟨j + b.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ι_Y : (Fin j → ZMod p) →ₗ[ZMod p] VSpace p m :=
    { toFun := fun y t => if ht : t.1 < j then y ⟨t.1, ht⟩ else 0
      map_add' := fun y₁ y₂ => by
        ext t; by_cases ht : t.1 < j <;> simp [ht]
      map_smul' := fun c y => by
        ext t; by_cases ht : t.1 < j <;> simp [ht] }
  have hfac : upperMat hjk T = ι_Y.comp ((Matrix.toLin' T).comp π_W) := by
    apply LinearMap.ext; intro v; ext t
    simp only [upperMat, ι_Y, π_W, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
    by_cases ht : t.1 < j
    · simp only [ht, ↓reduceDIte]; rfl
    · simp only [ht, ↓reduceDIte]
  rw [hfac]
  have h1 : LinearMap.range (ι_Y.comp ((Matrix.toLin' T).comp π_W)) ≤
      Submodule.map ι_Y (LinearMap.range (Matrix.toLin' T)) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨Matrix.toLin' T (π_W v), ⟨π_W v, rfl⟩, rfl⟩
  exact (Submodule.finrank_mono h1).trans (Submodule.finrank_map_le _ _)

lemma finrank_embMat_le {p j k m : ℕ} [Fact p.Prime] (hjk : j + k ≤ m)
    (T : Fin j → Fin k → ZMod p) :
    Module.finrank (ZMod p) (LinearMap.range (embMat hjk T)) ≤ 2 * matRank T := by
  change Module.finrank (ZMod p) (LinearMap.range (upperMat hjk T + transposeLinear (upperMat hjk T))) ≤ _
  have hle : LinearMap.range (upperMat hjk T + transposeLinear (upperMat hjk T)) ≤
      LinearMap.range (upperMat hjk T) ⊔ LinearMap.range (transposeLinear (upperMat hjk T)) := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have h1 := (Submodule.finrank_mono hle).trans (finrank_sup_le_add _ _)
  rw [finrank_range_transpose_le (upperMat hjk T)] at h1
  have h2 := finrank_upperMat_le hjk T
  omega

/-- Linear projection `projMat : MatSpace p m →ₗ (Fin j → Fin k → ZMod p)` reading the upper-right block. -/
def projMat {p j k m : ℕ} (hjk : j + k ≤ m) :
    MatSpace p m →ₗ[ZMod p] (Fin j → Fin k → ZMod p) where
  toFun A a b := (A (Pi.single ⟨j + b.1, by omega⟩ 1)) ⟨a.1, by omega⟩
  map_add' A₁ A₂ := by ext a b; simp
  map_smul' c A := by ext a b; simp

lemma projMat_embMat {p j k m : ℕ} (hjk : j + k ≤ m) (T : Fin j → Fin k → ZMod p) :
    projMat hjk (embMat hjk T) = T := by
  ext a b
  simp only [projMat, embMat, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply]
  have h1 : (upperMat hjk T (Pi.single ⟨j + b.1, by omega⟩ 1)) ⟨a.1, by omega⟩ = T a b := by
    simp only [upperMat, LinearMap.coe_mk, AddHom.coe_mk, a.2, ↓reduceDIte]
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      have hne : (⟨j + b'.1, by omega⟩ : Fin m) ≠ ⟨j + b.1, by omega⟩ := by
        intro heq; apply hb'; ext
        have := congrArg Fin.val heq; simp at this; omega
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ b) h
  have h2 : (transposeLinear (upperMat hjk T) (Pi.single ⟨j + b.1, by omega⟩ 1)) ⟨a.1, by omega⟩ = 0 := by
    simp only [transposeLinear, LinearMap.coe_mk, AddHom.coe_mk, dotV]
    rw [Finset.sum_eq_single ⟨j + b.1, by omega⟩]
    · simp only [Pi.single_eq_same, mul_one, upperMat, LinearMap.coe_mk, AddHom.coe_mk]
      have hnot : ¬ (j + b.1 < j) := by omega
      simp [hnot]
    · intro t _ ht; simp [Pi.single_eq_of_ne ht]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, add_zero]

lemma matRank_projMat_le {p j k m : ℕ} [Fact p.Prime] (hjk : j + k ≤ m) (A : MatSpace p m) :
    matRank (projMat hjk A) ≤ Module.finrank (ZMod p) (LinearMap.range A) := by
  let ι_W : (Fin k → ZMod p) →ₗ[ZMod p] VSpace p m :=
    { toFun := fun w => ∑ b : Fin k, w b • Pi.single (⟨j + b.1, by omega⟩ : Fin m) (1 : ZMod p)
      map_add' := fun w₁ w₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [Finset.smul_sum, smul_smul] }
  let π_Y : VSpace p m →ₗ[ZMod p] (Fin j → ZMod p) :=
    { toFun := fun v a => v ⟨a.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfac : Matrix.toLin' (projMat hjk A) = π_Y.comp (A.comp ι_W) := by
    apply LinearMap.ext; intro w; ext a
    change ∑ b : Fin k, projMat hjk A a b * w b = _
    simp only [π_Y, ι_W, projMat, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  unfold matRank
  rw [hfac]
  have h1 : LinearMap.range (π_Y.comp (A.comp ι_W)) ≤ Submodule.map π_Y (LinearMap.range A) := by
    rintro _ ⟨w, rfl⟩
    exact ⟨A (ι_W w), ⟨ι_W w, rfl⟩, rfl⟩
  exact (Submodule.finrank_mono h1).trans (Submodule.finrank_map_le _ _)

/-- Deterministic rectangular `j × k` matrix rank-metric fit on `VSpace p i`. -/
theorem det_rect_rank_fit {p i j k : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {A c : ℝ} (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hU3 : HQuadHyp p A c)
    {R : ℝ} (hR1 : 1 ≤ R)
    {r0 : ℕ} {η0 : ℝ} (hr0_le : ((2 * r0 : ℕ) : ℝ) ≤ R) (hη0_ge : (p : ℝ) ^ (-R) ≤ η0) (hη0_le1 : η0 ≤ 1)
    (B : Finset (VSpace p i)) (F : VSpace p i → (Fin j → Fin k → ZMod p))
    (hquads : η0 * ((p : ℝ) ^ i) ^ 3 ≤
      ((Finset.univ.filter (fun q : VSpace p i × VSpace p i × VSpace p i =>
        q.1 ∈ B ∧ q.2.1 ∈ B ∧ q.2.2 ∈ B ∧ (q.1 + q.2.1 - q.2.2) ∈ B ∧
        matRank (F q.1 + F q.2.1 - F q.2.2 - F (q.1 + q.2.1 - q.2.2)) ≤ r0)).card : ℝ)) :
    ∃ (B0 : Fin j → Fin k → ZMod p) (L0 : VSpace p i →ₗ[ZMod p] (Fin j → Fin k → ZMod p))
      (B_lin : Finset (VSpace p i)),
      B_lin ⊆ B ∧
      (p : ℝ) ^ i * (c ^ 2 * (p : ℝ) ^ (-4 * A * Dstar R)) ≤ (B_lin.card : ℝ) ∧
      (∀ x ∈ B_lin, matRank (F x - (B0 + L0 x)) ≤ 8 * Nat.floor (Dstar R)) := by
  set m := max i (j + k)
  have him : i ≤ m := le_max_left _ _
  have hjk : j + k ≤ m := le_max_right _ _
  -- Linear equivalence `VSpace p m ≃ₗ VSpace p i × VSpace p (m - i)`
  let eSplit : VSpace p m ≃ₗ[ZMod p] (VSpace p i × VSpace p (m - i)) :=
    { toFun := fun v => (fun a => v ⟨a.1, by omega⟩, fun b => v ⟨i + b.1, by omega⟩)
      invFun := fun xu t =>
        if ht : t.1 < i then xu.1 ⟨t.1, ht⟩ else xu.2 ⟨t.1 - i, by omega⟩
      left_inv := fun v => by
        ext t; dsimp only; by_cases ht : t.1 < i
        · simp [ht]
        · simp only [ht, ↓reduceDIte]; congr 1; ext; dsimp; omega
      right_inv := fun ⟨x, u⟩ => by
        ext a
        · simp [a.2]
        · have hnot : ¬ (i + a.1 < i) := by omega
          simp [hnot]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let π_X : VSpace p m →ₗ[ZMod p] VSpace p i := (LinearMap.fst (ZMod p) _ _).comp eSplit.toLinearMap
  let H' : Finset (VSpace p m) := Finset.univ.filter (fun v => π_X v ∈ B)
  let M : VSpace p m → MatSpace p m := fun v => embMat hjk (F (π_X v))
  have hMsym : ∀ h x y, dotV (M h x) y = dotV (M h y) x := fun h x y => embMat_symm hjk _ x y
  -- Count low-rank quadruples in `VSpace p m`
  have hquads_m : η0 * ((p : ℝ) ^ m) ^ 3 ≤
      ((Finset.univ.filter (fun q : VSpace p m × VSpace p m × VSpace p m =>
        q.1 ∈ H' ∧ q.2.1 ∈ H' ∧ q.2.2 ∈ H' ∧ (q.1 + q.2.1 - q.2.2) ∈ H' ∧
        Module.finrank (ZMod p)
          (LinearMap.range (M q.1 + M q.2.1 - M q.2.2 - M (q.1 + q.2.1 - q.2.2))) ≤ 2 * r0)).card : ℝ) := by
    let Q_i : Finset (VSpace p i × VSpace p i × VSpace p i) :=
      Finset.univ.filter (fun q =>
        q.1 ∈ B ∧ q.2.1 ∈ B ∧ q.2.2 ∈ B ∧ (q.1 + q.2.1 - q.2.2) ∈ B ∧
        matRank (F q.1 + F q.2.1 - F q.2.2 - F (q.1 + q.2.1 - q.2.2)) ≤ r0)
    let Q_m : Finset (VSpace p m × VSpace p m × VSpace p m) :=
      Finset.univ.filter (fun q =>
        q.1 ∈ H' ∧ q.2.1 ∈ H' ∧ q.2.2 ∈ H' ∧ (q.1 + q.2.1 - q.2.2) ∈ H' ∧
        Module.finrank (ZMod p)
          (LinearMap.range (M q.1 + M q.2.1 - M q.2.2 - M (q.1 + q.2.1 - q.2.2))) ≤ 2 * r0)
    let e3 : (VSpace p i × VSpace p i × VSpace p i) × (VSpace p (m - i) × VSpace p (m - i) × VSpace p (m - i)) ≃
        (VSpace p m × VSpace p m × VSpace p m) :=
      { toFun := fun ⟨⟨x₁, x₂, x₃⟩, ⟨u₁, u₂, u₃⟩⟩ =>
          (eSplit.symm (x₁, u₁), eSplit.symm (x₂, u₂), eSplit.symm (x₃, u₃))
        invFun := fun ⟨v₁, v₂, v₃⟩ =>
          (((eSplit v₁).1, (eSplit v₂).1, (eSplit v₃).1),
           ((eSplit v₁).2, (eSplit v₂).2, (eSplit v₃).2))
        left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => by simp
        right_inv := fun ⟨_, _, _⟩ => by simp }
    have hcard_ge : Q_i.card * (p ^ (m - i)) ^ 3 ≤ Q_m.card := by
      have hcard_prod : (Q_i ×ˢ (Finset.univ : Finset (VSpace p (m - i) × VSpace p (m - i) × VSpace p (m - i)))).card =
          Q_i.card * (p ^ (m - i)) ^ 3 := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
        simp [VSpace, ZMod.card, pow_three]
      rw [← hcard_prod]
      refine Finset.card_le_card_of_injOn e3 ?_ (fun _ _ _ _ h => e3.injective h)
      rintro ⟨⟨x₁, x₂, x₃⟩, ⟨u₁, u₂, u₃⟩⟩ hmem
      simp only [Finset.mem_coe, Finset.mem_product, Q_i, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true] at hmem
      rcases hmem with ⟨hx1, hx2, hx3, hx4, hrk⟩
      simp only [Finset.mem_coe, Q_m, Finset.mem_filter, Finset.mem_univ, true_and, e3,
        Equiv.coe_fn_mk, H']
      have hπ1 : π_X (eSplit.symm (x₁, u₁)) = x₁ := by simp [π_X]
      have hπ2 : π_X (eSplit.symm (x₂, u₂)) = x₂ := by simp [π_X]
      have hπ3 : π_X (eSplit.symm (x₃, u₃)) = x₃ := by simp [π_X]
      have hπ4 : π_X (eSplit.symm (x₁, u₁) + eSplit.symm (x₂, u₂) - eSplit.symm (x₃, u₃)) =
          x₁ + x₂ - x₃ := by simp [map_add, map_sub, hπ1, hπ2, hπ3]
      refine ⟨hπ1.symm ▸ hx1, hπ2.symm ▸ hx2, hπ3.symm ▸ hx3, hπ4.symm ▸ hx4, ?_⟩
      have hM_eq : M (eSplit.symm (x₁, u₁)) + M (eSplit.symm (x₂, u₂)) - M (eSplit.symm (x₃, u₃)) -
          M (eSplit.symm (x₁, u₁) + eSplit.symm (x₂, u₂) - eSplit.symm (x₃, u₃)) =
          embMat hjk (F x₁ + F x₂ - F x₃ - F (x₁ + x₂ - x₃)) := by
        simp only [M, hπ1, hπ2, hπ3, hπ4, map_add, map_sub]
      rw [hM_eq]
      exact (finrank_embMat_le hjk _).trans (Nat.mul_le_mul_left 2 hrk)
    have hpow_m : ((p : ℝ) ^ m) ^ 3 = ((p : ℝ) ^ i) ^ 3 * ((p : ℝ) ^ (m - i)) ^ 3 := by
      rw [← mul_pow, ← pow_add, Nat.add_sub_of_le him]
    rw [hpow_m]
    calc η0 * (((p : ℝ) ^ i) ^ 3 * ((p : ℝ) ^ (m - i)) ^ 3)
        = (η0 * ((p : ℝ) ^ i) ^ 3) * ((p : ℝ) ^ (m - i)) ^ 3 := by ring
      _ ≤ (Q_i.card : ℝ) * ((p : ℝ) ^ (m - i)) ^ 3 :=
          mul_le_mul_of_nonneg_right hquads (by positivity)
      _ = ((Q_i.card * (p ^ (m - i)) ^ 3 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (Q_m.card : ℝ) := by exact_mod_cast hcard_ge
  obtain ⟨S0, T0, H_lin, hHlin_sub, hHlin_card, hHlin_rank⟩ :=
    det_symm_rank_fit hp hA hc0 hc1 hU3 hR1 hr0_le hη0_ge hη0_le1 H' M hMsym hquads_m
  -- Pigeonhole over `u : VSpace p (m - i)`
  let slice (u : VSpace p (m - i)) : Finset (VSpace p i) :=
    Finset.univ.filter (fun x => eSplit.symm (x, u) ∈ H_lin)
  have hsum_slices : ∑ u : VSpace p (m - i), (slice u).card = H_lin.card := by
    have hbij : ∑ u : VSpace p (m - i), (slice u).card =
        (Finset.univ.filter (fun p : VSpace p i × VSpace p (m - i) => eSplit.symm p ∈ H_lin)).card := by
      simp only [slice, Finset.card_filter]
      rw [Finset.sum_comm]
      exact (Fintype.sum_prod_type
        (fun p : VSpace p i × VSpace p (m - i) => if eSplit.symm p ∈ H_lin then 1 else 0)).symm
    rw [hbij]
    refine Finset.card_bij (fun p _ => eSplit.symm p)
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p₁ _ p₂ _ h => eSplit.symm.injective h)
      (fun v hv => ⟨eSplit v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩, by simp⟩)
  set θ := c ^ 2 * (p : ℝ) ^ (-4 * A * Dstar R)
  have hpick_u : ∃ u0 : VSpace p (m - i), (p : ℝ) ^ i * θ ≤ ((slice u0).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ u : VSpace p (m - i), ((slice u).card : ℝ) <
        ∑ _u : VSpace p (m - i), ((p : ℝ) ^ i * θ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun u _ => hnone u)
    have hlhs : ∑ u : VSpace p (m - i), ((slice u).card : ℝ) = (H_lin.card : ℝ) := by
      exact_mod_cast hsum_slices
    have hrhs : ∑ _u : VSpace p (m - i), ((p : ℝ) ^ i * θ) = (p : ℝ) ^ m * θ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← mul_assoc, Nat.cast_pow, ← pow_add, Nat.sub_add_cancel him]
    linarith
  obtain ⟨u0, hu0_card⟩ := hpick_u
  let B0 : Fin j → Fin k → ZMod p := projMat hjk (S0 + T0 (eSplit.symm (0, u0)))
  let L0 : VSpace p i →ₗ[ZMod p] (Fin j → Fin k → ZMod p) :=
    (projMat hjk).comp (T0.comp (eSplit.symm.toLinearMap.comp (LinearMap.inl (ZMod p) _ _)))
  refine ⟨B0, L0, slice u0, ?_, hu0_card, ?_⟩
  · intro x hx
    have hv := hHlin_sub (Finset.mem_filter.mp hx).2
    have hmem : π_X (eSplit.symm (x, u0)) ∈ B := (Finset.mem_filter.mp hv).2
    simpa [π_X] using hmem
  · intro x hx
    have hv : eSplit.symm (x, u0) ∈ H_lin := (Finset.mem_filter.mp hx).2
    have hsplit : eSplit.symm (x, u0) = eSplit.symm (x, 0) + eSplit.symm (0, u0) := by
      rw [← map_add]; simp
    have hdiff : F x - (B0 + L0 x) =
        projMat hjk (M (eSplit.symm (x, u0)) - (S0 + T0 (eSplit.symm (x, u0)))) := by
      have hMx : M (eSplit.symm (x, u0)) = embMat hjk (F x) := by simp [M, π_X]
      rw [hMx, map_sub, projMat_embMat, hsplit, map_add, map_add]
      simp only [B0, L0, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.inl_apply, map_add]
      abel
    rw [hdiff]
    exact (matRank_projMat_le hjk _).trans (hHlin_rank _ hv)

/-! ## Section 4: Finite Product Sampling & Hoeffding Reduction for Matrix Mixtures -/

/-- Elementary exponential bound: `exp λ ≤ 1 + λ + λ^2` for `0 ≤ λ ≤ 1`. -/
lemma exp_le_one_add_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; exact hx1) (by decide)
  have hsum : ∑ m ∈ Finset.range 2, x ^ m / (m.factorial : ℝ) = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [hsum] at hb
  have habs := (abs_le.mp hb).2
  have hfac : ((Nat.factorial 2 : ℝ)) = 2 := by norm_num
  rw [abs_of_nonneg hx0, hfac] at habs
  nlinarith [sq_nonneg x]

/-- Convexity of `exp` on `[0, 1]`: `exp (λ * y) ≤ 1 + (exp λ - 1) * y` for `y ∈ [0, 1]`. -/
lemma exp_mul_le_linear {lam y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp (lam * y) ≤ 1 + (Real.exp lam - 1) * y := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ lam)
    (sub_nonneg.mpr hy1) hy0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [mul_comm lam y]
  linarith

/-- Product-distribution expectation of a factorized function on a finite index set `I`. -/
lemma prod_expect_factor {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    (w : I → Ω → ℝ) (g : I → Ω → ℝ) :
    ∑ ω : I → Ω, (∏ z : I, w z (ω z)) * (∏ z : I, g z (ω z)) =
      ∏ z : I, ∑ o : Ω, w z o * g z o := by
  have hmerge : ∀ ω : I → Ω,
      (∏ z : I, w z (ω z)) * (∏ z : I, g z (ω z)) = ∏ z : I, (w z (ω z) * g z (ω z)) :=
    fun ω => (Finset.prod_mul_distrib).symm
  simp_rw [hmerge]
  exact (Fintype.prod_sum (fun z o => w z o * g z o)).symm

/-- Product-distribution expectation of a function depending on a subset `S ⊆ univ` of coordinates. -/
lemma prod_expect_subset {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    (w : I → Ω → ℝ) (hw_sum : ∀ z : I, ∑ o : Ω, w z o = 1)
    (S : Finset I) (g : I → Ω → ℝ) :
    ∑ ω : I → Ω, (∏ z : I, w z (ω z)) * (∏ z ∈ S, g z (ω z)) =
      ∏ z ∈ S, ∑ o : Ω, w z o * g z o := by
  let g' : I → Ω → ℝ := fun z o => if z ∈ S then g z o else 1
  have hprod_eq : ∀ ω : I → Ω, ∏ z ∈ S, g z (ω z) = ∏ z : I, g' z (ω z) := by
    intro ω
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
    have h1 : ∏ z ∈ Finset.univ.filter (· ∈ S), g' z (ω z) = ∏ z ∈ S, g z (ω z) := by
      have hf : Finset.univ.filter (· ∈ S) = S := by ext z; simp
      rw [hf]
      exact Finset.prod_congr rfl fun z hz => by simp [g', hz]
    have h2 : ∏ z ∈ Finset.univ.filter (fun z => ¬ z ∈ S), g' z (ω z) = 1 :=
      Finset.prod_eq_one fun z hz => by simp [g', (Finset.mem_filter.mp hz).2]
    rw [h1, h2, mul_one]
  simp_rw [hprod_eq, prod_expect_factor]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
  have h1 : ∏ z ∈ Finset.univ.filter (· ∈ S), ∑ o : Ω, w z o * g' z o =
      ∏ z ∈ S, ∑ o : Ω, w z o * g z o := by
    have hf : Finset.univ.filter (· ∈ S) = S := by ext z; simp
    rw [hf]
    refine Finset.prod_congr rfl fun z hz => Finset.sum_congr rfl fun o _ => by simp [g', hz]
  have h2 : ∏ z ∈ Finset.univ.filter (fun z => ¬ z ∈ S), ∑ o : Ω, w z o * g' z o = 1 :=
    Finset.prod_eq_one fun z hz => by
      have hnot : z ∉ S := (Finset.mem_filter.mp hz).2
      simp [g', hnot, hw_sum z]
  rw [h1, h2, mul_one]

/-- One-sided Hoeffding tail bound for a product distribution of `[0, 1]`-valued variables. -/
lemma prod_hoeffding_upper {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    (w : I → Ω → ℝ) (hw_nn : ∀ z o, 0 ≤ w z o) (hw_sum : ∀ z, ∑ o : Ω, w z o = 1)
    (Y : I → Ω → ℝ) (hY0 : ∀ z o, 0 ≤ Y z o) (hY1 : ∀ z o, Y z o ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let N : ℝ := (Fintype.card I : ℝ)
    let meanY : ℝ := ∑ z : I, ∑ o : Ω, w z o * Y z o
    ∑ ω ∈ Finset.univ.filter (fun ω : I → Ω => meanY + ε * N ≤ ∑ z : I, Y z (ω z)),
      (∏ z : I, w z (ω z)) ≤ Real.exp (-(N * ε ^ 2 / 4)) := by
  intro N meanY
  set lam : ℝ := ε / 2
  have hlam0 : 0 ≤ lam := by dsimp only [lam]; linarith
  have hlam1 : lam ≤ 1 := by dsimp only [lam]; linarith
  -- Per-coordinate MGF bound: `∑ o, w z o * exp (lam * (Y z o - E_z)) ≤ exp (lam^2)`
  let E : I → ℝ := fun z => ∑ o : Ω, w z o * Y z o
  have hE0 : ∀ z, 0 ≤ E z := fun z => Finset.sum_nonneg fun o _ => mul_nonneg (hw_nn z o) (hY0 z o)
  have hE1 : ∀ z, E z ≤ 1 := fun z => by
    calc E z ≤ ∑ o : Ω, w z o * 1 := Finset.sum_le_sum fun o _ =>
          mul_le_mul_of_nonneg_left (hY1 z o) (hw_nn z o)
      _ = 1 := by simp [hw_sum z]
  have hmgf_coord : ∀ z : I,
      ∑ o : Ω, w z o * Real.exp (lam * (Y z o - E z)) ≤ Real.exp (lam ^ 2) := by
    intro z
    have h1 : ∑ o : Ω, w z o * Real.exp (lam * Y z o) ≤
        1 + (Real.exp lam - 1) * E z := by
      calc ∑ o : Ω, w z o * Real.exp (lam * Y z o)
          ≤ ∑ o : Ω, w z o * (1 + (Real.exp lam - 1) * Y z o) :=
            Finset.sum_le_sum fun o _ =>
              mul_le_mul_of_nonneg_left (exp_mul_le_linear (hY0 z o) (hY1 z o)) (hw_nn z o)
        _ = (∑ o : Ω, w z o) + (Real.exp lam - 1) * (∑ o : Ω, w z o * Y z o) := by
            simp_rw [mul_add, Finset.sum_add_distrib, mul_one]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun o _ => by ring
        _ = 1 + (Real.exp lam - 1) * E z := by rw [hw_sum z]
    have h2 : 1 + (Real.exp lam - 1) * E z ≤ Real.exp ((Real.exp lam - 1) * E z) := by
      linarith [Real.add_one_le_exp ((Real.exp lam - 1) * E z)]
    have hfac : ∑ o : Ω, w z o * Real.exp (lam * (Y z o - E z)) =
        Real.exp (-(lam * E z)) * ∑ o : Ω, w z o * Real.exp (lam * Y z o) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    rw [hfac]
    have h3 : Real.exp (-(lam * E z)) * ∑ o : Ω, w z o * Real.exp (lam * Y z o) ≤
        Real.exp ((Real.exp lam - 1 - lam) * E z) := by
      calc Real.exp (-(lam * E z)) * ∑ o : Ω, w z o * Real.exp (lam * Y z o)
          ≤ Real.exp (-(lam * E z)) * Real.exp ((Real.exp lam - 1) * E z) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le
        _ = Real.exp ((Real.exp lam - 1 - lam) * E z) := by
            rw [← Real.exp_add]; congr 1; ring
    refine h3.trans (Real.exp_le_exp.mpr ?_)
    have hexp_le : Real.exp lam - 1 - lam ≤ lam ^ 2 := by
      linarith [exp_le_one_add_add_sq hlam0 hlam1]
    have hexp_nn : 0 ≤ Real.exp lam - 1 - lam := by linarith [Real.add_one_le_exp lam]
    nlinarith [hE0 z, hE1 z]
  -- Global MGF bound
  have hmgf_all : ∑ ω : I → Ω, (∏ z : I, w z (ω z)) *
      Real.exp (lam * ((∑ z : I, Y z (ω z)) - meanY)) ≤ Real.exp (N * lam ^ 2) := by
    have hrew : ∀ ω : I → Ω,
        Real.exp (lam * ((∑ z : I, Y z (ω z)) - meanY)) =
        ∏ z : I, Real.exp (lam * (Y z (ω z) - E z)) := by
      intro ω
      rw [← Real.exp_sum]
      congr 1
      simp only [meanY, E, ← Finset.sum_sub_distrib, Finset.mul_sum]
    simp_rw [hrew]
    rw [prod_expect_factor w (fun z o => Real.exp (lam * (Y z o - E z)))]
    calc ∏ z : I, ∑ o : Ω, w z o * Real.exp (lam * (Y z o - E z))
        ≤ ∏ _z : I, Real.exp (lam ^ 2) := by
          have hnn : ∀ z : I, 0 ≤ ∑ o : Ω, w z o * Real.exp (lam * (Y z o - E z)) :=
            fun z => Finset.sum_nonneg fun o _ => mul_nonneg (hw_nn z o) (Real.exp_pos _).le
          have hgen : ∀ s : Finset I,
              ∏ z ∈ s, (∑ o : Ω, w z o * Real.exp (lam * (Y z o - E z))) ≤
              ∏ _z ∈ s, Real.exp (lam ^ 2) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert z s hzs ih =>
                rw [Finset.prod_insert hzs, Finset.prod_insert hzs]
                exact mul_le_mul (hmgf_coord z) ih (Finset.prod_nonneg fun z' _ => hnn z')
                  (Real.exp_pos _).le
          exact hgen Finset.univ
      _ = Real.exp (N * lam ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
  -- Markov inequality
  set S_bad := Finset.univ.filter (fun ω : I → Ω => meanY + ε * N ≤ ∑ z : I, Y z (ω z))
  have hmarkov : Real.exp (lam * (ε * N)) * ∑ ω ∈ S_bad, (∏ z : I, w z (ω z)) ≤
      Real.exp (N * lam ^ 2) := by
    rw [Finset.mul_sum]
    have hle1 : ∑ ω ∈ S_bad, Real.exp (lam * (ε * N)) * (∏ z : I, w z (ω z)) ≤
        ∑ ω ∈ S_bad, (∏ z : I, w z (ω z)) * Real.exp (lam * ((∑ z : I, Y z (ω z)) - meanY)) := by
      refine Finset.sum_le_sum fun ω hω => ?_
      have hge : ε * N ≤ (∑ z : I, Y z (ω z)) - meanY := by
        have := (Finset.mem_filter.mp hω).2; linarith
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge hlam0))
        (Finset.prod_nonneg fun z _ => hw_nn z (ω z))
    have hle2 : ∑ ω ∈ S_bad, (∏ z : I, w z (ω z)) * Real.exp (lam * ((∑ z : I, Y z (ω z)) - meanY)) ≤
        ∑ ω : I → Ω, (∏ z : I, w z (ω z)) * Real.exp (lam * ((∑ z : I, Y z (ω z)) - meanY)) :=
      Finset.sum_le_univ_sum_of_nonneg fun ω =>
        mul_nonneg (Finset.prod_nonneg fun z _ => hw_nn z (ω z)) (Real.exp_pos _).le
    exact (hle1.trans hle2).trans hmgf_all
  have hmul := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos (-(lam * (ε * N)))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
  refine hmul.trans_eq ?_
  congr 1; simp only [lam]; ring

/-- Elementary growth bound: `n ^ 2 ≤ 2 ^ n` for all `n ≥ 4`. -/
lemma sq_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hk1 : 2 * k + 1 ≤ k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left hk1 _
        _ = 2 * k ^ 2 := by ring
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by ring

/-- Low-rank (`≤ r0`) quadruple mass of a subprobability matrix mixture `μ`. -/
def lowRankQuadMass {p i j k : ℕ} [Fact p.Prime]
    (μ : VSpace p i → (Fin j → Fin k → ZMod p) → ℝ) (r0 : ℕ) : ℝ :=
  ((Fintype.card (VSpace p i) : ℝ) ^ 3)⁻¹ *
    ∑ x₁ : VSpace p i, ∑ x₂ : VSpace p i, ∑ x₃ : VSpace p i,
      ∑ T₁ : Fin j → Fin k → ZMod p, ∑ T₂ : Fin j → Fin k → ZMod p,
      ∑ T₃ : Fin j → Fin k → ZMod p, ∑ T₄ : Fin j → Fin k → ZMod p,
        if matRank (T₁ + T₂ - T₃ - T₄) ≤ r0 then
          μ x₁ T₁ * μ x₂ T₂ * μ x₃ T₃ * μ (x₁ + x₂ - x₃) T₄
        else 0

private lemma matRank_neg {p j k : ℕ} [Fact p.Prime] (A : Fin j → Fin k → ZMod p) :
    matRank (-A) = matRank A := by
  have hlin : Matrix.toLin' (Matrix.of (-A)) = -(Matrix.toLin' (Matrix.of A)) := by
    apply LinearMap.ext; intro v; funext a
    simp only [Matrix.toLin'_apply, LinearMap.neg_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Pi.neg_apply]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  change Module.finrank (ZMod p) (LinearMap.range (Matrix.toLin' (Matrix.of (-A)))) =
    Module.finrank (ZMod p) (LinearMap.range (Matrix.toLin' (Matrix.of A)))
  rw [hlin, LinearMap.range_neg]

lemma lowRankQuadMass_ge_half {p i j k : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (μ : VSpace p i → (Fin j → Fin k → ZMod p) → ℝ)
    (hμ_nn : ∀ x T, 0 ≤ μ x T) (hμ_sum : ∀ x, ∑ T, μ x T ≤ 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ_le : γ ≤ gammaEnergy μ) :
    γ / 2 ≤ lowRankQuadMass μ (Nat.ceil (Real.log (2 / γ) / Real.log (p : ℝ))) := by
  let M := Fin j → Fin k → ZMod p
  let r0 : ℕ := Nat.ceil (Real.log (2 / γ) / Real.log (p : ℝ))
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hrk_tail : ∀ T : M, ¬ (matRank T ≤ r0) →
      (p : ℝ) ^ (-((matRank T : ℕ) : ℝ)) ≤ γ / 2 := by
    intro T hgt
    have hge : (Real.log (2 / γ) / Real.log (p : ℝ)) ≤ (matRank T : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show r0 ≤ matRank T by omega))
    have hγ2_eq : γ / 2 = (p : ℝ) ^ (-(Real.log (2 / γ) / Real.log (p : ℝ))) := by
      rw [Real.rpow_def_of_pos hp_pos]
      have hneg : Real.log (p : ℝ) * (-(Real.log (2 / γ) / Real.log (p : ℝ))) = Real.log (γ / 2) := by
        rw [mul_neg, mul_div_cancel₀ _ hlogp_pos.ne',
            show (2 / γ : ℝ) = (γ / 2)⁻¹ by field_simp, Real.log_inv, neg_neg]
      rw [hneg, Real.exp_log (by positivity)]
    rw [hγ2_eq]
    exact Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg hge)
  -- Collapse the 7-fold sum into a single `Fintype` sum over `Idx7`
  let Idx7 := (VSpace p i × VSpace p i × VSpace p i) × (M × M × M × M)
  let _instM : Fintype M := inferInstanceAs (Fintype (Fin j → Fin k → ZMod p))
  let _instIdx7 : Fintype Idx7 := inferInstanceAs (Fintype
    ((VSpace p i × VSpace p i × VSpace p i) ×
     ((Fin j → Fin k → ZMod p) × (Fin j → Fin k → ZMod p) ×
      (Fin j → Fin k → ZMod p) × (Fin j → Fin k → ZMod p))))
  let w7 (u : Idx7) : ℝ :=
    μ u.1.1 u.2.1 * μ u.1.2.1 u.2.2.1 * μ u.1.2.2 u.2.2.2.1 * μ (u.1.1 + u.1.2.1 - u.1.2.2) u.2.2.2.2
  let alt7 (u : Idx7) : M := u.2.1 + u.2.2.1 - u.2.2.2.1 - u.2.2.2.2
  have hsum7 : ∀ (F : VSpace p i → VSpace p i → VSpace p i → M → M → M → M → ℝ),
      (∑ x₁ : VSpace p i, ∑ x₂ : VSpace p i, ∑ x₃ : VSpace p i,
        ∑ T₁ : M, ∑ T₂ : M, ∑ T₃ : M, ∑ T₄ : M, F x₁ x₂ x₃ T₁ T₂ T₃ T₄) =
      ∑ u : Idx7, F u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 := by
    intro F
    simp only [Idx7, Fintype.sum_prod_type]
  have hgamma_eq : gammaEnergy μ =
      ((Fintype.card (VSpace p i) : ℝ) ^ 3)⁻¹ *
        ∑ u : Idx7, w7 u * (p : ℝ) ^ (-((matRank (alt7 u) : ℕ) : ℝ)) := by
    unfold gammaEnergy
    refine congrArg (((Fintype.card (VSpace p i) : ℝ) ^ 3)⁻¹ * ·) ?_
    rw [hsum7 (fun x a₀ a₁ T₀₀ T₁₀ T₀₁ T₁₁ =>
      μ x T₀₀ * μ (x + a₀) T₁₀ * μ (x + a₁) T₀₁ * μ (x + a₀ + a₁) T₁₁ *
        (p : ℝ) ^ (-((matRank (T₀₀ - T₁₀ - T₀₁ + T₁₁) : ℕ) : ℝ)))]
    let e7 : Idx7 ≃ Idx7 :=
      { toFun := fun ⟨⟨x, a₀, a₁⟩, ⟨T₀₀, T₁₀, T₀₁, T₁₁⟩⟩ =>
          ((x + a₀, x + a₁, x), (T₁₀, T₀₁, T₀₀, T₁₁))
        invFun := fun ⟨⟨x₁, x₂, x₃⟩, ⟨T₁, T₂, T₃, T₄⟩⟩ =>
          ((x₃, x₁ - x₃, x₂ - x₃), (T₃, T₁, T₂, T₄))
        left_inv := fun ⟨⟨x, a₀, a₁⟩, ⟨T₀₀, T₁₀, T₀₁, T₁₁⟩⟩ => by
          ext <;> simp
        right_inv := fun ⟨⟨x₁, x₂, x₃⟩, ⟨T₁, T₂, T₃, T₄⟩⟩ => by
          ext <;> simp }
    conv_rhs => rw [← Equiv.sum_comp e7]
    refine Finset.sum_congr rfl fun ⟨⟨x, a₀, a₁⟩, ⟨T₀₀, T₁₀, T₀₁, T₁₁⟩⟩ _ => ?_
    have h4x : x + a₀ + (x + a₁) - x = x + a₀ + a₁ := by abel
    have hrk : matRank (T₀₀ - T₁₀ - T₀₁ + T₁₁) = matRank (T₁₀ + T₀₁ - T₀₀ - T₁₁) := by
      have hneg : T₀₀ - T₁₀ - T₀₁ + T₁₁ = -(T₁₀ + T₀₁ - T₀₀ - T₁₁) := by abel
      rw [hneg]
      exact matRank_neg (T₁₀ + T₀₁ - T₀₀ - T₁₁)
    simp only [e7, Equiv.coe_fn_mk, w7, alt7, h4x, hrk]
    ring
  have hlow_eq : lowRankQuadMass μ r0 =
      ((Fintype.card (VSpace p i) : ℝ) ^ 3)⁻¹ *
        ∑ u : Idx7, if matRank (alt7 u) ≤ r0 then w7 u else 0 := by
    unfold lowRankQuadMass
    refine congrArg (((Fintype.card (VSpace p i) : ℝ) ^ 3)⁻¹ * ·) ?_
    exact hsum7 (fun x₁ x₂ x₃ T₁ T₂ T₃ T₄ =>
      if matRank (T₁ + T₂ - T₃ - T₄) ≤ r0 then
        μ x₁ T₁ * μ x₂ T₂ * μ x₃ T₃ * μ (x₁ + x₂ - x₃) T₄
      else 0)
  have hw7_sum : ∑ u : Idx7, w7 u ≤ (Fintype.card (VSpace p i) : ℝ) ^ 3 := by
    rw [← hsum7 (fun x₁ x₂ x₃ T₁ T₂ T₃ T₄ =>
      μ x₁ T₁ * μ x₂ T₂ * μ x₃ T₃ * μ (x₁ + x₂ - x₃) T₄)]
    have hfac : ∀ x₁ x₂ x₃ : VSpace p i,
        ∑ T₁ : M, ∑ T₂ : M, ∑ T₃ : M, ∑ T₄ : M,
          μ x₁ T₁ * μ x₂ T₂ * μ x₃ T₃ * μ (x₁ + x₂ - x₃) T₄ ≤ 1 := by
      intro x₁ x₂ x₃
      have hprod : ∑ T₁ : M, ∑ T₂ : M, ∑ T₃ : M, ∑ T₄ : M,
          μ x₁ T₁ * μ x₂ T₂ * μ x₃ T₃ * μ (x₁ + x₂ - x₃) T₄ =
          (∑ T₁ : M, μ x₁ T₁) * (∑ T₂ : M, μ x₂ T₂) *
          (∑ T₃ : M, μ x₃ T₃) * (∑ T₄ : M, μ (x₁ + x₂ - x₃) T₄) := by
        symm
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T₁ _ => ?_
        rw [Finset.mul_sum (s := Finset.univ) (f := μ x₂), Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T₂ _ => ?_
        rw [Finset.mul_sum (s := Finset.univ) (f := μ x₃), Finset.sum_mul]
        refine Finset.sum_congr rfl fun T₃ _ => ?_
        exact Finset.mul_sum _ _ _
      rw [hprod]
      have h0 := hμ_sum x₁; have h1 := hμ_sum x₂; have h2 := hμ_sum x₃; have h3 := hμ_sum (x₁ + x₂ - x₃)
      have hn0 : 0 ≤ ∑ T, μ x₁ T := Finset.sum_nonneg fun _ _ => hμ_nn _ _
      have hn1 : 0 ≤ ∑ T, μ x₂ T := Finset.sum_nonneg fun _ _ => hμ_nn _ _
      have hn2 : 0 ≤ ∑ T, μ x₃ T := Finset.sum_nonneg fun _ _ => hμ_nn _ _
      have hn3 : 0 ≤ ∑ T, μ (x₁ + x₂ - x₃) T := Finset.sum_nonneg fun _ _ => hμ_nn _ _
      nlinarith [mul_le_mul h0 h1 hn1 (by linarith), mul_le_mul h2 h3 hn3 (by linarith),
        mul_nonneg hn0 hn1, mul_nonneg hn2 hn3]
    calc _ ≤ ∑ _x₁ : VSpace p i, ∑ _x₂ : VSpace p i, ∑ _x₃ : VSpace p i, (1 : ℝ) :=
          Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ =>
            Finset.sum_le_sum fun x₃ _ => hfac x₁ x₂ x₃
      _ = (Fintype.card (VSpace p i) : ℝ) ^ 3 := by simp [pow_three]
  have hpt : ∀ u : Idx7,
      w7 u * (p : ℝ) ^ (-((matRank (alt7 u) : ℕ) : ℝ)) ≤
      (if matRank (alt7 u) ≤ r0 then w7 u else 0) + (γ / 2) * w7 u := by
    intro u
    have hw_nn : 0 ≤ w7 u :=
      mul_nonneg (mul_nonneg (mul_nonneg (hμ_nn _ _) (hμ_nn _ _)) (hμ_nn _ _)) (hμ_nn _ _)
    by_cases hle : matRank (alt7 u) ≤ r0
    · simp only [hle, ↓reduceIte]
      have hp_le1 : (p : ℝ) ^ (-((matRank (alt7 u) : ℕ) : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hp1.le (neg_nonpos.mpr (Nat.cast_nonneg _))
      nlinarith
    · simp only [hle, ↓reduceIte, zero_add]
      have htail := hrk_tail (alt7 u) hle
      nlinarith
  have hinv_nn : (0 : ℝ) ≤ ((Fintype.card (VSpace p i) : ℝ) ^ 3)⁻¹ :=
    inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) 3)
  have hc3_pos : (0 : ℝ) < (Fintype.card (VSpace p i) : ℝ) ^ 3 :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 3
  have hgamma_le : gammaEnergy μ ≤ lowRankQuadMass μ r0 + γ / 2 := by
    rw [hgamma_eq, hlow_eq]
    set C3 : ℝ := (Fintype.card (VSpace p i) : ℝ) ^ 3
    set S_low : ℝ := ∑ u : Idx7, if matRank (alt7 u) ≤ r0 then w7 u else 0
    set S_tot : ℝ := ∑ u : Idx7, w7 u
    have h1 : C3⁻¹ * ∑ u : Idx7, w7 u * (p : ℝ) ^ (-((matRank (alt7 u) : ℕ) : ℝ)) ≤
        C3⁻¹ * ∑ u : Idx7, ((if matRank (alt7 u) ≤ r0 then w7 u else 0) + (γ / 2) * w7 u) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hpt u) hinv_nn
    have h2 : C3⁻¹ * ∑ u : Idx7, ((if matRank (alt7 u) ≤ r0 then w7 u else 0) + (γ / 2) * w7 u) =
        C3⁻¹ * S_low + C3⁻¹ * ((γ / 2) * S_tot) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    have h3 : C3⁻¹ * ((γ / 2) * S_tot) ≤ γ / 2 := by
      have hm : C3⁻¹ * ((γ / 2) * S_tot) ≤ C3⁻¹ * ((γ / 2) * C3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw7_sum (by linarith)) hinv_nn
      refine hm.trans_eq ?_
      field_simp [hc3_pos.ne']
    linarith
  linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- Core probabilistic extraction step on the padded space `VSpace p (i + t)`, with `t, r0, R_γ, θ_det`
    passed as explicit parameters to keep `Fintype` terms compact. -/
private lemma padded_mixture_step {p i j k t r0 : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {A c R_γ γ θ_det : ℝ} (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hU3 : HQuadHyp p A c)
    (μ : VSpace p i → (Fin j → Fin k → ZMod p) → ℝ)
    (hμ_nn : ∀ x T, 0 ≤ μ x T) (hμ_sum : ∀ x, ∑ T, μ x T ≤ 1)
    (hγ0 : 0 < γ) (hR1 : 1 ≤ R_γ) (hr0_le : ((2 * r0 : ℕ) : ℝ) ≤ R_γ)
    (hη0_ge : (p : ℝ) ^ (-R_γ) ≤ γ / 4) (hη0_le1 : γ / 4 ≤ 1)
    (hlowMass_ge : γ / 2 ≤ lowRankQuadMass μ r0)
    (hθ_def : θ_det = c ^ 2 * (p : ℝ) ^ (-(4 * A + 8) * Dstar R_γ))
    (hθ_pos : 0 < θ_det) (hθ_le1 : θ_det ≤ 1)
    (hpt_gt16 : (16 : ℝ) < (p : ℝ) ^ t)
    (htail_small : ((p : ℝ) ^ (j * k * (1 + i + t))) *
      Real.exp (-((p : ℝ) ^ (i + t) * (θ_det / 2) ^ 2 / 4)) < γ / 16) :
    ∃ (B0 : Fin j → Fin k → ZMod p) (L0 : VSpace p i →ₗ[ZMod p] (Fin j → Fin k → ZMod p)),
      (1 / 2) * c ^ 2 * (p : ℝ) ^ (-(4 * A + 8) * Dstar R_γ) ≤
        ((Fintype.card (VSpace p i) : ℝ)⁻¹ *
          ∑ x : VSpace p i, ∑ T : Fin j → Fin k → ZMod p,
            μ x T * (p : ℝ) ^ (-((matRank (T - (B0 + L0 x)) : ℕ) : ℝ))) := by
  let M := Fin j → Fin k → ZMod p
  let _instM : Fintype M := inferInstanceAs (Fintype (Fin j → Fin k → ZMod p))
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hD_nn : 0 ≤ Dstar R_γ := Dstar_nonneg (by linarith)
  have hε0 : 0 < θ_det / 2 := by linarith
  have hε1 : θ_det / 2 ≤ 1 := by linarith
  -- Step C: Define the product distribution on `VSpace p (i + t) → Option M`
  let ePad : VSpace p (i + t) ≃ₗ[ZMod p] (VSpace p i × VSpace p t) :=
    { toFun := fun v => (fun a => v ⟨a.1, by omega⟩, fun b => v ⟨i + b.1, by omega⟩)
      invFun := fun xu s =>
        if hs : s.1 < i then xu.1 ⟨s.1, hs⟩ else xu.2 ⟨s.1 - i, by omega⟩
      left_inv := fun v => by
        ext s; dsimp only; by_cases hs : s.1 < i
        · simp [hs]
        · simp only [hs, ↓reduceDIte]; congr 1; ext; dsimp; omega
      right_inv := fun ⟨x, u⟩ => by
        ext a
        · simp [a.2]
        · have hnot : ¬ (i + a.1 < i) := by omega
          simp [hnot]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let π₁ : VSpace p (i + t) → VSpace p i := fun v => (ePad v).1
  let π₂ : VSpace p (i + t) → VSpace p t := fun v => (ePad v).2
  let μOpt : VSpace p i → Option M → ℝ := fun x o =>
    match o with
    | some T => μ x T
    | none => 1 - ∑ T : M, μ x T
  have hμOpt_nn : ∀ x o, 0 ≤ μOpt x o := by
    intro x o; cases o with
    | none => simp [μOpt]; linarith [hμ_sum x]
    | some T => exact hμ_nn x T
  have hμOpt_sum : ∀ x, ∑ o : Option M, μOpt x o = 1 := by
    intro x; simp [Fintype.sum_option, μOpt]
  let wProd : VSpace p (i + t) → Option M → ℝ := fun z o => μOpt (π₁ z) o
  let prob : (VSpace p (i + t) → Option M) → ℝ := fun ω => ∏ z : VSpace p (i + t), wProd z (ω z)
  have hprob_nn : ∀ ω, 0 ≤ prob ω := fun ω => Finset.prod_nonneg fun z _ => hμOpt_nn _ _
  have hprob_sum : ∑ ω : VSpace p (i + t) → Option M, prob ω = 1 := by
    have h := (Fintype.prod_sum wProd).symm
    have h1 : ∏ z : VSpace p (i + t), ∑ o : Option M, wProd z o = 1 :=
      Finset.prod_eq_one fun z _ => hμOpt_sum (π₁ z)
    simpa [prob] using h.trans h1
  -- Quadruple density of an assignment `ω`
  let B_of (ω : VSpace p (i + t) → Option M) : Finset (VSpace p (i + t)) :=
    Finset.univ.filter (fun z => (ω z).isSome)
  let F_of (ω : VSpace p (i + t) → Option M) : VSpace p (i + t) → M :=
    fun z => (ω z).getD 0
  let quadPred (ω : VSpace p (i + t) → Option M)
      (q : VSpace p (i + t) × VSpace p (i + t) × VSpace p (i + t)) : Prop :=
    q.1 ∈ B_of ω ∧ q.2.1 ∈ B_of ω ∧ q.2.2 ∈ B_of ω ∧ (q.1 + q.2.1 - q.2.2) ∈ B_of ω ∧
    matRank (F_of ω q.1 + F_of ω q.2.1 - F_of ω q.2.2 - F_of ω (q.1 + q.2.1 - q.2.2)) ≤ r0
  let quadDens (ω : VSpace p (i + t) → Option M) : ℝ :=
    (((p : ℝ) ^ (i + t)) ^ 3)⁻¹ *
      ((Finset.univ.filter (quadPred ω)).card : ℝ)
  have hquadDens_le1 : ∀ ω, quadDens ω ≤ 1 := by
    intro ω
    unfold quadDens
    have hc : (Finset.univ.filter (quadPred ω)).card ≤ (p ^ (i + t)) ^ 3 := by
      calc (Finset.univ.filter (quadPred ω)).card
          ≤ Fintype.card (VSpace p (i + t) × VSpace p (i + t) × VSpace p (i + t)) :=
            Finset.card_le_univ _
        _ = (p ^ (i + t)) ^ 3 := by simp [VSpace, ZMod.card, pow_three]
    have hpos : (0 : ℝ) < ((p : ℝ) ^ (i + t)) ^ 3 := by positivity
    rw [inv_mul_le_one₀ hpos]
    exact_mod_cast hc
  -- Step D: Lower bound `E_ω[quadDens ω] ≥ 3 * γ / 8` using distinct `π₂`-coordinates
  let goodU : Finset (VSpace p t × VSpace p t × VSpace p t) :=
    Finset.univ.filter (fun u =>
      u.1 ≠ u.2.1 ∧ u.1 ≠ u.2.2 ∧ u.2.1 ≠ u.2.2 ∧ u.1 + u.2.1 ≠ (2 : ZMod p) • u.2.2)
  have hgoodU_card : ((p : ℝ) ^ t) ^ 3 - 4 * ((p : ℝ) ^ t) ^ 2 ≤ (goodU.card : ℝ) := by
    let b1 := Finset.univ.filter (fun u : VSpace p t × VSpace p t × VSpace p t => u.1 = u.2.1)
    let b2 := Finset.univ.filter (fun u : VSpace p t × VSpace p t × VSpace p t => u.1 = u.2.2)
    let b3 := Finset.univ.filter (fun u : VSpace p t × VSpace p t × VSpace p t => u.2.1 = u.2.2)
    let b4 := Finset.univ.filter (fun u : VSpace p t × VSpace p t × VSpace p t => u.1 + u.2.1 = (2 : ZMod p) • u.2.2)
    have hb1 : b1.card = (p ^ t) ^ 2 := by
      have h : b1.card = Fintype.card (VSpace p t × VSpace p t) :=
        Finset.card_bij (fun u _ => (u.1, u.2.2)) (fun _ _ => Finset.mem_univ _)
          (fun u₁ hu₁ u₂ hu₂ heq => by
            simp only [Prod.mk.injEq] at heq
            have h1 := (Finset.mem_filter.mp hu₁).2
            have h2 := (Finset.mem_filter.mp hu₂).2
            ext <;> simp [heq.1, heq.2, ← h1, ← h2])
          (fun ⟨a, c⟩ _ => ⟨(a, a, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      rw [h]; simp [VSpace, ZMod.card, sq]
    have hb2 : b2.card = (p ^ t) ^ 2 := by
      have h : b2.card = Fintype.card (VSpace p t × VSpace p t) :=
        Finset.card_bij (fun u _ => (u.1, u.2.1)) (fun _ _ => Finset.mem_univ _)
          (fun u₁ hu₁ u₂ hu₂ heq => by
            simp only [Prod.mk.injEq] at heq
            have h1 := (Finset.mem_filter.mp hu₁).2
            have h2 := (Finset.mem_filter.mp hu₂).2
            ext <;> simp [heq.1, heq.2, ← h1, ← h2])
          (fun ⟨a, b⟩ _ => ⟨(a, b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      rw [h]; simp [VSpace, ZMod.card, sq]
    have hb3 : b3.card = (p ^ t) ^ 2 := by
      have h : b3.card = Fintype.card (VSpace p t × VSpace p t) :=
        Finset.card_bij (fun u _ => (u.1, u.2.1)) (fun _ _ => Finset.mem_univ _)
          (fun u₁ hu₁ u₂ hu₂ heq => by
            simp only [Prod.mk.injEq] at heq
            have h1 := (Finset.mem_filter.mp hu₁).2
            have h2 := (Finset.mem_filter.mp hu₂).2
            ext <;> simp [heq.1, heq.2, ← h1, ← h2])
          (fun ⟨a, b⟩ _ => ⟨(a, b, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      rw [h]; simp [VSpace, ZMod.card, sq]
    have hb4 : b4.card = (p ^ t) ^ 2 := by
      have h : b4.card = Fintype.card (VSpace p t × VSpace p t) :=
        Finset.card_bij (fun u _ => (u.1, u.2.2)) (fun _ _ => Finset.mem_univ _)
          (fun u₁ hu₁ u₂ hu₂ heq => by
            simp only [Prod.mk.injEq] at heq
            have h1 := (Finset.mem_filter.mp hu₁).2
            have h2 := (Finset.mem_filter.mp hu₂).2
            have hmid : u₁.2.1 = u₂.2.1 := by
              have : u₁.1 + u₁.2.1 = u₂.1 + u₂.2.1 := by rw [h1, h2, heq.2]
              rw [heq.1] at this; exact add_left_cancel this
            ext <;> simp [heq.1, heq.2, hmid])
          (fun ⟨a, c⟩ _ => ⟨(a, (2 : ZMod p) • c - a, c),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [add_sub_cancel]⟩, rfl⟩)
      rw [h]; simp [VSpace, ZMod.card, sq]
    have hcov : Finset.univ ⊆ goodU ∪ (b1 ∪ b2 ∪ b3 ∪ b4) := by
      intro u _
      simp only [Finset.mem_union, goodU, b1, b2, b3, b4, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : u.1 = u.2.1
      · exact Or.inr (Or.inl (Or.inl (Or.inl h1)))
      · by_cases h2 : u.1 = u.2.2
        · exact Or.inr (Or.inl (Or.inl (Or.inr h2)))
        · by_cases h3 : u.2.1 = u.2.2
          · exact Or.inr (Or.inl (Or.inr h3))
          · by_cases h4 : u.1 + u.2.1 = (2 : ZMod p) • u.2.2
            · exact Or.inr (Or.inr h4)
            · exact Or.inl ⟨h1, h2, h3, h4⟩
    have hcard_tot : (p ^ t) ^ 3 ≤ goodU.card + 4 * (p ^ t) ^ 2 := by
      have h1 := Finset.card_le_card hcov
      have htot : (Finset.univ : Finset (VSpace p t × VSpace p t × VSpace p t)).card = (p ^ t) ^ 3 := by
        simp [VSpace, ZMod.card, pow_three]
      rw [htot] at h1
      have h2 := Finset.card_union_le goodU (b1 ∪ b2 ∪ b3 ∪ b4)
      have h3 := Finset.card_union_le (b1 ∪ b2 ∪ b3) b4
      have h4 := Finset.card_union_le (b1 ∪ b2) b3
      have h5 := Finset.card_union_le b1 b2
      omega
    have hcast : (((p ^ t) ^ 3 : ℕ) : ℝ) ≤ (goodU.card : ℝ) + 4 * (((p ^ t) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hcard_tot
    push_cast at hcast
    linarith
  -- Expectation of `quadPred` at any quadruple with distinct vertices
  have hexpect_distinct : ∀ (z₁ z₂ z₃ : VSpace p (i + t)),
      let z₄ := z₁ + z₂ - z₃
      z₁ ≠ z₂ → z₁ ≠ z₃ → z₁ ≠ z₄ → z₂ ≠ z₃ → z₂ ≠ z₄ → z₃ ≠ z₄ →
      ∑ ω : VSpace p (i + t) → Option M,
        prob ω * (if quadPred ω (z₁, z₂, z₃) then (1 : ℝ) else 0) =
      ∑ T₁ : M, ∑ T₂ : M, ∑ T₃ : M, ∑ T₄ : M,
        if matRank (T₁ + T₂ - T₃ - T₄) ≤ r0 then
          μ (π₁ z₁) T₁ * μ (π₁ z₂) T₂ * μ (π₁ z₃) T₃ * μ (π₁ z₄) T₄
        else 0 := by
    intro z₁ z₂ z₃ z₄ h12 h13 h14 h23 h24 h34
    have hind : ∀ ω : VSpace p (i + t) → Option M,
        (if quadPred ω (z₁, z₂, z₃) then (1 : ℝ) else 0) =
        ∑ T₁ : M, ∑ T₂ : M, ∑ T₃ : M, ∑ T₄ : M,
          (if matRank (T₁ + T₂ - T₃ - T₄) ≤ r0 then (1 : ℝ) else 0) *
          ((if ω z₁ = some T₁ then (1 : ℝ) else 0) *
           (if ω z₂ = some T₂ then (1 : ℝ) else 0) *
           (if ω z₃ = some T₃ then (1 : ℝ) else 0) *
           (if ω z₄ = some T₄ then (1 : ℝ) else 0)) := by
      intro ω
      cases hω1 : ω z₁ with
      | none => simp [quadPred, B_of, hω1]
      | some a₁ =>
          rw [Finset.sum_eq_single a₁]
          · cases hω2 : ω z₂ with
            | none => simp [quadPred, B_of, hω2]
            | some a₂ =>
                rw [Finset.sum_eq_single a₂]
                · cases hω3 : ω z₃ with
                  | none => simp [quadPred, B_of, hω3]
                  | some a₃ =>
                      rw [Finset.sum_eq_single a₃]
                      · cases hω4 : ω z₄ with
                        | none => simp [quadPred, B_of, hω4, z₄]
                        | some a₄ =>
                            rw [Finset.sum_eq_single a₄]
                            · simp [quadPred, B_of, F_of, hω1, hω2, hω3, hω4, z₄]
                            · intro b _ hb; simp [Ne.symm hb]
                            · intro h; exact absurd (Finset.mem_univ a₄) h
                      · intro b _ hb; simp [Ne.symm hb]
                      · intro h; exact absurd (Finset.mem_univ a₃) h
                · intro b _ hb; simp [Ne.symm hb]
                · intro h; exact absurd (Finset.mem_univ a₂) h
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ a₁) h
    simp_rw [hind, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T₃ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T₄ _ => ?_
    have hpull : ∀ ω, prob ω * ((if matRank (T₁ + T₂ - T₃ - T₄) ≤ r0 then (1 : ℝ) else 0) *
          ((if ω z₁ = some T₁ then (1 : ℝ) else 0) * (if ω z₂ = some T₂ then (1 : ℝ) else 0) *
           (if ω z₃ = some T₃ then (1 : ℝ) else 0) * (if ω z₄ = some T₄ then (1 : ℝ) else 0))) =
        (if matRank (T₁ + T₂ - T₃ - T₄) ≤ r0 then (1 : ℝ) else 0) *
          (prob ω * ((if ω z₁ = some T₁ then (1 : ℝ) else 0) * (if ω z₂ = some T₂ then (1 : ℝ) else 0) *
           (if ω z₃ = some T₃ then (1 : ℝ) else 0) * (if ω z₄ = some T₄ then (1 : ℝ) else 0))) :=
      fun _ => by ring
    simp_rw [hpull]
    rw [← Finset.mul_sum]
    have h4prod : ∑ ω : VSpace p (i + t) → Option M,
        prob ω * ((if ω z₁ = some T₁ then (1 : ℝ) else 0) * (if ω z₂ = some T₂ then (1 : ℝ) else 0) *
          (if ω z₃ = some T₃ then (1 : ℝ) else 0) * (if ω z₄ = some T₄ then (1 : ℝ) else 0)) =
        μ (π₁ z₁) T₁ * μ (π₁ z₂) T₂ * μ (π₁ z₃) T₃ * μ (π₁ z₄) T₄ := by
      let S : Finset (VSpace p (i + t)) := {z₁, z₂, z₃, z₄}
      let g : VSpace p (i + t) → Option M → ℝ := fun z o =>
        if z = z₁ then (if o = some T₁ then 1 else 0)
        else if z = z₂ then (if o = some T₂ then 1 else 0)
        else if z = z₃ then (if o = some T₃ then 1 else 0)
        else if o = some T₄ then 1 else 0
      have h1 : z₁ ∉ ({z₂, z₃, z₄} : Finset _) := by simp [h12, h13, h14]
      have h2 : z₂ ∉ ({z₃, z₄} : Finset _) := by simp [h23, h24]
      have h3 : z₃ ∉ ({z₄} : Finset _) := by simp [h34]
      have hS_prod : ∀ ω : VSpace p (i + t) → Option M, (∏ z ∈ S, g z (ω z)) =
          (if ω z₁ = some T₁ then (1 : ℝ) else 0) * (if ω z₂ = some T₂ then (1 : ℝ) else 0) *
          (if ω z₃ = some T₃ then (1 : ℝ) else 0) * (if ω z₄ = some T₄ then (1 : ℝ) else 0) := by
        intro ω
        simp only [S, Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3,
          Finset.prod_singleton, g, ↓reduceIte, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
        ring
      simp_rw [← hS_prod]
      dsimp only [prob]
      rw [prod_expect_subset wProd (fun z => hμOpt_sum (π₁ z)) S g]
      simp only [S, Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3,
        Finset.prod_singleton, g, ↓reduceIte, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
      have hsingle : ∀ (z : VSpace p (i + t)) (T : M),
          ∑ o : Option M, wProd z o * (if o = some T then (1 : ℝ) else 0) = μ (π₁ z) T := by
        intro z T
        rw [Finset.sum_eq_single (some T)]
        · simp [wProd, μOpt]
        · intro o _ ho; simp [ho]
        · intro h; exact absurd (Finset.mem_univ (some T)) h
      simp_rw [hsingle]; ring
    rw [h4prod]
    split_ifs <;> ring
  have hE_quad : 3 * γ / 8 ≤ ∑ ω : VSpace p (i + t) → Option M, prob ω * quadDens ω := by
    have hrew : ∑ ω : VSpace p (i + t) → Option M, prob ω * quadDens ω =
        (((p : ℝ) ^ (i + t)) ^ 3)⁻¹ *
          ∑ q : VSpace p (i + t) × VSpace p (i + t) × VSpace p (i + t),
            ∑ ω : VSpace p (i + t) → Option M,
              prob ω * (if quadPred ω q then (1 : ℝ) else 0) := by
      simp only [quadDens, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      simp_rw [mul_left_comm (prob _)]
      rw [← Finset.mul_sum]
      refine congrArg ((((p : ℝ) ^ (i + t)) ^ 3)⁻¹ * ·) ?_
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hrew]
    let e3 : (VSpace p i × VSpace p i × VSpace p i) × (VSpace p t × VSpace p t × VSpace p t) ≃
        (VSpace p (i + t) × VSpace p (i + t) × VSpace p (i + t)) :=
      { toFun := fun ⟨⟨x₁, x₂, x₃⟩, ⟨u₁, u₂, u₃⟩⟩ =>
          (ePad.symm (x₁, u₁), ePad.symm (x₂, u₂), ePad.symm (x₃, u₃))
        invFun := fun ⟨v₁, v₂, v₃⟩ => ((π₁ v₁, π₁ v₂, π₁ v₃), (π₂ v₁, π₂ v₂, π₂ v₃))
        left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => by simp [π₁, π₂]
        right_inv := fun ⟨_, _, _⟩ => by simp [π₁, π₂] }
    rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
    have hdrop : ∑ x : VSpace p i × VSpace p i × VSpace p i,
        ∑ u ∈ goodU, ∑ ω, prob ω * (if quadPred ω (e3 (x, u)) then (1 : ℝ) else 0) ≤
        ∑ x : VSpace p i × VSpace p i × VSpace p i,
        ∑ u : VSpace p t × VSpace p t × VSpace p t,
          ∑ ω, prob ω * (if quadPred ω (e3 (x, u)) then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_univ_sum_of_nonneg fun u =>
        Finset.sum_nonneg fun ω _ => mul_nonneg (hprob_nn ω) (by split_ifs <;> norm_num)
    have hgood_eval : ∀ x : VSpace p i × VSpace p i × VSpace p i, ∀ u ∈ goodU,
        ∑ ω, prob ω * (if quadPred ω (e3 (x, u)) then (1 : ℝ) else 0) =
        ∑ T₁ : M, ∑ T₂ : M, ∑ T₃ : M, ∑ T₄ : M,
          if matRank (T₁ + T₂ - T₃ - T₄) ≤ r0 then
            μ x.1 T₁ * μ x.2.1 T₂ * μ x.2.2 T₃ * μ (x.1 + x.2.1 - x.2.2) T₄
          else 0 := by
      intro ⟨x₁, x₂, x₃⟩ ⟨u₁, u₂, u₃⟩ hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨h12, h13, h23, hsum4⟩
      set z₁ := ePad.symm (x₁, u₁)
      set z₂ := ePad.symm (x₂, u₂)
      set z₃ := ePad.symm (x₃, u₃)
      have hz12 : z₁ ≠ z₂ := fun h => h12 (by simpa [z₁, z₂, π₂] using congrArg π₂ h)
      have hz13 : z₁ ≠ z₃ := fun h => h13 (by simpa [z₁, z₃, π₂] using congrArg π₂ h)
      have hz23 : z₂ ≠ z₃ := fun h => h23 (by simpa [z₂, z₃, π₂] using congrArg π₂ h)
      have hπ₂_4 : π₂ (z₁ + z₂ - z₃) = u₁ + u₂ - u₃ := by simp [π₂, z₁, z₂, z₃, map_add, map_sub]
      have hz14 : z₁ ≠ z₁ + z₂ - z₃ := fun h => h23 (by
        have h' := congrArg π₂ h
        simp only [π₂, z₁, LinearEquiv.apply_symm_apply, hπ₂_4] at h'
        ext a
        have ha := congrFun h' a
        simp only [Pi.add_apply, Pi.sub_apply] at ha
        linear_combination -ha)
      have hz24 : z₂ ≠ z₁ + z₂ - z₃ := fun h => h13 (by
        have h' := congrArg π₂ h
        simp only [π₂, z₂, LinearEquiv.apply_symm_apply, hπ₂_4] at h'
        ext a
        have ha := congrFun h' a
        simp only [Pi.add_apply, Pi.sub_apply] at ha
        linear_combination -ha)
      have hz34 : z₃ ≠ z₁ + z₂ - z₃ := fun h => hsum4 (by
        have h' := congrArg π₂ h
        simp only [π₂, z₃, LinearEquiv.apply_symm_apply, hπ₂_4] at h'
        ext a
        have ha := congrFun h' a
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha ⊢
        linear_combination -ha)
      have hval := hexpect_distinct z₁ z₂ z₃ hz12 hz13 hz14 hz23 hz24 hz34
      have hπ₁_1 : π₁ z₁ = x₁ := by simp [π₁, z₁]
      have hπ₁_2 : π₁ z₂ = x₂ := by simp [π₁, z₂]
      have hπ₁_3 : π₁ z₃ = x₃ := by simp [π₁, z₃]
      have hπ₁_4 : π₁ (z₁ + z₂ - z₃) = x₁ + x₂ - x₃ := by simp [π₁, z₁, z₂, z₃, map_add, map_sub]
      simpa [e3, hπ₁_1, hπ₁_2, hπ₁_3, hπ₁_4] using hval
    have hlow_eq : (((p : ℝ) ^ (i + t)) ^ 3)⁻¹ *
        ∑ x : VSpace p i × VSpace p i × VSpace p i,
          ∑ u ∈ goodU, ∑ ω, prob ω * (if quadPred ω (e3 (x, u)) then (1 : ℝ) else 0) =
        lowRankQuadMass μ r0 * ((goodU.card : ℝ) / ((p : ℝ) ^ t) ^ 3) := by
      have hinner : ∀ x, ∑ u ∈ goodU, ∑ ω, prob ω * (if quadPred ω (e3 (x, u)) then (1 : ℝ) else 0) =
          (goodU.card : ℝ) * ∑ T₁ : M, ∑ T₂ : M, ∑ T₃ : M, ∑ T₄ : M,
            if matRank (T₁ + T₂ - T₃ - T₄) ≤ r0 then
              μ x.1 T₁ * μ x.2.1 T₂ * μ x.2.2 T₃ * μ (x.1 + x.2.1 - x.2.2) T₄
            else 0 := by
        intro x
        rw [Finset.sum_congr rfl (fun u hu => hgood_eval x u hu), Finset.sum_const, nsmul_eq_mul]
      simp_rw [hinner]
      rw [← Finset.mul_sum]
      have hcard_i : (Fintype.card (VSpace p i) : ℝ) = (p : ℝ) ^ i := by
        simp [VSpace, ZMod.card]
      have hpow_sp : (((p : ℝ) ^ (i + t)) ^ 3) = ((p : ℝ) ^ i) ^ 3 * ((p : ℝ) ^ t) ^ 3 := by
        rw [pow_add, mul_pow]
      dsimp only [lowRankQuadMass]
      rw [hcard_i, hpow_sp, mul_inv, div_eq_mul_inv]
      simp only [Fintype.sum_prod_type]
      ring
    have hfrac_ge : (3 : ℝ) / 4 ≤ (goodU.card : ℝ) / ((p : ℝ) ^ t) ^ 3 := by
      have hpt3_pos : (0 : ℝ) < ((p : ℝ) ^ t) ^ 3 := by positivity
      rw [le_div_iff₀ hpt3_pos]
      have hpt2_pos : (0 : ℝ) < ((p : ℝ) ^ t) ^ 2 := by positivity
      have h4 : 4 * ((p : ℝ) ^ t) ^ 2 ≤ (1 / 4) * ((p : ℝ) ^ t) ^ 3 := by
        have : ((p : ℝ) ^ t) ^ 3 = (p : ℝ) ^ t * ((p : ℝ) ^ t) ^ 2 := by ring
        rw [this]; nlinarith [hpt_gt16]
      linarith
    have hlow_nn : 0 ≤ lowRankQuadMass μ r0 := by linarith
    calc 3 * γ / 8 = (γ / 2) * (3 / 4) := by ring
      _ ≤ lowRankQuadMass μ r0 * ((goodU.card : ℝ) / ((p : ℝ) ^ t) ^ 3) :=
          mul_le_mul hlowMass_ge hfrac_ge (by norm_num) hlow_nn
      _ = (((p : ℝ) ^ (i + t)) ^ 3)⁻¹ *
            ∑ x, ∑ u ∈ goodU, ∑ ω, prob ω * (if quadPred ω (e3 (x, u)) then (1 : ℝ) else 0) :=
          hlow_eq.symm
      _ ≤ (((p : ℝ) ^ (i + t)) ^ 3)⁻¹ *
            ∑ x, ∑ u, ∑ ω, prob ω * (if quadPred ω (e3 (x, u)) then (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left hdrop (by positivity)
  -- Step E: Union bound over all affine maps `(B_aff, L_aff)` on `VSpace p (i + t)`
  let evalAff (P : M × (Fin (i + t) → M)) (v : VSpace p (i + t)) : M :=
    P.1 + ∑ s : Fin (i + t), v s • P.2 s
  let Y_aff (P : M × (Fin (i + t) → M)) (z : VSpace p (i + t)) (o : Option M) : ℝ :=
    match o with
    | some T => (p : ℝ) ^ (-((matRank (T - evalAff P z) : ℕ) : ℝ))
    | none => 0
  let meanAff (P : M × (Fin (i + t) → M)) : ℝ :=
    ∑ z : VSpace p (i + t), ∑ o : Option M, wProd z o * Y_aff P z o
  let badAff (P : M × (Fin (i + t) → M)) : Finset (VSpace p (i + t) → Option M) :=
    Finset.univ.filter (fun ω =>
      meanAff P + (θ_det / 2) * ((p : ℝ) ^ (i + t)) ≤ ∑ z : VSpace p (i + t), Y_aff P z (ω z))
  let badAll : Finset (VSpace p (i + t) → Option M) :=
    Finset.univ.biUnion badAff
  have hbadAll_prob : ∑ ω ∈ badAll, prob ω < γ / 16 := by
    have hcard_P : (Fintype.card (M × (Fin (i + t) → M)) : ℝ) = (p : ℝ) ^ (j * k * (1 + i + t)) := by
      have hM : Fintype.card M = p ^ (j * k) := by
        simp [M, ZMod.card, ← pow_mul, mul_comm]
      have htot : Fintype.card (M × (Fin (i + t) → M)) = p ^ (j * k * (1 + i + t)) := by
        rw [Fintype.card_prod, hM, Fintype.card_fun, Fintype.card_fin, hM, ← pow_mul, ← pow_add]
        congr 1; ring
      exact_mod_cast htot
    have hperP : ∀ P : M × (Fin (i + t) → M),
        ∑ ω ∈ badAff P, prob ω ≤ Real.exp (-((p : ℝ) ^ (i + t) * (θ_det / 2) ^ 2 / 4)) := by
      intro P
      have hcardI : (Fintype.card (VSpace p (i + t)) : ℝ) = (p : ℝ) ^ (i + t) := by
        simp [VSpace, ZMod.card]
      have hh := prod_hoeffding_upper wProd (fun z o => hμOpt_nn (π₁ z) o)
        (fun z => hμOpt_sum (π₁ z)) (Y_aff P)
        (fun z o => by cases o with | none => exact le_rfl | some T => exact Real.rpow_nonneg hp_pos.le _)
        (fun z o => by
          cases o with
          | none => norm_num
          | some T => exact Real.rpow_le_one_of_one_le_of_nonpos hp1.le (neg_nonpos.mpr (Nat.cast_nonneg _)))
        hε0 hε1
      have hsum_eq : ∑ ω ∈ badAff P, prob ω =
          ∑ ω ∈ Finset.univ.filter (fun ω : VSpace p (i + t) → Option M =>
            (∑ z : VSpace p (i + t), ∑ o : Option M, wProd z o * Y_aff P z o) +
              (θ_det / 2) * (Fintype.card (VSpace p (i + t)) : ℝ) ≤
              ∑ z : VSpace p (i + t), Y_aff P z (ω z)),
            ∏ z : VSpace p (i + t), wProd z (ω z) := by
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ω
        simp only [badAff, meanAff, hcardI, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsum_eq]
      exact hh.trans_eq (by rw [hcardI])
    have hunion : ∑ ω ∈ badAll, prob ω ≤ ∑ P : M × (Fin (i + t) → M), ∑ ω ∈ badAff P, prob ω := by
      have hgen : ∀ s : Finset (M × (Fin (i + t) → M)),
          ∑ ω ∈ s.biUnion badAff, prob ω ≤ ∑ P ∈ s, ∑ ω ∈ badAff P, prob ω := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert P s hPs ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hPs]
            have hle_u : ∑ ω ∈ badAff P ∪ s.biUnion badAff, prob ω ≤
                (∑ ω ∈ badAff P, prob ω) + ∑ ω ∈ s.biUnion badAff, prob ω := by
              have hadd := Finset.sum_union_inter (s₁ := badAff P) (s₂ := s.biUnion badAff) (f := prob)
              have hinter : 0 ≤ ∑ ω ∈ badAff P ∩ s.biUnion badAff, prob ω :=
                Finset.sum_nonneg fun ω _ => hprob_nn ω
              linarith
            linarith
      exact hgen Finset.univ
    calc ∑ ω ∈ badAll, prob ω
        ≤ ∑ P : M × (Fin (i + t) → M), ∑ ω ∈ badAff P, prob ω := hunion
      _ ≤ ∑ _P : M × (Fin (i + t) → M), Real.exp (-((p : ℝ) ^ (i + t) * (θ_det / 2) ^ 2 / 4)) :=
          Finset.sum_le_sum fun P _ => hperP P
      _ = (p : ℝ) ^ (j * k * (1 + i + t)) * Real.exp (-((p : ℝ) ^ (i + t) * (θ_det / 2) ^ 2 / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_P]
      _ < γ / 16 := htail_small
  -- Step F: Pick `ω₀` with `quadDens ω₀ ≥ γ / 4` and `ω₀ ∉ badAll`
  let goodQuad : Finset (VSpace p (i + t) → Option M) :=
    Finset.univ.filter (fun ω => γ / 4 ≤ quadDens ω)
  have hgoodQuad_prob : γ / 8 ≤ ∑ ω ∈ goodQuad, prob ω := by
    have hsplit : ∑ ω : VSpace p (i + t) → Option M, prob ω * quadDens ω =
        (∑ ω ∈ goodQuad, prob ω * quadDens ω) + (∑ ω ∈ goodQuadᶜ, prob ω * quadDens ω) :=
      (Finset.sum_add_sum_compl goodQuad _).symm
    have h1 : ∑ ω ∈ goodQuad, prob ω * quadDens ω ≤ ∑ ω ∈ goodQuad, prob ω :=
      Finset.sum_le_sum fun ω _ => by nlinarith [hprob_nn ω, hquadDens_le1 ω]
    have h2 : ∑ ω ∈ goodQuadᶜ, prob ω * quadDens ω ≤ (γ / 4) * ∑ ω ∈ goodQuadᶜ, prob ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      have hlt : quadDens ω < γ / 4 := by
        simp only [Finset.mem_compl, goodQuad, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le] at hω
        exact hω
      nlinarith [hprob_nn ω]
    have hcompl : ∑ ω ∈ goodQuadᶜ, prob ω ≤ 1 := by
      have : (∑ ω ∈ goodQuad, prob ω) + (∑ ω ∈ goodQuadᶜ, prob ω) = 1 := by
        rw [Finset.sum_add_sum_compl, hprob_sum]
      linarith [Finset.sum_nonneg (s := goodQuad) fun ω _ => hprob_nn ω]
    have h2' : ∑ ω ∈ goodQuadᶜ, prob ω * quadDens ω ≤ γ / 4 :=
      h2.trans (by
        calc (γ / 4) * ∑ ω ∈ goodQuadᶜ, prob ω ≤ (γ / 4) * 1 :=
              mul_le_mul_of_nonneg_left hcompl (by linarith)
          _ = γ / 4 := mul_one _)
    linarith
  have hex_ω : ∃ ω₀ : VSpace p (i + t) → Option M, ω₀ ∈ goodQuad ∧ ω₀ ∉ badAll := by
    by_contra hnone
    push Not at hnone
    have hsub : goodQuad ⊆ badAll := fun ω hω => hnone ω hω
    have hle : ∑ ω ∈ goodQuad, prob ω ≤ ∑ ω ∈ badAll, prob ω :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hprob_nn ω)
    linarith
  obtain ⟨ω₀, hω₀_quad, hω₀_good⟩ := hex_ω
  -- Step G: Apply `det_rect_rank_fit` to `ω₀`
  have hquad_ω₀ : (γ / 4) * ((p : ℝ) ^ (i + t)) ^ 3 ≤
      ((Finset.univ.filter (quadPred ω₀)).card : ℝ) := by
    have hge : γ / 4 ≤ quadDens ω₀ := (Finset.mem_filter.mp hω₀_quad).2
    have hpos : (0 : ℝ) < ((p : ℝ) ^ (i + t)) ^ 3 := by positivity
    unfold quadDens at hge
    have hmul := mul_le_mul_of_nonneg_right hge hpos.le
    rw [mul_right_comm, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
    exact hmul
  obtain ⟨B_aff, L_aff, B_lin, hBlin_sub, hBlin_card, hBlin_rank⟩ :=
    det_rect_rank_fit hp hA hc0 hc1 hU3 hR1 hr0_le hη0_ge hη0_le1 (B_of ω₀) (F_of ω₀) hquad_ω₀
  let P₀ : M × (Fin (i + t) → M) := (B_aff, fun s => L_aff (Pi.single s 1))
  have hP₀_eq : ∀ v : VSpace p (i + t), evalAff P₀ v = B_aff + L_aff v := by
    intro v
    simp only [evalAff, P₀]
    congr 1
    have hv : v = ∑ s : Fin (i + t), v s • Pi.single s (1 : ZMod p) := by
      ext r
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun s _ => (map_smul L_aff _ _).symm
  have hsum_ω₀ : θ_det * (p : ℝ) ^ (i + t) ≤ ∑ z : VSpace p (i + t), Y_aff P₀ z (ω₀ z) := by
    have h1 : ∑ z ∈ B_lin, (p : ℝ) ^ (-(8 * Dstar R_γ)) ≤
        ∑ z ∈ B_lin, Y_aff P₀ z (ω₀ z) := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hsome : (ω₀ z).isSome := (Finset.mem_filter.mp (hBlin_sub hz)).2
      cases hωz : ω₀ z with
      | none => simp [hωz] at hsome
      | some T =>
          have hF : F_of ω₀ z = T := by simp [F_of, hωz]
          have hrk : matRank (T - (B_aff + L_aff z)) ≤ 8 * Nat.floor (Dstar R_γ) := by
            simpa [hF] using hBlin_rank z hz
          have hrk_real : ((matRank (T - evalAff P₀ z) : ℕ) : ℝ) ≤ 8 * Dstar R_γ := by
            rw [hP₀_eq]
            calc ((matRank (T - (B_aff + L_aff z)) : ℕ) : ℝ)
                ≤ ((8 * Nat.floor (Dstar R_γ) : ℕ) : ℝ) := by exact_mod_cast hrk
              _ = 8 * (Nat.floor (Dstar R_γ) : ℝ) := by push_cast; rfl
              _ ≤ 8 * Dstar R_γ := mul_le_mul_of_nonneg_left (Nat.floor_le hD_nn) (by norm_num)
          dsimp only [Y_aff]
          exact Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg hrk_real)
    have h2 : ∑ z ∈ B_lin, Y_aff P₀ z (ω₀ z) ≤ ∑ z : VSpace p (i + t), Y_aff P₀ z (ω₀ z) :=
      Finset.sum_le_univ_sum_of_nonneg fun z => by
        cases ω₀ z with
        | none => exact le_rfl
        | some T => exact Real.rpow_nonneg hp_pos.le _
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hprod : θ_det * (p : ℝ) ^ (i + t) ≤ (B_lin.card : ℝ) * (p : ℝ) ^ (-(8 * Dstar R_γ)) := by
      have hmul := mul_le_mul_of_nonneg_right hBlin_card (Real.rpow_nonneg hp_pos.le (-(8 * Dstar R_γ)))
      have hadd : (p : ℝ) ^ (-4 * A * Dstar R_γ) * (p : ℝ) ^ (-(8 * Dstar R_γ)) =
          (p : ℝ) ^ (-(4 * A + 8) * Dstar R_γ) := by
        rw [← Real.rpow_add hp_pos]; congr 1; ring
      calc θ_det * (p : ℝ) ^ (i + t)
          = (p : ℝ) ^ (i + t) * (c ^ 2 * ((p : ℝ) ^ (-4 * A * Dstar R_γ) * (p : ℝ) ^ (-(8 * Dstar R_γ)))) := by
              rw [hθ_def, hadd]; ring
        _ = ((p : ℝ) ^ (i + t) * (c ^ 2 * (p : ℝ) ^ (-4 * A * Dstar R_γ))) * (p : ℝ) ^ (-(8 * Dstar R_γ)) := by ring
        _ ≤ (B_lin.card : ℝ) * (p : ℝ) ^ (-(8 * Dstar R_γ)) := hmul
    exact hprod.trans (h1.trans h2)
  have hmean_ge : (θ_det / 2) * (p : ℝ) ^ (i + t) ≤ meanAff P₀ := by
    have hnot : ω₀ ∉ badAff P₀ := fun h => hω₀_good (Finset.mem_biUnion.mpr ⟨P₀, Finset.mem_univ _, h⟩)
    simp only [badAff, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    linarith
  -- Step H: Average over `u : VSpace p t` to extract a single `u0`
  have hmean_split : meanAff P₀ =
      ∑ u : VSpace p t, ∑ x : VSpace p i, ∑ T : M,
        μ x T * (p : ℝ) ^ (-((matRank (T - (B_aff + L_aff (ePad.symm (x, u)))) : ℕ) : ℝ)) := by
    dsimp only [meanAff]
    rw [← Equiv.sum_comp ePad.symm.toEquiv, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [Fintype.sum_option, Y_aff, mul_zero, zero_add, wProd, μOpt, π₁,
      LinearEquiv.coe_toEquiv, LinearEquiv.apply_symm_apply, hP₀_eq]
  rw [hmean_split] at hmean_ge
  have hpick_u : ∃ u0 : VSpace p t,
      (θ_det / 2) * (p : ℝ) ^ i ≤
        ∑ x : VSpace p i, ∑ T : M,
          μ x T * (p : ℝ) ^ (-((matRank (T - (B_aff + L_aff (ePad.symm (x, u0)))) : ℕ) : ℝ)) := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ u : VSpace p t, ∑ x : VSpace p i, ∑ T : M,
          μ x T * (p : ℝ) ^ (-((matRank (T - (B_aff + L_aff (ePad.symm (x, u)))) : ℕ) : ℝ)) <
        ∑ _u : VSpace p t, ((θ_det / 2) * (p : ℝ) ^ i) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun u _ => hnone u)
    have hrhs : ∑ _u : VSpace p t, ((θ_det / 2) * (p : ℝ) ^ i) = (θ_det / 2) * (p : ℝ) ^ (i + t) := by
      simp only [VSpace, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, nsmul_eq_mul, pow_add]
      push_cast; ring
    linarith
  obtain ⟨u0, hu0⟩ := hpick_u
  let B' : M := B_aff + L_aff (ePad.symm (0, u0))
  let L' : VSpace p i →ₗ[ZMod p] M :=
    L_aff.comp (ePad.symm.toLinearMap.comp (LinearMap.inl (ZMod p) _ _))
  refine ⟨B', L', ?_⟩
  have heq_B'L' : ∀ x : VSpace p i, B' + L' x = B_aff + L_aff (ePad.symm (x, u0)) := by
    intro x
    have hsp : ePad.symm (x, u0) = ePad.symm (x, 0) + ePad.symm (0, u0) := by
      rw [← map_add]; simp
    rw [hsp, map_add]
    simp only [B', L', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.inl_apply]
    abel
  simp_rw [heq_B'L']
  have hcard_i : (Fintype.card (VSpace p i) : ℝ) = (p : ℝ) ^ i := by simp [VSpace, ZMod.card]
  have hpi_pos : (0 : ℝ) < (p : ℝ) ^ i := by positivity
  rw [hcard_i]
  have hmul := mul_le_mul_of_nonneg_left hu0 (inv_nonneg.mpr hpi_pos.le)
  refine le_trans ?_ hmul
  rw [hθ_def]
  field_simp [hpi_pos.ne']
  ring_nf; exact le_rfl

/-- **Step 3 Main Theorem**: Subprobability matrix mixture affine rank-metric fit.
    Given `0 < γ ≤ 1` with `γ ≤ gammaEnergy μ`, there exist `B0` and linear `L0` such that
    `E_x ∑_T μ(x, T) * p^(-matRank(T - (B0 + L0 x))) ≥ (1/2) * c^2 * p^(-(4*A + 8) * Dstar R_γ)`,
    where `R_γ = 4 + 2 * (Real.log (1 / γ) / Real.log p)`. -/
theorem mixture_rank_fit {p i j k : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {A c : ℝ} (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hU3 : HQuadHyp p A c)
    (μ : VSpace p i → (Fin j → Fin k → ZMod p) → ℝ)
    (hμ_nn : ∀ x T, 0 ≤ μ x T) (hμ_sum : ∀ x, ∑ T, μ x T ≤ 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hγ_le : γ ≤ gammaEnergy μ) :
    let R_γ : ℝ := 4 + 2 * (Real.log (1 / γ) / Real.log (p : ℝ))
    ∃ (B0 : Fin j → Fin k → ZMod p) (L0 : VSpace p i →ₗ[ZMod p] (Fin j → Fin k → ZMod p)),
      (1 / 2) * c ^ 2 * (p : ℝ) ^ (-(4 * A + 8) * Dstar R_γ) ≤
        ((Fintype.card (VSpace p i) : ℝ)⁻¹ *
          ∑ x : VSpace p i, ∑ T : Fin j → Fin k → ZMod p,
            μ x T * (p : ℝ) ^ (-((matRank (T - (B0 + L0 x)) : ℕ) : ℝ))) := by
  intro R_γ
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  set r0 : ℕ := Nat.ceil (Real.log (2 / γ) / Real.log (p : ℝ))
  have hR1 : 1 ≤ R_γ := by
    have hlog_nn : 0 ≤ Real.log (1 / γ) := Real.log_nonneg ((one_le_div hγ0).mpr hγ1)
    have hdiv_nn : 0 ≤ Real.log (1 / γ) / Real.log (p : ℝ) := div_nonneg hlog_nn hlogp_pos.le
    dsimp [R_γ]; linarith
  have hr0_le : ((2 * r0 : ℕ) : ℝ) ≤ R_γ := by
    have h2γ_ge1 : (1 : ℝ) ≤ 2 / γ := (one_le_div hγ0).mpr (by linarith)
    have harg_nn : 0 ≤ Real.log (2 / γ) / Real.log (p : ℝ) :=
      div_nonneg (Real.log_nonneg h2γ_ge1) hlogp_pos.le
    have hceil_le : (r0 : ℝ) < Real.log (2 / γ) / Real.log (p : ℝ) + 1 :=
      Nat.ceil_lt_add_one harg_nn
    have hlog2_le : Real.log 2 ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ p))
    have hsplit : Real.log (2 / γ) = Real.log 2 + Real.log (1 / γ) := by
      rw [show (2 / γ : ℝ) = 2 * (1 / γ) by ring, Real.log_mul (by norm_num) (div_pos one_pos hγ0).ne']
    have hdiv2 : Real.log (2 / γ) / Real.log (p : ℝ) ≤ 1 + Real.log (1 / γ) / Real.log (p : ℝ) := by
      rw [hsplit, add_div]
      have : Real.log 2 / Real.log (p : ℝ) ≤ 1 := (div_le_one hlogp_pos).mpr hlog2_le
      linarith
    push_cast
    dsimp [R_γ]; linarith
  have hη0_ge : (p : ℝ) ^ (-R_γ) ≤ γ / 4 := by
    have h4_le : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 4 ≤ p)
    have hlog4_le : Real.log 4 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) h4_le
    have hlog_4γ : Real.log (4 / γ) / Real.log (p : ℝ) ≤ R_γ := by
      have hsp : Real.log (4 / γ) = Real.log 4 + Real.log (1 / γ) := by
        rw [show (4 / γ : ℝ) = 4 * (1 / γ) by ring, Real.log_mul (by norm_num) (div_pos one_pos hγ0).ne']
      rw [hsp, add_div]
      have h1 : Real.log 4 / Real.log (p : ℝ) ≤ 1 := (div_le_one hlogp_pos).mpr hlog4_le
      have hnn : 0 ≤ Real.log (1 / γ) / Real.log (p : ℝ) :=
        div_nonneg (Real.log_nonneg ((one_le_div hγ0).mpr hγ1)) hlogp_pos.le
      dsimp [R_γ]; linarith
    have hγ4_eq : γ / 4 = (p : ℝ) ^ (-(Real.log (4 / γ) / Real.log (p : ℝ))) := by
      rw [Real.rpow_def_of_pos hp_pos]
      have hneg : Real.log (p : ℝ) * (-(Real.log (4 / γ) / Real.log (p : ℝ))) = Real.log (γ / 4) := by
        have hcancel : Real.log (p : ℝ) * (Real.log (4 / γ) / Real.log (p : ℝ)) = Real.log (4 / γ) :=
          mul_div_cancel₀ _ hlogp_pos.ne'
        rw [mul_neg, hcancel, show (4 / γ : ℝ) = (γ / 4)⁻¹ by field_simp, Real.log_inv, neg_neg]
      rw [hneg, Real.exp_log (by positivity)]
    rw [hγ4_eq]
    exact Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg hlog_4γ)
  have hη0_le1 : γ / 4 ≤ 1 := by linarith
  have hlowMass_ge : γ / 2 ≤ lowRankQuadMass μ r0 := lowRankQuadMass_ge_half hp μ hμ_nn hμ_sum hγ0 hγ_le
  set θ_det : ℝ := c ^ 2 * (p : ℝ) ^ (-(4 * A + 8) * Dstar R_γ)
  have hD_nn : 0 ≤ Dstar R_γ := Dstar_nonneg (by linarith)
  have hθ_pos : 0 < θ_det := by positivity
  have hθ_le1 : θ_det ≤ 1 := by
    have hc2 : c ^ 2 ≤ 1 := pow_le_one₀ hc0.le hc1
    have hexp_np : -(4 * A + 8) * Dstar R_γ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hD_nn
    have hp_le : (p : ℝ) ^ (-(4 * A + 8) * Dstar R_γ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hp1.le hexp_np
    calc c ^ 2 * (p : ℝ) ^ (-(4 * A + 8) * Dstar R_γ)
        ≤ 1 * 1 := mul_le_mul hc2 hp_le (Real.rpow_nonneg hp_pos.le _) zero_le_one
      _ = 1 := one_mul 1
  let A_lin : ℝ := (j * k : ℕ) * Real.log (p : ℝ)
  let B_lin : ℝ := (j * k * (1 + i) : ℕ) * Real.log (p : ℝ) + Real.log (16 / γ)
  let C_pos : ℝ := (θ_det / 2) ^ 2 / 4
  have hC_pos : 0 < C_pos := by positivity
  have hA_nn : 0 ≤ A_lin := mul_nonneg (Nat.cast_nonneg _) hlogp_pos.le
  have hB_nn : 0 ≤ B_lin := add_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogp_pos.le)
    (Real.log_nonneg ((one_le_div hγ0).mpr (by linarith)))
  set t : ℕ := max 4 (Nat.ceil (2 * (A_lin + B_lin + 1) / C_pos) + 1)
  have ht_ge4 : 4 ≤ t := le_max_left _ _
  have hpt_gt16 : (16 : ℝ) < (p : ℝ) ^ t := by
    have h1 : 5 ^ 4 ≤ p ^ t :=
      (Nat.pow_le_pow_left hp 4).trans (Nat.pow_le_pow_right (by omega) ht_ge4)
    have : 16 < p ^ t := by omega
    exact_mod_cast this
  have htail_small : ((p : ℝ) ^ (j * k * (1 + i + t))) *
      Real.exp (-((p : ℝ) ^ (i + t) * (θ_det / 2) ^ 2 / 4)) < γ / 16 := by
    have h2t : (t : ℝ) ^ 2 ≤ (p : ℝ) ^ t := by
      have h1 : t ^ 2 ≤ 2 ^ t := sq_le_two_pow ht_ge4
      have h2 : 2 ^ t ≤ p ^ t := Nat.pow_le_pow_left (by omega) t
      exact_mod_cast h1.trans h2
    have hpi : (1 : ℝ) ≤ (p : ℝ) ^ i := one_le_pow₀ hp1.le
    have hpit : (t : ℝ) ^ 2 ≤ (p : ℝ) ^ (i + t) := by
      rw [pow_add]
      calc (t : ℝ) ^ 2 = 1 * (t : ℝ) ^ 2 := (one_mul _).symm
        _ ≤ (p : ℝ) ^ i * (p : ℝ) ^ t :=
            mul_le_mul hpi h2t (sq_nonneg _) (pow_nonneg hp_pos.le i)
    have ht_large : 2 * (A_lin + B_lin + 1) / C_pos < (t : ℝ) := by
      have h1 : Nat.ceil (2 * (A_lin + B_lin + 1) / C_pos) + 1 ≤ t := le_max_right _ _
      have h2 : 2 * (A_lin + B_lin + 1) / C_pos ≤ (Nat.ceil (2 * (A_lin + B_lin + 1) / C_pos) : ℝ) :=
        Nat.le_ceil _
      have h3 : (Nat.ceil (2 * (A_lin + B_lin + 1) / C_pos) : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast h1
      linarith
    have hC_t2 : A_lin * (t : ℝ) + B_lin < C_pos * (p : ℝ) ^ (i + t) := by
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      have h1 : 2 * (A_lin + B_lin + 1) < C_pos * (t : ℝ) := by
        have h := (div_lt_iff₀ hC_pos).mp ht_large
        linarith
      have h2 : 2 * (A_lin + B_lin + 1) * (t : ℝ) < C_pos * (t : ℝ) ^ 2 := by
        calc 2 * (A_lin + B_lin + 1) * (t : ℝ)
            < (C_pos * (t : ℝ)) * (t : ℝ) := mul_lt_mul_of_pos_right h1 ht_pos
          _ = C_pos * (t : ℝ) ^ 2 := by ring
      have h3 : A_lin * (t : ℝ) + B_lin < 2 * (A_lin + B_lin + 1) * (t : ℝ) := by
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
        have hB_le : B_lin ≤ B_lin * (t : ℝ) := le_mul_of_one_le_right hB_nn ht1
        have hAt_nn : 0 ≤ A_lin * (t : ℝ) := mul_nonneg hA_nn ht_pos.le
        have hBt_nn : 0 ≤ B_lin * (t : ℝ) := mul_nonneg hB_nn ht_pos.le
        linarith
      have h4 : C_pos * (t : ℝ) ^ 2 ≤ C_pos * (p : ℝ) ^ (i + t) :=
        mul_le_mul_of_nonneg_left hpit hC_pos.le
      linarith
    have hexp_lt : Real.log ((p : ℝ) ^ (j * k * (1 + i + t))) +
        (-((p : ℝ) ^ (i + t) * (θ_det / 2) ^ 2 / 4)) < Real.log (γ / 16) := by
      rw [Real.log_pow]
      have hlin : ((j * k * (1 + i + t) : ℕ) : ℝ) * Real.log (p : ℝ) =
          A_lin * (t : ℝ) + ((j * k * (1 + i) : ℕ) : ℝ) * Real.log (p : ℝ) := by
        simp only [A_lin]; push_cast; ring
      have hlog16 : Real.log (γ / 16) = -Real.log (16 / γ) := by
        rw [show (16 / γ : ℝ) = (γ / 16)⁻¹ by field_simp, Real.log_inv, neg_neg]
      rw [hlin, hlog16]
      dsimp [B_lin, C_pos] at hC_t2
      linarith
    have hpos_l : 0 < (p : ℝ) ^ (j * k * (1 + i + t)) * Real.exp (-((p : ℝ) ^ (i + t) * (θ_det / 2) ^ 2 / 4)) :=
      mul_pos (pow_pos hp_pos _) (Real.exp_pos _)
    have hlog_l : Real.log ((p : ℝ) ^ (j * k * (1 + i + t)) * Real.exp (-((p : ℝ) ^ (i + t) * (θ_det / 2) ^ 2 / 4))) <
        Real.log (γ / 16) := by
      rw [Real.log_mul (pow_pos hp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp]
      exact hexp_lt
    exact (Real.log_lt_log_iff hpos_l (by positivity)).mp hlog_l
  exact padded_mixture_step (t := t) (r0 := r0) hp hA hc0 hc1 hU3 μ hμ_nn hμ_sum hγ0 hR1 hr0_le
    hη0_ge hη0_le1 hlowMass_ge rfl hθ_pos hθ_le1 hpt_gt16 htail_small

end

end Conjectures.BenGreen.U4Mixture.AffineFit
