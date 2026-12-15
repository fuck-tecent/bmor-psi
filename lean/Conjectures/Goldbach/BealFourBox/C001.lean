import Mathlib
import Conjectures.Goldbach.BealFourBox.B001
import Conjectures.Goldbach.BealFourBox.C000
import Conjectures.Goldbach.BealFourBox.N000
import Conjectures.Goldbach.BealFourBox.W001

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Calibration.PrimedEval
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration.State
open WindowPrice ProbeCalculus Spectral Matrix NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {q : ℕ} {A : Type} [Fintype A] {S : State s q A}
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {x : W.Val (fun _ => S.P.Assign)} {m : ℕ} {a : Act K s.m} {H : ℝ}
theorem sees_ask {f : S.P.Assign → 𝓞 K} :
    W.Sees ((S.ask f H m).read L) x ↔ W.Assigns (fun _ => S.P.env) x ∧
      W.HasTapMod S.P.angle.cut H m (fun i w => f (x i w)) := by
  rw [ask, Test.read_tap]
  exact World.sees_tapMod (S.P.typed f)
theorem sees_taps :
    W.Sees ((S.taps a).read L) x ↔ W.Assigns (fun _ => S.P.env) x ∧
      ∀ j i, W.HasTapMod S.P.angle.cut (S.d j.1 + a.h i) 0
        (fun n w => S.resp a j (x n w) i) := by
  rw [taps_eq, Test.read_sum, World.sees_finset_sup, and_congr_right_iff]
  intro hx
  simp only [Finset.mem_univ, forall_true_left, Test.read_sum, World.sees_finset_sup,
    sees_ask, hx, true_and]
theorem sees_reserve :
    W.Sees ((S.reserve a m H).read L) x ↔ W.Assigns (fun _ => S.P.env) x ∧
      ∀ j i, W.HasTapMod S.P.angle.cut H m (fun n w => S.resp a j (x n w) i) := by
  rw [reserve_eq, Test.read_sum, World.sees_finset_sup, and_congr_right_iff]
  intro hx
  simp only [Finset.mem_univ, forall_true_left, Test.read_sum, World.sees_finset_sup,
    sees_ask, hx, true_and]
end OAI.NumberTheory.Beal.Calibration.State
end
end
end

-- OAI.NumberTheory.Beal.Calibration.MoveBounds
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration
open Matrix NumberField Real
open Spectral OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
structure Trans (s : Input K) where
  N : ℕ
  pos : 0 < N
  A : Matrix (Fin 2) (XCoord s.m) (𝓞 K)
  mat : Matrix (Coord s.m) (Coord s.m) (𝓞 K)
  unit : IsUnit mat
  row : ∀ (i : Fin 2),
    mat (.inr i) = (N : 𝓞 K) • (cipher s) (.inr i)
      + ∑ j : XCoord s.m, A i j • (cipher s) (.inl j)
def Act.neg (s : Input K) (U t : ℝ) (T : Trans s) : Act K s.m :=
  .xOnly T.mat (pureH s (-U) (-t))
open Filter Module
structure MovesAPI (s : Input K) : Prop where
  pure : ∀ U t, 0 ≤ t → t ≤ U →
    ∀ w, ∃ V : (Act.pure s U t).Vol w, V.pred = (U-t) * finrank ℚ K * s.j
  mix : ∀ U t v ε,
    0 ≤ t - (s.flag v).w/2 → t + (s.flag v).w/2 ≤ U → 0 < ε →
    ∀ᶠ D : ℕ in atTop, ∃ V : (Act.mix s U t v).Vol (-2 * log D),
      V.pred ≤ (U-t) * finrank ℚ K * s.j + finrank ℚ K * (s.flag v).w * s.S v + ε
  neg : ∀ U t ε,
    0 ≤ t → t ≤ U → 0 < ε →
    ∃ T : Trans s, ∀ w, ∃ V : (Act.neg s U t T).Vol w,
      V.pred ≤ (U-t) * finrank ℚ K * (2 * log T.N - s.j) + ε
variable (s : Input K) (U t : ℝ) (v : FinPlace K) (T : Trans s)
lemma cipher_det : (cipher s).det = 1 := by
  rw [cipher, det_fromBlocks_zero₂₁, det_one, det_one, mul_one]
lemma cipherFlag_det : (cipherFlag s v).det = 1 := by
  rw [cipherFlag, det_fromBlocks_zero₂₁, det_one, one_mul]
  change ((Int.castRingHom (𝓞 K)).mapMatrix (s.flag v).mat).det = 1
  rw [← RingHom.map_det, (s.flag v).det, map_one]
lemma cipher_unit : IsUnit (cipher s) := by rw [isUnit_iff_isUnit_det, cipher_det]; exact isUnit_one
lemma cipherFlag_unit : IsUnit (cipherFlag s v) := by
  rw [isUnit_iff_isUnit_det, cipherFlag_det]
  exact isUnit_one
namespace Act
omit [NumberField K] in
lemma idle_unit : IsUnit (idle : Act K m).mat := isUnit_one
omit [NumberField K] in
lemma xOnly_unit {M : Matrix (Coord m) (Coord m) (𝓞 K)} (hM : IsUnit M) (h : Coord m → ℝ) :
    IsUnit (xOnly M h).mat := by
  rw [isUnit_iff_isUnit_det]
  rw [xOnly]
  dsimp
  rw [det_fromBlocks_zero₂₁,det_one,mul_one,← isUnit_iff_isUnit_det]
  exact hM
lemma pure_unit : IsUnit (Act.pure s U t).mat := xOnly_unit (cipher_unit s) _
lemma neg_unit : IsUnit (Act.neg s U t T).mat := xOnly_unit T.unit _
lemma mix_unit : IsUnit (Act.mix s U t v).mat := by
  rw [isUnit_iff_isUnit_det, mix]
  dsimp
  rw [det_fromBlocks_zero₂₁, det_one, cipherFlag_det,mul_one]
  exact isUnit_one
lemma pure_h_sum :
    ∑ i, (Act.pure s U t).h i = Fintype.card (XCoord s.m) * U + 2 * t := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [Act.pure, xOnly, pureH]
lemma mix_h_sum :
    ∑ i, (Act.mix s U t v).h i = Fintype.card (XCoord s.m) * U + 2 * t := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [Act.mix, flagH]
  ring
lemma neg_h (i : Letter s.m) :
    (Act.neg s U t T).h i = -(Act.pure s U t).h i := by
  rcases i with ((i|i)|i)
  · rfl
  · rfl
  · exact (neg_zero).symm
lemma pure_h_mem {t U : ℝ} (ht : 0 ≤ t) (htu : t ≤ U) (i : Letter s.m) :
    (Act.pure s U t).h i ∈ Set.Icc 0 U := by
  rcases i with ((i|i)|i)
  · exact ⟨ht.trans htu, le_rfl⟩
  · exact ⟨ht, htu⟩
  · exact ⟨le_rfl, ht.trans htu⟩
lemma mix_h_mem {t U : ℝ} (ht : 0 ≤ t - (s.flag v).w/2) (htu : t + (s.flag v).w/2 ≤ U)
    (i : Letter s.m) :
    (Act.mix s U t v).h i ∈ Set.Icc 0 U := by
  have hh : t - (s.flag v).w/2 ≤ t + (s.flag v).w/2 := by
    linarith only [(s.flag v).w_nonneg]
  have hu := ht.trans (hh.trans htu)
  rcases i with ((i|i)|i)
  · exact ⟨hu, le_rfl⟩
  · fin_cases i
    · exact ⟨ht.trans hh, htu⟩
    · exact ⟨ht, hh.trans htu⟩
  · exact ⟨le_rfl, hu⟩
lemma neg_h_mem {t U : ℝ} (ht : 0 ≤ t) (htu : t ≤ U) (i : Letter s.m) :
    (Act.neg s U t T).h i ∈ Set.Icc (-U) 0 := by
  rw [neg_h]
  have ⟨h,h'⟩ := pure_h_mem s ht htu i
  exact ⟨neg_le_neg h', neg_nonpos.mpr h⟩
def idleVol (w : ℝ) : (idle : Act K m).Vol w where
  len _ := logScale w
  rank _ := 0
  lo _ := 1
  diag _ _ := Matrix.one_apply_eq _
  tri _ i j h := Or.inl (by simpa [Matrix.one_apply] using h)
  norm_sq σ i := by
    rw [idle]
    dsimp
    rw [one_mul, Matrix.map_one _ (by simp) (by simp)]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro j _ h
      simp [Ne.symm h]
  total _ := rfl
lemma idle_pred (w : ℝ) : (idleVol (K := K) (m := m) w).pred = 0 := by
  unfold Vol.pred
  change ∑ i : Letter m, 0 * _ = _
  simp
end Act
end OAI.NumberTheory.Beal.Calibration
end
end
end

-- OAI.NumberTheory.Beal.Calibration.MarkerBounds
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open WindowPrice Spectral
open Real NumberField
open scoped Classical BigOperators
theorem WindowPrice.psi_mono_Ioo : MonotoneOn psi (Set.Ioo 0 1) := by
  have h (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt psi (-log x / (1-x)^2 / 2) x := by
    have hx0 := hx.1
    have h1 : 0 < 1 - x := sub_pos.mpr hx.2
    have X := hasDerivAt_id' x
    have Y := X.const_sub 1
    convert! (((Y.log h1.ne').const_sub (1 - eulerMascheroniConstant)).sub
      ((X.mul (X.log hx0.ne')).div Y h1.ne')).div_const 2 using 1
    simp only [Pi.mul_apply]
    field_simp
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
    (f' := fun x => -log x / (1-x)^2 / 2)
  · exact fun x hx => (h x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (h x (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    obtain ⟨a,b⟩ := interior_subset hx
    exact div_nonneg (div_nonneg (neg_nonneg.mpr (log_nonpos a.le b.le))
      (sq_nonneg _)) (by norm_num)
theorem Spectral.theta_eq_psi (D : Band) :
    theta D = psi (D.lo / D.hi) - log (2 * π * exp 1) / 2 := by
  unfold theta psi
  dsimp only
  set q := D.hi / D.lo
  have h : 1 < q := (one_lt_div D.pos).mpr D.lt
  have p : 0 < q := zero_lt_one.trans h
  have p' := sub_pos.mpr h
  rw [← show q⁻¹ = D.lo / D.hi from inv_div ..]
  rw [show 1-q⁻¹ = (q-1)/q by field_simp, log_div p'.ne' p.ne', log_inv]
  field_simp
  ring
theorem WindowPrice.psi_le_of_len {D E : Band} (h : D.len ≤ E.len) :
    psi (E.lo / E.hi) ≤ psi (D.lo / D.hi) := by
  have m (I : Band) : I.lo / I.hi ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos I.pos I.hi_pos, (div_lt_one I.hi_pos).mpr I.lt⟩
  apply psi_mono_Ioo (m E) (m D)
  simpa only [Band.exp_len, one_div, inv_div] using
    one_div_le_one_div_of_le (exp_pos _) (exp_le_exp.mpr h)
namespace Angle
variable (a : Angle) (D : Band)
theorem leaf_width_crude : (a.leaf D).width ≤ 3 / D.lo := by
  calc
    _ ≤ 1 / (a.leaf D).lo := sub_le_self _ (one_div_nonneg.mpr (a.leaf D).hi_pos.le)
    _ ≤ _ := by
      rw [div_le_div_iff₀ (a.leaf D).pos D.pos, leaf_lo, ← mul_assoc]
      gcongr
      · exact D.pos.le
      · linarith [a.small]
theorem leaf_width_sub :
    (a.leaf D).width - 2 * D.width ∈ Set.Icc 0 (6 * a.η / D.lo) := by
  have d := D.pos
  have e := D.hi_pos
  have ha := a.pos
  have hm : 0 < 1-a.η := by linarith [a.small]
  rw [show (a.leaf D).width - 2 * D.width =
      2/(1-a.η) * a.η / D.lo + 2/(1+a.η) * a.η / D.hi by
        rw [Band.width, Band.width, leaf_lo, leaf_hi]; field_simp; ring]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 3 * a.η / D.lo + 3 * a.η / D.lo := by
      gcongr
      · rw [div_le_iff₀ hm]; linarith [a.small]
      · rw [div_le_iff₀ (by positivity)]; linarith
      · exact D.lt.le
    _ = _ := by ring
end Angle
namespace Calibration.State.Regular
variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type}
  [Fintype A] {S : State s q A} {g : Rate} {ε : ℝ}
  (hr : S.Regular g ε)
include hr
private theorem fee_marker (i : A × Letter s.m) (z : Slot K) (hlen : z.band.len = s.band.len) :
    S.κ * (S.P.marker i z S.top).fee ≤
      S.P.angle.ω * q *
        (2 * (S.κ * (S.P.angle.leaf z.band).width) *
          ((S.P.leaf i).width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε))) := by
  let D := S.P.angle.leaf z.band
  have hpsi : psi (D.lo / D.hi) ≤ psi (s.band.lo / s.band.hi) :=
    psi_le_of_len (hlen.ge.trans (S.P.angle.leaf_len_ge z.band))
  rw [theta_eq_psi]
  have hk := S.κ_pos
  have hw := S.P.angle.omega_pos
  have hd := D.width_pos
  refine (mul_le_mul_of_nonneg_left (S.P.fee_marker_le i z S.top (hr.shaped i)) hk.le).trans ?_
  linear_combination (S.κ * 2 * S.P.angle.ω * q * D.width) * hpsi
variable [Nonempty A]
theorem fee_old_le :
    S.κ * S.oldMarks.fee / S.denom ≤
      S.h * (Fintype.card (Letter s.m) *
        (2 * (3 / exp (g.r 49000)) *
          max 0 (g.r 510000 + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε)))) := by
  rw [div_le_iff₀' hr.denom_pos, h, Finset.expect_mul, ← S.sum_eq_denom, S.oldMarks_eq_sum]
  let M := max 0 (g.r 510000 + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε))
  let c := 2 * (3 / exp (g.r 49000)) * M
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  calc
    _ ≤ ∑ _ : S.old x, ∑ _ : Letter s.m, S.P.angle.ω * q * c := by
      refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun i _ =>
        (hr.fee_marker (x,i) z (hr.len x z Multiset.coe_mem)).trans ?_
      have hw := S.P.angle.omega_pos
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hk := S.κ_pos
      have hd := (S.P.angle.leaf z.1.band).width_pos
      apply mul_le_mul_of_nonneg _ _ (by positivity) (le_max_left ..)
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine (mul_le_mul_of_nonneg_left (S.P.angle.leaf_width_crude _) hk.le).trans ?_
        rw [← mul_div_assoc, mul_comm S.κ, ← div_div_eq_mul_div]
        exact div_le_div_of_nonneg_left (by norm_num) (exp_pos _)
          (hr.freq x z Multiset.coe_mem).1
      · exact le_max_of_le_right (add_le_add (hr.width_le _) le_rfl)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Multiset.card_coe, nsmul_eq_mul]
      rw [mul_left_comm _ (S.P.angle.ω * _), mul_left_comm _ (S.P.angle.ω * _)]
theorem fee_new_le [IsGalois ℚ K] :
    S.κ * S.newMarks.fee / S.denom ≤
      Module.finrank ℚ K *
        (2 * (S.P.angle.leaf s.band).width *
          (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε))) := by
  set C := OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε
  rw [div_le_iff₀' hr.denom_pos, width,
    ← Finset.expect_const (s := (Finset.univ : Finset A)) Finset.univ_nonempty C,
    ← Finset.expect_add_distrib, Finset.mul_expect, Finset.mul_expect,
    ← S.sum_eq_denom, S.newMarks_eq_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_left_comm (S.P.angle.ω * _), ← IsGalois.card_aut_eq_finrank,
    Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun τ _ => (hr.fee_marker _ _ (s.band.len_scale _ S.κ_pos)).trans ?_
  rw [hr.width_flat x _ (.inr 0)]
  dsimp only
  rw [band, S.P.angle.leaf_scale, Band.width_scale, mul_div_cancel₀ _ S.κ_pos.ne']
end Calibration.State.Regular
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.Calibration.SweepDefinitions
section
section
noncomputable section
open NumberField Real Matrix
open scoped BigOperators
namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice
structure Rebate (K : Type) [Field K] [CharZero K] (A : Type) where
  slot : Slot K
  active : Finset A
  f : A → ℝ
  F : Matrix A A (𝓞 K)
  C : Matrix A A (𝓞 K)
  D : Matrix A A (𝓞 K)
variable {K : Type} [Field K] [NumberField K]
variable {q : ℕ} {A : Type} {J : Type}
variable [Fintype A] [DecidableEq A] [Fintype J]
structure Rebate.Valid (r : Rebate K A) (B : Matrix A A (𝓞 K)) (h : A → ℝ) : Prop where
  factor : r.F * B = r.C
  inv : r.D * r.C = 1
  active_C : ∀ a ∈ r.active, ∀ b, r.C a b ≠ 0 → b ∈ r.active
  active_D : ∀ a ∈ r.active, ∀ b, r.D a b ≠ 0 → b ∈ r.active
  tri : ∀ a ∈ r.active, ∀ b, r.F a b ≠ 0 → r.f a ≤ h b
structure SweepData (K : Type) [Field K] [NumberField K] (q : ℕ) (A J : Type) where
  P : Packet K q A
  B : Matrix A A (𝓞 K)
  h : A → ℝ
  top : ℝ
  slots : A → Multiset (Slot K)
  reb : J → Rebate K A
  len : (K →+* ℂ) → A → ℝ
  lo : (K →+* ℂ) → Matrix A A ℂ
  rank : A → ℕ
  base : ℝ
namespace SweepData
variable (s : SweepData K q A J)
def test : Test K s.P.env :=
  s.P.markers s.slots s.top + s.P.taps s.B s.h
def pred : ℝ :=
  𝔼 a, (s.h a * (∑ σ, s.len σ a) +
    ∑ j, if a ∈ (s.reb j).active then
      2 * (s.reb j).slot.band.len * (s.top - (s.reb j).f a)
    else 0)
structure Valid (g : Rate) : Prop where
  q_pos : 0 < q
  angle : s.P.angle.η = g.r (-1_000_000_000)
  tame : ∀ a, s.P.stage.Tame (s.P.leaf a) (g.r 10)
  width : ∀ a, (s.P.leaf a).width ∈ Set.Icc (g.r 490000) (g.r 510000)
  base : s.base ∈ Set.Icc 0 (g.r 12000)
  depth : ∀ a, s.h a ≤ g.r 12000
  top : s.top = g.r 200000
  slots : ∀ a, s.slots a =
    ∑ j, if a ∈ (s.reb j).active then {(s.reb j).slot} else 0
  rebate : ∀ j, (s.reb j).Valid s.B s.h
  freq_lo : ∀ j, exp (-(g.r 70000)) ≤ (s.reb j).slot.band.lo
  freq_hi : ∀ j, (s.reb j).slot.band.hi ≤ exp (g.r 70000)
  apart : ∀ j k, j ≠ k →
    ((s.reb j).slot.band = (s.reb k).slot.band ∧ (s.reb j).slot.σ ≠ (s.reb k).slot.σ) ∨
    (s.reb j).slot.band.hi ≤ (s.reb k).slot.band.lo ∨
    (s.reb k).slot.band.hi ≤ (s.reb j).slot.band.lo
  count : Fintype.card J ≤ g.n 12000
  diag : ∀ σ a, s.lo σ a a = 1
  tri : ∀ σ a b, s.lo σ a b ≠ 0 → a = b ∨ s.rank b < s.rank a ∧ s.h a ≤ s.h b
  norm_sq : ∀ σ a,
    ∑ b, ‖(s.lo σ * s.B.map (fun x => σ x)) a b‖ ^ 2 *
      exp (2 * (2 * (s.P.leaf b).width)) ≤ exp (2 * s.len σ a)
  total : ∀ σ, ∑ a, s.len σ a = ∑ a, 2 * (s.P.leaf a).width
  len : ∀ σ a, s.len σ a ∈ Set.Icc 0 (g.r 600000)
  mean : (𝔼 a, s.h a) ≤ s.base + g.r 6000
  tail : (𝔼 a, max (s.base - s.h a) 0) ≤ g.r (-9_000_000)
end SweepData
def SweepUpper (K : Type) [Field K] [NumberField K] (g : Rate)
    (cost : ∀ {X : Type} [Finite X] [Nonempty X] {e : Cone.Env X}, Test K e → ℝ) : Prop :=
  ∀ {q : ℕ} {A J : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype J]
    (s : SweepData K q A J), s.Valid g →
      cost s.test / (q * s.P.angle.ω * Fintype.card A) ≤ s.pred + g.r 7500
end OAI.NumberTheory.Beal.Calibration
end
end
end

-- OAI.NumberTheory.Beal.Calibration.TreeFrame
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField
open scoped BigOperators Classical Kronecker
variable {K : Type} [Field K] [NumberField K]
variable {A A' J J' : Type}
structure Frame (K : Type) [Field K] [NumberField K] (A J : Type) where
  mat : Matrix A A (𝓞 K)
  h : A → ℝ
  scale : A → ℝ
  len : (K →+* ℂ) → A → ℝ
  lo : (K →+* ℂ) → Matrix A A ℂ
  rank : A → ℕ
  reb : J → Rebate K A
namespace Frame
variable [Fintype A] [Fintype A'] [DecidableEq A] [DecidableEq A']
variable (x : Frame K A J) (y : Frame K A' J')
structure Sound : Prop where
  unit : IsUnit x.mat
  diag : ∀ σ a, x.lo σ a a = 1
  tri : ∀ σ a b, x.lo σ a b ≠ 0 → a = b ∨ x.rank b < x.rank a ∧ x.h a ≤ x.h b
  norm_sq : ∀ σ a,
    ∑ b, ‖(x.lo σ * x.mat.map (fun w => σ w)) a b‖ ^ 2 * exp (2 * x.scale b) ≤
      exp (2 * x.len σ a)
  total : ∀ σ, ∑ a, x.len σ a = ∑ a, x.scale a
  rebate : ∀ j, (x.reb j).Valid x.mat x.h
def passive (z : Slot K) : Rebate K A where
  slot := z
  active := .univ
  f := x.h
  F := 1
  C := x.mat
  D := x.mat⁻¹
def tensorReb (l : Rebate K A) (r : Rebate K A') : Rebate K (A × A') where
  slot := l.slot
  active := l.active ×ˢ r.active
  f a := l.f a.1 + r.f a.2
  F := l.F ⊗ₖ r.F
  C := l.C ⊗ₖ r.C
  D := l.D ⊗ₖ r.D
def tensor : Frame K (A × A') (J ⊕ J') where
  mat := x.mat ⊗ₖ y.mat
  h a := x.h a.1 + y.h a.2
  scale a := x.scale a.1 + y.scale a.2
  len σ a := x.len σ a.1 + y.len σ a.2
  lo σ := x.lo σ ⊗ₖ y.lo σ
  rank a := x.rank a.1 + y.rank a.2
  reb := Sum.elim
    (fun j => tensorReb (x.reb j) (y.passive (x.reb j).slot))
    (fun j => tensorReb (x.passive (y.reb j).slot) (y.reb j))
variable {x y}
private theorem valid_passive (hx : x.Sound) (z : Slot K) :
    (x.passive z).Valid x.mat x.h where
  factor := one_mul _
  inv := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hx.unit)
  active_C := fun _ _ _ _ => Finset.mem_univ _
  active_D := fun _ _ _ _ => Finset.mem_univ _
  tri := by
    intro a _ b h
    have : a = b := by simpa [passive, Matrix.one_apply] using h
    cases this; exact le_rfl
private theorem valid_tensorReb {l : Rebate K A} {r : Rebate K A'}
    (hl : l.Valid x.mat x.h) (hr : r.Valid y.mat y.h) :
    (tensorReb l r).Valid (x.tensor y).mat (x.tensor y).h := by
  constructor
  · simp only [tensor, tensorReb, ← Matrix.mul_kronecker_mul, hl.factor, hr.factor]
  · simp only [tensorReb, ← Matrix.mul_kronecker_mul, hl.inv, hr.inv,
      Matrix.one_kronecker_one]
  all_goals
    rintro ⟨a,a'⟩ ha ⟨b,b'⟩ hab
    simp only [tensorReb, Matrix.kronecker_apply, mul_ne_zero_iff] at hab
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_product.mp ha
  · exact Finset.mem_product.mpr ⟨hl.active_C _ ha₁ _ hab.1, hr.active_C _ ha₂ _ hab.2⟩
  · exact Finset.mem_product.mpr ⟨hl.active_D _ ha₁ _ hab.1, hr.active_D _ ha₂ _ hab.2⟩
  · exact add_le_add (hl.tri _ ha₁ _ hab.1) (hr.tri _ ha₂ _ hab.2)
theorem sound_tensor (hx : x.Sound) (hy : y.Sound) : (x.tensor y).Sound where
  unit := by
    simp only [tensor]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker]
    exact (((Matrix.isUnit_iff_isUnit_det _).mp hx.unit).pow _).mul
      (((Matrix.isUnit_iff_isUnit_det _).mp hy.unit).pow _)
  diag := by
    rintro σ ⟨a,a'⟩
    simp only [tensor, Matrix.kronecker_apply, hx.diag, hy.diag, mul_one]
  tri := by
    rintro σ ⟨a,a'⟩ ⟨b,b'⟩ h
    simp only [tensor, Matrix.kronecker_apply, mul_ne_zero_iff] at h ⊢
    rcases hx.tri _ _ _ h.1 with rfl | ⟨hlt,hle⟩ <;>
      rcases hy.tri _ _ _ h.2 with rfl | ⟨hlt',hle'⟩
    · exact .inl rfl
    · exact .inr ⟨by omega, add_le_add le_rfl hle'⟩
    · exact .inr ⟨by omega, add_le_add hle le_rfl⟩
    · exact .inr ⟨by omega, add_le_add hle hle'⟩
  total := by
    intro σ
    simp only [tensor, Fintype.sum_prod_type, Finset.sum_add_distrib, hy.total,
      Finset.sum_const, ← Finset.smul_sum, hx.total]
  rebate := by
    rintro (j|j)
    · exact valid_tensorReb (hx.rebate j) (valid_passive hy _)
    · exact valid_tensorReb (valid_passive hx _) (hy.rebate j)
  norm_sq := by
    rintro σ ⟨a,a'⟩
    have hmap :
        (x.mat ⊗ₖ y.mat).map (fun w => σ w) =
        x.mat.map (fun w => σ w) ⊗ₖ y.mat.map (fun w => σ w) := by
      ext ⟨i,i'⟩ ⟨j,j'⟩
      simp
    simp only [tensor, hmap, ← Matrix.mul_kronecker_mul, Fintype.sum_prod_type,
      Matrix.kronecker_apply, norm_mul, mul_pow, mul_add, exp_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul (hx.norm_sq σ a) (hy.norm_sq σ a')
      (by positivity) (exp_pos _).le)
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
variable (x y)
variable [Fintype J] [Fintype J']
def slots (a : A) : Multiset (Slot K) :=
  ∑ j, if a ∈ (x.reb j).active then {(x.reb j).slot} else 0
theorem slots_tensor (a : A × A') :
    (x.tensor y).slots a = x.slots a.1 + y.slots a.2 := by
  simp only [slots, tensor, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    tensorReb, passive, Finset.mem_product, Finset.mem_univ, and_true, true_and]
omit [Fintype A] in
theorem card_slots (a : A) :
    (x.slots a).card = ∑ j, if a ∈ (x.reb j).active then 1 else 0 := by
  simp [slots, Multiset.card_sum, apply_ite]
omit [Fintype A] in
theorem card_slots_le (a : A) :
    (x.slots a).card ≤ Fintype.card J := by
  rw [x.card_slots, Finset.sum_boole, Nat.cast_id]
  exact Finset.card_filter_le ..
omit [Fintype A] in
theorem of_mem_slots {a : A} {z : Slot K} (hz : z ∈ x.slots a) :
    ∃ j, z = (x.reb j).slot := by
  obtain ⟨j,_,h⟩ := Multiset.mem_sum.mp hz
  split at h
  · exact ⟨j, Multiset.mem_singleton.mp h⟩
  · simp at h
def row (top : ℝ) (a : A) : ℝ :=
  x.h a * (∑ σ, x.len σ a) +
  ∑ j, if a ∈ (x.reb j).active then
    2 * (x.reb j).slot.band.len * (top - (x.reb j).f a) else 0
def slope (a : A) : ℝ :=
  (∑ σ, x.len σ a) -
  ∑ j, if a ∈ (x.reb j).active then 2 * (x.reb j).slot.band.len else 0
def pred (top : ℝ) : ℝ := 𝔼 a, x.row top a
theorem row_tensor (top : ℝ) (a : A × A') :
    (x.tensor y).row top a = x.row top a.1 + y.row top a.2 +
      (x.slope a.1 * y.h a.2 + x.h a.1 * y.slope a.2) := by
  simp only [row, slope, tensor, Fintype.sum_sum_type, Finset.sum_add_distrib,
    Sum.elim_inl, Sum.elim_inr, tensorReb, passive,
    Finset.mem_product, Finset.mem_univ, and_true, true_and]
  have l (p : Prop) [Decidable p] (b f : ℝ) :
      (if p then b * (top - (f + y.h a.2)) else (0 : ℝ)) =
      (if p then b * (top - f) else 0) - (if p then b else 0) * y.h a.2 := by
    split <;> ring
  have r (p : Prop) [Decidable p] (b f : ℝ) :
      (if p then b * (top - (x.h a.1 + f)) else (0 : ℝ)) =
      (if p then b * (top - f) else 0) - (if p then b else 0) * x.h a.1 := by
    split <;> ring
  simp only [l, r, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring
theorem pred_tensor [Nonempty A] (top : ℝ) :
    Fintype.card A' * ((x.tensor y).pred top - x.pred top) =
      (∑ i, y.row top i)
      + (𝔼 a, x.slope a) * (∑ i, y.h i)
      + (𝔼 a, x.h a) * (∑ i, y.slope i) := by
  unfold pred
  rw [← Finset.univ_product_univ, Finset.expect_product, mul_sub, Finset.mul_expect]
  simp only [Fintype.card_mul_expect]
  simp only [row_tensor, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Finset.expect_add_distrib]
  rw [Fintype.expect_const]
  simp only [← Finset.mul_expect, ← Finset.expect_mul]
  ring
omit [Fintype A] in
theorem active_const (a : A) (c : ℝ) :
    (∑ j, if a ∈ (x.reb j).active then c else 0) = c * (x.slots a).card := by
  rw [x.card_slots, Nat.cast_sum, Finset.mul_sum]
  simp [mul_ite]
theorem mean_slope (hx : x.Sound) (B : ℝ)
    (hb : ∀ j, (x.reb j).slot.band.len = B) :
    (𝔼 a, x.slope a) = Module.finrank ℚ K * (𝔼 a, x.scale a)
      - 2 * B * (𝔼 a, ((x.slots a).card : ℝ)) := by
  simp only [slope, hb, x.active_const, Finset.expect_sub_distrib, ← Finset.mul_expect]
  apply congrArg (· - _)
  rw [Finset.expect_sum_comm]
  have hm (σ) : (𝔼 a, x.len σ a) = 𝔼 a, x.scale a := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hx.total]
  simp only [hm, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Embeddings.card]
def erase : Frame K A Empty :=
  { x with reb := Empty.elim }
omit [Fintype A] [Fintype J] in
@[simp] theorem slots_erase (a : A) : x.erase.slots a = 0 := by simp [slots]
omit [Fintype J] in
theorem sound_erase (hx : x.Sound) : x.erase.Sound where
  unit := hx.unit
  diag := hx.diag
  tri := hx.tri
  total := hx.total
  norm_sq := hx.norm_sq
  rebate := fun j => Empty.elim j
theorem pred_erase (top B H : ℝ) (hB : 0 ≤ B)
    (hb : ∀ j, (x.reb j).slot.band.len = B)
    (hh : ∀ j a, (x.reb j).f a ≤ H) :
    x.erase.pred top ≤ x.pred top -
      2 * B * (top - H) * (𝔼 a, ((x.slots a).card : ℝ)) := by
  rw [le_sub_iff_add_le, Finset.mul_expect]
  unfold pred
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro a _
  rw [← x.active_const, row, row]
  simp only [Fintype.sum_empty, add_zero, erase]
  apply add_le_add le_rfl
  refine Finset.sum_le_sum ?_
  intro j _
  rw [hb]
  split
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hh _ _) _) (by positivity)
  · exact le_rfl
def root (H w : ℝ) : Frame K Unit Empty where
  mat := 1
  h _ := H
  scale _ := w
  len _ _ := w
  lo _ := 1
  rank _ := 0
  reb := Empty.elim
theorem sound_root (H w : ℝ) : (root (K := K) H w).Sound where
  unit := isUnit_one
  diag _ _ := Matrix.one_apply_eq _
  tri _ _ _ _ := .inl (Subsingleton.elim ..)
  total _ := rfl
  norm_sq σ a := by
    cases a
    simp [root]
  rebate := fun j => Empty.elim j
theorem pred_root (top H w : ℝ) :
    (root (K := K) H w).pred top = H * (Module.finrank ℚ K * w) := by
  simp [pred, row, root, Embeddings.card]
end Frame
end OAI.NumberTheory.Beal.Calibration.Tree
end
end
end

-- OAI.NumberTheory.Beal.Calibration.TreeMove
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField
open scoped BigOperators Classical Kronecker
variable {K : Type} [Field K] [NumberField K]
open Spectral Filter
variable {m : ℕ}
def inc : Letter m → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)
def shift (D : ℕ) (i : Letter m) : ℝ := 2 * (inc i * log D)
theorem shift_eq (D : ℕ) (i : Letter m) :
    shift D i = 4 * log D + Act.logScale (-2 * log D) i := by
  cases i <;> simp only [shift, inc, Act.logScale, Sum.elim_inl, Sum.elim_inr] <;>
    push_cast <;> ring
structure Move (s : Input K) (D : ℕ) where
  act : Act K s.m
  vol : act.Vol (-2 * log D)
  mark : Bool
  t : ℝ
  unit : IsUnit act.mat
  cover : mark = true → ∀ i j, act.mat⁻¹ (.inl i) j ≠ 0 → t ≤ act.h j
namespace Move
variable {s : Input K} {D : ℕ}
variable (a : Move s D) (b : Band)
def active (τ : Gal(K/ℚ)) : Finset (Letter s.m) :=
  if a.mark then {.inl (.inl (s.slot τ))} else ∅
def frame : Frame K (Letter s.m) Gal(K/ℚ) where
  mat := a.act.mat
  h := a.act.h
  scale := shift D
  len σ i := 4 * log D + a.vol.len σ i
  lo := a.vol.lo
  rank := a.vol.rank
  reb τ :=
    { slot := ⟨τ,b⟩
      active := a.active τ
      f := fun _ => a.t
      F := a.act.mat⁻¹
      C := 1
      D := 1 }
theorem sound : (a.frame b).Sound where
  unit := a.unit
  diag := a.vol.diag
  tri := a.vol.tri
  total := by
    intro σ
    simp only [frame, shift_eq, Finset.sum_add_distrib, a.vol.total]
  rebate := by
    intro τ
    simp only [frame]
    constructor <;> dsimp
    · exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp a.unit)
    · exact one_mul _
    · simp [Matrix.one_apply]
    · simp [Matrix.one_apply]
    · intro i hi
      by_cases h : a.mark
      · simp [active, h] at hi
        subst i; apply a.cover h
      · simp [active, h] at hi
  norm_sq := by
    intro σ i
    simp only [frame, shift_eq, mul_add, exp_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (a.vol.norm_sq σ i) (exp_pos _).le)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
theorem slots (i : Letter s.m) :
    (a.frame b).slots i = if a.mark then currentSlots s b i else 0 := by
  by_cases h : a.mark
  · simp only [Frame.slots, frame, active, h, ite_true, Finset.mem_singleton, currentSlots]
    rw [← Finset.sum_filter]
    refine Eq.trans ?_ (Multiset.sum_map_singleton _)
    rw [Multiset.map_map]
    rfl
  · simp [Frame.slots, frame, active, h]
section Galois
variable [IsGalois ℚ K]
theorem count :
    (∑ i, ((a.frame b).slots i).card) =
      if a.mark then Module.finrank ℚ K else 0 := by
  simp only [Frame.card_slots]
  rw [Finset.sum_comm]
  have : Fintype.card Gal(K/ℚ) = Module.finrank ℚ K :=
    (Nat.card_eq_fintype_card.symm.trans (IsGalois.card_aut_eq_finrank _ _))
  by_cases h : a.mark <;> simp [frame, active, h, this]
theorem sum_row (top : ℝ) :
    (∑ i, (a.frame b).row top i) =
      Module.finrank ℚ K * (4 * log D) * (∑ i, a.act.h i) + a.vol.pred
        + (if a.mark then 2 * b.len * (top - a.t) * Module.finrank ℚ K else 0) := by
  simp only [Frame.row, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum, Act.Vol.pred, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [frame, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Embeddings.card]
    ring
  · change (∑ i, ∑ j, if i ∈ ((a.frame b).reb j).active then
        2 * b.len * (top - a.t) else 0) = _
    simp only [Frame.active_const, ← Finset.mul_sum, ← Nat.cast_sum, a.count]
    split <;> simp
theorem sum_slope :
    (∑ i, (a.frame b).slope i) =
      Module.finrank ℚ K * (∑ i : Letter s.m, shift D i)
        - (if a.mark then 2 * b.len * Module.finrank ℚ K else 0) := by
  rw [← Fintype.card_mul_expect, Frame.mean_slope _ (a.sound b) b.len (fun _ => rfl),
    mul_sub, mul_left_comm _ (Module.finrank ℚ K : ℝ), mul_left_comm _ (2 * b.len)]
  simp only [Fintype.card_mul_expect, ← Nat.cast_sum, a.count]
  simp [frame, mul_ite]
end Galois
structure Small (g : Rate) : Prop where
  h (i) : |a.act.h i| ≤ g.r 1
  len (σ i) : |4 * log D + a.vol.len σ i| ≤ g.r 1
  rebate : |a.t| ≤ g.r 1
theorem small_eventually : ∀ᶠ g in atTop, a.Small g := by
  filter_upwards [eventually_all.mpr (fun i => Rate.big_r |a.act.h i|),
    eventually_all.mpr (fun σ => eventually_all.mpr (fun i =>
      Rate.big_r |4 * log D + a.vol.len σ i|)), Rate.big_r |a.t|] with g h l r
  exact ⟨h,l,r⟩
def idle (s : Input K) (D : ℕ) : Move s D where
  act := .idle
  vol := Act.idleVol _
  mark := false
  t := 0
  unit := Act.idle_unit
  cover := by simp
def neg {U t : ℝ} {T : Trans s} (v : (Act.neg s U t T).Vol (-2 * log D)) :
    Move s D where
  act := .neg s U t T
  vol := v
  mark := false
  t := 0
  unit := Act.neg_unit ..
  cover := by simp
def pure {U t : ℝ} (htu : t ≤ U) (v : (Act.pure s U t).Vol (-2 * log D)) :
    Move s D where
  act := .pure s U t
  vol := v
  mark := true
  t := t
  unit := Act.pure_unit ..
  cover := by
    rintro _ i ((j|j)|j) h
    · exact htu
    · exact le_rfl
    · exfalso; apply h
      have hh := congrArg (fun M => M (Sum.inl i) (Sum.inr j))
        (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (Act.pure_unit s U t)))
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Act.pure, Act.xOnly, Matrix.one_apply] using hh
def mix {U t : ℝ} {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K}
    (ht : 0 ≤ t - (s.flag v).w / 2) (htu : t + (s.flag v).w / 2 ≤ U)
    (V : (Act.mix s U t v).Vol (-2 * log D)) : Move s D where
  act := .mix s U t v
  vol := V
  mark := true
  t := 0
  unit := Act.mix_unit ..
  cover := fun _ _ j _ => (Act.mix_h_mem s v ht htu j).1
end Move
end OAI.NumberTheory.Beal.Calibration.Tree
end
end
end

-- OAI.NumberTheory.Beal.Calibration.Polar
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration
open Matrix NumberField Real
open Spectral OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K]
open WindowPrice
def State.resNet {s : Input K} {q : ℕ} {A : Type} [Fintype A]
    (S : State s q A) (C : TestPrice K) (a : Act K s.m) (m : ℕ) (H : ℝ) : ℝ :=
  S.cost C (S.oldMarks + S.taps a + S.reserve a m H) - S.resCost a m H
def Polar (s : Input K) (C : TestPrice K) : Prop :=
  ∀ {q : ℕ} [NeZero q] {A : Type} [Fintype A] [Nonempty A]
    (S : State s q A) (U t : ℝ) (T : Trans s) (m M : ℕ) (H : ℝ),
    0 ≤ t → t ≤ U → (∀ x, S.d x + U ≤ H) → M ≠ 0 → m * T.N ∣ M →
    2 * S.resNet C .idle M H + (U-t) * 2 * Module.finrank ℚ K * log T.N ≤
      S.resNet C (.pure s U t) m H + S.cost C (S.oldMarks + S.taps (.neg s U t T))
end OAI.NumberTheory.Beal.Calibration
end
end
end
