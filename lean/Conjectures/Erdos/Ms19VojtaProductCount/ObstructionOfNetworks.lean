import Conjectures.Erdos.Ms19VojtaProductCount.CertifiedProbes
import Conjectures.Erdos.Ms19VojtaProductCount.TransportNetwork
import Conjectures.Erdos.Ms19VojtaProductCount.CostContradiction
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part100Reduction
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part077Main
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part061Transfer
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part003Factor
import Conjectures.Erdos.Ms19VojtaProductCount.Rules
import Conjectures.Erdos.Ms19VojtaProductCount.LinearInequalities2

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Obstruction Of Networks

open OAI.Linear.ObstructionOfNetworks

open OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.NumberTheory.ABC.Witt MvPolynomial Polar OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {Row Col : Type} [Fintype Row]

section
variable {α β k : Type} [CommRing k]
  {T : MvPolynomial α k →ₗ[k] MvPolynomial β k}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem transfer_C (hT : T 1 = 1) (c : k) : T (C c) = C c := by
  have : C c = c • (1 : MvPolynomial α k) := by
    rw [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]
  rw [this, map_smul, hT, Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem transfer_mul_C (f : MvPolynomial α k) (c : k) :
    T (f * C c) = T f * C c := by
  simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_comm (C c)] using map_smul T c f

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem transfer_entry (hT : T 1 = 1)
    (F : Matrix Col Row (MvPolynomial α k)) (S : Matrix Row Col k) (d e : Col) (t : k) :
    T ((F * S.map (C (σ := α))) d e - C t) =
      (F.map T * S.map (C (σ := β))) d e - C t := by
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sub, transfer_C hT, map_sum, transfer_mul_C]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem deg_entry {w : α → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (F : Matrix Col Row (MvPolynomial α k)) (hF : ∀ d r, Deg w D (F d r))
    (S : Matrix Row Col k) (d e : Col) (t : k) :
    Deg w D ((F * S.map (C (σ := α))) d e - C t) := by
  rw [Matrix.mul_apply]
  refine Deg.sub (Deg.sum fun r _ => ?_) (Deg.C hD)
  rw [Matrix.map_apply, mul_comm]
  exact (hF d r).C_mul _

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem sub_probe (F : Matrix Col Row (MvPolynomial α k)) (S S' : Matrix Row Col k) :
    F * (S - S').map (C (σ := α)) =
      F * S.map (C (σ := α)) - F * S'.map (C (σ := α)) := by
  rw [← Matrix.mul_sub]
  congr 1
  ext; simp
end

variable {s p n q : ℕ} [NeZero s] [Fact p.Prime]
variable {σ L Alt : Type} [Fintype σ] [DecidableEq Col]
variable {A : Fin n → σ → ℤ} {z : L → σ → ℤ}
  {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
  {D degree radius β a : ℝ}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private def Reads (q : ℕ) (o : Orbit p s) (g : Fin n → G s ℤ) (radius : ℝ)
    (F : Matrix Col Row (MvPolynomial (Fin n × Slot s) (ZMod p))) (U : Matrix Row Col (ZMod p)) (Y : Matrix Col Col (ZMod p)) : Prop :=
  ∀ d e, Residual q o g radius
    ((F * U.map (C (σ := Fin n × Slot s))) d e - C (Y d e))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private def centers (s : ℕ) [NeZero s] (A : Fin n → σ → ℤ) (z : L → σ → ℤ)
    (mask : Fin n → G s ℤ) (i : L) (j : Fin n) : G s ℤ :=
  mask j * central s (∑ x, A j x * z i x)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem reads_certificate
    (pol : Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)))
    (hD : 0 ≤ D) (hd : degree ≤ D) (target : L)
    (hcert : HasCert (fun i x => (z i x : W p s (ZMod p))) S first target degree radius)
    (o : Orbit p s) (mask : Fin n → G s ℤ) :
    ∃ F : Matrix Col Row (MvPolynomial (Fin n × Slot s) (ZMod p)),
      (∀ i alt, Reads q o (centers s A z mask i) radius F (S i first - S i alt) 0) ∧
      Reads q o (centers s A z mask target) radius F (S target first) 1 := by
  obtain ⟨T, hT, ht⟩ := exists_transfer o mask A pol
  obtain ⟨F, hdeg, hdiff, hid⟩ := hcert
  have hdeg' := fun d r => (hdeg d r).mono hd
  refine ⟨F.map T, ?_, ?_⟩
  · intro i alt d e
    rw [← transfer_entry hT]
    refine ht (z i) _ _ (deg_entry hD F hdeg' _ _ _ _) ?_
    rw [Matrix.zero_apply, map_zero, sub_zero, sub_probe, Matrix.sub_apply, Jet, sub_zero]
    exact hdiff i alt d e
  · intro d e
    rw [← transfer_entry hT]
    refine ht (z target) _ _ (deg_entry hD F hdeg' _ _ _ _) ?_
    simpa only [Jet, sub_zero, Matrix.one_apply, apply_ite C, map_zero, map_one] using hid d e

end OAI.NumberTheory.ABC.Decoder

end
end

section

namespace OAI.NumberTheory.ABC.Assembly
open Decoder Real Filter

variable {σ : Scale} {s T q : ℕ}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem degree (f : Fits σ T q) :
    σ.Cstar * T ≤ σ.n * (q : ℝ) / 10000 := by
  have hS := σ.S_pos
  have h : σ.Cstar * (2 * σ.gamma) ≤ 1 / 10000 := by
    unfold Scale.Cstar Scale.gamma
    field_simp
    linarith [σ.hS]
  calc
    _ ≤ σ.Cstar * (2 * σ.gamma * σ.n * q) :=
      mul_le_mul_of_nonneg_left f.hi σ.Cstar_pos.le
    _ = σ.Cstar * (2 * σ.gamma) * (σ.n * (q : ℝ)) := by ring
    _ ≤ (1 / 10000) * (σ.n * (q : ℝ)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem radius (hs : (s : ℝ) ≤ σ.S) (f : Fits σ T q) :
    (σ.a + σ.beta * (4 * (s : ℝ)^2)) * σ.n * q ≤ σ.rho * T := by
  have hS := σ.S_pos
  have h₁ : σ.a + σ.beta * (4 * (s : ℝ)^2) ≤
      σ.a + σ.beta * (4 * σ.S^2) := by
    have := σ.beta_pos
    gcongr
  have h₂ : σ.a + σ.beta * (4 * σ.S^2) ≤ σ.rho * σ.gamma := by
    unfold Scale.a Scale.beta Scale.rho Scale.gamma
    field_simp
    nlinarith [σ.hS]
  calc
    _ ≤ σ.rho * σ.gamma * σ.n * q := by
      gcongr
      exact h₁.trans h₂
    _ = σ.rho * (σ.gamma * σ.n * q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left f.lo σ.rho_pos.le

end OAI.NumberTheory.ABC.Assembly
end

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open OAI.NumberTheory.ABC Assembly Decoder Transport Filter Real PrimeTransport ProbeCost
open Fintype (card)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
local instance projectObstructionOfNetworkss_ne_zero : (fun {α : Sort _} (_ : α) => α) @s_ne_zero := @s_ne_zero

variable {P : ProbeParameters} (w : Inputs P) (A : Fin P.σ.n → w.Axis → ℤ) {T q : ℕ}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private def y (i : Fin P.σ.N) (j : Fin P.σ.n) : ℤ := ∑ x, A j x * w.z i x

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem packets (m : Polar.Moments A) (f : Fits P.σ T q) (hq : P.s ^ 3 ≤ q)
    (d : Probes P T) :
    ∃ W : PacketSys (G P.s ℤ), W.Strong P.σ.a q ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], w.Certified d p →
        CanDecode P.σ.beta (fun i b => red p (d.probe i b)) P.star
          (W p).π (fun i j mask => (W p).F (mask * central P.s (y w A i j))) := by
  let o (p : ℕ) [Fact p.Prime] := (orbitStatement p P.s).some
  have hs : 2 ≤ P.s := le_trans (by norm_num : 2 ≤ 10 ^ 6) P.s_lo
  choose fr strong using fun (p : ℕ) [Fact p.Prime] =>
    frame_realize p P.s (o p) q P.σ.a hs hq P.σ.a_pos P.σ.a_le
  refine ⟨fun p _ => (fr p).packet, strong, ?_⟩
  filter_upwards [Polar.polar (s := P.s) m (NeZero.pos _) f.two_le_q] with p hp
  intro inst cert
  change CanDecode P.σ.beta (fun i b => (d.probe i b).map Int.cast) P.star
    (testProj p P.s q P.σ.a) (fun i j mask => (fr p).frame (mask * central P.s (y w A i j)))
  intro mask
  obtain ⟨pol⟩ := @hp inst
  rw [Fintype.card_fin] at pol
  have hr := mul_le_mul_of_nonneg_right (Assembly.radius P.s_hi f)
    (by positivity : 0 ≤ (p : ℝ) ^ (P.s - 1))
  obtain ⟨F, hdiff, hid⟩ := reads_certificate pol (by positivity) (by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (Assembly.degree f) (by positivity))
    P.star cert (o p) mask
  have ha := P.σ.a_le.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  refine ⟨inflate Subtype.val (Aperture.embed ha) F, ?_⟩
  intro i Q J hJ hQ
  constructor
  · refine (readJets (fr p) P.σ.a_pos.le ha hr (centers P.s A w.z mask i) F _ 0 Q J hJ hQ
      (hdiff i true)).trans ?_
    exact Matrix.kronecker_zero _
  · rintro rfl
    exact readJets (fr p) P.σ.a_pos.le ha hr _ F _ _ Q J hJ hQ hid

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem y_bound (signs : ∀ j x, |A j x| = 1) (i j) {h : ℝ}
    (hh : ∀ x, |(w.z i x : ℝ)| ≤ exp h) :
    |(y w A i j : ℝ)| ≤ exp (P.σ.n + h) := by
  have hn : card w.Axis ≤ P.σ.n :=
    w.card_le_Q.trans (Nat.le_of_dvd P.σ.n_pos ((dvd_pow_self _ (by decide)).trans w.n_mult))
  unfold y
  push_cast
  calc
    _ ≤ ∑ x, |(A j x : ℝ) * w.z i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : w.Axis, exp h := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul, ← Int.cast_abs, signs, Int.cast_one, one_mul]
      exact hh x
    _ = (card w.Axis : ℝ) * exp h := by simp
    _ ≤ _ := by
      rw [exp_add]
      refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hn).trans ?_) (exp_pos _).le
      exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem exp_target : P.σ.n + 2 * P.H / P.K ≤ 3 * P.H / P.K := by
  exact (let wLP0 : ℕ := P.σ.n; let wLP1 : ℝ := wLP0.cast; let wLP2 : ℝ := P.H; let wLP3 : ℝ := (2 * wLP2); let wLP4 : ℝ := P.K; let wLP5 : ℝ := (wLP3 / wLP4); let wLP6 : ℝ := (wLP1 + wLP5); let wLP7 : ℝ := (3 * wLP2); let wLP8 : ℝ := (wLP7 / wLP4); (@Classical.byContradiction (wLP6 ≤ wLP8) (fun (hLP9 : (¬wLP6 ≤ wLP8)) => let vLP10 := @Rules.L false wLP4; let wLP11 : ℝ := (10 ^ 10); let wLP12 : ℝ := P.σ.S; let wLP13 : ℝ := (rexp wLP12); let wLP14 : ℝ := (rexp wLP13); let wLP15 : ℝ := (rexp wLP14); let wLP16 : ℝ := (rexp wLP4); let wLP17 : ℝ := wLP4⁻¹; let wLP18 : ℝ := (wLP7 * wLP17); let vLP19 := @Rules.L false wLP15; let vLP20 := @Rules.L false wLP16; let wLP21 : ℝ := (rexp wLP1); let wLP22 : ℝ := (rexp wLP21); let vLP23 := @Rules.L false wLP22; let wLP24 : ℝ := (wLP3 * wLP17); let vLP25 := @Rules.L false wLP14; let vLP26 := @Rules.L false wLP21; let vLP27 := @Rules.L false wLP17; let vLP28 := @Rules.L false wLP13; let wLP29 : ℝ := (wLP17 * wLP2); let vLP30 := @Rules.L false wLP2; let vLP31 := @Rules.L false wLP29; let vLP32 := @chainSW (0 : ℝ) wLP15 wLP4 ((Transcendence.Arith.Scl.Rules.exp_false wLP14).1) P.K_lo; let wLP33 : ℝ := (wLP17 * wLP7); let wLP34 : ℝ := (wLP17 * 1); let wLP35 : ℝ := (wLP7 * wLP34); let wLP36 : ℝ := (wLP7 * 1); let vLP37 := @Monomial.Proof.single wLP17; let vLP38 := @Monomial.Proof.single wLP7; let vLP39 := @Monomial.Proof.rfl' wLP29; let wLP40 : ℝ := (wLP17 * wLP3); let wLP41 : ℝ := (wLP3 * 1); let wLP42 : ℝ := (wLP17 * wLP41); let vLP43 := @Monomial.Proof.single wLP3; let vLP44 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP17 wLP2).1) (((Transcendence.Arith.Scl.Rules.inv_rules false wLP4).2.1) vLP32) (@chainSW (0 : ℝ) wLP22 wLP2 ((Transcendence.Arith.Scl.Rules.exp_false wLP21).1) P.H_lo); have lLP45 := linearBound3472134745230720875 vLP10 wLP4 wLP11 wLP12 wLP15 wLP16 wLP1 wLP18 wLP6 vLP19 wLP14 vLP20 vLP23 wLP21 wLP24 vLP25 wLP13 vLP26 vLP27 vLP28 wLP29 vLP30 vLP31 (((Transcendence.Arith.Scl.Rules.log_rules false wLP4).2.1) (@RealTerm.weaken (0 : ℝ) wLP4 vLP32)) Rules.one_rule P.σ.hS P.K_lo P.n_lo (@Asym.realNLe wLP6 wLP8 hLP9) (@Rules.Scale.linear wLP11 (1) false 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))) ((Transcendence.Arith.Scl.Rules.exp_false wLP14).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP4).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP21).2) (@Rules.add_rule wLP1 wLP5) ((Transcendence.Arith.Scl.Rules.exp_false wLP13).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP1).2) ((Transcendence.Arith.Scl.Rules.inv_rules false wLP4).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP12).2) (@Monomial.Proof.dist wLP17 wLP7 (3 * wLP2) wLP18 (3 * wLP29) (@Monomial.Proof.join wLP33 wLP18 wLP35 (@Monomial.Proof.merge wLP17 wLP7 wLP34 wLP36 wLP35 vLP37 vLP38 (@Monomial.Proof.takeR wLP7 wLP34 (1) wLP34 (@Monomial.Proof.right wLP34))) (@Monomial.Proof.merge wLP7 wLP17 wLP36 wLP34 wLP35 vLP38 vLP37 (@Monomial.Proof.takeL wLP7 (1) wLP34 wLP34 (@Monomial.Proof.left wLP34)))) (@Monomial.Proof.scale wLP17 3 wLP2 wLP29 vLP39) (@Rules.Scale.linear wLP7 wLP2 false 3 0 (@Rules.Scale.left (3) wLP2 false 3 1 (@Rules.Scale.nat 3)))) (@Monomial.Proof.dist wLP17 wLP3 (2 * wLP2) wLP24 (2 * wLP29) (@Monomial.Proof.join wLP40 wLP24 wLP42 (@Monomial.Proof.merge wLP17 wLP3 wLP34 wLP41 wLP42 vLP37 vLP43 (@Monomial.Proof.takeL wLP17 (1) wLP41 wLP41 (@Monomial.Proof.left wLP41))) (@Monomial.Proof.merge wLP3 wLP17 wLP41 wLP34 wLP42 vLP43 vLP37 (@Monomial.Proof.takeR wLP17 wLP41 (1) wLP41 (@Monomial.Proof.right wLP41)))) (@Monomial.Proof.scale wLP17 2 wLP2 wLP29 vLP39) (@Rules.Scale.linear wLP3 wLP2 false 2 0 (@Rules.Scale.left (2) wLP2 false 2 1 (@Rules.Scale.nat 2)))) (@liftLe false wLP22 wLP2 P.H_lo ((Transcendence.Arith.Scl.Rules.exp_false wLP21).1)) (((Transcendence.Arith.Scl.Rules.log_rules false wLP15).2.1) (@RealTerm.weaken (0 : ℝ) wLP15 ((Transcendence.Arith.Scl.Rules.exp_false wLP14).1))) (((Transcendence.Arith.Scl.Rules.log_rules false wLP16).2.1) (@RealTerm.weaken (0 : ℝ) wLP16 ((Transcendence.Arith.Scl.Rules.exp_false wLP4).1))) (((Transcendence.Arith.Scl.Rules.log_rules false wLP14).2.1) (@RealTerm.weaken (0 : ℝ) wLP14 ((Transcendence.Arith.Scl.Rules.exp_false wLP13).1))) (((Transcendence.Arith.Scl.Rules.log_rules false wLP21).2.1) (@RealTerm.weaken (0 : ℝ) wLP21 ((Transcendence.Arith.Scl.Rules.exp_false wLP1).1))) (((Transcendence.Arith.Scl.Rules.log_rules false wLP13).2.1) (@RealTerm.weaken (0 : ℝ) wLP13 ((Transcendence.Arith.Scl.Rules.exp_false wLP12).1))) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP17 wLP2).2.2.2.2.2.2.2.2.2.2.1) vLP44) (((Transcendence.Arith.Scl.Rules.log_rules false wLP29).2.1) (@RealTerm.weaken (0 : ℝ) wLP29 vLP44)); lLP45)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem exp_helper :
    P.σ.n + exp (-390 * P.X) * P.H ≤ exp (-388 * P.X) * P.H := by
  simp only [ProbeParameters.X, Scale.B_eq]
  exact (let wLP0 : ℕ := P.σ.n; let wLP1 : ℝ := wLP0.cast; let wLP2 : ℝ := (-390); let wLP3 : ℝ := P.σ.S; let wLP4 : ℝ := (wLP3 ^ 200); let wLP5 : ℝ := (wLP1 * wLP4); let wLP6 : ℝ := (wLP2 * wLP5); let wLP7 : ℝ := (rexp wLP6); let wLP8 : ℝ := P.H; let wLP9 : ℝ := (wLP7 * wLP8); let wLP10 : ℝ := (wLP1 + wLP9); let wLP11 : ℝ := (-388); let wLP12 : ℝ := (wLP11 * wLP5); let wLP13 : ℝ := (rexp wLP12); let wLP14 : ℝ := (wLP13 * wLP8); (@Classical.byContradiction (wLP10 ≤ wLP14) (fun (hLP15 : (¬wLP10 ≤ wLP14)) => let wLP16 : ℝ := P.K; let wLP17 : ℝ := (rexp wLP16); let wLP18 : ℝ := (rexp wLP3); let wLP19 : ℝ := (rexp wLP18); let wLP20 : ℝ := (rexp wLP19); let vLP21 := @Rules.L false wLP20; let vLP22 := @Rules.L false wLP17; let wLP23 : ℝ := (rexp wLP1); let wLP24 : ℝ := (rexp wLP23); let vLP25 := @Rules.L false wLP24; let vLP26 := @Rules.L false wLP19; let vLP27 := @Rules.L false wLP23; let vLP28 := @Rules.L false wLP13; let vLP29 := @Rules.L false wLP8; let vLP30 := @Rules.L false wLP14; let vLP31 := @Rules.L false wLP10; let vLP32 := @Asym.realNLe wLP10 wLP14 hLP15; let vLP33 := @Rules.Scale.linear wLP12 wLP5 true 388 0 (@Rules.Scale.left wLP11 wLP5 true 388 1 (@Rules.Scale.negate (388) false 388 1 (@Rules.Scale.nat 388))); let vLP34 := @Rules.Scale.linear wLP6 wLP5 true 390 0 (@Rules.Scale.left wLP2 wLP5 true 390 1 (@Rules.Scale.negate (390) false 390 1 (@Rules.Scale.nat 390))); let vLP35 := ((Transcendence.Arith.Scl.Rules.log_rules false wLP20).2.1) (@RealTerm.weaken (0 : ℝ) wLP20 ((Transcendence.Arith.Scl.Rules.exp_false wLP19).1)); let vLP36 := ((Transcendence.Arith.Scl.Rules.log_rules false wLP17).2.1) (@RealTerm.weaken (0 : ℝ) wLP17 ((Transcendence.Arith.Scl.Rules.exp_false wLP16).1)); let vLP37 := ((Transcendence.Arith.Scl.Rules.log_rules false wLP19).2.1) (@RealTerm.weaken (0 : ℝ) wLP19 ((Transcendence.Arith.Scl.Rules.exp_false wLP18).1)); let vLP38 := @chainSW (0 : ℝ) wLP24 wLP8 ((Transcendence.Arith.Scl.Rules.exp_false wLP23).1) P.H_lo; let vLP39 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP13 wLP8).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP12).1) vLP38; let vLP40 := @Rules.L false wLP4; let vLP41 := @Rules.L false (1); let vLP42 := @Rules.L false (2); let wLP43 : ℝ := (10 ^ 10); let vLP44 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); let vLP45 := @Rules.Scale.linear wLP43 (1) false 10000000000 0 vLP44; have lLP46 := linearBound65085994082540919 wLP43 Rules.one_rule vLP45; let vLP47 := @chainSW (0 : ℝ) wLP43 wLP3 lLP46 P.σ.hS; let vLP48 := ((Transcendence.Arith.Scl.Rules.npowLit false wLP3 (200) (Eq.refl true)).2.1) vLP47; let vLP49 := @RealTerm.eqLe vLP41 (0 : ℝ) (@Rules.log_one_rule false); have lLP50 := linearBound17793059364664089148 vLP42 Transcendence.Arith.Scl.Rules.log_two_false.2; let vLP51 := @Rules.L false wLP3; let vLP52 := @Rules.L false wLP43; let vLP53 := @Rules.Scale.K false 10000000000 1; let vLP54 := @Rules.Scale.K false 2 1; let vLP55 := @Rules.Scale.K false 9765625 1; let vLP56 := @Rules.Scale.K2 false; have lLP57 := linearBound14098799684080148085 vLP54 vLP42 Transcendence.Arith.Scl.Rules.log_two_false.1 vLP56; let vLP58 := @Rules.Scale.K false 5 1; have lLP59 := linearBound6497414349204489324 vLP58 vLP42 Transcendence.Arith.Scl.Rules.log_two_false.1 ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1); let vLP60 := @Rules.Scale.Kpower false 9765625 10 5 (Eq.refl true); have lLP61 := linearBound1737373841077408677 vLP55 vLP58 lLP59 vLP60; let vLP62 := @Rules.Scale.Kproduct false 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true); have lLP63 := linearBound9084418815546127095 vLP53 vLP54 vLP55 lLP57 lLP61 vLP62; let vLP64 := @Rules.Scale.liftUnit false wLP43 false 10000000000 1 vLP44; have lLP65 := linearBound3531707819143201180 vLP52 vLP53 lLP63 vLP64; let vLP66 := @liftLe false wLP43 wLP3 P.σ.hS lLP46; have lLP67 := linearBound12693047097452605422 vLP51 vLP52 lLP65 vLP66; have lLP68 := linearBound6361864977252433739 vLP40 vLP51 lLP67 ((Transcendence.Arith.Scl.Rules.npowLit false wLP3 (200) (Eq.refl true)).2.2.1); have lLP69 := linearBound3396617147914228187 vLP41 vLP42 vLP40 vLP49 lLP50 lLP68 Rules.one_rule; let vLP70 := @RealTerm.notLe wLP4 (18446744073709551616 * (1)) (@revLe (@RealTerm.le wLP4 (18446744073709551616 * (1))) vLP40 (vLP41 + (64 * vLP42)) (@Rules.compareLe false false false 0 64 wLP4 (1) vLP48) lLP69); let vLP71 := @Rules.L false wLP18; let vLP72 := ((Transcendence.Arith.Scl.Rules.log_rules false wLP3).2.1) (@RealTerm.weaken (0 : ℝ) wLP3 vLP47); have lLP73 := linearBound6219321068131228236 vLP40 vLP42 vLP71 wLP43 wLP3 vLP51 P.σ.hS Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 vLP45 ((Transcendence.Arith.Scl.Rules.exp_false wLP3).2) ((Transcendence.Arith.Scl.Rules.npowLit false wLP3 (200) (Eq.refl true)).2.2.1) vLP72; let vLP74 := @RealTerm.notLe wLP18 (256 * wLP4) (@revLe (@RealTerm.le wLP18 (256 * wLP4)) vLP71 (vLP40 + (8 * vLP42)) (@Rules.compareLe false false false 0 8 wLP18 wLP4 ((Transcendence.Arith.Scl.Rules.exp_false wLP3).1)) lLP73); let vLP75 := @Rules.L false wLP6; let vLP76 := @Rules.L false wLP1; let vLP77 := @Rules.Scale.K false 390 1; let vLP78 := @Rules.Scale.K false 195 1; let vLP79 := @Rules.Scale.K false 3 1; let vLP80 := @Rules.Scale.K false 65 1; let vLP81 := @Rules.Scale.K false 13 1; let vLP82 := @Rules.L false wLP5; let vLP83 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP1 wLP4).1) (@chainSW (0 : ℝ) wLP17 wLP1 ((Transcendence.Arith.Scl.Rules.exp_false wLP16).1) P.n_lo) vLP48; let vLP84 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP1 wLP4).2.2.2.2.2.2.2.2.2.2.1) vLP83; have lLP85 := linearBound3237243486913152620 vLP51 vLP42 vLP40 vLP58 vLP52 vLP53 vLP54 vLP55 ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.1 ((Transcendence.Arith.Scl.Rules.npowLit false wLP3 (200) (Eq.refl true)).2.2.1) vLP64 vLP62 vLP56 vLP60 vLP66; have lLP86 := linearBound1678075926821210002 vLP75 vLP42 vLP27 vLP76 wLP1 wLP20 wLP16 wLP17 vLP21 wLP19 vLP22 vLP26 wLP18 vLP40 vLP51 vLP77 vLP54 vLP78 vLP79 vLP80 vLP58 vLP81 wLP3 vLP82 wLP4 ((Transcendence.Arith.Scl.Rules.log_rules false wLP1).2.1 (Transcendence.Arith.Scl.Rules.nat_rules wLP0).1) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 P.K_lo P.n_lo ((Transcendence.Arith.Scl.Rules.exp_false wLP19).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP16).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP18).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP1).2) ((Transcendence.Arith.Scl.Rules.npowLit false wLP3 (200) (Eq.refl true)).2.2.1) (@Rules.Scale.Kproduct false 390 1 2 195 (Eq.refl true) (Eq.refl true)) vLP56 (@Rules.Scale.Kproduct false 195 1 3 65 (Eq.refl true) (Eq.refl true)) ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).2) ((Transcendence.Arith.Scl.Rules.Scale.enclose false 3 256 405 406 (Eq.refl true) (Eq.refl true)).2) (@Rules.Scale.Kproduct false 65 1 5 13 (Eq.refl true) (Eq.refl true)) ((Transcendence.Arith.Scl.Rules.Scale.enclose false 13 256 947 948 (Eq.refl true) (Eq.refl true)).2) vLP35 vLP36 vLP37 vLP72 vLP84 (((Transcendence.Arith.Scl.Rules.Scale.lift false wLP6 wLP5 true 390 1 (Transcendence.Arith.Scl.Rules.Scale.left wLP2 wLP5 true 390 1 (Transcendence.Arith.Scl.Rules.Scale.negate (390) false 390 1 (Transcendence.Arith.Scl.Rules.Scale.nat 390))) (Eq.refl true)).1) vLP83) vLP70 vLP74 (@RealTerm.notLe wLP4 (256 * wLP3) (@revLe (@RealTerm.le wLP4 (256 * wLP3)) vLP40 (vLP51 + (8 * vLP42)) (@Rules.compareLe false false false 0 8 wLP4 wLP3 vLP48) lLP85)); let wLP87 : ℝ := (wLP8 * wLP7); let wLP88 : ℝ := (wLP7 * 1); let wLP89 : ℝ := (wLP8 * wLP88); let wLP90 : ℝ := (wLP8 * 1); let vLP91 := @Monomial.Proof.single wLP8; let vLP92 := @Monomial.Proof.single wLP7; let wLP93 : ℝ := (wLP8 * wLP13); let wLP94 : ℝ := (wLP13 * 1); let wLP95 : ℝ := (wLP8 * wLP94); let vLP96 := @Monomial.Proof.single wLP13; let vLP97 := @Rules.L false wLP7; have lLP98 := linearBound17619565904403732664 vLP41 vLP42 vLP71 vLP49 lLP50 (@chainWW (10000000000 * (1)) wLP3 vLP71 (@chainWW (10000000000 * (1)) wLP43 wLP3 (@RealTerm.eqGe wLP43 (10000000000 * (1)) vLP45) P.σ.hS) (@RealTerm.eqGe vLP71 wLP3 ((Transcendence.Arith.Scl.Rules.exp_false wLP3).2))) Rules.one_rule; have lLP99 := linearBound10378831915765987754 vLP97 vLP42 vLP28 vLP58 wLP20 wLP16 vLP21 wLP19 vLP22 vLP26 wLP18 wLP12 wLP5 wLP6 vLP40 vLP51 vLP52 vLP53 vLP54 vLP55 vLP76 vLP82 ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.1 P.K_lo ((Transcendence.Arith.Scl.Rules.exp_false wLP19).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP16).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP18).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP12).2) vLP33 ((Transcendence.Arith.Scl.Rules.exp_false wLP6).2) vLP34 ((Transcendence.Arith.Scl.Rules.npowLit false wLP3 (200) (Eq.refl true)).2.2.1) vLP64 vLP62 vLP56 vLP60 vLP66 (@liftLe false wLP17 wLP1 P.n_lo ((Transcendence.Arith.Scl.Rules.exp_false wLP16).1)) vLP35 vLP37 ((Transcendence.Arith.Scl.Rules.log_rules false wLP5).2.1 ((Transcendence.Arith.Scl.Rules.mul_rules false wLP1 wLP4).2.2.2.2.1 (Transcendence.Arith.Scl.Rules.nat_rules wLP0).1 (Transcendence.Arith.Scl.Rules.powEvenRules wLP3 (200) (Transcendence.Arith.Scl.Rules.powEven 100)).1)) vLP84 (@RealTerm.notLe wLP18 (18446744073709551616 * (1)) (@revLe (@RealTerm.le wLP18 (18446744073709551616 * (1))) vLP71 (vLP41 + (64 * vLP42)) (@Rules.compareLe false false false 0 64 wLP18 (1) ((Transcendence.Arith.Scl.Rules.exp_false wLP3).1)) lLP98)); have lLP100 := linearBound11562795855983954871 wLP17 wLP1 wLP20 wLP16 wLP14 wLP10 vLP21 wLP19 vLP22 vLP25 wLP23 wLP9 vLP26 wLP18 vLP27 vLP28 wLP12 wLP5 wLP6 vLP29 vLP30 vLP31 wLP4 P.n_lo Rules.one_rule P.K_lo vLP32 ((Transcendence.Arith.Scl.Rules.exp_false wLP19).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP16).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP23).2) (@Rules.add_rule wLP1 wLP9) ((Transcendence.Arith.Scl.Rules.exp_false wLP18).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP1).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP12).2) vLP33 vLP34 (@liftLe false wLP24 wLP8 P.H_lo ((Transcendence.Arith.Scl.Rules.exp_false wLP23).1)) vLP35 vLP36 vLP37 (((Transcendence.Arith.Scl.Rules.log_rules false wLP23).2.1) (@RealTerm.weaken (0 : ℝ) wLP23 ((Transcendence.Arith.Scl.Rules.exp_false wLP1).1))) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP13 wLP8).2.2.2.2.2.2.2.2.2.2.1) vLP39) (@liftLt false wLP14 wLP10 vLP32 vLP39) (((Transcendence.Arith.Scl.Rules.log_rules false wLP10).2.1) (@RealTerm.weaken (0 : ℝ) wLP10 (@chainWS (0 : ℝ) wLP14 wLP10 (@RealTerm.weaken (0 : ℝ) wLP14 vLP39) vLP32))) vLP70 vLP74 (@RealTerm.notLe wLP23 (256 * (-wLP6)) (@revLe (@RealTerm.le wLP23 (256 * (-wLP6))) vLP27 (vLP75 + (8 * vLP42)) (@Rules.compareLe false false true 0 8 wLP23 wLP6 ((Transcendence.Arith.Scl.Rules.exp_false wLP1).1)) lLP86)) (@Project.posLt wLP8 (256 * wLP7) wLP13 (256 * wLP9) wLP14 (@Monomial.Proof.scale wLP8 256 wLP7 wLP9 (@Monomial.Proof.join wLP87 wLP9 wLP89 (@Monomial.Proof.merge wLP8 wLP7 wLP90 wLP88 wLP89 vLP91 vLP92 (@Monomial.Proof.takeL wLP8 (1) wLP88 wLP88 (@Monomial.Proof.left wLP88))) (@Monomial.Proof.merge wLP7 wLP8 wLP88 wLP90 wLP89 vLP92 vLP91 (@Monomial.Proof.takeR wLP8 wLP88 (1) wLP88 (@Monomial.Proof.right wLP88))))) (@Monomial.Proof.join wLP93 wLP14 wLP95 (@Monomial.Proof.merge wLP8 wLP13 wLP90 wLP94 wLP95 vLP91 vLP96 (@Monomial.Proof.takeL wLP8 (1) wLP94 wLP94 (@Monomial.Proof.left wLP94))) (@Monomial.Proof.merge wLP13 wLP8 wLP94 wLP90 wLP95 vLP96 vLP91 (@Monomial.Proof.takeR wLP8 wLP94 (1) wLP94 (@Monomial.Proof.right wLP94)))) vLP38 (@RealTerm.notLe wLP13 (256 * wLP7) (@revLe (@RealTerm.le wLP13 (256 * wLP7)) vLP28 (vLP97 + (8 * vLP42)) (@Rules.compareLe false false false 0 8 wLP13 wLP7 ((Transcendence.Arith.Scl.Rules.exp_false wLP12).1)) lLP99))); lLP100)))

section

variable {W : PacketSys (G P.s ℤ)} {z : Fin P.σ.N → Fin P.σ.n → ℤ} (net : Network P T W z)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private def R (i : Fin P.σ.N) (j : Fin P.σ.n) : Matrix net.D net.D ℤ := net.leg i j * net.via

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem R_small (i j y x) :
    |(R net i j y x : ℝ)| ≤ exp (P.σ.zeta * height P T i / 4 / P.σ.n) :=
  (((net.leg_good i j).row.mul (net.via_good i).row).mono (by apply le_of_eq; ring)).entry_le y x

open Classical in

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private def stage (d : Probes P T) : Stage P T where
  toProbes := d
  D := net.D
  Minus := Box P.s net.start
  Plus := Box P.s net.hub
  minus := net.minus
  plus := net.plus
  even_minus := net.minus_even
  even_plus := net.plus_even
  size_minus := net.size_minus
  size_plus := net.size_plus
  R := R net
  det_ne j := by
    rw [R, Matrix.det_mul]
    exact mul_ne_zero (net.leg_good P.star j).det_ne (net.via_good P.star).det_ne
  small_R j y x := by simpa only [height, ite_eq_left] using R_small net P.star j y x
  tiny_R i hi j y x := by
    refine (R_small net i j y x).trans (exp_le_exp.mpr ?_)
    rw [height, ite_eq_right hi]
    exact (let wLP0 : ℝ := P.σ.S; let wLP1 : ℝ := (1 / wLP0); let wLP2 : ℝ := (-210); let wLP3 : ℕ := P.σ.n; let wLP4 : ℝ := wLP3.cast; let vLP6 := @HMul.hMul ℝ ℝ ℝ instHMul wLP4 (@HPow.hPow ℝ ℕ ℝ instHPow wLP0 (@Classical.choose ℕ (fun (hLP5 : ℕ) => (hLP5 = 200)) Scale.B._proof_1)); let wLP7 : ℝ := T.cast; let wLP8 : ℝ := P.H; let wLP9 : ℝ := (wLP7 * wLP8); let wLP10 : ℝ := (-160); let wLP12 : ℕ := (choose Scale.B._proof_1); let wLP13 : ℝ := (wLP0 ^ wLP12); let wLP14 : ℝ := (wLP4 * wLP13); let wLP15 : ℝ := (wLP2 * wLP14); let wLP16 : ℝ := (rexp wLP15); let wLP17 : ℝ := (wLP16 * wLP9); let wLP18 : ℝ := (wLP1 * wLP17); let wLP19 : ℝ := (wLP18 / 4); let wLP20 : ℝ := (wLP19 / wLP4); let wLP21 : ℝ := (wLP10 * wLP14); let wLP22 : ℝ := (rexp wLP21); let wLP23 : ℝ := (wLP22 * wLP9); let wLP24 : ℝ := (wLP23 / wLP4); (@Classical.byContradiction (@LE.le ℝ instLE (@HDiv.hDiv ℝ ℝ ℝ instHDiv (@HDiv.hDiv ℝ ℝ ℝ instHDiv (@HMul.hMul ℝ ℝ ℝ instHMul wLP1 (@HMul.hMul ℝ ℝ ℝ instHMul (@Real.exp (@HMul.hMul ℝ ℝ ℝ instHMul wLP2 vLP6)) wLP9)) (4)) wLP4) (@HDiv.hDiv ℝ ℝ ℝ instHDiv (@HMul.hMul ℝ ℝ ℝ instHMul (@Real.exp (@HMul.hMul ℝ ℝ ℝ instHMul wLP10 vLP6)) wLP9) wLP4)) (fun (hLP11 : (¬wLP20 ≤ wLP24)) => let vLP25 := @HMul.hMul ℝ ℝ ℝ instHMul wLP10 vLP6; let vLP26 := @Real.exp vLP25; let vLP27 := @HMul.hMul ℝ ℝ ℝ instHMul vLP26 wLP9; let wLP28 : ℝ := wLP4⁻¹; let vLP29 := @HMul.hMul ℝ ℝ ℝ instHMul vLP27 wLP28; let vLP30 := @Rules.L false vLP29; let vLP31 := @Rules.L false vLP27; let vLP32 := @Rules.L false wLP28; let vLP33 := @Rules.L false (2); let vLP34 := @Rules.L false vLP26; let vLP35 := @Rules.Scale.K false 1 4; let vLP36 := @Rules.Scale.K false 4 1; let wLP37 : ℝ := wLP0⁻¹; let wLP38 : ℝ := (1 * wLP37); let vLP39 := @Rules.L false wLP38; let vLP40 := @Rules.L false wLP37; let vLP41 := @Rules.Scale.K false 2 1; let vLP42 := @Rules.L false wLP0; let vLP43 := @HMul.hMul ℝ ℝ ℝ instHMul wLP2 vLP6; let vLP44 := @Real.exp vLP43; let vLP45 := @Rules.L false vLP44; let wLP46 : ℝ := (10 ^ 10); let vLP47 := @Rules.L false wLP46; let vLP48 := @Rules.Scale.K false 10000000000 1; let vLP49 := @Rules.Scale.K false 9765625 1; let vLP50 := @Rules.Scale.K false 5 1; let vLP51 := @HMul.hMul ℝ ℝ ℝ instHMul vLP44 wLP9; let vLP52 := @HMul.hMul ℝ ℝ ℝ instHMul wLP1 vLP51; let vLP53 := @HDiv.hDiv ℝ ℝ ℝ instHDiv vLP52 (4); let vLP54 := @HMul.hMul ℝ ℝ ℝ instHMul vLP53 wLP28; let vLP55 := @Rules.L false vLP54; let wLP56 : ℝ := ((4)⁻¹); let vLP57 := @HMul.hMul ℝ ℝ ℝ instHMul vLP52 wLP56; let vLP58 := @Rules.L false vLP57; let vLP59 := @Rules.L false vLP52; let vLP60 := @Rules.L false vLP51; let vLP61 := @Rules.L false wLP9; let vLP62 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); have lLP63 := linearBound65085994082540919 wLP46 Rules.one_rule (@Rules.Scale.linear wLP46 (1) false 10000000000 0 vLP62); let vLP64 := @chainSW (0 : ℝ) wLP46 wLP0 lLP63 P.σ.hS; let vLP65 := @Rules.Scale.linear wLP38 wLP37 false 1 0 (@Rules.Scale.left (1) wLP37 false 1 1 Rules.Scale.one); let vLP66 := @HMul.hMul ℝ ℝ ℝ instHMul wLP28 vLP52; let wLP67 : ℝ := (rexp wLP4); let wLP68 : ℝ := (rexp wLP67); let vLP69 := @Asym.realNLe (@HDiv.hDiv ℝ ℝ ℝ instHDiv vLP53 wLP4) (@HDiv.hDiv ℝ ℝ ℝ instHDiv vLP27 wLP4) hLP11; let vLP70 := @chainWS (0 : ℝ) vLP29 vLP54 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP23 wLP28).2.2.2.2.1) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP22 wLP9).2.2.2.2.1) (@RealTerm.weaken (0 : ℝ) vLP26 ((Transcendence.Arith.Scl.Rules.exp_false wLP21).1)) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP7 wLP8).2.2.2.2.1) ((Transcendence.Arith.Scl.Rules.nat_rules T).1) (@RealTerm.weaken (0 : ℝ) wLP8 (@chainSW (0 : ℝ) wLP68 wLP8 ((Transcendence.Arith.Scl.Rules.exp_false wLP67).1) P.H_lo)))) ((Transcendence.Arith.Scl.Rules.inv_rules false wLP4).2.2.2.1 (Transcendence.Arith.Scl.Rules.nat_rules wLP3).1)) vLP69; let vLP71 := @HMul.hMul ℝ ℝ ℝ instHMul vLP57 (1); let vLP72 := @HMul.hMul ℝ ℝ ℝ instHMul wLP28 vLP71; let wLP73 : ℝ := (wLP28 * 1); let vLP74 := @Monomial.Proof.single wLP28; let vLP75 := @Monomial.Proof.single vLP57; have lLP76 := linearBound3854878474572507597 vLP66 vLP54 vLP70 (@Monomial.Proof.dist wLP28 (4 * vLP57) vLP52 (4 * vLP54) vLP66 (@Monomial.Proof.scale wLP28 4 vLP57 vLP54 (@Monomial.Proof.join (@HMul.hMul ℝ ℝ ℝ instHMul wLP28 vLP57) vLP54 vLP72 (@Monomial.Proof.merge wLP28 vLP57 wLP73 vLP71 vLP72 vLP74 vLP75 (@Monomial.Proof.takeL wLP28 (1) vLP71 vLP71 (@Monomial.Proof.left vLP71))) (@Monomial.Proof.merge vLP57 wLP28 vLP71 wLP73 vLP72 vLP75 vLP74 (@Monomial.Proof.takeR wLP28 vLP71 (1) vLP71 (@Monomial.Proof.right vLP71))))) (@Monomial.Proof.rfl' vLP66) (@Rules.Scale.linear vLP57 vLP52 false 1 3 (@Rules.Scale.right vLP52 wLP56 false 1 4 (@Rules.Scale.inv (4) false 4 1 (@Rules.Scale.nat 4))))); let vLP77 := @RealTerm.notLe vLP52 (0 : ℝ) (@revLe (@RealTerm.le vLP52 (0 : ℝ)) vLP66 (0 : ℝ) ((Transcendence.Arith.Scl.Rules.mul_rules false wLP28 wLP18).2.2.2.2.2.1 ((Transcendence.Arith.Scl.Rules.inv_rules false wLP4).2.2.2.1 (Transcendence.Arith.Scl.Rules.nat_rules wLP3).1)) lLP76); let vLP78 := @RealTerm.notLe vLP51 (0 : ℝ) (@revLe (@RealTerm.le vLP51 (0 : ℝ)) vLP52 (0 : ℝ) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP1 wLP17).2.2.2.2.2.1) (@RealTerm.weaken (0 : ℝ) wLP38 (@chainSW (0 : ℝ) wLP37 wLP38 (((Transcendence.Arith.Scl.Rules.inv_rules false wLP0).2.1) vLP64) (@RealTerm.eqGe wLP38 wLP37 vLP65)))) vLP77); let vLP79 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP22 wLP9).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP21).1) (@RealTerm.notLe wLP9 (0 : ℝ) (@revLe (@RealTerm.le wLP9 (0 : ℝ)) vLP51 (0 : ℝ) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP16 wLP9).2.2.2.2.2.1) (@RealTerm.weaken (0 : ℝ) vLP44 ((Transcendence.Arith.Scl.Rules.exp_false wLP15).1))) vLP78)); let wLP80 : ℝ := P.K; let wLP81 : ℝ := (rexp wLP80); let vLP82 := @chainSW (0 : ℝ) wLP81 wLP4 ((Transcendence.Arith.Scl.Rules.exp_false wLP80).1) P.n_lo; let vLP83 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP23 wLP28).1) vLP79 (((Transcendence.Arith.Scl.Rules.inv_rules false wLP4).2.1) vLP82); let wLP84 : ℝ := (wLP18 * wLP56); have lLP85 := linearBound8730570313005181387 vLP30 vLP31 vLP32 vLP33 vLP34 vLP25 vLP35 vLP36 vLP6 vLP39 vLP40 vLP41 vLP42 vLP45 vLP43 vLP47 vLP48 vLP49 vLP50 vLP55 vLP58 vLP59 vLP60 vLP61 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP23 wLP28).2.2.2.2.2.2.2.2.2.2.1) vLP83) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.1 ((Transcendence.Arith.Scl.Rules.exp_false wLP21).2) (@Rules.Scale.Kinv false 4) (@Rules.Scale.linear vLP25 vLP6 true 160 0 (@Rules.Scale.left wLP10 vLP6 true 160 1 (@Rules.Scale.negate (160) false 160 1 (@Rules.Scale.nat 160)))) (@Rules.compareEq false wLP38 wLP37 vLP65) (@Rules.Scale.Kpower false 4 2 2 (Eq.refl true)) ((Transcendence.Arith.Scl.Rules.inv_rules false wLP0).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP15).2) (@Rules.Scale.K2 false) (@Rules.Scale.linear vLP43 vLP6 true 210 0 (@Rules.Scale.left wLP2 vLP6 true 210 1 (@Rules.Scale.negate (210) false 210 1 (@Rules.Scale.nat 210)))) (@Rules.Scale.liftUnit false wLP46 false 10000000000 1 vLP62) (@Rules.Scale.Kproduct false 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.Kpower false 9765625 10 5 (Eq.refl true)) ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) (@liftLe false wLP46 wLP0 P.σ.hS lLP63) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP4 wLP13).1) vLP82 (((Transcendence.Arith.Scl.Rules.pow_rules false wLP0 wLP12).2.1) vLP64)) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP19 wLP28).2.2.2.2.2.2.2.2.2.2.1) vLP70) (((Transcendence.Arith.Scl.Rules.Scale.lift false wLP84 wLP18 false 1 4 (Transcendence.Arith.Scl.Rules.Scale.right wLP18 wLP56 false 1 4 (Transcendence.Arith.Scl.Rules.Scale.inv (4) false 4 1 (Transcendence.Arith.Scl.Rules.Scale.nat 4))) (Eq.refl true)).1) vLP77) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP1 wLP17).2.2.2.2.2.2.2.2.2.2.1) vLP77) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP16 wLP9).2.2.2.2.2.2.2.2.2.2.1) vLP78) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP22 wLP9).2.2.2.2.2.2.2.2.2.2.1) vLP79) (@liftLt false vLP29 vLP54 vLP69 vLP83); lLP85)))
  sim_R i hi j := by simp only [R, red_mul, net.leg_cong i hi]

open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)
open scoped Kronecker

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem split :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Cost.HasSplit P.σ.lam P.σ.kappa P.σ.B
        (fun i j => discrepancy
          ((W p).F ∘ (fun x => (net.minus x).val))
          ((W p).F ∘ (fun x => (net.plus x).val * central P.s (z i j)))
          (red p (R net i j))) := by
  filter_upwards [(net.via_good P.star).eventually_leaks, eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (net.leg_good i j).eventually_leaks] with p hv hl
  intro inst j
  let mid := (W p).F ∘ (fun x => (net.plus x).val)
  let δ := discrepancy ((W p).F ∘ (fun x => (net.minus x).val)) mid (red p net.via)
  let δ' (i : Fin P.σ.N) := discrepancy mid
    ((W p).F ∘ (fun x => (net.plus x).val * central P.s (z i j)))
    (red p (net.leg i j))
  let L (i : Fin P.σ.N) := red p (net.leg i j) ⊗ₖ (1 : Matrix (W p).V (W p).V (ZMod p))
  refine ⟨(fun i => L i * δ),
    (fun i => δ' i * (red p net.via ⊗ₖ (1 : Matrix (W p).B (W p).B (ZMod p)))),
    ?_, ?_, ?_⟩
  · intro i
    simp only [R, red_mul]
    exact discrepancy_mul _ mid _ _ _
  · rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    change LowRank _ (Cost.vcat L * δ)
    exact LowRank.mul_left (@hv inst) _
  · intro i
    rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    exact LowRank.mul_right (hl i j) _

end

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem probe_obstruction_of_networks (networks : PrimeTransport.NetworksExist) :
    ProbeObstruction := by
  intro P w probes
  obtain ⟨A, signs, moments⟩ :=
    Polar.signs w.Q w.two_le_Q w.power_two w.Axis P.σ.n w.card_le_Q w.n_mult

  obtain ⟨v, nets⟩ := networks P
  have joint := eventually_fit P.σ ((eventually_ge_atTop (P.s ^ 3)).and nets)
  obtain ⟨u, probes⟩ := probes
  obtain ⟨T, ⟨d, hr, hc, certs⟩, ⟨q, f, hq, make⟩, bad⟩ :=
    (probes.and_eventually (joint.and (eventually_undecodable P u (2*v)))).exists

  obtain ⟨W, strong, decode⟩ := packets w A moments f hq d
  have cong (i) (hi : i ≠ P.star) j : (P.prime i : ℤ)^P.s ∣ y w A P.star j - y w A i j := by
    rw [dvd_sub_comm, y, y, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum (fun x _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (w.sim i hi x) _)
  obtain ⟨net, sz⟩ := make T W (y w A) f.lo f.hi strong
    (fun j => (y_bound w A signs _ j w.small).trans (exp_le_exp.mpr exp_target))
    (fun i hi j => (y_bound w A signs i j (w.tiny i hi)).trans (exp_le_exp.mpr exp_helper))
    cong
  refine bad (stage net d) hr hc ?_ ?_
  · rw [pow_mul]
    exact sz.trans (Nat.pow_le_pow_left f.q_le v)

  obtain ⟨e, size⟩ := packet_size strong
  refine ⟨e, (certs.and_eventually (size.and (decode.and (split net)))).mono ?_⟩
  rintro p ⟨⟨inst, cert⟩, small, dec, spl⟩
  let witness : (stage net d).Residue p :=
    .mk (W p).V (W p).B (packet_aspect P.s_hi (strong p)) (W p).π
      (fun m => (W p).F (Box.val m))
      (fun i j m => (W p).F (Box.val m * central P.s (y w A i j)))
      (fun _ => (W p).left_inv _) (fun _ _ _ => (W p).left_inv _)
      spl (fun mask => dec cert (Box.val ∘ mask))
  exact ⟨inst, witness, small⟩

end OAI.NumberTheory.EffectiveVojta.Obstruction
