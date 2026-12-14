import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part042JetInverse
import Conjectures.Erdos.Ms19VojtaProductCount.TaylorProbes
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.Erdos.Ms19VojtaProductCount.PowerSplitting
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part014Determinant
import Conjectures.Erdos.Ms19VojtaProductCount.Rules
import Conjectures.Erdos.Ms19VojtaProductCount.LinearInequalities1

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Amplified Agreement

section

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {R : Type*} [CommRing R]

noncomputable def patchPower (T : ℕ) (cut : ℝ) (f g : R) : R :=
  ∑ m ∈ Finset.range (T + 1),
    if (m : ℝ) ≤ cut then (g - f) ^ m * f ^ (T - m) * T.choose m else 0

variable {σ : Type*}

theorem deg_patchPower (T : ℕ) (cut : ℝ) {a extra : ℝ} (he : 0 ≤ extra)
    {w : σ → ℝ} {f g : MvPolynomial σ R} (hf : Deg w a f) (hg : Deg w (a + extra) g) :
    Deg w (T * a + cut * extra) (patchPower T cut f g) := by
  refine Deg.sum fun m hm ↦ ?_
  split
  next h =>
    rw [mul_comm _ (Nat.cast _), ← nsmul_eq_mul (T.choose m)]
    have hgf := hg.sub (hf.mono (le_add_of_nonneg_right he))
    refine Deg.smul (((hgf.pow m).mul (hf.pow (T - m))).mono ?_) (T.choose m)
    rw [Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]
    linear_combination extra * h
  · exact Deg.zero

theorem jet_patchPower (T : ℕ) {p s : ℕ} [Fact p.Prime]
    {cut r : ℝ} (hc : 0 ≤ cut) (hr : 0 ≤ r)
    {z : σ → W p s R} {f g : WP σ s R} (h : Jet z r f g) :
    Jet z (cut * r) (patchPower T cut f g) (g ^ T) := by
  have hpow := add_pow (g - f) f T
  rw [sub_add_cancel] at hpow
  rw [hpow]
  refine Jet.sum fun m _ ↦ ?_
  split
  · exact Jet.refl _
  next hmc =>
    have hm := lt_of_not_ge hmc
    have hm0 : 0 < m := Nat.cast_pos.mp (hc.trans_lt hm)
    have hmz : Jet z (cut * r) ((g - f) ^ m) 0 := by
      rw [Jet, sub_zero, map_pow]
      exact (h.symm.high.pow hm0).mono (mul_le_mul_of_nonneg_right hm.le hr)
    simpa only [zero_mul] using
      ((hmz.mul_right (f ^ (T - m))).mul_right (T.choose m)).symm

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

end
end

-- Full Probe Certificate

section

open OAI.Linear.FullProbeCertificate

open OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter Probe

variable (g : JetAgreement)

section
variable (p : ℕ)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private def base : WP g.σ g.s (ZMod p) := aeval (fun i ↦ X (i, 0)) g.m₀

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma deg_base : Deg (wt p) (g.C * g.K) (g.base p) := by
  refine ((Deg.total g.m₀).mono g.degree).aeval (fun i ↦ Deg.X ?_)
  simp [wt]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma energy_base : Deg (energy p) 0 (g.base p) := by
  have h : Deg 0 0 g.m₀ := fun _ _ ↦ le_of_eq (OAI.NumberTheory.ABC.Witt.weight_zero _)
  refine h.aeval (fun i ↦ Deg.X ?_)
  simp [energy]

end

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma patch_budget (P T : ℕ) :
    T * (g.low * g.K * P) + 4 * g.scale.rho * T * (2 * g.C * g.K * P) ≤
      g.rate false * g.K * (T * (P : ℝ)) := by
  have h : 8 * g.scale.rho * g.C ≤ g.margin := by
    unfold OAI.NumberTheory.ABC.Scale.rho margin; rw [g.scale_S]
    exact (let wLP0 : ℝ := g.C; let wLP1 : ℝ := (wLP0 ^ 4); let wLP2 : ℝ := (wLP1 ^ 3); let wLP3 : ℝ := (1 / wLP2); let wLP4 : ℝ := (8 * wLP3); let wLP5 : ℝ := (wLP4 * wLP0); let wLP6 : ℝ := (4 * wLP0); let wLP7 : ℝ := (1 / wLP6); (@Classical.byContradiction (wLP5 ≤ wLP7) (fun (hLP8 : (¬wLP5 ≤ wLP7)) => let wLP9 : ℝ := wLP6⁻¹; let wLP10 : ℝ := (1 * wLP9); let vLP11 := @Rules.L true wLP10; let vLP12 := @Rules.L true wLP5; let vLP13 := @Rules.L true (2); let vLP14 := @Rules.L true wLP9; let vLP15 := @Rules.L true wLP6; let wLP16 : ℝ := wLP2⁻¹; let wLP17 : ℝ := (1 * wLP16); let vLP18 := @Rules.L true wLP17; let vLP19 := @Rules.L true wLP16; let vLP20 := @Rules.Scale.K true 8 1; let vLP21 := @Rules.Scale.K true 2 1; let vLP22 := @Rules.Scale.K true 4 1; let vLP23 := @Rules.L true wLP2; let vLP24 := @Rules.L true wLP1; let vLP25 := @Rules.L true wLP0; let wLP26 : ℝ := (10 ^ 10); let vLP27 := @Rules.L true wLP26; let vLP28 := @Rules.Scale.K true 10000000000 1; let vLP29 := @Rules.Scale.K true 9765625 1; let vLP30 := @Rules.Scale.K true 5 1; let vLP31 := @Rules.L true wLP4; let vLP32 := @Asym.realNLe wLP5 wLP7 hLP8; let vLP33 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); have lLP34 := linearBound65085994082540919 wLP26 Rules.one_rule (@Rules.Scale.linear wLP26 (1) false 10000000000 0 vLP33); let vLP35 := @chainSW (0 : ℝ) wLP26 wLP0 lLP34 g.hC; have lLP36 := linearBound2905013424863439817 wLP6 wLP0 vLP35 (@Rules.Scale.linear wLP6 wLP0 false 4 0 (@Rules.Scale.left (4) wLP0 false 4 1 (@Rules.Scale.nat 4))); let vLP37 := @Rules.Scale.linear wLP10 wLP9 false 1 0 (@Rules.Scale.left (1) wLP9 false 1 1 Rules.Scale.one); let vLP38 := @chainSW (0 : ℝ) wLP9 wLP10 (((Transcendence.Arith.Scl.Rules.inv_rules true wLP6).2.1) lLP36) (@RealTerm.eqGe wLP10 wLP9 vLP37); let vLP39 := @Rules.Scale.linear wLP17 wLP16 false 1 0 (@Rules.Scale.left (1) wLP16 false 1 1 Rules.Scale.one); have lLP40 := linearBound13411018079082407452 vLP11 vLP12 vLP13 vLP14 vLP15 vLP18 vLP19 vLP20 vLP21 vLP22 vLP23 vLP24 vLP25 vLP27 vLP28 vLP29 vLP30 vLP31 (@liftLt true wLP10 wLP5 vLP32 vLP38) Rules.one_rule (@Rules.Scale.linear vLP13 (1) false 1 0 Rules.Scale.logTwo) (@Rules.compareEq true wLP10 wLP9 vLP37) ((Transcendence.Arith.Scl.Rules.inv_rules true wLP6).1) (@Rules.compareEq true wLP17 wLP16 vLP39) (@Rules.Scale.Kpower true 8 3 2 (Eq.refl true)) (@Rules.Scale.Kpower true 4 2 2 (Eq.refl true)) ((Transcendence.Arith.Scl.Rules.inv_rules true wLP2).1) (@Rules.Scale.K2 true) ((Transcendence.Arith.Scl.Rules.npowLit true wLP1 (3) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.npowLit true wLP0 (4) (Eq.refl true)).2.2.1) (@Rules.Scale.liftUnit true wLP26 false 10000000000 1 vLP33) (@Rules.Scale.Kproduct true 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.Kpower true 9765625 10 5 (Eq.refl true)) ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) (@liftLe true wLP26 wLP0 g.hC lLP34) (((Transcendence.Arith.Scl.Rules.Scale.lift true wLP6 wLP0 false 4 1 (Transcendence.Arith.Scl.Rules.Scale.left (4) wLP0 false 4 1 (Transcendence.Arith.Scl.Rules.Scale.nat 4)) (Eq.refl true)).1) vLP35) (((Transcendence.Arith.Scl.Rules.mul_rules true wLP4 wLP0).2.2.2.2.2.2.2.2.2.2.1) (@chainWS (0 : ℝ) wLP10 wLP5 (@RealTerm.weaken (0 : ℝ) wLP10 vLP38) vLP32)) (((Transcendence.Arith.Scl.Rules.Scale.lift true wLP4 wLP3 false 8 1 (Transcendence.Arith.Scl.Rules.Scale.left (8) wLP3 false 8 1 (Transcendence.Arith.Scl.Rules.Scale.nat 8)) (Eq.refl true)).1) (@chainSW (0 : ℝ) wLP16 wLP17 (((Transcendence.Arith.Scl.Rules.inv_rules true wLP2).2.1) (((Transcendence.Arith.Scl.Rules.npowLit true wLP1 (3) (Eq.refl true)).2.1) (((Transcendence.Arith.Scl.Rules.npowLit true wLP0 (4) (Eq.refl true)).2.1) vLP35))) (@RealTerm.eqGe wLP17 wLP16 vLP39))); lLP40)))
  rw [rate]
  have := g.K_pos
  linear_combination g.K * (P : ℝ) * (T : ℝ) * h

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma patch_degree {p : ℕ} (P T : ℕ) {F U : WP g.σ g.s (ZMod p)}
    (hF : Deg (wt p) (g.low * g.K * P) F) (hU : Deg (wt p) (g.C * g.K * P) U) :
    Deg (wt p) (g.rate false * g.K * (T * (P : ℝ)))
      (patchPower T (4 * g.scale.rho * T) F (g.base p ^ P * U)) := by
  have := g.C_pos
  have := g.K_pos
  have hextra : 0 ≤ 2 * g.C * g.K * (P : ℝ) := by positivity
  refine (deg_patchPower T _ hextra hF ?_).mono (g.patch_budget P T)
  have : 0 ≤ g.low * g.K * (P : ℝ) := by have := g.low_nn; positivity
  refine (((g.deg_base p).pow P).mul hU).mono ?_
  linear_combination this

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma patch_energy {p : ℕ} (P T : ℕ) {F U : WP g.σ g.s (ZMod p)}
    (hF : Deg (energy p) (g.C * P) F) (hU : Deg (energy p) (g.C * P) U) :
    Deg (energy p) (g.C * (T * (P : ℝ)))
      (patchPower T (4 * g.scale.rho * T) F (g.base p ^ P * U)) := by
  refine (deg_patchPower T _ le_rfl hF ?_).mono (by apply le_of_eq; ring)
  exact (((g.energy_base p).pow P).mul hU).mono (by simp)

variable {ι : Type}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem full_certificate [DecidableEq g.σ] [Fintype ι] (z : ι → g.σ → ℤ)
    (star : ι) (hz : ∀ i, g.label (z i)) (hstar : z star = g.z₀)
    (T : ℕ) (hT : Fintype.card g.σ ≤ T) :
    ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      OAI.NumberTheory.ABC.HasCert (fun i t ↦ (z i t : W p g.s (ZMod p)))
        (fun i a ↦ (g.full T (z i) a).map Int.cast)
        false star
        (g.scale.Cstar * T * (p : ℝ) ^ (g.s - 1))
        (g.scale.rho * T * (p : ℝ) ^ (g.s - 1)) := by
  classical
  let Z := Finset.univ.image z
  have hZ : ∀ x ∈ Z, g.label x := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hz i
  refine (g.agree Z hZ).mono ?_
  rintro p ⟨hp, F, U, hdF, heF, hdU, heU, hFn, hjet⟩
  let P := p ^ (g.s - 1)
  let G := g.base p ^ P * U
  let zw (i : ι) (t : g.σ) := (z i t : W p g.s (ZMod p))
  have hFG (i : ι) : Jet (zw i) ((P : ℝ) / 2) F G :=
    hjet _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hFn' : waeval (zw star) F ≠ 0 := by unfold zw; rw [hstar]; exact hFn
  have hGn : waeval (zw star) G ≠ 0 := by rw [← (hFG star).waeval (by positivity)]; exact hFn'
  refine ⟨hp, g.plan.certificate (E := g.C) g.rho_pos.le g.rho_small hT
    ?_ ?_ (G ^ T) ?_ ?_⟩
  · have h : g.C + 3 ≤ g.scale.Cstar := by
      unfold OAI.NumberTheory.ABC.Scale.Cstar; rw [g.scale_S]
      exact (let wLP0 : ℝ := g.C; let wLP1 : ℝ := (wLP0 + 3); let wLP2 : ℝ := (wLP0 ^ 4); let wLP3 : ℝ := (wLP2 ^ 2); (@Classical.byContradiction (wLP1 ≤ wLP3) (fun (hLP4 : (¬wLP1 ≤ wLP3)) => let vLP5 := @Rules.L true (2); let vLP6 := @Rules.Scale.K true 5 1; let vLP7 := @Rules.L true wLP3; let vLP8 := @Rules.L true wLP2; let vLP9 := @Rules.L true wLP0; let wLP10 : ℝ := (10 ^ 10); let vLP11 := @Rules.L true wLP10; let vLP12 := @Rules.Scale.K true 10000000000 1; let vLP13 := @Rules.Scale.K true 2 1; let vLP14 := @Rules.Scale.K true 9765625 1; let vLP15 := @Rules.L true wLP1; let vLP16 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); let vLP17 := @Rules.Scale.linear wLP10 (1) false 10000000000 0 vLP16; have lLP18 := linearBound65085994082540919 wLP10 Rules.one_rule vLP17; let vLP19 := @Asym.realNLe wLP1 wLP3 hLP4; have lLP20 := linearBound3405365999857680190 wLP0 (@RealTerm.eqLe (3) (3 * (1)) (@Rules.Scale.linear (3) (1) false 3 0 (@Rules.Scale.nat 3))) (@chainWW (10000000000 * (1)) wLP10 wLP0 (@RealTerm.eqGe wLP10 (10000000000 * (1)) vLP17) g.hC) Rules.one_rule; have lLP21 := linearBound8827552726796390487 wLP1 wLP0 (@Rules.add_rule wLP0 (3)) lLP20; have lLP22 := linearBound12986614336237606705 vLP5 vLP6 vLP7 vLP8 vLP9 vLP11 vLP12 vLP13 vLP14 vLP15 ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) Rules.one_rule (@Rules.Scale.linear vLP5 (1) false 1 0 Rules.Scale.logTwo) ((Transcendence.Arith.Scl.Rules.npowLit true wLP2 (2) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.npowLit true wLP0 (4) (Eq.refl true)).2.2.1) (@Rules.Scale.liftUnit true wLP10 false 10000000000 1 vLP16) (@Rules.Scale.Kproduct true 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.K2 true) (@Rules.Scale.Kpower true 9765625 10 5 (Eq.refl true)) (@liftLe true wLP10 wLP0 g.hC lLP18) (@liftLt true wLP3 wLP1 vLP19 (((Transcendence.Arith.Scl.Rules.npowLit true wLP2 (2) (Eq.refl true)).2.1) (((Transcendence.Arith.Scl.Rules.npowLit true wLP0 (4) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) wLP10 wLP0 lLP18 g.hC)))) (@Rules.compareLe true false false 0 1 wLP1 wLP0 (@chainWS (0 : ℝ) wLP3 wLP1 ((Transcendence.Arith.Scl.Rules.powEvenRules wLP2 (2) (Transcendence.Arith.Scl.Rules.powEven 1)).1) vLP19) lLP21); lLP22)))
    rw [mul_assoc g.scale.Cstar]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  · exact (mul_assoc ..).le
  · have hTp : 0 < T := Fintype.card_pos.trans_le hT
    have := hp.out.pos
    have := g.rho_pos
    intro hlow
    have heq : constantCoeff (shift (zw star) (G ^ T)) = 0 :=
      hlow.coeff_eq_zero (by rw [map_zero]; positivity)
    rw [constantCoeff_shift, map_pow] at heq
    exact pow_ne_zero _ hGn heq
  · rw [Nat.cast_mul]
    rintro (_ | _)
    ·
      refine ⟨_, g.patch_degree P T hdF hdU, g.patch_energy P T heF heU, fun i ↦ ?_⟩
      rw [show g.plan.q false = 1 from rfl, map_one, one_pow, one_mul]
      have hc : 0 ≤ 4 * g.scale.rho * T := by have := g.rho_pos; positivity
      refine (jet_patchPower T hc (by positivity) (hFG i)).mono ?_
      exact le_of_eq (by unfold P; ring)
    ·
      refine ⟨U ^ T, (hdU.pow T).mono ?_, (heU.pow T).mono ?_, fun i ↦ Jet.of_eq ?_⟩
      · rw [show g.plan.K true = g.C * g.K from rfl]
        exact le_of_eq (by ring)
      · exact le_of_eq (by ring)
      · rw [mul_comm T, pow_mul, ← mul_pow]
        rfl

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

end
end
