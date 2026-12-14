import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.LinearProofs
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part061NegligibleFieldCost
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part094Span
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part113Denominators

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.Existence
section
open OAI.NumberTheory.Transcendence.Arith.LiftBounds OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack

/-!
# Proof of the encoding lemma

Choosing the degrees and estimating the costs.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open NumberField Real OAI.NumberTheory.Transcendence.PolyAction

lemma mon_count (ℓ n : ℕ) :
    n ^ ℓ ≤ Fintype.card (Mon (Fin ℓ) (ℓ * n)) := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos ℓ)
  rw [Mon.card, Fintype.card_fin, ← Nat.descFactorial_eq_factorial_mul_choose]
  refine (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)).trans ?_
  rw [← mul_pow]
  exact le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_sub_le_descFactorial _ _)

variable {ℓ s : ℕ}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Given a sufficient budget in terms of some generating degree and log bounds. -/
lemma of_params {L : Type} [Field L] [NumberField L] (y : 𝓞 L) (J : ℝ)
    (hJ : 0 ≤ J) (hy : ∀ v : InfinitePlace L, v (y : L) ≤ exp J)
    (hs : 0 < s) (m : ℕ) (U B : ℝ) :
    let d := Module.finrank ℚ L
    let j := Fintype.card (Mon (Fin ℓ) (s - 1))
    let M := s * (s * m) + s
    let R := (64 : ℝ) * j * (M * U)
    d ≤ Fintype.card (Mon (Fin ℓ) m) →
    1 ≤ U →
    d * (64 * rootDiscr L * (d * (m : ℝ))) ≤ exp U →
    (d : ℝ) * j ≤ exp U →
    1024 * (s : ℝ) ^ 2 * M * R ≤ B →
    Encoded s (ℓ + 1) y J B := by
  intro d j M R hd hU hg hc hB
  have hj : 1 ≤ j := Fintype.card_pos
  have hM : 1 ≤ M := by unfold M; omega
  obtain ⟨b, hb, σ, idx, hz⟩ := generators L hd
  have hb' i v := (hb i v).trans hg
  obtain ⟨P, Q, hP, hQ, hne, he⟩ :=
    quotient hs (σ := σ) hz hU hb' hc (M := M) le_rfl (R := R) le_rfl y hJ hy
  have h : M ≤ R ∧ U ≤ R := by exact (
          let w43 := @Rules.L true U;
          let w44 := @Rules.L true ((Nat.cast M : ℝ));
          let w45 := @Rules.L true ((Nat.cast M : ℝ) * U);
          let w46 := @Rules.L true (64 * (Nat.cast j : ℝ));
          let w47 := @Rules.L true (64 * (Nat.cast j : ℝ) * ((Nat.cast M : ℝ) * U));
          let w51 := @Rules.L true ((Nat.cast 1 : ℝ));
          let w60 := @Rules.L true 2;
          let w61 := @Rules.Scale.K true 2 1;
          let w65 := @Rules.L true 1;
          let w66 := @Rules.Scale.K true 64 1;
          let w67 := @Rules.L true ((Nat.cast j : ℝ));
          let w80 := stack w43 (stack w44 (stack w45 (stack w46 (stack w47 (stack w51 (stack w60 (stack w61
              (stack w65 (stack w66 (stack 1 (stack w67 (@Pack.Slots.nil 112))))))))))));
          let w143 := step (start w80);
          let w145 := step (step w143);
          let w147 := step (step w145);
          let w149 := step (step w147);
          let w151 := minusW (step w149);
          let w154 := @Rules.Scale.linear ((Nat.cast 1 : ℝ)) 1 false 1 0 (@Rules.Scale.nat 1);
          let w155 := @Rules.compareEq true ((Nat.cast 1 : ℝ)) 1 w154;
          let w158 := Pack.zeroM (Pack.Env.mk 112 (Pack.up 112 (Pack.up 112 (Pack.up 112 (Pack.up 112 (Pack.up
              112 (Pack.up 112 (Pack.up 112 (Pack.up 112 (Pack.up 112 (Pack.up 112 (Pack.up 112 (Pack.up 112
              1)))))))))))) w80);
          let w159 := step (step w149);
          let w162 := @Rules.one_rule;
          let w166 := @Rules.log_one_rule true;
          let w174 := @Rules.Scale.linear w60 1 false 1 0 @Rules.Scale.logTwo;
          let w183 := @Rules.Scale.Kpower true 64 6 2 rfl;
          let w187 := @Rules.Scale.K2 true;
          let w194 := step (step w159);
          let w197 := @Asym.natLe 1 j hj;
          let w157 := @RealTerm.zero;
          let w199 := @chainSW w157 1 ((Nat.cast 1 : ℝ)) w162 (@RealTerm.eqGe ((Nat.cast 1 : ℝ)) 1 w154);
          let w200 := @liftLe true ((Nat.cast 1 : ℝ)) ((Nat.cast j : ℝ)) w197 w199;
          let w211 := @Rules.mul_rules true ((Nat.cast M : ℝ)) U;
          let w223 := @Asym.natLe 1 M hM;
          let w226 := w211.1 (@chainSW w157 ((Nat.cast 1 : ℝ)) ((Nat.cast M : ℝ)) w199 w223) (@chainSW w157 1 U
              w162 hU);
          let w227 := w211.2.2.2.2.2.2.2.2.2.2.1 w226;
          let w237 := @Rules.Scale.left 64 ((Nat.cast j : ℝ)) false 64 1 (@Rules.Scale.nat 64);
          let w239 := @chainSW w157 ((Nat.cast 1 : ℝ)) ((Nat.cast j : ℝ)) w199 w197;
          let w240 := (@Rules.Scale.lift true (64 * (Nat.cast j : ℝ)) ((Nat.cast j : ℝ)) false 64 1 w237 rfl).1
              w239;
          let w247 := @Rules.mul_rules true (64 * (Nat.cast j : ℝ)) ((Nat.cast M : ℝ) * U);
          let w263 := stack (64 * (Nat.cast j : ℝ)) (stack ((Nat.cast j : ℝ)) (@Pack.Slots.nil 260));
          let w274 := Pack.Env.mk 260 (Pack.up 260 (Pack.up 260 1)) w263;
          let w279 := step (start w263);
          let w291 := w247.1 (endLT (Pack.zeroP w274) (minusW (start w263)) 0 (sumW (mulW 63 (testLT (Pack.zeroM
              w274) (plusW w279) w239)) (testRev (sM 64 (minusW w279)) (plusW (start w263)) (@Rules.Scale.linear
              (64 * (Nat.cast j : ℝ)) ((Nat.cast j : ℝ)) false 64 0 w237))) rfl) w226;
          let w292 := w247.2.2.2.2.2.2.2.2.2.2.1 w291;
          let w333 := stack w43 (stack w44 (stack w45 (stack w46 (stack w47 (stack w51 (stack w60 (stack w61
              (stack w65 (stack w66 (stack 1 (stack w67 (@Pack.Slots.nil 116))))))))))));
          let w391 := Pack.zeroM (Pack.Env.mk 116 (Pack.up 116 (Pack.up 116 (Pack.up 116 (Pack.up 116 (Pack.up
              116 (Pack.up 116 (Pack.up 116 (Pack.up 116 (Pack.up 116 (Pack.up 116 (Pack.up 116 (Pack.up 116
              1)))))))))))) w333);
          let w393 := step (start w333);
          let w395 := step (step w393);
          let w397 := step (step w395);
          let w399 := step (step w397);
          let w404 := step (step w399);
          let w431 := step (step w404);
          And.intro (Classical.byContradiction (fun hB305 => endW (sumW (sumW (sumW (testRev w151 (plusW w147)
              w155) (sumW (mulW 5 (testLT w158 (plusW (step w159)) w162)) (mulW 1 (testRev w158 (plusW (step
              w149)) w166)))) (sumW (mulW 5 (testRev (minusW (step w159)) (plusW (step w147)) w174)) (sumW
              (testRev (sM 6 (minusW w149)) (plusW w159) w183) (mulW 5 (testRev (minusW (step w147)) (plusW
              w149) w187))))) (sumW (sumW (testLE (minusW w147) (plusW w194) w200) (sumW (testLE w151 (plusW
              (start w80)) (@liftLe true 1 U hU w162)) (testRev (aM (minusW w143) (minusW (start w80))) (plusW
              (step w143)) w227))) (sumW (testRev (aM (minusW w194) (minusW w159)) (plusW w145) w240) (sumW
              (testRev (aM (minusW w145) (minusW (step w143))) (plusW (step w145)) w292) (testLT (minusW (step
              w145)) (plusW w143) (@liftLt true (64 * (Nat.cast j : ℝ) * ((Nat.cast M : ℝ) * U)) ((Nat.cast M :
              ℝ)) (@Asym.realNLe ((Nat.cast M : ℝ)) (64 * (Nat.cast j : ℝ) * ((Nat.cast M : ℝ) * U)) hB305)
              w291)))))) rfl)) (Classical.byContradiction (fun hB464 => endW (sumW (sumW (sumW (mulW 1 (testRev
              w391 (plusW (step w399)) w166)) (sumW (mulW 5 (testLT w391 (plusW (step w404)) w162)) (mulW 5
              (testRev (minusW (step w404)) (plusW (step w397)) w174)))) (sumW (mulW 1 (testRev (minusW (step
              w399)) (plusW w397) w155)) (sumW (testRev (sM 6 (minusW w399)) (plusW w404) w183) (mulW 5 (testRev
              (minusW (step w397)) (plusW w399) w187))))) (sumW (sumW (testLE (minusW w397) (plusW w431) w200)
              (sumW (testLE (minusW w397) (plusW w393) (@liftLe true ((Nat.cast 1 : ℝ)) ((Nat.cast M : ℝ)) w223
              w199)) (testRev (aM (minusW w393) (minusW (start w333))) (plusW (step w393)) w227))) (sumW
              (testRev (aM (minusW w431) (minusW w404)) (plusW w395) w240) (sumW (testRev (aM (minusW w395)
              (minusW (step w393))) (plusW (step w395)) w292) (testLT (minusW (step w395)) (plusW (start w333))
              (@liftLt true (64 * (Nat.cast j : ℝ) * ((Nat.cast M : ℝ) * U)) U (@Asym.realNLe U (64 * (Nat.cast
              j : ℝ) * ((Nat.cast M : ℝ) * U)) hB464) w291)))))) rfl)))
  exact encoded_of_quotient hs hM h.1 (fun i v => (hb' i v).trans (by gcongr; exact h.2))
    hP hQ hne he hB

open OAI.NumberTheory.Transcendence.Exponential.RR.K.SpanCost

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Given `3 / ℓ ≤ u`, we can encode in `ℓ + 1` variables. -/
lemma encode (hs : 0 < s) (hℓ : 0 < ℓ) (u : ℝ) (hu : 3 / ℓ ≤ u)
    (k : ℝ) (hk : 100 ≤ k) (hℓk : ℓ ≤ k) (hsk : s ≤ k)
    (hjk : Fintype.card (Mon (Fin ℓ) (s - 1)) ≤ k)
    (L : Type) [Field L] [NumberField L] (y : 𝓞 L) (J : ℝ)
    (hJ : 0 ≤ J) (hy : ∀ v : InfinitePlace L, v (y : L) ≤ exp J) :
    Encoded s (ℓ + 1) y J (k ^ 100 * cost u L) := by
  let d := Module.finrank ℚ L
  let j := Fintype.card (Mon (Fin ℓ) (s - 1))
  have hd : 1 ≤ (d : ℝ) := by exact_mod_cast Module.finrank_pos
  have hj : 1 ≤ j := Fintype.card_pos
  change j ≤ k at hjk
  have he : log (rootDiscr L) = normalizedLogDiscriminant L := by
    simp [normalizedLogDiscriminant, log_rootDiscr]
  have hr := root_one_le L
  have hδ : 0 ≤ normalizedLogDiscriminant L := he ▸ Real.log_nonneg hr

  let X := (d : ℝ) ^ (ℓ : ℝ)⁻¹
  have hX : 1 ≤ X := one_le_rpow hd (by positivity)
  have heq : X ^ ℓ = (d : ℝ) := rpow_inv_natCast_pow (by positivity) hℓ.ne'
  have hcub : X ^ 3 ≤ (d : ℝ) ^ u := by
    unfold X
    rw [← rpow_mul_natCast (by positivity : (0 : ℝ) ≤ d)]
    refine rpow_le_rpow_of_exponent_le hd ?_
    simpa [div_eq_mul_inv, mul_comm] using hu

  let m := ℓ * ⌈X⌉₊
  have hm : 1 ≤ m ∧ m ≤ k ^ 2 * X := by exact (
          let w42 := stack ((Nat.cast ℓ : ℝ) * ↑⌈X⌉₊) (@Pack.Slots.nil 4);
          let w49 := Pack.Env.mk 4 (Pack.up 4 1) w42;
          let w52 := @RealTerm.zero;
          let w56 := @Rules.nat_mul ℓ (⌈X⌉₊);
          let w69 := stack ((Nat.cast 1 : ℝ)) (stack ((Nat.cast (ℓ * ⌈X⌉₊) : ℝ)) (stack 1 (@Pack.Slots.nil
              12)));
          let w81 := step (start w69);
          let w109 := @Rules.mul_rules true ((Nat.cast ℓ : ℝ)) (↑⌈X⌉₊);
          let w119 := @chainWS w52 ((Nat.cast 0 : ℝ)) ((Nat.cast ℓ : ℝ)) (@RealTerm.eqGe ((Nat.cast 0 : ℝ)) w52
              (@Rules.Scale.zeroLinear ((Nat.cast 0 : ℝ)) 1 false 1 (@Rules.Scale.nat 0))) ((@Asym.natLt 0 ℓ
              hℓ).1);
          let w120 := @Rules.one_rule;
          let w122 := @chainSW w52 1 X w120 hX;
          let w123 := @Rules.nat_ceil X;
          let w125 := @chainSW w52 X (↑⌈X⌉₊) w122 w123.1;
          let w126 := w109.1 w119 w125;
          let w186 := @Rules.L true 2;
          let w203 := stack (@Rules.Scale.K true 5 1) (stack (@Rules.Scale.K true 25 1) (stack (@Rules.Scale.K
              true 2 1) (stack (@Rules.Scale.K true 100 1) (stack (@Rules.L true (max X 0)) (stack (@Rules.L
              true ((Nat.cast (ℓ * ⌈X⌉₊) : ℝ))) (stack (@Rules.L true 100) (stack (@Rules.L true (↑⌈X⌉₊)) (stack
              (@Rules.L true ((Nat.cast ℓ : ℝ))) (stack (@Rules.L true ((Nat.cast ℓ : ℝ) * ↑⌈X⌉₊)) (stack
              (@Rules.L true k) (stack (@Rules.L true X) (stack (@Rules.L true (k ^ 2)) (stack (@Rules.L true (k
              ^ 2 * X)) (stack w186 (stack 1 (@Pack.Slots.nil 14992))))))))))))))));
          let w302 := step (start w203);
          let w304 := step (step w302);
          let w307 := step (step w304);
          let w309 := step (step w307);
          let w311 := step (step w309);
          let w313 := step (step w311);
          let w315 := @Rules.max_rules X 0;
          let w325 := step (step w313);
          let w327 := step (step w325);
          let w333 := plusW (step w325);
          let w350 := (@Rules.npowLit true k 2 rfl).2;
          let w357 := @Rules.Scale.nat 100;
          let w372 := minusW (step w325);
          let w398 := plusW (step w311);
          let w405 := stack 100 (stack 1 (@Pack.Slots.nil 404));
          let w416 := Pack.Env.mk 404 (Pack.up 404 (Pack.up 404 1)) w405;
          let w421 := step (start w405);
          let w464 := @Rules.mul_rules true (k ^ 2) X;
          let w467 := w464.1 (w350.1 (@chainSW w52 ((Nat.cast ℓ : ℝ)) k w119 hℓk)) w122;
          let w516 := start (stack (max X 0) (stack (↑⌈X⌉₊) (stack 1 (@Pack.Slots.nil 16))));
          let w525 := step (step w516);
          And.intro (Classical.byContradiction (fun hB130 => endW (sumW (testLE (minusW (start w42)) (Pack.zeroP
              w49) (@chainWW ((Nat.cast ℓ : ℝ) * ↑⌈X⌉₊) ((Nat.cast (ℓ * ⌈X⌉₊) : ℝ)) w52 (@RealTerm.eqGe
              ((Nat.cast (ℓ * ⌈X⌉₊) : ℝ)) ((Nat.cast ℓ : ℝ) * ↑⌈X⌉₊) w56) (endLE (plusW w81) (Pack.zeroM
              (Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w69)) 0 (sumW (testLE (minusW (start
              w69)) (plusW (step w81)) (@RealTerm.eqLe ((Nat.cast 1 : ℝ)) 1 (@Rules.Scale.linear ((Nat.cast 1 :
              ℝ)) 1 false 1 0 (@Rules.Scale.nat 1)))) (testLE (aM (minusW w81) (minusW (step w81))) (plusW
              (start w69)) ((@Asym.natNLe 1 (ℓ * ⌈X⌉₊) hB130).2))) rfl))) (testLT (Pack.zeroM w49) (plusW (start
              w42)) w126)) rfl)) (Classical.byContradiction (fun hB545 => endW (sumW (sumW (sumW (sumW (mulW 127
              (testEq (minusW (step w304)) (plusW w313) (@Rules.compareEq true (max X 0) X (w315.2.2.2
              (@RealTerm.weaken w52 X w122))))) (mulW 721 (testLT (Pack.zeroM (Pack.Env.mk 14992 (Pack.up 14992
              (Pack.up 14992 (Pack.up 14992 (Pack.up 14992 (Pack.up 14992 (Pack.up 14992 (Pack.up 14992 (Pack.up
              14992 (Pack.up 14992 (Pack.up 14992 (Pack.up 14992 (Pack.up 14992 (Pack.up 14992 (Pack.up 14992
              (Pack.up 14992 (Pack.up 14992 1)))))))))))))))) w203)) (plusW w327) w120))) (sumW (mulW 721
              (testRev (minusW w327) w333 (@Rules.Scale.linear w186 1 false 1 0 @Rules.Scale.logTwo))) (mulW 127
              (testEq (minusW w307) (plusW w311) (@Rules.compareEq true ((Nat.cast (ℓ * ⌈X⌉₊) : ℝ)) ((Nat.cast ℓ
              : ℝ) * ↑⌈X⌉₊) w56))))) (sumW (sumW (mulW 127 (testRev (sM 2 (minusW (step w311))) (plusW (step
              w313)) w350.2.1)) (mulW 127 (testRev (minusW w304) (plusW (step w307)) (@Rules.Scale.liftUnit true
              100 false 100 1 w357)))) (sumW (mulW 127 (testRev (aM (sM 2 (minusW (step w302))) (minusW w302))
              (plusW w304) (@Rules.Scale.Kproduct true 100 2 2 25 rfl rfl))) (mulW 255 (testRev w372 (plusW
              (step w302)) (@Rules.Scale.K2 true)))))) (sumW (sumW (sumW (mulW 127 (testRev (sM 2 (minusW (start
              w203))) (plusW w302) (@Rules.Scale.Kpower true 25 2 5 rfl))) (testLE (sM 594 w372) (sP 256 (plusW
              (start w203))) ((@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1))) (sumW (mulW 127 (testLE
              (minusW (step w307)) w398 (@liftLe true 100 k hk (endLT (Pack.zeroP w416) (minusW (start w405)) 0
              (sumW (mulW 99 (testLT (Pack.zeroM w416) (plusW w421) w120)) (testRev (sM 100 (minusW w421))
              (plusW (start w405)) (@Rules.Scale.linear 100 1 false 100 0 w357))) rfl)))) (mulW 127 (testLE
              (minusW (step w309)) w398 (@liftLe true ((Nat.cast ℓ : ℝ)) k hℓk w119))))) (sumW (sumW (mulW 127
              (testEq (minusW w311) (aP (plusW (step w309)) (plusW w309)) (w109.2.2.2.2.2.2.2.2.2.2.1 w126)))
              (mulW 127 (testLT (minusW w325) (plusW w307) (@liftLt true (k ^ 2 * X) ((Nat.cast (ℓ * ⌈X⌉₊) : ℝ))
              (@Asym.realNLe ((Nat.cast (ℓ * ⌈X⌉₊) : ℝ)) (k ^ 2 * X) hB545) w467)))) (sumW (mulW 127 (testRev
              (aM (minusW (step w313)) (minusW w313)) (plusW w325) (w464.2.2.2.2.2.2.2.2.2.2.1 w467))) (mulW 127
              (testLT (minusW w309) (aP (plusW (step w304)) (sP 1 w333)) (@Rules.compareLt true false false 0 1
              (↑⌈X⌉₊) (max X 0) w125 (endLT (plusW (step w516)) (sM 2 (minusW w516)) 0 (sumW (testLT (minusW
              (step w516)) (aP (plusW w516) (plusW w525)) w123.2.1) (testLE (minusW w525) (plusW w516) (@chainWW
              1 X (max X 0) hX w315.1))) rfl)))))))) rfl)))
  let U := k ^ 4 * X * (1 + normalizedLogDiscriminant L)

  apply of_params y J hJ hy hs m U
  · refine le_trans ?_ (mon_count ℓ _)
    exact_mod_cast show (d : ℝ) ≤ (⌈X⌉₊ : ℝ) ^ ℓ by
      rw [← heq]
      exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  · exact (
          let w35 := @Rules.L true (1 + normalizedLogDiscriminant L);
          let w36 := @Rules.L true 1;
          let w40 := stack w35 (stack w36 (stack 1 (@Pack.Slots.nil 1828)));
          let w74 := step (start w40);
          let w83 := @Rules.L true (k ^ 4 * X);
          let w84 := @Rules.L true (k ^ 4 * X * (1 + normalizedLogDiscriminant L));
          let w85 := @Pack.Slots.nil 1892;
          let w89 := stack w35 (stack w83 (stack w84 (stack 1 w85)));
          let w114 := step (start w89);
          let w116 := step (step w114);
          let w127 := @Rules.L true (k ^ 4);
          let w128 := @Rules.L true X;
          let w132 := stack w127 (stack w83 (stack 1 (stack w128 w85)));
          let w146 := step (start w132);
          let w161 := @Rules.L true k;
          let w188 := start (stack w127 (stack w161 (stack 1 (@Pack.Slots.nil 8080))));
          let w190 := step (step w188);
          let w216 := @Rules.L true 100;
          let w218 := stack 1 (@Pack.Slots.nil 2212);
          let w236 := start (stack w216 (stack w161 w218));
          let w238 := step (step w236);
          let w248 := @Rules.Scale.K true 100 1;
          let w252 := start (stack w248 (stack w216 w218));
          let w254 := step (step w252);
          let w270 := @Rules.Scale.K true 25 1;
          let w272 := @Rules.Scale.K true 2 1;
          let w303 := start (stack w270 (stack w272 (stack w248 (stack 1 (@Pack.Slots.nil 2724)))));
          let w305 := step (step w303);
          let w311 := minusW (step w305);
          let w321 := @Rules.L true 2;
          let w324 := @RealTerm.eqGe w321 1 (@Rules.Scale.linear w321 1 false 1 0 @Rules.Scale.logTwo);
          let w340 := @Rules.Scale.K true 5 1;
          let w364 := start (stack w340 (stack w270 (stack 1 (@Pack.Slots.nil 3912))));
          let w366 := step (step w364);
          let w403 := start (stack w340 (stack w321 (stack 1 (@Pack.Slots.nil 5776))));
          let w405 := step (step w403);
          let w454 := @Rules.Scale.nat 100;
          let w469 := stack 100 (stack 1 (@Pack.Slots.nil 404));
          let w481 := Pack.Env.mk 404 (Pack.up 404 (Pack.up 404 1)) w469;
          let w486 := step (start w469);
          let w488 := @Rules.one_rule;
          let w498 := endLT (Pack.zeroP w481) (minusW (start w469)) 0 (sumW (mulW 99 (testLT (Pack.zeroM w481)
              (plusW w486) w488)) (testRev (sM 100 (minusW w486)) (plusW (start w469)) (@Rules.Scale.linear 100
              1 false 100 0 w454))) rfl;
          let w511 := (@Rules.npowLit true k 4 rfl).2;
          let w520 := step (step w146);
          let w479 := @RealTerm.zero;
          let w522 := @Rules.log_one_rule true;
          let w523 := @RealTerm.eqGe w36 w479 w522;
          let w534 := @Rules.mul_rules true (k ^ 4) X;
          let w548 := w534.1 (w511.1 (@chainSW w479 100 k w498 hk)) (@chainSW w479 1 X w488 hX);
          let w560 := @Rules.mul_rules true (k ^ 4 * X) (1 + normalizedLogDiscriminant L);
          let w568 := stack (1 + normalizedLogDiscriminant L) (stack (normalizedLogDiscriminant L) (stack 1
              (@Pack.Slots.nil 12)));
          let w581 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w568;
          let w584 := minusW (start w568);
          let w585 := Pack.zeroM w581;
          let w586 := step (start w568);
          let w588 := plusW (step w586);
          let w600 := sumW (testLE w585 (plusW w586) hδ) (testRev (aM (minusW (step w586)) (minusW w586)) (plusW
              (start w568)) (@Rules.add_rule 1 (normalizedLogDiscriminant L)));
          let w603 := w560.1 w548 (endLT (Pack.zeroP w581) w584 0 (sumW (testLT w585 w588 w488) w600) rfl);
          let w631 := Pack.zeroM (Pack.Env.mk 1828 (Pack.up 1828 (Pack.up 1828 (Pack.up 1828 1))) w40);
          Classical.byContradiction (fun hB648 => endW (sumW (sumW (testLT (sM 16 (minusW (start w40))) (sM 425
              (minusW (step w74))) (endLT (sP 16 (plusW (start w89))) (nM (sP 425 (plusW w116))) 0 (sumW (testLE
              (sM 425 (minusW w116)) (sP 16 (plusW w114)) (endLE (sP 425 (plusW (step w146))) (sM 16 (minusW
              w146)) 0 (sumW (testLE (sM 425 (minusW (step w146))) (sP 16 (plusW (start w132))) (endLE (sP 425
              (plusW w190)) (sM 16 (minusW w188)) 3 (sumW (mulW 3 (testLE (sM 425 (minusW w190)) (sP 64 (plusW
              (step w188))) (endLE (sP 425 (plusW w238)) (sM 64 (minusW (step w236))) 0 (sumW (testLE (sM 425
              (minusW w238)) (sP 64 (plusW w236)) (endLE (sP 425 (plusW w254)) (sM 64 (minusW (step w252))) 0
              (sumW (testLE (sM 425 (minusW w254)) (sP 64 (plusW w252)) (endLE (sP 425 (plusW (step w305))) (sM
              64 (minusW w305)) 0 (sumW (mulW 127 (testLE w311 (plusW (step w303)) (@chainWW 1 w321 w272 w324
              (@RealTerm.eqGe w272 w321 (@Rules.Scale.K2 true))))) (sumW (testLE (sM 297 w311) (sP 64 (plusW
              w303)) (endLE (sP 297 (plusW w366)) (sM 64 (minusW (step w364))) 1 (sumW (mulW 1 (testLE (sM 297
              (minusW w366)) (sP 128 (plusW w364)) (endLE (sP 297 (plusW w405)) (sM 128 (minusW w403)) 1 (sumW
              (mulW 593 (testLE (minusW w405) (plusW (step w403)) w324)) (testLE (sM 594 (minusW (step w403)))
              (sP 256 (plusW w403)) ((@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1))) rfl))) (mulW 127
              (testRev (sM 2 (minusW w364)) (plusW (step w364)) (@Rules.Scale.Kpower true 25 2 5 rfl)))) rfl))
              (mulW 63 (testRev (aM (sM 2 (minusW (step w303))) (minusW w303)) (plusW w305)
              (@Rules.Scale.Kproduct true 100 2 2 25 rfl rfl))))) rfl)) (mulW 63 (testRev (minusW w252) (plusW
              (step w252)) (@Rules.Scale.liftUnit true 100 false 100 1 w454)))) rfl)) (mulW 63 (testLE (minusW
              w236) (plusW (step w236)) (@liftLe true 100 k hk w498)))) rfl))) (mulW 63 (testRev (sM 4 (minusW
              (step w188))) (plusW w188) w511.2.1))) rfl)) (sumW (mulW 15 (testLE (Pack.zeroM (Pack.Env.mk 1892
              (Pack.up 1892 (Pack.up 1892 (Pack.up 1892 (Pack.up 1892 1)))) w132)) (plusW w520) (@chainWW w479
              w36 w128 w523 (@liftLe true 1 X hX w488)))) (mulW 15 (testRev (aM (minusW (start w132)) (minusW
              w520)) (plusW w146) (w534.2.2.2.2.2.2.2.2.2.2.1 w548))))) rfl)) (sumW (mulW 15 (testLT (minusW
              (step w114)) (Pack.zeroP (Pack.Env.mk 1892 (Pack.up 1892 (Pack.up 1892 (Pack.up 1892 (Pack.up 1892
              1)))) w89)) (@chainSW w84 w36 w479 (@liftLt true (k ^ 4 * X * (1 + normalizedLogDiscriminant L)) 1
              (@Asym.realNLe 1 (k ^ 4 * X * (1 + normalizedLogDiscriminant L)) hB648) w603) (@RealTerm.eqLe w36
              w479 w522)))) (mulW 15 (testRev (aM (minusW w114) (minusW (start w89))) (plusW (step w114))
              (w560.2.2.2.2.2.2.2.2.2.2.1 w603))))) rfl)) (mulW 15 (testLE w631 (plusW w74) w523))) (sumW (mulW
              424 (testLT w631 (plusW (step w74)) w488)) (mulW 15 (testLE (minusW w74) (plusW (start w40))
              (@Rules.compareLe true false false 0 0 1 (1 + normalizedLogDiscriminant L) w488 (endLE w588 w584 0
              w600 rfl)))))) rfl))
  · change d * (64 * rootDiscr L * (d * (m : ℝ))) ≤ exp U
    exact (
            let w72 := @Rules.Scale.K false 5 1;
            let w74 := @Rules.Scale.K false 25 1;
            let w76 := @Rules.Scale.K false 100 1;
            let w77 := @Rules.L false X;
            let w88 := @Rules.L false 100;
            let w91 := @Rules.Scale.K false 2 1;
            let w92 := @Rules.L false (k ^ 4);
            let w93 := @Rules.L false (1 + normalizedLogDiscriminant L);
            let w94 := @Rules.L false (k ^ 4 * X);
            let w95 := @Rules.L false (k ^ 4 * X * (1 + normalizedLogDiscriminant L));
            let w105 := @Rules.L false 2;
            let w106 := @Rules.L false k;
            let w107 := @Rules.L false 1;
            let w123 := stack w72 (stack w74 (stack w76 (stack w77 (stack w88 (stack (@Rules.L false
                (normalizedLogDiscriminant L)) (stack w91 (stack w92 (stack w93 (stack w94 (stack w95 (stack
                w105 (stack w106 (stack w107 (stack 1 (@Pack.Slots.nil 528068)))))))))))))));
            let w228 := step (start w123);
            let w230 := step (step w228);
            let w232 := step (step w230);
            let w234 := step (step w232);
            let w236 := step (step w234);
            let w238 := step (step w236);
            let w240 := step (step w238);
            let w244 := @Rules.one_rule;
            let w245 := @liftLe false 1 X hX w244;
            let w249 := Pack.zeroM (Pack.Env.mk 528068 (Pack.up 528068 (Pack.up 528068 (Pack.up 528068 (Pack.up
                528068 (Pack.up 528068 (Pack.up 528068 (Pack.up 528068 (Pack.up 528068 (Pack.up 528068 (Pack.up
                528068 (Pack.up 528068 (Pack.up 528068 (Pack.up 528068 (Pack.up 528068 (Pack.up 528068
                1))))))))))))))) w123);
            let w255 := @Rules.log_one_rule false;
            let w266 := @Rules.log_two_false;
            let w277 := (@Rules.npowLit false k 4 rfl).2;
            let w285 := @Rules.Scale.K2 false;
            let w290 := @Rules.Scale.nat 100;
            let w291 := @Rules.Scale.liftUnit false 100 false 100 1 w290;
            let w304 := @Rules.Scale.Kproduct false 100 2 2 25 rfl rfl;
            let w311 := @Rules.Scale.Kpower false 25 2 5 rfl;
            let w322 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
            let w333 := stack 100 (stack 1 (@Pack.Slots.nil 404));
            let w344 := Pack.Env.mk 404 (Pack.up 404 (Pack.up 404 1)) w333;
            let w349 := step (start w333);
            let w361 := @liftLe false 100 k hk (endLT (Pack.zeroP w344) (minusW (start w333)) 0 (sumW (mulW 99
                (testLT (Pack.zeroM w344) (plusW w349) w244)) (testRev (sM 100 (minusW w349)) (plusW (start
                w333)) (@Rules.Scale.linear 100 1 false 100 0 w290))) rfl);
            let w371 := @Rules.mul_rules false (k ^ 4) X;
            let w248 := @RealTerm.zero;
            let w391 := @chainWS w248 ((Nat.cast 0 : ℝ)) ((Nat.cast ℓ : ℝ)) (@RealTerm.eqGe ((Nat.cast 0 : ℝ))
                w248 (@Rules.Scale.zeroLinear ((Nat.cast 0 : ℝ)) 1 false 1 (@Rules.Scale.nat 0))) ((@Asym.natLt
                0 ℓ hℓ).1);
            let w395 := @chainSW w248 1 X w244 hX;
            let w396 := w371.1 (w277.1 (@chainSW w248 ((Nat.cast ℓ : ℝ)) k w391 hℓk)) w395;
            let w397 := w371.2.2.2.2.2.2.2.2.2.2.1 w396;
            let w405 := @Rules.mul_rules false (k ^ 4 * X) (1 + normalizedLogDiscriminant L);
            let w423 := stack (normalizedLogDiscriminant L) (stack (1 + normalizedLogDiscriminant L) (stack 1
                (@Pack.Slots.nil 12)));
            let w436 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w423;
            let w437 := Pack.zeroP w436;
            let w439 := step (start w423);
            let w441 := Pack.zeroM w436;
            let w443 := plusW (step w439);
            let w445 := plusW (start w423);
            let w454 := testRev (aM (minusW (step w439)) (minusW (start w423))) (plusW w439) (@Rules.add_rule 1
                (normalizedLogDiscriminant L));
            let w455 := sumW (testLE w441 w445 hδ) w454;
            let w457 := endLT w437 (minusW w439) 0 (sumW (testLT w441 w443 w244) w455) rfl;
            let w458 := w405.1 w396 w457;
            let w459 := w405.2.2.2.2.2.2.2.2.2.2.1 w458;
            let w480 := stack (k ^ 4 * X * (1 + normalizedLogDiscriminant L)) (stack (normalizedLogDiscriminant
                L) (@Pack.Slots.nil 20));
            let w489 := Pack.Env.mk 20 (Pack.up 20 (Pack.up 20 1)) w480;
            let w492 := step (start w480);
            let w510 := stack 1 (@Pack.Slots.nil 4);
            let w517 := Pack.zeroM (Pack.Env.mk 4 (Pack.up 4 1) w510);
            let w553 := @Rules.L false ((Nat.cast ℓ : ℝ) * Rules.L false X);
            let w554 := @Rules.L false w77;
            let w555 := @Rules.L false ((Nat.cast ℓ : ℝ));
            let w573 := stack w553 (stack w72 (stack w74 (stack w76 (stack w77 (stack w88 (stack w91 (stack w92
                (stack w93 (stack w94 (stack w95 (stack w105 (stack w106 (stack w107 (stack w554 (stack w555
                (stack 1 (@Pack.Slots.nil 1679308)))))))))))))))));
            let w692 := step (start w573);
            let w694 := step (step w692);
            let w696 := step (step w694);
            let w698 := step (step w696);
            let w700 := step (step w698);
            let w702 := step (step w700);
            let w704 := step (step w702);
            let w706 := step (step w704);
            let w714 := Pack.zeroM (Pack.Env.mk 1679308 (Pack.up 1679308 (Pack.up 1679308 (Pack.up 1679308
                (Pack.up 1679308 (Pack.up 1679308 (Pack.up 1679308 (Pack.up 1679308 (Pack.up 1679308 (Pack.up
                1679308 (Pack.up 1679308 (Pack.up 1679308 (Pack.up 1679308 (Pack.up 1679308 (Pack.up 1679308
                (Pack.up 1679308 (Pack.up 1679308 (Pack.up 1679308 1))))))))))))))))) w573);
            let w715 := plusW (step w706);
            let w760 := plusW (step w702);
            let w764 := @liftLe false ((Nat.cast ℓ : ℝ)) k hℓk w391;
            let w785 := @Rules.compareLe false false false 0 0 1 (1 + normalizedLogDiscriminant L) w244 (endLE
                w443 (minusW w439) 0 w455 rfl);
            let w794 := @Rules.nat_rules ℓ;
            let w796 := (@Rules.weak_mul_rules false ((Nat.cast ℓ : ℝ)) w77).2 (w794.2 w391);
            let w800 := plusW (step w694);
            let w806 := ((((@Rules.mul_rules false ((Nat.cast ℓ : ℝ)) w77).2).2).2).2;
            let w810 := @RealTerm.le ((Nat.cast ℓ : ℝ) * Rules.L false X) w248;
            let w815 := @RealTerm.eqGe w107 w248 w255;
            let w816 := @chainWW w248 w107 w77 w815 w245;
            let w824 := stack w553 (stack 1 (@Pack.Slots.nil 22052));
            let w839 := Pack.Env.mk 22052 (Pack.up 22052 (Pack.up 22052 1)) w824;
            let w846 := step (start w824);
            let w895 := start (stack w553 (stack w95 (stack w105 (stack 1 (@Pack.Slots.nil 59720)))));
            let w897 := step (step w895);
            let w899 := plusW (step w897);
            let w925 := start (stack w105 (stack 1 (@Pack.Slots.nil 680)));
            let w938 := endLT (sP 10 (plusW w925)) (sM 7 (minusW (step w925))) 9 (testLT (sM 100 (minusW w925))
                (sP 70 (plusW (step w925))) w266.2) rfl;
            let w953 := stack 1 (@Pack.Slots.nil 5460);
            let w956 := stack w93 (stack w94 (stack w95 w953));
            let w980 := step (start w956);
            let w982 := step (step w980);
            let w994 := stack w92 (stack w77 (stack w94 w953));
            let w1006 := step (start w994);
            let w1008 := step (step w1006);
            let w1046 := start (stack w92 (stack w106 (stack 1 (@Pack.Slots.nil 23888))));
            let w1048 := step (step w1046);
            let w1063 := stack 1 (@Pack.Slots.nil 6740);
            let w1081 := start (stack w88 (stack w106 w1063));
            let w1083 := step (step w1081);
            let w1096 := start (stack w76 (stack w88 w1063));
            let w1098 := step (step w1096);
            let w1147 := start (stack w74 (stack w76 (stack w91 (stack 1 (@Pack.Slots.nil 21970000)))));
            let w1149 := step (step w1147);
            let w1157 := minusW (step w1149);
            let w1184 := start (stack w105 (stack 1 (stack w91 (@Pack.Slots.nil 1076))));
            let w1188 := step (step w1184);
            let w1236 := start (stack w72 (stack w74 (stack 1 (@Pack.Slots.nil 317544))));
            let w1238 := step (step w1236);
            let w1276 := start (stack w72 (stack w105 (stack 1 (@Pack.Slots.nil 503944))));
            let w1278 := step (step w1276);
            let w1369 := endLT (sP 1173 (plusW w982)) (sM 64 (minusW (step w980))) 0 (sumW (testLT (sM 1173
                (minusW w982)) (sP 64 (plusW w980)) (endLT (sP 1173 (plusW w1008)) (sM 64 (minusW (step w1006)))
                0 (sumW (testLT (sM 1173 (minusW w1008)) (sP 64 (plusW (start w994))) (endLT (sP 1173 (plusW
                w1048)) (sM 64 (minusW w1046)) 3 (sumW (mulW 3 (testLT (sM 1173 (minusW w1048)) (sP 256 (plusW
                (step w1046))) (endLT (sP 1173 (plusW w1083)) (sM 256 (minusW (step w1081))) 0 (sumW (testLT (sM
                1173 (minusW w1083)) (sP 256 (plusW w1081)) (endLT (sP 1173 (plusW w1098)) (sM 256 (minusW (step
                w1096))) 0 (sumW (testLT (sM 1173 (minusW w1098)) (sP 256 (plusW w1096)) (endLT (sP 1173 (plusW
                (step w1149))) (sM 256 (minusW (step w1147))) 2499 (sumW (mulW 12799 (testLT (sM 69 w1157) (sP
                100 (plusW w1149)) (endLT (sP 69 (plusW (step w1184))) (sM 100 (minusW w1188)) 0 (sumW (testLT
                (sM 69 (minusW (step w1184))) (sP 100 (plusW w1184)) w266.1) (mulW 99 (testRev (minusW w1184)
                (plusW w1188) w285))) rfl))) (sumW (mulW 99 (testLT (sM 20493 w1157) (sP 6400 (plusW w1147))
                (endLT (sP 20493 (plusW w1238)) (sM 6400 (minusW (step w1236))) 1 (sumW (mulW 1 (testLT (sM
                20493 (minusW w1238)) (sP 12800 (plusW w1236)) (endLT (sP 20493 (plusW w1278)) (sM 12800 (minusW
                w1276)) 1 (sumW (mulW 593 (testLT (sM 69 (minusW w1278)) (sP 100 (plusW (step w1276))) w266.1))
                (mulW 99 (testLE (sM 594 (minusW (step w1276))) (sP 256 (plusW w1276)) w322))) rfl))) (mulW
                12799 (testRev (sM 2 (minusW w1236)) (plusW (step w1236)) w311))) rfl))) (mulW 639999 (testRev
                (aM (sM 2 (minusW w1149)) (minusW w1147)) (plusW (step w1147)) w304)))) rfl)) (mulW 255 (testRev
                (minusW w1096) (plusW (step w1096)) w291))) rfl)) (mulW 255 (testLE (minusW w1081) (plusW (step
                w1081)) w361))) rfl))) (mulW 255 (testRev (sM 4 (minusW (step w1046))) (plusW w1046) w277.2.1)))
                rfl)) (sumW (mulW 63 (testLE (Pack.zeroM (Pack.Env.mk 5460 (Pack.up 5460 (Pack.up 5460 (Pack.up
                5460 (Pack.up 5460 1)))) w994)) (plusW w1006) w816)) (mulW 63 (testRev (aM (minusW (start w994))
                (minusW w1006)) (plusW (step w1006)) w397)))) rfl)) (sumW (mulW 63 (testLE (Pack.zeroM
                (Pack.Env.mk 5460 (Pack.up 5460 (Pack.up 5460 (Pack.up 5460 (Pack.up 5460 1)))) w956)) (plusW
                (start w956)) (@chainWW w248 w107 w93 w815 w785))) (mulW 63 (testRev (aM (minusW w980) (minusW
                (start w956))) (plusW (step w980)) w459)))) rfl;
            let w1409 := @Rules.Scale.K false 64 1;
            let w1410 := @Rules.L false ((Nat.cast m : ℝ));
            let w1411 := @Rules.L false ((Nat.cast d : ℝ) * (Nat.cast m : ℝ));
            let w1412 := @Rules.L false (64 * rootDiscr L);
            let w1413 := @Rules.L false (64 * rootDiscr L * ((Nat.cast d : ℝ) * (Nat.cast m : ℝ)));
            let w1414 := @Rules.L false ((Nat.cast d : ℝ));
            let w1415 := @Rules.L false ((Nat.cast d : ℝ) * (64 * rootDiscr L * ((Nat.cast d : ℝ) * (Nat.cast m
                : ℝ))));
            let w1416 := @Rules.L false (Real.exp (k ^ 4 * X * (1 + normalizedLogDiscriminant L)));
            let w1420 := @Rules.L false (k ^ 2);
            let w1422 := @Rules.L false (k ^ 2 * X);
            let w1424 := @Rules.L false (X ^ ℓ);
            let w1425 := @Rules.L false (rootDiscr L);
            let w1455 := stack w72 (stack w74 (stack w76 (stack w88 (stack w91 (stack w1409 (stack w1410 (stack
                w92 (stack w1411 (stack w1412 (stack w93 (stack w94 (stack w95 (stack w106 (stack w1413 (stack
                w1414 (stack w1415 (stack (k ^ 4 * X * (1 + normalizedLogDiscriminant L)) (stack w1416 (stack
                w77 (stack w1420 (stack w1422 (stack ((Nat.cast ℓ : ℝ) * Rules.L false X) (stack w1424 (stack
                (normalizedLogDiscriminant L) (stack w1425 (stack w105 (stack w107 (stack 1 (@Pack.Slots.nil
                219895996778496)))))))))))))))))))))))))))));
            let w1645 := step (start w1455);
            let w1647 := step (step w1645);
            let w1649 := step (step w1647);
            let w1651 := step (step w1649);
            let w1653 := step (step w1651);
            let w1655 := step (step w1653);
            let w1657 := step (step w1655);
            let w1659 := step (step w1657);
            let w1661 := step (step w1659);
            let w1665 := step (step w1661);
            let w1667 := step (step w1665);
            let w1676 := step (step w1667);
            let w1678 := step (step w1676);
            let w1680 := step (step w1678);
            let w1682 := plusW (step w1680);
            let w1697 := Pack.zeroM (Pack.Env.mk 219895996778496 (Pack.up 219895996778496 (Pack.up
                219895996778496 (Pack.up 219895996778496 (Pack.up 219895996778496 (Pack.up 219895996778496
                (Pack.up 219895996778496 (Pack.up 219895996778496 (Pack.up 219895996778496 (Pack.up
                219895996778496 (Pack.up 219895996778496 (Pack.up 219895996778496 (Pack.up 219895996778496
                (Pack.up 219895996778496 (Pack.up 219895996778496 (Pack.up 219895996778496 (Pack.up
                219895996778496 (Pack.up 219895996778496 (Pack.up 219895996778496 (Pack.up 219895996778496
                (Pack.up 219895996778496 (Pack.up 219895996778496 (Pack.up 219895996778496 (Pack.up
                219895996778496 (Pack.up 219895996778496 (Pack.up 219895996778496 (Pack.up 219895996778496
                (Pack.up 219895996778496 (Pack.up 219895996778496 (Pack.up 219895996778496
                1))))))))))))))))))))))))))))) w1455);
            let w1705 := minusW (step w1680);
            let w1707 := plusW (step w1678);
            let w1720 := @Rules.compareEq false (X ^ ℓ) ((Nat.cast d : ℝ)) heq;
            let w1728 := (((@Rules.pow_rules false X ℓ).2).2).1;
            let w1736 := @Rules.exp_false (k ^ 4 * X * (1 + normalizedLogDiscriminant L));
            let w1747 := (((@Rules.npowLit false k 2 rfl).2).2).1;
            let w1761 := @Rules.Scale.Kpower false 64 6 2 rfl;
            let w1764 := minusW (step w1647);
            let w1812 := @Rules.Scale.left 64 (rootDiscr L) false 64 1 (@Rules.Scale.nat 64);
            let w1815 := @chainSW w248 1 (rootDiscr L) w244 hr;
            let w1816 := (@Rules.Scale.lift false (64 * rootDiscr L) (rootDiscr L) false 64 1 w1812 rfl).1
                w1815;
            let w1831 := @chainSW w248 ((Nat.cast 1 : ℝ)) ((Nat.cast m : ℝ)) (@chainSW w248 1 ((Nat.cast 1 : ℝ))
                w244 (@RealTerm.eqGe ((Nat.cast 1 : ℝ)) 1 (@Rules.Scale.linear ((Nat.cast 1 : ℝ)) 1 false 1 0
                (@Rules.Scale.nat 1)))) (@Asym.natLe 1 m hm.1);
            let w1832 := @liftLe false ((Nat.cast m : ℝ)) (k ^ 2 * X) hm.2 w1831;
            let w1852 := (((((((((((@Rules.mul_rules false (k ^ 2) X).2).2).2).2).2).2).2).2).2).2).1 (@chainSW
                w248 ((Nat.cast m : ℝ)) (k ^ 2 * X) w1831 hm.2);
            let w1868 := (((((@Rules.mul_rules false ((Nat.cast d : ℝ)) (64 * rootDiscr L * ((Nat.cast d : ℝ) *
                (Nat.cast m : ℝ)))).2).2).2).2).2;
            let w1889 := (((((@Rules.mul_rules false (64 * rootDiscr L) ((Nat.cast d : ℝ) * (Nat.cast m :
                ℝ))).2).2).2).2).2;
            let w1926 := stack (64 * rootDiscr L) (stack (rootDiscr L) (@Pack.Slots.nil 260));
            let w1936 := Pack.Env.mk 260 (Pack.up 260 (Pack.up 260 1)) w1926;
            let w1941 := step (start w1926);
            let w1979 := @RealTerm.scale 67108864 1;
            let w1995 := stack w95 (stack w105 (stack w107 (stack 1 (@Pack.Slots.nil 118600))));
            let w2027 := step (start w1995);
            let w2025 := Pack.Env.mk 118600 (Pack.up 118600 (Pack.up 118600 (Pack.up 118600 (Pack.up 118600
                1)))) w1995;
            let w2041 := step (step w2027);
            let w2060 := @RealTerm.notLe (k ^ 4 * X * (1 + normalizedLogDiscriminant L)) w1979 (@revLe
                (@RealTerm.le (k ^ 4 * X * (1 + normalizedLogDiscriminant L)) w1979) w95 (@RealTerm.add w107
                (@RealTerm.scale 26 w105)) (@Rules.compareLe false false false 0 26 (k ^ 4 * X * (1 +
                normalizedLogDiscriminant L)) 1 w458) (endLT (aP (plusW (step w2027)) (sP 26 (plusW w2027)))
                (minusW (start w1995)) 639 (sumW (sumW (mulW 639 (testLE (minusW (step w2027)) (Pack.zeroP
                w2025) (@RealTerm.eqLe w107 w248 w255))) (mulW 1663 (testLT (sM 10 (minusW w2027)) (sP 7 (plusW
                w2041)) w938))) (sumW (mulW 9 (testLT (sM 1173 (minusW w2041)) (sP 64 (plusW (start w1995)))
                w1369)) (mulW 81 (testLT (Pack.zeroM w2025) (plusW w2041) w244)))) rfl));
            let w2161 := stack w72 (stack w74 (stack w76 (stack w88 (stack w91 (stack w1409 (stack w1410 (stack
                w92 (stack w1411 (stack w1412 (stack w93 (stack w94 (stack w95 (stack w106 (stack w554 (stack
                w555 (stack w553 (stack w1413 (stack w1414 (stack w1415 (stack (k ^ 4 * X * (1 +
                normalizedLogDiscriminant L)) (stack w1416 (stack w77 (stack w1420 (stack w1422 (stack
                ((Nat.cast ℓ : ℝ) * Rules.L false X) (stack w1424 (stack (normalizedLogDiscriminant L) (stack
                w1425 (stack w105 (stack w107 (stack 1 (@Pack.Slots.nil
                28147109278208000))))))))))))))))))))))))))))))));
            let w2370 := step (start w2161);
            let w2372 := step (step w2370);
            let w2374 := step (step w2372);
            let w2376 := step (step w2374);
            let w2378 := step (step w2376);
            let w2380 := step (step w2378);
            let w2382 := step (step w2380);
            let w2384 := step (step w2382);
            let w2386 := step (step w2384);
            let w2388 := step (step w2386);
            let w2390 := plusW (step w2388);
            let w2392 := step (step w2388);
            let w2394 := step (step w2392);
            let w2396 := step (step w2394);
            let w2400 := step (step w2396);
            let w2402 := step (step w2400);
            let w2409 := Pack.zeroM (Pack.Env.mk 28147109278208000 (Pack.up 28147109278208000 (Pack.up
                28147109278208000 (Pack.up 28147109278208000 (Pack.up 28147109278208000 (Pack.up
                28147109278208000 (Pack.up 28147109278208000 (Pack.up 28147109278208000 (Pack.up
                28147109278208000 (Pack.up 28147109278208000 (Pack.up 28147109278208000 (Pack.up
                28147109278208000 (Pack.up 28147109278208000 (Pack.up 28147109278208000 (Pack.up
                28147109278208000 (Pack.up 28147109278208000 (Pack.up 28147109278208000 (Pack.up
                28147109278208000 (Pack.up 28147109278208000 (Pack.up 28147109278208000 (Pack.up
                28147109278208000 (Pack.up 28147109278208000 (Pack.up 28147109278208000 (Pack.up
                28147109278208000 (Pack.up 28147109278208000 (Pack.up 28147109278208000 (Pack.up
                28147109278208000 (Pack.up 28147109278208000 (Pack.up 28147109278208000 (Pack.up
                28147109278208000 (Pack.up 28147109278208000 (Pack.up 28147109278208000 (Pack.up
                28147109278208000 1)))))))))))))))))))))))))))))))) w2161);
            let w2411 := step (step w2402);
            let w2461 := minusW (step w2372);
            let w2512 := plusW (step w2392);
            let w2517 := plusW (step w2386);
            Classical.byContradiction (fun hB2616 =>
            let w1801b2616 := @Asym.realNLe ((Nat.cast d : ℝ) * (64 * rootDiscr L * ((Nat.cast d : ℝ) *
                (Nat.cast m : ℝ)))) (Real.exp (k ^ 4 * X * (1 + normalizedLogDiscriminant L))) hB2616;
            let w1803b2616 := @liftLt false (Real.exp (k ^ 4 * X * (1 + normalizedLogDiscriminant L)))
                ((Nat.cast d : ℝ) * (64 * rootDiscr L * ((Nat.cast d : ℝ) * (Nat.cast m : ℝ)))) w1801b2616
                w1736.1;
            let w1875b2616 := @chainWS w248 (Real.exp (k ^ 4 * X * (1 + normalizedLogDiscriminant L)))
                ((Nat.cast d : ℝ) * (64 * rootDiscr L * ((Nat.cast d : ℝ) * (Nat.cast m : ℝ))))
                (@RealTerm.weaken w248 (Real.exp (k ^ 4 * X * (1 + normalizedLogDiscriminant L))) w1736.1)
                w1801b2616;
            let w1876b2616 := w1868.2.2.2.2.2.1 w1875b2616;
            let w1900b2616 := @RealTerm.notLe (64 * rootDiscr L * ((Nat.cast d : ℝ) * (Nat.cast m : ℝ))) w248
                (@revLe (@RealTerm.le (64 * rootDiscr L * ((Nat.cast d : ℝ) * (Nat.cast m : ℝ))) w248)
                ((Nat.cast d : ℝ) * (64 * rootDiscr L * ((Nat.cast d : ℝ) * (Nat.cast m : ℝ)))) w248 (w1868.1
                ((@Rules.nat_rules d).1)) w1875b2616);
            let w1901b2616 := w1889.2.2.2.2.2.1 w1900b2616;
            let w1957b2616 := (((((((((((@Rules.mul_rules false ((Nat.cast d : ℝ)) ((Nat.cast m :
                ℝ))).2).2).2).2).2).2).2).2).2).2).1 (@RealTerm.notLe ((Nat.cast d : ℝ) * (Nat.cast m : ℝ)) w248
                (@revLe (@RealTerm.le ((Nat.cast d : ℝ) * (Nat.cast m : ℝ)) w248) (64 * rootDiscr L * ((Nat.cast
                d : ℝ) * (Nat.cast m : ℝ))) w248 (w1889.1 (@RealTerm.weaken w248 (64 * rootDiscr L) (endLT
                (Pack.zeroP w1936) (minusW (start w1926)) 0 (sumW (mulW 63 (testLT (Pack.zeroM w1936) (plusW
                w1941) w1815)) (testRev (sM 64 (minusW w1941)) (plusW (start w1926)) (@Rules.Scale.linear (64 *
                rootDiscr L) (rootDiscr L) false 64 0 w1812))) rfl))) w1900b2616));
            @splitGuard (k ^ 4 * X * (1 + normalizedLogDiscriminant L)) (@RealTerm.scale 4
                (normalizedLogDiscriminant L)) (fun hB532 => endW (sumW (sumW (sumW (mulW 1599 (testLE (minusW
                w240) (plusW w230) w245)) (sumW (mulW 27116 (testLT w249 (plusW (step w240)) w244)) (mulW 1599
                (testRev w249 (plusW w240) w255)))) (sumW (sumW (mulW 392 (testLT (sM 69 (minusW (step w240)))
                (sP 100 (plusW w238)) w266.1)) (mulW 1599 (testRev (sM 4 (minusW (step w238))) (plusW w234)
                w277.2.1))) (sumW (mulW 12799 (testRev (minusW w238) (plusW (step w232)) w285)) (mulW 6399
                (testRev (minusW (step w228)) (plusW (step w230)) w291))))) (sumW (sumW (sumW (mulW 6399
                (testRev (aM (sM 2 (minusW (step w232))) (minusW w228)) (plusW (step w228)) w304)) (mulW 6399
                (testRev (sM 2 (minusW (start w123))) (plusW w228) w311))) (sumW (mulW 49 (testLE (sM 594
                (minusW w238)) (sP 256 (plusW (start w123))) w322)) (mulW 6399 (testLE (minusW (step w230))
                (plusW (step w238)) w361)))) (sumW (sumW (mulW 1599 (testRev (aM (minusW w234) (minusW w230))
                (plusW w236) w397)) (mulW 1599 (testRev (aM (minusW w236) (minusW (step w234))) (plusW (step
                w236)) w459))) (sumW (mulW 1599 (testLE (minusW (step w236)) (aP (plusW w232) (sP 2 (plusW
                w238))) (@Rules.compareLe false false false 0 2 (k ^ 4 * X * (1 + normalizedLogDiscriminant L))
                (normalizedLogDiscriminant L) w458 hB532))) (mulW 1599 (testLE (minusW w232) (plusW (step w234))
                (@Rules.compareLe false false false 0 0 (normalizedLogDiscriminant L) (1 +
                normalizedLogDiscriminant L) (endLT (Pack.zeroP w489) (minusW w492) 3 (sumW (testLT (Pack.zeroM
                w489) (plusW (start w480)) w458) (testLE (minusW (start w480)) (sP 4 (plusW w492)) hB532)) rfl)
                (endLE w445 (minusW w439) 0 (sumW w454 (testLE (nM w443) w437 (endLE (minusW (start w510)) w517
                0 (testLT w517 (plusW (start w510)) w244) rfl))) rfl)))))))) rfl) (fun hB2614 =>
            let w2073b2614 := @Rules.compareLe false false false 0 3 (k ^ 4 * X * (1 + normalizedLogDiscriminant
                L)) ((Nat.cast ℓ : ℝ) * Rules.L false X) w458 (endLE (plusW w1661) (sM 8 (minusW (step w1667)))
                409599 (sumW (sumW (sumW (sumW (mulW 24 (testLT (sM 65536 (minusW (step w1655))) (aP (plusW
                w1661) (sP 1048576 w1682)) (((@Rules.log_rules false (k ^ 4 * X * (1 + normalizedLogDiscriminant
                L))).2).1 (w405.2.2.2.2.1 (w371.2.2.2.2.1 ((@Rules.powEvenRules k 4 (@Rules.powEven 2)).1)
                (@RealTerm.weaken w248 X w395)) (@RealTerm.weaken w248 (1 + normalizedLogDiscriminant L)
                w457))))) (sumW (mulW 54973885684223 (testLT w1697 w1682 w244)) (mulW 1638399 (testRev w1697
                (plusW w1680) w255)))) (sumW (sumW (mulW 119295 (testLT (sM 69 w1705) (sP 100 w1707) w266.1))
                (mulW 1638399 (testEq (minusW w1678) (plusW (step w1676)) he))) (sumW (mulW 3276799 (testRev
                (minusW w1659) (plusW w1676) w1720)) (mulW 3276799 (testEq (minusW w1676) (plusW (step w1667))
                w1728))))) (sumW (sumW (mulW 1638399 (testRev (minusW w1661) (plusW (step w1661)) w1736.2))
                (sumW (mulW 1638399 (testEq (minusW (step w1665)) (sP 2 (plusW w1657)) w1747)) (mulW 1638399
                (testRev (sM 4 (minusW w1657)) (plusW w1651) w277.2.1)))) (sumW (sumW (mulW 1638399 (testEq
                (minusW w1649) (sP 6 (plusW (step w1647))) w1761)) (mulW 3276799 (testEq w1764 w1707 w285)))
                (sumW (mulW 3276799 (testRev (minusW (step w1645)) (plusW w1647) w291)) (mulW 3276799 (testRev
                (aM (sM 2 w1764) (minusW w1645)) (plusW (step w1645)) w304)))))) (sumW (sumW (sumW (mulW 3276799
                (testRev (sM 2 (minusW (start w1455))) (plusW w1645) w311)) (sumW (mulW 25599 (testLE (sM 594
                (minusW (step w1678))) (sP 256 (plusW (start w1455))) w322)) (mulW 3276799 (testLE (minusW
                w1647) (plusW w1657) w361)))) (sumW (sumW (mulW 1638399 (testLT (minusW (step w1661)) (plusW
                (step w1659)) w1803b2616)) (mulW 1638399 (testEq (minusW w1653) (aP (plusW w1678) (plusW w1649))
                w1816))) (sumW (mulW 1638399 (testLE (minusW (step w1649)) (plusW w1667) w1832)) (mulW 1638399
                (testEq (minusW w1667) (aP (plusW (step w1665)) (plusW w1665)) w1852))))) (sumW (sumW (sumW
                (mulW 1638399 (testEq (minusW (step w1659)) (aP (plusW w1659) (plusW (step w1657))) w1876b2616))
                (mulW 1638399 (testEq (minusW (step w1657)) (aP (plusW w1653) (plusW (step w1651)))
                w1901b2616))) (sumW (mulW 1638399 (testEq (minusW (step w1651)) (aP (plusW w1659) (plusW (step
                w1649))) w1957b2616)) (mulW 1638399 (testRev (aM (minusW w1651) (minusW w1665)) (plusW w1655)
                w397)))) (sumW (sumW (mulW 1638399 (testRev (aM (minusW w1655) (minusW (step w1653))) (plusW
                (step w1655)) w459)) (mulW 1638399 (testLE (minusW w1680) (plusW (step w1653)) w785))) (sumW
                (mulW 819174 (testLT (sM 67108864 w1705) (plusW w1661) w2060)) (mulW 409599 (testLT (sM 4
                (minusW (step w1676))) (plusW w1661) hB2614))))))) rfl);
            endW (sumW (sumW (sumW (sumW (mulW 1082 (testLT (sM 69 (minusW (step w706))) (sP 100 (plusW w702))
                w266.1)) (mulW 61926 (testLT w714 w715 w244))) (sumW (mulW 6399 (testRev w714 (plusW w704)
                w255)) (mulW 6399 (testRev (sM 4 (minusW (step w702))) (plusW w698) w277.2.1)))) (sumW (sumW
                (mulW 38399 (testRev (minusW w702) (plusW (step w696)) w285)) (mulW 19199 (testRev (minusW w694)
                (plusW w696) w291))) (sumW (mulW 19199 (testRev (aM (sM 2 (minusW (step w696))) (minusW (step
                w692))) (plusW w694) w304)) (sumW (mulW 19199 (testRev (sM 2 (minusW w692)) (plusW (step w692))
                w311)) (mulW 149 (testLE (sM 594 (minusW w702)) (sP 256 (plusW w692)) w322)))))) (sumW (sumW
                (sumW (mulW 19199 (testLE (minusW w696) w760 w361)) (mulW 6399 (testLE (minusW w706) w760
                w764))) (sumW (mulW 6399 (testRev (aM (minusW w698) (minusW (step w694))) (plusW w700) w397))
                (mulW 6399 (testRev (aM (minusW w700) (minusW (step w698))) (plusW (step w700)) w459)))) (sumW
                (sumW (mulW 6399 (testLE (minusW w704) (plusW (step w698)) w785)) (mulW 6399 (testLE (minusW
                (start w573)) (aP (plusW w706) (plusW (step w704))) w796))) (sumW (mulW 4799 (testLT w714 w800
                (@RealTerm.notLe w77 w248 (@revLe (@RealTerm.le w77 w248) ((Nat.cast ℓ : ℝ) * Rules.L false X)
                w248 (w806.2.1 w794.1) (@RealTerm.notLe ((Nat.cast ℓ : ℝ) * Rules.L false X) w248 (@revEq w810
                w553 w248 (@skipGuard w810 (@RealTerm.le w248 ((Nat.cast ℓ : ℝ) * Rules.L false X))
                (@RealTerm.eq w553 w248) ((@Rules.log_rules false ((Nat.cast ℓ : ℝ) * Rules.L false X)).1)
                (w806.1 w794.1 w816)) (endLT (Pack.zeroP w839) (minusW (start w824)) 319 (sumW (testLT (sM 5193
                (minusW w846)) (sP 320 (plusW (start w824))) (endLT (sP 5193 w899) (sM 320 (minusW w895)) 1
                (sumW (mulW 191 (testLT (sM 10 (minusW w897)) (sP 7 w899) w938)) (sumW (mulW 9 (testLT (sM 1173
                (minusW (step w897))) (sP 64 (plusW (step w895))) w1369)) (mulW 639 (testLE (minusW (step w895))
                (aP (plusW w895) (sP 3 (plusW w897))) w2073b2614)))) rfl)) (mulW 5192 (testLT (Pack.zeroM w839)
                (plusW w846) w244))) rfl))))))) (sumW (mulW 6399 (testLT (minusW (step w700)) (aP (plusW (start
                w573)) (sP 3 (plusW w702))) (@Rules.compareLt false false false 0 3 (k ^ 4 * X * (1 +
                normalizedLogDiscriminant L)) ((Nat.cast ℓ : ℝ) * Rules.L false X) w458 (endLT w2390 (sM 8
                (minusW w2396)) 52427999 (sumW (sumW (sumW (sumW (sumW (mulW 1638449 (testLE (sM 594 (minusW
                w2402)) (sP 256 (plusW (start w2161))) w322)) (mulW 7036763341826229 (testLT w2409 (plusW w2411)
                w244))) (sumW (mulW 209715199 (testRev w2409 (plusW (step w2402)) w255)) (mulW 4947350 (testLT
                (sM 100 (minusW w2402)) (sP 70 (plusW w2411)) w266.2)))) (sumW (sumW (mulW 209711999 (testEq
                (minusW (step w2400)) (plusW w2400) he)) (mulW 419423999 (testRev (minusW (step w2386)) (plusW
                (step w2396)) w1720))) (sumW (mulW 419423999 (testEq (minusW (step w2396)) (plusW w2396) w1728))
                (mulW 209711999 (testRev (minusW (step w2388)) (plusW w2392) w1736.2))))) (sumW (sumW (sumW
                (mulW 209711999 (testEq (minusW w2394) (sP 2 (plusW w2382)) w1747)) (mulW 209715199 (testRev (sM
                4 (minusW w2382)) (plusW w2376) w277.2.1))) (sumW (mulW 209711999 (testEq (minusW w2374) (sP 6
                (plusW (step w2372))) w1761)) (mulW 838828799 (testEq w2461 (plusW w2402) w285)))) (sumW (sumW
                (mulW 209721599 (testRev (minusW (step w2370)) (plusW w2372) w291)) (mulW 209721599 (testRev (aM
                (sM 2 w2461) (minusW w2370)) (plusW (step w2370)) w304))) (sumW (mulW 209721599 (testRev (sM 2
                (minusW (start w2161))) (plusW w2370) w311)) (mulW 209721599 (testLE (minusW w2372) (plusW
                w2382) w361)))))) (sumW (sumW (sumW (sumW (mulW 209711999 (testLT (minusW w2392) (plusW w2388)
                w1803b2616)) (mulW 209711999 (testEq (minusW w2378) (aP (plusW (step w2400)) (plusW w2374))
                w1816))) (sumW (mulW 209715199 (testLE (minusW w2384) (plusW w2382) w764)) (mulW 209711999
                (testLE (minusW (step w2374)) (plusW (step w2394)) w1832)))) (sumW (sumW (mulW 209711999 (testEq
                (minusW (step w2394)) (aP (plusW w2394) w2512) w1852)) (mulW 209711999 (testEq (minusW w2388)
                (aP w2517 (plusW w2386)) w1876b2616))) (sumW (mulW 209711999 (testEq (minusW w2386) (aP (plusW
                w2378) (plusW (step w2376))) w1901b2616)) (mulW 3199 (testLT (sM 65536 (minusW (step w2382)))
                (aP w2512 (sP 1048576 (plusW w2411))) (((@Rules.log_rules false w77).2).1 w816)))))) (sumW (sumW
                (sumW (mulW 209711999 (testEq (minusW (step w2376)) (aP w2517 (plusW (step w2374))) w1957b2616))
                (mulW 209715199 (testRev (aM (minusW w2376) (minusW (step w2392))) (plusW w2380) w397))) (sumW
                (mulW 209715199 (testRev (aM (minusW w2380) (minusW (step w2378))) (plusW (step w2380)) w459))
                (mulW 209715199 (testLE (minusW (step w2402)) (plusW (step w2378)) w785)))) (sumW (sumW (mulW
                104855999 (testLT (sM 67108864 (minusW w2411)) w2390 w2060)) (mulW 209715199 (testLE (minusW
                (step w2384)) (aP (plusW w2384) (plusW (step w2382))) w796))) (sumW (mulW 52427999 (testLT (sM 4
                (minusW w2400)) w2390 hB2614)) (mulW 209715199 (testLE (minusW (step w2380)) (aP (plusW (step
                w2384)) (sP 3 (plusW w2402))) w2073b2614))))))) rfl)))) (mulW 1599 (testLT (sM 4 (minusW (step
                w704))) (aP w800 (sP 8 w715)) ((@Rules.weak_growth false w77).1 w816)))))))) rfl)))
  · change (d : ℝ) * j ≤ exp U
    exact (
            let w56 := @Rules.L false (1 + normalizedLogDiscriminant L);
            let w57 := @Rules.L false (k ^ 4 * X);
            let w58 := @Rules.L false (k ^ 4 * X * (1 + normalizedLogDiscriminant L));
            let w59 := @Rules.L false X;
            let w60 := @Rules.L false w59;
            let w63 := @Rules.L false ((Nat.cast ℓ : ℝ));
            let w65 := @Rules.L false ((Nat.cast ℓ : ℝ) * Rules.L false X);
            let w67 := @Rules.Scale.K false 5 1;
            let w69 := @Rules.Scale.K false 25 1;
            let w71 := @Rules.Scale.K false 2 1;
            let w73 := @Rules.Scale.K false 100 1;
            let w84 := @Rules.L false 100;
            let w94 := @Rules.L false 2;
            let w95 := @Rules.L false k;
            let w96 := @Rules.L false (k ^ 4);
            let w97 := @Rules.L false 1;
            let w115 := stack w56 (stack w57 (stack w58 (stack w60 (stack w63 (stack w65 (stack w59 (stack w67
                (stack w69 (stack w71 (stack w73 (stack w84 (stack w94 (stack w95 (stack w96 (stack w97 (stack 1
                (@Pack.Slots.nil 1714636)))))))))))))))));
            let w242 := step (start w115);
            let w244 := step (step w242);
            let w247 := step (step w244);
            let w249 := step (step w247);
            let w251 := step (step w249);
            let w253 := step (step w251);
            let w255 := step (step w253);
            let w258 := @RealTerm.zero;
            let w266 := @chainWS w258 ((Nat.cast 0 : ℝ)) ((Nat.cast ℓ : ℝ)) (@RealTerm.eqGe ((Nat.cast 0 : ℝ))
                w258 (@Rules.Scale.zeroLinear ((Nat.cast 0 : ℝ)) 1 false 1 (@Rules.Scale.nat 0))) ((@Asym.natLt
                0 ℓ hℓ).1);
            let w267 := @liftLe false ((Nat.cast ℓ : ℝ)) k hℓk w266;
            let w270 := Pack.zeroM (Pack.Env.mk 1714636 (Pack.up 1714636 (Pack.up 1714636 (Pack.up 1714636
                (Pack.up 1714636 (Pack.up 1714636 (Pack.up 1714636 (Pack.up 1714636 (Pack.up 1714636 (Pack.up
                1714636 (Pack.up 1714636 (Pack.up 1714636 (Pack.up 1714636 (Pack.up 1714636 (Pack.up 1714636
                (Pack.up 1714636 (Pack.up 1714636 (Pack.up 1714636 1))))))))))))))))) w115);
            let w272 := step (step w255);
            let w274 := plusW (step w272);
            let w275 := @Rules.one_rule;
            let w280 := @Rules.log_one_rule false;
            let w287 := plusW (step w253);
            let w289 := @Rules.log_two_false;
            let w302 := (@Rules.npowLit false k 4 rfl).2;
            let w309 := @Rules.Scale.nat 100;
            let w310 := @Rules.Scale.liftUnit false 100 false 100 1 w309;
            let w321 := @Rules.Scale.Kproduct false 100 2 2 25 rfl rfl;
            let w324 := minusW (step w253);
            let w326 := @Rules.Scale.K2 false;
            let w333 := @Rules.Scale.Kpower false 25 2 5 rfl;
            let w347 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
            let w357 := stack 100 (stack 1 (@Pack.Slots.nil 404));
            let w368 := Pack.Env.mk 404 (Pack.up 404 (Pack.up 404 1)) w357;
            let w373 := step (start w357);
            let w385 := @liftLe false 100 k hk (endLT (Pack.zeroP w368) (minusW (start w357)) 0 (sumW (mulW 99
                (testLT (Pack.zeroM w368) (plusW w373) w275)) (testRev (sM 100 (minusW w373)) (plusW (start
                w357)) (@Rules.Scale.linear 100 1 false 100 0 w309))) rfl);
            let w394 := @Rules.mul_rules false (k ^ 4) X;
            let w412 := @chainSW w258 ((Nat.cast 1 : ℝ)) ((Nat.cast j : ℝ)) (@chainSW w258 1 ((Nat.cast 1 : ℝ))
                w275 (@RealTerm.eqGe ((Nat.cast 1 : ℝ)) 1 (@Rules.Scale.linear ((Nat.cast 1 : ℝ)) 1 false 1 0
                (@Rules.Scale.nat 1)))) (@Asym.natLe 1 j hj);
            let w417 := @chainSW w258 1 X w275 hX;
            let w418 := w394.1 (w302.1 (@chainSW w258 ((Nat.cast j : ℝ)) k w412 hjk)) w417;
            let w419 := w394.2.2.2.2.2.2.2.2.2.2.1 w418;
            let w427 := @Rules.mul_rules false (k ^ 4 * X) (1 + normalizedLogDiscriminant L);
            let w445 := stack (1 + normalizedLogDiscriminant L) (stack (normalizedLogDiscriminant L) (stack 1
                (@Pack.Slots.nil 12)));
            let w458 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w445;
            let w461 := minusW (start w445);
            let w462 := Pack.zeroM w458;
            let w463 := step (start w445);
            let w465 := plusW (step w463);
            let w477 := sumW (testLE w462 (plusW w463) hδ) (testRev (aM (minusW (step w463)) (minusW w463))
                (plusW (start w445)) (@Rules.add_rule 1 (normalizedLogDiscriminant L)));
            let w479 := endLT (Pack.zeroP w458) w461 0 (sumW (testLT w462 w465 w275) w477) rfl;
            let w480 := w427.1 w418 w479;
            let w481 := w427.2.2.2.2.2.2.2.2.2.2.1 w480;
            let w489 := @Rules.compareLe false false false 0 0 1 (1 + normalizedLogDiscriminant L) w275 (endLE
                w465 w461 0 w477 rfl);
            let w498 := @Rules.nat_rules ℓ;
            let w500 := (@Rules.weak_mul_rules false ((Nat.cast ℓ : ℝ)) w59).2 (w498.2 w266);
            let w504 := plusW (step w247);
            let w536 := @Rules.L false ((Nat.cast j : ℝ));
            let w537 := @Rules.L false ((Nat.cast d : ℝ));
            let w538 := @Rules.L false ((Nat.cast d : ℝ) * (Nat.cast j : ℝ));
            let w539 := @Rules.L false (Real.exp (k ^ 4 * X * (1 + normalizedLogDiscriminant L)));
            let w541 := @Rules.L false (X ^ ℓ);
            let w563 := stack w56 (stack w57 (stack w58 (stack w59 (stack w536 (stack w537 (stack w538 (stack (k
                ^ 4 * X * (1 + normalizedLogDiscriminant L)) (stack w539 (stack ((Nat.cast ℓ : ℝ) * Rules.L
                false X) (stack w541 (stack w67 (stack w69 (stack w71 (stack w73 (stack w84 (stack w94 (stack
                w95 (stack w96 (stack w97 (stack 1 (@Pack.Slots.nil 5629793052)))))))))))))))))))));
            let w700 := Pack.Env.mk 5629793052 (Pack.up 5629793052 (Pack.up 5629793052 (Pack.up 5629793052
                (Pack.up 5629793052 (Pack.up 5629793052 (Pack.up 5629793052 (Pack.up 5629793052 (Pack.up
                5629793052 (Pack.up 5629793052 (Pack.up 5629793052 (Pack.up 5629793052 (Pack.up 5629793052
                (Pack.up 5629793052 (Pack.up 5629793052 (Pack.up 5629793052 (Pack.up 5629793052 (Pack.up
                5629793052 (Pack.up 5629793052 (Pack.up 5629793052 (Pack.up 5629793052 (Pack.up 5629793052
                1))))))))))))))))))))) w563;
            let w703 := step (start w563);
            let w705 := step (step w703);
            let w707 := step (step w705);
            let w709 := step (step w707);
            let w711 := step (step w709);
            let w714 := step (step w711);
            let w716 := step (step w714);
            let w718 := step (step w716);
            let w720 := minusW (step w718);
            let w726 := Pack.zeroM w700;
            let w727 := step (step w718);
            let w729 := step (step w727);
            let w731 := plusW (step w729);
            let w747 := @Rules.compareEq false (X ^ ℓ) ((Nat.cast d : ℝ)) heq;
            let w758 := (((@Rules.pow_rules false X ℓ).2).2).1;
            let w763 := @Rules.exp_false (k ^ 4 * X * (1 + normalizedLogDiscriminant L));
            let w803 := @liftLe false 1 X hX w275;
            let w818 := @liftLe false ((Nat.cast j : ℝ)) k hjk w412;
            let w859 := ((@Rules.log_rules false (k ^ 4 * X * (1 + normalizedLogDiscriminant L))).2).1
                (w427.2.2.2.2.1 (w394.2.2.2.2.1 ((@Rules.powEvenRules k 4 (@Rules.powEven 2)).1)
                (@RealTerm.weaken w258 X w417)) (@RealTerm.weaken w258 (1 + normalizedLogDiscriminant L) w479));
            let w934 := stack w56 (stack w57 (stack w58 (stack w60 (stack w63 (stack w65 (stack w59 (stack w536
                (stack w537 (stack w538 (stack (k ^ 4 * X * (1 + normalizedLogDiscriminant L)) (stack w539
                (stack ((Nat.cast ℓ : ℝ) * Rules.L false X) (stack w541 (stack w94 (stack w95 (stack w96 (stack
                w97 (stack 1 (@Pack.Slots.nil 659707206041600)))))))))))))))))));
            let w1061 := step (start w934);
            let w1063 := step (step w1061);
            let w1065 := step (step w1063);
            let w1067 := step (step w1065);
            let w1069 := step (step w1067);
            let w1071 := plusW (step w1069);
            let w1073 := step (step w1069);
            let w1081 := Pack.zeroM (Pack.Env.mk 659707206041600 (Pack.up 659707206041600 (Pack.up
                659707206041600 (Pack.up 659707206041600 (Pack.up 659707206041600 (Pack.up 659707206041600
                (Pack.up 659707206041600 (Pack.up 659707206041600 (Pack.up 659707206041600 (Pack.up
                659707206041600 (Pack.up 659707206041600 (Pack.up 659707206041600 (Pack.up 659707206041600
                (Pack.up 659707206041600 (Pack.up 659707206041600 (Pack.up 659707206041600 (Pack.up
                659707206041600 (Pack.up 659707206041600 (Pack.up 659707206041600 (Pack.up 659707206041600
                1))))))))))))))))))) w934);
            let w1082 := step (step w1073);
            let w1084 := step (step w1082);
            let w1086 := step (step w1084);
            let w1088 := plusW (step w1086);
            let w1144 := plusW (step w1065);
            let w1149 := @RealTerm.eqGe w97 w258 w280;
            let w1150 := @chainWW w258 w97 w59 w1149 w803;
            let w1173 := @RealTerm.scale 67108864 1;
            let w1190 := stack w58 (stack w94 (stack w97 (stack 1 (@Pack.Slots.nil 118600))));
            let w1230 := step (start w1190);
            let w1228 := Pack.Env.mk 118600 (Pack.up 118600 (Pack.up 118600 (Pack.up 118600 (Pack.up 118600
                1)))) w1190;
            let w1246 := step (step w1230);
            let w1265 := start (stack w94 (stack 1 (@Pack.Slots.nil 680)));
            let w1292 := stack 1 (@Pack.Slots.nil 5460);
            let w1295 := stack w56 (stack w57 (stack w58 w1292));
            let w1320 := step (start w1295);
            let w1322 := step (step w1320);
            let w1334 := stack w57 (stack w59 (stack w96 w1292));
            let w1347 := step (start w1334);
            let w1349 := step (step w1347);
            let w1386 := start (stack w95 (stack w96 (stack 1 (@Pack.Slots.nil 23888))));
            let w1388 := step (step w1386);
            let w1403 := stack 1 (@Pack.Slots.nil 6740);
            let w1421 := start (stack w84 (stack w95 w1403));
            let w1423 := step (step w1421);
            let w1436 := start (stack w73 (stack w84 w1403));
            let w1438 := step (step w1436);
            let w1489 := start (stack w69 (stack w71 (stack w73 (stack 1 (@Pack.Slots.nil 21970000)))));
            let w1491 := step (step w1489);
            let w1499 := minusW (step w1491);
            let w1526 := start (stack w71 (stack w94 (stack 1 (@Pack.Slots.nil 1076))));
            let w1528 := step (step w1526);
            let w1578 := start (stack w67 (stack w69 (stack 1 (@Pack.Slots.nil 317544))));
            let w1580 := step (step w1578);
            let w1618 := start (stack w67 (stack w94 (stack 1 (@Pack.Slots.nil 503944))));
            let w1620 := step (step w1618);
            let w1781 := stack w56 (stack w57 (stack w58 (stack w59 (stack w536 (stack w537 (stack w538 (stack
                (k ^ 4 * X * (1 + normalizedLogDiscriminant L)) (stack w539 (stack ((Nat.cast ℓ : ℝ) * Rules.L
                false X) (stack w541 (stack w67 (stack w69 (stack w71 (stack w73 (stack w84 (stack w94 (stack
                w95 (stack w96 (stack w97 (stack 1 (@Pack.Slots.nil 2781336348)))))))))))))))))))));
            let w1916 := step (start w1781);
            let w1918 := step (step w1916);
            let w1920 := step (step w1918);
            let w1922 := step (step w1920);
            let w1926 := step (step w1922);
            let w1930 := step (step w1926);
            let w1932 := step (step w1930);
            let w1934 := step (step w1932);
            let w1936 := minusW (step w1934);
            let w1942 := Pack.zeroM (Pack.Env.mk 2781336348 (Pack.up 2781336348 (Pack.up 2781336348 (Pack.up
                2781336348 (Pack.up 2781336348 (Pack.up 2781336348 (Pack.up 2781336348 (Pack.up 2781336348
                (Pack.up 2781336348 (Pack.up 2781336348 (Pack.up 2781336348 (Pack.up 2781336348 (Pack.up
                2781336348 (Pack.up 2781336348 (Pack.up 2781336348 (Pack.up 2781336348 (Pack.up 2781336348
                (Pack.up 2781336348 (Pack.up 2781336348 (Pack.up 2781336348 (Pack.up 2781336348 (Pack.up
                2781336348 1))))))))))))))))))))) w1781);
            let w1943 := step (step w1934);
            let w1945 := step (step w1943);
            let w1947 := plusW (step w1945);
            Classical.byContradiction (fun hB2087 =>
            let w809b2087 := @Asym.realNLe ((Nat.cast d : ℝ) * (Nat.cast j : ℝ)) (Real.exp (k ^ 4 * X * (1 +
                normalizedLogDiscriminant L))) hB2087;
            let w811b2087 := @liftLt false (Real.exp (k ^ 4 * X * (1 + normalizedLogDiscriminant L))) ((Nat.cast
                d : ℝ) * (Nat.cast j : ℝ)) w809b2087 w763.1;
            let w839b2087 := (((((((((((@Rules.mul_rules false ((Nat.cast d : ℝ)) ((Nat.cast j :
                ℝ))).2).2).2).2).2).2).2).2).2).2).1 (@chainWS w258 (Real.exp (k ^ 4 * X * (1 +
                normalizedLogDiscriminant L))) ((Nat.cast d : ℝ) * (Nat.cast j : ℝ)) (@RealTerm.weaken w258
                (Real.exp (k ^ 4 * X * (1 + normalizedLogDiscriminant L))) w763.1) w809b2087);
            let w886b2087 := @RealTerm.notLe w59 w258 (@revLe (@RealTerm.le w59 w258) ((Nat.cast ℓ : ℝ) *
                Rules.L false X) w258 (((((((@Rules.mul_rules false ((Nat.cast ℓ : ℝ)) w59).2).2).2).2).2).1
                w498.1) (endLT (Pack.zeroP w700) (minusW w711) 255 (sumW (sumW (sumW (sumW (mulW 524285 (testLE
                (sM 594 w720) (sP 256 (plusW w714)) w347)) (mulW 39058282 (testLT w726 w731 w275))) (sumW (mulW
                33554431 (testRev w726 (plusW w729) w280)) (sumW (mulW 4456430 (testLT (sM 69 (minusW (step
                w729))) (sP 100 (plusW (step w718))) w289.1)) (mulW 255 (testRev (minusW w707) (plusW (step
                w711)) w747))))) (sumW (sumW (mulW 255 (testEq (minusW (step w711)) (plusW w711) w758)) (mulW
                255 (testRev (minusW w709) (plusW (step w709)) w763.2))) (sumW (mulW 16777215 (testRev (sM 4
                (minusW w727)) (plusW (step w727)) w302.2.1)) (sumW (mulW 67108607 (testRev (minusW (step w716))
                (plusW w718) w310)) (mulW 67108607 (testRev (aM (sM 2 (minusW w716)) (minusW (step w714)))
                (plusW (step w716)) w321)))))) (sumW (sumW (sumW (mulW 134217215 (testRev w720 (plusW w716)
                w326)) (mulW 67108607 (testRev (sM 2 (minusW w714)) (plusW (step w714)) w333))) (sumW (mulW
                67108607 (testLE (minusW w718) (plusW w727) w385)) (sumW (mulW 16777215 (testLE (minusW w729)
                (plusW w705) w803)) (mulW 255 (testLT (minusW (step w709)) (plusW (step w707)) w811b2087)))))
                (sumW (sumW (mulW 255 (testLE (minusW (step w705)) (plusW w727) w818)) (sumW (mulW 255 (testEq
                (minusW (step w707)) (aP (plusW w707) (plusW (step w705))) w839b2087)) (mulW 255 (testLT (sM
                65536 (minusW (step w703))) (aP (plusW w709) (sP 1048576 w731)) w859)))) (sumW (mulW 16777215
                (testRev (aM (minusW (step w727)) (minusW w705)) (plusW w703) w419)) (sumW (mulW 16777215
                (testRev (aM (minusW w703) (minusW (start w563))) (plusW (step w703)) w481)) (mulW 16777215
                (testLE (minusW w729) (plusW (start w563)) w489))))))) rfl));
            endW (sumW (sumW (sumW (sumW (mulW 6399 (testLE (minusW (step w244)) (plusW w255) w267)) (mulW 70758
                (testLT w270 w274 w275))) (sumW (mulW 6399 (testRev w270 (plusW w272) w280)) (mulW 1210 (testLT
                (sM 69 (minusW (step w272))) (sP 100 w287) w289.1)))) (sumW (sumW (mulW 6399 (testRev (sM 4
                (minusW w255)) (plusW (step w255)) w302.2.1)) (mulW 19199 (testRev (minusW (step w251)) (plusW
                w253) w310))) (sumW (mulW 19199 (testRev (aM (sM 2 (minusW w251)) (minusW (step w249))) (plusW
                (step w251)) w321)) (sumW (mulW 38399 (testRev w324 (plusW w251) w326)) (mulW 19199 (testRev (sM
                2 (minusW w249)) (plusW (step w249)) w333)))))) (sumW (sumW (sumW (mulW 149 (testLE (sM 594
                w324) (sP 256 (plusW w249)) w347)) (mulW 19199 (testLE (minusW w253) (plusW w255) w385))) (sumW
                (mulW 6399 (testRev (aM (minusW (step w255)) (minusW (step w247))) (plusW w242) w419)) (mulW
                6399 (testRev (aM (minusW w242) (minusW (start w115))) (plusW (step w242)) w481)))) (sumW (sumW
                (mulW 6399 (testLE (minusW w272) (plusW (start w115)) w489)) (mulW 6399 (testLE (minusW w247)
                (aP (plusW (step w244)) (plusW w244)) w500))) (sumW (mulW 4799 (testLT w270 w504 w886b2087))
                (sumW (mulW 6399 (testLT (minusW (step w242)) (aP (plusW w247) (sP 1 w287)) (@Rules.compareLt
                false false false 0 1 (k ^ 4 * X * (1 + normalizedLogDiscriminant L)) ((Nat.cast ℓ : ℝ) *
                Rules.L false X) w480 (endLT w1071 (sM 2 (minusW (step w1073))) 2457599 (sumW (sumW (sumW (sumW
                (mulW 4915199 (testLT (minusW w1073) (plusW w1069) w811b2087)) (mulW 164926716805119 (testLT
                w1081 w1088 w275))) (sumW (mulW 1638399 (testRev w1081 (plusW w1086) w280)) (mulW 16383 (testLT
                (sM 100 (minusW (step w1082))) (sP 70 w1088) w289.2)))) (sumW (sumW (mulW 4915199 (testRev
                (minusW (step w1067)) (plusW w1082) w747)) (mulW 4915199 (testEq (minusW w1082) (plusW (step
                w1073)) w758))) (sumW (mulW 4915199 (testRev (minusW (step w1069)) (plusW w1073) w763.2)) (sumW
                (mulW 1638399 (testRev (sM 4 (minusW w1084)) (plusW (step w1084)) w302.2.1)) (mulW 4915199
                (testLE (minusW w1067) (plusW w1084) w818)))))) (sumW (sumW (sumW (mulW 1638399 (testLE (minusW
                (step w1063)) (plusW w1084) w267)) (mulW 4915199 (testEq (minusW w1069) (aP (plusW (step w1067))
                (plusW w1067)) w839b2087))) (sumW (mulW 24 (testLT (sM 65536 (minusW w1063)) (aP w1144 (sP
                1048576 w1088)) (((@Rules.log_rules false w59).2).1 w1150))) (sumW (mulW 1638399 (testRev (aM
                (minusW (step w1084)) (minusW (step w1065))) (plusW w1061) w419)) (mulW 1638399 (testRev (aM
                (minusW w1061) (minusW (start w934))) (plusW (step w1061)) w481))))) (sumW (sumW (mulW 1638399
                (testLE (minusW w1086) (plusW (start w934)) w489)) (mulW 2457599 (testLT (sM 67108864 (minusW
                (step w1086))) w1071 (@RealTerm.notLe (k ^ 4 * X * (1 + normalizedLogDiscriminant L)) w1173
                (@revLe (@RealTerm.le (k ^ 4 * X * (1 + normalizedLogDiscriminant L)) w1173) w58 (@RealTerm.add
                w97 (@RealTerm.scale 26 w94)) (@Rules.compareLe false false false 0 26 (k ^ 4 * X * (1 +
                normalizedLogDiscriminant L)) 1 w480) (endLT (aP (plusW (step w1230)) (sP 26 (plusW w1230)))
                (minusW (start w1190)) 639 (sumW (sumW (mulW 639 (testLE (minusW (step w1230)) (Pack.zeroP
                w1228) (@RealTerm.eqLe w97 w258 w280))) (mulW 1663 (testLT (sM 10 (minusW w1230)) (sP 7 (plusW
                w1246)) (endLT (sP 10 (plusW w1265)) (sM 7 (minusW (step w1265))) 9 (testLT (sM 100 (minusW
                w1265)) (sP 70 (plusW (step w1265))) w289.2) rfl)))) (sumW (mulW 9 (testLT (sM 1173 (minusW
                w1246)) (sP 64 (plusW (start w1190))) (endLT (sP 1173 (plusW w1322)) (sM 64 (minusW (step
                w1320))) 0 (sumW (testLT (sM 1173 (minusW w1322)) (sP 64 (plusW w1320)) (endLT (sP 1173 (plusW
                w1349)) (sM 64 (minusW (start w1334))) 0 (sumW (testLT (sM 1173 (minusW w1349)) (sP 64 (plusW
                (step w1347))) (endLT (sP 1173 (plusW w1388)) (sM 64 (minusW (step w1386))) 3 (sumW (mulW 3
                (testLT (sM 1173 (minusW w1388)) (sP 256 (plusW w1386)) (endLT (sP 1173 (plusW w1423)) (sM 256
                (minusW (step w1421))) 0 (sumW (testLT (sM 1173 (minusW w1423)) (sP 256 (plusW w1421)) (endLT
                (sP 1173 (plusW w1438)) (sM 256 (minusW (step w1436))) 0 (sumW (testLT (sM 1173 (minusW w1438))
                (sP 256 (plusW w1436)) (endLT (sP 1173 (plusW (step w1491))) (sM 256 (minusW w1491)) 2499 (sumW
                (mulW 12799 (testLT (sM 69 w1499) (sP 100 (plusW (step w1489))) (endLT (sP 69 (plusW w1528)) (sM
                100 (minusW w1526)) 0 (sumW (testLT (sM 69 (minusW w1528)) (sP 100 (plusW (step w1526))) w289.1)
                (mulW 99 (testRev (minusW (step w1526)) (plusW w1526) w326))) rfl))) (sumW (mulW 99 (testLT (sM
                20493 w1499) (sP 6400 (plusW w1489)) (endLT (sP 20493 (plusW w1580)) (sM 6400 (minusW (step
                w1578))) 1 (sumW (mulW 1 (testLT (sM 20493 (minusW w1580)) (sP 12800 (plusW w1578)) (endLT (sP
                20493 (plusW w1620)) (sM 12800 (minusW w1618)) 1 (sumW (mulW 593 (testLT (sM 69 (minusW w1620))
                (sP 100 (plusW (step w1618))) w289.1)) (mulW 99 (testLE (sM 594 (minusW (step w1618))) (sP 256
                (plusW w1618)) w347))) rfl))) (mulW 12799 (testRev (sM 2 (minusW w1578)) (plusW (step w1578))
                w333))) rfl))) (mulW 639999 (testRev (aM (sM 2 (minusW (step w1489))) (minusW w1489)) (plusW
                w1491) w321)))) rfl)) (mulW 255 (testRev (minusW w1436) (plusW (step w1436)) w310))) rfl)) (mulW
                255 (testLE (minusW w1421) (plusW (step w1421)) w385))) rfl))) (mulW 255 (testRev (sM 4 (minusW
                w1386)) (plusW (step w1386)) w302.2.1))) rfl)) (sumW (mulW 63 (testLE (Pack.zeroM (Pack.Env.mk
                5460 (Pack.up 5460 (Pack.up 5460 (Pack.up 5460 (Pack.up 5460 1)))) w1334)) (plusW w1347) w1150))
                (mulW 63 (testRev (aM (minusW (step w1347)) (minusW w1347)) (plusW (start w1334)) w419)))) rfl))
                (sumW (mulW 63 (testLE (Pack.zeroM (Pack.Env.mk 5460 (Pack.up 5460 (Pack.up 5460 (Pack.up 5460
                (Pack.up 5460 1)))) w1295)) (plusW (start w1295)) (@chainWW w258 w97 w56 w1149 w489))) (mulW 63
                (testRev (aM (minusW w1320) (minusW (start w1295))) (plusW (step w1320)) w481)))) rfl))) (mulW
                81 (testLT (Pack.zeroM w1228) (plusW w1246) w275)))) rfl)))))) (sumW (mulW 1638399 (testLE
                (minusW w1065) (aP (plusW (step w1063)) (plusW w1063)) w500)) (sumW (mulW 1638374 (testLT w1081
                w1144 w886b2087)) (mulW 1638399 (testLE (minusW (step w1061)) (aP (plusW w1065) (sP 1 (plusW
                (step w1082)))) (@Rules.compareLe false false false 0 1 (k ^ 4 * X * (1 +
                normalizedLogDiscriminant L)) ((Nat.cast ℓ : ℝ) * Rules.L false X) w480 (endLE (plusW w1922) (sM
                2 (minusW w1926)) 127 (sumW (sumW (sumW (sumW (mulW 262141 (testLE (sM 594 w1936) (sP 256 (plusW
                w1930)) w347)) (mulW 19528554 (testLT w1942 w1947 w275))) (sumW (mulW 8388607 (testRev w1942
                (plusW w1945) w280)) (sumW (mulW 2228206 (testLT (sM 69 (minusW (step w1945))) (sP 100 (plusW
                (step w1934))) w289.1)) (mulW 255 (testRev (minusW w1920) (plusW (step w1926)) w747))))) (sumW
                (sumW (mulW 255 (testEq (minusW (step w1926)) (plusW w1926) w758)) (mulW 255 (testRev (minusW
                w1922) (plusW (step w1922)) w763.2))) (sumW (mulW 8388607 (testRev (sM 4 (minusW w1943)) (plusW
                (step w1943)) w302.2.1)) (sumW (mulW 33554175 (testRev (minusW (step w1932)) (plusW w1934)
                w310)) (mulW 33554175 (testRev (aM (sM 2 (minusW w1932)) (minusW (step w1930))) (plusW (step
                w1932)) w321)))))) (sumW (sumW (sumW (mulW 67108351 (testRev w1936 (plusW w1932) w326)) (mulW
                33554175 (testRev (sM 2 (minusW w1930)) (plusW (step w1930)) w333))) (sumW (mulW 33554175
                (testLE (minusW w1934) (plusW w1943) w385)) (sumW (mulW 255 (testLT (minusW (step w1922)) (plusW
                (step w1920)) w811b2087)) (mulW 255 (testLE (minusW (step w1918)) (plusW w1943) w818))))) (sumW
                (sumW (mulW 255 (testEq (minusW (step w1920)) (aP (plusW w1920) (plusW (step w1918)))
                w839b2087)) (sumW (mulW 127 (testLT (sM 65536 (minusW (step w1916))) (aP (plusW w1922) (sP
                1048576 w1947)) w859)) (mulW 8388607 (testRev (aM (minusW (step w1943)) (minusW w1918)) (plusW
                w1916) w419)))) (sumW (mulW 8388607 (testRev (aM (minusW w1916) (minusW (start w1781))) (plusW
                (step w1916)) w481)) (sumW (mulW 8388607 (testLE (minusW w1945) (plusW (start w1781)) w489))
                (mulW 8388607 (testLT w1942 (plusW w1918) w886b2087))))))) rfl))))))))) rfl)))) (mulW 1599
                (testLT (sM 4 (minusW w244)) (aP w504 (sP 8 w274)) ((@Rules.weak_growth false w59).1
                w1150)))))))) rfl))
  · let M := s * (s * m) + s
    change 1024 * (s : ℝ) ^ 2 * M * (64 * j * (M * U)) ≤
      k ^ 100 * ((d : ℝ) ^ u * (1 + normalizedLogDiscriminant L))
    exact (
            let w188 := @Rules.L true 2;
            let w229 := stack (@Rules.Scale.K true 2 1) (stack (@Rules.L true ((Nat.cast s : ℝ))) (stack
                (@Rules.Scale.K true 64 1) (stack (@Rules.L true ((Nat.cast j : ℝ))) (stack (@Rules.L true (k ^
                4 * X * (1 + normalizedLogDiscriminant L))) (stack (@Rules.Scale.K true 1024 1) (stack (@Rules.L
                true ((Nat.cast s : ℝ) ^ 2)) (stack (@Rules.L true ((Nat.cast (s * (s * m) + s) : ℝ) * (k ^ 4 *
                X * (1 + normalizedLogDiscriminant L)))) (stack (@Rules.L true (64 * (Nat.cast j : ℝ))) (stack
                (@Rules.L true ((Nat.cast (s * (s * m) + s) : ℝ))) (stack (@Rules.L true (1024 * (Nat.cast s :
                ℝ) ^ 2)) (stack (@Rules.L true (1 + normalizedLogDiscriminant L)) (stack (@Rules.L true k)
                (stack (@Rules.L true (64 * (Nat.cast j : ℝ) * ((Nat.cast (s * (s * m) + s) : ℝ) * (k ^ 4 * X *
                (1 + normalizedLogDiscriminant L))))) (stack (@Rules.L true (1024 * (Nat.cast s : ℝ) ^ 2 *
                (Nat.cast (s * (s * m) + s) : ℝ))) (stack (@Rules.L true (1024 * (Nat.cast s : ℝ) ^ 2 *
                (Nat.cast (s * (s * m) + s) : ℝ) * (64 * (Nat.cast j : ℝ) * ((Nat.cast (s * (s * m) + s) : ℝ) *
                (k ^ 4 * X * (1 + normalizedLogDiscriminant L)))))) (stack (@Rules.Scale.K true 5 1) (stack
                (@Rules.Scale.K true 25 1) (stack (@Rules.L true ((Nat.cast d : ℝ) ^ u * (1 +
                normalizedLogDiscriminant L))) (stack (@Rules.Scale.K true 100 1) (stack (@Rules.L true (k ^
                100)) (stack (@Rules.L true (k ^ 100 * ((Nat.cast d : ℝ) ^ u * (1 + normalizedLogDiscriminant
                L)))) (stack (@Rules.L true 100) (stack (@Rules.L true ((Nat.cast d : ℝ) ^ u)) (stack (@Rules.L
                true (X ^ 3)) (stack (@Rules.L true X) (stack (@Rules.L true (k ^ 2)) (stack (@Rules.L true (k ^
                2 * X)) (stack (@Rules.L true ((Nat.cast s : ℝ) * ((Nat.cast s : ℝ) * (Nat.cast m : ℝ)))) (stack
                (@Rules.L true ((Nat.cast m : ℝ))) (stack (@Rules.L true ((Nat.cast s : ℝ) * (Nat.cast m : ℝ)))
                (stack (@Rules.L true (k ^ 4)) (stack w188 (stack (@Rules.L true ((Nat.cast s : ℝ) * (Nat.cast
                (s * m) : ℝ))) (stack 1 (stack (@Rules.L true (k ^ 4 * X)) (@Pack.Slots.nil
                937936))))))))))))))))))))))))))))))))))));
            let w454 := step (start w229);
            let w457 := step (step w454);
            let w459 := step (step w457);
            let w461 := step (step w459);
            let w463 := step (step w461);
            let w465 := step (step w463);
            let w467 := plusW (step w465);
            let w469 := @RealTerm.zero;
            let w477 := @chainWS w469 ((Nat.cast 0 : ℝ)) ((Nat.cast s : ℝ)) (@RealTerm.eqGe ((Nat.cast 0 : ℝ))
                w469 (@Rules.Scale.zeroLinear ((Nat.cast 0 : ℝ)) 1 false 1 (@Rules.Scale.nat 0))) ((@Asym.natLt
                0 s hs).1);
            let w482 := step (step w465);
            let w484 := step (step w482);
            let w486 := step (step w484);
            let w488 := step (step w486);
            let w490 := step (step w488);
            let w492 := step (step w490);
            let w494 := step (step w492);
            let w496 := step (step w494);
            let w498 := step (step w496);
            let w500 := step (step w498);
            let w502 := step (step w500);
            let w505 := @Rules.one_rule;
            let w510 := plusW (step w500);
            let w522 := (@Rules.npowLit true X 3 rfl).2;
            let w543 := (@Rules.npowLit true k 100 rfl).2;
            let w554 := (@Rules.npowLit true ((Nat.cast s : ℝ)) 2 rfl).2;
            let w561 := plusW (start w229);
            let w575 := minusW (step w500);
            let w584 := (@Rules.npowLit true k 4 rfl).2;
            let w591 := @Monomial.Proof.rfl' ((Nat.cast s : ℝ) * (Nat.cast (s * m) : ℝ));
            let w593 := @Rules.nat_mul s m;
            let w602 := @Rules.Scale.nat 100;
            let w641 := stack 100 (stack 1 (@Pack.Slots.nil 404));
            let w652 := Pack.Env.mk 404 (Pack.up 404 (Pack.up 404 1)) w641;
            let w657 := step (start w641);
            let w683 := @chainSW w469 1 ((Nat.cast 1 : ℝ)) w505 (@RealTerm.eqGe ((Nat.cast 1 : ℝ)) 1
                (@Rules.Scale.linear ((Nat.cast 1 : ℝ)) 1 false 1 0 (@Rules.Scale.nat 1)));
            let w686 := @chainSW w469 ((Nat.cast 1 : ℝ)) ((Nat.cast j : ℝ)) w683 (@Asym.natLe 1 j hj);
            let w696 := @chainSW w469 ((Nat.cast 1 : ℝ)) ((Nat.cast m : ℝ)) w683 (@Asym.natLe 1 m hm.1);
            let w705 := @chainSW w469 1 X w505 hX;
            let w737 := @Rules.mul_rules true ((Nat.cast d : ℝ) ^ u) (1 + normalizedLogDiscriminant L);
            let w757 := @Pack.Slots.nil 12;
            let w760 := stack (normalizedLogDiscriminant L) (stack (1 + normalizedLogDiscriminant L) (stack 1
                w757));
            let w773 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w760;
            let w776 := step (start w760);
            let w778 := Pack.zeroM w773;
            let w795 := w737.1 (((@Rules.rpow_rules true ((Nat.cast d : ℝ)) u).2).1 (@chainSW w469 1 ((Nat.cast
                d : ℝ)) w505 hd)) (endLT (Pack.zeroP w773) (minusW w776) 0 (sumW (testLT w778 (plusW (step
                w776)) w505) (sumW (testLE w778 (plusW (start w760)) hδ) (testRev (aM (minusW (step w776))
                (minusW (start w760))) (plusW w776) (@Rules.add_rule 1 (normalizedLogDiscriminant L))))) rfl);
            let w805 := @Rules.Scale.left 64 ((Nat.cast j : ℝ)) false 64 1 (@Rules.Scale.nat 64);
            let w815 := @Rules.mul_rules true ((Nat.cast s : ℝ)) ((Nat.cast m : ℝ));
            let w826 := w815.1 w477 w696;
            let w835 := @Rules.mul_rules true (k ^ 100) ((Nat.cast d : ℝ) ^ u * (1 + normalizedLogDiscriminant
                L));
            let w846 := @chainSW w469 ((Nat.cast j : ℝ)) k w686 hjk;
            let w848 := w835.1 (w543.1 w846) w795;
            let w858 := @Rules.Scale.left 1024 ((Nat.cast s : ℝ) ^ 2) false 1024 1 (@Rules.Scale.nat 1024);
            let w872 := @Rules.mul_rules true ((Nat.cast s : ℝ)) ((Nat.cast s : ℝ) * (Nat.cast m : ℝ));
            let w905 := (((((@Rules.mul_rules true (1024 * (Nat.cast s : ℝ) ^ 2 * (Nat.cast (s * (s * m) + s) :
                ℝ)) (64 * (Nat.cast j : ℝ) * ((Nat.cast (s * (s * m) + s) : ℝ) * (k ^ 4 * X * (1 +
                normalizedLogDiscriminant L))))).2).2).2).2).2;
            let w930 := ((((@Rules.mul_rules true (1024 * (Nat.cast s : ℝ) ^ 2) ((Nat.cast (s * (s * m) + s) :
                ℝ))).2).2).2).2;
            let w941 := @Pack.Slots.nil 4100;
            let w943 := stack ((Nat.cast (s * (s * m) + s) : ℝ) * (Nat.cast s : ℝ) ^ 2) (stack (1024 * (Nat.cast
                s : ℝ) ^ 2 * (Nat.cast (s * (s * m) + s) : ℝ)) w941);
            let w954 := Pack.Env.mk 4100 (Pack.up 4100 (Pack.up 4100 1)) w943;
            let w957 := step (start w943);
            let w965 := stack ((Nat.cast (s * (s * m) + s) : ℝ)) (stack ((Nat.cast s : ℝ)) (stack ((Nat.cast (s
                * (s * m)) : ℝ)) w757));
            let w971 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w965;
            let w975 := Pack.zeroM w971;
            let w976 := step (start w965);
            let w989 := @Rules.nat_add (s * (s * m)) s;
            let w993 := endLT (Pack.zeroP w971) (minusW (start w965)) 0 (sumW (testLE w975 (plusW (step w976))
                ((@Rules.nat_rules (s * (s * m))).1)) (sumW (testLT w975 (plusW w976) w477) (testRev (aM (minusW
                (step w976)) (minusW w976)) (plusW (start w965)) w989))) rfl;
            let w1006 := @Monomial.Proof.single ((Nat.cast (s * (s * m) + s) : ℝ));
            let w1007 := @Monomial.Proof.single (1024 * (Nat.cast s : ℝ) ^ 2);
            let w1017 := @Rules.Scale.linear (1024 * (Nat.cast s : ℝ) ^ 2) ((Nat.cast s : ℝ) ^ 2) false 1024 0
                w858;
            let w1036 := (((((@Rules.mul_rules true ((Nat.cast (s * (s * m) + s) : ℝ)) (k ^ 4 * X * (1 +
                normalizedLogDiscriminant L))).2).2).2).2).2;
            let w1048 := (((((@Rules.mul_rules true (64 * (Nat.cast j : ℝ)) ((Nat.cast (s * (s * m) + s) : ℝ) *
                (k ^ 4 * X * (1 + normalizedLogDiscriminant L)))).2).2).2).2).2;
            let w1054 := stack ((Nat.cast j : ℝ)) (stack (64 * (Nat.cast j : ℝ)) (@Pack.Slots.nil 260));
            let w1065 := Pack.Env.mk 260 (Pack.up 260 (Pack.up 260 1)) w1054;
            let w1068 := step (start w1054);
            let w1087 := stack (1024 * (Nat.cast s : ℝ) ^ 2) (stack ((Nat.cast s : ℝ) ^ 2) w941);
            let w1093 := Pack.Env.mk 4100 (Pack.up 4100 (Pack.up 4100 1)) w1087;
            let w1098 := step (start w1087);
            let w1112 := (@Rules.nat_rules (s * (s * m) + s)).1;
            let w1123 := step (step w502);
            let w1127 := @Rules.mul_rules true (k ^ 4) X;
            let w1212 := start (stack ((Nat.cast (s * (s * m) + s) : ℝ)) (stack ((Nat.cast s : ℝ) * (Nat.cast (s
                * m) : ℝ)) (stack ((Nat.cast s : ℝ)) (stack ((Nat.cast (s * (s * m)) : ℝ)) (@Pack.Slots.nil
                20)))));
            let w1219 := step (step w1212);
            let w1226 := plusW (step w1212);
            let w1231 := @Monomial.Proof.single ((Nat.cast s : ℝ));
            Classical.byContradiction (fun hB1255 =>
            let w890b1255 := @Asym.realNLe (1024 * (Nat.cast s : ℝ) ^ 2 * (Nat.cast (s * (s * m) + s) : ℝ) * (64
                * (Nat.cast j : ℝ) * ((Nat.cast (s * (s * m) + s) : ℝ) * (k ^ 4 * X * (1 +
                normalizedLogDiscriminant L))))) (k ^ 100 * ((Nat.cast d : ℝ) ^ u * (1 +
                normalizedLogDiscriminant L))) hB1255;
            let w917b1255 := @chainWS w469 (k ^ 100 * ((Nat.cast d : ℝ) ^ u * (1 + normalizedLogDiscriminant
                L))) (1024 * (Nat.cast s : ℝ) ^ 2 * (Nat.cast (s * (s * m) + s) : ℝ) * (64 * (Nat.cast j : ℝ) *
                ((Nat.cast (s * (s * m) + s) : ℝ) * (k ^ 4 * X * (1 + normalizedLogDiscriminant L)))))
                (w835.2.2.2.2.1 ((@Rules.powEvenRules k 100 (@Rules.powEven 50)).1) (@RealTerm.weaken w469
                ((Nat.cast d : ℝ) ^ u * (1 + normalizedLogDiscriminant L)) w795)) w890b1255;
            let w1116b1255 := @RealTerm.notLe (64 * (Nat.cast j : ℝ) * ((Nat.cast (s * (s * m) + s) : ℝ) * (k ^
                4 * X * (1 + normalizedLogDiscriminant L)))) w469 (@revLe (@RealTerm.le (64 * (Nat.cast j : ℝ) *
                ((Nat.cast (s * (s * m) + s) : ℝ) * (k ^ 4 * X * (1 + normalizedLogDiscriminant L)))) w469)
                (1024 * (Nat.cast s : ℝ) ^ 2 * (Nat.cast (s * (s * m) + s) : ℝ) * (64 * (Nat.cast j : ℝ) *
                ((Nat.cast (s * (s * m) + s) : ℝ) * (k ^ 4 * X * (1 + normalizedLogDiscriminant L))))) w469
                (w905.1 (w930.1 (endLE (Pack.zeroP w1093) (minusW (start w1087)) 0 (sumW (mulW 1023 (testLE
                (Pack.zeroM w1093) (plusW w1098) ((@Rules.powEvenRules ((Nat.cast s : ℝ)) 2 (@Rules.powEven
                1)).1))) (testRev (sM 1024 (minusW w1098)) (plusW (start w1087)) w1017)) rfl) w1112))
                w917b1255);
            let w1118b1255 := @RealTerm.notLe ((Nat.cast (s * (s * m) + s) : ℝ) * (k ^ 4 * X * (1 +
                normalizedLogDiscriminant L))) w469 (@revLe (@RealTerm.le ((Nat.cast (s * (s * m) + s) : ℝ) * (k
                ^ 4 * X * (1 + normalizedLogDiscriminant L))) w469) (64 * (Nat.cast j : ℝ) * ((Nat.cast (s * (s
                * m) + s) : ℝ) * (k ^ 4 * X * (1 + normalizedLogDiscriminant L)))) w469 (w1048.1 (endLE
                (Pack.zeroP w1065) (minusW w1068) 0 (sumW (mulW 63 (testLE (Pack.zeroM w1065) (plusW (start
                w1054)) ((@Rules.nat_rules j).1))) (testRev (sM 64 (minusW (start w1054))) (plusW w1068)
                (@Rules.Scale.linear (64 * (Nat.cast j : ℝ)) ((Nat.cast j : ℝ)) false 64 0 w805))) rfl))
                w1116b1255);
            endW (sumW (sumW (sumW (sumW (sumW (mulW 767 (testLE (minusW w454) w467 (@liftLe true ((Nat.cast s :
                ℝ)) k hsk w477))) (mulW 69945 (testLT (Pack.zeroM (Pack.Env.mk 937936 (Pack.up 937936 (Pack.up
                937936 (Pack.up 937936 (Pack.up 937936 (Pack.up 937936 (Pack.up 937936 (Pack.up 937936 (Pack.up
                937936 (Pack.up 937936 (Pack.up 937936 (Pack.up 937936 (Pack.up 937936 (Pack.up 937936 (Pack.up
                937936 (Pack.up 937936 (Pack.up 937936 (Pack.up 937936 (Pack.up 937936 (Pack.up 937936 (Pack.up
                937936 (Pack.up 937936 (Pack.up 937936 (Pack.up 937936 (Pack.up 937936 (Pack.up 937936 (Pack.up
                937936 (Pack.up 937936 (Pack.up 937936 (Pack.up 937936 (Pack.up 937936 (Pack.up 937936 (Pack.up
                937936 (Pack.up 937936 (Pack.up 937936 (Pack.up 937936 (Pack.up 937936
                1)))))))))))))))))))))))))))))))))))) w229)) (plusW (step w502)) w505))) (sumW (mulW 69945
                (testRev (minusW (step w502)) w510 (@Rules.Scale.linear w188 1 false 1 0 @Rules.Scale.logTwo)))
                (mulW 127 (testRev (sM 3 (minusW w494)) (plusW (step w492)) w522.2.1)))) (sumW (sumW (mulW 255
                (testEq (minusW (step w494)) (sP 2 w467) ((((@Rules.npowLit true k 2 rfl).2).2).1))) (mulW 127
                (testRev (sM 100 (minusW (step w465))) (plusW (step w488)) w543.2.1))) (sumW (mulW 127 (testEq
                (minusW (step w459)) (sP 2 (plusW w454)) w554.2.1)) (mulW 127 (testEq (minusW w459) (sP 10 w561)
                (@Rules.Scale.Kpower true 1024 10 2 rfl)))))) (sumW (sumW (sumW (mulW 127 (testEq (minusW (step
                w454)) (sP 6 w561) (@Rules.Scale.Kpower true 64 6 2 rfl))) (mulW 19711 (testRev w575 w561
                (@Rules.Scale.K2 true)))) (sumW (mulW 127 (testEq (minusW w500) (sP 4 w467) w584.2.1)) (mulW 255
                (testEq (minusW w502) (plusW (step w496)) (@Rules.compareEq true ((Nat.cast s : ℝ) * (Nat.cast
                (s * m) : ℝ)) ((Nat.cast s : ℝ) * ((Nat.cast s : ℝ) * (Nat.cast m : ℝ))) (@Monomial.Proof.dist
                ((Nat.cast s : ℝ)) ((Nat.cast (s * m) : ℝ)) ((Nat.cast s : ℝ) * (Nat.cast m : ℝ)) ((Nat.cast s :
                ℝ) * (Nat.cast (s * m) : ℝ)) ((Nat.cast s : ℝ) * ((Nat.cast s : ℝ) * (Nat.cast m : ℝ))) w591
                (@Monomial.Proof.rfl' ((Nat.cast s : ℝ) * ((Nat.cast s : ℝ) * (Nat.cast m : ℝ)))) w593))))))
                (sumW (sumW (mulW 10879 (testRev (minusW w488) (plusW (step w490)) (@Rules.Scale.liftUnit true
                100 false 100 1 w602))) (mulW 10879 (testRev (aM (sM 2 (minusW (start w229))) (minusW w486))
                (plusW w488) (@Rules.Scale.Kproduct true 100 2 2 25 rfl rfl)))) (sumW (mulW 10879 (testRev (sM 2
                (minusW (step w484))) (plusW w486) (@Rules.Scale.Kpower true 25 2 5 rfl))) (sumW (mulW 84
                (testLE (sM 594 w575) (sP 256 (plusW (step w484))) ((@Rules.Scale.enclose true 5 256 594 595 rfl
                rfl).1))) (mulW 10879 (testLE (minusW (step w490)) w467 (@liftLe true 100 k hk (endLT
                (Pack.zeroP w652) (minusW (start w641)) 0 (sumW (mulW 99 (testLT (Pack.zeroM w652) (plusW w657)
                w505)) (testRev (sM 100 (minusW w657)) (plusW (start w641)) (@Rules.Scale.linear 100 1 false 100
                0 w602))) rfl))))))))) (sumW (sumW (sumW (sumW (mulW 127 (testLE (minusW w457) w467 (@liftLe
                true ((Nat.cast j : ℝ)) k hjk w686))) (mulW 255 (testLE (minusW w498) (plusW w496) (@liftLe true
                ((Nat.cast m : ℝ)) (k ^ 2 * X) hm.2 w696)))) (sumW (mulW 127 (testLE (minusW (step w492)) (plusW
                w492) (@liftLe true (X ^ 3) ((Nat.cast d : ℝ) ^ u) hcub (w522.1 w705)))) (mulW 255 (testEq
                (minusW w496) (aP (plusW (step w494)) (plusW w494)) ((((((((((((@Rules.mul_rules true (k ^ 2)
                X).2).2).2).2).2).2).2).2).2).2).1 (@chainSW w469 ((Nat.cast m : ℝ)) (k ^ 2 * X) w696 hm.2))))))
                (sumW (sumW (mulW 127 (testRev (aM (minusW w492) (minusW w465)) (plusW (step w486))
                (w737.2.2.2.2.2.2.2.2.2.2.1 w795))) (mulW 127 (testEq (minusW (step w461)) (aP (plusW w457)
                (plusW (step w454))) ((@Rules.Scale.lift true (64 * (Nat.cast j : ℝ)) ((Nat.cast j : ℝ)) false
                64 1 w805 rfl).1 w686)))) (sumW (mulW 255 (testEq (minusW (step w498)) (aP (plusW w454) (plusW
                w498)) (w815.2.2.2.2.2.2.2.2.2.2.1 w826))) (sumW (mulW 127 (testRev (aM (minusW (step w488))
                (minusW (step w486))) (plusW w490) (w835.2.2.2.2.2.2.2.2.2.2.1 w848))) (mulW 127 (testEq (minusW
                (step w463)) (aP (plusW (step w459)) (plusW w459)) ((@Rules.Scale.lift true (1024 * (Nat.cast s
                : ℝ) ^ 2) ((Nat.cast s : ℝ) ^ 2) false 1024 1 w858 rfl).1 (w554.1 w477)))))))) (sumW (sumW (sumW
                (mulW 255 (testEq (minusW (step w496)) (aP (plusW w454) (plusW (step w498)))
                (w872.2.2.2.2.2.2.2.2.2.2.1 (w872.1 w477 w826)))) (mulW 127 (testLT (minusW w490) (plusW w484)
                (@liftLt true (k ^ 100 * ((Nat.cast d : ℝ) ^ u * (1 + normalizedLogDiscriminant L))) (1024 *
                (Nat.cast s : ℝ) ^ 2 * (Nat.cast (s * (s * m) + s) : ℝ) * (64 * (Nat.cast j : ℝ) * ((Nat.cast (s
                * (s * m) + s) : ℝ) * (k ^ 4 * X * (1 + normalizedLogDiscriminant L))))) w890b1255 w848))))
                (sumW (mulW 127 (testEq (minusW w484) (aP (plusW (step w482)) (plusW w482)) (w905.2.2.2.2.2.1
                w917b1255))) (mulW 127 (testEq (minusW (step w482)) (aP (plusW (step w463)) (plusW w463))
                (w930.2.2.2.2.2.2.1 (endLT (Pack.zeroP w954) (minusW w957) 0 (sumW (mulW 1023 (testLT
                (Pack.zeroM w954) (plusW (start w943)) ((@Rules.mul_rules true ((Nat.cast (s * (s * m) + s) :
                ℝ)) ((Nat.cast s : ℝ) ^ 2)).1 w993 (w554.1 w477)))) (testRev (sM 1024 (minusW (start w943)))
                (plusW w957) (@Monomial.Proof.dist ((Nat.cast (s * (s * m) + s) : ℝ)) (1024 * (Nat.cast s : ℝ) ^
                2) (@RealTerm.scale 1024 ((Nat.cast s : ℝ) ^ 2)) (1024 * (Nat.cast s : ℝ) ^ 2 * (Nat.cast (s *
                (s * m) + s) : ℝ)) (@RealTerm.scale 1024 ((Nat.cast (s * (s * m) + s) : ℝ) * (Nat.cast s : ℝ) ^
                2)) (@Monomial.Proof.join ((Nat.cast (s * (s * m) + s) : ℝ) * (1024 * (Nat.cast s : ℝ) ^ 2))
                (1024 * (Nat.cast s : ℝ) ^ 2 * (Nat.cast (s * (s * m) + s) : ℝ)) (1024 * (Nat.cast s : ℝ) ^ 2 *
                ((Nat.cast (s * (s * m) + s) : ℝ) * 1)) (@Monomial.Proof.merge ((Nat.cast (s * (s * m) + s) :
                ℝ)) (1024 * (Nat.cast s : ℝ) ^ 2) ((Nat.cast (s * (s * m) + s) : ℝ) * 1) (1024 * (Nat.cast s :
                ℝ) ^ 2 * 1) (1024 * (Nat.cast s : ℝ) ^ 2 * ((Nat.cast (s * (s * m) + s) : ℝ) * 1)) w1006 w1007
                (@Monomial.Proof.takeR (1024 * (Nat.cast s : ℝ) ^ 2) ((Nat.cast (s * (s * m) + s) : ℝ) * 1) 1
                ((Nat.cast (s * (s * m) + s) : ℝ) * 1) (@Monomial.Proof.right ((Nat.cast (s * (s * m) + s) : ℝ)
                * 1)))) (@Monomial.Proof.merge (1024 * (Nat.cast s : ℝ) ^ 2) ((Nat.cast (s * (s * m) + s) : ℝ))
                (1024 * (Nat.cast s : ℝ) ^ 2 * 1) ((Nat.cast (s * (s * m) + s) : ℝ) * 1) (1024 * (Nat.cast s :
                ℝ) ^ 2 * ((Nat.cast (s * (s * m) + s) : ℝ) * 1)) w1007 w1006 (@Monomial.Proof.takeL (1024 *
                (Nat.cast s : ℝ) ^ 2) 1 ((Nat.cast (s * (s * m) + s) : ℝ) * 1) ((Nat.cast (s * (s * m) + s) : ℝ)
                * 1) (@Monomial.Proof.left ((Nat.cast (s * (s * m) + s) : ℝ) * 1))))) (@Monomial.Proof.scale
                ((Nat.cast (s * (s * m) + s) : ℝ)) 1024 ((Nat.cast s : ℝ) ^ 2) ((Nat.cast (s * (s * m) + s) : ℝ)
                * (Nat.cast s : ℝ) ^ 2) (@Monomial.Proof.rfl' ((Nat.cast (s * (s * m) + s) : ℝ) * (Nat.cast s :
                ℝ) ^ 2))) w1017))) rfl)))))) (sumW (sumW (mulW 127 (testEq (minusW w461) (aP (plusW w463) (plusW
                (step w457))) (w1036.2.2.2.2.2.1 w1118b1255))) (mulW 127 (testEq (minusW w1123) (aP (plusW w500)
                (plusW w494)) (w1127.2.2.2.2.2.2.2.2.2.2.1 (w1127.1 (w584.1 w846) w705))))) (sumW (mulW 127
                (testEq (minusW w482) (aP (plusW (step w461)) (plusW w461)) (w1048.2.2.2.2.2.1 w1116b1255)))
                (sumW (mulW 127 (testEq (minusW (step w457)) (aP (plusW w1123) (plusW w465))
                ((((((((((((@Rules.mul_rules true (k ^ 4 * X) (1 + normalizedLogDiscriminant
                L)).2).2).2).2).2).2).2).2).2).2).1 (@RealTerm.notLe (k ^ 4 * X * (1 + normalizedLogDiscriminant
                L)) w469 (@revLe (@RealTerm.le (k ^ 4 * X * (1 + normalizedLogDiscriminant L)) w469) ((Nat.cast
                (s * (s * m) + s) : ℝ) * (k ^ 4 * X * (1 + normalizedLogDiscriminant L))) w469 (w1036.1 w1112)
                w1118b1255))))) (mulW 255 (testLE (minusW w463) (aP (plusW w502) (sP 1 w510)) (@Rules.compareLe
                true false false 0 1 ((Nat.cast (s * (s * m) + s) : ℝ)) ((Nat.cast s : ℝ) * (Nat.cast (s * m) :
                ℝ)) w993 (endLE (plusW w1212) (sM 2 (minusW (step w1212))) 0 (sumW (testEq (minusW w1212) (aP
                (plusW (step w1219)) (plusW w1219)) w989) (sumW (testEq (minusW (step w1219)) w1226
                (@Rules.nat_mul s (s * m))) (testLE (minusW w1219) w1226 (@Project.posLe ((Nat.cast s : ℝ)) 1
                ((Nat.cast (s * m) : ℝ)) ((Nat.cast s : ℝ)) ((Nat.cast s : ℝ) * (Nat.cast (s * m) : ℝ))
                (@Monomial.Proof.join ((Nat.cast s : ℝ) * 1) ((Nat.cast s : ℝ)) ((Nat.cast s : ℝ) * 1)
                (@Monomial.Proof.merge ((Nat.cast s : ℝ)) 1 ((Nat.cast s : ℝ) * 1) 1 ((Nat.cast s : ℝ) * 1)
                w1231 (@Monomial.Proof.rfl' 1) (@Monomial.Proof.right ((Nat.cast s : ℝ) * 1))) w1231) w591 w477
                ((@Rules.nat_rules (s * m)).2 (@chainSW w469 ((Nat.cast s : ℝ) * (Nat.cast m : ℝ)) ((Nat.cast (s
                * m) : ℝ)) w826 (@RealTerm.eqGe ((Nat.cast (s * m) : ℝ)) ((Nat.cast s : ℝ) * (Nat.cast m : ℝ))
                w593))))))) rfl)))))))))) rfl))

/-- Prescribed constant jet. -/
theorem constantJetBound : ConstantJetBound := by
  intro s hs u hu
  obtain ⟨ℓ, h⟩ := exists_nat_gt (3 / u)
  have hℓ : 0 < (ℓ : ℝ) := lt_trans (by positivity) h
  have hℓu : 3 / ℓ ≤ u := by
    rw [div_le_iff₀ hℓ, mul_comm, ← div_le_iff₀ hu]
    exact h.le
  let j := Fintype.card (Mon (Fin ℓ) (s - 1))
  let k := max (max (100 : ℝ) ℓ) (max (s : ℝ) j)
  have hk : 100 ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨ℓ + 1, Nat.succ_pos _, k ^ 100, one_le_pow₀ (by linarith only [hk]), ?_⟩
  exact encode (by omega) (by exact_mod_cast hℓ) u hℓu k hk
    (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

end
end
