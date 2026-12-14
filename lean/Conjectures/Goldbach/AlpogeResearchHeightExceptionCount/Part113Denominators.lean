import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.LinearProofs
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part094Span
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part112SmallQuotient

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.Denominators
section
open OAI.NumberTheory.Transcendence.Arith.LiftBounds OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack

/-!
# Removing the denominator

Given the quotient of integer polynomials, introduce a new variable to obtain a genuine
integer polynomial, still having the correct jet. Explicit cost bound.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open NumberField Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s : ℕ}

/-! ## Functoriality (base change and adding variables) -/

section

variable {ι κ : Type*} {R S : Type*} [CommRing R] [CommRing S]

lemma trunc_rename_map (f : R →+* S) (g : ι → κ) {p q : MvPolynomial ι R}
    (h : trunc s p = trunc s q) :
    trunc s (rename g (map f p)) = trunc s (rename g (map f q)) := by
  let φ := (rename g).toRingHom.comp (map f)
  have hφ : idealOfVars ι R ^ s ≤ (idealOfVars κ S ^ s).comap φ := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    refine Ideal.pow_right_mono ?_ s
    rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change rename g (map f (X i)) ∈ idealOfVars κ S
    rw [map_X, rename_X]
    exact Ideal.subset_span (Set.mem_range_self _)
  change trunc s (φ p) = trunc s (φ q)
  rw [Ideal.Quotient.eq, ← map_sub]
  exact Ideal.mem_comap.mp (hφ (Ideal.Quotient.eq.mp h))

lemma expandAt_rename (f : R →+* S) (g : ι → κ) {b : ι → R} {a : κ → S}
    (ha : ∀ i, a (g i) = f (b i)) (p : MvPolynomial ι ℤ) :
    expandAt a (rename g p) = rename g (map f (expandAt b p)) := by
  rw [map_expandAt]
  have h : (expandAt a).comp (rename g).toRingHom =
      (rename g).toRingHom.comp (expandAt (f ∘ b)) := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int ..) fun i => ?_
    simp [expandAt_apply, ha]
  exact DFunLike.congr_fun h p

lemma trunc_of_jetAt (f : R →+* S) (g : ι → κ) {b : ι → R} {a : κ → S}
    (ha : ∀ i, a (g i) = f (b i)) (hs : 0 < s) {p q : MvPolynomial ι ℤ} {y : R}
    (h : jetAt s b q = y • jetAt s b p) :
    trunc s (expandAt a (rename g q)) = trunc s (C (f y) * expandAt a (rename g p)) := by
  have ht : trunc s (expandAt b q) = trunc s (C y * expandAt b p) := by
    rw [trunc_eq_iff hs]
    rw [← smul_eq_C_mul, map_smul]
    exact h
  rw [expandAt_rename f g ha, expandAt_rename f g ha]
  simpa only [map_mul, map_C, rename_C] using trunc_rename_map f g ht

end

/-! ## Finite geometric series -/

variable {κ : Type*}

/-- Reciprocal trick: with `t` evaluating to the reciprocal of `p`, this polynomial
is congruent to `q/p` on jets. -/
def clearDen (s : ℕ) (t : κ) (p q : MvPolynomial κ ℤ) : MvPolynomial κ ℤ :=
  q * X t * ∑ i ∈ Finset.range s, (1 - p * X t) ^ i

lemma geom {R : Type*} [CommRing R] {p q t y : R}
    (hz : (1 - p * t) ^ s = 0) (hq : q = y * p) :
    q * t * (∑ i ∈ Finset.range s, (1 - p * t) ^ i) = y := by
  have h := mul_neg_geom_sum (1 - p * t) s
  rw [sub_sub_cancel, hz, sub_zero] at h
  rw [hq, mul_assoc y, mul_assoc y, h, mul_one]

lemma clearDen_jet {R : Type*} [CommRing R] {t : κ} {a : κ → R} {y : R}
    {p q : MvPolynomial κ ℤ} (ht : constantCoeff (expandAt a p) * a t = 1)
    (hq : trunc s (expandAt a q) = trunc s (C y * expandAt a p)) :
    trunc s (expandAt a (clearDen s t p q)) = trunc s (C y) := by
  have hh : constantCoeff (1 - expandAt a p * expandAt a (X t)) = 0 := by
    have : constantCoeff (expandAt a (X t)) = a t := by simp [expandAt_apply]
    rw [map_sub, map_one, map_mul, this, ht, sub_self]
  have hz := trunc_pow hh s
  rw [map_pow, map_sub, map_one, map_mul] at hz
  rw [map_mul] at hq
  simp only [clearDen, map_mul, map_sum, map_pow, map_sub, map_one]
  exact geom hz hq

variable {M : ℕ}

lemma clearDen_deg (s : ℕ) (t : κ) {p q : MvPolynomial κ ℤ}
    (hp : p.totalDegree ≤ M) (hq : q.totalDegree ≤ M) :
    (clearDen s t p q).totalDegree ≤ (M + 1) + s * (M + 1) := by
  have h {p : MvPolynomial κ ℤ} (hp : p.totalDegree ≤ M) :
      (p * X t).totalDegree ≤ M + 1 :=
    (totalDegree_mul ..).trans (add_le_add hp (by simp))
  refine (totalDegree_mul ..).trans (add_le_add (h hq)
    (totalDegree_finsetSum_le fun i hi => ?_))
  exact (totalDegree_pow ..).trans (Nat.mul_le_mul (Finset.mem_range.mp hi).le
    ((totalDegree_sub ..).trans (max_le (by simp) (h hp))))

variable {R J : ℝ}

lemma mul_X_bound (t : κ) (p : MvPolynomial κ ℤ) : ‖p * X t‖ ≤ ‖p‖ :=
  (norm_mul_le ..).trans (by simp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma clearDen_norm (hs : 0 < s) (t : κ) {p q : MvPolynomial κ ℤ}
    (hR : 1 ≤ R) (hp : ‖p‖ ≤ exp (2 * R)) (hq : ‖q‖ ≤ exp (J + 2 * R)) :
    ‖clearDen s t p q‖ ≤ exp (J + 32 * s * R) := by
  have h : ‖1 - p * X t‖ ≤ exp (4 * R) := by
    refine (norm_sub_le ..).trans ((add_le_add norm_one.le ((mul_X_bound ..).trans hp)).trans ?_)
    exact (
            let w52 := @Rules.L false (1 + Real.exp (2 * R));
            let w54 := @Rules.L false (Real.exp (4 * R));
            let w55 := @Rules.L false 2;
            let w56 := @Rules.L false 1;
            let w66 := stack w52 (stack (2 * R) (stack (@Rules.L false (Real.exp (2 * R))) (stack (4 * R) (stack
                w54 (stack R (stack w55 (stack w56 (stack 1 (@Pack.Slots.nil 7228)))))))));
            let w137 := step (start w66);
            let w139 := plusW (step w137);
            let w140 := step (step w137);
            let w142 := step (step w140);
            let w144 := plusW (step w142);
            let w147 := @RealTerm.zero;
            let w148 := @Rules.exp_false (4 * R);
            let w174 := start (stack (Real.exp (2 * R)) (stack (1 + Real.exp (2 * R)) (stack 1 (@Pack.Slots.nil
                16))));
            let w184 := step (step w174);
            let w188 := @Rules.add_rule 1 (Real.exp (2 * R));
            let w196 := stack (Real.exp (2 * R)) (stack 1 (@Pack.Slots.nil 128));
            let w210 := step (start w196);
            let w212 := minusW (start w196);
            let w240 := start (stack (Real.exp (2 * R)) (stack (1 + Real.exp (2 * R)) (stack 1 (@Pack.Slots.nil
                136))));
            let w242 := step (step w240);
            let w246 := @RealTerm.scale 32 1;
            let w264 := stack w52 (stack w55 (stack w56 (stack 1 (@Pack.Slots.nil 440))));
            let w296 := step (start w264);
            let w294 := Pack.Env.mk 440 (Pack.up 440 (Pack.up 440 (Pack.up 440 (Pack.up 440 1)))) w264;
            let w305 := @Rules.log_one_rule false;
            let w313 := step (step w296);
            let w333 := start (stack w55 (stack 1 (@Pack.Slots.nil 680)));
            let w345 := @Rules.log_two_false;
            let w352 := @RealTerm.scale 4 1;
            let w378 := start (stack (4 * R) (stack R (stack 1 (@Pack.Slots.nil 36))));
            let w380 := step (step w378);
            let w395 := @Rules.Scale.linear (4 * R) R false 4 0 (@Rules.Scale.left 4 R false 4 1
                (@Rules.Scale.nat 4));
            let w407 := @Rules.one_rule;
            let w424 := testLT (Pack.zeroM (Pack.Env.mk 128 (Pack.up 128 (Pack.up 128 1)) w196)) (plusW w210)
                w407;
            let w434 := Pack.zeroM (Pack.Env.mk 7228 (Pack.up 7228 (Pack.up 7228 (Pack.up 7228 (Pack.up 7228
                (Pack.up 7228 (Pack.up 7228 (Pack.up 7228 (Pack.up 7228 (Pack.up 7228 1))))))))) w66);
            let w435 := step (step w142);
            Classical.byContradiction (fun hB507 =>
            let w152b507 := @Asym.realNLe (1 + Real.exp (2 * R)) (Real.exp (4 * R)) hB507;
            let w153b507 := @chainWS w147 (Real.exp (4 * R)) (1 + Real.exp (2 * R)) (@RealTerm.weaken w147
                (Real.exp (4 * R)) w148.1) w152b507;
            let w402b507 := @liftLt false (Real.exp (4 * R)) (1 + Real.exp (2 * R)) w152b507 w148.1;
            let w422b507 := testLT (sM 31 (minusW w210)) (plusW (start w196)) (endLT (sP 31 (plusW w242))
                (minusW w240) 0 (sumW (testLT (sM 32 (minusW w242)) (plusW (step w240)) (@RealTerm.notLe (1 +
                Real.exp (2 * R)) w246 (@revLe (@RealTerm.le (1 + Real.exp (2 * R)) w246) w52 (@RealTerm.add w56
                (@RealTerm.scale 5 w55)) (@Rules.compareLe false false false 0 5 (1 + Real.exp (2 * R)) 1
                w153b507) (endLT (aP (plusW (step w296)) (sP 5 (plusW w296))) (minusW (start w264)) 9 (sumW
                (sumW (mulW 9 (testLE (minusW (step w296)) (Pack.zeroP w294) (@RealTerm.eqLe w56 w147 w305)))
                (mulW 4 (testLT (sM 10 (minusW w296)) (sP 7 (plusW w313)) (endLT (sP 10 (plusW w333)) (sM 7
                (minusW (step w333))) 9 (testLT (sM 100 (minusW w333)) (sP 70 (plusW (step w333))) w345.2)
                rfl)))) (sumW (mulW 9 (testLT (sM 4 (minusW w313)) (plusW (start w264)) (@chainWS w352 w54 w52
                (@chainWW w352 (4 * R) w54 (endLE (sP 4 (plusW w380)) (minusW w378) 0 (sumW (mulW 3 (testLE
                (minusW w380) (plusW (step w378)) hR)) (testRev (sM 4 (minusW (step w378))) (plusW w378) w395))
                rfl) (@RealTerm.eqGe w54 (4 * R) w148.2)) w402b507))) (mulW 4 (testLT (Pack.zeroM w294) (plusW
                w313) w407)))) rfl)))) (testEq (minusW (step w240)) (aP (plusW w242) (plusW w240)) w188)) rfl);
            endW (sumW (sumW (sumW (mulW 99 (testLE (minusW (start w66)) (aP w139 (sP 1 w144)) (@Rules.compareLe
                false false false 0 1 (1 + Real.exp (2 * R)) (Real.exp (2 * R)) w153b507 (endLE (plusW (step
                w174)) (sM 2 (minusW w174)) 0 (sumW (testEq (minusW (step w174)) (aP (plusW w184) (plusW w174))
                w188) (testLE (minusW w184) (plusW w174) (endLE (plusW w210) w212 0 (sumW w422b507 (mulW 29
                w424)) rfl))) rfl)))) (mulW 206 (testLT w434 (plusW (step w435)) w407))) (sumW (mulW 99 (testRev
                w434 (plusW w435) w305)) (sumW (mulW 2 (testLT (sM 69 (minusW (step w435))) (sP 100 w144)
                w345.1)) (mulW 99 (testRev (minusW w140) (plusW (step w140)) w148.2))))) (sumW (sumW (mulW 99
                (testRev (sM 4 (minusW w142)) (plusW w140) w395)) (mulW 199 (testEq (minusW (step w137)) (plusW
                w137) ((@Rules.exp_false (2 * R)).2)))) (sumW (mulW 199 (testEq (minusW w137) (sP 2 (plusW
                w142)) (@Rules.Scale.linear (2 * R) R false 2 0 (@Rules.Scale.left 2 R false 2 1
                (@Rules.Scale.nat 2))))) (sumW (mulW 99 (testLT (minusW (step w140)) (plusW (start w66))
                w402b507)) (mulW 99 (testLT (aM (minusW w435) (sM 4 (minusW (step w142)))) w139
                (@Rules.compareLt false false false 4 0 1 (Real.exp (2 * R)) w407 (endLT (sP 16 (plusW w210))
                w212 0 (sumW w422b507 (mulW 14 w424)) rfl)))))))) rfl))
  have hi (i : ℕ) (hi : i ∈ Finset.range s) : ‖(1 - p * X t) ^ i‖ ≤ exp (4 * R) ^ s := by
    refine (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg _) h _).trans ?_)
    exact pow_le_pow_right₀ (one_le_exp_iff.mpr (by positivity)) (Finset.mem_range.mp hi).le
  refine (norm_mul_le ..).trans ((mul_le_mul ((mul_X_bound ..).trans hq)
    (norm_sum_le_of_le _ hi) (norm_nonneg _) (exp_pos _).le).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact (
          let w101 := @Rules.L false R;
          let w105 := @Rules.L false ((Nat.cast s : ℝ));
          let w117 := @Rules.L false 1;
          let w141 := stack (@Rules.Scale.K false 32 1) (stack ((Nat.cast s : ℝ) * Rules.L false (Real.exp (4 *
              R))) (stack (2 * R) (stack w101 (stack (@Rules.L false (32 * (Nat.cast s : ℝ))) (stack (@Rules.L
              false (32 * (Nat.cast s : ℝ) * R)) (stack (@Rules.L false (Real.exp (4 * R) ^ s)) (stack w105
              (stack (J + 2 * R) (stack (32 * (Nat.cast s : ℝ) * R) (stack J (stack (@Rules.L false ((Nat.cast s
              : ℝ) * Real.exp (4 * R) ^ s)) (stack (@Rules.L false (Real.exp (J + 2 * R))) (stack (@Rules.L
              false (Real.exp (J + 2 * R) * ((Nat.cast s : ℝ) * Real.exp (4 * R) ^ s))) (stack (J + 32 *
              (Nat.cast s : ℝ) * R) (stack (@Rules.L false (Real.exp (J + 32 * (Nat.cast s : ℝ) * R))) (stack R
              (stack ((Nat.cast s : ℝ) * (4 * R)) (stack (@Rules.L false 2) (stack (R * (Nat.cast s : ℝ)) (stack
              (@Rules.Scale.K false 2 1) (stack w117 (stack 1 (@Pack.Slots.nil 117242624)))))))))))))))))))))));
          let w298 := step (start w141);
          let w300 := step (step w298);
          let w302 := step (step w300);
          let w306 := step (step w302);
          let w308 := step (step w306);
          let w311 := step (step w308);
          let w313 := step (step w311);
          let w315 := step (step w313);
          let w317 := step (step w315);
          let w319 := step (step w317);
          let w321 := step (step w319);
          let w323 := plusW (step w321);
          let w328 := @Rules.mul_rules false (32 * (Nat.cast s : ℝ)) R;
          let w338 := stack ((Nat.cast s : ℝ)) (stack (32 * (Nat.cast s : ℝ)) (@Pack.Slots.nil 132));
          let w350 := Pack.Env.mk 132 (Pack.up 132 (Pack.up 132 1)) w338;
          let w351 := Pack.zeroP w350;
          let w353 := step (start w338);
          let w357 := Pack.zeroM w350;
          let w358 := plusW (start w338);
          let w359 := @Rules.nat_rules s;
          let w368 := @Rules.Scale.left 32 ((Nat.cast s : ℝ)) false 32 1 (@Rules.Scale.nat 32);
          let w369 := @Rules.Scale.linear (32 * (Nat.cast s : ℝ)) ((Nat.cast s : ℝ)) false 32 0 w368;
          let w370 := testRev (sM 32 (minusW (start w338))) (plusW w353) w369;
          let w348 := @RealTerm.zero;
          let w373 := @Rules.one_rule;
          let w375 := @chainSW w348 1 R w373 hR;
          let w381 := Pack.zeroM (Pack.Env.mk 117242624 (Pack.up 117242624 (Pack.up 117242624 (Pack.up 117242624
              (Pack.up 117242624 (Pack.up 117242624 (Pack.up 117242624 (Pack.up 117242624 (Pack.up 117242624
              (Pack.up 117242624 (Pack.up 117242624 (Pack.up 117242624 (Pack.up 117242624 (Pack.up 117242624
              (Pack.up 117242624 (Pack.up 117242624 (Pack.up 117242624 (Pack.up 117242624 (Pack.up 117242624
              (Pack.up 117242624 (Pack.up 117242624 (Pack.up 117242624 (Pack.up 117242624 (Pack.up 117242624
              1))))))))))))))))))))))) w141);
          let w386 := @Rules.log_one_rule false;
          let w391 := minusW (step w321);
          let w401 := @Rules.exp_false (J + 32 * (Nat.cast s : ℝ) * R);
          let w418 := @Rules.exp_false (J + 2 * R);
          let w472 := @Monomial.Proof.single R;
          let w473 := @Monomial.Proof.single (32 * (Nat.cast s : ℝ));
          let w480 := @Monomial.Proof.join (R * (32 * (Nat.cast s : ℝ))) (32 * (Nat.cast s : ℝ) * R) (R * (32 *
              (Nat.cast s : ℝ) * 1)) (@Monomial.Proof.merge R (32 * (Nat.cast s : ℝ)) (R * 1) (32 * (Nat.cast s
              : ℝ) * 1) (R * (32 * (Nat.cast s : ℝ) * 1)) w472 w473 (@Monomial.Proof.takeL R 1 (32 * (Nat.cast s
              : ℝ) * 1) (32 * (Nat.cast s : ℝ) * 1) (@Monomial.Proof.left (32 * (Nat.cast s : ℝ) * 1))))
              (@Monomial.Proof.merge (32 * (Nat.cast s : ℝ)) R (32 * (Nat.cast s : ℝ) * 1) (R * 1) (R * (32 *
              (Nat.cast s : ℝ) * 1)) w473 w472 (@Monomial.Proof.takeR R (32 * (Nat.cast s : ℝ) * 1) 1 (32 *
              (Nat.cast s : ℝ) * 1) (@Monomial.Proof.right (32 * (Nat.cast s : ℝ) * 1))));
          let w489 := @Monomial.Proof.rfl' ((Nat.cast s : ℝ) * (4 * R));
          let w505 := @Monomial.Proof.single ((Nat.cast s : ℝ));
          let w522 := @liftLe false 1 R hR w373;
          let w546 := (((((@Rules.mul_rules false (Real.exp (J + 2 * R)) ((Nat.cast s : ℝ) * Real.exp (4 * R) ^
              s)).2).2).2).2).2;
          let w571 := @RealTerm.eqGe ((Nat.cast 0 : ℝ)) w348 (@Rules.Scale.zeroLinear ((Nat.cast 0 : ℝ)) 1 false
              1 (@Rules.Scale.nat 0));
          let w573 := @Asym.natLt 0 s hs;
          let w575 := @chainWS w348 ((Nat.cast 0 : ℝ)) ((Nat.cast s : ℝ)) w571 w573.1;
          let w621 := @Rules.L false (R * (Nat.cast s : ℝ));
          let w622 := @Rules.mul_rules false R ((Nat.cast s : ℝ));
          let w623 := w622.1 w375 w575;
          let w630 := @Pack.Slots.nil 12;
          let w633 := stack w101 (stack w621 (stack w105 w630));
          let w646 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w633;
          let w649 := step (start w633);
          let w651 := Pack.zeroM w646;
          let w653 := @RealTerm.eqGe w117 w348 w386;
          let w717 := start (stack ((Nat.cast s : ℝ)) (stack (32 * (Nat.cast s : ℝ)) (stack 1 (@Pack.Slots.nil
              260))));
          let w719 := step (step w717);
          let w727 := stack ((Nat.cast s : ℝ)) (stack ((Nat.cast 0 : ℝ)) (stack 1 w630));
          let w733 := step (start w727);
          Classical.byContradiction (fun hB767 =>
          let w528b767 := @Asym.realNLe (Real.exp (J + 2 * R) * ((Nat.cast s : ℝ) * Real.exp (4 * R) ^ s))
              (Real.exp (J + 32 * (Nat.cast s : ℝ) * R)) hB767;
          let w553b767 := @chainWS w348 (Real.exp (J + 32 * (Nat.cast s : ℝ) * R)) (Real.exp (J + 2 * R) *
              ((Nat.cast s : ℝ) * Real.exp (4 * R) ^ s)) (@RealTerm.weaken w348 (Real.exp (J + 32 * (Nat.cast s
              : ℝ) * R)) w401.1) w528b767;
          endW (sumW (sumW (sumW (sumW (mulW 4 (testLT (sM 65536 (minusW w302)) (aP (plusW w308) (sP 1048576
              w323)) (((@Rules.log_rules false (32 * (Nat.cast s : ℝ) * R)).2).1 (w328.2.2.2.2.1 (endLE w351
              (minusW w353) 0 (sumW (mulW 31 (testLE w357 w358 w359.1)) w370) rfl) (@RealTerm.weaken w348 R
              w375))))) (mulW 4407135 (testLT w381 w323 w373))) (sumW (mulW 327679 (testRev w381 (plusW w321)
              w386)) (sumW (mulW 16383 (testLT (sM 69 w391) (sP 100 (plusW (step w317)))
              @Rules.log_two_false.1)) (mulW 327679 (testRev (minusW (step w313)) (plusW w315) w401.2))))) (sumW
              (sumW (mulW 327679 (testRev (aM (minusW (step w308)) (minusW w308)) (plusW (step w313))
              (@Rules.add_rule J (32 * (Nat.cast s : ℝ) * R)))) (sumW (mulW 327679 (testEq (minusW (step w311))
              (plusW (step w306)) w418.2)) (mulW 327679 (testEq (minusW (step w306)) (aP (plusW (step w308))
              (plusW (step w298))) (@Rules.add_rule J (2 * R)))))) (sumW (mulW 327679 (testEq (minusW (step
              w302)) (plusW w298) ((((@Rules.pow_rules false (Real.exp (4 * R)) s).2).2).1))) (sumW (mulW 327679
              (testEq (minusW (step w298)) (sP 2 (plusW (step w315))) (@Rules.Scale.linear (2 * R) R false 2 0
              (@Rules.Scale.left 2 R false 2 1 (@Rules.Scale.nat 2))))) (mulW 327679 (testRev (sM 5 (minusW
              (step w319))) (plusW (start w141)) (@Rules.Scale.Kpower false 32 5 2 rfl))))))) (sumW (sumW (sumW
              (mulW 1638399 (testRev (minusW (step w317)) (plusW (step w319)) (@Rules.Scale.K2 false))) (sumW
              (mulW 307194 (testRev (sM 32 (minusW w319)) (plusW w308) (@Monomial.Proof.dist R (32 * (Nat.cast s
              : ℝ)) (@RealTerm.scale 32 ((Nat.cast s : ℝ))) (32 * (Nat.cast s : ℝ) * R) (@RealTerm.scale 32 (R *
              (Nat.cast s : ℝ))) w480 (@Monomial.Proof.scale R 32 ((Nat.cast s : ℝ)) (R * (Nat.cast s : ℝ))
              (@Monomial.Proof.rfl' (R * (Nat.cast s : ℝ)))) w369))) (mulW 327679 (testEq (minusW w298) (plusW
              w317) (@Monomial.Proof.dist ((Nat.cast s : ℝ)) (@Rules.L false (Real.exp (4 * R))) (4 * R)
              ((Nat.cast s : ℝ) * Rules.L false (Real.exp (4 * R))) ((Nat.cast s : ℝ) * (4 * R))
              (@Monomial.Proof.rfl' ((Nat.cast s : ℝ) * Rules.L false (Real.exp (4 * R)))) w489
              ((@Rules.exp_false (4 * R)).2)))))) (sumW (mulW 327679 (testEq (minusW w317) (sP 4 (plusW w319))
              (@Monomial.Proof.dist ((Nat.cast s : ℝ)) (4 * R) (@RealTerm.scale 4 R) ((Nat.cast s : ℝ) * (4 *
              R)) (@RealTerm.scale 4 (R * (Nat.cast s : ℝ))) w489 (@Monomial.Proof.scale ((Nat.cast s : ℝ)) 4 R
              (R * (Nat.cast s : ℝ)) (@Monomial.Proof.join ((Nat.cast s : ℝ) * R) (R * (Nat.cast s : ℝ)) (R *
              ((Nat.cast s : ℝ) * 1)) (@Monomial.Proof.merge ((Nat.cast s : ℝ)) R ((Nat.cast s : ℝ) * 1) (R * 1)
              (R * ((Nat.cast s : ℝ) * 1)) w505 w472 (@Monomial.Proof.takeR R ((Nat.cast s : ℝ) * 1) 1
              ((Nat.cast s : ℝ) * 1) (@Monomial.Proof.right ((Nat.cast s : ℝ) * 1)))) (@Monomial.Proof.merge R
              ((Nat.cast s : ℝ)) (R * 1) ((Nat.cast s : ℝ) * 1) (R * ((Nat.cast s : ℝ) * 1)) w472 w505
              (@Monomial.Proof.takeL R 1 ((Nat.cast s : ℝ) * 1) ((Nat.cast s : ℝ) * 1) (@Monomial.Proof.left
              ((Nat.cast s : ℝ) * 1)))))) (@Rules.Scale.linear (4 * R) R false 4 0 (@Rules.Scale.left 4 R false
              4 1 (@Rules.Scale.nat 4)))))) (sumW (mulW 327679 (testLE (minusW w321) (plusW w300) w522)) (mulW
              327679 (testLT (minusW w315) (plusW w313) (@liftLt false (Real.exp (J + 32 * (Nat.cast s : ℝ) *
              R)) (Real.exp (J + 2 * R) * ((Nat.cast s : ℝ) * Real.exp (4 * R) ^ s)) w528b767 w401.1)))))) (sumW
              (sumW (mulW 327679 (testEq (minusW w313) (aP (plusW (step w311)) (plusW w311)) (w546.2.2.2.2.2.1
              w553b767))) (sumW (mulW 327679 (testRev (aM (minusW (step w300)) (minusW w300)) (plusW w302)
              (w328.2.2.2.2.2.2.2.2.2.2.1 (w328.1 (endLT w351 (minusW w353) 0 (sumW (mulW 31 (testLT w357 w358
              w575)) w370) rfl) w375)))) (mulW 327679 (testRev (aM (minusW w306) (minusW (start w141))) (plusW
              (step w300)) ((@Rules.Scale.lift false (32 * (Nat.cast s : ℝ)) ((Nat.cast s : ℝ)) false 32 1 w368
              rfl).1 w575))))) (sumW (mulW 327679 (testEq (minusW w311) (aP (plusW w306) (plusW (step w302)))
              ((((((((((((@Rules.mul_rules false ((Nat.cast s : ℝ)) (Real.exp (4 * R) ^
              s)).2).2).2).2).2).2).2).2).2).2).1 (@RealTerm.notLe ((Nat.cast s : ℝ) * Real.exp (4 * R) ^ s)
              w348 (@revLe (@RealTerm.le ((Nat.cast s : ℝ) * Real.exp (4 * R) ^ s) w348) (Real.exp (J + 2 * R) *
              ((Nat.cast s : ℝ) * Real.exp (4 * R) ^ s)) w348 (w546.1 (@RealTerm.weaken w348 (Real.exp (J + 2 *
              R)) w418.1)) w553b767))))) (sumW (mulW 8519519 (testLE w391 (plusW w319) (@RealTerm.notLt (R *
              (Nat.cast s : ℝ)) 1 (@revLt (@RealTerm.lt (R * (Nat.cast s : ℝ)) 1) w621 w117 (@Rules.compareLt
              false false false 0 0 (R * (Nat.cast s : ℝ)) 1 w623) (@chainWW w117 w348 w621 (@RealTerm.eqLe w117
              w348 w386) (endLE (Pack.zeroP w646) (minusW w649) 0 (sumW (testLE w651 (plusW (start w633))
              (@chainWW w348 w117 w101 w653 w522)) (sumW (testLE w651 (plusW (step w649)) (@chainWW w348 w117
              w105 w653 (@liftLe false 1 ((Nat.cast s : ℝ)) (w359.2 w575) w373))) (testRev (aM (minusW (start
              w633)) (minusW (step w649))) (plusW w649) (w622.2.2.2.2.2.2.2.2.2.2.1 w623)))) rfl)))))) (mulW
              20479 (testLE (sM 32 (minusW (step w315))) (plusW w308) (@Project.posLe R (@RealTerm.scale 32 1)
              (32 * (Nat.cast s : ℝ)) (@RealTerm.scale 32 R) (32 * (Nat.cast s : ℝ) * R) (@Monomial.Proof.scale
              R 32 1 R (@Monomial.Proof.join (R * 1) R (R * 1) (@Monomial.Proof.merge R 1 (R * 1) 1 (R * 1) w472
              (@Monomial.Proof.rfl' 1) (@Monomial.Proof.right (R * 1))) w472)) w480 w375 (endLE (sP 32 (plusW
              w719)) (minusW (step w717)) 0 (sumW (mulW 31 (testLE (minusW w719) (plusW w717) (endLE (plusW
              (step w733)) (minusW (start w727)) 0 (sumW (testLE (Pack.zeroM (Pack.Env.mk 12 (Pack.up 12
              (Pack.up 12 (Pack.up 12 1))) w727)) (plusW w733) w571) (testLE (aM (minusW w733) (minusW (step
              w733))) (plusW (start w727)) w573.2)) rfl))) (testRev (sM 32 (minusW w717)) (plusW (step w717))
              w369)) rfl))))))))) rfl))

lemma hasse_of_trunc [DecidableEq κ] {K : Type*} [CommRing K] {a : κ → K} {y : K}
    {p : MvPolynomial κ ℤ} (hs : 0 < s) (h : trunc s (expandAt a p) = trunc s (C y))
    (α : κ →₀ ℕ) (hα : α.degree < s) :
    eval₂Hom (Int.castRingHom K) a (hasse α p) = if α = 0 then y else 0 := by
  rw [trunc_eq_iff hs] at h
  have hh : coeff α (expandAt a p) = coeff α (C y) := congrFun h ⟨α, by omega⟩
  rw [expandAt_apply, coeff_translate, hasse_map, eval_map, coeff_C_apply] at hh
  simpa only [eq_comm (a := 0) (b := α)] using! hh

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Adding the reciprocal variable. -/
lemma encoded_of_quotient {ℓ : ℕ} {L : Type} [Field L] [NumberField L]
    {b : Fin ℓ → 𝓞 L} {y : 𝓞 L} {P Q : MvPolynomial (Fin ℓ) ℤ}
    (hs : 0 < s) (hM : 1 ≤ M) (hR : M ≤ R)
    (hb : ∀ i (v : InfinitePlace L), v (b i : L) ≤ exp R)
    (hP : Modest b M (2 * R) P) (hQ : Modest b M (J + 2 * R) Q)
    (hne : constantCoeff (expandAt b P) ≠ 0)
    (hj : jetAt s b Q = y • jetAt s b P)
    {B : ℝ} (hB : (1024 : ℝ) * (s : ℝ) ^ 2 * M * R ≤ B) :
    Encoded s (ℓ + 1) y J B := by
  let d := constantCoeff (expandAt b P)
  let f := algebraMap (𝓞 L) L
  have hd : f d ≠ 0 := by
    intro h
    exact hne (Subtype.ext h)
  let a : Fin (ℓ + 1) → L := Fin.cons (f d)⁻¹ (f ∘ b)
  have ha i : a (Fin.succ i) = f (b i) := by simp [a]
  have ha0 : a 0 = (f d)⁻¹ := by simp [a]
  let P' := rename Fin.succ P
  let Q' := rename Fin.succ Q

  let D := (M + 1) + s * (M + 1)
  let H := 32 * s * R
  have hD : s ≤ D := Nat.le_add_left_of_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hs' : 1 + (D : ℝ) ≤ H := by exact (
          let w73 := stack ((Nat.cast (M + 1 + s * (M + 1)) : ℝ)) (stack (1 + (Nat.cast (M + 1 + s * (M + 1)) :
              ℝ)) (stack (32 * (Nat.cast s : ℝ) * R) (stack (R * (Nat.cast s : ℝ)) (stack R (stack ((Nat.cast M
              : ℝ)) (stack ((Nat.cast 1 : ℝ)) (stack ((Nat.cast s : ℝ)) (stack ((Nat.cast s : ℝ) * (Nat.cast (M
              + 1) : ℝ)) (stack ((Nat.cast (s * (M + 1)) : ℝ)) (stack ((Nat.cast (M + 1) : ℝ)) (stack 1
              (@Pack.Slots.nil 5504))))))))))));
          let w158 := step (start w73);
          let w160 := step (step w158);
          let w162 := step (step w160);
          let w164 := step (step w162);
          let w171 := @Monomial.Proof.rfl' ((Nat.cast s : ℝ) * (Nat.cast (M + 1) : ℝ));
          let w173 := @Monomial.Proof.single ((Nat.cast s : ℝ));
          let w174 := @Monomial.Proof.rfl' 1;
          let w177 := @Monomial.Proof.join ((Nat.cast s : ℝ) * 1) ((Nat.cast s : ℝ)) ((Nat.cast s : ℝ) * 1)
              (@Monomial.Proof.merge ((Nat.cast s : ℝ)) 1 ((Nat.cast s : ℝ) * 1) 1 ((Nat.cast s : ℝ) * 1) w173
              w174 (@Monomial.Proof.right ((Nat.cast s : ℝ) * 1))) w173;
          let w181 := @Monomial.Proof.single R;
          let w185 := @Monomial.Proof.right (R * 1);
          let w190 := @RealTerm.zero;
          let w196 := @RealTerm.eqGe ((Nat.cast 0 : ℝ)) w190 (@Rules.Scale.zeroLinear ((Nat.cast 0 : ℝ)) 1 false
              1 (@Rules.Scale.nat 0));
          let w198 := @Asym.natLt 0 s hs;
          let w200 := @chainWS w190 ((Nat.cast 0 : ℝ)) ((Nat.cast s : ℝ)) w196 w198.1;
          let w211 := stack ((Nat.cast M : ℝ)) (stack ((Nat.cast 1 : ℝ)) (stack ((Nat.cast (M + 1) : ℝ)) (stack
              1 (@Pack.Slots.nil 20))));
          let w230 := start (stack R w211);
          let w232 := step (step w230);
          let w236 := step (step w232);
          let w249 := @Rules.Scale.linear ((Nat.cast 1 : ℝ)) 1 false 1 0 (@Rules.Scale.nat 1);
          let w256 := @Rules.nat_add M 1;
          let w265 := step (step w164);
          let w267 := step (step w265);
          let w269 := @Rules.one_rule;
          let w312 := plusW (step w164);
          let w321 := plusW (step w158);
          let w326 := @Monomial.Proof.single (32 * (Nat.cast s : ℝ));
          let w333 := @Monomial.Proof.join (R * (32 * (Nat.cast s : ℝ))) (32 * (Nat.cast s : ℝ) * R) (R * (32 *
              (Nat.cast s : ℝ) * 1)) (@Monomial.Proof.merge R (32 * (Nat.cast s : ℝ)) (R * 1) (32 * (Nat.cast s
              : ℝ) * 1) (R * (32 * (Nat.cast s : ℝ) * 1)) w181 w326 (@Monomial.Proof.takeL R 1 (32 * (Nat.cast s
              : ℝ) * 1) (32 * (Nat.cast s : ℝ) * 1) (@Monomial.Proof.left (32 * (Nat.cast s : ℝ) * 1))))
              (@Monomial.Proof.merge (32 * (Nat.cast s : ℝ)) R (32 * (Nat.cast s : ℝ) * 1) (R * 1) (R * (32 *
              (Nat.cast s : ℝ) * 1)) w326 w181 (@Monomial.Proof.takeR R (32 * (Nat.cast s : ℝ) * 1) 1 (32 *
              (Nat.cast s : ℝ) * 1) (@Monomial.Proof.right (32 * (Nat.cast s : ℝ) * 1))));
          let w337 := @Rules.Scale.left 32 ((Nat.cast s : ℝ)) false 32 1 (@Rules.Scale.nat 32);
          let w338 := @Rules.Scale.linear (32 * (Nat.cast s : ℝ)) ((Nat.cast s : ℝ)) false 32 0 w337;
          let w342 := @RealTerm.scale 32 1;
          let w346 := @Rules.L true (32 * (Nat.cast s : ℝ) * R);
          let w347 := @Rules.L true 1;
          let w353 := @Rules.L true 2;
          let w356 := @Rules.mul_rules true (32 * (Nat.cast s : ℝ)) R;
          let w362 := stack (32 * (Nat.cast s : ℝ)) (stack ((Nat.cast s : ℝ)) (@Pack.Slots.nil 132));
          let w372 := Pack.Env.mk 132 (Pack.up 132 (Pack.up 132 1)) w362;
          let w377 := step (start w362);
          let w387 := @RealTerm.eqGe ((Nat.cast 1 : ℝ)) 1 w249;
          let w388 := @chainSW w190 1 ((Nat.cast 1 : ℝ)) w269 w387;
          let w390 := @Asym.natLe 1 M hM;
          let w391 := @chainSW w190 ((Nat.cast 1 : ℝ)) ((Nat.cast M : ℝ)) w388 w390;
          let w392 := @chainSW w190 ((Nat.cast M : ℝ)) R w391 hR;
          let w393 := w356.1 (endLT (Pack.zeroP w372) (minusW (start w362)) 0 (sumW (mulW 31 (testLT (Pack.zeroM
              w372) (plusW w377) w200)) (testRev (sM 32 (minusW w377)) (plusW (start w362)) w338)) rfl) w392;
          let w404 := stack w346 (stack w353 (stack w347 (stack 1 (@Pack.Slots.nil 48))));
          let w426 := step (start w404);
          let w435 := @Rules.log_one_rule true;
          let w439 := step (step w426);
          let w442 := @Rules.Scale.linear w353 1 false 1 0 @Rules.Scale.logTwo;
          let w454 := @Rules.L true R;
          let w455 := @Rules.L true (32 * (Nat.cast s : ℝ));
          let w457 := stack 1 (@Pack.Slots.nil 32);
          let w460 := stack w454 (stack w455 (stack w346 w457));
          let w479 := step (start w460);
          let w481 := step (step w479);
          let w488 := @Rules.Scale.K true 32 1;
          let w489 := @Rules.L true ((Nat.cast s : ℝ));
          let w492 := stack w455 (stack w488 (stack w489 w457));
          let w500 := step (start w492);
          let w502 := step (step w500);
          let w508 := @RealTerm.eqGe w347 w190 w435;
          let w521 := @Rules.Scale.K true 2 1;
          let w539 := start (stack w521 (stack w488 (stack 1 (@Pack.Slots.nil 44))));
          let w541 := step (step w539);
          let w576 := @Rules.L true ((Nat.cast M : ℝ));
          let w577 := @Rules.L true ((Nat.cast 1 : ℝ));
          let w637 := step (start w211);
          let w639 := step (step w637);
          let w687 := start (stack (32 * (Nat.cast s : ℝ)) (stack ((Nat.cast s : ℝ)) (stack 1 (@Pack.Slots.nil
              260))));
          let w689 := step (step w687);
          let w702 := stack ((Nat.cast s : ℝ)) (stack ((Nat.cast 0 : ℝ)) (stack 1 (@Pack.Slots.nil 12)));
          let w714 := step (start w702);
          Classical.byContradiction (fun hB746 => endW (sumW (sumW (sumW (mulW 63 (testLE (minusW (step w164))
              (aP (plusW w164) (plusW w160)) (@Project.posLe ((Nat.cast s : ℝ)) ((Nat.cast (M + 1) : ℝ))
              (@RealTerm.add 1 R) ((Nat.cast s : ℝ) * (Nat.cast (M + 1) : ℝ)) (@RealTerm.add ((Nat.cast s : ℝ))
              (R * (Nat.cast s : ℝ))) w171 (@Monomial.Proof.add ((Nat.cast s : ℝ)) 1 R ((Nat.cast s : ℝ)) (R *
              (Nat.cast s : ℝ)) w177 (@Monomial.Proof.join ((Nat.cast s : ℝ) * R) (R * (Nat.cast s : ℝ))
              ((Nat.cast s : ℝ) * (R * 1)) (@Monomial.Proof.merge ((Nat.cast s : ℝ)) R ((Nat.cast s : ℝ) * 1) (R
              * 1) ((Nat.cast s : ℝ) * (R * 1)) w173 w181 (@Monomial.Proof.takeL ((Nat.cast s : ℝ)) 1 (R * 1) (R
              * 1) (@Monomial.Proof.left (R * 1)))) (@Monomial.Proof.merge R ((Nat.cast s : ℝ)) (R * 1)
              ((Nat.cast s : ℝ) * 1) ((Nat.cast s : ℝ) * (R * 1)) w181 w173 (@Monomial.Proof.takeR ((Nat.cast s
              : ℝ)) (R * 1) 1 (R * 1) w185)))) w200 (endLE (plusW (step w232)) (aM (minusW w236) (minusW w230))
              0 (sumW (testLE (minusW (step w230)) (plusW w230) hR) (sumW (testEq (minusW w232) (plusW w236)
              w249) (testEq (minusW (step w232)) (aP (plusW (step w230)) (plusW w232)) w256))) rfl)))) (sumW
              (mulW 863 (testLT (Pack.zeroM (Pack.Env.mk 5504 (Pack.up 5504 (Pack.up 5504 (Pack.up 5504 (Pack.up
              5504 (Pack.up 5504 (Pack.up 5504 (Pack.up 5504 (Pack.up 5504 (Pack.up 5504 (Pack.up 5504 (Pack.up
              5504 (Pack.up 5504 1)))))))))))) w73)) (plusW w267) w269)) (mulW 31 (testLE (minusW w162) (plusW
              (step w160)) hR)))) (sumW (mulW 31 (testLT (minusW (step w158)) (plusW w158) (@Asym.realNLe (1 +
              (Nat.cast (M + 1 + s * (M + 1)) : ℝ)) (32 * (Nat.cast s : ℝ) * R) hB746))) (sumW (mulW 31 (testEq
              (minusW (step w162)) (plusW w267) w249)) (mulW 31 (testEq (minusW w158) (aP (plusW w267) (plusW
              (start w73))) (@Rules.add_rule 1 ((Nat.cast (M + 1 + s * (M + 1)) : ℝ)))))))) (sumW (sumW (mulW 31
              (testEq (minusW (start w73)) (aP (plusW (step w265)) (plusW w265)) (@Rules.nat_add (M + 1) (s * (M
              + 1))))) (sumW (mulW 31 (testEq (minusW (step w265)) (aP (plusW w162) (plusW (step w162))) w256))
              (mulW 31 (testEq (minusW w265) w312 (@Rules.nat_mul s (M + 1)))))) (sumW (sumW (mulW 1 (testRev
              (sM 32 (minusW w160)) w321 (@Monomial.Proof.dist R (32 * (Nat.cast s : ℝ)) (@RealTerm.scale 32
              ((Nat.cast s : ℝ))) (32 * (Nat.cast s : ℝ) * R) (@RealTerm.scale 32 (R * (Nat.cast s : ℝ))) w333
              (@Monomial.Proof.scale R 32 ((Nat.cast s : ℝ)) (R * (Nat.cast s : ℝ)) (@Monomial.Proof.rfl' (R *
              (Nat.cast s : ℝ)))) w338))) (mulW 28 (testLE (sM 32 (minusW w267)) w321 (@RealTerm.notLt (32 *
              (Nat.cast s : ℝ) * R) w342 (@revLt (@RealTerm.lt (32 * (Nat.cast s : ℝ) * R) w342) w346
              (@RealTerm.add w347 (@RealTerm.scale 5 w353)) (@Rules.compareLt true false false 0 5 (32 *
              (Nat.cast s : ℝ) * R) 1 w393) (endLE (aP (plusW (step w426)) (sP 5 (plusW w426))) (minusW (start
              w404)) 0 (sumW (testLE (minusW (step w426)) (Pack.zeroP (Pack.Env.mk 48 (Pack.up 48 (Pack.up 48
              (Pack.up 48 (Pack.up 48 1)))) w404)) (@RealTerm.eqLe w347 w190 w435)) (sumW (mulW 4 (testLE
              (minusW w426) (plusW w439) (@RealTerm.eqLe w353 1 w442))) (testLE (sM 5 (minusW w439)) (plusW
              (start w404)) (endLE (sP 5 (plusW w481)) (minusW (step w479)) 0 (sumW (testLE (sM 5 (minusW w481))
              (plusW w479) (endLE (sP 5 (plusW w502)) (minusW (start w492)) 0 (sumW (testLE (Pack.zeroM
              (Pack.Env.mk 32 (Pack.up 32 (Pack.up 32 (Pack.up 32 (Pack.up 32 1)))) w492)) (plusW (step w500))
              (@chainWW w190 w347 w489 w508 (@liftLe true 1 ((Nat.cast s : ℝ)) ((@Rules.nat_rules s).2 w200)
              w269))) (sumW (testLE (sM 5 (minusW w502)) (plusW w500) (endLE (sP 5 (plusW w541)) (minusW (step
              w539)) 0 (sumW (mulW 4 (testLE (minusW w541) (plusW w539) (@chainWW 1 w353 w521 (@RealTerm.eqGe
              w353 1 w442) (@RealTerm.eqGe w521 w353 (@Rules.Scale.K2 true))))) (testRev (sM 5 (minusW w539))
              (plusW (step w539)) (@Rules.Scale.Kpower true 32 5 2 rfl))) rfl)) (testRev (aM (minusW (step
              w500)) (minusW w500)) (plusW (start w492)) ((@Rules.Scale.lift true (32 * (Nat.cast s : ℝ))
              ((Nat.cast s : ℝ)) false 32 1 w337 rfl).1 w200)))) rfl)) (sumW (testLE (Pack.zeroM (Pack.Env.mk 32
              (Pack.up 32 (Pack.up 32 (Pack.up 32 (Pack.up 32 1)))) w460)) (plusW (start w460)) (@chainWW w190
              w576 w454 (@chainWW w190 w577 w576 (@chainWW w190 w347 w577 w508 (@RealTerm.eqGe w577 w347
              (@Rules.compareEq true ((Nat.cast 1 : ℝ)) 1 w249))) (@liftLe true ((Nat.cast 1 : ℝ)) ((Nat.cast M
              : ℝ)) w390 w388)) (@liftLe true ((Nat.cast M : ℝ)) R hR w391))) (testRev (aM (minusW w479) (minusW
              (start w460))) (plusW (step w479)) (w356.2.2.2.2.2.2.2.2.2.2.1 w393)))) rfl)))) rfl)))))) (sumW
              (mulW 31 (testLE (sM 2 (minusW w164)) w312 (@Project.posLe ((Nat.cast s : ℝ)) (@RealTerm.scale 2
              1) ((Nat.cast (M + 1) : ℝ)) (@RealTerm.scale 2 ((Nat.cast s : ℝ))) ((Nat.cast s : ℝ) * (Nat.cast
              (M + 1) : ℝ)) (@Monomial.Proof.scale ((Nat.cast s : ℝ)) 2 1 ((Nat.cast s : ℝ)) w177) w171 w200
              (endLE (sP 2 (plusW w639)) (minusW (step w637)) 0 (sumW (testLE (minusW w639) (plusW (start w211))
              (@chainWW 1 ((Nat.cast 1 : ℝ)) ((Nat.cast M : ℝ)) w387 w390)) (sumW (testLE (minusW w639) (plusW
              w637) w387) (testRev (aM (minusW (start w211)) (minusW w637)) (plusW (step w637)) w256))) rfl))))
              (testLE (sM 32 (minusW (step w160))) w321 (@Project.posLe R w342 (32 * (Nat.cast s : ℝ))
              (@RealTerm.scale 32 R) (32 * (Nat.cast s : ℝ) * R) (@Monomial.Proof.scale R 32 1 R
              (@Monomial.Proof.join (R * 1) R (R * 1) (@Monomial.Proof.merge R 1 (R * 1) 1 (R * 1) w181 w174
              w185) w181)) w333 w392 (endLE (sP 32 (plusW w689)) (minusW w687) 0 (sumW (mulW 31 (testLE (minusW
              w689) (plusW (step w687)) (endLE (plusW (step w714)) (minusW (start w702)) 0 (sumW (testLE
              (Pack.zeroM (Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w702)) (plusW w714) w196)
              (testLE (aM (minusW w714) (minusW (step w714))) (plusW (start w702)) w198.2)) rfl))) (testRev (sM
              32 (minusW (step w687))) (plusW w687) w338)) rfl))))))) rfl))
  have hc : D * H ≤ B := by exact (
          let w60 := @Rules.Scale.K true 1024 1;
          let w69 := @Rules.L true ((Nat.cast s : ℝ) ^ 2);
          let w70 := @Rules.L true (32 * (Nat.cast s : ℝ));
          let w72 := @Rules.L true ((Nat.cast M : ℝ));
          let w84 := @Rules.L true (1024 * (Nat.cast s : ℝ) ^ 2);
          let w85 := @Rules.L true B;
          let w86 := @Rules.L true (32 * (Nat.cast s : ℝ) * R);
          let w87 := @Rules.L true ((Nat.cast (M + 1 + s * (M + 1)) : ℝ));
          let w88 := @Rules.L true ((Nat.cast (M + 1 + s * (M + 1)) : ℝ) * (32 * (Nat.cast s : ℝ) * R));
          let w89 := @Rules.L true R;
          let w91 := @Rules.L true (1024 * (Nat.cast s : ℝ) ^ 2 * (Nat.cast M : ℝ));
          let w93 := @Rules.L true (1024 * (Nat.cast s : ℝ) ^ 2 * (Nat.cast M : ℝ) * R);
          let w95 := @Rules.L true ((Nat.cast (M + 1) : ℝ));
          let w103 := @Rules.L true 2;
          let w104 := @Rules.Scale.K true 2 1;
          let w105 := @Rules.Scale.K true 32 1;
          let w113 := stack (@Rules.L true ((Nat.cast s : ℝ))) (stack 1 (@Pack.Slots.nil 140));
          let w130 := stack w60 (stack w69 (stack w70 (stack w72 (stack w84 (stack w85 (stack w86 (stack w87
              (stack w88 (stack w89 (stack w91 (stack w93 (stack w95 (stack w103 (stack w104 (stack w105 (stack
              (@Rules.L true 1) w113))))))))))))))));
          let w229 := step (start w130);
          let w231 := step (step w229);
          let w233 := step (step w231);
          let w235 := step (step w233);
          let w237 := step (step w235);
          let w239 := step (step w237);
          let w243 := step (step w239);
          let w245 := sP 1 (plusW w243);
          let w252 := @Pack.Slots.nil 12;
          let w255 := stack ((Nat.cast (M + 1) : ℝ)) (stack ((Nat.cast M : ℝ)) (stack ((Nat.cast 1 : ℝ)) w252));
          let w269 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w255;
          let w275 := Pack.zeroM w269;
          let w276 := step (start w255);
          let w267 := @RealTerm.zero;
          let w283 := @Rules.one_rule;
          let w287 := @chainSW w267 1 ((Nat.cast 1 : ℝ)) w283 (@RealTerm.eqGe ((Nat.cast 1 : ℝ)) 1
              (@Rules.Scale.linear ((Nat.cast 1 : ℝ)) 1 false 1 0 (@Rules.Scale.nat 1)));
          let w294 := @Rules.nat_add M 1;
          let w298 := endLT (Pack.zeroP w269) (minusW (start w255)) 0 (sumW (testLE w275 (plusW w276)
              ((@Rules.nat_rules M).1)) (sumW (testLT w275 (plusW (step w276)) w287) (testRev (aM (minusW w276)
              (minusW (step w276))) (plusW (start w255)) w294))) rfl;
          let w319 := start (stack ((Nat.cast (M + 1) : ℝ)) (stack ((Nat.cast M : ℝ)) (stack ((Nat.cast 1 : ℝ))
              (@Pack.Slots.nil 16))));
          let w326 := plusW (step w319);
          let w327 := step (step w319);
          let w333 := @Asym.natLe 1 M hM;
          let w337 := @Rules.compareLe true false false 0 1 ((Nat.cast (M + 1) : ℝ)) ((Nat.cast M : ℝ)) w298
              (endLE (plusW w319) (sM 2 (minusW (step w319))) 0 (sumW (testEq (minusW w319) (aP w326 (plusW
              w327)) w294) (testLE (minusW w327) w326 w333)) rfl);
          let w339 := Pack.zeroM (Pack.Env.mk 140 (Pack.up 140 (Pack.up 140 (Pack.up 140 (Pack.up 140 (Pack.up
              140 (Pack.up 140 (Pack.up 140 (Pack.up 140 (Pack.up 140 (Pack.up 140 (Pack.up 140 (Pack.up 140
              (Pack.up 140 (Pack.up 140 (Pack.up 140 (Pack.up 140 (Pack.up 140 (Pack.up 140 (Pack.up 140
              1))))))))))))))))))) w130);
          let w341 := step (step w243);
          let w343 := step (step w341);
          let w354 := @Rules.Scale.linear w103 1 false 1 0 @Rules.Scale.logTwo;
          let w364 := (@Rules.npowLit true ((Nat.cast s : ℝ)) 2 rfl).2;
          let w372 := @Rules.Scale.Kpower true 1024 10 2 rfl;
          let w377 := plusW (step w243);
          let w379 := @Rules.Scale.Kpower true 32 5 2 rfl;
          let w382 := @Rules.Scale.K2 true;
          let w391 := @Rules.Scale.left 32 ((Nat.cast s : ℝ)) false 32 1 (@Rules.Scale.nat 32);
          let w400 := @chainWS w267 ((Nat.cast 0 : ℝ)) ((Nat.cast s : ℝ)) (@RealTerm.eqGe ((Nat.cast 0 : ℝ))
              w267 (@Rules.Scale.zeroLinear ((Nat.cast 0 : ℝ)) 1 false 1 (@Rules.Scale.nat 0))) ((@Asym.natLt 0
              s hs).1);
          let w401 := (@Rules.Scale.lift true (32 * (Nat.cast s : ℝ)) ((Nat.cast s : ℝ)) false 32 1 w391 rfl).1
              w400;
          let w412 := @Rules.mul_rules true (32 * (Nat.cast s : ℝ)) R;
          let w428 := stack (32 * (Nat.cast s : ℝ)) (stack ((Nat.cast s : ℝ)) (@Pack.Slots.nil 132));
          let w439 := Pack.Env.mk 132 (Pack.up 132 (Pack.up 132 1)) w428;
          let w444 := step (start w428);
          let w456 := @chainSW w267 ((Nat.cast 1 : ℝ)) ((Nat.cast M : ℝ)) w287 w333;
          let w458 := @chainSW w267 ((Nat.cast M : ℝ)) R w456 hR;
          let w459 := w412.1 (endLT (Pack.zeroP w439) (minusW (start w428)) 0 (sumW (mulW 31 (testLT (Pack.zeroM
              w439) (plusW w444) w400)) (testRev (sM 32 (minusW w444)) (plusW (start w428)) (@Rules.Scale.linear
              (32 * (Nat.cast s : ℝ)) ((Nat.cast s : ℝ)) false 32 0 w391))) rfl) w458;
          let w460 := w412.2.2.2.2.2.2.2.2.2.2.1 w459;
          let w468 := @Rules.Scale.left 1024 ((Nat.cast s : ℝ) ^ 2) false 1024 1 (@Rules.Scale.nat 1024);
          let w471 := (@Rules.Scale.lift true (1024 * (Nat.cast s : ℝ) ^ 2) ((Nat.cast s : ℝ) ^ 2) false 1024 1
              w468 rfl).1 (w364.1 w400);
          let w484 := @Rules.mul_rules true (1024 * (Nat.cast s : ℝ) ^ 2 * (Nat.cast M : ℝ)) R;
          let w501 := stack (1024 * (Nat.cast s : ℝ) ^ 2 * (Nat.cast M : ℝ)) (stack ((Nat.cast M : ℝ) *
              (Nat.cast s : ℝ) ^ 2) (@Pack.Slots.nil 4100));
          let w512 := Pack.Env.mk 4100 (Pack.up 4100 (Pack.up 4100 1)) w501;
          let w517 := step (start w501);
          let w532 := @Monomial.Proof.single ((Nat.cast M : ℝ));
          let w533 := @Monomial.Proof.single (1024 * (Nat.cast s : ℝ) ^ 2);
          let w547 := endLT (Pack.zeroP w512) (minusW (start w501)) 0 (sumW (mulW 1023 (testLT (Pack.zeroM w512)
              (plusW w517) ((@Rules.mul_rules true ((Nat.cast M : ℝ)) ((Nat.cast s : ℝ) ^ 2)).1 w456 (w364.1
              w400)))) (testRev (sM 1024 (minusW w517)) (plusW (start w501)) (@Monomial.Proof.dist ((Nat.cast M
              : ℝ)) (1024 * (Nat.cast s : ℝ) ^ 2) (@RealTerm.scale 1024 ((Nat.cast s : ℝ) ^ 2)) (1024 *
              (Nat.cast s : ℝ) ^ 2 * (Nat.cast M : ℝ)) (@RealTerm.scale 1024 ((Nat.cast M : ℝ) * (Nat.cast s :
              ℝ) ^ 2)) (@Monomial.Proof.join ((Nat.cast M : ℝ) * (1024 * (Nat.cast s : ℝ) ^ 2)) (1024 *
              (Nat.cast s : ℝ) ^ 2 * (Nat.cast M : ℝ)) ((Nat.cast M : ℝ) * (1024 * (Nat.cast s : ℝ) ^ 2 * 1))
              (@Monomial.Proof.merge ((Nat.cast M : ℝ)) (1024 * (Nat.cast s : ℝ) ^ 2) ((Nat.cast M : ℝ) * 1)
              (1024 * (Nat.cast s : ℝ) ^ 2 * 1) ((Nat.cast M : ℝ) * (1024 * (Nat.cast s : ℝ) ^ 2 * 1)) w532 w533
              (@Monomial.Proof.takeL ((Nat.cast M : ℝ)) 1 (1024 * (Nat.cast s : ℝ) ^ 2 * 1) (1024 * (Nat.cast s
              : ℝ) ^ 2 * 1) (@Monomial.Proof.left (1024 * (Nat.cast s : ℝ) ^ 2 * 1)))) (@Monomial.Proof.merge
              (1024 * (Nat.cast s : ℝ) ^ 2) ((Nat.cast M : ℝ)) (1024 * (Nat.cast s : ℝ) ^ 2 * 1) ((Nat.cast M :
              ℝ) * 1) ((Nat.cast M : ℝ) * (1024 * (Nat.cast s : ℝ) ^ 2 * 1)) w533 w532 (@Monomial.Proof.takeR
              ((Nat.cast M : ℝ)) (1024 * (Nat.cast s : ℝ) ^ 2 * 1) 1 (1024 * (Nat.cast s : ℝ) ^ 2 * 1)
              (@Monomial.Proof.right (1024 * (Nat.cast s : ℝ) ^ 2 * 1))))) (@Monomial.Proof.scale ((Nat.cast M :
              ℝ)) 1024 ((Nat.cast s : ℝ) ^ 2) ((Nat.cast M : ℝ) * (Nat.cast s : ℝ) ^ 2) (@Monomial.Proof.rfl'
              ((Nat.cast M : ℝ) * (Nat.cast s : ℝ) ^ 2))) (@Rules.Scale.linear (1024 * (Nat.cast s : ℝ) ^ 2)
              ((Nat.cast s : ℝ) ^ 2) false 1024 0 w468)))) rfl;
          let w548 := w484.1 w547 w458;
          let w549 := w484.2.2.2.2.2.2.2.2.2.2.1 w548;
          let w558 := @Rules.mul_rules true ((Nat.cast (M + 1 + s * (M + 1)) : ℝ)) (32 * (Nat.cast s : ℝ) * R);
          let w572 := stack ((Nat.cast (s * (M + 1)) : ℝ)) (stack ((Nat.cast (M + 1) : ℝ)) (stack ((Nat.cast (M
              + 1 + s * (M + 1)) : ℝ)) w252));
          let w578 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w572;
          let w581 := step (start w572);
          let w584 := Pack.zeroM w578;
          let w596 := @Rules.nat_add (M + 1) (s * (M + 1));
          let w600 := endLT (Pack.zeroP w578) (minusW (step w581)) 0 (sumW (testLT w584 (plusW w581) w298) (sumW
              (testLE w584 (plusW (start w572)) ((@Rules.nat_rules (s * (M + 1))).1)) (testRev (aM (minusW w581)
              (minusW (start w572))) (plusW (step w581)) w596))) rfl;
          let w602 := w558.2.2.2.2.2.2.2.2.2.2.1 (w558.1 w600 w459);
          let w620 := (((((((((((@Rules.mul_rules true (1024 * (Nat.cast s : ℝ) ^ 2) ((Nat.cast M :
              ℝ))).2).2).2).2).2).2).2).2).2).2).1 w547;
          let w626 := @liftLe true (1024 * (Nat.cast s : ℝ) ^ 2 * (Nat.cast M : ℝ) * R) B hB w548;
          let w669 := start (stack ((Nat.cast s : ℝ) * (Nat.cast (M + 1) : ℝ)) (stack ((Nat.cast (s * (M + 1)) :
              ℝ)) (stack ((Nat.cast (M + 1) : ℝ)) (stack ((Nat.cast (M + 1 + s * (M + 1)) : ℝ)) (@Pack.Slots.nil
              32)))));
          let w671 := step (step w669);
          let w673 := plusW (step w671);
          let w688 := @RealTerm.scale 2 ((Nat.cast s : ℝ) * (Nat.cast (M + 1) : ℝ));
          let w692 := @Rules.L true ((Nat.cast s : ℝ) * (Nat.cast (M + 1) : ℝ));
          let w711 := stack w60 (stack w69 (stack w70 (stack w72 (stack w84 (stack w85 (stack w86 (stack w87
              (stack w88 (stack w89 (stack w91 (stack w93 (stack w95 (stack w103 (stack w692 (stack w104 (stack
              w105 w113))))))))))))))));
          let w737 := step (start w711);
          let w739 := step (step w737);
          let w741 := step (step w739);
          let w743 := step (step w741);
          let w745 := step (step w743);
          let w747 := step (step w745);
          let w749 := step (step w747);
          let w753 := sP 1 (plusW w749);
          let w761 := step (step w749);
          let w763 := step (step w761);
          let w813 := @Rules.mul_rules true ((Nat.cast s : ℝ)) ((Nat.cast (M + 1) : ℝ));
          Classical.byContradiction (fun hB870 =>
          let w633b870 := @liftLt true B ((Nat.cast (M + 1 + s * (M + 1)) : ℝ) * (32 * (Nat.cast s : ℝ) * R))
              (@Asym.realNLe ((Nat.cast (M + 1 + s * (M + 1)) : ℝ) * (32 * (Nat.cast s : ℝ) * R)) B hB870)
              (@chainSW w267 (1024 * (Nat.cast s : ℝ) ^ 2 * (Nat.cast M : ℝ) * R) B w548 hB);
          endW (sumW (sumW (sumW (sumW (testLE (minusW (step w239)) (aP (plusW w231) w245) w337) (mulW 2 (testLT
              w339 (plusW (step w343)) w283))) (sumW (testRev w339 (plusW (step w341)) (@Rules.log_one_rule
              true)) (mulW 2 (testRev (minusW (step w343)) (plusW w243) w354)))) (sumW (sumW (testRev (sM 2
              (minusW w343)) (plusW w229) w364.2.1) (testRev (sM 10 (minusW (step w243))) (plusW (start w130))
              w372)) (sumW (testEq (minusW w341) (sP 5 w377) w379) (sumW (mulW 4 (testRev (minusW w243) w377
              w382)) (testEq (minusW (step w229)) (aP (plusW w343) (plusW w341)) w401))))) (sumW (sumW (sumW
              (testEq (minusW (step w233)) (aP (plusW (step w229)) (plusW w237)) w460) (testRev (aM (minusW
              w229) (minusW (start w130))) (plusW (step w231)) w471)) (sumW (testLE (minusW (step w341)) (plusW
              w343) (@liftLe true 1 ((Nat.cast s : ℝ)) ((@Rules.nat_rules s).2 w400) w283)) (testRev (aM (minusW
              (step w237)) (minusW w237)) (plusW w239) w549))) (sumW (sumW (testEq (minusW (step w235)) (aP
              (plusW w235) (plusW (step w233))) w602) (testRev (aM (minusW (step w231)) (minusW w231)) (plusW
              (step w237)) w620)) (sumW (testLE (minusW w239) (plusW w233) w626) (sumW (testLT (minusW w233)
              (plusW (step w235)) w633b870) (testLE (minusW w235) (aP (plusW (step w239)) w245)
              (@Rules.compareLe true false false 0 1 ((Nat.cast (M + 1 + s * (M + 1)) : ℝ)) ((Nat.cast (M + 1) :
              ℝ)) w600 (endLE w673 (sM 2 (minusW w671)) 0 (sumW (mulW 1 (testEq (minusW (step w671)) (aP (plusW
              w671) (plusW (step w669))) w596)) (sumW (mulW 1 (testEq (minusW (step w669)) (plusW w669)
              (@Rules.nat_mul s (M + 1)))) (testLT (sM 2 (minusW w669)) w673 (@RealTerm.notLe ((Nat.cast (M + 1
              + s * (M + 1)) : ℝ)) w688 (@revLe (@RealTerm.le ((Nat.cast (M + 1 + s * (M + 1)) : ℝ)) w688) w87
              (@RealTerm.add w692 (@RealTerm.scale 1 w103)) (@Rules.compareLe true false false 0 1 ((Nat.cast (M
              + 1 + s * (M + 1)) : ℝ)) ((Nat.cast s : ℝ) * (Nat.cast (M + 1) : ℝ)) w600) (endLT (aP (plusW (step
              w749)) w753) (minusW w743) 0 (sumW (sumW (sumW (sumW (testLE (minusW (step w747)) (aP (plusW w739)
              w753) w337) (mulW 2 (testLT (Pack.zeroM (Pack.Env.mk 140 (Pack.up 140 (Pack.up 140 (Pack.up 140
              (Pack.up 140 (Pack.up 140 (Pack.up 140 (Pack.up 140 (Pack.up 140 (Pack.up 140 (Pack.up 140
              (Pack.up 140 (Pack.up 140 (Pack.up 140 (Pack.up 140 (Pack.up 140 (Pack.up 140 (Pack.up 140
              (Pack.up 140 (Pack.up 140 1))))))))))))))))))) w711)) (plusW (step w763)) w283))) (sumW (mulW 2
              (testRev (minusW (step w763)) (plusW w749) w354)) (testRev (sM 2 (minusW w763)) (plusW w737)
              w364.2.1))) (sumW (sumW (testRev (sM 10 (minusW w761)) (plusW (start w711)) w372) (testEq (minusW
              (step w761)) (sP 5 (plusW w761)) w379)) (sumW (mulW 4 (testRev (minusW w749) (plusW w761) w382))
              (testEq (minusW (step w737)) (aP (plusW w763) (plusW (step w761))) w401)))) (sumW (sumW (sumW
              (testEq (minusW (step w741)) (aP (plusW (step w737)) (plusW w745)) w460) (testRev (aM (minusW
              w737) (minusW (start w711))) (plusW (step w739)) w471)) (sumW (testEq (minusW (step w749)) (aP
              (plusW w763) (plusW (step w747))) (w813.2.2.2.2.2.2.2.2.2.2.1 (w813.1 w400 w298))) (testRev (aM
              (minusW (step w745)) (minusW w745)) (plusW w747) w549))) (sumW (sumW (testEq (minusW (step w743))
              (aP (plusW w743) (plusW (step w741))) w602) (testRev (aM (minusW (step w739)) (minusW w739))
              (plusW (step w745)) w620)) (sumW (testLE (minusW w747) (plusW w741) w626) (testLT (minusW w741)
              (plusW (step w743)) w633b870))))) rfl)))))) rfl)))))))) rfl))
  have hR' : 1 ≤ R := (Nat.one_le_cast.mpr hM).trans hR
  have hH : 2 * R ≤ H := by exact (
          let w54 := @Rules.L true 2;
          let w70 := stack (@Rules.Scale.K true 2 1) (stack (@Rules.Scale.K true 32 1) (stack (@Rules.L true
              ((Nat.cast s : ℝ))) (stack (@Rules.L true R) (stack (@Rules.L true (32 * (Nat.cast s : ℝ))) (stack
              (@Rules.L true (32 * (Nat.cast s : ℝ) * R)) (stack w54 (stack (@Rules.L true (2 * R)) (stack
              (@Rules.L true 1) (stack 1 (@Pack.Slots.nil 80))))))))));
          let w123 := step (start w70);
          let w125 := step (step w123);
          let w127 := step (step w125);
          let w129 := step (step w127);
          let w134 := @RealTerm.zero;
          let w142 := @chainWS w134 ((Nat.cast 0 : ℝ)) ((Nat.cast s : ℝ)) (@RealTerm.eqGe ((Nat.cast 0 : ℝ))
              w134 (@Rules.Scale.zeroLinear ((Nat.cast 0 : ℝ)) 1 false 1 (@Rules.Scale.nat 0))) ((@Asym.natLt 0
              s hs).1);
          let w144 := @Rules.one_rule;
          let w147 := Pack.zeroM (Pack.Env.mk 80 (Pack.up 80 (Pack.up 80 (Pack.up 80 (Pack.up 80 (Pack.up 80
              (Pack.up 80 (Pack.up 80 (Pack.up 80 (Pack.up 80 (Pack.up 80 1)))))))))) w70);
          let w148 := step (step w129);
          let w174 := plusW (start w70);
          let w186 := @chainSW w134 1 R w144 hR';
          let w195 := @Rules.mul_rules true (32 * (Nat.cast s : ℝ)) R;
          let w211 := stack (32 * (Nat.cast s : ℝ)) (stack ((Nat.cast s : ℝ)) (@Pack.Slots.nil 132));
          let w222 := Pack.Env.mk 132 (Pack.up 132 (Pack.up 132 1)) w211;
          let w227 := step (start w211);
          let w236 := @Rules.Scale.left 32 ((Nat.cast s : ℝ)) false 32 1 (@Rules.Scale.nat 32);
          let w241 := w195.1 (endLT (Pack.zeroP w222) (minusW (start w211)) 0 (sumW (mulW 31 (testLT (Pack.zeroM
              w222) (plusW w227) w142)) (testRev (sM 32 (minusW w227)) (plusW (start w211)) (@Rules.Scale.linear
              (32 * (Nat.cast s : ℝ)) ((Nat.cast s : ℝ)) false 32 0 w236))) rfl) w186;
          Classical.byContradiction (fun hB263 => endW (sumW (sumW (sumW (testLE (minusW (step w129)) (plusW
              (step w123)) (@liftLe true 1 ((Nat.cast s : ℝ)) ((@Rules.nat_rules s).2 w142) w144)) (mulW 3
              (testLT w147 (plusW w148) w144))) (sumW (testRev w147 (plusW (step w129)) (@Rules.log_one_rule
              true)) (sumW (mulW 3 (testRev (minusW w148) (plusW (step w127)) (@Rules.Scale.linear w54 1 false 1
              0 @Rules.Scale.logTwo))) (testRev (sM 5 (minusW (start w70))) (plusW w123) (@Rules.Scale.Kpower
              true 32 5 2 rfl))))) (sumW (sumW (mulW 3 (testRev (minusW (step w127)) w174 (@Rules.Scale.K2
              true))) (testEq (minusW w129) (aP (plusW w125) w174) ((@Rules.Scale.lift true (2 * R) R false 2 1
              (@Rules.Scale.left 2 R false 2 1 (@Rules.Scale.nat 2)) rfl).1 w186))) (sumW (testRev (aM (minusW
              (step w125)) (minusW w125)) (plusW w127) (w195.2.2.2.2.2.2.2.2.2.2.1 w241)) (sumW (testRev (aM
              (minusW (step w123)) (minusW w123)) (plusW (step w125)) ((@Rules.Scale.lift true (32 * (Nat.cast s
              : ℝ)) ((Nat.cast s : ℝ)) false 32 1 w236 rfl).1 w142)) (testLT (minusW w127) (plusW w129) (@liftLt
              true (32 * (Nat.cast s : ℝ) * R) (2 * R) (@Asym.realNLe (2 * R) (32 * (Nat.cast s : ℝ) * R) hB263)
              w241)))))) rfl))

  refine ⟨D, hD, H, hs', hc, clearDen s 0 P' Q', ?_, ?_, a, ?_, ?_⟩
  · exact clearDen_deg s 0 ((totalDegree_rename_le ..).trans hP.deg)
      ((totalDegree_rename_le ..).trans hQ.deg)
  · refine (clearDen_norm hs 0 hR' ((norm_rename_le ..).trans hP.norm_le)
      ((norm_rename_le ..).trans hQ.norm_le)).trans ?_
    have h : H ≤ B := by exact (
            let w38 := stack (@Rules.L true B) (stack (@Rules.L true ((Nat.cast s : ℝ))) (stack (@Rules.L true
                H) (stack (@Rules.L true ((Nat.cast D : ℝ))) (stack (@Rules.L true ((Nat.cast D : ℝ) * H))
                (stack (@Rules.L true 1) (@Pack.Slots.nil 24))))));
            let w69 := step (start w38);
            let w71 := step (step w69);
            let w73 := step (step w71);
            let w80 := @Asym.natLe s D hD;
            let w66 := @RealTerm.zero;
            let w91 := @chainWS w66 ((Nat.cast 0 : ℝ)) ((Nat.cast s : ℝ)) (@RealTerm.eqGe ((Nat.cast 0 : ℝ)) w66
                (@Rules.Scale.zeroLinear ((Nat.cast 0 : ℝ)) 1 false 1 (@Rules.Scale.nat 0))) ((@Asym.natLt 0 s
                hs).1);
            let w99 := @Rules.mul_rules true ((Nat.cast D : ℝ)) H;
            let w121 := stack (1 + (Nat.cast D : ℝ)) (stack ((Nat.cast D : ℝ)) (stack 1 (@Pack.Slots.nil 12)));
            let w134 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w121;
            let w140 := Pack.zeroM w134;
            let w141 := step (start w121);
            let w144 := @Rules.one_rule;
            let w162 := w99.1 (@chainSW w66 ((Nat.cast s : ℝ)) ((Nat.cast D : ℝ)) w91 w80) (@chainSW w66 (1 +
                (Nat.cast D : ℝ)) H (endLT (Pack.zeroP w134) (minusW (start w121)) 0 (sumW (testLT w140 (plusW
                (step w141)) w144) (sumW (testLE w140 (plusW w141) ((@Rules.nat_rules D).1)) (testRev (aM
                (minusW (step w141)) (minusW w141)) (plusW (start w121)) (@Rules.add_rule 1 ((Nat.cast D :
                ℝ)))))) rfl) hs');
            Classical.byContradiction (fun hB189 => endW (sumW (sumW (testRev (Pack.zeroM (Pack.Env.mk 24
                (Pack.up 24 (Pack.up 24 (Pack.up 24 (Pack.up 24 (Pack.up 24 (Pack.up 24 1)))))) w38)) (plusW
                w73) (@Rules.log_one_rule true)) (sumW (testLE (minusW w69) (plusW w71) (@liftLe true ((Nat.cast
                s : ℝ)) ((Nat.cast D : ℝ)) w80 w91)) (testRev (aM (minusW w71) (minusW (step w69))) (plusW (step
                w71)) (w99.2.2.2.2.2.2.2.2.2.2.1 w162)))) (sumW (testLE (minusW w73) (plusW w69) (@liftLe true 1
                ((Nat.cast s : ℝ)) ((@Rules.nat_rules s).2 w91) w144)) (sumW (testLE (minusW (step w71)) (plusW
                (start w38)) (@liftLe true ((Nat.cast D : ℝ) * H) B hc w162)) (testLT (minusW (start w38))
                (plusW (step w69)) (@liftLt true B H (@Asym.realNLe H B hB189) (@chainSW w66 ((Nat.cast D : ℝ) *
                H) B w162 hc)))))) rfl))
    exact exp_le_exp.mpr (by gcongr)
  · have h1 (v : InfinitePlace L) : v (f 1) ≤ exp H := by
      rw [map_one, map_one, one_le_exp_iff]
      linarith only [hR', hH]
    intro i
    refine Fin.cases ?_ (fun t => ?_) i
    · refine ⟨1, d, hne, ?_, fun v =>
        ⟨h1 v, (hP.coeff_le 0 v).trans (exp_le_exp.mpr hH)⟩⟩
      change a 0 * f d = f 1
      rw [ha0, inv_mul_cancel₀ hd, map_one]
    · have h : R ≤ H := by linarith only [hR', hH]
      refine ⟨b t, 1, one_ne_zero, ?_, fun v =>
        ⟨(hb t v).trans (exp_le_exp.mpr h), h1 v⟩⟩
      change a _ * f 1 = f (b t)
      rw [ha, map_one, mul_one]
  · refine hasse_of_trunc hs (clearDen_jet ?_ (trunc_of_jetAt f Fin.succ ha hs hj))
    rw [expandAt_rename f Fin.succ ha, constantCoeff_rename, constantCoeff_map, ha0]
    exact mul_inv_cancel₀ hd

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

end
end
