import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part016Sum
import Mathlib.NumberTheory.NumberField.House
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.LinearProofs
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part100TaylorCoefficients
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part102Packing

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.SmallQuotient
section
open OAI.NumberTheory.Transcendence.Arith.LiftBounds OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack

/-!
# A quotient with small coefficients

We want integer polynomials `P` and `Q` with `Q/P` having Taylor coefficients
matching a given integral constant up to the desired order. The packing argument
allows a bigger box for the coefficients of `Q` than for `P`.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open NumberField Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {L : Type*} [Field L] [NumberField L]

/-! ## Collision lemma -/

section
open scoped Classical

open NumberField.mixedEmbedding in
lemma norm_mixed_le_iff (x : L) (B : ℝ) :
    ‖mixedEmbedding L x‖ ≤ B ↔ ∀ v : InfinitePlace L, v x ≤ B := by
  simp [norm_eq_sup'_normAtPlace, normAtPlace_apply]

lemma one_le_dist_mixed {x y : 𝓞 L} (h : x ≠ y) :
    1 ≤ dist (mixedEmbedding L (x : L)) (mixedEmbedding L (y : L)) := by
  change 1 ≤ dist (mixedEmbedding L (algebraMap (𝓞 L) L x))
    (mixedEmbedding L (algebraMap (𝓞 L) L y))
  rw [dist_eq_norm, ← map_sub, ← map_sub]
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm (sub_ne_zero.mpr h)
  exact hσ.trans ((norm_mixed_le_iff ..).mp le_rfl (InfinitePlace.mk σ))

lemma packing {A I : Type*} [Fintype A] [Fintype I] (f : A → I → 𝓞 L)
    (hf : Function.Injective f)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ a i (v : InfinitePlace L), v (f a i : L) ≤ B) :
    (Fintype.card A : ℝ) ≤ (1 + 2 * B) ^ (Fintype.card I * (Module.finrank ℚ L)) := by
  let g a i := mixedEmbedding L (f a i : L)
  have bound (a : A) (_ : a ∈ Finset.univ) : dist (g a) 0 ≤ B := by
    rw [dist_zero_right, pi_norm_le_iff_of_nonneg hB]
    exact fun i => (norm_mixed_le_iff ..).mpr (hb a i)
  have sep {a b : A} (hne : a ≠ b) : 1 ≤ dist (g a) (g b) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hf.ne hne)
    exact (one_le_dist_mixed hi).trans (dist_le_pi_dist (g a) (g b) i)
  have h := OAI.NumberTheory.Transcendence.Packing.card_le zero_lt_one hB Finset.univ g 0 bound
    (fun _ _ _ _ => sep)
  rw [Module.finrank_pi_fintype, Finset.sum_const, mixedEmbedding.finrank] at h
  simpa using h

end

variable {R S : ℝ}

omit [NumberField L] in
lemma place_sub (x y : 𝓞 L) (v : InfinitePlace L) :
    v ((x - y : 𝓞 L) : L) ≤ v (x : L) + v (y : L) := by
  change v (algebraMap (𝓞 L) L (x - y)) ≤ _
  rw [map_sub, sub_eq_add_neg]
  refine (v.val.add_le ..).trans ?_
  rw [AbsoluteValue.map_neg]
  exact le_rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma collision {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    (p : A → I → 𝓞 L) (q : B → I → 𝓞 L) {E : ℝ}
    (hA : exp ((Module.finrank ℚ L) * R) ≤ Fintype.card A)
    (hB : exp (((Module.finrank ℚ L) * Fintype.card I : ℕ) * S) ≤ Fintype.card B)
    (hp : ∀ a i (v : InfinitePlace L), v (p a i : L) ≤ exp (S + E))
    (hq : ∀ b i (v : InfinitePlace L), v (q b i : L) ≤ exp (S + E))
    (hi : Function.Injective q) (h : 0 ≤ S + E)
    (hR : Fintype.card I * (E + 4) < R) :
    ∃ a a' b b', a ≠ a' ∧ q b - q b' = p a - p a' := by
  let f (x : A × B) := q x.2 - p x.1
  have hb x i v : (v : InfinitePlace L) (f x i : L) ≤ exp (S + E) + exp (S + E) :=
    (place_sub ..).trans (add_le_add (hq x.2 i v) (hp x.1 i v))
  have hni : ¬ Function.Injective f := by
    intro hf
    have bound := packing f hf (by positivity) hb
    rw [Fintype.card_prod, Nat.cast_mul] at bound
    refine lt_irrefl _ (lt_of_le_of_lt
      ((mul_le_mul hA hB (exp_pos _).le (by positivity)).trans bound) ?_)
    have step : 1 + 2 * (exp (S + E) + exp (S + E)) ≤ exp (S + E + 4) := by exact (
            let w55 := @Rules.L false (Real.exp (S + E + 4));
            let w57 := @Rules.L false 2;
            let w58 := @Rules.L false (1 + 2 * (Real.exp (S + E) + Real.exp (S + E)));
            let w68 := stack (@Rules.L false (Real.exp (S + E))) (stack 4 (stack (S + E + 4) (stack w55 (stack
                (@Rules.L false (2 * (Real.exp (S + E) + Real.exp (S + E)))) (stack (S + E) (stack w57 (stack
                w58 (stack 1 (@Pack.Slots.nil 5600)))))))));
            let w132 := step (start w68);
            let w134 := step (step w132);
            let w136 := step (step w134);
            let w138 := @Rules.exp_false (S + E);
            let w145 := step (step w136);
            let w147 := plusW (step w145);
            let w148 := @Rules.one_rule;
            let w158 := @Rules.log_two_false.2;
            let w163 := @Rules.exp_false (S + E + 4);
            let w174 := @Rules.add_rule (S + E) 4;
            let w182 := @Rules.Scale.linear 4 1 false 4 0 (@Rules.Scale.nat 4);
            let w198 := plusW (step w136);
            let w142 := @RealTerm.zero;
            let w223 := start (stack (2 * (Real.exp (S + E) + Real.exp (S + E))) (stack (1 + 2 * (Real.exp (S +
                E) + Real.exp (S + E))) (stack 1 (@Pack.Slots.nil 16))));
            let w233 := step (step w223);
            let w237 := @Rules.add_rule 1 (2 * (Real.exp (S + E) + Real.exp (S + E)));
            let w245 := stack (2 * (Real.exp (S + E) + Real.exp (S + E))) (stack 1 (@Pack.Slots.nil 128));
            let w259 := step (start w245);
            let w289 := start (stack (2 * (Real.exp (S + E) + Real.exp (S + E))) (stack (1 + 2 * (Real.exp (S +
                E) + Real.exp (S + E))) (stack 1 (@Pack.Slots.nil 136))));
            let w291 := step (step w289);
            let w295 := @RealTerm.scale 32 1;
            let w300 := @Rules.L false 1;
            let w314 := stack w57 (stack w300 (stack w58 (stack 1 (@Pack.Slots.nil 440))));
            let w346 := step (start w314);
            let w344 := Pack.Env.mk 440 (Pack.up 440 (Pack.up 440 (Pack.up 440 (Pack.up 440 1)))) w314;
            let w363 := step (step w346);
            let w382 := start (stack w57 (stack 1 (@Pack.Slots.nil 680)));
            let w177 := @RealTerm.scale 4 1;
            let w405 := @Pack.Slots.nil 28;
            let w409 := stack 4 (stack (S + E + 4) (stack (S + E) (stack 1 w405)));
            let w428 := step (start w409);
            let w430 := step (step w428);
            let w492 := @Pack.Slots.nil 12;
            let w494 := stack (Real.exp (S + E) + Real.exp (S + E)) (stack (2 * (Real.exp (S + E) + Real.exp (S
                + E))) w492);
            let w505 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) w494;
            let w508 := step (start w494);
            let w513 := stack (Real.exp (S + E)) (stack (Real.exp (S + E) + Real.exp (S + E)) w492);
            let w518 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) w513;
            let w521 := step (start w513);
            let w523 := Pack.zeroM w518;
            let w524 := plusW (start w513);
            let w530 := minusW (start w513);
            let w533 := @Rules.add_rule (Real.exp (S + E)) (Real.exp (S + E));
            let w546 := @Rules.Scale.linear (2 * (Real.exp (S + E) + Real.exp (S + E))) (Real.exp (S + E) +
                Real.exp (S + E)) false 2 0 (@Rules.Scale.left 2 (Real.exp (S + E) + Real.exp (S + E)) false 2 1
                (@Rules.Scale.nat 2));
            let w567 := start (stack (Real.exp (S + E)) (stack (Real.exp (S + E) + Real.exp (S + E)) (stack (2 *
                (Real.exp (S + E) + Real.exp (S + E))) w405)));
            let w569 := step (step w567);
            Classical.byContradiction (fun hB593 =>
            let w189b593 := @Asym.realNLe (1 + 2 * (Real.exp (S + E) + Real.exp (S + E))) (Real.exp (S + E + 4))
                hB593;
            let w191b593 := @liftLt false (Real.exp (S + E + 4)) (1 + 2 * (Real.exp (S + E) + Real.exp (S + E)))
                w189b593 w163.1;
            let w202b593 := @chainWS w142 (Real.exp (S + E + 4)) (1 + 2 * (Real.exp (S + E) + Real.exp (S + E)))
                (@RealTerm.weaken w142 (Real.exp (S + E + 4)) w163.1) w189b593;
            endW (sumW (sumW (sumW (mulW 99 (testEq (minusW (start w68)) (plusW w136) w138.2)) (mulW 189 (testLT
                (Pack.zeroM (Pack.Env.mk 5600 (Pack.up 5600 (Pack.up 5600 (Pack.up 5600 (Pack.up 5600 (Pack.up
                5600 (Pack.up 5600 (Pack.up 5600 (Pack.up 5600 (Pack.up 5600 1))))))))) w68)) w147 w148))) (sumW
                (mulW 2 (testLT (sM 100 (minusW (step w136))) (sP 70 w147) w158)) (mulW 99 (testRev (minusW
                (step w132)) (plusW w134) w163.2)))) (sumW (sumW (mulW 99 (testRev (aM (minusW w136) (minusW
                w132)) (plusW (step w132)) w174)) (mulW 99 (testRev (sM 4 (minusW (step w145))) (plusW w132)
                w182))) (sumW (mulW 99 (testLT (minusW w134) (plusW w145) w191b593)) (sumW (mulW 99 (testLE
                (minusW w145) (aP (plusW (step w134)) (sP 1 w198)) (@Rules.compareLe false false false 0 1 (1 +
                2 * (Real.exp (S + E) + Real.exp (S + E))) (2 * (Real.exp (S + E) + Real.exp (S + E))) w202b593
                (endLE (plusW (step w223)) (sM 2 (minusW w223)) 0 (sumW (testEq (minusW (step w223)) (aP (plusW
                w233) (plusW w223)) w237) (testLE (minusW w233) (plusW w223) (endLE (plusW w259) (minusW (start
                w245)) 0 (sumW (testLT (sM 31 (minusW w259)) (plusW (start w245)) (endLT (sP 31 (plusW w291))
                (minusW w289) 0 (sumW (testLT (sM 32 (minusW w291)) (plusW (step w289)) (@RealTerm.notLe (1 + 2
                * (Real.exp (S + E) + Real.exp (S + E))) w295 (@revLe (@RealTerm.le (1 + 2 * (Real.exp (S + E) +
                Real.exp (S + E))) w295) w58 (@RealTerm.add w300 (@RealTerm.scale 5 w57)) (@Rules.compareLe
                false false false 0 5 (1 + 2 * (Real.exp (S + E) + Real.exp (S + E))) 1 w202b593) (endLT (aP
                (plusW w346) (sP 5 (plusW (start w314)))) (minusW (step w346)) 9 (sumW (sumW (mulW 9 (testLE
                (minusW w346) (Pack.zeroP w344) (@RealTerm.eqLe w300 w142 (@Rules.log_one_rule false)))) (mulW 4
                (testLT (sM 10 (minusW (start w314))) (sP 7 (plusW w363)) (endLT (sP 10 (plusW w382)) (sM 7
                (minusW (step w382))) 9 (testLT (sM 100 (minusW w382)) (sP 70 (plusW (step w382))) w158) rfl))))
                (sumW (mulW 9 (testLT (sM 4 (minusW w363)) (plusW (step w346)) (@chainWS w177 w55 w58 (@chainWW
                w177 (S + E + 4) w55 (endLE (sP 4 (plusW w430)) (minusW w428) 0 (sumW (testLE (Pack.zeroM
                (Pack.Env.mk 28 (Pack.up 28 (Pack.up 28 (Pack.up 28 (Pack.up 28 1)))) w409)) (plusW (step w428))
                h) (sumW (testLE (sM 4 (minusW w430)) (plusW (start w409)) (@RealTerm.eqGe 4 w177 w182))
                (testRev (aM (minusW (step w428)) (minusW (start w409))) (plusW w428) w174))) rfl)
                (@RealTerm.eqGe w55 (S + E + 4) w163.2)) w191b593))) (mulW 4 (testLT (Pack.zeroM w344) (plusW
                w363) w148)))) rfl)))) (testEq (minusW (step w289)) (aP (plusW w291) (plusW w289)) w237)) rfl))
                (mulW 29 (testLT (Pack.zeroM (Pack.Env.mk 128 (Pack.up 128 (Pack.up 128 1)) w245)) (plusW w259)
                w148))) rfl))) rfl)))) (mulW 99 (testLE (minusW (step w134)) (aP (plusW (start w68)) (sP 2
                w198)) (@Rules.compareLe false false false 0 2 (2 * (Real.exp (S + E) + Real.exp (S + E)))
                (Real.exp (S + E)) (endLT (Pack.zeroP w505) (minusW w508) 0 (sumW (mulW 1 (testLT (Pack.zeroM
                w505) (plusW (start w494)) (endLT (Pack.zeroP w518) (minusW w521) 0 (sumW (testLT w523 w524
                w138.1) (sumW (testLE w523 w524 (@RealTerm.weaken w142 (Real.exp (S + E)) w138.1)) (testRev (aM
                w530 w530) (plusW w521) w533))) rfl))) (testRev (sM 2 (minusW (start w494))) (plusW w508) w546))
                rfl) (endLE (plusW w569) (sM 4 (minusW w567)) 0 (sumW (testEq (minusW w569) (sP 2 (plusW (step
                w567))) w546) (mulW 1 (testEq (minusW (step w567)) (aP (plusW w567) (plusW w567)) w533)))
                rfl)))))))) rfl))
    refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) step _) ?_
    rw [← exp_nat_mul, ← exp_add, exp_lt_exp]
    have hd : 0 < ((Module.finrank ℚ L) : ℝ) := by exact_mod_cast Module.finrank_pos
    push_cast
    linarith only [mul_lt_mul_of_pos_left hR hd]
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩, he, hne⟩ := hni
  change q b - p a = q b' - p a' at he
  refine ⟨a, a', b, b', ?_, sub_eq_sub_iff_sub_eq_sub.mp he⟩
  rintro rfl
  have : b = b' := hi (sub_left_inj.mp he)
  exact hne (by rw [this])

/-! ## Bounds -/

variable {ι κ : Type*} {m s M : ℕ} {U : ℝ} {b : ι → 𝓞 L}

/-- Size control on an integer polynomial and all the Taylor coefficients. -/
structure Modest (b : ι → 𝓞 L) (M : ℕ) (R : ℝ) (p : MvPolynomial ι ℤ) : Prop where
  deg : p.totalDegree ≤ M
  norm_le : ‖p‖ ≤ exp R
  coeff_le (α : ι →₀ ℕ) (v : InfinitePlace L) :
    v ((coeff α (expandAt b p) : 𝓞 L) : L) ≤ exp R

omit [NumberField L] in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma Modest.sub {p q : MvPolynomial ι ℤ} (hp : Modest b M R p) (hq : Modest b M R q)
    (hle : R + 1 ≤ S) : Modest b M S (p - q) := by
  have h : exp R + exp R ≤ exp S := by exact (
          let w47 := stack (@Rules.L false (Real.exp R)) (stack (@Rules.L false (Real.exp S)) (stack R (stack S
              (stack (R + 1) (stack (@Rules.L false 2) (stack 1 (@Pack.Slots.nil 2800)))))));
          let w97 := step (start w47);
          let w99 := step (step w97);
          let w101 := step (step w99);
          let w105 := plusW (step w101);
          let w132 := @Rules.exp_false S;
          let w171 := start (stack (Real.exp R) (stack (Real.exp R + Real.exp R) (stack (Real.exp S)
              (@Pack.Slots.nil 16))));
          let w173 := step (step w171);
          Classical.byContradiction (fun hB200 => endW (sumW (sumW (testLT (sM 100 (minusW w101)) (sP 70 w105)
              @Rules.log_two_false.2) (sumW (mulW 29 (testLT (Pack.zeroM (Pack.Env.mk 2800 (Pack.up 2800
              (Pack.up 2800 (Pack.up 2800 (Pack.up 2800 (Pack.up 2800 (Pack.up 2800 (Pack.up 2800 1))))))) w47))
              w105 @Rules.one_rule)) (mulW 99 (testLE (minusW (step w99)) (plusW w99) hle)))) (sumW (sumW (mulW
              99 (testRev (aM (minusW (step w97)) (minusW (step w101))) (plusW (step w99)) (@Rules.add_rule R
              1))) (mulW 99 (testRev (minusW w99) (plusW w97) w132.2))) (sumW (mulW 99 (testEq (minusW (start
              w47)) (plusW (step w97)) ((@Rules.exp_false R).2))) (mulW 99 (testLE (minusW w97) (aP (plusW
              (start w47)) (sP 1 (plusW w101))) (@Rules.compareLe false false false 0 1 (Real.exp S) (Real.exp
              R) w132.1 (endLE (plusW w173) (sM 2 (minusW w171)) 0 (sumW (testLT (minusW w173) (plusW (step
              w171)) (@Asym.realNLe (Real.exp R + Real.exp R) (Real.exp S) hB200)) (testEq (minusW (step w171))
              (aP (plusW w171) (plusW w171)) (@Rules.add_rule (Real.exp R) (Real.exp R)))) rfl))))))) rfl))
  refine ⟨(totalDegree_sub ..).trans (max_le hp.deg hq.deg),
    (norm_sub_le ..).trans ((add_le_add hp.norm_le hq.norm_le).trans h), ?_⟩
  intro α v
  rw [map_sub, coeff_sub_apply]
  exact (place_sub ..).trans ((add_le_add (hp.coeff_le ..) (hq.coeff_le ..)).trans h)

omit [NumberField L] in
lemma coeff_bound (p : MvPolynomial ι ℤ) (α : ι →₀ ℕ) (v : InfinitePlace L)
    (hb : ∀ i, v (b i : L) ≤ exp U) :
    v ((coeff α (expandAt b p) : 𝓞 L) : L) ≤ ‖p‖ * (exp U + 1) ^ p.totalDegree := by
  let σ := v.embedding.comp (algebraMap (𝓞 L) L)
  rw [← v.norm_embedding_eq]
  change ‖σ (coeff α (expandAt b p))‖ ≤ _
  rw [← coeff_map, map_expandAt]
  refine (norm_coeff_le ..).trans ?_
  change ‖eval₂Hom C (fun i => C (σ (b i)) + X i) (map (Int.castRingHom ℂ) p)‖ ≤ _
  rw [eval₂Hom_map_hom]
  refine norm_eval₂Hom_le_pow ?_ (le_add_of_nonneg_left (exp_pos _).le) ?_ p
  · intro a
    rw [RingHom.comp_apply, norm_C]
    simp [Int.norm_eq_abs]
  · intro i
    refine (norm_add_le ..).trans ?_
    rw [norm_C, norm_X]
    change ‖v.embedding (b i : L)‖ + 1 ≤ _
    rw [v.norm_embedding_eq]
    gcongr
    exact hb i

/-! ## Boxes -/

abbrev Box (κ : Type*) (R : ℝ) :=
  κ → Fin ⌈exp R⌉₊

lemma box_card (κ : Type*) [DecidableEq κ] [Fintype κ] (R : ℝ) :
    exp (Fintype.card κ * R) ≤ (Fintype.card (Box κ R) : ℝ) := by
  rw [exp_nat_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  gcongr
  exact Nat.le_ceil _

def boxVal (x : Box κ R) (i : κ) : ℤ := (x i).val

lemma boxVal_inj : Function.Injective (boxVal : Box κ R → _) :=
  fun _ _ h => funext fun i => Fin.ext (Nat.cast_injective (R := ℤ) (congrFun h i))

omit [NumberField L] in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma modest_box [Fintype κ] (idx : κ → Mon ι m) (hm : m ≤ M) (hM : 1 ≤ M)
    (hU : 1 ≤ U) (hb : ∀ i (v : InfinitePlace L), v (b i : L) ≤ exp U)
    (hc : Fintype.card κ ≤ exp U) (x : Box κ R) :
    Modest b M (R + 8 * (M * U)) (sparse idx (boxVal x)) := by
  let p := sparse idx (boxVal x)
  have hd : p.totalDegree ≤ M := (deg_sparse ..).trans hm
  have hn : ‖p‖ ≤ exp U * exp R := by
    refine (norm_sum_le_of_le _ (n := fun _ => exp R) ?_).trans ?_
    · intro i _
      rw [norm_monomial, boxVal, Int.norm_natCast]
      exact (Nat.lt_ceil.mp (x i).isLt).le
    · simpa using mul_le_mul_of_nonneg_right hc (exp_pos R).le
  refine ⟨hd, hn.trans (by exact (
          let w70 := stack (@Rules.L false ((Nat.cast 1 : ℝ))) (stack (@Rules.L false U) (stack (@Rules.L false
              ((Nat.cast M : ℝ))) (stack (@Rules.L false ((Nat.cast M : ℝ) * U)) (stack (@Rules.L false 2)
              (stack (@Rules.L false 1) (stack 1 (@Pack.Slots.nil 4028)))))));
          let w123 := step (start w70);
          let w125 := step (step w123);
          let w132 := @Rules.mul_rules false ((Nat.cast M : ℝ)) U;
          let w133 := @RealTerm.zero;
          let w134 := @Rules.one_rule;
          let w136 := @Rules.Scale.linear ((Nat.cast 1 : ℝ)) 1 false 1 0 (@Rules.Scale.nat 1);
          let w138 := @chainSW w133 1 ((Nat.cast 1 : ℝ)) w134 (@RealTerm.eqGe ((Nat.cast 1 : ℝ)) 1 w136);
          let w140 := @Asym.natLe 1 M hM;
          let w144 := w132.1 (@chainSW w133 ((Nat.cast 1 : ℝ)) ((Nat.cast M : ℝ)) w138 w140) (@chainSW w133 1 U
              w134 hU);
          let w206 := start (stack (@Rules.L false (Real.exp R)) (stack (@Rules.L false (Real.exp U)) (stack
              (@Rules.L false (Real.exp U * Real.exp R)) (stack (R + 8 * ((Nat.cast M : ℝ) * U)) (stack
              (@Rules.L false (Real.exp (R + 8 * ((Nat.cast M : ℝ) * U)))) (stack U (stack ((Nat.cast M : ℝ) *
              U) (stack (8 * ((Nat.cast M : ℝ) * U)) (stack R (@Pack.Slots.nil 64))))))))));
          let w208 := step (step w206);
          let w210 := step (step w208);
          let w212 := step (step w210);
          let w220 := @Rules.exp_false (R + 8 * ((Nat.cast M : ℝ) * U));
          let w225 := step (step w212);
          let w234 := @Rules.exp_false U;
          let w241 := @Rules.exp_false R;
          let w264 := @Rules.mul_rules false (Real.exp U) (Real.exp R);
          let w287 := Pack.zeroM (Pack.Env.mk 4028 (Pack.up 4028 (Pack.up 4028 (Pack.up 4028 (Pack.up 4028
              (Pack.up 4028 (Pack.up 4028 (Pack.up 4028 1))))))) w70);
          let w288 := step (step w125);
          Classical.byContradiction (fun hB342 => endW (sumW (sumW (mulW 99 (testLE (aM (minusW w125) (sM 3
              (minusW (step w125)))) (plusW w123) (@Rules.compareLe false false false 3 0 ((Nat.cast M : ℝ) * U)
              U w144 (endLE (sP 8 (plusW w212)) (minusW (step w210)) 0 (sumW (sumW (testRev (minusW (step w208))
              (plusW w210) w220.2) (sumW (testRev (aM (minusW w225) (minusW (step w212))) (plusW (step w208))
              (@Rules.add_rule R (8 * ((Nat.cast M : ℝ) * U)))) (testEq (minusW (step w206)) (plusW (step w210))
              w234.2))) (sumW (sumW (testEq (minusW w206) (plusW w225) w241.2) (testRev (sM 8 (minusW w212))
              (plusW (step w212)) (@Rules.Scale.linear (8 * ((Nat.cast M : ℝ) * U)) ((Nat.cast M : ℝ) * U) false
              8 0 (@Rules.Scale.left 8 ((Nat.cast M : ℝ) * U) false 8 1 (@Rules.Scale.nat 8))))) (sumW (testLT
              (minusW w210) (plusW w208) (@liftLt false (Real.exp (R + 8 * ((Nat.cast M : ℝ) * U))) (Real.exp U
              * Real.exp R) (@Asym.realNLe (Real.exp U * Real.exp R) (Real.exp (R + 8 * ((Nat.cast M : ℝ) * U)))
              hB342) w220.1)) (testEq (minusW w208) (aP (plusW (step w206)) (plusW w206))
              (w264.2.2.2.2.2.2.2.2.2.2.1 (w264.1 w234.1 w241.1)))))) rfl)))) (sumW (mulW 206 (testLT w287
              (plusW (step w288)) w134)) (mulW 99 (testRev w287 (plusW w288) (@Rules.log_one_rule false)))))
              (sumW (sumW (mulW 2 (testLT (sM 69 (minusW (step w288))) (sP 100 (plusW (step w125)))
              @Rules.log_two_false.1)) (mulW 99 (testRev (minusW w288) (plusW (start w70)) (@Rules.compareEq
              false ((Nat.cast 1 : ℝ)) 1 w136)))) (sumW (mulW 99 (testLE (minusW (start w70)) (plusW (step
              w123)) (@liftLe false ((Nat.cast 1 : ℝ)) ((Nat.cast M : ℝ)) w140 w138))) (mulW 99 (testRev (aM
              (minusW (step w123)) (minusW w123)) (plusW w125) (w132.2.2.2.2.2.2.2.2.2.2.1 w144)))))) rfl))),
              fun α v => ?_⟩
  refine (coeff_bound p α v (fun i => hb i v)).trans ?_
  exact (
          let w57 := @Rules.L false (Real.exp U + 1);
          let w86 := @Rules.L false 2;
          let w87 := @Rules.L false U;
          let w88 := @Rules.L false ((Nat.cast M : ℝ));
          let w89 := @Rules.L false ((Nat.cast M : ℝ) * U);
          let w98 := stack (@Rules.L false w57) (stack (@Rules.L false ((Nat.cast p.totalDegree : ℝ))) (stack
              (@Rules.L false ((Nat.cast p.totalDegree : ℝ) * Rules.L false (Real.exp U + 1))) (stack w86 (stack
              w87 (stack w88 (stack 1 (stack w89 (@Pack.Slots.nil 3476))))))));
          let w154 := step (start w98);
          let w156 := step (step w154);
          let w162 := @RealTerm.zero;
          let w163 := @Rules.L false 1;
          let w164 := @Rules.log_one_rule false;
          let w165 := @RealTerm.eqGe w163 w162 w164;
          let w166 := @Rules.one_rule;
          let w171 := @Pack.Slots.nil 12;
          let w174 := stack (Real.exp U) (stack (Real.exp U + 1) (stack 1 w171));
          let w186 := step (start w174);
          let w188 := plusW (step w186);
          let w192 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w174;
          let w193 := Pack.zeroM w192;
          let w194 := plusW (start w174);
          let w195 := @Rules.exp_false U;
          let w197 := testLT w193 w194 w195.1;
          let w203 := @Rules.add_rule (Real.exp U) 1;
          let w204 := testRev (aM (minusW (start w174)) (minusW (step w186))) (plusW w186) w203;
          let w215 := @Rules.L false (Real.exp U);
          let w221 := stack w215 (stack w57 (stack U (stack w86 (stack 1 (@Pack.Slots.nil 2400)))));
          let w255 := step (start w221);
          let w263 := step (step w255);
          let w267 := plusW (step w263);
          let w269 := @Rules.log_two_false;
          let w277 := plusW (step w255);
          let w294 := Pack.zeroP w192;
          let w299 := endLT w294 (minusW w186) 0 (sumW w197 (sumW (testLE w193 w188 (@RealTerm.weaken w162 1
              w166)) w204)) rfl;
          let w320 := start (stack (Real.exp U) (stack (Real.exp U + 1) (stack 1 (@Pack.Slots.nil 16))));
          let w328 := step (step w320);
          let w333 := stack (Real.exp U) (stack 1 w171);
          let w343 := step (start w333);
          let w347 := @RealTerm.scale 2 1;
          let w363 := stack w215 (stack w86 (stack w163 (stack 1 (@Pack.Slots.nil 160))));
          let w392 := step (start w363);
          let w390 := Pack.Env.mk 160 (Pack.up 160 (Pack.up 160 (Pack.up 160 (Pack.up 160 1)))) w363;
          let w401 := @RealTerm.eqLe w163 w162 w164;
          let w408 := step (step w392);
          let w427 := start (stack w86 (stack 1 (@Pack.Slots.nil 680)));
          let w444 := @chainWW 1 U w215 hU (@RealTerm.eqGe w215 U w195.2);
          let w474 := step (step w156);
          let w491 := step (step w474);
          let w493 := @Rules.mul_rules false ((Nat.cast M : ℝ)) U;
          let w506 := @Rules.Scale.linear ((Nat.cast 1 : ℝ)) 1 false 1 0 (@Rules.Scale.nat 1);
          let w508 := @chainSW w162 1 ((Nat.cast 1 : ℝ)) w166 (@RealTerm.eqGe ((Nat.cast 1 : ℝ)) 1 w506);
          let w510 := @Asym.natLe 1 M hM;
          let w511 := @chainSW w162 ((Nat.cast 1 : ℝ)) ((Nat.cast M : ℝ)) w508 w510;
          let w512 := @chainSW w162 1 U w166 hU;
          let w513 := w493.1 w511 w512;
          let w514 := w493.2.2.2.2.2.2.2.2.2.2.1 w513;
          let w529 := stack 1 (@Pack.Slots.nil 4);
          let w536 := Pack.zeroM (Pack.Env.mk 4 (Pack.up 4 1) w529);
          let w555 := @Rules.L false ((Nat.cast 1 : ℝ));
          let w560 := @chainWW w162 w555 w88 (@chainWW w162 w163 w555 w165 (@RealTerm.eqGe w555 w163
              (@Rules.compareEq false ((Nat.cast 1 : ℝ)) 1 w506))) (@liftLe false ((Nat.cast 1 : ℝ)) ((Nat.cast
              M : ℝ)) w510 w508);
          let w622 := stack ((Nat.cast M : ℝ) * U) (stack ((Nat.cast p.totalDegree : ℝ) * Rules.L false
              (Real.exp U + 1)) (stack (8 * ((Nat.cast M : ℝ) * U)) (stack R (stack (@Rules.L false ((Real.exp U
              + 1) ^ p.totalDegree)) (stack (@Rules.L false (‖p‖)) (stack (@Rules.L false (‖p‖ * (Real.exp U +
              1) ^ p.totalDegree)) (stack (R + 8 * ((Nat.cast M : ℝ) * U)) (stack (@Rules.L false (Real.exp (R +
              8 * ((Nat.cast M : ℝ) * U)))) (stack (@Rules.L false (Real.exp R)) (stack w215 (stack (@Rules.L
              false (Real.exp U * Real.exp R)) (stack U (stack 1 (@Pack.Slots.nil 92))))))))))))));
          let w687 := step (start w622);
          let w689 := step (step w687);
          let w691 := step (step w689);
          let w693 := step (step w691);
          let w695 := step (step w693);
          let w697 := step (step w695);
          let w700 := plusW (start w622);
          let w702 := @Monomial.Proof.single U;
          let w704 := @Monomial.Proof.right (U * 1);
          let w710 := @Monomial.Proof.single ((Nat.cast M : ℝ));
          let w722 := step (step w697);
          let w728 := @Rules.exp_false (R + 8 * ((Nat.cast M : ℝ) * U));
          let w738 := @Rules.exp_false R;
          let w751 := @Rules.pow_rules false (Real.exp U + 1) p.totalDegree;
          let w779 := @Rules.mul_rules false (Real.exp U) (Real.exp R);
          let w807 := ((((((@Rules.mul_rules false (‖p‖) ((Real.exp U + 1) ^ p.totalDegree)).2).2).2).2).2).2;
          let w819 := @RealTerm.le (‖p‖) w162;
          let w836 := stack w87 (stack w88 (stack w89 w171));
          let w842 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w836;
          let w845 := step (start w836);
          let w848 := Pack.zeroM w842;
          Classical.byContradiction (fun hB878 =>
          let w770b878 := @Asym.realNLe (‖p‖ * (Real.exp U + 1) ^ p.totalDegree) (Real.exp (R + 8 * ((Nat.cast M
              : ℝ) * U))) hB878;
          let w813b878 := @chainWS w162 (Real.exp (R + 8 * ((Nat.cast M : ℝ) * U))) (‖p‖ * (Real.exp U + 1) ^
              p.totalDegree) (@RealTerm.weaken w162 (Real.exp (R + 8 * ((Nat.cast M : ℝ) * U))) w728.1)
              w770b878;
          @splitGuard (@RealTerm.scale 4 ((Nat.cast M : ℝ) * U)) ((Nat.cast p.totalDegree : ℝ) * Rules.L false
              (Real.exp U + 1)) (fun hB579 => endW (sumW (sumW (mulW 99 (testLE (minusW (start w98)) (aP (plusW
              (step w156)) (sP 1 (plusW w156))) (@Rules.compareLe false false false 0 1 w57 U (@chainWS w162
              w163 w57 w165 (@Rules.compareLt false false false 0 0 1 (Real.exp U + 1) w166 (endLT w188 (minusW
              w186) 0 (sumW w197 w204) rfl))) (endLE (plusW w255) (sM 2 (minusW (step w255))) 99 (sumW (sumW
              (testLT (sM 100 (minusW w263)) (sP 70 w267) w269.2) (mulW 29 (testLT (Pack.zeroM (Pack.Env.mk 2400
              (Pack.up 2400 (Pack.up 2400 (Pack.up 2400 (Pack.up 2400 (Pack.up 2400 1))))) w221)) w267 w166)))
              (sumW (mulW 99 (testLE (minusW (step w263)) w277 hU)) (sumW (mulW 99 (testEq (minusW (start w221))
              w277 w195.2)) (mulW 99 (testLE (minusW w255) (aP (plusW (start w221)) (sP 1 (plusW w263)))
              (@Rules.compareLe false false false 0 1 (Real.exp U + 1) (Real.exp U) w299 (endLE (plusW (step
              w320)) (sM 2 (minusW w320)) 0 (sumW (testEq (minusW (step w320)) (aP (plusW w320) (plusW w328))
              w203) (testLE (minusW w328) (plusW w320) (endLE (plusW w343) (minusW (start w333)) 0 (sumW (testLT
              (sM 2 (minusW w343)) (plusW (start w333)) (@RealTerm.notLe (Real.exp U) w347 (@revLe (@RealTerm.le
              (Real.exp U) w347) w215 (@RealTerm.add w163 (@RealTerm.scale 1 w86)) (@Rules.compareLe false false
              false 0 1 (Real.exp U) 1 w195.1) (endLT (aP (plusW (step w392)) (sP 1 (plusW w392))) (minusW
              (start w363)) 9 (sumW (sumW (mulW 9 (testLE (minusW (step w392)) (Pack.zeroP w390) w401)) (testLT
              (sM 10 (minusW w392)) (sP 7 (plusW w408)) (endLT (sP 10 (plusW w427)) (sM 7 (minusW (step w427)))
              9 (testLT (sM 100 (minusW w427)) (sP 70 (plusW (step w427))) w269.2) rfl))) (sumW (mulW 9 (testLE
              (minusW w408) (plusW (start w363)) w444)) (mulW 2 (testLT (Pack.zeroM w390) (plusW w408) w166))))
              rfl)))) (testLT (Pack.zeroM (Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) w333)) (plusW w343) w166))
              rfl))) rfl))))))) rfl)))) (sumW (mulW 68 (testLT (Pack.zeroM (Pack.Env.mk 3476 (Pack.up 3476
              (Pack.up 3476 (Pack.up 3476 (Pack.up 3476 (Pack.up 3476 (Pack.up 3476 (Pack.up 3476 (Pack.up 3476
              1)))))))) w98)) (plusW (step w474)) w166)) (testLT (sM 69 (minusW (step w474))) (sP 100 (plusW
              w156)) w269.1))) (sumW (sumW (mulW 99 (testRev (aM (minusW w474) (minusW (step w156))) (plusW
              w491) w514)) (mulW 99 (testLE (minusW (step w154)) (aP (plusW w154) (plusW (start w98)))
              ((@Rules.weak_mul_rules false ((Nat.cast p.totalDegree : ℝ)) w57).1 (@chainWW 1 w215 w57 w444
              (@Rules.compareLe false false false 0 0 (Real.exp U) (Real.exp U + 1) w195.1 (endLE w194 (minusW
              w186) 0 (sumW w204 (testLE (nM w188) w294 (endLE (minusW (start w529)) w536 0 (testLT w536 (plusW
              (start w529)) w166) rfl))) rfl))))))) (sumW (mulW 99 (testLE (minusW w154) (plusW w474)
              (@Rules.weak_le false ((Nat.cast p.totalDegree : ℝ)) ((Nat.cast M : ℝ)) (@Asym.natLe p.totalDegree
              M hd) ((@Rules.nat_rules p.totalDegree).1) w560))) (mulW 99 (testLE (aM (minusW w491) (sM 2
              (minusW w156))) (plusW (step w154)) (@Rules.compareLe false false false 2 0 ((Nat.cast M : ℝ) * U)
              ((Nat.cast p.totalDegree : ℝ) * Rules.L false (Real.exp U + 1)) w513 hB579)))))) rfl) (fun hB876
              => endW (sumW (sumW (sumW (testLE (minusW (step w697)) w700 (@Project.posLe U 1 ((Nat.cast M : ℝ))
              U ((Nat.cast M : ℝ) * U) (@Monomial.Proof.join (U * 1) U (U * 1) (@Monomial.Proof.merge U 1 (U *
              1) 1 (U * 1) w702 (@Monomial.Proof.rfl' 1) w704) w702) (@Monomial.Proof.join (U * (Nat.cast M :
              ℝ)) ((Nat.cast M : ℝ) * U) ((Nat.cast M : ℝ) * (U * 1)) (@Monomial.Proof.merge U ((Nat.cast M :
              ℝ)) (U * 1) ((Nat.cast M : ℝ) * 1) ((Nat.cast M : ℝ) * (U * 1)) w702 w710 (@Monomial.Proof.takeR
              ((Nat.cast M : ℝ)) (U * 1) 1 (U * 1) w704)) (@Monomial.Proof.merge ((Nat.cast M : ℝ)) U ((Nat.cast
              M : ℝ) * 1) (U * 1) ((Nat.cast M : ℝ) * (U * 1)) w710 w702 (@Monomial.Proof.takeL ((Nat.cast M :
              ℝ)) 1 (U * 1) (U * 1) (@Monomial.Proof.left (U * 1))))) w512 ((@Rules.nat_rules M).2 w511))) (sumW
              (mulW 2 (testLT (Pack.zeroM (Pack.Env.mk 92 (Pack.up 92 (Pack.up 92 (Pack.up 92 (Pack.up 92
              (Pack.up 92 (Pack.up 92 (Pack.up 92 (Pack.up 92 (Pack.up 92 (Pack.up 92 (Pack.up 92 (Pack.up 92
              (Pack.up 92 (Pack.up 92 1)))))))))))))) w622)) (plusW w722) w166)) (testRev (minusW w693) (plusW
              (step w693)) w728.2))) (sumW (sumW (testEq (minusW (step w695)) (plusW (step w697)) w195.2)
              (testEq (minusW w695) (plusW w689) w738.2)) (sumW (testRev (aM (minusW w689) (minusW (step w687)))
              (plusW w693) (@Rules.add_rule R (8 * ((Nat.cast M : ℝ) * U)))) (testEq (minusW (step w689)) (plusW
              w687) w751.2.2.1)))) (sumW (sumW (testRev (sM 8 (minusW (start w622))) (plusW (step w687))
              (@Rules.Scale.linear (8 * ((Nat.cast M : ℝ) * U)) ((Nat.cast M : ℝ) * U) false 8 0
              (@Rules.Scale.left 8 ((Nat.cast M : ℝ) * U) false 8 1 (@Rules.Scale.nat 8)))) (sumW (testLT
              (minusW (step w693)) (plusW (step w691)) (@liftLt false (Real.exp (R + 8 * ((Nat.cast M : ℝ) *
              U))) (‖p‖ * (Real.exp U + 1) ^ p.totalDegree) w770b878 w728.1)) (testEq (minusW w697) (aP (plusW
              (step w695)) (plusW w695)) (w779.2.2.2.2.2.2.2.2.2.2.1 (w779.1 w195.1 w738.1))))) (sumW (sumW
              (testEq (minusW (step w691)) (aP (plusW w691) (plusW (step w689))) (w807.2.2.2.2.1 w813b878))
              (testLE (minusW w691) (plusW w697) (@liftLe false (‖p‖) (Real.exp U * Real.exp R) hn
              (@RealTerm.notLe (‖p‖) w162 (@revLe w819 (‖p‖ * (Real.exp U + 1) ^ p.totalDegree) w162 (@skipGuard
              w819 (@RealTerm.le w162 ((Real.exp U + 1) ^ p.totalDegree)) (@RealTerm.le (‖p‖ * (Real.exp U + 1)
              ^ p.totalDegree) w162) w807.1 (w751.1 (@RealTerm.weaken w162 (Real.exp U + 1) w299)))
              w813b878))))) (sumW (mulW 2 (testLE (minusW w722) w700 (@RealTerm.notLt ((Nat.cast M : ℝ) * U) 1
              (@revLt (@RealTerm.lt ((Nat.cast M : ℝ) * U) 1) w89 w163 (@Rules.compareLt false false false 0 0
              ((Nat.cast M : ℝ) * U) 1 w513) (@chainWW w163 w162 w89 w401 (endLE (Pack.zeroP w842) (minusW (step
              w845)) 0 (sumW (testLE w848 (plusW w845) w560) (sumW (testLE w848 (plusW (start w836)) (@chainWW
              w162 w163 w87 w165 (@liftLe false 1 U hU w166))) (testRev (aM (minusW w845) (minusW (start w836)))
              (plusW (step w845)) w514))) rfl)))))) (testLT (minusW w687) (sP 4 w700) hB876))))) rfl)))

/-! ## Quotient -/

omit [NumberField L] in
lemma Modest.mul_bound {p : MvPolynomial ι ℤ} (hp : Modest b M R p)
    (y : 𝓞 L) (J : ℝ) (α : Mon ι (s - 1)) (v : InfinitePlace L) (hy : v (y : L) ≤ exp J) :
    v (((y • jetAt s b p) α : 𝓞 L) : L) ≤ exp (J + R) := by
  change v (algebraMap (𝓞 L) L (y * jetAt s b p α)) ≤ _
  rw [map_mul, map_mul, exp_add]
  exact mul_le_mul hy (hp.coeff_le α.val v) (apply_nonneg v _) (exp_pos _).le

variable [Finite ι]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Small numerator and denominator by pigeonhole. For input of log-house `J`,
we only pay for this `J` in the numerator, with coefficient 1. -/
lemma quotient (hs : 0 < s)
    {idx : Fin (Module.finrank ℚ L) → Mon ι m} {σ : Fin (Module.finrank ℚ L) → (𝓞 L →+* ℂ)}
    (hz : IsUnit (evalMat idx fun i => σ i ∘ b))
    (hU : 1 ≤ U) (hb : ∀ i (v : InfinitePlace L), v (b i : L) ≤ exp U)
    (hc : ((Module.finrank ℚ L) : ℝ) * (Fintype.card (Mon ι (s - 1))) ≤ exp U)
    (hdeg : s * (s * m) + s ≤ M) (hR : (64 : ℝ) * (Fintype.card (Mon ι (s - 1))) * (M * U) ≤ R)
    (y : 𝓞 L) {J : ℝ} (hJ : 0 ≤ J) (hy : ∀ v : InfinitePlace L, v (y : L) ≤ exp J) :
    ∃ P Q : MvPolynomial ι ℤ,
      Modest b M (2 * R) P ∧ Modest b M (J + 2 * R) Q ∧
      constantCoeff (expandAt b P) ≠ 0 ∧ jetAt s b Q = y • jetAt s b P := by
  classical
  obtain ⟨idx', hi⟩ := injective_jet_sparse hz hs
  let p (a : Box (Fin (Module.finrank ℚ L)) R) := sparse idx (boxVal a)
  let q (c : Box (Fin (Module.finrank ℚ L) × (Mon ι (s - 1))) (J + R)) := sparse idx' (boxVal c)
  have hm : m ≤ M := by exact (
          let w60 := stack (@Rules.L true ((Nat.cast s : ℝ))) (stack (@Rules.L true ((Nat.cast s : ℝ) *
              (Nat.cast (s * m) : ℝ))) (stack (@Rules.L true ((Nat.cast (s * (s * m)) : ℝ))) (stack (@Rules.L
              true ((Nat.cast M : ℝ))) (stack (@Rules.L true ((Nat.cast (s * (s * m) + s) : ℝ))) (stack
              (@Rules.L true ((Nat.cast s : ℝ) * ((Nat.cast s : ℝ) * (Nat.cast m : ℝ)))) (stack (@Rules.L true
              1) (stack (@Rules.L true ((Nat.cast m : ℝ))) (stack (@Rules.L true ((Nat.cast s : ℝ) * (Nat.cast m
              : ℝ))) (@Pack.Slots.nil 44)))))))));
          let w105 := step (start w60);
          let w108 := step (step w105);
          let w111 := @RealTerm.zero;
          let w112 := @Rules.mul_rules true ((Nat.cast s : ℝ)) ((Nat.cast s : ℝ) * (Nat.cast m : ℝ));
          let w118 := @RealTerm.eqGe ((Nat.cast 0 : ℝ)) w111 (@Rules.Scale.zeroLinear ((Nat.cast 0 : ℝ)) 1 false
              1 (@Rules.Scale.nat 0));
          let w120 := @Asym.natLt 0 s hs;
          let w122 := @chainWS w111 ((Nat.cast 0 : ℝ)) ((Nat.cast s : ℝ)) w118 w120.1;
          let w123 := @Rules.mul_rules true ((Nat.cast s : ℝ)) ((Nat.cast m : ℝ));
          let w135 := @Monomial.Proof.dist ((Nat.cast s : ℝ)) ((Nat.cast (s * m) : ℝ)) ((Nat.cast s : ℝ) *
              (Nat.cast m : ℝ)) ((Nat.cast s : ℝ) * (Nat.cast (s * m) : ℝ)) ((Nat.cast s : ℝ) * ((Nat.cast s :
              ℝ) * (Nat.cast m : ℝ))) (@Monomial.Proof.rfl' ((Nat.cast s : ℝ) * (Nat.cast (s * m) : ℝ)))
              (@Monomial.Proof.rfl' ((Nat.cast s : ℝ) * ((Nat.cast s : ℝ) * (Nat.cast m : ℝ)))) (@Rules.nat_mul
              s m);
          let w138 := @Rules.nat_mul s (s * m);
          let w145 := @Pack.Slots.nil 12;
          let w148 := stack ((Nat.cast (s * (s * m)) : ℝ)) (stack ((Nat.cast (s * (s * m) + s) : ℝ)) (stack
              ((Nat.cast s : ℝ)) w145));
          let w160 := plusW (start w148);
          let w161 := step (start w148);
          let w173 := testRev (aM (minusW (start w148)) (minusW (step w161))) (plusW w161) (@Rules.nat_add (s *
              (s * m)) s);
          let w175 := plusW (step w161);
          let w165 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w148;
          let w177 := Pack.zeroP w165;
          let w183 := stack ((Nat.cast s : ℝ)) (stack 1 (@Pack.Slots.nil 8));
          let w194 := Pack.zeroM (Pack.Env.mk 8 (Pack.up 8 (Pack.up 8 1)) w183);
          let w195 := step (start w183);
          let w200 := stack ((Nat.cast s : ℝ)) (stack ((Nat.cast 0 : ℝ)) (stack 1 w145));
          let w206 := step (start w200);
          let w225 := @Rules.one_rule;
          let w235 := step (step w108);
          let w255 := @Asym.natLe (s * (s * m) + s) M hdeg;
          let w260 := Pack.zeroM w165;
          let w267 := endLT w177 (minusW w161) 0 (sumW (testLE w260 w160 ((@Rules.nat_rules (s * (s * m))).1))
              (sumW (testLT w260 w175 w122) w173)) rfl;
          let w271 := step (step w235);
          let w278 := minusW (start w60);
          Classical.byContradiction (fun hB323 =>
          let w128b323 := (@Asym.natNLe m M hB323).1;
          let w130b323 := w123.1 w122 (@chainWS w111 ((Nat.cast M : ℝ)) ((Nat.cast m : ℝ)) ((@Rules.nat_rules
              M).1) w128b323);
          let w131b323 := w112.1 w122 w130b323;
          endW (sumW (sumW (sumW (testLE (minusW (step w105)) (plusW (step w108)) (@Rules.compareLe true false
              false 0 0 ((Nat.cast (s * (s * m)) : ℝ)) ((Nat.cast (s * (s * m) + s) : ℝ)) (@chainSW w111
              ((Nat.cast s : ℝ) * (Nat.cast (s * m) : ℝ)) ((Nat.cast (s * (s * m)) : ℝ)) (@chainSW w111
              ((Nat.cast s : ℝ) * ((Nat.cast s : ℝ) * (Nat.cast m : ℝ))) ((Nat.cast s : ℝ) * (Nat.cast (s * m) :
              ℝ)) w131b323 (@RealTerm.eqGe ((Nat.cast s : ℝ) * (Nat.cast (s * m) : ℝ)) ((Nat.cast s : ℝ) *
              ((Nat.cast s : ℝ) * (Nat.cast m : ℝ))) w135)) (@RealTerm.eqGe ((Nat.cast (s * (s * m)) : ℝ))
              ((Nat.cast s : ℝ) * (Nat.cast (s * m) : ℝ)) w138)) (endLE w160 (minusW w161) 0 (sumW w173 (testLE
              (nM w175) w177 (endLE (minusW (start w183)) w194 0 (sumW (testLE (minusW w195) (plusW (start
              w183)) (endLE (plusW (step w206)) (minusW (start w200)) 0 (sumW (testLE (Pack.zeroM (Pack.Env.mk
              12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w200)) (plusW w206) w118) (testLE (aM (minusW w206)
              (minusW (step w206))) (plusW (start w200)) w120.2)) rfl)) (testLT w194 (plusW w195) w225)) rfl)))
              rfl))) (mulW 1 (testRev (Pack.zeroM (Pack.Env.mk 44 (Pack.up 44 (Pack.up 44 (Pack.up 44 (Pack.up
              44 (Pack.up 44 (Pack.up 44 (Pack.up 44 (Pack.up 44 (Pack.up 44 1))))))))) w60)) (plusW (step
              w235)) (@Rules.log_one_rule true)))) (sumW (testRev (minusW w105) (plusW (step w105))
              (@Rules.compareEq true ((Nat.cast (s * (s * m)) : ℝ)) ((Nat.cast s : ℝ) * (Nat.cast (s * m) : ℝ))
              w138)) (testRev (minusW w235) (plusW w105) (@Rules.compareEq true ((Nat.cast s : ℝ) * (Nat.cast (s
              * m) : ℝ)) ((Nat.cast s : ℝ) * ((Nat.cast s : ℝ) * (Nat.cast m : ℝ))) w135)))) (sumW (sumW (testLE
              (minusW (step w108)) (plusW w108) (@liftLe true ((Nat.cast (s * (s * m) + s) : ℝ)) ((Nat.cast M :
              ℝ)) w255 w267)) (testLT (minusW w108) (plusW w271) (@liftLt true ((Nat.cast M : ℝ)) ((Nat.cast m :
              ℝ)) w128b323 (@chainSW w111 ((Nat.cast (s * (s * m) + s) : ℝ)) ((Nat.cast M : ℝ)) w267 w255))))
              (sumW (testRev (aM w278 (minusW w271)) (plusW (step w271)) (w123.2.2.2.2.2.2.2.2.2.2.1 w130b323))
              (sumW (testRev (aM w278 (minusW (step w271))) (plusW w235) (w112.2.2.2.2.2.2.2.2.2.2.1 w131b323))
              (mulW 1 (testLE (minusW (step w235)) (plusW (start w60)) (@liftLe true 1 ((Nat.cast s : ℝ))
              ((@Rules.nat_rules s).2 w122) w225))))))) rfl))
  have hM : 1 ≤ M := by omega
  have hj : 1 ≤ ((Fintype.card (Mon ι (s - 1))) : ℝ) := by exact_mod_cast Fintype.card_pos
  let E := 8 * (M * U)
  have hp a : Modest b M (R + E) (p a) :=
    modest_box idx hm hM hU hb (by
      rw [Fintype.card_fin]
      exact (le_mul_of_one_le_right (by positivity) hj).trans hc) a
  have hq c : Modest b M (J + R + E) (q c) :=
    modest_box idx' hdeg hM hU hb (by
      simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using hc) c

  have hpb a (α : (Mon ι (s - 1))) (v : InfinitePlace L) :
      v (((y • jetAt s b (p a)) α : 𝓞 L) : L) ≤ exp (J + R + E) := by
    rw [add_assoc]
    exact (hp a).mul_bound y J α v (hy v)
  have hE : (Fintype.card (Mon ι (s - 1))) * (E + 4) < R := by exact (
          let w68 := @Rules.L true (8 * ((Nat.cast M : ℝ) * U));
          let w69 := @Rules.Scale.K true 2 1;
          let w75 := @Rules.L true ((Nat.cast M : ℝ) * U);
          let w97 := @Rules.L true 2;
          let w99 := @Rules.Scale.K true 8 1;
          let w116 := stack w68 (stack w69 (stack (@Rules.Scale.K true 64 1) (stack (@Rules.L true (8 *
              ((Nat.cast M : ℝ) * U) + 4)) (stack (@Rules.L true ((Nat.cast (Fintype.card (Mon ι (s - 1))) :
              ℝ))) (stack (@Rules.L true ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * (8 * ((Nat.cast M : ℝ)
              * U) + 4))) (stack w75 (stack (@Rules.L true (64 * (Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)))
              (stack (@Rules.L true (64 * (Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * ((Nat.cast M : ℝ) *
              U))) (stack w97 (stack (@Rules.L true R) (stack w99 (stack 1 (@Pack.Slots.nil 84)))))))))))));
          let w184 := step (start w116);
          let w186 := step (step w184);
          let w190 := step (step w186);
          let w192 := step (step w190);
          let w194 := step (step w192);
          let w202 := @Pack.Slots.nil 12;
          let w205 := stack 4 (stack (8 * ((Nat.cast M : ℝ) * U)) (stack (8 * ((Nat.cast M : ℝ) * U) + 4)
              w202));
          let w219 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w205;
          let w222 := step (start w205);
          let w227 := Pack.zeroM w219;
          let w217 := @RealTerm.zero;
          let w229 := @RealTerm.le (8 * ((Nat.cast M : ℝ) * U)) w217;
          let w237 := @Pack.Slots.nil 36;
          let w239 := stack ((Nat.cast M : ℝ) * U) (stack (8 * ((Nat.cast M : ℝ) * U)) w237);
          let w250 := Pack.Env.mk 36 (Pack.up 36 (Pack.up 36 1)) w239;
          let w253 := step (start w239);
          let w257 := @Rules.mul_rules true ((Nat.cast M : ℝ)) U;
          let w264 := @Rules.one_rule;
          let w266 := @chainSW w217 1 U w264 hU;
          let w268 := w257.2.2.2.2.1 ((@Rules.nat_rules M).1) (@RealTerm.weaken w217 U w266);
          let w276 := @Rules.Scale.left 8 ((Nat.cast M : ℝ) * U) false 8 1 (@Rules.Scale.nat 8);
          let w277 := @Rules.Scale.linear (8 * ((Nat.cast M : ℝ) * U)) ((Nat.cast M : ℝ) * U) false 8 0 w276;
          let w284 := stack w75 (stack w68 (stack w99 w202));
          let w290 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w284;
          let w293 := step (start w284);
          let w295 := Pack.zeroM w290;
          let w297 := @Rules.L true U;
          let w298 := @Rules.L true ((Nat.cast M : ℝ));
          let w301 := stack w75 (stack w297 (stack w298 w202));
          let w306 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w301;
          let w310 := Pack.zeroM w306;
          let w311 := step (start w301);
          let w315 := @Rules.L true ((Nat.cast 1 : ℝ));
          let w316 := @Rules.L true 1;
          let w317 := @Rules.log_one_rule true;
          let w318 := @RealTerm.eqGe w316 w217 w317;
          let w320 := @Rules.Scale.linear ((Nat.cast 1 : ℝ)) 1 false 1 0 (@Rules.Scale.nat 1);
          let w325 := @Asym.natLe 1 M hM;
          let w327 := @chainSW w217 1 ((Nat.cast 1 : ℝ)) w264 (@RealTerm.eqGe ((Nat.cast 1 : ℝ)) 1 w320);
          let w347 := w257.1 (@chainSW w217 ((Nat.cast 1 : ℝ)) ((Nat.cast M : ℝ)) w327 w325) w266;
          let w352 := endLE (Pack.zeroP w306) (minusW (start w301)) 0 (sumW (testLE w310 (plusW (step w311))
              (@chainWW w217 w315 w298 (@chainWW w217 w316 w315 w318 (@RealTerm.eqGe w315 w316 (@Rules.compareEq
              true ((Nat.cast 1 : ℝ)) 1 w320))) (@liftLe true ((Nat.cast 1 : ℝ)) ((Nat.cast M : ℝ)) w325 w327)))
              (sumW (testLE w310 (plusW w311) (@chainWW w217 w316 w297 w318 (@liftLe true 1 U hU w264)))
              (testRev (aM (minusW (step w311)) (minusW w311)) (plusW (start w301)) (w257.2.2.2.2.2.2.2.2.2.2.1
              w347)))) rfl;
          let w359 := @Pack.Slots.nil 16;
          let w361 := stack w69 (stack w99 w359);
          let w371 := Pack.Env.mk 16 (Pack.up 16 (Pack.up 16 1)) w361;
          let w374 := step (start w361);
          let w379 := @Rules.Scale.linear w97 1 false 1 0 @Rules.Scale.logTwo;
          let w380 := @RealTerm.eqGe w97 1 w379;
          let w382 := @Rules.Scale.K2 true;
          let w383 := @RealTerm.eqGe w69 w97 w382;
          let w391 := @Rules.Scale.Kpower true 8 3 2 rfl;
          let w402 := (@Rules.Scale.lift true (8 * ((Nat.cast M : ℝ) * U)) ((Nat.cast M : ℝ) * U) false 8 1 w276
              rfl).1 w347;
          let w408 := @RealTerm.notLe (8 * ((Nat.cast M : ℝ) * U)) w217 (@revEq w229 w68 w217 (@skipGuard w229
              (@RealTerm.le w217 (8 * ((Nat.cast M : ℝ) * U))) (@RealTerm.eq w68 w217) ((@Rules.log_rules true
              (8 * ((Nat.cast M : ℝ) * U))).1) (endLE (Pack.zeroP w250) (minusW w253) 0 (sumW (mulW 7 (testLE
              (Pack.zeroM w250) (plusW (start w239)) w268)) (testRev (sM 8 (minusW (start w239))) (plusW w253)
              w277)) rfl)) (endLT (Pack.zeroP w290) (minusW w293) 0 (sumW (testLE w295 (plusW (start w284))
              w352) (sumW (testLT w295 (plusW (step w293)) (endLT (Pack.zeroP w371) (minusW w374) 0 (sumW (mulW
              2 (testLT (Pack.zeroM w371) (plusW (start w361)) (@chainSW w217 w97 w69 (@chainSW w217 1 w97 w264
              w380) w383))) (testRev (sM 3 (minusW (start w361))) (plusW w374) w391)) rfl)) (testRev (aM (minusW
              (start w284)) (minusW (step w293))) (plusW w293) w402))) rfl));
          let w414 := @Pack.Slots.nil 20;
          let w416 := stack 4 (stack 1 w414);
          let w427 := Pack.Env.mk 20 (Pack.up 20 (Pack.up 20 1)) w416;
          let w432 := step (start w416);
          let w441 := @Rules.Scale.linear 4 1 false 4 0 (@Rules.Scale.nat 4);
          let w452 := @Rules.add_rule (8 * ((Nat.cast M : ℝ) * U)) 4;
          let w473 := start (stack 4 (stack (8 * ((Nat.cast M : ℝ) * U)) (stack (8 * ((Nat.cast M : ℝ) * U) + 4)
              w359)));
          let w475 := step (step w473);
          let w481 := plusW (step w473);
          let w493 := stack 4 (stack (8 * ((Nat.cast M : ℝ) * U)) (stack 1 (@Pack.Slots.nil 40)));
          let w510 := step (start w493);
          let w515 := plusW (step w510);
          let w436 := @RealTerm.scale 4 1;
          let w519 := @RealTerm.scale 8 1;
          let w536 := stack w68 (stack w97 (stack w316 (stack 1 (@Pack.Slots.nil 32))));
          let w556 := step (start w536);
          let w568 := step (step w556);
          let w586 := stack w75 (stack w68 (stack w99 (stack 1 (@Pack.Slots.nil 24))));
          let w605 := step (start w586);
          let w607 := step (step w605);
          let w638 := start (stack w69 (stack 1 (stack w99 (@Pack.Slots.nil 28))));
          let w642 := step (step w638);
          let w684 := step (step w194);
          let w716 := @Rules.Scale.left 64 ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) false 64 1
              (@Rules.Scale.nat 64);
          let w719 := @chainSW w217 1 ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) w264 hj;
          let w732 := @Rules.mul_rules true (64 * (Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) ((Nat.cast M :
              ℝ) * U);
          let w748 := stack (64 * (Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) (stack ((Nat.cast (Fintype.card
              (Mon ι (s - 1))) : ℝ)) (@Pack.Slots.nil 260));
          let w759 := Pack.Env.mk 260 (Pack.up 260 (Pack.up 260 1)) w748;
          let w764 := step (start w748);
          let w776 := w732.1 (endLT (Pack.zeroP w759) (minusW (start w748)) 0 (sumW (mulW 63 (testLT (Pack.zeroM
              w759) (plusW w764) w719)) (testRev (sM 64 (minusW w764)) (plusW (start w748)) (@Rules.Scale.linear
              (64 * (Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) ((Nat.cast (Fintype.card (Mon ι (s - 1))) :
              ℝ)) false 64 0 w716))) rfl) w347;
          let w806 := stack ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * 4) (stack ((Nat.cast (Fintype.card
              (Mon ι (s - 1))) : ℝ) * (8 * ((Nat.cast M : ℝ) * U))) (stack ((Nat.cast (Fintype.card (Mon ι (s -
              1))) : ℝ) * (8 * ((Nat.cast M : ℝ) * U) + 4)) w202));
          let w807 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w806;
          let w810 := step (start w806);
          let w813 := Pack.zeroM w807;
          let w817 := stack ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * (8 * ((Nat.cast M : ℝ) * U)))
              (stack ((Nat.cast M : ℝ) * U * (Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) w237);
          let w823 := Pack.Env.mk 36 (Pack.up 36 (Pack.up 36 1)) w817;
          let w828 := step (start w817);
          let w844 := @Monomial.Proof.rfl' ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * (8 * ((Nat.cast M :
              ℝ) * U)));
          let w850 := @Monomial.Proof.single ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ));
          let w856 := @Monomial.Proof.merge ((Nat.cast M : ℝ)) U ((Nat.cast M : ℝ) * 1) (U * 1) (U * ((Nat.cast
              M : ℝ) * 1)) (@Monomial.Proof.single ((Nat.cast M : ℝ))) (@Monomial.Proof.single U)
              (@Monomial.Proof.takeR U ((Nat.cast M : ℝ) * 1) 1 ((Nat.cast M : ℝ) * 1) (@Monomial.Proof.right
              ((Nat.cast M : ℝ) * 1)));
          let w872 := stack ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * 4) (stack ((Nat.cast (Fintype.card
              (Mon ι (s - 1))) : ℝ)) w414);
          let w873 := Pack.Env.mk 20 (Pack.up 20 (Pack.up 20 1)) w872;
          let w878 := step (start w872);
          let w886 := @Monomial.Proof.rfl' ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * 4);
          Classical.byContradiction (fun hB923 => endW (sumW (sumW (sumW (testLE (minusW w186) (aP (plusW (start
              w116)) (sP 1 (plusW w194))) (@Rules.compareLe true false false 0 1 (8 * ((Nat.cast M : ℝ) * U) +
              4) (8 * ((Nat.cast M : ℝ) * U)) (endLT (Pack.zeroP w219) (minusW (step w222)) 0 (sumW (testLT w227
              (plusW w222) w408) (sumW (testLE w227 (plusW (start w205)) (@RealTerm.weaken w217 4 (endLT
              (Pack.zeroP w427) (minusW (start w416)) 0 (sumW (mulW 3 (testLT (Pack.zeroM w427) (plusW w432)
              w264)) (testRev (sM 4 (minusW w432)) (plusW (start w416)) w441)) rfl))) (testRev (aM (minusW w222)
              (minusW (start w205))) (plusW (step w222)) w452))) rfl) (endLE (plusW w475) (sM 2 (minusW (step
              w473))) 0 (sumW (testEq (minusW w475) (aP w481 (plusW w473)) w452) (testLE (minusW w473) w481
              (endLE (plusW (start w493)) (minusW w510) 0 (sumW (testLE (minusW (start w493)) (sP 4 w515)
              (@RealTerm.eqLe 4 w436 w441)) (sumW (testLE (sM 8 (minusW (step w510))) (plusW w510)
              (@RealTerm.notLt (8 * ((Nat.cast M : ℝ) * U)) w519 (@revLt (@RealTerm.lt (8 * ((Nat.cast M : ℝ) *
              U)) w519) w68 (@RealTerm.add w316 (@RealTerm.scale 3 w97)) (@Rules.compareLt true false false 0 3
              (8 * ((Nat.cast M : ℝ) * U)) 1 w408) (endLE (aP (plusW (step w556)) (sP 3 (plusW w556))) (minusW
              (start w536)) 0 (sumW (testLE (minusW (step w556)) (Pack.zeroP (Pack.Env.mk 32 (Pack.up 32
              (Pack.up 32 (Pack.up 32 (Pack.up 32 1)))) w536)) (@RealTerm.eqLe w316 w217 w317)) (sumW (mulW 2
              (testLE (minusW w556) (plusW w568) (@RealTerm.eqLe w97 1 w379))) (testLE (sM 3 (minusW w568))
              (plusW (start w536)) (endLE (sP 3 (plusW w607)) (minusW w605) 0 (sumW (testLE (Pack.zeroM
              (Pack.Env.mk 24 (Pack.up 24 (Pack.up 24 (Pack.up 24 (Pack.up 24 1)))) w586)) (plusW (start w586))
              w352) (sumW (testLE (sM 3 (minusW w607)) (plusW (step w605)) (endLE (sP 3 (plusW (step w638)))
              (minusW w642) 0 (sumW (mulW 2 (testLE (minusW (step w638)) (plusW w638) (@chainWW 1 w97 w69 w380
              w383))) (testRev (sM 3 (minusW w638)) (plusW w642) w391)) rfl)) (testRev (aM (minusW (start w586))
              (minusW (step w605))) (plusW w605) w402))) rfl)))) rfl)))) (mulW 3 (testLT (Pack.zeroM
              (Pack.Env.mk 40 (Pack.up 40 (Pack.up 40 (Pack.up 40 1))) w493)) w515 w264)))) rfl))) rfl))) (sumW
              (mulW 1 (testLT (Pack.zeroM (Pack.Env.mk 84 (Pack.up 84 (Pack.up 84 (Pack.up 84 (Pack.up 84
              (Pack.up 84 (Pack.up 84 (Pack.up 84 (Pack.up 84 (Pack.up 84 (Pack.up 84 (Pack.up 84 (Pack.up 84
              (Pack.up 84 1))))))))))))) w116)) (plusW (step w684)) w264)) (mulW 1 (testRev (minusW (step w684))
              (plusW w194) w379)))) (sumW (testRev (sM 6 (minusW w184)) (plusW (step w184)) (@Rules.Scale.Kpower
              true 64 6 2 rfl)) (sumW (mulW 2 (testRev (minusW w194) (plusW w184) w382)) (testEq (minusW w684)
              (sP 3 (plusW w184)) w391)))) (sumW (sumW (testRev (aM (minusW (step w186)) (minusW (step w184)))
              (plusW w192) ((@Rules.Scale.lift true (64 * (Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ))
              ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) false 64 1 w716 rfl).1 w719)) (sumW (testEq
              (minusW (start w116)) (aP (plusW (step w190)) (plusW w684)) w402) (testRev (aM (minusW w192)
              (minusW (step w190))) (plusW (step w192)) (w732.2.2.2.2.2.2.2.2.2.2.1 w776)))) (sumW (testLE
              (minusW (step w192)) (plusW (step w194)) (@liftLe true (64 * (Nat.cast (Fintype.card (Mon ι (s -
              1))) : ℝ) * ((Nat.cast M : ℝ) * U)) R hR w776)) (sumW (testEq (minusW w190) (aP (plusW (step
              w186)) (plusW w186)) ((((((((((((@Rules.mul_rules true ((Nat.cast (Fintype.card (Mon ι (s - 1))) :
              ℝ)) (8 * ((Nat.cast M : ℝ) * U) + 4)).2).2).2).2).2).2).2).2).2).2).1 (endLT (Pack.zeroP w807)
              (minusW (step w810)) 0 (sumW (testLE w813 (plusW w810) (endLE (Pack.zeroP w823) (minusW (start
              w817)) 0 (sumW (mulW 7 (testLE (Pack.zeroM w823) (plusW w828) ((((((@Rules.mul_rules true
              ((Nat.cast M : ℝ) * U) ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ))).2).2).2).2).1 w268
              ((@Rules.nat_rules (Fintype.card (Mon ι (s - 1)))).1)))) (testRev (sM 8 (minusW w828)) (plusW
              (start w817)) (@Monomial.Proof.dist ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) (8 *
              ((Nat.cast M : ℝ) * U)) (@RealTerm.scale 8 ((Nat.cast M : ℝ) * U)) ((Nat.cast (Fintype.card (Mon ι
              (s - 1))) : ℝ) * (8 * ((Nat.cast M : ℝ) * U))) (@RealTerm.scale 8 ((Nat.cast M : ℝ) * U *
              (Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ))) w844 (@Monomial.Proof.scale ((Nat.cast
              (Fintype.card (Mon ι (s - 1))) : ℝ)) 8 ((Nat.cast M : ℝ) * U) ((Nat.cast M : ℝ) * U * (Nat.cast
              (Fintype.card (Mon ι (s - 1))) : ℝ)) (@Monomial.Proof.join ((Nat.cast (Fintype.card (Mon ι (s -
              1))) : ℝ) * ((Nat.cast M : ℝ) * U)) ((Nat.cast M : ℝ) * U * (Nat.cast (Fintype.card (Mon ι (s -
              1))) : ℝ)) ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * (U * ((Nat.cast M : ℝ) * 1)))
              (@Monomial.Proof.merge ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) ((Nat.cast M : ℝ) * U)
              ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * 1) (U * ((Nat.cast M : ℝ) * 1)) ((Nat.cast
              (Fintype.card (Mon ι (s - 1))) : ℝ) * (U * ((Nat.cast M : ℝ) * 1))) w850 w856
              (@Monomial.Proof.takeL ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) 1 (U * ((Nat.cast M : ℝ) *
              1)) (U * ((Nat.cast M : ℝ) * 1)) (@Monomial.Proof.left (U * ((Nat.cast M : ℝ) * 1)))))
              (@Monomial.Proof.merge ((Nat.cast M : ℝ) * U) ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) (U *
              ((Nat.cast M : ℝ) * 1)) ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * 1) ((Nat.cast
              (Fintype.card (Mon ι (s - 1))) : ℝ) * (U * ((Nat.cast M : ℝ) * 1))) w856 w850
              (@Monomial.Proof.takeR ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) (U * ((Nat.cast M : ℝ) *
              1)) 1 (U * ((Nat.cast M : ℝ) * 1)) (@Monomial.Proof.right (U * ((Nat.cast M : ℝ) * 1)))))))
              w277))) rfl)) (sumW (testLT w813 (plusW (start w806)) (endLT (Pack.zeroP w873) (minusW (start
              w872)) 0 (sumW (mulW 3 (testLT (Pack.zeroM w873) (plusW w878) w719)) (testRev (sM 4 (minusW w878))
              (plusW (start w872)) (@Monomial.Proof.dist ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) 4 w436
              ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * 4) (@RealTerm.scale 4 ((Nat.cast (Fintype.card
              (Mon ι (s - 1))) : ℝ))) w886 (@Monomial.Proof.scale ((Nat.cast (Fintype.card (Mon ι (s - 1))) :
              ℝ)) 4 1 ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) (@Monomial.Proof.join ((Nat.cast
              (Fintype.card (Mon ι (s - 1))) : ℝ) * 1) ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ))
              ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * 1) (@Monomial.Proof.merge ((Nat.cast
              (Fintype.card (Mon ι (s - 1))) : ℝ)) 1 ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * 1) 1
              ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * 1) w850 (@Monomial.Proof.rfl' 1)
              (@Monomial.Proof.right ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * 1))) w850)) w441))) rfl))
              (testRev (aM (minusW w810) (minusW (start w806))) (plusW (step w810)) (@Monomial.Proof.dist
              ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) (8 * ((Nat.cast M : ℝ) * U) + 4) (@RealTerm.add (8
              * ((Nat.cast M : ℝ) * U)) 4) ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * (8 * ((Nat.cast M :
              ℝ) * U) + 4)) (@RealTerm.add ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * (8 * ((Nat.cast M :
              ℝ) * U))) ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * 4)) (@Monomial.Proof.rfl' ((Nat.cast
              (Fintype.card (Mon ι (s - 1))) : ℝ) * (8 * ((Nat.cast M : ℝ) * U) + 4))) (@Monomial.Proof.add
              ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) (8 * ((Nat.cast M : ℝ) * U)) 4 ((Nat.cast
              (Fintype.card (Mon ι (s - 1))) : ℝ) * (8 * ((Nat.cast M : ℝ) * U))) ((Nat.cast (Fintype.card (Mon
              ι (s - 1))) : ℝ) * 4) w844 w886) w452)))) rfl))) (testLE (minusW (step w194)) (plusW w190)
              (@liftLe true R ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * (8 * ((Nat.cast M : ℝ) * U) + 4))
              (@Asym.realNLt ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * (8 * ((Nat.cast M : ℝ) * U) + 4))
              R hB923) (@chainSW w217 (64 * (Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * ((Nat.cast M : ℝ) *
              U)) R w776 hR))))))) rfl))
  have hE0 : 0 ≤ E := by unfold E; positivity
  have hR' : E + 1 ≤ R := by exact (
          let w61 := stack ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * 4) (stack ((Nat.cast (Fintype.card
              (Mon ι (s - 1))) : ℝ) * E) (stack (E + 1) (stack R (stack ((Nat.cast (Fintype.card (Mon ι (s -
              1))) : ℝ) * (E + 4)) (stack E (stack ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) (stack 1
              (@Pack.Slots.nil 56))))))));
          let w105 := step (start w61);
          let w107 := step (step w105);
          let w109 := step (step w107);
          let w111 := step (step w109);
          let w120 := @Rules.one_rule;
          let w139 := @Rules.add_rule E 1;
          let w149 := @Monomial.Proof.rfl' ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * 4);
          let w152 := @Monomial.Proof.dist ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) (E + 4)
              (@RealTerm.add E 4) ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * (E + 4)) (@RealTerm.add
              ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * E) ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)
              * 4)) (@Monomial.Proof.rfl' ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * (E + 4)))
              (@Monomial.Proof.add ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) E 4 ((Nat.cast (Fintype.card
              (Mon ι (s - 1))) : ℝ) * E) ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * 4)
              (@Monomial.Proof.rfl' ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * E)) w149) (@Rules.add_rule
              E 4);
          let w159 := @RealTerm.scale 4 1;
          let w161 := @Monomial.Proof.single ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ));
          let w162 := @Monomial.Proof.rfl' 1;
          let w169 := @Monomial.Proof.dist ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) 4 w159 ((Nat.cast
              (Fintype.card (Mon ι (s - 1))) : ℝ) * 4) (@RealTerm.scale 4 ((Nat.cast (Fintype.card (Mon ι (s -
              1))) : ℝ))) w149 (@Monomial.Proof.scale ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) 4 1
              ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) (@Monomial.Proof.join ((Nat.cast (Fintype.card
              (Mon ι (s - 1))) : ℝ) * 1) ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) ((Nat.cast
              (Fintype.card (Mon ι (s - 1))) : ℝ) * 1) (@Monomial.Proof.merge ((Nat.cast (Fintype.card (Mon ι (s
              - 1))) : ℝ)) 1 ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * 1) 1 ((Nat.cast (Fintype.card (Mon
              ι (s - 1))) : ℝ) * 1) w161 w162 (@Monomial.Proof.right ((Nat.cast (Fintype.card (Mon ι (s - 1))) :
              ℝ) * 1))) w161)) (@Rules.Scale.linear 4 1 false 4 0 (@Rules.Scale.nat 4));
          let w174 := @Monomial.Proof.single E;
          let w175 := @Monomial.Proof.right (E * 1);
          let w191 := stack E (stack 1 (@Pack.Slots.nil 16));
          let w201 := Pack.Env.mk 16 (Pack.up 16 (Pack.up 16 1)) w191;
          let w208 := step (start w191);
          let w233 := start (stack (E + 1) (stack E (stack 1 (@Pack.Slots.nil 24))));
          let w235 := step (step w233);
          let w251 := stack ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * 4) (stack ((Nat.cast (Fintype.card
              (Mon ι (s - 1))) : ℝ) * E) (stack ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * (E + 4)) (stack
              1 (@Pack.Slots.nil 28))));
          let w270 := step (start w251);
          let w272 := step (step w270);
          let w312 := start (stack ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * 4) (stack ((Nat.cast
              (Fintype.card (Mon ι (s - 1))) : ℝ)) (stack 1 (@Pack.Slots.nil 36))));
          let w314 := step (step w312);
          Classical.byContradiction (fun hB360 =>
          let w131b360 := @Asym.realNLe (E + 1) R hB360;
          endW (sumW (sumW (sumW (mulW 3 (testLE (minusW w111) (plusW (step w109)) hj)) (mulW 2 (testLT
              (Pack.zeroM (Pack.Env.mk 56 (Pack.up 56 (Pack.up 56 (Pack.up 56 (Pack.up 56 (Pack.up 56 (Pack.up
              56 (Pack.up 56 (Pack.up 56 1)))))))) w61)) (plusW w111) w120))) (sumW (testLT (minusW (step w107))
              (plusW w107) hE) (testLT (minusW w107) (plusW (step w105)) w131b360))) (sumW (sumW (testEq (minusW
              (step w105)) (aP (plusW w109) (plusW w111)) w139) (testRev (aM (minusW w105) (minusW (start w61)))
              (plusW (step w107)) w152)) (sumW (testRev (sM 4 (minusW (step w109))) (plusW (start w61)) w169)
              (testLE (minusW w109) (plusW w105) (@Project.posLe E 1 ((Nat.cast (Fintype.card (Mon ι (s - 1))) :
              ℝ)) E ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * E) (@Monomial.Proof.join (E * 1) E (E * 1)
              (@Monomial.Proof.merge E 1 (E * 1) 1 (E * 1) w174 w162 w175) w174) (@Monomial.Proof.join (E *
              (Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * E)
              ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * (E * 1)) (@Monomial.Proof.merge E ((Nat.cast
              (Fintype.card (Mon ι (s - 1))) : ℝ)) (E * 1) ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * 1)
              ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * (E * 1)) w174 w161 (@Monomial.Proof.takeR
              ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) (E * 1) 1 (E * 1) w175)) (@Monomial.Proof.merge
              ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) E ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) *
              1) (E * 1) ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ) * (E * 1)) w161 w174
              (@Monomial.Proof.takeL ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ)) 1 (E * 1) (E * 1)
              (@Monomial.Proof.left (E * 1))))) (endLT (Pack.zeroP w201) (minusW (start w191)) 0 (sumW (testLT
              (sM 3 (minusW w208)) (plusW (start w191)) (endLT (sP 3 (plusW w235)) (minusW (step w233)) 0 (sumW
              (testLT (sM 4 (minusW w235)) (plusW w233) (@chainSW w159 R (E + 1) (@chainWS w159 ((Nat.cast
              (Fintype.card (Mon ι (s - 1))) : ℝ) * (E + 4)) R (endLE (sP 4 (plusW w272)) (minusW (step w270)) 0
              (sumW (testLE (Pack.zeroM (Pack.Env.mk 28 (Pack.up 28 (Pack.up 28 (Pack.up 28 (Pack.up 28 1))))
              w251)) (plusW w270) ((((((@Rules.mul_rules true ((Nat.cast (Fintype.card (Mon ι (s - 1))) : ℝ))
              E).2).2).2).2).1 ((@Rules.nat_rules (Fintype.card (Mon ι (s - 1)))).1) hE0)) (sumW (testLE (sM 4
              (minusW w272)) (plusW (start w251)) (endLE (sP 4 (plusW w314)) (minusW w312) 0 (sumW (mulW 3
              (testLE (minusW w314) (plusW (step w312)) hj)) (testRev (sM 4 (minusW (step w312))) (plusW w312)
              w169)) rfl)) (testRev (aM (minusW w270) (minusW (start w251))) (plusW (step w270)) w152))) rfl)
              hE) (@RealTerm.weaken R (E + 1) w131b360))) (testEq (minusW w233) (aP (plusW (step w233)) (plusW
              w235)) w139)) rfl)) (mulW 2 (testLT (Pack.zeroM w201) (plusW w208) w120))) rfl) hj))))) rfl))
  have hR0 : 0 ≤ R := by linarith only [hE0, hR']
  obtain ⟨a, a', c, c', hne, he⟩ :=
    collision (fun a => y • jetAt s b (p a)) (fun c => jetAt s b (q c))
      (by simpa only [Fintype.card_fin] using box_card (Fin (Module.finrank ℚ L)) R)
      (by simpa only [Fintype.card_prod, Fintype.card_fin] using box_card (Fin (Module.finrank ℚ L) × (Mon ι (s - 1))) (J + R))
      hpb (fun c α v => (hq c).coeff_le α.val v) (hi.comp boxVal_inj) (by positivity) hE

  refine ⟨p a - p a', q c - q c', (hp a).sub (hp a') (by linarith only [hR']),
    (hq c).sub (hq c') (by linarith only [hR']), ?_, ?_⟩
  · rw [map_sub, map_sub]
    exact sub_ne_zero.mpr ((injective_value_sparse hz).ne (boxVal_inj.ne hne))
  · rw [map_sub, map_sub, smul_sub]
    exact he

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

end
end
