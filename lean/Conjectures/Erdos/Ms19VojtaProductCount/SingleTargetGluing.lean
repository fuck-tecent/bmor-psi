import Conjectures.Erdos.Ms19VojtaProductCount.ShortRows
import Conjectures.Erdos.Ms19VojtaProductCount.BasePowers
import Conjectures.Erdos.Ms19VojtaProductCount.DerivativeIdealIdentity
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaWittJetRename.Jacobian_WittJets
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part042JetInverse
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part014Determinant
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Conjectures.Erdos.Ms19VojtaProductCount.JetRepresentatives
import Conjectures.Erdos.Ms19VojtaProductCount.JetAgreement
import Conjectures.Erdos.Ms19VojtaProductCount.GluingCorrection
import Conjectures.Erdos.Ms19VojtaProductCount.Rules
import Conjectures.Erdos.Ms19VojtaProductCount.LinearInequalities5

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Derivative Discrepancy

section

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open Preparation OAI.NumberTheory.ABC.Witt MvPolynomial Filter
open OAI.NumberTheory.Transcendence.PolyAction

variable {A D κ H c B K : ℝ}

section
variable (S : SeedData A D κ H c)
variable {p : ℕ}

private def pair (a : M S → ZMod p) (f : M S → Vars' S) : (WP (Vars' S) S.s (ZMod p)) :=
  ∑ j, C (a j) * (basePower p S.s (ι := Vars' S)) (f j)

private lemma deg_pair (a : M S → ZMod p) (f : M S → Vars' S) (hB : 1 ≤ B) :
    Deg (wt p) (B * (lastWeight p S.s)) (pair S a f) :=
  Deg.sum fun _ _ => ((deg_basePower _ _ _).mono
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hB)).C_mul _

private lemma short_pair (t : Target S B K) (a : M S → ZMod p) (i : M S) :
    Deg (scaledWt p (sizes H t.z)) ((t.T - 1 / B) * (lastWeight p S.s)) (pair S a (v S i)) := by
  refine Deg.sum fun j _ => ((deg_basePower_of_weight _ _ _ _).mono ?_).C_mul _
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa [scaledWt, wt] using t.short i j

variable [Fact p.Prime]

open scoped Classical in

private lemma choose_row (t : Target S B K) (h : ((mat S t.z).det : ZMod p) ≠ 0)
    (a : M S → ZMod p) (ha : a ≠ 0) :
    ∃ i, waeval (center p S.s t.z) (pair S a (v S i)) ≠ 0 := by
  rw [Int.cast_det] at h
  by_contra! hall
  refine ha (Matrix.eq_zero_of_mulVec_eq_zero h (funext fun i => ?_))
  rw [Matrix.mulVec, dotProduct_comm]
  simpa [pair, eval_basePower, dotProduct, mat] using hall i

private lemma jet_entry {L : ℕ} {z : Vars' S → ℤ} (hz : label S L z) (i j : M S) :
    Jet (center p S.s z) ((lastWeight p S.s) / 2) ((basePower p S.s (ι := Vars' S)) (v S i j))
      ((basePower p S.s (ι := Vars' S)) (u S i) * ((basePower p S.s (ι := Vars' S)) (seed S S.b) * evalVec _ ((basePower p S.s (ι := Vars' S)) ∘ seed S ∘ S.project) j) +
        (basePower p S.s (ι := Vars' S)) none ^ L * (basePower p S.s (ι := Vars' S)) (seed S S.d) * (basePower p S.s (ι := Vars' S)) (w S i j)) := by
  have h := jet_basePower p S.s z
  refine (h _).trans (Jet.symm ?_)
  rw [hz.2 i j, atom, Pi.smul_apply, smul_eq_mul, evalVec_prod, evalVec_prod]
  push_cast
  refine ((h _).mul ((h _).mul ?_)).add ((((h _).pow _).mul (h _)).mul (h _))
  exact Jet.prod fun _ _ => (h _).pow _

private lemma jet_pair {L : ℕ} {z : Vars' S → ℤ} (hz : label S L z)
    (a : M S → ZMod p) (i : M S) :
    Jet (center p S.s z) ((lastWeight p S.s) / 2) (pair S a (v S i))
      ((basePower p S.s (ι := Vars' S)) none ^ L * (basePower p S.s (ι := Vars' S)) (seed S S.d) * pair S a (w S i) +
        (basePower p S.s (ι := Vars' S)) (u S i) * (basePower p S.s (ι := Vars' S)) (seed S S.b) * aeval ((basePower p S.s (ι := Vars' S)) ∘ seed S ∘ S.project) (fromCoeffs a)) := by
  unfold pair
  rw [aeval_fromCoeffs, algebraMap_eq, dotProduct, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Jet.sum fun j _ => ((jet_entry S hz i j).mul_left _).trans (Jet.of_eq ?_)
  rw [mul_add, add_comm]
  congr 1
  · exact mul_left_comm ..
  · rw [← mul_assoc ((basePower p S.s (ι := Vars' S)) _)]
    exact mul_left_comm ..

private def inc : WP S.τ S.s (ZMod p) →ₐ[ZMod p] (WP (Vars' S) S.s (ZMod p)) :=
  rename (Prod.map (seed S ∘ S.project) id)

private lemma inc_aeval (g : MvPolynomial S.τ (ZMod p)) :
    inc S (aeval (basePower p S.s) g) = aeval ((basePower p S.s (ι := Vars' S)) ∘ seed S ∘ S.project) g := by
  rw [comp_aeval_apply]
  simp only [inc, basePower, map_pow, rename_X]
  rfl

variable (h : Setup A D κ H c B K) (t : Target S B K)
variable (F : Finset (Vars' S → ℤ)) (f : WP S.τ S.s (ZMod p))
    (hf : SeedPolynomial A S.project (sizes H S.z₀) S.b S.d
      (F.image fun z => z ∘ seed S) f)
include h hf

private lemma import_jet (α : S.τ × Fin S.s →₀ ℕ)
    (hα : Finsupp.weight (wt p) α ≤ (lastWeight p S.s) / 4) :
    ∃ Y Z : (WP (Vars' S) S.s (ZMod p)), Deg (wt p) (B * (lastWeight p S.s)) Y ∧ Deg (wt p) (B * (lastWeight p S.s)) Z ∧
      Deg (scaledWt p (sizes H t.z)) ((sizes H t.z (seed S S.d) - 1 / B) * (lastWeight p S.s)) Y ∧
      ∀ z ∈ F,
        Jet (center p S.s z) ((lastWeight p S.s) / 2) ((basePower p S.s (ι := Vars' S)) (seed S S.b) * inc S (invDeriv p α f)) Y ∧
        Jet (center p S.s z) ((lastWeight p S.s) / 2) Y ((basePower p S.s (ι := Vars' S)) (seed S S.d) * Z) := by
  obtain ⟨Y, Z, dY, dZ, low, jet⟩ := hf.2.2 α hα
  have advance := mul_le_mul_of_nonneg_right h.AB (Nat.cast_nonneg (lastWeight p S.s))
  refine ⟨rename (Prod.map (seed S) id) Y, rename (Prod.map (seed S) id) Z,
    (dY.mono advance).rename (fun _ => le_rfl), (dZ.mono advance).rename (fun _ => le_rfl),
    ?_, ?_⟩
  · rw [← t.old] at low
    exact (low.mono (mul_le_mul_of_nonneg_right
      (sub_le_sub le_rfl (one_div_le_one_div_of_le h.Apos h.AB))
      (Nat.cast_nonneg _))).rename (fun _ => le_rfl)
  · intro z hz
    obtain ⟨j, k⟩ := jet _ (Finset.mem_image_of_mem _ hz)
    have j' := Charts.jet_rename (seed S) (z := center p S.s z) j
    have k' := Charts.jet_rename (seed S) (z := center p S.s z) k
    rw [map_mul, map_pow, rename_X, rename_rename] at j'
    rw [map_mul, map_pow, rename_X] at k'
    exact ⟨j', k'⟩

open scoped Classical in
private lemma discrepancy (hp : cut A < p)
    (det : ((mat S t.z).det : ZMod p) ≠ 0)
    (hF : ∀ z ∈ F, label S t.L z) :
    HasDiscrepancy p S.s B t.T H (.inl S.d) t.L t.z F := by

  obtain ⟨g, ng, dg, I, r, bounds, eqn⟩ := Elimination.identity A
    (le_trans (by norm_num) h.hA) S.τ S.cardτ S.s S.hs' p hp f hf.1
    (by rw [← lastWeight_cast]; exact hf.2.1)
  change aeval (basePower p S.s) g = _ at eqn
  rw [← lastWeight_cast] at bounds
  let a : M S → ZMod p := coeffVec _ g
  have ag : fromCoeffs a = g := fromCoeffs_coeffVec (Nat.le_floor dg)
  have na : a ≠ 0 := fun ha => ng (by rw [← ag, ha, map_zero])

  obtain ⟨i, hi⟩ := choose_row S t det a na
  let m (α : I) := (basePower p S.s (ι := Vars' S)) (u S i) * inc S (r α)
  choose Y Z dY dZ low jet using fun α : I =>
    import_jet S h t F f hf α (bounds α α.property).1
  refine ⟨I, inferInstance, pair S a (v S i), pair S a (w S i), m, Y, Z,
    deg_pair S a _ h.oneB, deg_pair S a _ h.oneB, ?_, dY, dZ, short_pair S t a i,
    low, hi, ?_⟩
  · intro α
    have hr : Deg (wt p) (cut A * (lastWeight p S.s)) (inc S (r α)) :=
      (bounds α α.property).2.rename fun _ => le_rfl
    refine ((deg_basePower _ _ _).mul hr).mono ?_
    rw [add_comm, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right h.cutB (Nat.cast_nonneg _)
  · intro z hz
    refine ⟨(jet_pair S (hF z hz) a i).trans ((Jet.refl _).add ?_),
      fun α => (jet α z hz).2⟩

    rw [ag, ← inc_aeval, eqn, ← Finset.sum_attach, map_sum, Finset.mul_sum]
    refine Jet.sum fun α _ => ?_
    rw [map_mul, mul_mul_mul_comm]
    exact (jet α z hz).1.mul_left _

end

theorem augment (h : Setup A D κ H c B K) (S : SeedData A D κ H c) :
    Nonempty (Augmented B K H) := by
  obtain ⟨t⟩ := target S h
  refine ⟨{
    s := S.s
    hs := S.hs
    hs' := S.hs'.trans h.AB
    ι := Vars S
    card := h.card_vars S
    label := label S t.L
    z₀ := t.z
    good := t.good
    small := t.small
    base := t.base
    d := .inl S.d
    L := t.L
    T := t.T
    hT := t.hT
    hT' := t.hT'
    value := t.value
    e := S.e
    e_ne := S.e_ne
    e_le := S.e_le.trans (Real.exp_monotone (mul_le_mul_of_nonneg_right h.AB h.Hpos.le))
    lift := lift S h t
    jets := ?_
  }⟩
  intro F hF
  have large : ∀ᶠ p : ℕ in atTop, cut A < p :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  have good : ∀ x ∈ (F.image fun z => z ∘ seed S), S.label x := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact (hF z hz).1
  refine ((S.jets _ good).and_eventually (large.and (eventually_cast_ne t.det))).mono ?_
  rintro p ⟨⟨inst, f, hf⟩, hp, det⟩
  exact ⟨inst, discrepancy S h t F f hf hp det hF⟩

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

end
end

-- Single Target Gluing

section

open OAI.Linear.SingleTargetGluing

open OAI.NumberTheory.Transcendence.Arith.Scl

namespace OAI.NumberTheory.EffectiveVojta.Jacobian
open Gluing
open Real (exp)

set_option maxHeartbeats 1300000 in

set_option maxRecDepth 5000 in
theorem noSeed_of_noJetAgreement (no : Obstruction.NoJetAgreement) : NoSeed := by
  rintro A c κ H hA hc _ hκ hH ⟨S⟩
  let B := exp^[9] (A + c)
  let K := exp^[21] B
  have towerEq : exp^[60] (A + c) = exp^[30] K := by
    rw [show 60 = 30 + (21 + 9) from rfl, Function.iterate_add_apply,
      Function.iterate_add_apply]
  rw [towerEq] at hκ hH
  have h : A ≤ A + c := le_add_of_nonneg_right (zero_le_one.trans hc)
  have e : exp (A + c) ≤ B := tower (by decide : 1 ≤ 9) _
  have hB : 10 ^ 10 ≤ B := ((hA.trans h).trans (le_exp _)).trans e
  have hk : exp^[20] (B ^ 3) ≤ K := by
    rw [show K = exp^[20] (exp B) from Function.iterate_succ_apply exp 20 B]
    exact (Real.exp_monotone.iterate 20) (show B ^ 3 ≤ exp B by exact (let wLP0 : ℝ := (B ^ 3); let wLP1 : ℝ := (exp B); (@Classical.byContradiction (wLP0 ≤ wLP1) (fun (hLP2 : (¬wLP0 ≤ wLP1)) => let vLP3 := @Rules.L false B; let wLP4 : ℝ := (10 ^ 10); let vLP5 := @Rules.L false wLP1; let vLP6 := @Rules.L false wLP0; let vLP7 := @Rules.Scale.linear wLP4 (1) false 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)); have lLP8 := linearBound65085994082540919 wLP4 Rules.one_rule vLP7; have lLP9 := linearBound17400626367734433714 vLP3 B wLP4 vLP5 vLP6 (((Transcendence.Arith.Scl.Rules.log_rules false B).2.1) (@RealTerm.weaken (0 : ℝ) B (@chainSW (0 : ℝ) wLP4 B lLP8 hB))) Rules.one_rule hB vLP7 ((Transcendence.Arith.Scl.Rules.exp_false B).2) ((Transcendence.Arith.Scl.Rules.npowLit false B (3) (Eq.refl true)).2.2.1) (@liftLt false wLP1 wLP0 (@Asym.realNLe wLP0 wLP1 hLP2) ((Transcendence.Arith.Scl.Rules.exp_false B).1)); lLP9))))
  have hs : exp (exp (Preparation.cut A)) ≤ B := by
    have h5 : exp^[5] A = exp (exp (Preparation.cut A)) := by
      rw [Function.iterate_succ_apply' exp 4, Function.iterate_succ_apply' exp 3]
      rfl
    rw [← h5]
    exact ((Real.exp_monotone.iterate 5) h).trans (tower (by decide : 5 ≤ 9) _)
  have setup : Preparation.Setup A (exp^[3] A) κ H c B K := {
    hB := hB
    hK := hk
    hH := hH
    hA := hA
    hD := le_rfl
    hκ := hκ
    sep := hs
    hc := hc
    hc' := by exact (let wLP0 : ℝ := (B / 100); (@Classical.byContradiction (c ≤ wLP0) (fun (hLP1 : (¬c ≤ wLP0)) => let wLP2 : ℝ := ((100)⁻¹); let wLP3 : ℝ := (B * wLP2); let wLP4 : ℝ := (10 ^ 10); let wLP5 : ℝ := (A + c); let wLP6 : ℝ := (exp wLP5); let vLP7 := @Rules.L false wLP6; have lLP8 := linearBound6094980905617418014 wLP3 c wLP4 A wLP6 B vLP7 wLP5 (@Asym.realNLe c wLP0 hLP1) Rules.one_rule hA hc e (@Rules.Scale.linear wLP4 (1) false 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))) ((Transcendence.Arith.Scl.Rules.exp_false wLP5).2) (@Rules.Scale.linear wLP3 B false 1 99 (@Rules.Scale.right B wLP2 false 1 100 (@Rules.Scale.inv (100) false 100 1 (@Rules.Scale.nat 100)))) (@Rules.add_rule A c) (((Transcendence.Arith.Scl.Rules.log_rules false wLP6).2.1) (@RealTerm.weaken (0 : ℝ) wLP6 ((Transcendence.Arith.Scl.Rules.exp_false wLP5).1))); lLP8)))
  }
  obtain ⟨a⟩ := augment setup S
  obtain ⟨g⟩ := nonempty_jetAgreement setup.toScale a
  exact no g

end OAI.NumberTheory.EffectiveVojta.Jacobian

end
