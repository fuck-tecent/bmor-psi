import Conjectures.Erdos.Ms19VojtaProductCount.JacobianPolynomial
import Conjectures.Erdos.Ms19VojtaProductCount.WittHomogenization
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaWittJetRename.Jacobian_WittJets
import Conjectures.Erdos.Ms19VojtaProductCount.AmbientBound
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part042JetInverse
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part041TranslateBounds
import Mathlib.Tactic.ProxyType
import Mathlib.Tactic.DeriveFintype

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Ambient Jets

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian

variable {p m T : ℕ} [Fact p.Prime]

private lemma sum_weight {σ ι R : Type} [CommSemiring R] {f : MvPolynomial σ R}
    {v : ι → σ → ℝ} {b : ι → ℝ} (h : ∀ i, Deg (v i) (b i) f) (t : Finset ι) :
    Deg (∑ i ∈ t, v i) (∑ i ∈ t, b i) f := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro μ _
    exact (weight_zero μ).le
  | @insert i _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add_weight ih

variable {I : Type} [Fintype I]

private lemma charge [DecidableEq I] {f : WP (I ⊕ I) ((m + 1 : ℕ)) (ZMod p)} {δ : ℝ}
    (hx : Deg (scaledWt p (Sum.elim (fun _ => 1) (fun _ => 0))) (δ * ((T * ((p ^ m : ℕ)) : ℕ))) f)
    (hy : ∀ i, Deg (scaledWt p (fun j => if j = Sum.inr i then 1 else 0)) ((1 + δ) * ((T * ((p ^ m : ℕ)) : ℕ))) f)
    (v : I ⊕ I → ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    Deg (scaledWt p v) ((δ + (1 + δ) * ∑ i, v (.inr i)) * ((T * ((p ^ m : ℕ)) : ℕ))) f := by
  have h := hx.add_weight (sum_weight (fun i => (hy i).scaled (h0 (.inr i))) Finset.univ)
  rw [← Finset.sum_mul] at h
  refine (h.mono (le_of_eq (by ring))).mono_weight ?_
  rintro ⟨i | i, j⟩ <;> simp [scaledWt, ite_mul, mul_ite]
  exact mul_le_of_le_one_left (wt_nonneg p _) (h1 _)

section
variable (I)

def homogenizingExponent (m T : ℕ) : ℕ := (m + 1) * ((1 + 2 * Fintype.card I) * T)

def weightedDegreeCost (n δ : ℝ) (m T : ℕ) (Y W : ℝ) : ℝ :=
  (δ + (1 + δ) * Y) * T + homogenizingExponent I m T * W + ((m : ℝ) + 1) * (n + 1)

def denominatorExponent (T : ℕ) : ℕ := 2 * Fintype.card I * T

end

variable {Z : MvPolynomial I ℤ} {N : I → MvPolynomial I ℤ} {F : WP I (m + 1) (ZMod p)}
variable {n δ : ℝ}

variable (Z N) in
private def err : (I ⊕ Option I) → MvPolynomial (I ⊕ Option I) ℤ
  | .inr (some i) => rename ((Sum.inl : I → (I ⊕ Option I))) (N i) * X ((Sum.inr none : (I ⊕ Option I))) - rename ((Sum.inl : I → (I ⊕ Option I))) Z * X (((fun i : I => Sum.inr (some i) : I → (I ⊕ Option I))) i)
  | .inr none => 0
  | .inl _ => 0

omit [Fintype I] in
private lemma err_deg (hz : Deg 1 n Z) (hn : ∀ i, Deg 1 n (N i)) :
    ∀ j, Deg 1 (n + 1) (err Z N j)
  | .inl _ => Deg.zero
  | .inr none => Deg.zero
  | .inr (some i) => by
      rw [err]
      exact Deg.sub (Deg.mul ((hn i).rename fun _ => le_rfl) (Deg.X le_rfl))
        (Deg.mul (hz.rename fun _ => le_rfl) (Deg.X le_rfl))

omit [Fintype I] in
private lemma correct {R : Type} [CommRing R] (a c : (I ⊕ Option I) → R)
    (hu : IsUnit (aeval (a ∘ ((Sum.inl : I → (I ⊕ Option I)))) Z))
    (hc : ∀ j, aeval (a ∘ ((Sum.inl : I → (I ⊕ Option I)))) Z * c j = aeval a (err Z N j)) :
    (a + c) ∘ ((Sum.inl : I → (I ⊕ Option I))) = a ∘ ((Sum.inl : I → (I ⊕ Option I))) ∧ (a + c) ((Sum.inr none : (I ⊕ Option I))) = a ((Sum.inr none : (I ⊕ Option I))) ∧
    ∃ b : I → R, (∀ i, (a + c) (((fun i : I => Sum.inr (some i) : I → (I ⊕ Option I))) i) = a ((Sum.inr none : (I ⊕ Option I))) * b i) ∧
      ∀ i, aeval (a ∘ ((Sum.inl : I → (I ⊕ Option I)))) (N i) = aeval (a ∘ ((Sum.inl : I → (I ⊕ Option I)))) Z * b i := by
  have fixed j (hj : err Z N j = 0) : (a + c) j = a j := by
    apply hu.mul_left_cancel
    rw [Pi.add_apply, mul_add, hc, hj, map_zero, add_zero]
  choose b hb using show ∀ i, ∃ b, aeval (a ∘ ((Sum.inl : I → (I ⊕ Option I)))) (N i) = aeval (a ∘ ((Sum.inl : I → (I ⊕ Option I)))) Z * b from fun _ =>
    hu.dvd
  refine ⟨OAI.projectionFunext fun _ => fixed _ rfl, fixed _ rfl, b, fun i => ?_, hb⟩
  apply hu.mul_left_cancel
  rw [Pi.add_apply, mul_add, hc, err, map_sub, map_mul, map_mul, aeval_rename, aeval_rename,
    aeval_X, aeval_X, add_sub_cancel, hb, mul_assoc, mul_comm (b i)]

open Ambient (basePoly waeval_basePoly)
variable [DecidableEq I]

private lemma prepare (δ1 : δ ≤ 1) (hf : ChartRep Z N δ ((T * ((p ^ m : ℕ)) : ℕ)) F) :
    ∃ g : WP (I ⊕ Option I) ((m + 1 : ℕ)) (ZMod p),
      (∀ h : (I ⊕ Option I) → ℝ, 0 ≤ h → h ≤ 1 →
        Deg (scaledWt p h)
          (((δ + (1 + δ) * ∑ i, h (((fun i : I => Sum.inr (some i) : I → (I ⊕ Option I))) i)) * T + homogenizingExponent I m T * h ((Sum.inr none : (I ⊕ Option I)))) * ((p ^ m : ℕ))) g) ∧
      ∀ (R : Type) [CommRing R] [CharP R p] [Algebra (ZMod p) R] (a c : (I ⊕ Option I) → W p ((m + 1 : ℕ)) R),
        IsUnit (W.base (aeval a (rename ((Sum.inl : I → (I ⊕ Option I))) Z))) →
        (∀ j, aeval a (rename ((Sum.inl : I → (I ⊕ Option I))) Z) * c j = aeval a (err Z N j)) →
        waeval a ((((basePoly p ((m + 1 : ℕ)) (rename ((Sum.inl : I → (I ⊕ Option I))) Z)) ^ denominatorExponent I T)) ^ ((p ^ m : ℕ))) * waeval (a + c) g =
          waeval a ((((X (((Sum.inr none : (I ⊕ Option I))), 0) : WP (I ⊕ Option I) ((m + 1 : ℕ)) (ZMod p)) ^ homogenizingExponent I m T * basePoly p ((m + 1 : ℕ)) (rename ((Sum.inl : I → (I ⊕ Option I))) (clearedJacobian Z N)) ^ T)) ^ ((p ^ m : ℕ)) * rename (Prod.map ((Sum.inl : I → (I ⊕ Option I))) id) F) := by
  let L := ((1 + 2 * Fintype.card I) * T) * ((p ^ m : ℕ))
  obtain ⟨f, -, hx, hy, hf⟩ := hf
  have d : Deg (wt p) L f := by
    have scaledWt_one : scaledWt p (1 : I ⊕ I → ℝ) = (wt p : (I ⊕ I) × Fin (m + 1) → ℝ) := by
      funext i; simp [scaledWt]
    rw [← scaledWt_one]
    refine (charge hx hy 1 zero_le_one le_rfl).mono ?_
    simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one]
    unfold L
    rw [mul_assoc]
    push_cast
    gcongr
    linarith only [δ1]
  obtain ⟨g, hg, he⟩ := homogenize d ((Sum.inl : I → (I ⊕ Option I))) ((fun i : I => Sum.inr (some i) : I → (I ⊕ Option I))) ((Sum.inr none : (I ⊕ Option I)))
  refine ⟨g, fun h h0 h1 => ?_, ?_⟩
  · refine (hg h _ (h0 _) (charge hx hy _ (fun _ => h0 _) (fun _ => h1 _))).mono ?_
    simp only [Function.comp_apply, Sum.elim_inr, L, homogenizingExponent, Nat.cast_mul]
    exact le_of_eq (by ring)
  · intro R _ _ _ a c hu hc
    rw [aeval_rename] at hu hc
    obtain ⟨hx', hw, b, hb, hn⟩ := correct a c ((W.isUnit_iff _).mpr hu) hc
    rw [← hw] at hb
    rw [he R _ b hb, hx', hw]
    simp only [map_pow, map_mul, waeval_basePoly, aeval_rename, waeval_reindex, waeval_X, mul_pow,
      ← pow_mul]
    rw [denominatorExponent, mul_assoc (2 * _), mul_left_comm, hf R _ _ hu hn, ← mul_assoc,
      show ((m + 1 : ℕ)) * L = homogenizingExponent I m T * ((p ^ m : ℕ)) by rw [homogenizingExponent, mul_assoc]]
    rfl

def clearingFactor (I : Type) [Fintype I] (m T : ℕ) (z w : ℤ) : ℤ :=
  z ^ (m + 1) * w ^ homogenizingExponent I m T

private lemma on_chart (δ1 : δ ≤ 1) (hz : Deg 1 n Z) (hn : ∀ i, Deg 1 n (N i))
    (hf : ChartRep Z N δ ((T * ((p ^ m : ℕ)) : ℕ)) F) :
    ∃ g : WP (I ⊕ Option I) ((m + 1 : ℕ)) (ZMod p),
      (∀ h : (I ⊕ Option I) → ℝ, 0 ≤ h → h ≤ 1 →
        Deg (scaledWt p h) (weightedDegreeCost I n δ m T (∑ i, h (((fun i : I => Sum.inr (some i) : I → (I ⊕ Option I))) i)) (h ((Sum.inr none : (I ⊕ Option I)))) * ((p ^ m : ℕ))) g) ∧
      ∀ a : (I ⊕ Option I) → ℤ,
        let e := eval (a ∘ ((Sum.inl : I → (I ⊕ Option I))))
        (e Z : (ZMod p)) ≠ 0 →
        (∀ i, e (N i) * a ((Sum.inr none : (I ⊕ Option I))) = e Z * a (((fun i : I => Sum.inr (some i) : I → (I ⊕ Option I))) i)) →
        Jet (fun j => (a j : W p ((m + 1 : ℕ)) (ZMod p))) (3 * (((p ^ m : ℕ)) : ℝ) / 4)
          (↑(e Z ^ denominatorExponent I T : ℤ) * g)
          (↑(clearingFactor I m T (e Z) (a ((Sum.inr none : (I ⊕ Option I)))) * e (clearedJacobian Z N) ^ T : ℤ) * rename (Prod.map ((Sum.inl : I → (I ⊕ Option I))) id) F) := by
  obtain ⟨g₀, hg₀, heq⟩ := prepare δ1 hf
  have dz : Deg 1 (n + 1) (rename ((Sum.inl : I → (I ⊕ Option I))) Z) :=
    (hz.mono (le_add_of_nonneg_right zero_le_one)).rename (fun _ => le_rfl)
  obtain ⟨g, hg, hj⟩ := Ambient.retract dz (err_deg hz hn) heq ((p ^ m : ℕ))
  rw [Nat.floor_natCast] at hg hj
  refine ⟨g, fun h h0 h1 => (hg h h0 h1 _ (hg₀ h h0 h1)).mono ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, weightedDegreeCost, mul_comm (((p ^ m : ℕ)) : ℝ), ← add_mul]
  intro a e hu ha
  let z := fun j => (a j : W p ((m + 1 : ℕ)) (ZMod p))
  have haz : IsUnit (W.base (aeval z (rename ((Sum.inl : I → (I ⊕ Option I))) Z))) := by
    rw [Ambient.zEval, eval_rename, map_intCast]
    exact isUnit_iff_ne_zero.mpr hu
  have hae j : aeval z (err Z N j) = 0 := by
    rw [Ambient.zEval]
    rcases j with _ | (_ | i)
    · rw [err, map_zero, Int.cast_zero]
    · rw [err, map_zero, Int.cast_zero]
    · rw [err, map_sub, map_mul, map_mul, eval_X, eval_X, eval_rename, eval_rename, ha,
        sub_self, Int.cast_zero]
  have hb : 3 * (((p ^ m : ℕ)) : ℝ) / 4 < ((p ^ m : ℕ)) := by
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have : 0 < (((p ^ m : ℕ)) : ℝ) := by positivity
    linarith only [this]
  have wz : waeval z (((basePoly p ((m + 1 : ℕ)) (rename ((Sum.inl : I → (I ⊕ Option I))) Z)) ^ denominatorExponent I T)) = ↑(e Z ^ denominatorExponent I T : ℤ) := by
    rw [map_pow, waeval_basePoly, Ambient.zEval, eval_rename, map_intCast, Int.cast_pow]
  have wr : waeval z ((basePoly p ((m + 1 : ℕ)) (rename ((Sum.inl : I → (I ⊕ Option I))) Z)) ^ ((m + 1 : ℕ)) * (((X (((Sum.inr none : (I ⊕ Option I))), 0) : WP (I ⊕ Option I) ((m + 1 : ℕ)) (ZMod p)) ^ homogenizingExponent I m T * basePoly p ((m + 1 : ℕ)) (rename ((Sum.inl : I → (I ⊕ Option I))) (clearedJacobian Z N)) ^ T))) = ↑(clearingFactor I m T (e Z) (a ((Sum.inr none : (I ⊕ Option I)))) * e (clearedJacobian Z N) ^ T : ℤ) := by
    have wx : waeval (R := (ZMod p)) z (X (((Sum.inr none : (I ⊕ Option I))), 0)) = ↑(a ((Sum.inr none : (I ⊕ Option I)))) := by
      rw [waeval_X]
      exact map_intCast (W.base (p := p) (s := ((m + 1 : ℕ)))) _
    unfold z at wx ⊢
    simp only [map_mul, map_pow, waeval_basePoly, wx, Ambient.zEval, eval_rename, map_intCast,
      clearingFactor, Int.cast_mul, Int.cast_pow, mul_assoc, e]
  have main := (hj z haz hae).mono hb.le
  rw [pow_mul, ← mul_assoc, ← mul_pow] at main
  exact (((jet_value wz hb).mul_right _).symm.trans main).trans ((jet_value wr hb).mul_right _)

theorem ambient {σ : Type} (δ1 : δ ≤ 1) (hz : Deg 1 n Z)
    (hn : ∀ i, Deg 1 n (N i)) (hf : ChartRep Z N δ ((T * ((p ^ m : ℕ)) : ℕ)) F)
    {α : I × Fin ((m + 1 : ℕ)) →₀ ℕ} (hα : Finsupp.weight (wt p) α ≤ (((p ^ m : ℕ)) : ℝ) / 4)
    (x y : I → σ) (w : σ) :
    ∃ g : WP σ ((m + 1 : ℕ)) (ZMod p),
      (∀ h : σ → ℝ, 0 ≤ h → (∀ i, h (x i) ≤ 1) → (∀ i, h (y i) ≤ 1) → h w ≤ 1 →
        Deg (scaledWt p h) (weightedDegreeCost I n δ m T (∑ i, h (y i)) (h w) * ((p ^ m : ℕ))) g) ∧
      ∀ a : σ → ℤ,
        let e := eval (a ∘ x)
        (e Z : (ZMod p)) ≠ 0 →
        (∀ i, e (N i) * a w = e Z * a (y i)) →
        Jet (fun j => (a j : W p ((m + 1 : ℕ)) (ZMod p))) ((((p ^ m : ℕ)) : ℝ) / 2)
          (↑(e Z ^ denominatorExponent I T : ℤ) * g)
          (↑(clearingFactor I m T (e Z) (a w) * e (clearedJacobian Z N) ^ T : ℤ) *
            rename (Prod.map x id) (invDeriv p α F)) := by
  obtain ⟨g, hg, hj⟩ := on_chart δ1 hz hn hf
  let r : (I ⊕ Option I) → σ := Sum.elim x (fun i => i.elim w y)
  let β := α.mapDomain (Prod.map ((Sum.inl : I → (I ⊕ Option I))) id)
  refine ⟨rename (Prod.map r id) (invDeriv p β g), ?_, ?_⟩
  · intro h h0 hx hy hw
    have h0' : 0 ≤ h ∘ r := fun _ => h0 _
    have h1 : h ∘ r ≤ 1 := by
      rintro (i | (_ | i))
      · exact hx i
      · exact hw
      · exact hy i
    exact (((hg _ h0' h1).invDeriv_scaled β).mono
      (sub_le_self _ (weight_nonneg (scaledWt_nonneg p h0') β))).rename fun _ => le_rfl
  · intro a e hu ha
    have hβ : Finsupp.weight (wt p) β ≤ (((p ^ m : ℕ)) : ℝ) / 4 := by
      rw [weight_mapDomain]
      exact hα
    have hb : (((p ^ m : ℕ)) : ℝ) / 2 ≤ 3 * ((p ^ m : ℕ)) / 4 - Finsupp.weight (wt p) β := by linarith only [hβ]
    have lin (n : ℤ) (f : WP (I ⊕ Option I) ((m + 1 : ℕ)) (ZMod p)) : invDeriv p β ((n : WP (I ⊕ Option I) ((m + 1 : ℕ)) (ZMod p)) * f) = ↑n * invDeriv p β f := by
      rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    have hi := ((hj (a ∘ r) hu ha).invDeriv β).mono hb
    rw [lin, lin, invDeriv_rename p Sum.inl_injective] at hi
    have h := jet_rename r (z := fun j => (a j : W p ((m + 1 : ℕ)) (ZMod p))) hi
    rw [map_mul, map_mul, map_intCast, map_intCast, rename_rename] at h
    exact h

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

end
end

-- Integral Labels

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian MvPolynomial

structure Frame (I A : Type) where
  Z : MvPolynomial I ℤ
  N : A → I → MvPolynomial I ℤ
  star : A
  m : ℕ
  T : ℕ

structure LabelData (I A : Type) where
  x : I → ℤ
  w : ℤ
  y : A → I → ℤ
  t : A → ℤ

inductive Index (I A : Type)
  | x : I → Index I A
  | w
  | y : A → I → Index I A
  | t : A → Index I A
  | r
  | b
  | d
  deriving Fintype

namespace Index

variable {I A : Type} [Fintype I] [Fintype A]

lemma card : Fintype.card (Index I A) =
    Fintype.card I + Fintype.card A * Fintype.card I + Fintype.card A + 4 := by
  rw [← Fintype.card_congr (Index.proxyTypeEquiv (I := I) (A := A))]
  simp
  omega

end Index

namespace Frame

variable {I A : Type} (C : Frame I A)

def z (x : I → ℤ) : ℤ :=
  eval x C.Z

def Valid (u : LabelData I A) : Prop :=
  C.z u.x ≠ 0 ∧ ∀ a i, eval u.x (C.N a i) * u.w = C.z u.x * u.y a i

variable [Fintype I] [DecidableEq I]

def twist (x : I → ℤ) : ℤ :=
  (C.z x) ^ denominatorExponent I C.T

def retractionFactor (u : LabelData I A) : ℤ :=
  clearingFactor I C.m C.T (C.z u.x) u.w

def jac (x : I → ℤ) (a : A) : ℤ :=
  eval x (clearedJacobian C.Z (C.N a))

def j (x : I → ℤ) (a : A) : ℤ :=
  (C.jac x a) ^ C.T

variable [Fintype A]

def linear (u : LabelData I A) : ℤ :=
  ∑ a, u.t a * C.j u.x a

def label (u : LabelData I A) : Index I A → ℤ
  | .x i => u.x i
  | .w => u.w
  | .y a i => u.y a i
  | .t a => u.t a
  | .r => C.linear u * C.twist u.x
  | .d => C.j u.x C.star * C.twist u.x
  | .b => C.linear u * C.retractionFactor u * C.j u.x C.star

def Labeled (a : Index I A → ℤ) : Prop :=
  ∃ u, C.Valid u ∧ a = C.label u

def DegreeBounds (n δ K : ℝ) (h : Index I A → ℝ) : Prop :=
  0 ≤ h ∧ (∀ i, h (.x i) ≤ 1) ∧ (∀ i, h (.y C.star i) ≤ 1) ∧ h .w ≤ 1 ∧
    (Fintype.card I + 1 : ℝ) * C.T ≤ K ∧
    1 + weightedDegreeCost I n δ C.m C.T (Fintype.card I) 1 ≤ K ∧
    h .r + weightedDegreeCost I n δ C.m C.T (∑ i, h (.y C.star i)) (h .w) ≤ h .d - 1 / K

end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

end
end
end
