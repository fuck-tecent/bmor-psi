import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Conjectures.Erdos.Ms19VojtaProductCount.IntegralLabels
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaWittJetRename.Jacobian_WittJets
import Conjectures.Erdos.Ms19VojtaProductCount.AmbientBound
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part041TranslateBounds
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part042JetInverse

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Gluing Seed

section

section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian

open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
open Real (exp log)

def SeedPolynomial {σ τ : Type} {s p : ℕ} [NeZero s] [Fact p.Prime] (A : ℝ)
    (project : τ → σ) (h : σ → ℝ) (b d : σ) (Z : Finset (σ → ℤ))
    (f : WP τ s (ZMod p)) : Prop :=
  let P := p ^ (s - 1)
  f ≠ 0 ∧ Deg (wt p) (A * P) f ∧
    ∀ α : τ × Fin s →₀ ℕ, Finsupp.weight (wt p) α ≤ (P : ℝ) / 4 →
      ∃ L R : WP σ s (ZMod p),
        Deg (wt p) (A * P) L ∧ Deg (wt p) (A * P) R ∧
        Deg (scaledWt p h) ((h d - 1 / A) * P) L ∧
        ∀ z ∈ Z,
          let a := fun i => (z i : W p s (ZMod p))
          Jet a ((P : ℝ) / 2)
            (X (b, 0) ^ P * rename (Prod.map project id) (invDeriv p α f)) L ∧
          Jet a ((P : ℝ) / 2) L (X (d, 0) ^ P * R)

structure SeedData (A D κ H c : ℝ) where
  s : ℕ
  [nz : NeZero s]
  hs : 10 ^ 6 ≤ s
  hs' : s ≤ A
  σ : Type
  τ : Type
  [finσ : Fintype σ]
  [finτ : Fintype τ]
  cardσ : Fintype.card σ ≤ A
  cardτ : Fintype.card τ ≤ A
  label : (σ → ℤ) → Prop
  z₀ : σ → ℤ
  good : label z₀
  small : ∀ i, |(z₀ i : ℝ)| ≤ exp (A * H)
  b : σ
  hb : z₀ b ≠ 0
  d : σ
  hd : z₀ d ≠ 0
  project : τ → σ
  avoid : ∀ g : MvPolynomial τ ℤ, g ≠ 0 → g.totalDegree ≤ D →
    (∀ i, |(↑(g.coeff i) : ℝ)| ≤ exp (H / c)) → eval (z₀ ∘ project) g ≠ 0
  e : ℤ
  e_ne : e ≠ 0
  e_le : |(e : ℝ)| ≤ exp (A * H)
  lift : ∀ ℓ : ℕ, ℓ.Prime → ¬ (ℓ : ℤ) ∣ e →
    ∃ z, label z ∧ (∀ i, (ℓ : ℤ) ^ s ∣ z i - z₀ i) ∧
      ∀ i, |(z i : ℝ)| ≤ exp (A * (log ℓ + κ * H))
  jets : ∀ Z : Finset (σ → ℤ), (∀ z ∈ Z, label z) →
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (f : WP τ s (ZMod p)),
      SeedPolynomial A project (fun i => log (z₀ i) / H) b d Z f

instance projectGluingSeedSeedData_nz : (fun {α : Sort _} (_ : α) => α) @SeedData.nz := @SeedData.nz
instance projectGluingSeedSeedData_finσ : (fun {α : Sort _} (_ : α) => α) @SeedData.finσ := @SeedData.finσ
instance projectGluingSeedSeedData_finτ : (fun {α : Sort _} (_ : α) => α) @SeedData.finτ := @SeedData.finτ

def Seed (A D κ H c : ℝ) : Prop := Nonempty (SeedData A D κ H c)

def NoSeed : Prop :=
  ∀ A c κ H : ℝ, 10 ^ 10 ≤ A → 1 ≤ c → 0 ≤ κ →
    κ ≤ 1 / exp^[60] (A + c) → exp^[60] (A + c) ≤ H →
    ¬ Seed A (exp^[3] A) κ H c

end OAI.NumberTheory.EffectiveVojta.Jacobian

end
end

-- Jet Representatives

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open OAI.NumberTheory.Vojta.Geometry.Jacobian MvPolynomial OAI.NumberTheory.ABC.Witt Filter

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n δ K : ℝ}

section
variable {p : ℕ} [Fact p.Prime]

private lemma represent (u : LabelData I A)
    {z : (Index I A) → W p ((C.m + 1 : ℕ)) (ZMod p)} (hz : z = fun i => ↑(C.label u i)) {f : (WP (Index I A) ((C.m + 1 : ℕ)) (ZMod p))} {g : A → (WP (Index I A) ((C.m + 1 : ℕ)) (ZMod p))}
    (h : ∀ a, Jet z (((((p ^ C.m : ℕ)) : ℝ) / 2))
      (↑(C.twist u.x) * g a) (↑(C.retractionFactor u * C.j u.x a : ℤ) * f)) :
    Jet z (((((p ^ C.m : ℕ)) : ℝ) / 2)) (X (Index.b, 0) ^ ((p ^ C.m : ℕ)) * f) (X (Index.r, 0) ^ ((p ^ C.m : ℕ)) * g C.star) ∧
    Jet z (((((p ^ C.m : ℕ)) : ℝ) / 2)) (X (Index.r, 0) ^ ((p ^ C.m : ℕ)) * g C.star)
      (X (Index.d, 0) ^ ((p ^ C.m : ℕ)) * ∑ a, X (Index.t a, 0) ^ ((p ^ C.m : ℕ)) * g a) := by
  have var (i : (Index I A)) : Jet z (((((p ^ C.m : ℕ)) : ℝ) / 2)) (X (i, 0) ^ ((p ^ C.m : ℕ))) (C.label u i) := by
    apply jet_value
    · rw [waeval_X, hz]
      exact map_intCast (W.base (p := p) (s := ((C.m + 1 : ℕ)))) _
    · apply half_lt_self
      have : 0 < p := (Fact.out : p.Prime).pos
      positivity
  have left : Jet z (((((p ^ C.m : ℕ)) : ℝ) / 2)) (X (Index.r, 0) ^ ((p ^ C.m : ℕ)) * g C.star) (↑(C.label u .b) * f) := by
    refine ((var _).mul_right _).trans ?_
    rw [label, label, mul_assoc, Int.cast_mul, Int.cast_mul, mul_assoc, mul_assoc]
    exact (h C.star).mul_left _
  refine ⟨((var _).mul_right _).trans left.symm, left.trans (Jet.symm ?_)⟩
  refine ((var _).mul (Jet.sum (fun _ _ => (var _).mul_right _))).trans ?_
  simp only [label, linear, Finset.sum_mul, Int.cast_sum, Finset.mul_sum]
  refine Jet.sum fun a _ => ?_
  have ha := (h a).mul_left (↑(C.j u.x C.star) * ↑(u.t a))
  simp only [Int.cast_mul] at ha ⊢
  exact (Jet.of_eq (by ring)).trans (ha.trans (Jet.of_eq (by ring)))

private lemma poly (δ1 : δ ≤ 1)
    (hz : Deg 1 n C.Z) (hn : ∀ a i, Deg 1 n (C.N a i))
    {h : (Index I A) → ℝ} (ha : C.DegreeBounds n δ K h)
    (hpoly : HasChartPoly C.Z C.N δ C.m (C.T * ((p ^ C.m : ℕ))) p)
    (S : Finset ((Index I A) → ℤ)) (hs : ∀ z ∈ S, ∃ u, C.Valid u ∧ z = C.label u ∧ (C.z u.x : (ZMod p)) ≠ 0) :
    ∃ F : WP I ((C.m + 1 : ℕ)) (ZMod p), SeedPolynomial K Index.x h .b .d S F := by
  obtain ⟨h0, hx, hy, hw, bf, bt, ba⟩ := ha
  obtain ⟨F, hne, hf, charts⟩ := hpoly
  refine ⟨F, hne, hf.mono ?_, fun α hα => ?_⟩
  · rw [Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right bf (Nat.cast_nonneg _)
  choose g deg jet using fun a =>
    ambient δ1 hz (hn a) (charts a) hα (Index.x (A := A)) (Index.y a) Index.w
  have budget (v : (Index I A) → ℝ) (hv : 0 ≤ v) (vx : ∀ i, v (.x i) ≤ 1) (vw : v .w ≤ 1)
      (a : A) (vy : ∀ i, v (.y a i) ≤ 1) (j : (Index I A)) (e : ℝ)
      (he : v j + weightedDegreeCost I n δ C.m C.T (∑ i, v (.y a i)) (v .w) ≤ e) :
      Deg (scaledWt p v) (e * ((p ^ C.m : ℕ))) (X (j, 0) ^ ((p ^ C.m : ℕ)) * g a) := by
    have hx' : Deg (scaledWt p v) (v j) (X (j, 0) : (WP (Index I A) ((C.m + 1 : ℕ)) (ZMod p))) := Deg.X (by simp [scaledWt, wt])
    refine ((hx'.pow ((p ^ C.m : ℕ))).mul (deg _ v hv vx vy vw)).mono ?_
    rw [mul_comm (((p ^ C.m : ℕ)) : ℝ), ← add_mul]
    exact mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)
  have total j a : Deg (wt p) (K * ((p ^ C.m : ℕ))) (X (j, 0) ^ ((p ^ C.m : ℕ)) * g a) := by
    have scaledWt_one : scaledWt p (1 : (Index I A) → ℝ) = (wt p : (Index I A) × Fin ((C.m + 1 : ℕ)) → ℝ) := by
      funext i; simp [scaledWt]
    rw [← scaledWt_one]
    refine budget 1 zero_le_one (fun _ => le_rfl) le_rfl _ (fun _ => le_rfl) _ _ ?_
    simpa using bt
  refine ⟨_, ∑ a, X (Index.t a, 0) ^ ((p ^ C.m : ℕ)) * g a, total .r C.star, Deg.sum (fun _ _ => total _ _),
    budget h h0 hx hw _ hy _ _ ba, fun z hzs => ?_⟩
  obtain ⟨u, valid, rfl, hu⟩ := hs z hzs
  exact represent u rfl (fun a => jet a (C.label u) hu (valid.2 a))

end

theorem seed_jets (δ1 : δ ≤ 1)
    (hz : C.Z.totalDegree ≤ n) (hn : ∀ a i, (C.N a i).totalDegree ≤ n)
    {h : (Index I A) → ℝ} (ha : C.DegreeBounds n δ K h)
    (cert : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      HasChartPoly C.Z C.N δ C.m (C.T * p ^ C.m) p)
    (S : Finset ((Index I A) → ℤ)) (hs : ∀ z ∈ S, C.Labeled z) :
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (F : WP I ((C.m + 1 : ℕ)) (ZMod p)),
      SeedPolynomial K Index.x h .b .d S F := by
  have good : ∀ᶠ p : ℕ in atTop, ∀ z ∈ S,
      ∃ u, C.Valid u ∧ z = C.label u ∧ (C.z u.x : ZMod p) ≠ 0 := by
    refine (eventually_all_finset S).mpr fun z hz' => ?_
    obtain ⟨u, hu, hzu⟩ := hs z hz'
    exact (Ambient.red_ne hu.1).mono fun _ hp => ⟨u, hu, hzu, hp⟩
  have primes : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes
  apply (primes.and_eventually (cert.and good)).mono
  rintro p ⟨hp, hc, hv⟩
  have inst : Fact p.Prime := ⟨hp⟩
  exact ⟨inst, poly δ1 ((Deg.total _).mono hz) (fun a i => (Deg.total _).mono (hn a i)) ha
    hc S hv⟩

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

end
end
