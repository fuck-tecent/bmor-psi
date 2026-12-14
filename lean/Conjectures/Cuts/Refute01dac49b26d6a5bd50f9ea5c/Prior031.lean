import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Computability.Partrec
import Mathlib.Data.Fintype.Sigma
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.Positivity
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior009
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior006
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior012
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior014
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior001
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior002
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior013
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior007
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior030

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Vojta.Statements
section
noncomputable section
namespace OAI.NumberTheory.Vojta
def normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F
end OAI.NumberTheory.Vojta
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.FieldTerms
section
section
noncomputable section

open NumberField IsDedekindDomain

namespace OAI.NumberTheory.Vojta.Unbounded

def cost (u : ℝ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (Module.finrank ℚ F : ℝ) ^ u * (1 + normalizedLogDiscriminant F)

def charge (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : ℝ :=
  (∑ᶠ w : HeightOneSpectrum (𝓞 E),
    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm)
    / Module.finrank ℚ E

end OAI.NumberTheory.Vojta.Unbounded
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.ProjectiveRadical
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded
open NumberField IsDedekindDomain

variable {ι E : Type} [Field E] [NumberField E]

def tupleHeight (a : ι → E) : ℝ :=
  Height.logHeight a / Module.finrank ℚ E

open Classical in

def radical (a : ι → E) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 E),
    if ∀ i j, v.valuation E (a i) = v.valuation E (a j)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E

end OAI.NumberTheory.Vojta.Unbounded
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.UniformBound
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Transcendence.Arith MvPolynomial
open Fintype (card)

def factor (α γ : Type) [Fintype α] [Fintype γ] (E : ℕ) : ℝ :=
  card α + 100 * (card α : ℝ) ^ 2 * card γ / E

def UniformFormsBound (deg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β : Type)
    [Fintype α] [DecidableEq α] [Nontrivial α]
    [Fintype β] [DecidableEq β] [Nontrivial β],
  let d := deg (card α) (card β)
  Computable d ∧
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (idx : β → α → γ) (base : β) (M : β → (Matrix α α ℤ)ˣ)
    (E : ℕ), 10 * card α ≤ E →
  ∃ P : MvPolynomial α ℚ, P ≠ 0 ∧ P.IsHomogeneous (d E) ∧
  ∀ u : ℝ, 0 < u → ∃ C : ℝ,
  ∀ (K : Type) [Field K] [NumberField K] (a : γ → K),
    aeval (a ∘ idx base) P ≠ 0 →
    (∀ i, a i ≠ 0) →
    (∀ b, ((M b).val.map (Int.castRingHom K)).mulVec (a ∘ idx b) = a ∘ idx base) →
    ∀ sel : Place K → β,
      Gauge.mean (fun v => ∑ i, lam a v (idx (sel v) i)) ≤
        factor α γ E * projectiveHeight a + radical a + C * cost u K

end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.SharedFactors
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

section
variable {p s : ℕ} [Fact p.Prime] {α β R : Type} [Fintype α] [CommRing R]

def pull (m : Matrix α α (W p s R)) :
    WP α s R →ₐ[R] WP α s R :=
  waeval <| (m.map (W.map C)).mulVec wx

structure IsTarget [DecidableEq α] [NeZero s] (E : ℕ)
    (M : β → (Matrix α α (W p s R))ˣ) (ρ D : ℝ)
    (f : WP α s R) : Prop where
  deg : Deg (wt p) D f
  order (b : β) (r : α → ℕ) (hr : ∀ j, r j ≤ E)
    {σ : Type} {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (G : W p s (MvPolynomial σ R))
    (Y Δ : α → W p s (MvPolynomial σ R))
    (hG : Low w 1 (W.base G))
    (hΔ : ∀ j, WLow w (E + s) (Δ j)) :
    let t : ℝ := ↑(∑ j, r j)
    Low w (((t - 1) / Fintype.card α - t / E + (E + s) * ρ) * D)
      (waeval (fun j => G ^ r j * Y j + Δ j) (pull (M b).val f))

end

open Filter

def Avoids {s p : ℕ} [NeZero s] [Fact p.Prime] {α β : Type}
    [Fintype α] [DecidableEq α] (E T₀ : ℕ)
    (M : β → (Matrix α α (W p s (ZMod p)))ˣ) (ρ : ℝ)
    (P : MvPolynomial α (ZMod p)) : Prop :=
  ∀ x : α → W p s (ZMod p), eval (W.base ∘ x) P ≠ 0 →
    ∀ T : ℕ, T₀ ∣ T →
      ∃ f, IsTarget E M ρ (T * (p : ℝ) ^ (s - 1)) f ∧ waeval x f ≠ 0

def WittPolynomialBound (deg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β : Type) [Fintype α] [DecidableEq α] [Nontrivial α] [Fintype β],
    let d := deg (Fintype.card α) (Fintype.card β)
    Computable d ∧ ∀ E : ℕ, 10 * Fintype.card α ≤ E →
      ∃ s T₀ : ℕ, ∃ ρ : ℝ,
        10 ^ 6 ≤ s ∧ 0 < T₀ ∧ 0 < ρ ∧ ρ ≤ 1 / (10 * E) ∧
          ∀ [NeZero s], ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime]
          (M : β → (Matrix α α (W p s (ZMod p)))ˣ),
            ∃ P : MvPolynomial α (ZMod p),
              P ≠ 0 ∧ P.IsHomogeneous (d E) ∧ Avoids E T₀ M ρ P

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Format
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

structure ProbePlan {α β γ : Type} (idx : β → α → γ)
    (τ σ : Type) [Fintype τ] (E k : ℕ) where
  mult : τ → γ → ℕ
  mult_le : ∀ e j, mult e j ≤ E
  len : τ → ℕ
  len_pos : ∀ e, 0 < len e
  budget : ∀ j, ∑ e, mult e j * len e ≤ k
  g : τ → MvPolynomial σ ℤ
  deg : ∀ e, (g e).totalDegree ≤ len e

namespace ProbePlan

variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k)

def a (j : γ) : MvPolynomial σ ℤ :=
  ∏ e, F.g e ^ F.mult e j

def val {R : Type*} [CommRing R] (z : σ → R) (j : γ) : R :=
  aeval z (F.a j)

lemma val_map {R S H : Type*} [CommRing R] [CommRing S]
    [FunLike H R S] [RingHomClass H R S] (f : H) (z : σ → R) (j : γ) :
    F.val (f ∘ z) j = f (F.val z j) :=
  (comp_aeval_apply z (f : R →+* S).toIntAlgHom (F.a j)).symm

variable [Fintype α]

def mass (b : β) (e : τ) : ℕ :=
  ∑ i, F.mult e (idx b i)

def quota (T : ℕ) (b : β) (e : τ) : ℕ :=
  ⌊(T : ℝ) * (((F.mass b e : ℝ) - 1) / Fintype.card α - F.mass b e / (E : ℝ))⌋₊

def quota' (T J : ℕ) (b : β) (e : τ) : ℕ :=
  F.quota T b e - 2 * J

def h (T J : ℕ) (b : β) : MvPolynomial σ ℤ :=
  ∏ e, F.g e ^ F.quota' T J b e

def degH (T J : ℕ) (b : β) : ℕ :=
  ∑ e, F.quota' T J b e * F.len e

def L (T J : ℕ) (b : β) : ℕ :=
  (k + 1) * T - F.degH T J b

abbrev Row (T J : ℕ) : Type := Σ b : β, Mon σ (F.L T J b)

variable [DecidableEq β] {R : Type*} [CommRing R]

def S (T J : ℕ) (z : σ → R) (b : β) :
    Matrix (F.Row T J) (Mon σ J) R :=
  .of fun i m =>
    if i.1 = b then coeff m.val (translate z
      (map (Int.castRingHom R) (F.h T J b) * monomial i.2.val 1))
    else 0

lemma S_apply (T J : ℕ) (z : σ → R) (b : β)
    (i : F.Row T J) (m : Mon σ J) :
    F.S T J z b i m =
      if i.1 = b then coeff m.val (translate z
        (map (Int.castRingHom R) (F.h T J b) * monomial i.2.val 1))
      else 0 := rfl

lemma S_map (T J : ℕ) {S' : Type*} [CommRing S'] (f : R →+* S')
    (z : σ → R) (b : β) :
    (F.S T J z b).map f = F.S T J (f ∘ z) b := by
  ext i m
  simp only [Matrix.map_apply, S_apply]
  split
  · rw [← coeff_map, map_translate, map_mul, map_monomial, map_one, map_map,
      show f.comp (Int.castRingHom R) = Int.castRingHom S' from Subsingleton.elim ..]
  · exact map_zero f

end ProbePlan

end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.BaseChange
section
section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open Real NumberField
open OAI.NumberTheory.Transcendence.Arith Gauge

variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k) [Fintype α] [DecidableEq β]
    {K : Type} [Field K] [NumberField K]

structure HasSavings (T J : ℕ) (H : ℝ) (z : σ → 𝓞 K) : Prop where
  upper : ∀ b (v : Place K) i m,
    v.abv (F.S T J z b i m).val ≤ exp (arch v (3 * (T * H)))
  saving : ∃ f : Place K → ℝ, Light f ∧ mean f ≤ -(1 / (E : ℝ)) * (T * H) ∧
    ∀ v, ∃ b, ∀ i m, v.abv (F.S T J z b i m).val ≤ exp (f v)

variable {F} {T J : ℕ} {H : ℝ} {z : σ → 𝓞 K} {L : Type} [Field L] [NumberField L]

lemma HasSavings.map (h : F.HasSavings T J H z) (g : K →+* L) :
    F.HasSavings T J H (RingOfIntegers.mapRingHom g ∘ z) := by
  have he (b) (v : Place L) (i m) :
      v.abv (F.S T J (RingOfIntegers.mapRingHom g ∘ z) b i m).val =
        (v.comap g).abv (F.S T J z b i m).val := by
    rw [← S_map, v.abv_comap]
    rfl
  constructor
  · intro b v i m
    rw [he]
    have ha (x : ℝ) : arch (v.comap g) x = arch v x := by
      classical
      unfold arch
      exact if_congr (v.isInf_comap g) rfl rfl
    rw [← ha]
    exact h.upper b (v.comap g) i m
  · obtain ⟨f, fl, fm, fs⟩ := h.saving
    refine ⟨fun v => f (v.comap g), Place.hasFiniteSupport_comap g fl,
      (Place.weighted_comap g fl).trans_le fm, fun v => ?_⟩
    simpa only [he] using fs (v.comap g)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.SizeBounds
section
section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open Fintype (card)
open Real Filter OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.ABC.Rational.Probes

variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k) [Fintype α] [Fintype β] [Fintype σ]

structure Dimensions (T J growth : ℕ) (ratio : ℝ) : Prop where
  row : card (F.Row T J) ≤ T ^ growth
  col : card (Mon σ J) ≤ T ^ growth
  aspect : log (card (F.Row T J)) ≤ ratio + log (card (Mon σ J))

lemma dimensions [Nonempty β] {ρ : ℝ} (hp : 0 < ρ) (he : ρ ≤ 1) :
    ∃ (growth : ℕ) (ratio : ℝ), ∀ᶠ T : ℕ in atTop,
      F.Dimensions T ⌊ρ * T⌋₊ growth ratio := by
  obtain ⟨M, hM⟩ := exists_nat_ge (((k + 1 + 1 : ℕ) : ℝ) / ρ)
  have hm : 0 < M := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hM)
  let R := card β * M ^ card σ
  have hR : 0 < R := Nat.mul_pos (Fintype.card_pos) (pow_pos hm _)
  refine ⟨2 * card σ + 1, log R, ?_⟩
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop 2] with T hTR ht
  let J := ⌊ρ * T⌋₊
  have hJ : (k + 1) * T + 1 ≤ M * (J + 1) := by
    refine (show _ ≤ (k + 1 + 1) * T from by rw [add_mul (k+1) 1, one_mul]; omega).trans ?_
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, Nat.cast_mul M, Nat.cast_add J, Nat.cast_one]
    linear_combination (T : ℝ) * ((div_le_iff₀ hp).mp hM)
      + (M : ℝ) * (Nat.lt_floor_add_one (ρ * T)).le

  have ratio : card (F.Row T J) ≤ R * card (Mon σ J) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _j : β, M ^ card σ * card (Mon σ J) :=
        Finset.sum_le_sum fun j _ =>
          compare_card _ hm ((Nat.add_le_add_right (Nat.sub_le ..) 1).trans hJ)
      _ = _ := by simp [R, mul_assoc]
  have rough : R * card (Mon σ J) ≤ T ^ (2 * card σ + 1) := by
    rw [pow_succ', pow_mul]
    refine Nat.mul_le_mul hTR ((Mon.card_le ..).trans (Nat.pow_le_pow_left ?_ _))
    have : J ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) he)
    nlinarith only [ht, this]
  constructor
  · exact ratio.trans rough
  · exact (Nat.le_mul_of_pos_left _ hR).trans rough
  · have : Nonempty (F.Row T J) := ⟨⟨Classical.ofNonempty, 0⟩⟩
    refine (log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr ratio)).trans ?_
    rw [Nat.cast_mul, log_mul (by positivity) (Nat.cast_pos.mpr Fintype.card_pos).ne']

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.ProbeSavings
section
section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open Fintype (card)
open NumberField Filter
open OAI.NumberTheory.Transcendence.Arith Gauge

variable {α β γ K σ : Type} [Field K] [NumberField K]

def Win [Fintype α] [Fintype γ] (idx : β → α → γ) (E : ℕ)
    (a : γ → K) : Prop :=
  ∃ sel : Place K → β,
    factor α γ E * projectiveHeight a + radical a <
    mean (fun v => ∑ i, lam a v (idx (sel v) i))

def Modest (k : ℕ) (H : ℝ) (z : σ → 𝓞 K) : Prop :=
  ∀ i (v : InfinitePlace K), v (z i : K) ≤ Real.exp (2 * H / k)

def SavingsBound : Prop :=
  ∀ (α β γ : Type)
    [Fintype α] [Nonempty α]
    [DecidableEq β]
    [Fintype γ] [Nonempty γ]
    (idx : β → α → γ) (E : ℕ) (ρ : ℝ),
  10 * card α ≤ E → 0 < ρ → ρ ≤ 1 / (10 * E : ℝ) →
  ∀ᶠ k : ℕ in atTop,
    ∃ (τ σ : Type) (_ : Fintype τ) (_ : DecidableEq τ)
      (_ : Fintype σ) (_ : DecidableEq σ) (_ : Nonempty σ)
      (plans : Set (ProbePlan idx τ σ E k)), plans.Finite ∧
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (a : γ → K),
      C * fieldLoss K ≤ projectiveHeight a → (∀ j, a j ≠ 0) → Win idx E a →
      ∃ F ∈ plans, ∃ z : σ → 𝓞 K,
        (∃ c : K, c ≠ 0 ∧ ∀ j, (F.val z j).val = c * a j) ∧
        Modest k (projectiveHeight a) z ∧
        ∀ᶠ T : ℕ in atTop, F.HasSavings T ⌊ρ * T⌋₊ (projectiveHeight a) z

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Lists
section
section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open NumberField Filter OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt

def Certified (σ : Scale) (s : ℕ) [NeZero s] {Axis K : Type} [Field K] [NumberField K]
    (z : Fin σ.N → Axis → 𝓞 K) (T : ℕ) (d : ProbeData K σ) {p : ℕ} [Fact p.Prime]
    (red : 𝓞 K →+* W p s (ZMod p)) : Prop :=
  ∀ target : Fin σ.N,
    HasCert
      (fun i x => red (z i x))
      (fun i l => (d.probe i l).map (W.base.comp red))
      d.first target
      (σ.Cstar * T * (p : ℝ) ^ (s - 1))
      (σ.rho * T * (p : ℝ) ^ (s - 1))

def GivesProbes (σ : Scale) (s : ℕ) [NeZero s] {Axis K : Type} [Field K] [NumberField K]
    (z : Fin σ.N → Axis → 𝓞 K) (H : Fin σ.N → ℝ) : Prop :=
  ∃ growth : ℕ, ∃ᶠ T : ℕ in atTop,
    ∃ d : ProbeData K σ,
      (∀ i, d.h i = T * H i) ∧
      Fintype.card d.Row ≤ T ^ growth ∧
      Fintype.card d.Col ≤ T ^ growth ∧
      ∃ᶠ p : ℕ in atTop,
        ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* W p s (ZMod p)),
          Certified σ s z T d red

def NoList (σ : Scale) (s : ℕ) [NeZero s] (u : ℝ) (k : ℕ) (Axis : Type) : Prop :=
  ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K]
    (z : Fin σ.N → Axis → 𝓞 K) (H : Fin σ.N → ℝ),
    (∀ i j, i < j → σ.separation * H i ≤ H j) →
    (∀ i, ∃ (L : Type) (_ : Field L) (_ : NumberField L)
      (f : 𝓞 L →+* 𝓞 K) (y : Axis → 𝓞 L),
      (∀ x, f (y x) = z i x) ∧
      (∀ x (v : InfinitePlace L), v (y x : L) ≤ Real.exp (2 * H i / k)) ∧
      C * cost u L ≤ H i) →
    ¬ GivesProbes σ s z H

def ListObstruction : Prop :=
  ∀ (s : ℕ) [NeZero s], 10 ^ 6 ≤ s →
    ∀ u : ℝ, 0 < u →
      ∀ᶠ S : ℝ in atTop, ∀ᶠ k : ℕ in atTop,
        ∀ (Axis : Type) [Fintype Axis] [DecidableEq Axis] [Nonempty Axis] (n₀ : ℕ),
          ∃ σ : Scale, σ.S = S ∧ n₀ ≤ σ.n ∧ NoList σ s u k Axis

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.DegreeBounds
section
section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k) [Fintype α] [Nonempty α]

lemma quota_le (T : ℕ) (b : β) (e : τ) :
    F.quota T b e * Fintype.card α ≤ T * F.mass b e := by
  have h : (F.quota T b e : ℝ) ≤ (T : ℝ) * F.mass b e / Fintype.card α := by
    unfold quota
    set r := (T : ℝ) * _ with hr
    rcases le_total 0 r with hr0 | hr0
    · apply (Nat.floor_le hr0).trans
      rw [hr, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans
        (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity))) (by positivity)
    · rw [Nat.floor_of_nonpos hr0, Nat.cast_zero]
      positivity
  exact_mod_cast (le_div_iff₀ (by positivity : (0 : ℝ) < Fintype.card α)).mp h

lemma degH_le (T J : ℕ) (b : β) : F.degH T J b ≤ k * T := by
  apply le_of_mul_le_mul_right _ (Fintype.card_pos (α := α))
  calc
    F.degH T J b * Fintype.card α
      ≤ ∑ e, T * F.mass b e * F.len e := by
        rw [degH, Finset.sum_mul]
        refine Finset.sum_le_sum fun e _ => ?_
        rw [mul_right_comm]
        exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans
          (F.quota_le T b e))
    _ = ∑ i : α, T * ∑ e, F.mult e (idx b i) * F.len e := by
      simp only [mass, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ ∑ _ : α, T * k := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (F.budget _)
    _ = _ := by simp; ac_rfl

lemma degH_add_L (T J : ℕ) (b : β) :
    F.degH T J b + F.L T J b = (k + 1) * T :=
  Nat.add_sub_of_le ((F.degH_le T J b).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _)))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.FrameSubstitution
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} [Fact p.Prime]
  {α R : Type} [Fintype α] [CommRing R]

lemma waeval_pull {A : Type*} [CommRing A] [Algebra R A]
    (x : α → W p s A) (m : Matrix α α (W p s R)) (f : WP α s R) :
    waeval x (pull m f) = waeval ((m.map (W.map (algebraMap R A))).mulVec x) f := by
  rw [pull, algHom_waeval]
  apply waeval_congr
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, map_waeval_wx]

lemma deg_pull (m : Matrix α α (W p s R)) {d : ℝ} {f : WP α s R}
    (hf : Deg (wt p) d f) : Deg (wt p) d (pull m f) := by
  refine hf.waeval_wt fun i => ?_
  rw [← zero_add (1 : ℝ)]
  exact WDeg.sum fun _ _ => WDeg.map_C.mul WDeg.wx

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate.Residual
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
variable {α τ : Type} [Fintype τ]

variable {m : τ → α → ℕ}

private def expansion (p : ℕ) [Fact p.Prime] (m : τ → α → ℕ) (f : WP α s R) :
    WP (τ ⊕ α) s R :=
  waeval (p := p) (fun j => (∏ e, wx (.inl e) ^ m e j) + wx (.inr j)) f

private def inc (p : ℕ) : (τ ⊕ α) × Fin s → ℝ :=
  scaledWt p (Sum.elim 0 1)

private def trimmed (p : ℕ) [Fact p.Prime] (m : τ → α → ℕ) (r : ℝ) (f : WP α s R) :=
  keep (fun I => Finsupp.weight (inc p) I ≤ r) (expansion p m f)

private theorem trimmed_high (r : ℝ) (f : WP α s R) :
    High (inc p) r (expansion p m f - trimmed p m r f) :=
  fun I h => lt_of_not_ge (onSupp_sub_keep _ _ I h)

variable [NeZero s]

private def baseSlot (e : τ) : (τ ⊕ α) × Fin s := (.inl e, 0)

private def divide (p : ℕ) [Fact p.Prime] (m : τ → α → ℕ)
    (b : τ → ℕ) (r : ℝ) (f : WP α s R) :=
  divAxes (trimmed p m r f) baseSlot b

variable {f : WP α s R} {r : ℝ} {b : τ → ℕ}

private theorem degree_divide {k D : ℝ} {t : τ → ℝ}
    (hf : Deg (wt p) D f)
    (hk : 0 ≤ k)
    (hcost : ∀ j, ∑ e, m e j * t e ≤ k) :
    Deg (scaledWt p (Sum.elim t (fun _ => k)))
      (k * D - ∑ e, b e * t e) (divide p m b r f) := by
  have h : Deg (scaledWt p (Sum.elim t (fun _ => k))) (k * D) (expansion p m f) := by
    refine Deg.waeval_scaled (v := fun _ => k) (hf.scaled hk) ?_
    intro j
    refine WDeg.add (WDeg.mono ?_ (hcost j)) WDeg.wx_scaled
    exact WDeg.prod fun e _ => WDeg.wx_scaled.pow _
  have h' : Deg (scaledWt p (Sum.elim t (fun _ => k))) (k * D) (trimmed p m r f) :=
    h.keep _
  simpa [divide, baseSlot, scaledWt, wt] using h'.divAxes baseSlot b

private theorem energy_divide [CharP R p] {D : ℝ} (hf : Deg (wt p) D f) :
    Deg (energy p) (((s : ℝ) - 1) * D) (divide p m b r f) := by
  have h : Deg (energy p) (((s : ℝ) - 1) * D) (trimmed p m r f) := by
    apply Deg.keep
    apply hf.to_energy.waeval_energy
    intro j
    refine WEnergy.add ?_ WEnergy.wx
    exact WEnergy.prod fun e _ => WEnergy.wx.pow _
  simpa [divide, baseSlot, energy] using h.divAxes baseSlot b

def Detects (p : ℕ) [Fact p.Prime] (f : WP α s R)
    (μ : α → ℕ) (pen d : ℝ) : Prop :=
  ∀ {ι : Type} (w : ι → ℝ) (_hw : ∀ i, 0 ≤ w i)
    (G : W p s (MvPolynomial ι R))
    (Y Δ : α → W p s (MvPolynomial ι R)),
    Low w 1 (W.base G) → (∀ j, WLow w pen (Δ j)) →
    Low w d (waeval (fun j => G ^ μ j * Y j + Δ j) f)

private theorem extracted {pen : ℝ} (hp : 0 ≤ pen)
    (h : ∀ e, 0 < b e → Detects p f (m e) pen (b e + pen * r)) :
    (∏ e, X (baseSlot e) ^ b e) * divide p m b r f = trimmed p m r f := by
  classical
  apply prod_mul_divAxes
  · exact fun _ _ hij => Sum.inl.inj (congrArg Prod.fst hij)
  intro I hI e
  obtain hb | hb := Nat.eq_zero_or_pos (b e)
  · exact hb ▸ Nat.zero_le _

  let w : (τ ⊕ α) × Fin s → ℝ := Pi.single (baseSlot e) 1 + pen • inc p
  have hw i : 0 ≤ w i := by
    apply add_nonneg
    · rw [Pi.single_apply]; split <;> simp
    · exact mul_nonneg hp (scaledWt_nonneg p (by rintro (_ | _) <;> simp) i)
  have order : Low w (b e + pen * r) (expansion p m f) := by
    unfold expansion
    simp_rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
    refine h e hb w hw _ _ _ ?_ ?_
    · exact Low.X (by simp [w, baseSlot, inc, scaledWt])
    · exact fun j k => Low.X (by simp [w, baseSlot, inc, scaledWt, wt])
  obtain ⟨hI', hinc⟩ := mem_support_keep.mp hI
  have horder : b e + pen * r ≤ Finsupp.weight w I := order I hI'
  unfold w at horder
  rw [weight_add, Finsupp.weight_single_index,
      nsmul_eq_mul, mul_one, weight_smul] at horder
  exact_mod_cast le_of_add_le_add_right
    (horder.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hinc hp)))

variable {σ : Type}

private theorem jet_substitute
    (hextract : (∏ e, X (baseSlot e) ^ b e) * divide p m b r f = trimmed p m r f)
    {z : σ → W p s R}
    (g : τ → W p s (WP σ s R)) (Δ : α → W p s (WP σ s R))
    (hΔ : ∀ j, WLow (wt p) 1 (W.map (shift z) (Δ j))) :
    Jet z r
      (waeval (fun j => (∏ e, g e ^ m e j) + Δ j) f)
      ((∏ e, W.base (g e) ^ b e) * waeval (Sum.elim g Δ) (divide p m b r f)) := by
  have h1 : waeval (Sum.elim g Δ) (expansion p m f) =
      waeval (fun j => (∏ e, g e ^ m e j) + Δ j) f := by
    rw [expansion, algHom_waeval]
    exact waeval_congr (by simp) _
  have h2 : waeval (Sum.elim g Δ) (trimmed p m r f) =
      (∏ e, W.base (g e) ^ b e) * waeval (Sum.elim g Δ) (divide p m b r f) := by
    simp [← hextract, baseSlot, W.base_apply]
  rw [← h1, ← h2, Jet, ← map_sub, algHom_waeval]
  apply (trimmed_high r f).waeval_scaled
  rintro (e | j)
  · exact WLow.any (wt_nonneg _)
  · exact hΔ j

theorem residual [CharP R p] {k D pen : ℝ} {t : τ → ℝ}
    (hf : Deg (wt p) D f)
    (hp : 0 ≤ pen)
    (h : ∀ e, 0 < b e → Detects p f (m e) pen (b e + pen * r))
    (hk : 0 ≤ k)
    (hcost : ∀ j, ∑ e, m e j * t e ≤ k)
    {A : α → MvPolynomial σ (W p s R)} (hA : ∀ j, Deg 1 k (A j))
    {g : τ → MvPolynomial σ (W p s R)} (hg : ∀ e, Deg 1 (t e) (g e)) :
    ∃ ψ : WP σ s R,
      Deg (wt p) (k * D - ∑ e, b e * t e) ψ ∧
      Deg (energy p) (((s : ℝ) - 1) * D) ψ ∧
      ∀ z : σ → W p s R,
        (∀ j, eval z (A j) = ∏ e, eval z (g e) ^ m e j) →
        Jet z r (waeval (fun j => expandW (A j)) f)
          ((∏ e, W.base (expandW (g e)) ^ b e) * ψ) := by
  let diff j := A j - ∏ e, g e ^ m e j
  have hd j : Deg 1 k (diff j) :=
    (hA j).sub ((Deg.prod fun e _ => (hg e).pow _).mono (hcost j))
  refine ⟨waeval (Sum.elim (fun e => expandW (g e)) (fun j => expandW (diff j)))
    (divide p m b r f), ?_, ?_, ?_⟩
  · apply (degree_divide hf hk hcost).waeval_scaled
    rintro (e | j)
    · exact (hg e).expandW
    · exact (hd j).expandW
  · apply (energy_divide hf).waeval_energy
    rintro (_ | _) <;> exact WEnergy.expandW _
  · intro z hz
    have hΔ j : WLow (wt p) 1 (W.map (shift z) (expandW (diff j))) :=
      WLow.expandW_shift (by simp [diff, hz])
    simpa [diff] using
      jet_substitute (extracted hp h) (fun e => expandW (g e)) _ hΔ

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Split.DisplacementEncoding
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Split

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} [Field K] {s : ℕ} [NeZero s]

def DisplacementAgreement (p L : ℕ) (Φ Φ' : Mixed σ s K) : Prop :=
  ∀ c : RingCon (Mixed σ s K), (∀ k : σ →₀ ℕ, L < k.degree → c (displacement p s k) 0) →
    c Φ Φ'

def DisplacementEncoded (p L : ℕ) (h : MvPolynomial σ K) (wd : ℝ) (td : ℕ) (Φ : Mixed σ s K) : Prop :=
  ∃ B : Mixed σ s K, WittDeg p wd B ∧ B.totalDegree ≤ td ∧
    DisplacementAgreement p L (ordinary h * B) Φ

variable {p : ℕ} {h : MvPolynomial σ K} {wd : ℝ} {L td : ℕ}
  {Φ Φ' : Mixed σ s K}

theorem DisplacementEncoded.of_matches_zero (hΦ : DisplacementAgreement p L Φ 0) :
    DisplacementEncoded p L h wd td Φ :=
  ⟨0, .zero, by simp, fun c hc => by rw [mul_zero]; exact c.symm (hΦ c hc)⟩

theorem DisplacementEncoded.zero : DisplacementEncoded p L h wd td (0 : Mixed σ s K) :=
  DisplacementEncoded.of_matches_zero fun c _ => c.refl _

theorem DisplacementEncoded.add (hΦ : DisplacementEncoded p L h wd td Φ)
    (hΦ' : DisplacementEncoded p L h wd td Φ') :
    DisplacementEncoded p L h wd td (Φ + Φ') := by
  obtain ⟨B, hw, ht, hz⟩ := hΦ
  obtain ⟨B', hw', ht', hz'⟩ := hΦ'
  refine ⟨B + B', hw.add hw', (totalDegree_add ..).trans (max_le ht ht'), fun c hc => ?_⟩
  rw [mul_add]
  exact c.add (hz c hc) (hz' c hc)

theorem DisplacementEncoded.sum {ι : Type*} {t : Finset ι} {a : ι → Mixed σ s K}
    (ha : ∀ i ∈ t, DisplacementEncoded p L h wd td (a i)) :
    DisplacementEncoded p L h wd td (∑ i ∈ t, a i) :=
  Finset.sum_induction _ _ (fun _ _ => DisplacementEncoded.add) DisplacementEncoded.zero ha

theorem displacementEncoded_term {m : WP σ s K} {w : ℝ} {r : MvPolynomial σ K}
    (hm : Deg (wt p) w m)
    (hw : w + P p s * L ≤ wd)
    (hr : r.totalDegree ≤ td)
    (hdiv : ∀ k : σ →₀ ℕ, k.degree ≤ L → h ∣ hasse k (h * r)) :
    DisplacementEncoded p L h wd td (C (m * aeval (basePow p s) (h * r))) := by
  rw [map_mul, taylor, Finset.mul_sum]
  refine DisplacementEncoded.sum fun k hk => ?_
  rw [← mul_assoc]
  rcases le_or_gt k.degree L with hk' | hk'
  · obtain ⟨q, hq⟩ := hdiv k hk'
    rw [hq, map_mul, mul_left_comm, mul_assoc]
    refine ⟨_, ?_, ?_, fun c _ => c.refl _⟩
    · refine (((WittDeg.C hm).mul (.ordinary q)).mul (degree_displacement k)).mono ?_
      rw [add_zero]
      refine le_trans ?_ hw
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hk') P_nonneg)
    · refine (totalDegree_mul ..).trans ?_
      refine le_trans (add_le_add ?_ (totalDegree_disp _ k))
        ((totalDegree_hasse_quot hk hq).trans hr)
      exact (totalDegree_mul ..).trans (by simpa using totalDegree_ordinary (s := s) q)
  · refine DisplacementEncoded.of_matches_zero fun c hc => ?_
    refine c.trans (c.mul (c.refl _) (hc k hk')) ?_
    rw [mul_zero]; exact c.refl _

theorem displacementEncoded_residual [Fact p.Prime] [Fintype σ]
    {M E : ℝ} {a : MvPolynomial σ K} {R : WP σ s K}
    (hM : Deg (wt p) (M * P p s) R)
    (hE : Deg (energy p) E R)
    (ht : a.totalDegree + M ≤ (td : ℝ))
    (hw : E + Fintype.card σ * P p s + P p s * L ≤ wd)
    (hdiv : ∀ (q : MvPolynomial σ K) (k : σ →₀ ℕ), k.degree ≤ L →
      h ∣ hasse k (h * a * q)) :
    DisplacementEncoded p L h wd td (C (aeval (basePow p s) (h * a) * R)) := by
  rw [R.as_sum, Finset.mul_sum, map_sum]
  refine DisplacementEncoded.sum fun m hm => ?_
  have wn (i : σ × Fin s) : 0 ≤ wt p i := pow_nonneg (Nat.cast_nonneg _) _
  have we (i : σ) (j : Fin s) (hj : j ≠ 0) :
      wt p (i, j) ≤ energy p (i, j) := by
    have hj' : 1 ≤ j.val := Nat.pos_of_ne_zero fun h' => hj (Fin.ext h')
    exact le_mul_of_one_le_left (wn _) (by exact_mod_cast hj')
  obtain ⟨k, r, hr, hk, heq⟩ := factor_base (P := p ^ (s-1))
    (pow_pos (Fact.out : p.Prime).pos _) (wt p) (energy p) wn
    (by simp [wt]) (by simp [energy]) we m (coeff m R)
  rw [heq]
  change DisplacementEncoded _ _ _ _ _ (C (_ * (_ * aeval (basePow p s) _)))
  rw [mul_left_comm, ← map_mul, mul_assoc h]
  rw [Nat.cast_pow] at hr hk
  refine displacementEncoded_term (Deg.monomial ?_) hw ?_ ?_
  · exact hr.trans (add_le_add (hE m hm) le_rfl)
  · have hk' : (k.degree : ℝ) ≤ M := by
      refine (mul_le_mul_iff_left₀ (P_pos (p := p) (s := s))).mp ?_
      rw [mul_comm]
      exact hk.trans (hM m hm)
    have ht' : (a.totalDegree : ℝ) + k.degree ≤ td := (add_le_add le_rfl hk').trans ht
    exact (totalDegree_mul ..).trans
      ((add_le_add le_rfl (totalDegree_monomial_le ..)).trans (by exact_mod_cast ht'))
  · simpa only [← mul_assoc] using hdiv (monomial k 1)

theorem displacementEncoded_prod [Fact p.Prime] [Fintype σ] {τ : Type*} [Fintype τ]
    {g : τ → MvPolynomial σ K} {b n : τ → ℕ} {R : WP σ s K}
    {M E : ℝ}
    (hg : ∀ e, (g e).totalDegree ≤ n e)
    (hM : Deg (wt p) ((M - ∑ e, (b e : ℝ) * n e) * P p s) R)
    (hE : Deg (energy p) E R)
    (hw : E + Fintype.card σ * P p s + P p s * L ≤ wd) :
    let b' (e : τ) := b e - L
    let H : ℕ := ∑ e, b' e * n e
    DisplacementEncoded p L (∏ e, g e ^ b' e) wd ⌈M - H⌉₊
      (C ((∏ e, aeval (basePow p s) (g e) ^ b e) * R)) := by
  intro b' H
  let h := ∏ e, g e ^ b' e
  let a := ∏ e, g e ^ (b e - b' e)
  have hb (e : τ) : b' e ≤ b e := Nat.sub_le ..
  have ha : h * a = ∏ e, g e ^ b e := by
    unfold h a
    simp only [← Finset.prod_mul_distrib, ← pow_add, Nat.add_sub_cancel' (hb _)]
  have ht : H + a.totalDegree ≤ ∑ e, b e * n e := by
    refine le_trans (add_le_add le_rfl (totalDegree_finsetProd ..)) ?_
    unfold H
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    refine le_trans (add_le_add le_rfl
      ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hg e)))) ?_
    rw [← add_mul, Nat.add_sub_cancel' (hb e)]
  simp only [← map_pow, ← map_prod, ← ha]
  refine displacementEncoded_residual hM hE ?_ hw ?_
  · have ht' : (H : ℝ) + a.totalDegree ≤ ∑ e, (b e : ℝ) * n e := by exact_mod_cast ht
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only [ht']
  · intro q k hk
    rw [ha]
    exact Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ hk

def rectCon [Fact p.Prime] (z : σ → W p s K) (d : ℝ) (J : ℕ) :
    RingCon (Mixed σ s K) where
  r := Rect z d J
  iseqv := ⟨Rect.refl, Rect.symm, Rect.trans⟩
  add' := Rect.add
  mul' := Rect.mul

theorem DisplacementAgreement.rect [Fact p.Prime] [CharP K p] {d : ℝ} {J : ℕ}
    (h : DisplacementAgreement p (2 * J) Φ Φ') (hd : d < P p s * (J + 1)) (z : σ → W p s K) :
    Rect z d J (ordShift (center z) Φ) (ordShift (center z) Φ') := by
  refine h ((rectCon z d J).comap (ordShift (center z))) fun k hk => ?_
  rw [RingCon.comap_rel, map_zero]
  exact rect_displacement z hd hk

end OAI.NumberTheory.ABC.Split
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate.ProductJet
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {σ α τ : Type}

private theorem aeval_basePow (g : MvPolynomial σ (W p s (ZMod p))) :
    aeval (basePow p s) (map W.base g) =
      W.base (expandW g) ^ (p ^ (s - 1)) := by
  rw [base_expandW]
  generalize map W.base g = h
  induction h using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_eq, rename_C, ← map_pow, ZMod.pow_card_pow]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_pow_char_pow]
  | mul_X a i ha => rw [map_mul, map_mul, ha, rename_X, mul_pow, aeval_X]; rfl

variable [Fintype σ] [Fintype τ]

theorem mix {m : τ → α → ℕ} {f : WP α s (ZMod p)} {g : τ → MvPolynomial σ (W p s (ZMod p))}
    {A : α → MvPolynomial σ (W p s (ZMod p))} {quota t : τ → ℕ} {pen ρ : ℝ} {T k : ℕ}
    (hT : Fintype.card σ ≤ T) (hρ : ρ ≤ 1) (hp : 0 ≤ pen)
    (hcost : ∀ j, ∑ e, m e j * t e ≤ k)
    (hA : ∀ j, Deg 1 k (A j)) (hg : ∀ e, Deg 1 (t e) (g e)) :
    let D := T * (p : ℝ) ^ (s - 1)
    let J := ⌊ρ * T⌋₊
    let quota' e := quota e - 2 * J
    Deg (wt p) D f →
    (∀ e, 0 < quota e →
      Detects p f (m e) pen (quota e * (p : ℝ) ^ (s - 1) + pen * (ρ * D))) →
    ∃ B : Mixed σ s (ZMod p),
      WittDeg p ((s + 2) * D) B ∧
      B.totalDegree ≤ k * T - ∑ e, quota' e * t e ∧
      ∀ z : σ → (W p s (ZMod p)), (∀ j, eval z (A j) = ∏ e, eval z (g e) ^ m e j) →
        Rect z (ρ * D) J (ordShift (W.base ∘ z)
          (ordinary (∏ e, map W.base (g e) ^ quota' e) * B))
          (C (waeval (fun j => expandW (A j)) f)) := by
  intro D J quota' hf h
  have pp : 0 < P p s := P_pos
  have hd : ρ * D < P p s * (J + 1) := by
    unfold D
    rw [← mul_assoc, mul_comm (P p s)]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) pp
  have hJ : J ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)

  let b e := p ^ (s - 1) * quota e
  have hb : ∀ e, 0 < b e → Detects p f (m e) pen (b e + pen * (ρ * D)) := by
    intro e he
    rw [show b e = quota e * p ^ (s - 1) from mul_comm .., Nat.cast_mul, Nat.cast_pow]
    exact h e (Nat.pos_of_mul_pos_left he)
  obtain ⟨ψ, hw, he, hjet⟩ := residual hf hp hb (Nat.cast_nonneg k)
    (fun j => by exact_mod_cast hcost j) hA hg
  have hw' : Deg (wt p) (((k : ℝ) * T - ∑ e, (quota e : ℝ) * t e) * P p s) ψ := by
    rw [sub_mul, mul_assoc, mul_comm (∑ e, _) (P p s), Finset.mul_sum]
    simpa only [b, D, P, Nat.cast_mul, Nat.cast_pow, mul_assoc] using hw
  have hwd : ((s : ℝ) - 1) * D + Fintype.card σ * P p s + P p s * ((2 * J : ℕ) : ℝ) ≤
      (s + 2) * D := by
    push_cast
    calc
      _ ≤ ((s : ℝ) - 1) * D + T * P p s + P p s * (2 * T) := by gcongr
      _ = _ := by unfold D P; ring
  obtain ⟨B, hB, ht, heq⟩ := displacementEncoded_prod
    (fun e => (deg_one_nat_iff _).mp ((hg e).map W.base)) hw' he hwd
  refine ⟨B, hB, ht.trans ?_, fun z hz => ?_⟩
  · rw [Nat.ceil_le, sub_le_iff_le_add]
    exact_mod_cast le_tsub_add
  · have hz0 : W.base ∘ z = center z := by
      funext j; exact (ZMod.pow_card_pow _).symm
    rw [hz0]
    refine (heq.rect hd z).trans ?_
    simp only [ordShift_C, aeval_basePow, ← pow_mul]
    exact Rect.C (hjet z hz).symm

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.PolynomialCertificate
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial JetCount
open scoped Matrix

variable {α β γ τ σ ι : Type} [Fintype α]
variable {p s : ℕ} [Fact p.Prime]

private def act (L : Matrix α α (W p s (ZMod p))) (Y : α → MvPolynomial σ (W p s (ZMod p))) :
    α → MvPolynomial σ (W p s (ZMod p)) :=
  L.map C *ᵥ Y

private theorem eval_act (L : Matrix α α (W p s (ZMod p))) (Y : α → MvPolynomial σ (W p s (ZMod p))) (z : σ → (W p s (ZMod p))) :
    eval z ∘ act L Y = L *ᵥ (eval z ∘ Y) := by
  ext1
  simp [act, Matrix.mulVec, dotProduct]

private theorem deg_act (L : Matrix α α (W p s (ZMod p))) {k : ℝ} {Y : α → MvPolynomial σ (W p s (ZMod p))}
    (h : ∀ j, Deg 1 k (Y j)) (j : α) :
    Deg 1 k (act L Y j) :=
  Deg.sum fun i _ => (h i).C_mul _

private theorem common [DecidableEq α] (L : (Matrix α α (W p s (ZMod p)))ˣ)
    (Y : α → MvPolynomial σ (W p s (ZMod p))) (f : WP α s (ZMod p)) :
    waeval (expandW ∘ act (↑L⁻¹) Y) (pull L.val f) = waeval (expandW ∘ Y) f := by
  let g := W.map (p := p) (s := s) (algebraMap (ZMod p) (WP σ s (ZMod p)))
  have h : expandW ∘ act (↑L⁻¹) Y = (L⁻¹).val.map g *ᵥ (expandW ∘ Y) := by
    ext1
    simp [act, Matrix.mulVec, dotProduct, g]
  rw [waeval_pull, h, Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one,
    Matrix.one_mulVec]
  · exact map_zero _
  · exact map_one _

variable {idx : β → α → γ} [Fintype τ] {E k T : ℕ} (F : ProbePlan idx τ σ E k)
variable [DecidableEq α] [NeZero s]
variable {ρ : ℝ} {M : β → (Matrix α α (W p s (ZMod p)))ˣ} {f : WP α s (ZMod p)}

omit [DecidableEq α] [Fintype α] in
private theorem degree_a (j : γ) : Deg 1 k (F.a j) :=
  (Deg.prod fun e _ => ((deg_one_nat_iff _).mpr (F.deg e)).pow _).mono
    (by exact_mod_cast F.budget j)

private theorem detection
    (hf : IsTarget E M ρ (T * (p : ℝ) ^ (s - 1)) f)
    (b : β) (e : τ) (hq : 0 < F.quota T b e) :
    PolynomialCertificate.Detects p (pull (M b).val f) (F.mult e ∘ idx b) (E + s)
      (F.quota T b e * (p : ℝ) ^ (s - 1) + (E + s) * (ρ * (T * (p : ℝ) ^ (s - 1)))) := by
  intro v w hw G Y Δ hG hΔ
  refine (hf.order b _ (fun _ => F.mult_le ..) hw G Y Δ hG hΔ).mono ?_
  conv_rhs => rw [add_mul, mul_assoc ((E : ℝ) + s)]
  refine add_le_add ?_ le_rfl
  rw [← mul_assoc, mul_comm _ (T : ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Nat.floor_le (Nat.pos_of_floor_pos hq).le

variable [Fintype σ] [Nonempty α]

private theorem representatives
    (hf : IsTarget E M ρ (T * (p : ℝ) ^ (s - 1)) f)
    (hT : Fintype.card σ ≤ T) (hρ : ρ ≤ 1)
    {Y : α → MvPolynomial σ (W p s (ZMod p))} (hY : ∀ j, Deg 1 k (Y j)) (b : β) :
    let D := T * (p : ℝ) ^ (s - 1)
    let J := ⌊ρ * T⌋₊
    ∃ B : Mixed σ s (ZMod p),
      WittDeg p ((s + 2) * D) B ∧
      B.totalDegree + J ≤ F.L T J b ∧
      ∀ z : σ → (W p s (ZMod p)), (M b).val *ᵥ (F.val z ∘ idx b) = eval z ∘ Y →
        Rect z (ρ * D) J (ordShift (W.base ∘ z)
          (ordinary (map (Int.castRingHom _) (F.h T J b)) * B))
          (C (waeval (expandW ∘ Y) f)) := by
  intro D J
  let A := act ((M b)⁻¹).val Y
  have hA : ∀ j, Deg 1 k (A j) := deg_act _ hY
  let g e := map (Int.castRingHom (W p s (ZMod p))) (F.g e)
  have hg : ∀ e, Deg 1 (F.len e) (g e) :=
    fun e => ((deg_one_nat_iff _).mpr (F.deg e)).map _
  obtain ⟨B, hw, ht, hz⟩ := PolynomialCertificate.mix (m := fun e j => F.mult e (idx b j))
    hT hρ (by positivity : 0 ≤ (E : ℝ) + s)
    (fun j => F.budget _) hA hg (deg_pull _ hf.deg) (F.detection hf b)
  refine ⟨B, hw, ?_, fun z hzY => ?_⟩
  · have hJ : J ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)
    change B.totalDegree ≤ k * T - F.degH T J b at ht
    unfold L
    rw [add_mul, one_mul, add_comm (k * T), Nat.add_sub_assoc (F.degH_le ..), add_comm T]
    exact add_le_add ht hJ
  · have ha : eval z ∘ A = F.val z ∘ idx b := by
      rw [eval_act, ← hzY, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    have harg (j : α) : eval z (A j) = ∏ e, eval z (g e) ^ F.mult e (idx b j) := by
      rw [show eval z (A j) = _ from congrFun ha j, Function.comp_apply, val, a]
      simp [g, eval_map]
      rfl
    have hgg (e : τ) : map W.base (g e) = map (Int.castRingHom _) (F.g e) := by
      unfold g
      rw [map_map, show W.base.comp (Int.castRingHom (W p s (ZMod p))) = Int.castRingHom (ZMod p)
        from Subsingleton.elim ..]
    rw [← common (M b)]
    rw [h, map_prod]
    simp only [map_pow, ← hgg]
    exact hz z harg

variable [DecidableEq σ] [Fintype β] [DecidableEq β]

set_option maxRecDepth 5200 in
set_option maxHeartbeats 2000000 in
theorem certificate {R : Type} [CommRing R] {red : R →+* (W p s (ZMod p))}
    {z : ι → σ → R} {x : ι → α → (W p s (ZMod p))} {first : β} {target : ι}
    {P : MvPolynomial α (ZMod p)} {T₀ : ℕ} {degree radius : ℝ}
    (hT : Fintype.card σ ≤ T) (hρ : ρ ≤ 1) (hdvd : T₀ ∣ T)
    (hP : Avoids E T₀ M ρ P)
    (hrel : ∀ i b, (M b).val *ᵥ (fun j => red (F.val (z i) (idx b j))) = x i)
    (hx : eval (W.base ∘ x target) P ≠ 0)
    (hd : (s + 3) * (T * (p : ℝ) ^ (s - 1)) ≤ degree)
    (hr : radius ≤ ρ * (T * (p : ℝ) ^ (s - 1))) :
    OAI.NumberTheory.ABC.HasCert (fun i j => red (z i j))
      (fun i b => (F.S T ⌊ρ * T⌋₊ (z i) b).map (W.base.comp red))
      first target degree radius := by
  let D := T * (p : ℝ) ^ (s - 1)
  let J := ⌊ρ * T⌋₊
  let z' i := red ∘ z i
  let c i := W.base ∘ z' i
  obtain ⟨f, hf, ht⟩ := hP _ hx T hdvd

  have hrel' i b : (M b).val *ᵥ (F.val (z' i) ∘ idx b) = x i := by
    rw [show F.val (z' i) ∘ idx b =
      (fun j => red (F.val (z i) (idx b j))) from funext fun j => F.val_map red (z i) (idx b j)]
    exact hrel i b
  let Y := act (M first).val (fun j => map (Int.castRingHom _) (F.a (idx first j)))
  have hY : ∀ j, Deg 1 k (Y j) :=
    deg_act _ (fun j => (F.degree_a _).map _)
  have hY' i : eval (z' i) ∘ Y = x i := by
    rw [eval_act, ← hrel' i first]
    congr 1
    funext j
    simp only [Function.comp_apply, eval_map, val]
    rfl
  let Φ := waeval (expandW ∘ Y) f
  have hΦ : waeval (z' target) Φ ≠ 0 := by
    unfold Φ
    rw [algHom_waeval]
    simp_rw [Function.comp_apply, map_waeval_expandW_self]
    rw [← hY' target] at ht
    exact ht

  choose B hB hL he using F.representatives hf hT hρ hY
  obtain ⟨A, ha, hinv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hΦ) radius
  let H b : Mixed σ s (ZMod p) := ordinary (map (Int.castRingHom _) (F.h T J b))
  refine hasCert_pairing c (fun i b t => if t = b then ordShift (c i) (H b) else 0)
    B (fun _ => C Φ) ?_ hB hL ?_ (normalizes_witt ha hinv _) ?_
  · intro i b t m n
    rw [F.S_map, F.S_apply]
    split
    · rw [← coeff_ordinary, ordinary_translate, map_mul ordinary,
        ordinary_monomial, map_one, map_mul]
      rfl
    · rw [map_zero, zero_mul, coeff_zero_apply]
  · intro i b
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← map_mul]
    have := he b (z' i) ((hrel' i b).trans (hY' i).symm)
    exact fun m hm => (this m hm).mono hr
  · apply le_trans _ hd
    calc
      _ ≤ (s + 2) * D + 1 * D := add_le_add le_rfl
        (hr.trans (mul_le_mul_of_nonneg_right hρ (by positivity)))
      _ = _ := by unfold D; ring

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end
