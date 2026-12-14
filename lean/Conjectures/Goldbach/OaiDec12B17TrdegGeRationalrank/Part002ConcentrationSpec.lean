import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part078Fixed
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part032Specialization
import Mathlib.NumberTheory.Padics.Complex

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.ApproximationFamilies
section

/-!
# Families of p-adic algebraic approximations

At each scale, a tuple is approximated by a nearby solution of bounded integral
polynomial equations over a fixed algebraically independent subtuple. We record
both the root and derivative bounds, as well as a weighted test comparing
polynomial evaluation on a p-adic ball and a complex ball.
-/

section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation

open MvPolynomial Metric Filter Arith.Elim

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {m : ℕ}

/-- Weighted sup test for all integer polynomials. -/
def Test (a : Fin m → ℂ_[p]) (r R ρ : ℝ) : Prop :=
  ∀ P : MvPolynomial (Fin m) ℤ, P ≠ 0 →
    ∃ s ∈ ball a r, AlgebraicIndependent ℚ s ∧
      ∃ t ∈ ball (0 : Fin m → ℂ) R, AlgebraicIndependent ℚ t ∧
        0 ≤ ρ * Real.log ‖aeval s P‖ + Real.log ‖aeval t P‖

/-- An approximation at scale `k`, with bounded root relations and polynomial separation. -/
structure IsApproximation (x : ι → ℂ_[p]) (idx : Fin m → ι) (k H : ℕ) (ξ R : ℝ)
    (w : ι → ℂ_[p]) : Prop where
  base : w ∘ idx = x ∘ idx
  close : dist w x ≤ Real.exp (- ((k : ℝ) ^ (1 + 4 * ξ)))
  root (i : ι) :
    ∃ P : MvPolynomial (Option (Fin m)) ℤ,
      P.totalDegree ≤ H ∧ (∀ j, ‖P.coeff j‖ ≤ Real.exp H) ∧ P ≠ 0 ∧
      (atTuple (x ∘ idx) P).IsRoot (w i) ∧
      Real.exp (- ((k : ℝ) ^ (1 - ξ))) ≤
        ‖(atTuple (x ∘ idx) P).derivative.eval (w i)‖
  gap (P : MvPolynomial ι ℤ)
      (hd : (P.totalDegree : ℝ) ≤ (k : ℝ) ^ ξ)
      (hc : ∀ j, ‖P.coeff j‖ ≤ Real.exp ((k : ℝ) ^ ξ)) :
    aeval w P ≠ 0 →
      Real.exp (- ((k : ℝ) ^ (1 - ξ))) ≤ ‖aeval w P‖
  test : Test (x ∘ idx) (Real.exp (- ((k : ℝ) ^ (1 + 4 * ξ)))) R ((k : ℝ) ^ (ξ - 1))

/-- Approximations with a common algebraically independent base and scales tending to infinity. -/
structure Family (x : ι → ℂ_[p]) (idx : Fin m → ι) where
  indep : AlgebraicIndependent ℚ (x ∘ idx)
  ξ : ℝ
  hξ : ξ ∈ Set.Ioo (0 : ℝ) 1
  R : ℝ
  hR : 1 ≤ R
  k : ℕ → ℕ
  k_large (n) : 2 ≤ k n
  scales : Tendsto k atTop atTop
  H : ℕ → ℕ
  hH (n) : 1 ≤ H n
  subpower (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, (H n : ℝ) ≤ (k n : ℝ) ^ ε
  w : ℕ → ι → ℂ_[p]
  sheet (n) : IsApproximation x idx (k n) (H n) ξ R (w n)

class HasApproximationFamilies : Prop where
  exists_family {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] (x : ι → ℂ_[p]) (hx : ∀ j, ‖x j‖ ≤ 1)
      (i : ι) (ht : Transcendental ℚ (x i)) :
    ∃ (m : ℕ) (idx : Fin m → ι), i ∈ Set.range idx ∧ Nonempty (Family x idx)

open OAI.NumberTheory.Transcendence.Schanuel

lemma IsApproximation.sizedRoot {x : ι → ℂ_[p]} {idx : Fin m → ι} {k H : ℕ} {ξ R : ℝ}
    {w : ι → ℂ_[p]} (h : IsApproximation x idx k H ξ R w)
    (σ : ℂ_[p] ≃ₐ[ℚ] ℂ) (i : ι) :
    PolynomialGap.SizedRoot (σ ∘ x ∘ idx) H (σ (w i)) := by
  obtain ⟨P,d,c,v,u,-⟩ := h.root i
  rw [Polynomial.IsRoot, eval_atTuple] at u
  refine ⟨P,d,c,v,?_⟩
  have he := congrArg (σ.toAlgHom.restrictScalars ℤ) u
  rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at he
  rw [show (fun j : Option (Fin m) => j.elim (σ (w i)) (σ ∘ x ∘ idx)) =
    σ ∘ snoc (x ∘ idx) (w i) from funext (by rintro (_ | _) <;> rfl)]
  exact he

end OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.SplitLaw
section

/-!
# Product-formula laws with a distinguished prime

At a selected prime, the finite-place mean is written in terms of actual embeddings
into the completed algebraic closure of the p-adics. The remaining finite-place
mean is supported on places away from that prime. The underlying law comes from
`OAI.NumberTheory.Transcendence.Schanuel.Places.ProductFormula`.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula
open OAI.NumberTheory.Transcendence.Schanuel
open Places

abbrev PadicAlgEquiv (p : ℕ) [Fact p.Prime] := ℂ ≃ₐ[ℚ] ℂ_[p]
abbrev AwayFinitePlace (p : ℕ) := {v : FinitePlace // v.abv p = 1}

variable {p : ℕ} [Fact p.Prime]

def finitePlaceOfPadicEquiv (σ : PadicAlgEquiv p) : FinitePlace where
  abv := (IsAbsoluteValue.toAbsoluteValue norm).comp
    (f := σ.toAlgHom.toRingHom) σ.injective
  nonarch x y := by
    change ‖σ (x + y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..
  nontriv := by
    obtain ⟨y,hy⟩ := NormedField.exists_one_lt_norm ℂ_[p]
    exact ⟨σ.symm y, show 1 < ‖σ (σ.symm y)‖ from by simpa⟩

def padicPlace (σ : PadicAlgEquiv p) : Place := .fin (finitePlaceOfPadicEquiv σ)
def awayPlace (v : AwayFinitePlace p) : Place := .fin v.val

abbrev PadicLogBounded : (PadicAlgEquiv p → ℝ) → Prop := LogBoundedOn padicPlace
abbrev AwayLogBounded : (AwayFinitePlace p → ℝ) → Prop := LogBoundedOn awayPlace

lemma padicPlace_log_p (σ : PadicAlgEquiv p) : (padicPlace σ).log p = -Real.log p := by
  change Real.log ‖σ p‖ = _
  rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  simp

omit [Fact p.Prime] in
lemma awayPlace_log_p (v : AwayFinitePlace p) : (awayPlace v).log p = 0 := by
  change Real.log (v.val.abv p) = _
  rw [v.property, Real.log_one]

structure Law (p : ℕ) [Fact p.Prime] where
  arch : (Arch → ℝ) →ₗ[ℝ] ℝ
  paid : (PadicAlgEquiv p → ℝ) →ₗ[ℝ] ℝ
  unpaid : (AwayFinitePlace p → ℝ) →ₗ[ℝ] ℝ
  arch_nonneg : ∀ {f}, ArchLogBounded f → (∀ σ, 0 ≤ f σ) → 0 ≤ arch f
  paid_nonneg : ∀ {f}, PadicLogBounded f → (∀ σ, 0 ≤ f σ) → 0 ≤ paid f
  unpaid_nonneg : ∀ {f}, AwayLogBounded f → (∀ v, 0 ≤ f v) → 0 ≤ unpaid f
  arch_one : arch (fun _ => 1) = 1
  prod (x : ℂ) :
    arch (fun σ => (Place.arch σ).log x) +
      (paid (fun σ => (padicPlace σ).log x) + unpaid (fun v => (awayPlace v).log x)) = 0

namespace Law
variable (μ : Law p)

def toLaw : Places.Law where
  arch := μ.arch
  fin := μ.paid.comp (LinearMap.funLeft ℝ ℝ finitePlaceOfPadicEquiv) + μ.unpaid.comp (LinearMap.funLeft ℝ ℝ Subtype.val)
  arch_nonneg := μ.arch_nonneg
  fin_nonneg := fun h nn => add_nonneg (μ.paid_nonneg (h.comp _) (fun _ => nn _))
    (μ.unpaid_nonneg (h.comp _) (fun _ => nn _))
  arch_one := μ.arch_one
  prod := μ.prod

abbrev h (x : ℂ) := μ.toLaw.h x

def mass (s : Set (PadicAlgEquiv p)) := μ.paid (s.indicator (fun _ => 1))

lemma arch_const (c : ℝ) : μ.arch (fun _ => c) = c := μ.toLaw.arch_const c

lemma paid_one : μ.paid (fun _ => 1) = 1 := by
  have pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hp (σ : Arch) : (Place.arch σ).log p = Real.log p := by
    change Real.log ‖σ p‖ = _
    rw [map_natCast, Complex.norm_natCast]
  have h := μ.prod p
  simp_rw [hp, padicPlace_log_p, awayPlace_log_p, mean_zero, arch_const] at h
  apply mul_left_cancel₀ pos.ne'
  rw [← mean_const_mul]
  simp only [mul_one]
  rw [mean_neg] at h
  linarith

end Law

/-- Flexibility allowing reselection preserving heights and finite-cylinder
masses at p. -/
def Adjustable (good : Law p → Prop) : Prop :=
  ∀ μ : Law p, ∃ ν : Law p, good ν ∧ ν.h = μ.h ∧
    ∀ (s : Set (PadicAlgEquiv p)) (t : Set ℂ), t.Finite →
      (∀ σ τ : PadicAlgEquiv p, (∀ x ∈ t, σ x = τ x) → σ ∈ s → τ ∈ s) →
      ν.mass s = μ.mass s

end OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.SplitMeans
section

/-!
# Positivity and normalization of the p-adic mean

Bounded functions on the p-adic embeddings are in the domain of the selected
mean. Their positivity and normalization give the corresponding properties of
the associated mass.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula

open OAI.NumberTheory.Transcendence.Schanuel.Places

variable {p : ℕ} [Fact p.Prime]

lemma PadicLogBounded.const (c : ℝ) : PadicLogBounded (fun _ : PadicAlgEquiv p => c) := by
  have hp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have h := (LogBoundedOn.log (π := padicPlace (p := p)) p).const_mul (c / -Real.log p)
  simpa only [padicPlace_log_p, div_mul_cancel₀ _ (neg_ne_zero.mpr hp.ne')] using h

lemma PadicLogBounded.bdd {f : PadicAlgEquiv p → ℝ} (c : ℝ) (h : ∀ σ, |f σ| ≤ c) : PadicLogBounded f :=
  (PadicLogBounded.const c).mono_abs h

namespace Law

variable (μ : ProductFormula.Law p)

@[simp] lemma paid_const (c : ℝ) : μ.paid (fun _ => c) = c := by
  simpa only [μ.paid_one, mul_one] using mean_const_mul μ.paid c (fun _ => 1)

lemma arch_mono {f g} (hf : ArchLogBounded f) (hg : ArchLogBounded g) (h : ∀ σ, f σ ≤ g σ) :
    μ.arch f ≤ μ.arch g :=
  μ.toLaw.arch_mono hf hg h

lemma paid_mono {f g} (hf : PadicLogBounded f) (hg : PadicLogBounded g) (h : ∀ σ, f σ ≤ g σ) :
    μ.paid f ≤ μ.paid g := by
  rw [← sub_nonneg, ← mean_sub]
  exact μ.paid_nonneg (hg.sub hf) (fun σ => sub_nonneg.mpr (h σ))

lemma unpaid_mono {f g} (hf : AwayLogBounded f) (hg : AwayLogBounded g) (h : ∀ v, f v ≤ g v) :
    μ.unpaid f ≤ μ.unpaid g := by
  rw [← sub_nonneg, ← mean_sub]
  exact μ.unpaid_nonneg (hg.sub hf) (fun v => sub_nonneg.mpr (h v))

lemma mass_nonneg (s : Set (PadicAlgEquiv p)) : 0 ≤ μ.mass s :=
  μ.paid_nonneg ((PadicLogBounded.const _).indicator s)
    (fun σ => by by_cases h : σ ∈ s <;> simp [h])

lemma mass_mono {s t : Set (PadicAlgEquiv p)} (hst : s ⊆ t) : μ.mass s ≤ μ.mass t := by
  refine μ.paid_mono ((PadicLogBounded.const _).indicator s) ((PadicLogBounded.const _).indicator t) fun σ => ?_
  by_cases h : σ ∈ s
  · simp [h, hst h]
  · by_cases ht : σ ∈ t <;> simp [h, ht]

@[simp] lemma mass_univ : μ.mass Set.univ = 1 := by simp [mass]

lemma mass_le_one (s : Set (PadicAlgEquiv p)) : μ.mass s ≤ 1 :=
  (μ.mass_mono (Set.subset_univ _)).trans μ.mass_univ.le

end Law
end OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.ConcentrationSpec
section

/-!
# Concentration of embeddings with prescribed root values

Fix roots of selected coordinates at the center of an approximation family.
The split product-formula law gives a lower bound on the mass of embeddings
that approximate the target tuple and realize a prescribed conjugate of the
selected roots. These embeddings also agree on an algebraic marker that controls
the selected p-adic place on constants.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula

open Approximation Filter

/-- Concentration of embeddings for root orders bounded by a small power. -/
class PacketConcentration : Prop where
  has {p : ℕ} [Fact p.Prime] {good : Law p → Prop} (hg : Adjustable good)
      {ι : Type} [Fintype ι] {x : ι → ℂ_[p]} (hx : ∀ i, ‖x i‖ ≤ 1)
      {m : ℕ} {idx : Fin m → ι} (S : Family x idx)
      (e : PadicAlgEquiv p) {tc : ℂ} (ht : IsAlgebraic ℚ tc)
      (κ : Type) [Fintype κ] :
    ∀ᶠ n in atTop,
      ∀ (sel : κ → ι) (M : ℕ), M.Coprime p →
        (M : ℝ) ≤ (S.k n : ℝ) ^ (S.ξ / (4 * (Fintype.card ι + Fintype.card κ + 2 : ℝ))) →
        ∀ (r : κ → ℂ_[p]), (∀ j, r j ^ M = S.w n (sel j)) → (∀ j, ‖r j - 1‖ < 1) →
          ∀ (ζ : ℂ_[p]), ζ ^ M = 1 →
            ∃ μ : Law p, good μ ∧
              (∀ i, μ.h (e.symm (S.w n i)) ≤ 1 + (m + 1 + (S.R + 1)) * S.H n) ∧
              ∀ (α : κ → ℕ),
                (∃ g : ℂ_[p] ≃ₐ[ℚ] ℂ_[p], g (e tc) = e tc ∧
                  (∀ i, g (S.w n i) = S.w n i) ∧ (∀ j, g (r j) = r j * g ζ ^ α j)) →
                (S.k n : ℝ) ^ (S.ξ / 2 - 1) ≤ μ.mass
                  {σ | σ tc = e tc ∧
                    (∀ i, dist (σ (e.symm (S.w n i))) (x i) ≤
                      Real.exp (- ((S.k n : ℝ) ^ (1 + 2 * S.ξ)))) ∧
                    ∀ j, ‖σ (e.symm (r j)) / σ (e.symm ζ) ^ α j - 1‖ < 1}

end OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula

end
end
end
