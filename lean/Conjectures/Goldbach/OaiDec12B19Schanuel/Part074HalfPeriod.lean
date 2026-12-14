import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.QExpansion
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part003Domain
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part012MCurveDisks
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part016MCurveLevel
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part019Siegel
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part069Blocks

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LambertData
section

/-!
# Lambert sums for uniformization: interface

We use the recurrence and analyticity, which determine all finite jets.
For instance R(q,u) represents

  ∑ qⁿ / (1−uqⁿ)²,   n≥0.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- Domain of use. -/
def LambertDomain (q u : ℂ) : Prop :=
  ‖q‖ < 1 ∧ ∀ n : ℕ, u * q^n ≠ 1

structure LambertData where
  R : ℂ → ℂ → ℂ
  S : ℂ → ℂ → ℂ
  analytic_R {q u} : LambertDomain q u → AnalyticAt ℂ (Function.uncurry R) (q,u)
  analytic_S {q u} : LambertDomain q u → AnalyticAt ℂ (Function.uncurry S) (q,u)
  recur_R {q u} : LambertDomain q u → R q u = 1 / (1-u)^2 + q * R q (u*q)
  recur_S {q u} : LambertDomain q u → S q u = (1+u) / (1-u)^3 + q * S q (u*q)

def LambertData.X (L : LambertData) (q u v : ℂ) : ℂ :=
  1/12 + u * L.R q u + v * L.R q v - 2 * q * L.R q q

def LambertData.Y (L : LambertData) (q u v : ℂ) : ℂ :=
  u * L.S q u - v * L.S q v

variable {q u : ℂ}

lemma LambertDomain.next (h : LambertDomain q u) : LambertDomain q (u*q) := by
  refine ⟨h.1, fun n => ?_⟩
  rw [mul_assoc, ← pow_succ']
  exact h.2 _

lemma lambertDomain_ball (hq : ‖q‖ < 1) (hu : ‖u‖ < 1) : LambertDomain q u := by
  refine ⟨hq, fun n e => ?_⟩
  have : ‖u * q^n‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt hu
  simp [e] at this

lemma lambertDomain_unit (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1) (hu' : u ≠ 1) :
    LambertDomain q u := by
  refine ⟨hq, ?_⟩
  rintro (_ | n)
  · simpa
  rw [pow_succ', ← mul_assoc]
  exact (lambertDomain_ball hq (by rw [norm_mul]
                                   exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans_lt hq)).2 n

lemma lambertDomain_zero (hu : u ≠ 1) : LambertDomain 0 u := by
  refine ⟨by simp, ?_⟩
  rintro (_ | n) <;> simp [hu]

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveArithmeticSpec
section

section

open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

/-- Forms of weights two and three on nonidentity roots of unity T at Γ₁ level N.

The slash operation by Γ₀ is given by the lower-right entry acting on T.
Scaling by (1−T)^k yields q-expansion coefficients integral polynomial in T,
for polynomials (depending on k,N) whose values at T=1 are controlled.

We don't specify the form at other T. -/
class TorsionPad : Prop where
  forms (N : ℕ) [NeZero N] (k : ℕ) (hk : k = 2 ∨ k = 3) :
    ∃ (f : ℂ → ModularForm (Gamma1 N) k) (P : ℕ → Polynomial ℤ),
      (∀ n : ℕ, (P n).eval 1 = if n = 0 then (if k = 2 then 12 else 24) else 0) ∧
      ∀ (T : ℂ), T ^ N = 1 → T ≠ 1 →
        (∀ γ : SL(2, ℤ), γ ∈ Gamma0 N →
          (f T : ℍ → ℂ) ∣[(k : ℤ)] γ = (f (T ^ γ.1 1 1) : ℍ → ℂ)) ∧
        (∀ n, Polynomial.aeval T (P n) = (1 - T) ^ k * (qExpansion 1 (f T)).coeff n)

/-- Every complex modular form of full congruence level has coefficients
in a finitely generated ℤ-module. -/
class WeakArithmetic : Prop where
  bounded {N : ℕ} [NeZero N] {k : ℤ} (f : ModularForm (Gamma N) k) :
    ∃ L : Submodule ℤ ℂ, L.FG ∧ ∀ n, (qExpansion N f).coeff n ∈ L

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.BoundedDen
section

/-! # Bounded denominators of modular forms (interface) -/

open UpperHalfPlane ModularForm CongruenceSubgroup

section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- A modular form on Γ₁ with algebraic q-expansion has bounded denominators. -/
class BoundedDen : Prop where
  bounded {N : ℕ} [NeZero N] {k : ℤ} (f : ModularForm (Gamma1 N) k)
      (halg : ∀ n, (qExpansion 1 f).coeff n ∈ qbar) :
    ∃ D : ℕ, 0 < D ∧ ∀ n, IsIntegral ℤ ((D : ℂ) * (qExpansion 1 f).coeff n)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveTaylor
section

/-!
# Integral Taylor series in families

Taylor coefficients in a subring, e.g. polynomial in a parameter.
We use an elementary fixed-point argument for Lambert sums
of the kind R(q,u) = 1/(1−u)^2 + q R(q,qu).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open Filter Topology

variable {ι : Type*}

/-- A family of germs at zero with Taylor coefficients in T.
E.g. T may impose polynomial dependence on a parameter. -/
structure TaylorOver (T : Subring (ι → ℂ)) (f : ι → ℂ → ℂ) : Prop where
  analytic (i : ι) : AnalyticAt ℂ (f i) 0
  mem (n : ℕ) : (fun i => (taylorSeries 0 (f i)).coeff n) ∈ T

variable {T : Subring (ι → ℂ)} {f g : ι → ℂ → ℂ}

namespace TaylorOver

lemma congr (hf : TaylorOver T f) (e : ∀ i, f i =ᶠ[𝓝 0] g i) : TaylorOver T g where
  analytic i := (hf.analytic i).congr (e i)
  mem n := by simp_rw [← taylorSeries_congr (e _)]; exact hf.mem n

lemma C {c : ι → ℂ} (hc : c ∈ T) : TaylorOver T (fun i _ => c i) where
  analytic _ := analyticAt_const
  mem n := by
    simp only [taylorSeries_const, PowerSeries.coeff_C]
    split
    · exact hc
    · exact T.zero_mem

lemma one : TaylorOver T 1 := C T.one_mem

lemma zero : TaylorOver T 0 := C T.zero_mem

lemma nat (n : ℕ) : TaylorOver T (fun _ _ => n) :=
  C (show (fun _ => (n : ℂ)) ∈ T from natCast_mem T n)

lemma X : TaylorOver T (fun _ z => z) where
  analytic _ := analyticAt_id
  mem n := by
    rw [show (fun z : ℂ => z) = id from rfl, taylorSeries_id, map_zero, add_zero, PowerSeries.coeff_X]
    split
    · exact T.one_mem
    · exact T.zero_mem

lemma add (hf : TaylorOver T f) (hg : TaylorOver T g) : TaylorOver T (f + g) where
  analytic i := (hf.analytic i).add (hg.analytic i)
  mem n := by
    simp_rw [Pi.add_apply, taylorSeries_add (hf.analytic _) (hg.analytic _), map_add]
    exact T.add_mem (hf.mem n) (hg.mem n)

lemma sub (hf : TaylorOver T f) (hg : TaylorOver T g) : TaylorOver T (f - g) where
  analytic i := (hf.analytic i).sub (hg.analytic i)
  mem n := by
    simp_rw [Pi.sub_apply, taylorSeries_sub (hf.analytic _) (hg.analytic _), map_sub]
    exact T.sub_mem (hf.mem n) (hg.mem n)

private lemma mul_coeff (hf : TaylorOver T f) (hg : ∀ i, AnalyticAt ℂ (g i) 0)
    (n : ℕ) (hm : ∀ m, m ≤ n → ((∀ i, f i 0 = 0) → m < n) →
      (fun i => (taylorSeries 0 (g i)).coeff m) ∈ T) :
    (fun i => (taylorSeries 0 (f i * g i)).coeff n) ∈ T := by
  simp_rw [taylorSeries_mul (hf.analytic _) (hg _), PowerSeries.coeff_mul]
  let A (p : ℕ × ℕ) (i : ι) := (taylorSeries 0 (f i)).coeff p.1 * (taylorSeries 0 (g i)).coeff p.2
  suffices ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, A p ∈ T by
    convert! this using 1
    ext i; rw [Finset.sum_apply]
  apply T.sum_mem
  rintro ⟨a,b⟩ hab
  obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  by_cases h : a = 0 ∧ ∀ i, f i 0 = 0
  · convert! T.zero_mem
    ext
    simp [A, h.1, coeff_taylorSeries, h.2]
  · exact T.mul_mem (hf.mem a) (hm b (by omega) (fun hz => by
      have : a ≠ 0 := fun e => h ⟨e, hz⟩
      omega))

lemma mul (hf : TaylorOver T f) (hg : TaylorOver T g) : TaylorOver T (f * g) where
  analytic i := (hf.analytic i).mul (hg.analytic i)
  mem n := hf.mul_coeff hg.analytic n fun m _ _ => hg.mem m

lemma pow (hf : TaylorOver T f) (n : ℕ) : TaylorOver T (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ _ ih => rw [pow_succ]; exact ih.mul hf

lemma recursive (P : (ι → ℂ → ℂ) → Prop)
    (an : ∀ f, P f → ∀ i, AnalyticAt ℂ (f i) 0)
    (eq : ∀ f, P f → ∃ a q g,
      TaylorOver T a ∧ TaylorOver T q ∧ (∀ i, q i 0 = 0) ∧ P g ∧
      ∀ i, f i =ᶠ[𝓝 0] a i + q i * g i)
    (hf : P f) : TaylorOver T f where
  analytic := an f hf
  mem n := by
    induction n using Nat.strong_induction_on generalizing f with
    | ind n ih =>
      obtain ⟨a, q, g, ha, hq, hz, hg, e⟩ := eq f hf
      simp_rw [taylorSeries_congr (e _),
        taylorSeries_add (ha.analytic _) ((hq.analytic _).mul (an g hg _)), map_add]
      exact T.add_mem (ha.mem n) <| hq.mul_coeff (an g hg) n fun m _ h => ih m (h hz) hg

lemma inv_one (hf : TaylorOver T f) (h : ∀ i, f i 0 = 1) : TaylorOver T f⁻¹ := by
  have hn (i) : f i 0 ≠ 0 := by simp [h]
  refine recursive (fun g => g = f⁻¹) ?_ ?_ rfl
  · rintro _ rfl i
    exact (hf.analytic i).inv (hn i)
  · rintro _ rfl
    refine ⟨_, _, _, one, one.sub hf, fun i => by simp [h], rfl, fun i => ?_⟩
    filter_upwards [(hf.analytic i).continuousAt.eventually_ne (hn i)] with z hz
    simp [sub_mul, hz]

lemma div_one (hf : TaylorOver T f) (hg : TaylorOver T g) (h : ∀ i, g i 0 = 1) :
    TaylorOver T (f / g) := by
  rw [div_eq_mul_inv]
  exact hf.mul (hg.inv_one h)

/-! ## Lambert sums -/

variable {q u v : ι → ℂ → ℂ}

lemma small (hf : TaylorOver T f) (h : ∀ i, f i 0 = 0) (i) :
    ∀ᶠ z in 𝓝 0, ‖f i z‖ < 1 :=
  (hf.analytic i).continuousAt.norm.eventually (gt_mem_nhds (by simp [h]))

private lemma lambert
    (F : ℂ → ℂ → ℂ) (A : ℂ → ℂ)
    (an : AnalyticAt ℂ (Function.uncurry F) (0,0))
    (recurrence : ∀ q u, LambertDomain q u → F q u = A u + q * F q (u*q))
    (int : ∀ u, TaylorOver T u → (∀ i, u i 0 = 0) → TaylorOver T (fun i z => A (u i z)))
    (hq : TaylorOver T q) (hu : TaylorOver T u) (q₀ : ∀ i, q i 0 = 0) (u₀ : ∀ i, u i 0 = 0) :
    TaylorOver T (fun i z => F (q i z) (u i z)) := by
  refine recursive (fun f => ∃ u, TaylorOver T u ∧ (∀ i, u i 0 = 0) ∧
    f = fun i z => F (q i z) (u i z)) ?_ ?_ ⟨_, hu, u₀, rfl⟩
  · rintro _ ⟨v, hv, v₀, rfl⟩ i
    have hp := (hq.analytic i).prod (hv.analytic i)
    exact AnalyticAt.comp (g := Function.uncurry F) (by simpa [q₀, v₀]) hp
  · rintro _ ⟨v, hv, v₀, rfl⟩
    refine ⟨_, _, _, int v hv v₀, hq, q₀, ⟨_, hv.mul hq, fun i => by simp [v₀], rfl⟩, fun i => ?_⟩
    filter_upwards [hq.small q₀ i, hv.small v₀ i] with z h h'
    exact recurrence _ _ (lambertDomain_ball h h')

lemma R (L : LambertData) (hq : TaylorOver T q) (hu : TaylorOver T u)
    (q₀ : ∀ i, q i 0 = 0) (u₀ : ∀ i, u i 0 = 0) :
    TaylorOver T (fun i z => L.R (q i z) (u i z)) := by
  refine lambert _ (fun u => 1 / (1-u)^2)
    (L.analytic_R (lambertDomain_zero zero_ne_one)) (fun _ _ => L.recur_R) ?_ hq hu q₀ u₀
  intro v hv v₀
  exact one.div_one ((one.sub hv).pow 2) (fun i => by simp [v₀])

lemma S (L : LambertData) (hq : TaylorOver T q) (hu : TaylorOver T u)
    (q₀ : ∀ i, q i 0 = 0) (u₀ : ∀ i, u i 0 = 0) :
    TaylorOver T (fun i z => L.S (q i z) (u i z)) := by
  refine lambert _ (fun u => (1+u) / (1-u)^3)
    (L.analytic_S (lambertDomain_zero zero_ne_one)) (fun _ _ => L.recur_S) ?_ hq hu q₀ u₀
  intro v hv v₀
  exact (one.add hv).div_one ((one.sub hv).pow 3) (fun i => by simp [v₀])

end TaylorOver

/-! ## Padding the coordinates -/

def coord (k : ℕ) (x y : ℂ) : ℂ := if k = 2 then x else y

variable (L : LambertData)

def regularized (k : ℕ) (q u v : ℂ) : ℂ :=
  if k = 2 then
    12 * u + (1-u)^2 *
      (1 + 12 * ((u*q) * L.R q (u*q) + v * L.R q v - 2 * q * L.R q q))
  else
    12 * u * (1+u) + (1-u)^3 * (12 * ((u*q) * L.S q (u*q) - v * L.S q v))

lemma regularized_eq {k} (hk : k = 2 ∨ k = 3) {q u v} (h : LambertDomain q u) :
    regularized L k q u v = (1-u)^k * 12 * coord k (L.X q u v) (L.Y q u v) := by
  have hn : 1-u ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using h.2 0))
  rcases hk with rfl | rfl
  · simp only [regularized, ↓reduceIte, coord, LambertData.X]
    rw [L.recur_R h]
    field_simp
    ring
  · simp only [regularized, show (3:ℕ) ≠ 2 by decide, ↓reduceIte, coord, LambertData.Y]
    rw [L.recur_S h]
    field_simp
    ring

namespace TaylorOver

lemma regularized_integral (k : ℕ) {q u v : ι → ℂ → ℂ}
    (hq : TaylorOver T q) (hu : TaylorOver T u) (hv : TaylorOver T v)
    (q₀ : ∀ i, q i 0 = 0) (v₀ : ∀ i, v i 0 = 0) :
    TaylorOver T (fun i z => regularized L k (q i z) (u i z) (v i z)) := by
  have h12 : TaylorOver T (fun _ _ => 12) := by simpa using nat (T := T) 12
  have h2 : TaylorOver T (fun _ _ => 2) := by simpa using nat (T := T) 2
  have h := hu.mul hq
  have h₀ : ∀ i, (u*q : ι → ℂ → ℂ) i 0 = 0 := fun i => by simp [q₀]
  unfold regularized
  by_cases hk : k = 2
  · simp only [ite_eq_left hk]
    exact (h12.mul hu).add (((one.sub hu).pow 2).mul <| one.add <| h12.mul <|
      ((h.mul (R L hq h q₀ h₀)).add (hv.mul (R L hq hv q₀ v₀))).sub <|
      (h2.mul hq).mul (R L hq hq q₀ q₀))
  · simp only [ite_eq_right hk]
    exact ((h12.mul hu).mul (one.add hu)).add (((one.sub hu).pow 3).mul <| h12.mul <|
      (h.mul (S L hq h q₀ h₀)).sub (hv.mul (S L hq hv q₀ v₀)))

end TaylorOver

/-- Padded disk function. Use q=t^N, u=A*t^m, v=A^(N-1)*t^(N-m).
We ultimately specialize at A^N=1 with (A,m)≠(1,0), so uv=q and
(u,v) gives the exponential arguments for a torsion point. At these A
this is the corresponding Lambert series coordinate scaled by
`padFactor`. -/
def padDisk (N k m : ℕ) (A t : ℂ) : ℂ :=
  regularized L k (t^N) (A*t^m) (A^(N-1)*t^(N-m)) /
    (if m = 0 then 1 else (1-A*t^m)^k)

def padFactor (k m : ℕ) (A : ℂ) : ℂ :=
  (if m = 0 then (1-A)^k else 1) * 12

lemma padDisk_eq {N k m} (hk : k = 2 ∨ k = 3) (A t : ℂ) :
    let q := t^N
    let u := A*t^m
    let v := A^(N-1)*t^(N-m)
    LambertDomain q u →
    padDisk L N k m A t = padFactor k m A * coord k (L.X q u v) (L.Y q u v) := by
  dsimp
  intro hu
  rw [padDisk, regularized_eq L hk hu, padFactor]
  split
  · rename_i e; simp [e]
  · rw [one_mul, mul_assoc, mul_div_cancel_left₀]
    exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm (by simpa using hu.2 0)))

/-- Ring hom sending an integer polynomial to its evaluation function on ℂ. -/
def polyEval : Polynomial ℤ →+* (ℂ → ℂ) :=
  RingHom.pi fun z => (Polynomial.aeval z).toRingHom

lemma pad_integral {N m : ℕ} (hm : m < N) (k : ℕ) :
    TaylorOver polyEval.range (padDisk L N k m) := by
  have ha : TaylorOver polyEval.range (fun A _ => A) :=
    TaylorOver.C ⟨Polynomial.X, funext fun _ => Polynomial.aeval_X _⟩
  have hu := ha.mul (TaylorOver.X.pow m)
  have hv := (ha.pow (N-1)).mul (TaylorOver.X.pow (N-m))
  have hr := TaylorOver.regularized_integral L k (TaylorOver.X.pow N) hu hv
    (fun _ => zero_pow (by omega)) (fun i => by simp [zero_pow, show N - m ≠ 0 by omega])
  unfold padDisk
  by_cases e : m = 0
  · simp only [ite_eq_left e, div_one]
    exact hr
  · simp only [ite_eq_right e]
    exact hr.div_one ((TaylorOver.one.sub hu).pow k) (fun i => by simp [e])

lemma pad_poly {N m : ℕ} (hm : m < N) (k n : ℕ) :
    ∃ p : Polynomial ℤ, ∀ A, Polynomial.aeval A p =
      (taylorSeries 0 (padDisk L N k m A)).coeff n := by
  obtain ⟨p, hp⟩ := (pad_integral L hm k).mem n
  exact ⟨p, fun A => congrFun hp A⟩

lemma pad_one (N k n : ℕ) :
    (taylorSeries 0 (padDisk L N k 0 1)).coeff n =
      if n = 0 then if k = 2 then 12 else 24 else 0 := by
  have : padDisk L N k 0 1 = (fun _ => if k = 2 then 12 else 24) := by
    funext t
    norm_num [padDisk, regularized]
  rw [this, taylorSeries_const, PowerSeries.coeff_C]

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted
section

section
noncomputable section

open UpperHalfPlane CongruenceSubgroup PeriodPair
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

def weierX (τ : ℍ) (t : ℂ) : ℂ := (stdPair τ).weierstrassP t / (tatePeriod) ^ 2

def weierY (τ : ℍ) (t : ℂ) : ℂ := (stdPair τ).derivWeierstrassP t / (tatePeriod) ^ 3

/-- Multiplication in the upper half-plane (for positive M). -/
def times (M : ℕ) (τ : ℍ) : ℍ := ofComplex (M * (τ : ℂ))

lemma coe_times {M : ℕ} (hM : 0 < M) (τ : ℍ) :
    (times M τ : ℂ) = M * (τ : ℂ) := by
  rw [times, ofComplex_apply_of_im_pos]
  simpa using mul_pos (Nat.cast_pos.mpr hM) τ.im_pos

/-- Analytic input. -/
class Weighted : Prop where
  analytic_X {τ : ℍ} {t : ℂ} (ht : t ∉ lat τ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => weierX (ofComplex p.1) p.2) ((τ : ℂ), t)
  analytic_Y {τ : ℍ} {t : ℂ} (ht : t ∉ lat τ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => weierY (ofComplex p.1) p.2) ((τ : ℂ), t)
  lambert : ∃ L : LambertData,
    ∀ (τ : ℍ) (t q u v : ℂ),
      Complex.exp ((tatePeriod) * (τ : ℂ)) = q → Complex.exp ((tatePeriod) * t) = u → u * v = q →
      LambertDomain q u → LambertDomain q v →
      t ∉ lat τ ∧ weierX τ t = L.X q u v ∧ weierY τ t = L.Y q u v

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.WeightedProof
section

/-! # Weights and Lambert sums: assemble the analytic results -/

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open Poch

private lemma step {f : ℂ → ℂ} {a q : ℂ} (h : AnalyticAt ℂ f (a*q)) :
    HasDerivAt (fun x => f (x*q)) (q * deriv f (a*q)) a := by
  rw [mul_comm]
  exact h.differentiableAt.hasDerivAt.comp (h := fun x => x*q) a
    (by simpa using (hasDerivAt_id' a).mul_const q)

private def lambertSums : LambertData where
  R q := deriv (H q)
  S q := deriv (R q)
  analytic_R h := (H_joint h.1 (P_ne h.1 h.2)).deriv
  analytic_S h := (R_joint h.1 (P_ne h.1 h.2)).deriv
  recur_R {q a} h := by
    have ha := P_ne h.1 h.2
    obtain ⟨hna,hn⟩ := ne_next h.1 ha
    have d := (((hasDerivAt_id' a).div ((hasDerivAt_id' a).const_sub 1) hna).add
      (step (H_joint h.1 hn).slice))
    have e : H q =ᶠ[𝓝 a] fun t => t / (1-t) + H q (t*q) :=
      ((P_joint h.1 a).slice.continuousAt.eventually_ne ha).mono (fun _ => H_rec h.1)
    rw [(d.congr_of_eventuallyEq e).deriv]
    ring
  recur_S {q a} h := by
    have ha := P_ne h.1 h.2
    obtain ⟨hna,hn⟩ := ne_next h.1 ha
    have d := (((hasDerivAt_id' a).div (((hasDerivAt_id' a).const_sub 1).pow 2)
      (pow_ne_zero _ hna)).add (step (R_joint h.1 hn).slice))
    have e : R q =ᶠ[𝓝 a] fun t => r t + R q (t*q) :=
      ((P_joint h.1 a).slice.continuousAt.eventually_ne ha).mono (fun _ => R_rec h.1)
    rw [(d.congr_of_eventuallyEq e).deriv]
    norm_num
    field_simp
    ring

theorem Weighted.assemblyStep : Weighted where
  analytic_X ht := (X_joint ht).ana.div analyticAt_const (pow_ne_zero _ tatePeriod_ne_zero)
  analytic_Y ht := (Y_joint ht).ana.div analyticAt_const (pow_ne_zero _ tatePeriod_ne_zero)
  lambert := by
    refine ⟨lambertSums, ?_⟩
    intro τ t q u v eq eu ev hu hv
    change ex τ = q at eq
    change ex t = u at eu
    subst eq eu
    obtain rfl : v = ex (τ-t) := by rw [ex_sub, eq_div_iff (ex_ne t), mul_comm]; exact ev
    have ht : t ∉ lat τ := by
      apply (theta_zero_iff _ _).not.mp
      exact div_ne_zero (mul_ne_zero
        (mul_ne_zero (ex_ne _) (P_ne hu.1 hu.2)) (P_ne hv.1 hv.2)) (theta_den τ)
    refine ⟨ht, ?_, ?_⟩
    · rw [weierX, X_formula ht, eta_diag]
      dsimp [R, LambertData.X, lambertSums]
      field_simp
      ring
    · rw [weierY, Y_formula ht, mul_div_cancel_left₀ _ (pow_ne_zero _ tatePeriod_ne_zero)]
      rfl

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveTorsion
section

/-!
# The torsion modular forms of weights two and three

* Define T[k,v] for nonzero rows v mod N, k=2 or 3: evaluate
  the normalized coordinates X or Y at the corresponding torsion point.
  These transform under slash action as v does under right multiplication,
  and separate elements of SL₂ mod N. Consequently generate along with
  the level-one weak forms.
* We prove a coefficient theorem for T[k,v] with dependence on v₁ made
  explicit via the standard additive character, using the padded Lambert
  expansions.
* As consequences we have the padding theorem for Γ₁(N), and weak
  arithmetic (bounded denominators).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups OAI.NumberTheory.Transcendence.MixedTate.Modular
open scoped Matrix Manifold

variable {N k : ℕ}

/-- A row mod N. -/
abbrev Row (N : ℕ) := Fin 2 → ZMod N

variable {v w : Row N}

def arg (v : Row N) (z : ℍ) : ℂ := ((v 0).val * (z : ℂ) + (v 1).val) / N

/-- Coordinate modular form. -/
def torsion (k : ℕ) (v : Row N) (z : ℍ) : ℂ :=
  coord k (weierX z (arg v z)) (weierY z (arg v z))

lemma row_ext (h : v 0 = w 0) (h' : v 1 = w 1) : v = w := by
  funext i; fin_cases i <;> assumption

lemma deck_ne (hv : v ≠ 0) (α : Deck N) : v ᵥ* α.val ≠ 0 := by
  intro h
  apply hv
  rw [← Matrix.vecMul_one v]
  have e : α.val * α⁻¹.val = 1 :=
    congrArg (fun α : Deck N => α.val) (mul_inv_cancel α)
  rw [← e, ← Matrix.vecMul_vecMul, h, Matrix.zero_vecMul]

variable [NeZero N]

private lemma in_lat (z : ℍ) (a b : ℤ) :
    (a * (z : ℂ) + b) / N ∈ lat z ↔ (a : ZMod N) = 0 ∧ (b : ZMod N) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using tors_mem z a b N (by exact_mod_cast NeZero.ne N)

lemma arg_not_mem (hv : v ≠ 0) (z : ℍ) : arg v z ∉ lat z := by
  have h := in_lat (N := N) z (v 0).val (v 1).val
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rw [arg, h]
  exact fun ⟨a,b⟩ => hv (row_ext a b)

lemma diff_arg (z : ℍ) (a b : ℤ) :
    (a * (z : ℂ) + b) / N - arg w z ∈ lat z ↔ (a : ZMod N) = w 0 ∧ (b : ZMod N) = w 1 := by
  have h := in_lat (N := N) z (a - (w 0).val) (b - (w 1).val)
  push_cast at h
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero, sub_eq_zero] at h
  rw [arg, ← h, ← sub_div, add_sub_add_comm, ← sub_mul]

lemma arg_sub (z : ℍ) : arg v z - arg w z ∈ lat z ↔ v = w := by
  have h := diff_arg (w := w) z (v 0).val (v 1).val
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  exact h.trans ⟨fun ⟨a,b⟩ => row_ext a b, fun e => by simp [e]⟩

lemma arg_add (z : ℍ) : arg v z + arg w z ∈ lat z ↔ v + w = 0 := by
  have h := in_lat (N := N) z ((v 0).val + (w 0).val) ((v 1).val + (w 1).val)
  simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rw [arg, arg, ← add_div, add_add_add_comm, ← add_mul, h]
  exact ⟨fun ⟨a,b⟩ => row_ext a b, fun e => ⟨congrFun e 0, congrFun e 1⟩⟩

lemma torsionX_eq (hv : v ≠ 0) (hw : w ≠ 0) (z : ℍ) :
    torsion 2 v z = torsion 2 w z ↔ v = w ∨ v + w = 0 := by
  change _ / tatePeriod ^ 2 = _ / tatePeriod ^ 2 ↔ _
  rw [div_left_inj' (pow_ne_zero _ tatePeriod_ne_zero),
    X_eq_iff (arg_not_mem hv z) (arg_not_mem hw z), arg_sub, arg_add]

lemma torsionY_zero (z : ℍ) : torsion 3 v z = 0 ↔ v + v = 0 := by
  change _ / tatePeriod ^ 3 = 0 ↔ _
  rw [div_eq_iff (pow_ne_zero _ tatePeriod_ne_zero), zero_mul, Y_zero, two_mul, arg_add]

lemma torsion_ext (hv : v ≠ 0) (hw : w ≠ 0) {z : ℍ}
    (hx : torsion 2 v z = torsion 2 w z) (hy : torsion 3 v z = torsion 3 w z) :
    v = w :=
  (arg_sub _).mp (cubic_inj (arg_not_mem hv z) (arg_not_mem hw z)
    ((div_left_inj' (pow_ne_zero 2 tatePeriod_ne_zero)).mp hx)
    ((div_left_inj' (pow_ne_zero 3 tatePeriod_ne_zero)).mp hy))

lemma denom_arg (γ : SL(2, ℤ)) (z : ℍ) :
    denom γ z * arg v (γ • z) - arg (v ᵥ* (red N γ).val) z ∈ lat z := by
  have h := denom_linv γ z (fun i => (v i).val)
  simp only [Int.cast_natCast] at h
  rw [arg, ← mul_div_assoc, h, diff_arg]
  suffices ∀ i, (((((fun j => ((v j).val : ℤ)) ᵥ* γ.val) i) : ℤ) : ZMod N) =
      (v ᵥ* (red N γ).val) i from ⟨this _, this _⟩
  intro i
  simp only [Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_zmod_val, red_apply]

lemma slash_torsion (hk : k = 2 ∨ k = 3) (v : Row N) (γ : SL(2, ℤ)) :
    torsion k v ∣[(k : ℤ)] γ = torsion k (v ᵥ* (red N γ).val) := by
  funext z
  rw [SL_slash_apply, zpow_neg, zpow_natCast]
  rcases hk with rfl | rfl
  · simp only [torsion, coord, ite_true, weierX]
    rw [← X_eq (denom_arg (v := v) γ z), (std_scale γ z).X]
    ring
  · simp only [torsion, coord, show (3:ℕ) ≠ 2 by decide, ite_false, weierY]
    rw [← Y_eq (denom_arg (v := v) γ z), (std_scale γ z).Y]
    ring

lemma fixed_torsion (hk : k = 2 ∨ k = 3) (v : Row N) : InvAt k Γ(N) (torsion k v) := by
  intro γ hγ
  rw [slash_torsion hk, show red N γ = 1 from hγ, Matrix.SpecialLinearGroup.coe_one,
    Matrix.vecMul_one]

lemma act_torsion (hk : k = 2 ∨ k = 3) (v : Row N) (α : Deck N) :
    act k α (torsion k v) = torsion k (v ᵥ* α.val) := by
  rw [act, slash_torsion hk, red_rep]

lemma holo_torsion [Weighted] (k : ℕ) (hv : v ≠ 0) : MDiff (torsion k v) := by
  intro z
  have ha : AnalyticAt ℂ (fun x => (ofComplex x : ℂ)) (z : ℂ) :=
    analyticAt_id.congr (eventuallyEq_coe_comp_ofComplex z.im_pos).symm
  have hu : AnalyticAt ℂ (arg v ∘ ofComplex) (z : ℂ) :=
    ((analyticAt_const.mul ha).add analyticAt_const).div_const
  have hpair := analyticAt_id.prod hu
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  have hn : arg v (ofComplex z) ∉ lat z := by
    rw [ofComplex_apply]
    exact arg_not_mem hv z
  unfold torsion coord
  by_cases hk : k = 2
  · simp only [ite_eq_left hk]
    exact ((Weighted.analytic_X hn).comp (f := fun x => (x, arg v (ofComplex x))) hpair).differentiableAt
  · simp only [ite_eq_right hk]
    exact ((Weighted.analytic_Y hn).comp (f := fun x => (x, arg v (ofComplex x))) hpair).differentiableAt

/-! ## Lambert formulas -/

open ZMod (stdAddChar)

lemma char_primitive (N : ℕ) [NeZero N] :
    IsPrimitiveRoot (stdAddChar (1 : ZMod N)) N := by
  rw [← Int.cast_one, ZMod.stdAddChar_coe, Int.cast_one, mul_one]
  exact Complex.isPrimitiveRoot_exp _ (NeZero.ne N)

lemma char_surj {A : ℂ} (hA : A ^ N = 1) : ∃ b : ZMod N, stdAddChar b = A := by
  obtain ⟨i, _, rfl⟩ := (char_primitive N).eq_pow_of_pow_eq_one hA
  exact ⟨_, AddChar.map_nsmul_eq_pow ..⟩

lemma char_pow (b : ZMod N) : stdAddChar b ^ N = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]

lemma char_ne_one (hv : v ≠ 0) (hm : (v 0).val = 0) : stdAddChar (v 1) ≠ 1 := by
  intro e
  apply hv
  exact row_ext ((ZMod.val_eq_zero _).mp hm)
    (ZMod.injective_stdAddChar (e.trans (AddChar.map_zero_eq_one _).symm))

lemma padFactor_ne (k : ℕ) (hv : v ≠ 0) :
    padFactor k (v 0).val (stdAddChar (v 1)) ≠ 0 := by
  unfold padFactor
  apply mul_ne_zero _ (by norm_num)
  split
  · rename_i hm; exact pow_ne_zero _ (sub_ne_zero.mpr (char_ne_one hv hm).symm)
  · exact one_ne_zero

lemma ex_arg (v : Row N) (z : ℍ) :
    ex (arg v z) = stdAddChar (v 1) * q N z ^ (v 0).val := by
  have h₁ : ex ((v 1).val / (N:ℂ)) = stdAddChar (v 1) := by
    have h := ZMod.stdAddChar_coe (N := N) (v 1).val
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at h
    rw [ex, h, ← mul_div_assoc]
    rfl
  have h₂ : ex ((z:ℂ) / N) = q N z := by simpa [q] using ex_q N z
  rw [arg, add_div, ex_add, h₁, mul_div_assoc, ex_nat, h₂, mul_comm]

def LambertFormula (N : ℕ) [NeZero N] (L : LambertData) : Prop :=
  ∀ v : Row N, v ≠ 0 → ∀ z : ℍ,
    let m := (v 0).val
    let A := stdAddChar (v 1)
    let t := q N z
    let u := A * t^m
    let u' := A^(N-1) * t^(N-m)
    LambertDomain (t^N) u ∧ ∀ k,
      torsion k v z = coord k (L.X (t^N) u u') (L.Y (t^N) u u')

lemma lambert_formula (N : ℕ) [NeZero N] [Weighted] : ∃ L, LambertFormula N L := by
  obtain ⟨L, h⟩ := Weighted.lambert
  refine ⟨L, ?_⟩
  intro v hv z m A t u u'
  have hA : ‖A‖ = 1 := by simp [A, ZMod.stdAddChar_apply]
  have ht : ‖t‖ < 1 := (q_mem _ z).2
  have he : ex z = t^N := by
    rw [q_pow]
    simpa [q] using ex_q (↑(1:ℕ)) z
  have ht' : ‖t^N‖ < 1 := he ▸ ex_lt z
  have hm : m < N := ZMod.val_lt _
  have hu : LambertDomain (t^N) u := by
    unfold u
    by_cases hm₀ : m = 0
    · rw [hm₀, pow_zero, mul_one]
      exact lambertDomain_unit ht' hA.le (char_ne_one hv hm₀)
    · apply lambertDomain_ball ht'
      rw [norm_mul, hA, one_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) ht hm₀
  have hu' : LambertDomain (t^N) u' := by
    apply lambertDomain_ball ht'
    unfold u'
    rw [norm_mul, norm_pow, hA, one_pow, one_mul, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ht (by omega)
  have e : u * u' = t^N := by
    unfold u u'
    rw [mul_mul_mul_comm, ← pow_add, ← pow_succ', show N-1+1=N by omega,
      show m + (N-m)=N by omega, char_pow, one_mul]
  refine ⟨hu, fun k => ?_⟩
  obtain ⟨-, hx, hy⟩ := h z _ _ _ _ he (ex_arg v z) e hu hu'
  rw [torsion, hx, hy]

open Filter Topology

lemma LambertFormula.pad {L : LambertData} (h : LambertFormula N L)
    (hk : k = 2 ∨ k = 3) (hv : v ≠ 0) (z : ℍ) :
    padDisk L N k (v 0).val (stdAddChar (v 1)) (q N z) =
      padFactor k (v 0).val (stdAddChar (v 1)) * torsion k v z := by
  obtain ⟨hu, e⟩ := h v hv z
  rw [padDisk_eq L hk _ _ hu, e]

lemma bounded_torsion [Weighted] (hk : k = 2 ∨ k = 3) (hv : v ≠ 0) :
    Bounded k (torsion k v) := by
  obtain ⟨L, h⟩ := lambert_formula N
  intro γ
  rw [slash_torsion hk]
  have hn := deck_ne hv (red N γ)
  generalize v ᵥ* (red N γ).val = w at hn ⊢
  have ht := ((pad_integral L (ZMod.val_lt (w 0)) k).analytic (stdAddChar (w 1))).continuousAt
  have hu := (ht.tendsto.comp (tendsto_q_zero N)).const_mul
    (padFactor k (w 0).val (stdAddChar (w 1)))⁻¹
  exact (hu.congr (f₂ := torsion k w) (fun z => by
    rw [Function.comp_apply, h.pad hk hn, inv_mul_cancel_left₀ (padFactor_ne k hn)])).isBigO_one ℝ

lemma weak_torsion [Weighted] (hk : k = 2 ∨ k = 3) (hv : v ≠ 0) :
    Weak N k (torsion k v) :=
  (bounded_torsion hk hv).weak (fixed_torsion hk v) (holo_torsion k hv)

variable [Weighted]

open Polynomial LaurentSeries

/-- Padded coefficient theorem including dependence on the second coordinate. -/
theorem torsion_coeff (hk : k = 2 ∨ k = 3) (a : ZMod N) (n : ℤ) :
    ∃ p : Polynomial ℤ,
      (a = 0 → aeval (1:ℂ) p = if n = 0 then (if k = 2 then 12 else 24) else 0) ∧
      ∀ v : Row N, v ≠ 0 → v 0 = a →
        aeval (stdAddChar (v 1)) p = padFactor k a.val (stdAddChar (v 1)) *
          (expansion N (torsion k v)).coeff n := by
  obtain ⟨L, h⟩ := lambert_formula N
  have hp :
      ∃ p : Polynomial ℤ,
        (a = 0 → aeval (1:ℂ) p = if n = 0 then (if k = 2 then 12 else 24) else 0) ∧
        ∀ A, aeval A p = (taylorSeries 0 (padDisk L N k a.val A) : ℂ⸨X⸩).coeff n := by
    rcases lt_or_ge n 0 with hn | hn
    · exact ⟨0, by simp [hn.ne], fun A => by rw [map_zero, (hasOrder_coe _).coeff_eq_zero hn]⟩
    lift n to ℕ using hn
    obtain ⟨p, hp⟩ := pad_poly L (ZMod.val_lt a) k n
    refine ⟨p, ?_, fun A => by rw [coeff_coe_powerSeries, hp]⟩
    rintro rfl
    simp [hp, pad_one]
  obtain ⟨p, hone, hp⟩ := hp
  refine ⟨p, hone, ?_⟩
  rintro v hv rfl
  have series := HasExpansion.ofDisk_taylor (N := N)
    ((pad_integral L (ZMod.val_lt (v 0)) k).analytic (stdAddChar (v 1)))
  have eq : padDisk L N k (v 0).val (stdAddChar (v 1)) ∘ q N =
      padFactor k (v 0).val (stdAddChar (v 1)) • torsion k v :=
    funext (h.pad hk hv)
  rw [eq] at series
  rw [hp, series.unique ((weak_torsion hk hv).has.smul _), HahnSeries.coeff_smul, smul_eq_mul]

/-- Generation at principal level by torsion and integral level-one weak forms. -/
theorem Closed.generate_torsion {P : ℤ → (ℍ → ℂ) → Prop} (h : Closed P)
    (base : ∀ k f, Weak 1 k f → Over ⊥ (expansion 1 f) → P k f)
    (tor : ∀ k : ℕ, k = 2 ∨ k = 3 → ∀ v : Row N, v ≠ 0 → P k (torsion k v))
    {k : ℤ} {f : ℍ → ℂ} (hf : Weak N k f) :
    P k f := by
  refine h.generate (h.base_int base) ?_ hf
  intro α hα
  obtain ⟨v, hne⟩ : ∃ v, v ≠ v ᵥ* α.val := by
    by_contra! hab
    apply hα
    apply Subtype.ext
    ext i j
    have e := hab (Pi.single i 1)
    rw [Matrix.single_vecMul, one_smul] at e
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using congrFun e.symm j
  have hv : v ≠ 0 := by rintro rfl; exact hne (Matrix.zero_vecMul _).symm
  have hw := deck_ne hv α
  by_cases hm : v + v ᵥ* α.val = 0
  · refine ⟨_, _, weak_torsion (.inr rfl) hv, tor _ (.inr rfl) _ hv, fun z => ?_⟩
    rw [act_torsion (.inr rfl)]
    exact fun hy => hne (torsion_ext hv hw ((torsionX_eq hv hw z).mpr (.inr hm)) hy)
  · refine ⟨_, _, weak_torsion (.inl rfl) hv, tor _ (.inl rfl) _ hv, fun z => ?_⟩
    rw [act_torsion (.inl rfl), Ne, torsionX_eq hv hw]; exact not_or.mpr ⟨hne, hm⟩

/-! ## Padding at Γ₁ level -/

omit [Weighted] in
lemma fixed_torsion_gamma1 (hk : k = 2 ∨ k = 3) (hv₀ : v 0 = 0) :
    InvAt k (Gamma1 N) (torsion k v) := by
  intro γ hγ
  obtain ⟨-, hd, hc⟩ := (Gamma1_mem ..).mp hγ
  have e : v ᵥ* (red N γ).val = v := by
    apply row_ext <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hv₀, hc, hd]
  rw [slash_torsion hk, e]

private lemma padForm_exists (N : ℕ) [NeZero N] (hk : k = 2 ∨ k = 3) (A : ℂ) :
    ∃ f : ModularForm (Gamma1 N) k, ∀ v : Row N, v ≠ 0 → v 0 = 0 → stdAddChar (v 1) = A →
      (f : ℍ → ℂ) = (12 : ℂ) • torsion k v := by
  by_cases h : ∃ v : Row N, v ≠ 0 ∧ v 0 = 0 ∧ stdAddChar (v 1) = A
  · obtain ⟨v, hv, hv₀, rfl⟩ := h
    refine ⟨(12 : ℂ) • bundle (fixed_torsion_gamma1 hk hv₀) (holo_torsion k hv)
      (bounded_torsion hk hv), ?_⟩
    intro w _ hw₀ e
    have : w = v := row_ext (hw₀.trans hv₀.symm) (ZMod.injective_stdAddChar e)
    subst w
    rfl
  · exact ⟨0, fun v h₁ h₂ h₃ => (h ⟨v, h₁, h₂, h₃⟩).elim⟩

theorem TorsionPad.assemblyStep : TorsionPad where
  forms N _ k hk := by
    choose f hf using padForm_exists N hk
    choose p hp using torsion_coeff hk (0 : ZMod N)
    refine ⟨f, fun n => p (N * n), ?_, ?_⟩
    · intro n
      have e := (hp (N * n)).1 rfl
      simp only [mul_eq_zero, Nat.cast_eq_zero, NeZero.ne, false_or] at e
      rw [← map_one (algebraMap ℤ ℂ), aeval_algebraMap_apply_eq_algebraMap_eval,
        algebraMap_int_eq, Int.coe_castRingHom] at e
      dsimp only at e
      exact_mod_cast e
    · intro A hA hne
      obtain ⟨v, hv₀, hv, rfl⟩ : ∃ v : Row N, v 0 = 0 ∧ v ≠ 0 ∧ stdAddChar (v 1) = A := by
        obtain ⟨b, hb⟩ := char_surj hA
        refine ⟨![0,b], rfl, fun e => hne ?_, hb⟩
        rw [← hb, show b = 0 from congrFun e 1, AddChar.map_zero_eq_one]
      constructor
      · intro γ hγ
        rw [hf _ _ hv hv₀ rfl, SL_smul_slash, slash_torsion hk]
        symm
        apply hf _ _ (deck_ne hv _)
        · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hv₀, Gamma0_mem.mp hγ]
        · rw [← AddChar.map_zsmul_eq_zpow]
          simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hv₀, mul_comm]
      · intro n
        have e := (has_gamma1 (f (stdAddChar (v 1)))).expand_coeff N n
        rw [coeff_coe_powerSeries] at e
        dsimp only
        rw [(hp _).2 v hv hv₀, ← e, hf _ _ hv hv₀ rfl,
          ((weak_torsion hk hv).has.smul _).eq, HahnSeries.coeff_smul]
        simp [padFactor, mul_assoc]

/-! ## Bounded denominators -/

/-- Coefficients lie in a finitely generated ℤ-module. -/
def Small (s : ℂ⸨X⸩) : Prop := ∃ L : Submodule ℤ ℂ, L.FG ∧ ∀ n, s.coeff n ∈ L

variable {s t : ℂ⸨X⸩}

omit [Weighted] in section

lemma Over.small (hs : Over ⊥ s) : Small s := by
  refine ⟨ℤ ∙ (1 : ℂ), Submodule.fg_span_singleton _, fun n => ?_⟩
  obtain ⟨i, hi⟩ := Subring.mem_bot.mp (hs n)
  exact Submodule.mem_span_singleton.mpr ⟨i, by simp [hi]⟩

lemma Small.C (c : ℂ) : Small (HahnSeries.C c) := by
  refine ⟨ℤ ∙ c, Submodule.fg_span_singleton _, fun n => ?_⟩
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  split
  · exact Submodule.mem_span_singleton_self _
  · exact Submodule.zero_mem _

lemma Small.sub (hs : Small s) (ht : Small t) : Small (s - t) := by
  obtain ⟨L, h, m⟩ := hs
  obtain ⟨L', h', m'⟩ := ht
  refine ⟨_, h.sup h', fun n => ?_⟩
  rw [HahnSeries.coeff_sub]
  exact sub_mem (Submodule.mem_sup_left (m _)) (Submodule.mem_sup_right (m' _))

lemma Small.mul (hs : Small s) (ht : Small t) : Small (s * t) := by
  obtain ⟨L, h, m⟩ := hs
  obtain ⟨L', h', m'⟩ := ht
  refine ⟨_, h.mul h', fun n => ?_⟩
  rw [HahnSeries.coeff_mul]
  exact Submodule.sum_mem _ (fun _ _ => Submodule.mul_mem_mul (m _) (m' _))

lemma smallClosed (N : ℕ) [NeZero N] :
    Closed (fun k f => Weak N k f ∧ Small (expansion N f)) where
  zero := by
    rw [HasExpansion.zero.eq]
    exact ⟨Weak.zero, by simpa using Small.C 0⟩
  sub := by
    rintro k f g ⟨hf, hs⟩ ⟨hg, ht⟩
    rw [(hf.has.sub hg.has).eq]
    exact ⟨hf.sub hg, hs.sub ht⟩
  mul := by
    rintro k l f g ⟨hf, hs⟩ ⟨hg, ht⟩
    rw [(hf.has.mul hg.has).eq]
    exact ⟨hf.mul hg, hs.mul ht⟩
  const c := by
    rw [(HasExpansion.C c).eq]
    exact ⟨Weak.const _, Small.C c⟩

end

lemma small_torsion (hk : k = 2 ∨ k = 3) (hv : v ≠ 0) :
    Small (expansion N (torsion k v)) := by
  have ha : IsIntegral ℤ (stdAddChar (v 1)) :=
    .of_pow (NeZero.pos N) (by rw [char_pow]; exact isIntegral_one)
  let c := padFactor k (v 0).val (stdAddChar (v 1))
  refine ⟨_, (Submodule.fg_span_singleton c⁻¹).mul ha.fg_adjoin_singleton, fun n => ?_⟩
  obtain ⟨p, _, hp⟩ := torsion_coeff hk (v 0) n
  rw [← inv_mul_cancel_left₀ (padFactor_ne k hv) ((expansion N _).coeff n), ← hp v hv rfl]
  apply Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨p, rfl⟩

lemma Weak.small {l : ℤ} {f : ℍ → ℂ} (hf : Weak N l f) : Small (expansion N f) :=
  ((smallClosed N).generate_torsion
    (fun _ _ h e => ⟨h.of_one, (e.level h).small⟩)
    (fun _ hk _ hv => ⟨weak_torsion hk hv, small_torsion hk hv⟩) hf).2

theorem WeakArithmetic.assemblyStep : WeakArithmetic where
  bounded f := by
    obtain ⟨L, h, m⟩ := (weak_gamma f).small
    refine ⟨_, h, fun n => ?_⟩
    rw [← coeff_coe_powerSeries, ← (has_gamma f).eq]
    exact m _

omit [Weighted] in section

private lemma common {M : Submodule ℤ ℂ} {L : Submodule ℤ ℂ} (hL : L.FG)
    (h : ∀ x ∈ L, ∃ d : ℤ, d ≠ 0 ∧ d • x ∈ M) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ x ∈ L, d • x ∈ M := by
  induction L, hL using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨d, hd, hm⟩ := h x (Submodule.mem_span_singleton_self x)
    refine ⟨d, hd, fun y hy => ?_⟩
    obtain ⟨i, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_comm]
    exact M.smul_mem _ hm
  | sup L L' _ _ ih ih' =>
    obtain ⟨d, hd, hm⟩ := ih (fun x hx => h x (Submodule.mem_sup_left hx))
    obtain ⟨d', hd', hm'⟩ := ih' (fun x hx => h x (Submodule.mem_sup_right hx))
    refine ⟨d' * d, mul_ne_zero hd' hd, fun x hx => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [mul_smul, smul_add, smul_add, smul_comm d' d b]
    exact add_mem (M.smul_mem _ (hm _ ha)) (M.smul_mem _ (hm' _ hb))

private theorem Small.common (hs : Small s) (S R : Subring ℂ)
    (h : ∀ x ∈ S, ∃ d : ℤ, d ≠ 0 ∧ d • x ∈ R) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, s.coeff i ∈ S → D * s.coeff i ∈ R := by
  obtain ⟨L, hL, m⟩ := hs
  obtain ⟨d, hd, hm⟩ := MCurve.common (M := R.toAddSubgroup.toIntSubmodule)
    (hL.of_le (S := L ⊓ S.toAddSubgroup.toIntSubmodule) inf_le_left)
    (fun x hx => h x hx.2)
  refine ⟨(d^2).toNat, by have := sq_pos_of_ne_zero hd; omega, fun i hi => ?_⟩
  rw [← Int.cast_natCast, ← zsmul_eq_mul, Int.toNat_of_nonneg (sq_nonneg _), sq, mul_smul]
  exact R.toAddSubgroup.toIntSubmodule.smul_mem _ (hm _ ⟨m i, hi⟩)

lemma Small.algebraic (hs : Small s) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, s.coeff i ∈ qbar → IsIntegral ℤ ((D:ℂ) * s.coeff i) := by
  apply hs.common qbar.toSubalgebra.toSubring (integralClosure ℤ ℂ).toSubring
  intro x hx
  have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  exact ((mem_algebraicClosure_iff.mp (show x ∈ qbar from hx)).restrictScalars ℤ).exists_integral_multiple

lemma Small.rational (hs : Small s) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, s.coeff i ∈ rats → D * s.coeff i ∈ (⊥ : Subring ℂ) := by
  apply hs.common
  intro x hx
  obtain ⟨q, rfl⟩ := mem_rats.mp hx
  refine ⟨q.den, by exact_mod_cast q.den_ne_zero, Subring.mem_bot.mpr ⟨q.num, ?_⟩⟩
  rw [zsmul_eq_mul, Int.cast_natCast]
  exact_mod_cast (Rat.den_mul_eq_num q).symm

lemma Small.good (hs : Small s) (hr : Over rats s) :
    ∃ D : ℕ, 0 < D ∧ Over (Algebra.adjoin ℤ {(D : ℂ)⁻¹}).toSubring s := by
  obtain ⟨D, hd, hm⟩ := hs.rational
  refine ⟨D, hd, fun i => ?_⟩
  rw [← inv_mul_cancel_left₀ (show (D:ℂ) ≠ 0 by exact_mod_cast hd.ne') (s.coeff i)]
  exact mul_mem (show _ ∈ Algebra.adjoin ℤ _ from Algebra.subset_adjoin (by simp))
    ((bot_le : ⊥ ≤ (Algebra.adjoin ℤ {(D : ℂ)⁻¹}).toSubring) (hm i (hr i)))

end

theorem assemblyStepBoundedDen : BoundedDen where
  bounded {N} _ _ f hf := by
    obtain ⟨D, hd, hm⟩ := (weak_gamma1 f).small.algebraic
    refine ⟨D, hd, fun n => ?_⟩
    have h := hm (N * n)
    rw [(has_gamma1 f).expand_coeff N, coeff_coe_powerSeries] at h
    exact h (hf n)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.HalfPeriod
section

/-!
# Modular lambda and the three half periods

The ratio of differences of the three Weierstrass roots is a modular function
of level two. Its fibers are the orbits of the deck group. The expression for
the modular invariant in Legendre coordinates bounds the height at the cusp
and gives a covering of the complex plane punctured at zero and one.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

namespace HalfPeriod

open Filter Topology UpperHalfPlane CongruenceSubgroup
open MixedTate.Modular (red)
open MixedTate.Elliptic
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve hiding Deck
open scoped MatrixGroups Manifold ModularForm
open scoped Matrix

/-! ### Half periods -/

def halfTau : Row 2 := ![1, 0]
def halfOne : Row 2 := ![0, 1]
def halfSum : Row 2 := ![1, 1]

lemma halfTau_ne_zero : halfTau ≠ 0 := by decide
lemma halfOne_ne_zero : halfOne ≠ 0 := by decide
lemma halfSum_ne_zero : halfSum ≠ 0 := by decide

def root (v : Row 2) (τ : ℍ) := tatePeriod ^ 2 * torsion 2 v τ

lemma y_zero (v : Row 2) (τ : ℍ) : torsion 3 v τ = 0 := by
  rw [torsionY_zero]; ext; exact CharTwo.add_self_eq_zero _

variable {v w : Row 2}

lemma row_eq_of_root_eq (hv : v ≠ 0) (hw : w ≠ 0) {τ : ℍ}
    (h : root v τ = root w τ) : v = w :=
  torsion_ext hv hw (mul_left_cancel₀ (pow_ne_zero 2 tatePeriod_ne_zero) h)
    ((y_zero v τ).trans (y_zero w τ).symm)

lemma cubic_eq_zero (hv : v ≠ 0) (τ : ℍ) :
    4 * root v τ ^ 3 - (stdPair τ).g₂ * root v τ - (stdPair τ).g₃ = 0 := by
  have hx : root v τ = (stdPair τ).weierstrassP (arg v τ) :=
    mul_div_cancel₀ _ (pow_ne_zero 2 tatePeriod_ne_zero)
  have hy : (stdPair τ).derivWeierstrassP (arg v τ) = 0 := by
    rw [← zero_mul (tatePeriod ^ 3), ← div_eq_iff (pow_ne_zero 3 tatePeriod_ne_zero)]
    exact y_zero v τ
  rw [hx, ← (stdPair τ).derivWeierstrassP_sq _ (arg_not_mem hv τ), hy]
  simp

lemma mdifferentiable_root [Weighted] (hv : v ≠ 0) : MDiff (root v) :=
  mdifferentiable_const.mul (holo_torsion 2 hv)

lemma root_smul (g : SL(2, ℤ)) (v : Row 2) (τ : ℍ) :
    root v (g • τ) = root (v ᵥ* (red 2 g).val) τ * denom g τ ^ 2 := by
  unfold root
  rw [← slash_torsion (.inl rfl), ModularForm.SL_slash_apply, zpow_neg, zpow_natCast,
    ← mul_assoc, inv_mul_cancel_right₀ (pow_ne_zero 2 (denom_ne_zero g τ))]

lemma root_smul_of_mem {g : SL(2, ℤ)} (hg : g ∈ Γ(2)) (v : Row 2) (τ : ℍ) :
    root v (g • τ) = root v τ * denom g τ ^ 2 := by
  rw [root_smul, show red 2 g = 1 from hg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.vecMul_one]

def rootGap (τ : ℍ) := root halfOne τ - root halfTau τ
def modularLambda (τ : ℍ) := (root halfSum τ - root halfTau τ) / rootGap τ

lemma root_sub_ne_zero {v w : Row 2} (hv : v ≠ 0) (hw : w ≠ 0) (h : v ≠ w) (τ : ℍ) :
    root v τ - root w τ ≠ 0 :=
  sub_ne_zero.mpr fun e => h (row_eq_of_root_eq hv hw e)

lemma rootGap_ne_zero (τ : ℍ) : rootGap τ ≠ 0 := root_sub_ne_zero halfOne_ne_zero halfTau_ne_zero (by decide) τ

lemma lambda_ne_zero (τ : ℍ) : modularLambda τ ≠ 0 :=
  div_ne_zero (root_sub_ne_zero halfSum_ne_zero halfTau_ne_zero (by decide) τ) (rootGap_ne_zero τ)

lemma lambda_ne_one (τ : ℍ) : modularLambda τ ≠ 1 := by
  rw [modularLambda, Ne, div_eq_one_iff_eq (rootGap_ne_zero τ), rootGap, sub_left_inj, ← sub_eq_zero]
  exact root_sub_ne_zero halfSum_ne_zero halfOne_ne_zero (by decide) τ

lemma hol [Weighted] : MDiff modularLambda :=
  ((mdifferentiable_root halfSum_ne_zero).sub (mdifferentiable_root halfTau_ne_zero)).div ((mdifferentiable_root halfOne_ne_zero).sub (mdifferentiable_root halfTau_ne_zero)) rootGap_ne_zero

lemma lambda_invariant {g : SL(2, ℤ)} (hg : g ∈ Γ(2)) (τ : ℍ) : modularLambda (g • τ) = modularLambda τ := by
  unfold modularLambda rootGap
  rw [root_smul_of_mem hg, root_smul_of_mem hg, root_smul_of_mem hg, ← sub_mul, ← sub_mul,
    mul_div_mul_right _ _ (pow_ne_zero 2 (denom_ne_zero g τ))]

/-! ### Put the cubic in Legendre coordinates -/

def root₀ (z : ℂ) := -(z + 1) / 3
def root₁ (z : ℂ) := (2 - z) / 3
def legendreG₂ (z : ℂ) := 4 * (z^2 - z + 1) / 3
def legendreG₃ (z : ℂ) := -4 * (z + 1) * (2 - z) * (2*z - 1) / 27

lemma legendre_of_roots {a b c u v rootGap z : ℂ}
    (ha : 4*a^3 - u*a - v = 0)
    (hb : 4*b^3 - u*b - v = 0)
    (hc : 4*c^3 - u*c - v = 0)
    (hab : b - a ≠ 0) (hac : c - a ≠ 0) (hbc : c - b ≠ 0)
    (hd : b - a = rootGap) (hz : c - a = z*rootGap) :
    a = root₀ z * rootGap ∧ b = root₁ z * rootGap ∧ u = legendreG₂ z * rootGap^2 ∧ v = legendreG₃ z * rootGap^3 := by
  have hu : u = 4*(a^2 + a*b + b^2) := by
    apply mul_left_cancel₀ hab
    linear_combination ha - hb
  have huc : u = 4*(a^2 + a*c + c^2) := by
    apply mul_left_cancel₀ hac
    linear_combination ha - hc
  have habc : a + b + c = 0 := by
    apply mul_left_cancel₀ hbc
    linear_combination hu/4 - huc/4
  have hr : a = root₀ z * rootGap := by
    unfold root₀
    linear_combination habc/3 - hd/3 - hz/3
  have hs : b = root₁ z * rootGap := by
    unfold root₁
    linear_combination habc/3 + 2*hd/3 - hz/3
  rw [hr, hs] at hu
  have hp : u = legendreG₂ z * rootGap^2 := by rw [hu]; unfold legendreG₂ root₀ root₁; ring
  rw [hr, hp] at ha
  refine ⟨hr, hs, hp, ?_⟩
  unfold legendreG₂ root₀ at ha
  unfold legendreG₃
  linear_combination -ha

lemma legendre (τ : ℍ) :
    root halfTau τ = root₀ (modularLambda τ) * rootGap τ ∧ root halfOne τ = root₁ (modularLambda τ) * rootGap τ ∧
    (stdPair τ).g₂ = legendreG₂ (modularLambda τ) * rootGap τ ^ 2 ∧ (stdPair τ).g₃ = legendreG₃ (modularLambda τ) * rootGap τ ^ 3 :=
  legendre_of_roots (cubic_eq_zero halfTau_ne_zero τ) (cubic_eq_zero halfOne_ne_zero τ) (cubic_eq_zero halfSum_ne_zero τ)
    (rootGap_ne_zero τ) (root_sub_ne_zero halfSum_ne_zero halfTau_ne_zero (by decide) τ) (root_sub_ne_zero halfSum_ne_zero halfOne_ne_zero (by decide) τ)
    rfl (div_mul_cancel₀ _ (rootGap_ne_zero τ)).symm

lemma legendre_invariant (z rootGap : ℂ) (hd : rootGap ≠ 0) :
    invariant (legendreG₂ z * rootGap^2) (legendreG₃ z * rootGap^3) =
      256 * (z^2 - z + 1)^3 / (z^2 * (z - 1)^2) := by
  have hdsc : MixedTate.Elliptic.disc (legendreG₂ z) (legendreG₃ z) = 16 * (z^2 * (z - 1)^2) := by
    unfold MixedTate.Elliptic.disc legendreG₂ legendreG₃
    ring
  have hscale : MixedTate.Elliptic.disc (legendreG₂ z * rootGap^2) (legendreG₃ z * rootGap^3) = rootGap^6 * MixedTate.Elliptic.disc (legendreG₂ z) (legendreG₃ z) := by
    unfold MixedTate.Elliptic.disc
    ring
  have hc : rootGap^6 * 16 ≠ 0 := mul_ne_zero (pow_ne_zero 6 hd) (by norm_num)
  rw [invariant, hscale, hdsc, ← mul_assoc (rootGap^6) 16,
    show 1728 * (legendreG₂ z * rootGap^2)^3 = rootGap^6 * 16 * (256 * (z^2 - z + 1)^3) by unfold legendreG₂; ring,
    mul_div_mul_left _ _ hc]

lemma j_eq_legendre (τ : ℍ) :
    j τ = 256 * (modularLambda τ ^ 2 - modularLambda τ + 1) ^ 3 / (modularLambda τ ^ 2 * (modularLambda τ - 1)^2) := by
  obtain ⟨-, -, h2, h3⟩ := legendre τ
  rw [j_pairJ, pairJ, h2, h3, legendre_invariant _ _ (rootGap_ne_zero τ)]

/-! ### Fibers and freeness -/

lemma mem_level_two (g : SL(2, ℤ)) (τ : ℍ)
    (hr : root halfTau (g • τ) = root halfTau τ * denom g τ ^ 2)
    (hs : root halfOne (g • τ) = root halfOne τ * denom g τ ^ 2) :
    g ∈ Γ(2) := by
  rw [root_smul, mul_left_inj' (pow_ne_zero 2 (denom_ne_zero g τ))] at hr hs
  have er := row_eq_of_root_eq (deck_ne halfTau_ne_zero _) halfTau_ne_zero hr
  have es := row_eq_of_root_eq (deck_ne halfOne_ne_zero _) halfOne_ne_zero hs
  change red 2 g = 1
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [halfTau, Matrix.vecMul, dotProduct] using congrFun er 0
  · simpa [halfTau, Matrix.vecMul, dotProduct] using congrFun er 1
  · simpa [halfOne, Matrix.vecMul, dotProduct] using congrFun es 0
  · simpa [halfOne, Matrix.vecMul, dotProduct] using congrFun es 1

lemma plus_minus (a : ℤ) (h : (a : ZMod 2) = 1) :
    (a : ZMod 4) = 1 ∨ ((-a : ℤ) : ZMod 4) = 1 := by
  rw [← Int.cast_one (R := ZMod 2), ZMod.intCast_eq_intCast_iff'] at h
  rw [← Int.cast_one (R := ZMod 4), ZMod.intCast_eq_intCast_iff',
    ZMod.intCast_eq_intCast_iff']
  omega

lemma deck_orbit (g : SL(2, ℤ)) (hg : g ∈ Γ(2)) (τ : ℍ) :
    ∃ γ : Deck, γ • τ = g • τ := by
  rcases plus_minus _ (Gamma_mem.mp hg).1 with h|h
  · exact ⟨⟨g, hg, h⟩, rfl⟩
  · have hg' : -g ∈ Γ(2) := by
      simpa [CharTwo.neg_eq] using hg
    exact ⟨⟨-g, hg', h⟩, ModularGroup.SL_neg_smul g τ⟩

lemma fiber (τ υ : ℍ) : modularLambda τ = modularLambda υ ↔ ∃ g : Deck, g • τ = υ := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (rootGap υ / rootGap τ) (by decide : 0 < 2)
    have hn : t ≠ 0 := by
      intro hz
      apply div_ne_zero (rootGap_ne_zero υ) (rootGap_ne_zero τ)
      rw [← ht, hz]
      simp
    replace ht : rootGap υ = t^2 * rootGap τ := (div_eq_iff (rootGap_ne_zero τ)).mp ht.symm
    obtain ⟨rτ, sτ, pτ, qτ⟩ := legendre τ
    obtain ⟨rυ, sυ, pυ, qυ⟩ := legendre υ
    have hscale : LatticeScale (stdPair υ) (stdPair τ) t := by
      apply LatticeScale.of_coeffs hn
      · rw [pτ, pυ, h, ht, eq_div_iff (pow_ne_zero _ hn)]
        ring
      · rw [qτ, qυ, h, ht, eq_div_iff (pow_ne_zero _ hn)]
        ring
    obtain ⟨g, hgy, hg⟩ := hscale.modular
    have hg2 : g ∈ Γ(2) := by
      apply mem_level_two g τ
      · rw [hgy, hg, rτ, rυ, h, ht]; ring
      · rw [hgy, hg, sτ, sυ, h, ht]; ring
    rw [← hgy]; exact deck_orbit g hg2 τ
  · rintro ⟨g, rfl⟩
    exact (lambda_invariant g.property.1 τ).symm

lemma free (γ : Deck) (τ : ℍ) (h : γ • τ = τ) : γ = 1 := by
  rcases γ with ⟨g, hg⟩
  change g • τ = τ at h
  have hd : rootGap (g • τ) = rootGap τ * denom g τ ^ 2 := by
    unfold rootGap
    rw [root_smul_of_mem hg.1, root_smul_of_mem hg.1, ← sub_mul]
  have he : denom g τ ^ 2 = 1 ^ 2 := by
    apply mul_left_cancel₀ (rootGap_ne_zero τ)
    rw [← hd, h, one_pow, mul_one]
  have ha := MixedTate.Elliptic.denom_mul g τ
  rw [h] at ha
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he'|he'
  · rw [he'] at ha
    rw [denom_SL] at he'
    have ht : g 0 0 = 1 ∧ g 0 1 = 0 := indep_int τ (by simpa using ha.symm)
    have hb : g 1 0 = 0 ∧ g 1 1 = 1 := indep_int τ (by simpa using he')
    refine Subtype.ext (show g = 1 from ?_)
    simpa [Matrix.SpecialLinearGroup.ext_iff] using And.intro ht hb
  · rw [he'] at ha
    have ht : g 0 0 = -1 ∧ g 0 1 = 0 := indep_int τ (by simpa using ha.symm)
    exact False.elim ((by decide : ((-1 : ℤ) : ZMod 4) ≠ 1) (ht.1 ▸ hg.2))

/-! ### Local charts -/

open scoped MixedTate.Rankin in
lemma apart (τ : ℍ) : ∃ U ∈ 𝓝 τ,
    ∀ (g : Deck), ((fun x => g • x) '' U ∩ U).Nonempty → g = 1 := by
  obtain ⟨U, hU, h⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self SL(2, ℤ) τ
  exact ⟨U, hU, fun g e => free g τ (h g.val e)⟩

section
variable [Weighted]

lemma chart (τ : ℍ) : ChartAt (modularLambda ∘ ofComplex) (τ : ℂ) := by
  obtain ⟨U, hU, hu⟩ := apart τ
  have an := (UpperHalfPlane.mdifferentiable_iff.mp hol).analyticAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ.im_pos)
  refine chartAt_of_univalent_complex an
    (isOpenEmbedding_coe.isOpenMap.image_mem_nhds hU) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
  rw [Function.comp_apply, Function.comp_apply, ofComplex_apply, ofComplex_apply,
    fiber] at e
  obtain ⟨g, hg⟩ := e
  rw [hu g ⟨y, ⟨x, hx, hg⟩, hy⟩, one_smul] at hg
  rw [hg]

lemma der_ne (τ : ℍ) : deriv (modularLambda ∘ ofComplex) (τ : ℂ) ≠ 0 := by
  obtain ⟨e, he, eq⟩ := chart τ
  rw [← eq]
  exact (map_ne_zero_iff _ (e.fderivEquivC he).injective).mpr (one_ne_zero (α := ℂ))

lemma openMap : IsOpenMap modularLambda := by
  rw [isOpenMap_iff_nhds_le]
  intro τ
  have : ChartAt modularLambda τ := ((chart τ).comp (chart_upper_coe τ)).congr
    (.of_forall (fun _ => by simp))
  exact this.map_nhds.ge

end

/-! ### Height bound -/

open Function.Periodic (qParam)
open scoped Real

lemma tendsto_q_mul_j : Tendsto (fun τ : ℍ => qParam 1 τ * j τ) atImInfty (𝓝 1) := by
  have h := (limit_E₄.pow 3).div
    ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow one_ne_zero
  rw [one_pow, div_self one_ne_zero] at h
  refine h.congr fun τ => ?_
  rw [j, ModularForm.discriminant_eq_q_prod, ← mul_div_assoc,
    mul_div_mul_left _ _ (Function.Periodic.qParam_ne_zero _)]
  rfl

lemma one_le_high {z : ℂ} (hz : z ≠ 0) : 1 ≤ high z := by
  rcases le_total 1 ‖z‖ with h|h
  · exact le_sup_of_le_left h
  · exact le_sup_of_le_right (le_sup_of_le_left ((one_le_inv₀ (norm_pos_iff.mpr hz)).mpr h))

lemma j_bound (τ : ℍ) : ‖j τ‖ ≤ 6912 * (high (modularLambda τ)) ^ 10 := by
  rw [j_eq_legendre]
  have h1 := one_le_high (lambda_ne_zero τ)
  generalize modularLambda τ = z at *
  have h0 : 0 < high z := zero_lt_one.trans_le h1
  have hz : ‖z‖ ≤ high z := le_sup_left
  have hp : ‖z^2 - z + 1‖ ≤ 3 * (high z)^2 := by
    grw [norm_add_le, norm_sub_le, norm_pow, hz, norm_one]
    linarith [show high z ≤ (high z)^2 from le_self_pow₀ h1 (by decide)]
  rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow,
    norm_mul, norm_pow, norm_pow, div_eq_mul_inv, mul_inv, ← inv_pow, ← inv_pow]
  have hiz : ‖z‖⁻¹ ≤ high z := le_sup_of_le_right le_sup_left
  have hiz1 : ‖z - 1‖⁻¹ ≤ high z := le_sup_of_le_right le_sup_right
  grw [hp, hiz, hiz1]
  exact le_of_eq (by ring)

lemma cusp : ∃ C : ℝ, ∀ (g : SL(2, ℤ)) (τ : ℍ),
    π/5 * τ.im ≤ Real.log (high (modularLambda (g • τ))) + C := by
  have h : ∀ᶠ τ : ℍ in atImInfty, 1/2 ≤ ‖qParam 1 τ * j τ‖ :=
    tendsto_q_mul_j.norm.eventually (le_mem_nhds (by rw [norm_one]; norm_num))
  obtain ⟨B, hB⟩ := eventually_atTop.mp (eventually_comap.mp h)
  refine ⟨max ((Real.log 6912 - Real.log (1/2))/10) (π/5 * B), fun g τ => ?_⟩
  have hh := one_le_high (lambda_ne_zero (g • τ))
  have hh0 := zero_lt_one.trans_le hh
  rcases le_total B τ.im with hτ|hτ
  · have hq := hB τ.im hτ τ rfl
    rw [norm_mul, Function.Periodic.norm_qParam, div_one, ← j_smul g] at hq
    grw [j_bound] at hq
    have := Real.log_le_log (by norm_num) hq
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at this
    grw [← le_max_left]
    rw [show Complex.im ↑τ = τ.im from rfl] at this
    linear_combination this/10
  · grw [← le_max_right, hτ]
    exact le_add_of_nonneg_left (Real.log_nonneg hh)

/-! ### Surjectivity -/

open ModularGroup

open scoped MixedTate.Rankin in
lemma quotient [Weighted] (S : Set ℂ) (hS : ∀ z, z ∈ S ↔ z ≠ 0 ∧ z ≠ 1) :
    IsQuotientCoveringMap (Set.codRestrict modularLambda S
      (fun τ => (hS _).mpr ⟨lambda_ne_zero τ, lambda_ne_one τ⟩)) Deck := by
  have c : IsConnected S := by
    rw [show S = {0, 1}ᶜ by ext; simp [hS]]
    exact Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      ((Set.countable_singleton _).insert _)
  let := isConnected_iff_connectedSpace.mp c
  let f := Set.codRestrict modularLambda S (fun τ => (hS _).mpr ⟨lambda_ne_zero τ, lambda_ne_one τ⟩)
  have of' : IsOpenMap f := openMap.codRestrict _
  have cf : Continuous f := hol.continuous.subtype_mk _
  suffices hc : IsClosed (Set.range f) by
    have hr : Set.range f = Set.univ := IsClopen.eq_univ ⟨hc, of'.isOpen_range⟩ (Set.range_nonempty f)
    refine ⟨of'.isQuotientMap cf (Set.range_eq_univ.mp hr), inferInstance, ?_, apart⟩
    intro τ υ
    rw [Subtype.ext_iff, eq_comm]
    exact fiber υ τ
  have ch : Continuous (fun z : S => Real.log (high z)) := by
    have h0 (z : S) := ((hS _).mp z.property).1
    have h1 (z : S) := ((hS _).mp z.property).2
    have hn := (continuous_subtype_val (p := (· ∈ S))).norm
    apply Continuous.log
    · exact hn.max ((hn.inv₀ (fun z => norm_ne_zero_iff.mpr (h0 z))).max
        ((continuous_subtype_val.sub continuous_const).norm.inv₀
          (fun z => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h1 z)))))
    · exact fun z => (zero_lt_one.trans_le (one_le_high (h0 z))).ne'
  obtain ⟨C, hC⟩ := cusp
  rw [isClosed_iff_frequently]
  intro z hz
  obtain ⟨H, hzH⟩ := exists_gt (Real.log (high z))
  let D := truncatedFundamentalDomain ((H+C)/(π/5))
  let tile (q : SL(2, ℤ) ⧸ Deck) (τ : ℍ) := f (q.out⁻¹ • τ)
  have hclosed : IsClosed (⋃ q, tile q '' D) :=
    isClosed_iUnion_of_finite fun q =>
      ((isCompact_truncatedFundamentalDomain _).image (cf.comp (continuous_const_smul _))).isClosed
  suffices z ∈ ⋃ q, tile q '' D by
    obtain ⟨q, τ, -, e⟩ := Set.mem_iUnion.mp this
    exact ⟨_, e⟩
  apply isClosed_iff_frequently.mp hclosed
  apply (hz.and_eventually (ch.continuousAt.eventually (ge_mem_nhds hzH))).mono
  rintro _ ⟨⟨τ, rfl⟩, hτ⟩
  obtain ⟨g, hg⟩ := exists_smul_mem_fd τ
  apply Set.mem_iUnion.mpr
  refine ⟨g, g • τ, ⟨hg, (le_div_iff₀' (by positivity)).mpr ?_⟩, ?_⟩
  · apply (hC g⁻¹ _).trans
    rw [inv_smul_smul]
    exact add_le_add_left hτ C
  · obtain ⟨γ, hγ⟩ := QuotientGroup.mk_out_eq_mul Deck g
    unfold tile
    rw [hγ, mul_inv_rev, mul_smul, inv_smul_smul]
    exact Subtype.ext (lambda_invariant (γ⁻¹).property.1 τ)

lemma isLambda [Weighted] : Lambda modularLambda where
  hol := UpperHalfPlane.mdifferentiable_iff.mp hol
  ne_zero := lambda_ne_zero
  ne_one := lambda_ne_one
  fiber := fiber
  free := free
  der_ne := der_ne
  cusp g := by
    obtain ⟨C, hC⟩ := cusp
    exact ⟨π/5, by positivity, C, fun τ _ => hC g τ⟩
  qcov := quotient
  surj z hz hz' := by
    obtain ⟨τ, hτ⟩ := (quotient {z | z ≠ 0 ∧ z ≠ 1} (fun _ => .rfl)).surjective ⟨z, hz, hz'⟩
    exact ⟨τ, congrArg Subtype.val hτ⟩

end HalfPeriod

theorem ExistsLambda.of_estimates [MixedTate.Elliptic.Weighted] : ExistsLambda :=
  ⟨_, HalfPeriod.isLambda⟩

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

end
end
