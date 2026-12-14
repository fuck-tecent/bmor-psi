import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.LinearProofs
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part005RootGrid
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Topology.Algebra.MvPolynomial
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part071TensorPoly

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc.Bounds
/-!
# Bounds on polynomials on polydiscs, in bits

Part of the high-index specialization proof (LW).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc
/- The scale inequalities below use the explicit linear combination proofs
of Arith.LiftBounds. Each final equality checks cancellation by arithmetic. -/
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack



lemma bit_mono {a b : ℝ} (h : a ≤ b) : ((2 : ℝ) ^ (a : ℝ)) ≤ ((2 : ℝ) ^ (b : ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

lemma up {x a b : ℝ} (h : x ≤ ((2 : ℝ) ^ (a : ℝ))) (hab : a ≤ b) : x ≤ ((2 : ℝ) ^ (b : ℝ)) := h.trans (bit_mono hab)

lemma bit_pos (a : ℝ) : 0 < ((2 : ℝ) ^ (a : ℝ)) := by positivity

lemma bit_add (a b : ℝ) : ((2 : ℝ) ^ (a + b : ℝ)) = ((2 : ℝ) ^ (a : ℝ)) * ((2 : ℝ) ^ (b : ℝ)) := Real.rpow_add (by norm_num) _ _

lemma bit_pow (a : ℝ) (n : ℕ) : ((2 : ℝ) ^ (a : ℝ)) ^ n = ((2 : ℝ) ^ (a * n : ℝ)) := (Real.rpow_mul_natCast (by norm_num) _ _).symm

lemma le_bit_iff {a b : ℝ} : ((2 : ℝ) ^ (a : ℝ)) ≤ ((2 : ℝ) ^ (b : ℝ)) ↔ a ≤ b :=
  Real.rpow_le_rpow_left_iff (by norm_num)

variable {I : Type*}

lemma bit_sum (s : Finset I) (b : I → ℝ) : ((2 : ℝ) ^ (∑ i ∈ s, b i : ℝ)) = ∏ i ∈ s, ((2 : ℝ) ^ (b i : ℝ)) :=
  Real.rpow_sum_of_pos (by norm_num) _ _

section
variable {A : Type*} [NormedField A] {a b : ℝ} {x y : A}

lemma bitmul (h : ‖x‖ ≤ ((2 : ℝ) ^ (a : ℝ))) (k : ‖y‖ ≤ ((2 : ℝ) ^ (b : ℝ))) : ‖x * y‖ ≤ ((2 : ℝ) ^ (a+b : ℝ)) := by
  rw [norm_mul, bit_add]
  exact mul_le_mul h k (norm_nonneg _) (bit_pos _).le

lemma bitpow (n : ℕ) (h : ‖x‖ ≤ ((2 : ℝ) ^ (a : ℝ))) : ‖x ^ n‖ ≤ ((2 : ℝ) ^ (a*n : ℝ)) := by
  rw [norm_pow, ← bit_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

lemma bitprod {s : Finset I} {c : I → ℝ} {f : I → A}
    (h : ∀ i ∈ s, ‖f i‖ ≤ ((2 : ℝ) ^ (c i : ℝ))) :
    ‖∏ i ∈ s, f i‖ ≤ ((2 : ℝ) ^ (∑ i ∈ s, c i : ℝ)) := by
  rw [norm_prod, bit_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) h

lemma bitprod_const {s : Finset I} {f : I → A} (h : ∀ i ∈ s, ‖f i‖ ≤ ((2 : ℝ) ^ (a : ℝ))) :
    ‖∏ i ∈ s, f i‖ ≤ ((2 : ℝ) ^ (s.card * a : ℝ)) := by
  simpa using bitprod (c := fun _ => a) h

lemma bitadd (h : ‖x‖ ≤ ((2 : ℝ) ^ (a : ℝ))) (k : ‖y‖ ≤ ((2 : ℝ) ^ (a : ℝ))) : ‖x + y‖ ≤ ((2 : ℝ) ^ (a+1 : ℝ)) := by
  refine ((norm_add_le ..).trans (add_le_add h k)).trans ?_
  rw [bit_add, Real.rpow_one, mul_two]

lemma bitsub (h : ‖x‖ ≤ ((2 : ℝ) ^ (a : ℝ))) (k : ‖y‖ ≤ ((2 : ℝ) ^ (a : ℝ))) : ‖x - y‖ ≤ ((2 : ℝ) ^ (a+1 : ℝ)) :=
  by rw [sub_eq_add_neg]; exact bitadd h (by simpa using k)

lemma bitsum {s : Finset I} {f : I → A} (size : (s.card : ℝ) ≤ ((2 : ℝ) ^ (b : ℝ)))
    (h : ∀ i ∈ s, ‖f i‖ ≤ ((2 : ℝ) ^ (a : ℝ))) :
    ‖∑ i ∈ s, f i‖ ≤ ((2 : ℝ) ^ (b+a : ℝ)) := by
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, bit_add]
  exact mul_le_mul_of_nonneg_right size (bit_pos _).le

end

lemma card_d (n : ℕ) : (n+1 : ℝ) ≤ ((2 : ℝ) ^ (n : ℝ)) := by
  rw [Real.rpow_natCast]
  exact_mod_cast Nat.lt_two_pow_self

namespace Uni

open Polynomial

variable {p : Polynomial ℂ} {r A : ℝ}

def Bound (p : Polynomial ℂ) (r A : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ ((2 : ℝ) ^ (r : ℝ)) → ‖p.eval z‖ ≤ ((2 : ℝ) ^ (A : ℝ))

lemma Bound.coeff (h : Bound p r A) (i : ℕ) : ‖p.coeff i‖ ≤ ((2 : ℝ) ^ (A - r*i : ℝ)) := by
  let c : ℂ := (((2 : ℝ) ^ (r : ℝ)) : ℝ)
  have nc : ‖c‖ = ((2 : ℝ) ^ (r : ℝ)) := Complex.norm_of_nonneg (bit_pos _).le
  obtain ⟨z, hz, he⟩ := (p.comp (C c * X)).exists_root_norm_ge_coeff i (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  simp only [LinearMap.id_apply, Algebra.algebraMap_self, RingHom.id_apply, comp_C_mul_X_coeff,
    eval_comp, eval_mul, eval_C, eval_X] at he
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2)]
  apply (le_div_iff₀ (bit_pos _)).mpr
  rw [norm_mul, norm_pow, nc, bit_pow] at he
  exact he.trans (h _ (by rw [norm_mul, nc, hz.norm_eq_one, mul_one]))

lemma bound_of_coeff (h : ∀ i ≤ p.natDegree, ‖p.coeff i‖ ≤ ((2 : ℝ) ^ (A - r*i : ℝ))) :
    Bound p r (p.natDegree + A) := by
  intro z hz
  rw [eval_eq_sum_range]
  refine bitsum (by simpa using card_d _) (fun i hi => ?_)
  simpa using bitmul (h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (bitpow i hz)

lemma Bound.dilate {s} (h : Bound p r A) (hrs : r ≤ s) :
    Bound p s (p.natDegree + (A + (s-r) * p.natDegree)) := by
  refine bound_of_coeff (fun i hi => up (h.coeff i) ?_)
  have : (s-r)*i ≤ (s-r)*p.natDegree :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by linarith)
  linarith

lemma Bound.three {s B t} (h : Bound p r A) (k : Bound p s B)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Bound p (t*r + (1-t)*s) (p.natDegree + (t*A + (1-t)*B)) := by
  refine bound_of_coeff fun i _ => ?_
  rcases le_total (A - r*i) (B - s*i) with hle|hle
  · refine up (h.coeff i) ?_
    linear_combination (1-t) * hle
  · refine up (k.coeff i) ?_
    linear_combination t * hle

lemma Bound.diff {s} (h : Bound p r A) (hs : s ≤ r) {z : ℂ} (hz : ‖z‖ ≤ ((2 : ℝ) ^ (s : ℝ))) :
    ‖p.eval z - p.eval 0‖ ≤ ((2 : ℝ) ^ (p.natDegree + (A+(s-r)) : ℝ)) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine bitsum (by simpa using card_d _) (fun i hi => ?_)
  rcases i with _|i
  · simpa using (bit_pos (A+(s-r))).le
  rw [zero_pow (by simp), mul_zero, sub_zero]
  refine up (bitmul (h.coeff _) (bitpow _ hz)) ?_
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

private lemma eval_le_mahler (p : Polynomial ℂ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖p.eval z‖ ≤ ((2 : ℝ) ^ (p.natDegree : ℝ)) * p.mahlerMeasure := by
  rw [eval_eq_sum_range]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), p.natDegree.choose i * p.mahlerMeasure := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
        (p.norm_coeff_le_choose_mul_mahlerMeasure i)
    _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
      Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

private lemma mahler_le_eval (p : Polynomial ℂ) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ p.mahlerMeasure ≤ ((2 : ℝ) ^ (p.natDegree : ℝ)) * ‖p.eval z‖ := by
  obtain ⟨i, -, hi⟩ := (Finset.range (p.natDegree + 1)).exists_max_image
    (fun i => ‖p.coeff i‖) ⟨0, by simp⟩
  obtain ⟨z, hz, he⟩ := p.exists_root_norm_ge_coeff i (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  refine ⟨z, hz.norm_eq_one.le, p.mahlerMeasure_le_sum_norm_coeff.trans ?_⟩
  rw [sum_over_range _ (by simp)]
  refine (Finset.sum_le_sum (fun j hj => (hi j hj).trans he)).trans ?_
  simpa using mul_le_mul_of_nonneg_right (card_d p.natDegree) (norm_nonneg (p.eval z))

lemma sync [Fintype I] (p : I → Polynomial ℂ) (x : I → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1)
    (d : ℝ) (hd : ∑ i, ((p i).natDegree : ℝ) ≤ d) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧
      (∏ i, ‖(p i).eval (x i)‖) ≤ ((2 : ℝ) ^ (2*d : ℝ)) * (∏ i, ‖(p i).eval z‖) := by
  let q := ∏ i, p i
  obtain ⟨z, hz, he⟩ := mahler_le_eval q
  refine ⟨z, hz, (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => eval_le_mahler _ _ (hx i))).trans ?_⟩
  let m : Polynomial ℂ →* ℝ :=
    ⟨⟨mahlerMeasure, mahlerMeasure_one⟩, mahlerMeasure_mul⟩
  have em : (∏ i, (p i).mahlerMeasure) = q.mahlerMeasure := (map_prod m p _).symm
  rw [Finset.prod_mul_distrib, ← bit_sum, em, ← norm_prod, ← eval_prod, two_mul, bit_add, mul_assoc]
  have hqd : (q.natDegree : ℝ) ≤ d :=
    le_trans (by exact_mod_cast natDegree_prod_le _ p) hd
  exact mul_le_mul (bit_mono hd)
    (he.trans (mul_le_mul_of_nonneg_right (bit_mono hqd) (norm_nonneg _)))
    q.mahlerMeasure_nonneg (bit_pos _).le

end Uni

variable {ι R S A : Type*} [CommRing R] [CommRing S] [CommRing A]

open MvPolynomial

/-- Restriction to the line x + t y, over a specified map. -/
def ray (f : R →+* S) (x y : ι → S) : MvPolynomial ι R →+* Polynomial S :=
  eval₂Hom (Polynomial.C.comp f)
    (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X)

lemma ray_C (f : R →+* S) (x y : ι → S) (r : R) :
    ray f x y (C r) = Polynomial.C (f r) := by simp [ray]

lemma ray_X (f : R →+* S) (x y : ι → S) (i : ι) :
    ray f x y (X i) = Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X := by simp [ray]

lemma hom_ray (f : R →+* S) (x y : ι → S) (g : Polynomial S →+* A) (p : MvPolynomial ι R) :
    g (ray f x y p) = eval₂Hom (g.comp (Polynomial.C.comp f))
      (fun i => g (Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X)) p := by
  refine RingHom.congr_fun (f := g.comp (ray f x y)) ?_ p
  apply ringHom_ext
  · simp [ray_C]
  · simp [ray_X]

lemma eval_ray (f : R →+* S) (x y : ι → S) (p : MvPolynomial ι R) (t : S) :
    (ray f x y p).eval t = eval₂Hom f (fun i => x i + y i * t) p := by
  refine RingHom.congr_fun (f := (Polynomial.evalRingHom t).comp (ray f x y)) ?_ p
  apply ringHom_ext
  · simp [ray_C]
  · simp [ray_X]

lemma map_ray (f : R →+* S) (x y : ι → S) (p : MvPolynomial ι R) (g : S →+* A) :
    (ray f x y p).map g = ray (g.comp f) (g ∘ x) (g ∘ y) p := by
  refine RingHom.congr_fun (f := (Polynomial.mapRingHom g).comp (ray f x y)) ?_ p
  apply ringHom_ext
  · simp [ray_C]
  · simp [ray_X]

open Shared.LinearNormalization in
lemma ray_algebraMap [Algebra R S] (x : ι → S) (y : ι → R) (p : MvPolynomial ι R) :
    ray (algebraMap R S) x (algebraMap R S ∘ y) p = line p x y :=
  rfl

lemma degree_map_le (f : R →+* S) (p : MvPolynomial ι R) :
    (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

lemma ray_map (f : R →+* S) (g : S →+* A) (x y : ι → A) (p : MvPolynomial ι R) :
    ray g x y (map f p) = ray (g.comp f) x y p := eval₂Hom_map_hom ..

lemma degree_ray_le (f : R →+* S) (x y : ι → S) (p : MvPolynomial ι R) :
    (ray f x y p).natDegree ≤ p.totalDegree := by
  rw [← RingHom.id_comp f, ← ray_map]
  exact (Shared.LinearNormalization.natDegree_line_le (map f p) x y).trans (degree_map_le _ _)

/-- Closed polydisc of radius 2^r. -/
def Disc (z : ι → ℂ) (r : ℝ) (x : ι → ℂ) : Prop :=
  ∀ i, ‖x i - z i‖ ≤ ((2 : ℝ) ^ (r : ℝ))

def Short (r : ℝ) (x : ι → ℂ) : Prop := ∀ i, ‖x i‖ ≤ ((2 : ℝ) ^ (r : ℝ))

def Bound (f : R →+* ℂ) (p : MvPolynomial ι R) (z : ι → ℂ) (r a : ℝ) : Prop :=
  ∀ x, Disc z r x → ‖eval₂Hom f x p‖ ≤ ((2 : ℝ) ^ (a : ℝ))

/-- Unit polydisc. -/
abbrev Small (f : R →+* ℂ) (p : MvPolynomial ι R) (a : ℝ) : Prop :=
  Bound f p 0 0 a

variable {f : R →+* ℂ} {p : MvPolynomial ι R} {z x : ι → ℂ} {r s a b : ℝ}

lemma Short.mono (h : Short r x) (hrs : r ≤ s) : Short s x := fun i => up (h i) hrs

lemma Disc.mono (h : Disc z r x) (hrs : r ≤ s) : Disc z s x := fun i => up (h i) hrs

lemma disc_self (z : ι → ℂ) (r) : Disc z r z := fun _ => by
  rw [sub_self, norm_zero]; positivity

lemma disc_zero : Disc 0 r x ↔ Short r x := by simp [Disc, Short]

lemma Disc.short (h : Disc z r x) (hz : Short s z) (hrs : r ≤ s) : Short (s+1) x :=
  fun i => by simpa using bitadd (up (h i) hrs) (hz i)

lemma Bound.mono (h : Bound f p z r a) (hab : a ≤ b) : Bound f p z r b :=
  fun _ hy => up (h _ hy) hab

lemma Bound.sub (h : Bound f p z r a) (hs : s ≤ r) : Bound f p z s a :=
  fun _ hy => h _ (hy.mono hs)

lemma Bound.center (h : Bound f p z r a) : ‖eval₂Hom f z p‖ ≤ ((2 : ℝ) ^ (a : ℝ)) :=
  h _ (disc_self _ _)

lemma Bound.on_ray (h : Bound f p z r a) {v : ι → ℂ} (hv : ∀ i, ‖v i‖ ≤ 1) :
    Uni.Bound (ray f z v p) r a := by
  intro t ht
  rw [eval_ray]
  exact h _ (fun i => by
    simpa [norm_mul] using mul_le_mul (hv i) ht (norm_nonneg _) zero_le_one)

lemma Disc.ray (h : Disc z s x) :
    ∃ (v : ι → ℂ) (t : ℂ), (∀ i, ‖v i‖ ≤ 1) ∧ ‖t‖ ≤ ((2 : ℝ) ^ (s : ℝ)) ∧
      x = fun i => z i + v i * t := by
  let t : ℂ := (((2 : ℝ) ^ (s : ℝ)) : ℝ)
  have nt : ‖t‖ = ((2 : ℝ) ^ (s : ℝ)) := Complex.norm_of_nonneg (bit_pos _).le
  have t0 : t ≠ 0 := norm_pos_iff.mp (nt.symm ▸ bit_pos _)
  refine ⟨fun i => (x i - z i) / t, t, fun i => ?_, nt.le, ?_⟩
  · rw [norm_div, nt]
    exact (div_le_one (bit_pos _)).mpr (h i)
  · funext
    rw [div_mul_cancel₀ _ t0, add_sub_cancel]

lemma Bound.dilate (h : Bound f p z r a) (hrs : r ≤ s) :
    Bound f p z s (a + (1+s-r)*p.totalDegree) := by
  intro x hx
  obtain ⟨v, t, hv, ht, rfl⟩ := hx.ray
  rw [← eval_ray]
  refine up ((h.on_ray hv).dilate hrs _ ht) ?_
  have hd := (Nat.cast_le (α := ℝ)).mpr (degree_ray_le f z v p)
  have hr : 0 ≤ 1+s-r := by linarith
  linear_combination (1+s-r) * hd

lemma Bound.diff (h : Bound f p z r a) (hs : s ≤ r) (hx : Disc z s x) :
    ‖eval₂Hom f x p - eval₂Hom f z p‖ ≤ ((2 : ℝ) ^ (a + p.totalDegree + (s-r) : ℝ)) := by
  obtain ⟨v, t, hv, ht, rfl⟩ := hx.ray
  have he := (h.on_ray hv).diff hs ht
  simp only [eval_ray, mul_zero, add_zero] at he
  refine up he ?_
  linarith [(Nat.cast_le (α := ℝ)).mpr (degree_ray_le f z v p)]

lemma Bound.three {t} (h : Bound f p z r a) (k : Bound f p z s b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Bound f p z (t*r + (1-t)*s) (t*a + (1-t)*b + p.totalDegree) := by
  intro x hx
  obtain ⟨v, u, hv, hu, rfl⟩ := hx.ray
  rw [← eval_ray]
  refine up ((h.on_ray hv).three (k.on_ray hv) ht ht' _ hu) ?_
  linarith [(Nat.cast_le (α := ℝ)).mpr (degree_ray_le f z v p)]

lemma Bound.eval_short (h : Small f p a) (hx : Short r x) (hr : 0 ≤ r) :
    ‖eval₂Hom f x p‖ ≤ ((2 : ℝ) ^ (a + (1+r)*p.totalDegree : ℝ)) := by
  simpa only [sub_zero] using h.dilate hr _ (disc_zero.mpr hx)

lemma Bound.at_short (h : Small f p a) (hz : Short r z) (hr : 0 ≤ r) :
    Bound f p z 0 (a + (2+r)*p.totalDegree) := by
  intro x hx
  rw [show 2+r = 1+(r+1) by ring]
  exact h.eval_short (hx.short hz hr) (by positivity)

lemma Bound.coeff (h : Small f p a) (m : ι →₀ ℕ) :
    ‖f (coeff m p)‖ ≤ ((2 : ℝ) ^ (a : ℝ)) := by
  obtain ⟨x, hx, he⟩ := (map f p).exists_root_norm_ge_coeff m (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  rw [coeff_map_apply, eval_map] at he
  refine he.trans (h _ (disc_zero.mpr ?_))
  intro i; simpa using (hx i).norm_eq_one.le

lemma card_supp [Finite ι] (p : MvPolynomial ι R) :
    (p.support.card : ℝ) ≤ ((2 : ℝ) ^ (Nat.card ι * p.totalDegree : ℝ)) := by
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, mul_comm, ← bit_pow]
  exact ((Nat.cast_le (α := ℝ)).mpr (card_support_le p)).trans (by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (card_d _) _)

lemma bound_of_coeff [Finite ι]
    (h : ∀ m ∈ p.support, ‖f (coeff m p)‖ ≤ ((2 : ℝ) ^ (a - r*m.degree : ℝ))) :
    Bound f p 0 r (Nat.card ι * p.totalDegree + a) := by
  intro x hx
  rw [disc_zero] at hx
  conv_lhs => rw [p.as_sum, map_sum]
  refine bitsum (card_supp _) (fun m hm => ?_)
  rw [eval₂Hom_monomial]
  have hm' : ‖m.prod (fun i n => x i ^ n)‖ ≤ ((2 : ℝ) ^ (r*m.degree : ℝ)) := by
    rw [Finsupp.degree_apply, Nat.cast_sum, Finset.mul_sum]
    exact bitprod (fun i _ => bitpow _ (hx i))
  simpa using bitmul (h _ hm) hm'

lemma small_of_coeff [Finite ι] (h : ∀ m, ‖f (coeff m p)‖ ≤ ((2 : ℝ) ^ (a : ℝ))) :
    Small f p (Nat.card ι * p.totalDegree + a) :=
  bound_of_coeff fun m _ => by simpa using h m

section Sync
variable [Fintype I]

lemma sync_coord (p : I → MvPolynomial ι R) (x : I → ι → ℂ)
    (hx : ∀ i, Disc z r (x i)) (c : ι) :
    ∃ y : I → ι → ℂ, (∀ i, Disc z r (y i)) ∧
      (∀ i k, y i c = y k c) ∧ (∀ i j, j ≠ c → y i j = x i j) ∧
      (∏ i, ‖eval₂Hom f (x i) (p i)‖) ≤
        ((2 : ℝ) ^ (2 * ∑ i, ((p i).totalDegree : ℝ) : ℝ)) * (∏ i, ‖eval₂Hom f (y i) (p i)‖) := by
  classical
  let u i := Function.update (x i) c (z c)
  let a : ℂ := (((2 : ℝ) ^ (r : ℝ)) : ℝ)
  have na : ‖a‖ = ((2 : ℝ) ^ (r : ℝ)) := Complex.norm_of_nonneg (bit_pos _).le
  have a0 : a ≠ 0 := norm_pos_iff.mp (na.symm ▸ bit_pos _)
  let v j := if j = c then a else (0:ℂ)
  let t i := (x i c - z c) / a
  have ht i : ‖t i‖ ≤ 1 := by
    rw [norm_div, na, div_le_one (bit_pos _)]
    exact hx i c
  have e i : (fun j => u i j + v j * t i) = x i := by
    funext j
    by_cases h : j = c
    · simp [u, v, t, h, mul_div_cancel₀ _ a0]
    · simp [u, v, h]
  obtain ⟨w, hw, he⟩ := Uni.sync (fun i => ray f (u i) v (p i)) t ht _
    (Finset.sum_le_sum (fun i _ => (Nat.cast_le (α := ℝ)).mpr (degree_ray_le ..)))
  simp only [eval_ray, e] at he
  refine ⟨fun i j => u i j + v j * w, ?_, by simp [u], ?_, he⟩
  · intro i j
    by_cases h : j = c
    · simpa [u, v, h, norm_mul, na] using mul_le_mul_of_nonneg_left hw (bit_pos r).le
    · simpa [u, v, h] using hx i j
  · intro i j h
    simp [u, v, h]

lemma factors_eval_aux (p : I → MvPolynomial ι R)
    (h : Bound f (∏ i, p i) z r a)
    (s : Finset ι) (x : I → ι → ℂ) (hx : ∀ i, Disc z r (x i))
    (hs : ∀ i k j, j ∉ s → x i j = x k j) :
    (∏ i, ‖eval₂Hom f (x i) (p i)‖) ≤
      ((2 : ℝ) ^ (a + 2 * s.card * ∑ i, ((p i).totalDegree : ℝ) : ℝ)) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
      have : ∃ y, Disc z r y ∧ x = fun _ => y := by
        rcases isEmpty_or_nonempty I with he|⟨⟨i⟩⟩
        · exact ⟨z, disc_self _ _, Subsingleton.elim ..⟩
        · exact ⟨x i, hx i, funext (fun k => funext (fun j => hs k i j (by simp)))⟩
      obtain ⟨y, hy, rfl⟩ := this
      simpa [norm_prod] using h y hy
  | @insert c s hc ih =>
      obtain ⟨y, hy, syn, out, he⟩ := sync_coord (f := f) p x hx c
      have hs' (i k : I) (j) (hj : j ∉ s) : y i j = y k j := by
        by_cases hj' : j = c
        · rw [hj', syn i k]
        · rw [out i j hj', out k j hj', hs i k j (by simp [hj, hj'])]
      refine (he.trans (mul_le_mul_of_nonneg_left (ih y hy hs') (bit_pos _).le)).trans ?_
      rw [← bit_add, Finset.card_insert_of_notMem hc]
      push_cast
      apply bit_mono
      exact le_of_eq (by ring)

lemma factors_eval [Finite ι] (p : I → MvPolynomial ι R)
    (h : Bound f (∏ i, p i) z r a)
    (x : I → ι → ℂ) (hx : ∀ i, Disc z r (x i)) :
    (∏ i, ‖eval₂Hom f (x i) (p i)‖) ≤
      ((2 : ℝ) ^ (a + 2 * Nat.card ι * ∑ i, ((p i).totalDegree : ℝ) : ℝ)) := by
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact factors_eval_aux p h _ x hx (by simp)
end Sync

structure Sharp (f : R →+* ℂ) (p : MvPolynomial ι R) (z : ι → ℂ) (r a : ℝ) : Prop where
  bound : Bound f p z r a
  attain : ∃ x, Disc z r x ∧ ((2 : ℝ) ^ (a : ℝ)) ≤ ‖eval₂Hom f x p‖

lemma exists_sharp (hf : Function.Injective f) (hp : p ≠ 0) (z : ι → ℂ) (r : ℝ) :
    ∃ a, Sharp f p z r a := by
  let D (i) := Metric.closedBall (z i) ((2 : ℝ) ^ (r : ℝ))
  let g (x : ι → ℂ) := eval₂Hom f x p
  have cg : Continuous g := by
    simpa only [eval_map] using! (map f p).continuous_eval
  have comp : IsCompact {x | Disc z r x} := by
    simp only [Disc, ← dist_eq_norm_sub, ← Metric.mem_closedBall]
    exact isCompact_pi_infinite (fun _ => isCompact_closedBall ..)
  obtain ⟨x, hx, mx⟩ := comp.exists_isMaxOn ⟨z, disc_self _ _⟩ cg.norm.continuousOn
  have pos : 0 < ‖g x‖ := by
    by_contra! hn
    apply hp
    apply map_injective f hf
    rw [map_zero]
    apply MvPolynomial.funext_set D
    · exact fun i => infinite_of_mem_nhds (z i) (Metric.closedBall_mem_nhds _ (bit_pos _))
    · intro y hy
      rw [map_zero, eval_map]
      exact norm_le_zero_iff.mp ((mx (show Disc z r y from fun i =>
        by rw [← dist_eq_norm_sub]; exact hy i (Set.mem_univ i))).trans hn)
  have eq := Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) pos
  exact ⟨_, fun y hy => (mx hy).trans_eq eq.symm, x, hx, eq.le⟩

lemma Sharp.le (h : Sharp f p z r a) (hb : Bound f p z r b) : a ≤ b := by
  obtain ⟨x, hx, he⟩ := h.attain
  exact le_bit_iff.mp (he.trans (hb x hx))

lemma sum_sharp [Fintype I] [Finite ι] (p : I → MvPolynomial ι R) {c : I → ℝ}
    (h : ∀ i, Sharp f (p i) z r (c i))
    (hb : Bound f (∏ i, p i) z r a) :
    (∑ i, c i) ≤ a + 2 * Nat.card ι * ∑ i, ((p i).totalDegree : ℝ) := by
  choose x hx he using fun i => (h i).attain
  rw [← le_bit_iff, bit_sum]
  exact (Finset.prod_le_prod₀ (fun _ _ => (bit_pos _).le) (fun i _ => he i)).trans
    (factors_eval p hb x hx)

/-! ## Selecting a small integral factor -/

abbrev ic : ℤ →+* ℂ := Int.castRingHom ℂ

lemma degree_prod [IsDomain R] (p : I → MvPolynomial ι R) (hp : ∀ i, p i ≠ 0) (s : Finset I) :
    (∏ i ∈ s, p i).totalDegree = ∑ i ∈ s, (p i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, totalDegree_mul_of_isDomain (hp _)
        (Finset.prod_ne_zero_iff.mpr (fun _ _ => hp _)), ih]

lemma unit_degree [IsDomain R] (u : (MvPolynomial ι R)ˣ) :
    (u : MvPolynomial ι R).totalDegree = 0 := by
  have h := totalDegree_mul_of_isDomain u.ne_zero (u⁻¹).ne_zero
  simp at h
  omega

lemma factors (p : MvPolynomial ι ℤ) (hp : p ≠ 0) :
    ∃ (n : ℕ) (q : Fin n → MvPolynomial ι ℤ), p = ∏ i, q i ∧
      (∀ i, q i ≠ 0) ∧ (∀ i, 0 < (q i).totalDegree → Prime (q i)) := by
  obtain ⟨s, hs, u, e⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp
  let l := (u : MvPolynomial ι ℤ) :: s.toList
  have H (i) : l.get i = u ∨ Prime (l.get i) := by
    rcases List.mem_cons.mp (List.get_mem l i) with h|h
    · exact .inl h
    · exact .inr (hs _ (Multiset.mem_toList.mp h))
  refine ⟨_, l.get, ?_, fun i => ?_, fun i => ?_⟩
  · rw [← List.prod_ofFn, List.ofFn_get]
    simpa [l, mul_comm] using e.symm
  · rcases H i with h|h
    · exact h.symm ▸ u.ne_zero
    · exact h.ne_zero
  · rcases H i with h|h
    · rw [h, unit_degree]
      exact fun h => (lt_irrefl _ h).elim
    · exact fun _ => h

lemma Bound.small_int_nonneg {p : MvPolynomial ι ℤ} (h : Small ic p a) (hp : p ≠ 0) : 0 ≤ a := by
  obtain ⟨m, hm⟩ := support_nonempty.mpr hp
  have h1 : 1 ≤ |MvPolynomial.coeff m p| := by
    have : 0 < |MvPolynomial.coeff m p| := abs_pos.mpr (mem_support_iff.mp hm)
    omega
  rw [← le_bit_iff, Real.rpow_zero]
  refine le_trans ?_ (h.coeff m)
  simp only [ic, Int.coe_castRingHom, Complex.norm_intCast]
  exact_mod_cast h1

lemma Bound.int_low {p : MvPolynomial ι ℤ} {S : ℝ}
    (h : Bound ic p z (-S) b) (hp : p ≠ 0) (hS : 1 ≤ S) (hz : Short S z) :
    -(5*S*p.totalDegree) ≤ b := by
  have h' : Small ic p (b + (1+(S+1)- -S)*p.totalDegree) := by
    intro x hx
    rw [disc_zero] at hx
    exact h.dilate (s := S+1) (by linarith) x
      (fun i => bitsub ((hx.mono (show 0 ≤ S by linarith)) i) (hz i))
  have hd := h'.small_int_nonneg hp
  nlinarith [Nat.cast_nonneg (α := ℝ) p.totalDegree]

/-- Input to an extraction recurrence step. -/
structure ExtractIn (D P S m : ℝ) (z : ι → ℂ) (p : MvPolynomial ι ℤ) : Prop where
  ne : p ≠ 0
  degree : (p.totalDegree : ℝ) ≤ D*m
  unit : Small ic p (D*m*P)
  ball : Bound ic p z (-S) (-(m*S/D))

structure Fitted (D P S : ℝ) (z : ι → ℂ) (q : MvPolynomial ι ℤ) : Prop where
  prime : Prime q
  pos : 0 < q.totalDegree
  unit : Small ic q (D^10 * q.totalDegree * P)
  ball : Bound ic q z (-S) (-(q.totalDegree * S / D^3))

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
lemma fit [Finite ι] {D P S m : ℝ} {p : MvPolynomial ι ℤ}
    (hd : 1000 ≤ D) (hn : (Nat.card ι : ℝ) ≤ D)
    (hp : 1 ≤ P) (hs : D^100 * P ≤ S) (hm : 1 ≤ m)
    (hz : Short S z) (h : ExtractIn D P S m z p) :
    ∃ q, Fitted D P S z q := by
  obtain ⟨n, q, rfl, qne, qpr⟩ := factors _ h.ne
  let d (i) := ((q i).totalDegree : ℝ)
  choose u hu using fun i => exists_sharp (f := ic) Int.cast_injective (qne i) 0 0
  choose v hv using fun i => exists_sharp (f := ic) Int.cast_injective (qne i) z (-S)
  have hd' : ∑ i, d i ≤ D*m := by
    simpa only [d, degree_prod q qne, Nat.cast_sum] using h.degree
  let w := S / (P * D^6)
  obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, w * u i + v i < -(d i * S / D^3) := by
    apply Finset.exists_lt_of_sum_lt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.sum_div,
      ← Finset.sum_mul]
    refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left (sum_sharp q hu h.unit)
      (show 0 ≤ w by exact (let waa := stack (S * (P * D ^ 6)⁻¹) (@Pack.Slots.nil 4);
            let wab := Pack.Env.mk 4 (Pack.up 4 1) waa;
            let wac := @RealTerm.zero;
            let wad := @RealTerm.weaken wac P (@chainSW wac 1 P @Rules.one_rule hp);
            Classical.byContradiction (fun hB102 => endW (sumW (testLT (minusW (start waa)) (Pack.zeroP wab)
                (@Asym.realNLe 0 (S / (P * D ^ 6)) hB102)) (testLE (Pack.zeroM wab) (plusW (start waa))
                ((((((@Rules.mul_rules true S ((P * D ^ 6)⁻¹)).2).2).2).2).1 (@chainWW wac (D ^ 100 * P) S
                ((((((@Rules.mul_rules true (D ^ 100) P).2).2).2).2).1 ((@Rules.powEvenRules D 100 (@Rules.powEven
                50)).1) wad) hs) (((((@Rules.inv_rules true (P * D ^ 6)).2).2).2).1 ((((((@Rules.mul_rules true P (D
                ^ 6)).2).2).2).2).1 wad ((@Rules.powEvenRules D 6 (@Rules.powEven 3)).1)))))) rfl)))) (sum_sharp q
                hv h.ball)) ?_
    have hdn : 0 ≤ ∑ i, d i := Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
    exact (let waa := @Rules.L true (D ^ 6);
          let wab := @Rules.Scale.K true 2 1;
          let wac := @Rules.L true ((Nat.cast (Nat.card ι) : ℝ));
          let wad := @Rules.L true (D⁻¹);
          let wae := @Rules.L true (m * S);
          let waf := @Rules.L true (P * D ^ 6);
          let wag := @Rules.L true (2 * (Nat.cast (Nat.card ι) : ℝ));
          let wah := @Rules.L true (2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q i).totalDegree : ℝ));
          let wai := @Rules.L true (m * S * D⁻¹);
          let waj := @Rules.L true ((P * D ^ 6)⁻¹);
          let wak := @Rules.L true S;
          let wal := @Rules.L true (∑ i, (Nat.cast (q i).totalDegree : ℝ));
          let wam := @Rules.L true (D * m * P + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q i).totalDegree :
              ℝ));
          let wan := @Rules.L true (S * (P * D ^ 6)⁻¹);
          let wao := @Rules.L true (S / (P * D ^ 6) * (D * m * P + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast
              (q i).totalDegree : ℝ)));
          let wap := @Rules.L true m;
          let waq := @Rules.L true D;
          let war := @Rules.L true (D * m);
          let was := @Rules.L true P;
          let wat := @Rules.Scale.K true 5 1;
          let wau := @Rules.Scale.K true 125 1;
          let wav := @Rules.Scale.K true 1000 1;
          let waw := @Rules.L true 2;
          let wax := @Rules.L true 1;
          let way := @Rules.L true 1000;
          let waz := stack waa (stack wab (stack wac (stack wad (stack wae (stack waf (stack wag (stack wah (stack
              wai (stack waj (stack wak (stack wal (stack wam (stack wan (stack wao (stack wap (stack waq (stack war
              (stack was (stack wat (stack wau (stack wav (stack waw (stack wax (stack 1 (stack way (@Pack.Slots.nil
              108304))))))))))))))))))))))))));
          let waA := step (start waz);
          let waB := step (step waA);
          let waC := step (step waB);
          let waD := step (step waC);
          let waE := step (step waD);
          let waF := step (step waE);
          let waG := step (step waF);
          let waH := step (step waG);
          let waI := step (step waH);
          let waJ := @RealTerm.zero;
          let waK := @Pack.Slots.nil 12;
          let waL := stack wap (stack waq (stack war waK));
          let waM := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) waL;
          let waN := step (start waL);
          let waO := Pack.zeroM waM;
          let waP := @Pack.Slots.nil 20;
          let waQ := stack wab (stack wau (stack wav waP));
          let waR := Pack.Env.mk 20 (Pack.up 20 (Pack.up 20 (Pack.up 20 1))) waQ;
          let waS := step (start waQ);
          let waT := Pack.zeroM waR;
          let waU := @Rules.one_rule;
          let waV := @Rules.Scale.linear waw 1 false 1 0 @Rules.Scale.logTwo;
          let waW := @RealTerm.eqGe waw 1 waV;
          let waX := @chainSW waJ 1 waw waU waW;
          let waY := @Rules.Scale.K2 true;
          let waZ := @RealTerm.eqGe wab waw waY;
          let wba := stack wat (stack wau (@Pack.Slots.nil 16));
          let wbb := Pack.Env.mk 16 (Pack.up 16 (Pack.up 16 1)) wba;
          let wbc := step (start wba);
          let wbd := stack wat (stack waw (@Pack.Slots.nil 3400));
          let wbe := Pack.Env.mk 3400 (Pack.up 3400 (Pack.up 3400 1)) wbd;
          let wbf := step (start wbd);
          let wbg := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
          let wbh := @Rules.Scale.Kpower true 125 3 5 rfl;
          let wbi := @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl;
          let wbj := @Rules.Scale.nat 1000;
          let wbk := @Rules.Scale.liftUnit true 1000 false 1000 1 wbj;
          let wbl := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
          let wbm := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) wbl;
          let wbn := step (start wbl);
          let wbo := endLT (Pack.zeroP wbm) (minusW (start wbl)) 0 (sumW (mulW 999 (testLT (Pack.zeroM wbm) (plusW
              wbn) waU)) (testRev (sM 1000 (minusW wbn)) (plusW (start wbl)) (@Rules.Scale.linear 1000 1 false 1000
              0 wbj))) rfl;
          let wbp := @liftLe true 1000 D hd wbo;
          let wbq := @chainSW waJ way waq (@chainSW waJ wav way (endLT (Pack.zeroP waR) (minusW (step waS)) 0 (sumW
              (mulW 2 (testLT waT (plusW (start waQ)) (@chainSW waJ waw wab waX waZ))) (sumW (testLE waT (plusW waS)
              (@RealTerm.weaken waJ wau (endLT (Pack.zeroP wbb) (minusW wbc) 0 (sumW (mulW 2 (testLT (Pack.zeroM
              wbb) (plusW (start wba)) (endLT (Pack.zeroP wbe) (minusW (start wbd)) 255 (sumW (mulW 593 (testLT
              (Pack.zeroM wbe) (plusW wbf) waX)) (testLE (sM 594 (minusW wbf)) (sP 256 (plusW (start wbd))) wbg))
              rfl))) (testRev (sM 3 (minusW (start wba))) (plusW wbc) wbh)) rfl))) (testRev (aM (sM 3 (minusW (start
              waQ))) (minusW waS)) (plusW (step waS)) wbi))) rfl) (@RealTerm.eqGe way wav wbk)) wbp;
          let wbr := @Rules.log_one_rule true;
          let wbs := @RealTerm.eqGe wax waJ wbr;
          let wbt := @liftLe true 1 m hm waU;
          let wbu := @Rules.mul_rules true D m;
          let wbv := @chainSW waJ 1000 D wbo hd;
          let wbw := @chainSW waJ 1 m waU hm;
          let wbx := wbu.1 wbv wbw;
          let wby := wbu.2.2.2.2.2.2.2.2.2.2.1 wbx;
          let wbz := @Rules.weak_le true (∑ i, (Nat.cast (q i).totalDegree : ℝ)) (D * m) hd' hdn (@RealTerm.weaken
              waJ war (endLT (Pack.zeroP waM) (minusW (step waN)) 0 (sumW (testLT waO (plusW waN) wbq) (sumW (testLE
              waO (plusW (start waL)) (@chainWW waJ wax wap wbs wbt)) (testRev (aM (minusW waN) (minusW (start
              waL))) (plusW (step waN)) wby))) rfl));
          let wbA := Pack.zeroM (Pack.Env.mk 108304 (Pack.up 108304 (Pack.up 108304 (Pack.up 108304 (Pack.up 108304
              (Pack.up 108304 (Pack.up 108304 (Pack.up 108304 (Pack.up 108304 (Pack.up 108304 (Pack.up 108304
              (Pack.up 108304 (Pack.up 108304 (Pack.up 108304 (Pack.up 108304 (Pack.up 108304 (Pack.up 108304
              (Pack.up 108304 (Pack.up 108304 (Pack.up 108304 (Pack.up 108304 (Pack.up 108304 (Pack.up 108304
              (Pack.up 108304 (Pack.up 108304 (Pack.up 108304 (Pack.up 108304 1)))))))))))))))))))))))))) waz);
          let wbB := step (step waI);
          let wbC := step (step wbB);
          let wbD := step (step wbC);
          let wbE := plusW (step wbC);
          let wbF := @Rules.inv_rules true (P * D ^ 6);
          let wbG := plusW (step waH);
          let wbH := @Rules.inv_rules true D;
          let wbI := minusW (step wbC);
          let wbJ := (@Rules.npowLit true D 6 rfl).2;
          let wbK := step (step wbD);
          let wbL := @liftLe true 1 P hp waU;
          let wbM := @Rules.mul_rules true P (D ^ 6);
          let wbN := @chainSW waJ 1 P waU hp;
          let wbO := wbM.1 wbN (wbJ.1 wbv);
          let wbP := wbM.2.2.2.2.2.2.2.2.2.2.1 wbO;
          let wbQ := @Rules.mul_rules true S ((P * D ^ 6)⁻¹);
          let wbR := @Rules.mul_rules true (D ^ 100) P;
          let wbS := (@Rules.npowLit true D 100 rfl).2;
          let wbT := wbR.1 (wbS.1 wbv) wbN;
          let wbU := @chainSW waJ (D ^ 100 * P) S wbT hs;
          let wbV := wbQ.1 wbU (wbF.2.1 wbO);
          let wbW := wbQ.2.2.2.2.2.2.2.2.2.2.1 wbV;
          let wbX := @Rules.mul_rules true (m * S) (D⁻¹);
          let wbY := @Rules.mul_rules true m S;
          let wbZ := wbY.1 wbw wbU;
          let wca := wbX.1 wbZ (wbH.2.1 wbv);
          let wcb := wbX.2.2.2.2.2.2.2.2.2.2.1 wca;
          let wcc := wbY.2.2.2.2.2.2.2.2.2.2.1 wbZ;
          let wcd := @Rules.mul_rules true (S / (P * D ^ 6)) (D * m * P + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i,
              (Nat.cast (q i).totalDegree : ℝ));
          let wce := stack (D * m * P) (stack (2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q i).totalDegree :
              ℝ)) (stack (D * m * P + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q i).totalDegree : ℝ))
              waK));
          let wcf := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wce;
          let wcg := step (start wce);
          let wch := Pack.zeroM wcf;
          let wci := @Rules.mul_rules true (D * m) P;
          let wcj := wci.1 wbx wbN;
          let wck := @Rules.mul_rules true (2 * (Nat.cast (Nat.card ι) : ℝ)) (∑ i, (Nat.cast (q i).totalDegree :
              ℝ));
          let wcl := stack ((Nat.cast (Nat.card ι) : ℝ)) (stack (2 * (Nat.cast (Nat.card ι) : ℝ)) waK);
          let wcm := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wcl;
          let wcn := Pack.zeroP wcm;
          let wco := step (start wcl);
          let wcp := Pack.zeroM wcm;
          let wcq := plusW (start wcl);
          let wcr := (@Rules.nat_rules (Nat.card ι)).1;
          let wcs := minusW (start wcl);
          let wct := @Rules.Scale.left 2 ((Nat.cast (Nat.card ι) : ℝ)) false 2 1 (@Rules.Scale.nat 2);
          let wcu := @Rules.Scale.linear (2 * (Nat.cast (Nat.card ι) : ℝ)) ((Nat.cast (Nat.card ι) : ℝ)) false 2 0
              wct;
          let wcv := testRev (sM 2 wcs) (plusW wco) wcu;
          let wcw := @Rules.add_rule (D * m * P) (2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q i).totalDegree
              : ℝ));
          let wcx := endLT (Pack.zeroP wcf) (minusW (step wcg)) 0 (sumW (testLT wch (plusW (start wce)) wcj) (sumW
              (testLE wch (plusW wcg) (wck.2.2.2.2.1 (endLE wcn (minusW wco) 0 (sumW (mulW 1 (testLE wcp wcq wcr))
              wcv) rfl) hdn)) (testRev (aM (minusW (start wce)) (minusW wcg)) (plusW (step wcg)) wcw))) rfl;
          let wcy := wcd.2.2.2.2.2.2.2.2.2.2.1 (wcd.1 wbV wcx);
          let wcz := @Rules.weak_le true ((Nat.cast (Nat.card ι) : ℝ)) D hn wcr (@RealTerm.weaken waJ waq wbq);
          let wcA := @Rules.Scale.lift true (2 * (Nat.cast (Nat.card ι) : ℝ)) ((Nat.cast (Nat.card ι) : ℝ)) false 2
              1 wct rfl;
          let wcB := ((((@Rules.mul_rules true (∑ i, (Nat.cast (q i).totalDegree : ℝ)) ((Nat.cast (Nat.card ι) :
              ℝ))).2).2).2).2;
          let wcC := stack ((∑ i, (Nat.cast (q i).totalDegree : ℝ)) * (Nat.cast (Nat.card ι) : ℝ)) (stack waa (stack
              wab (stack wad (stack wae (stack waf (stack wai (stack (D * m * P) (stack waj (stack wak (stack (2 *
              (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q i).totalDegree : ℝ)) (stack wam (stack wan (stack wao
              (stack (D * m * P + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q i).totalDegree : ℝ)) (stack
              wap (stack waq (stack was (stack wat (stack wau (stack wav (stack waw (stack wax (stack way (stack 1
              (@Pack.Slots.nil 42627112)))))))))))))))))))))))));
          let wcD := Pack.Env.mk 42627112 (Pack.up 42627112 (Pack.up 42627112 (Pack.up 42627112 (Pack.up 42627112
              (Pack.up 42627112 (Pack.up 42627112 (Pack.up 42627112 (Pack.up 42627112 (Pack.up 42627112 (Pack.up
              42627112 (Pack.up 42627112 (Pack.up 42627112 (Pack.up 42627112 (Pack.up 42627112 (Pack.up 42627112
              (Pack.up 42627112 (Pack.up 42627112 (Pack.up 42627112 (Pack.up 42627112 (Pack.up 42627112 (Pack.up
              42627112 (Pack.up 42627112 (Pack.up 42627112 (Pack.up 42627112 (Pack.up 42627112
              1))))))))))))))))))))))))) wcC;
          let wcE := Pack.zeroM wcD;
          let wcF := step (start wcC);
          let wcG := step (step wcF);
          let wcH := step (step wcG);
          let wcI := step (step wcH);
          let wcJ := step (step wcI);
          let wcK := step (step wcJ);
          let wcL := step (step wcK);
          let wcM := step (step wcL);
          let wcN := step (step wcM);
          let wcO := step (step wcN);
          let wcP := step (step wcO);
          let wcQ := step (step wcP);
          let wcR := plusW (step wcQ);
          let wcS := plusW (step wcM);
          let wcT := @Monomial.Proof.single (∑ i, (Nat.cast (q i).totalDegree : ℝ));
          let wcU := @Monomial.Proof.single (2 * (Nat.cast (Nat.card ι) : ℝ));
          let wcV := @Monomial.Proof.dist (∑ i, (Nat.cast (q i).totalDegree : ℝ)) (2 * (Nat.cast (Nat.card ι) : ℝ))
              (@RealTerm.scale 2 ((Nat.cast (Nat.card ι) : ℝ))) (2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q
              i).totalDegree : ℝ)) (@RealTerm.scale 2 ((∑ i, (Nat.cast (q i).totalDegree : ℝ)) * (Nat.cast (Nat.card
              ι) : ℝ))) (@Monomial.Proof.join ((∑ i, (Nat.cast (q i).totalDegree : ℝ)) * (2 * (Nat.cast (Nat.card ι)
              : ℝ))) (2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q i).totalDegree : ℝ)) ((∑ i, (Nat.cast (q
              i).totalDegree : ℝ)) * (2 * (Nat.cast (Nat.card ι) : ℝ) * 1)) (@Monomial.Proof.merge (∑ i, (Nat.cast
              (q i).totalDegree : ℝ)) (2 * (Nat.cast (Nat.card ι) : ℝ)) ((∑ i, (Nat.cast (q i).totalDegree : ℝ)) *
              1) (2 * (Nat.cast (Nat.card ι) : ℝ) * 1) ((∑ i, (Nat.cast (q i).totalDegree : ℝ)) * (2 * (Nat.cast
              (Nat.card ι) : ℝ) * 1)) wcT wcU (@Monomial.Proof.takeL (∑ i, (Nat.cast (q i).totalDegree : ℝ)) 1 (2 *
              (Nat.cast (Nat.card ι) : ℝ) * 1) (2 * (Nat.cast (Nat.card ι) : ℝ) * 1) (@Monomial.Proof.left (2 *
              (Nat.cast (Nat.card ι) : ℝ) * 1)))) (@Monomial.Proof.merge (2 * (Nat.cast (Nat.card ι) : ℝ)) (∑ i,
              (Nat.cast (q i).totalDegree : ℝ)) (2 * (Nat.cast (Nat.card ι) : ℝ) * 1) ((∑ i, (Nat.cast (q
              i).totalDegree : ℝ)) * 1) ((∑ i, (Nat.cast (q i).totalDegree : ℝ)) * (2 * (Nat.cast (Nat.card ι) : ℝ)
              * 1)) wcU wcT (@Monomial.Proof.takeR (∑ i, (Nat.cast (q i).totalDegree : ℝ)) (2 * (Nat.cast (Nat.card
              ι) : ℝ) * 1) 1 (2 * (Nat.cast (Nat.card ι) : ℝ) * 1) (@Monomial.Proof.right (2 * (Nat.cast (Nat.card
              ι) : ℝ) * 1))))) (@Monomial.Proof.scale (∑ i, (Nat.cast (q i).totalDegree : ℝ)) 2 ((Nat.cast (Nat.card
              ι) : ℝ)) ((∑ i, (Nat.cast (q i).totalDegree : ℝ)) * (Nat.cast (Nat.card ι) : ℝ)) (@Monomial.Proof.rfl'
              ((∑ i, (Nat.cast (q i).totalDegree : ℝ)) * (Nat.cast (Nat.card ι) : ℝ)))) wcu;
          let wcW := minusW (step wcP);
          let wcX := plusW (step wcL);
          let wcY := @RealTerm.scale 2 (D * m * P);
          let wcZ := @Rules.L true (D * m * P);
          let wda := stack waa (stack wab (stack wad (stack wae (stack wap (stack wcZ (stack waq (stack waf (stack
              war (stack was (stack wai (stack waj (stack wak (stack wat (stack wau (stack wav (stack waw (stack wam
              (stack wan (stack wao (stack way (stack 1 (@Pack.Slots.nil 33968))))))))))))))))))))));
          let wdb := step (start wda);
          let wdc := step (step wdb);
          let wdd := step (step wdc);
          let wde := step (step wdd);
          let wdf := step (step wde);
          let wdg := step (step wdf);
          let wdh := step (step wdg);
          let wdi := step (step wdh);
          let wdj := plusW (step wdi);
          let wdk := step (step wdi);
          let wdl := step (step wdk);
          let wdm := step (step wdl);
          let wdn := plusW (step wdd);
          let wdo := minusW (step wdi);
          let wdp := wck.2.2.2.2.2.2;
          let wdq := wdp.2.2.2.2;
          let wdr := @RealTerm.le (∑ i, (Nat.cast (q i).totalDegree : ℝ)) waJ;
          let wds := start (stack (D * m * P) (stack (2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q
              i).totalDegree : ℝ)) (stack (D * m * P + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q
              i).totalDegree : ℝ)) (@Pack.Slots.nil 24))));
          let wdt := step (step wds);
          let wdu := stack (@Rules.L true ((D ^ 3)⁻¹)) (stack (@Rules.L true ((∑ i, (Nat.cast (q i).totalDegree :
              ℝ)) * S)) (stack wab (stack wad (stack wae (stack (@Rules.L true ((∑ i, (Nat.cast (q i).totalDegree :
              ℝ)) * S * (D ^ 3)⁻¹)) (stack wap (stack waq (stack war (stack wai (stack (@Rules.L true (D ^ 3))
              (stack wak (stack wat (stack wal (stack wau (stack wav (stack waw (stack way (stack 1 (@Pack.Slots.nil
              41904)))))))))))))))))));
          let wdv := step (start wdu);
          let wdw := step (step wdv);
          let wdx := step (step wdw);
          let wdy := step (step wdx);
          let wdz := step (step wdy);
          let wdA := step (step wdz);
          let wdB := step (step wdA);
          let wdC := step (step wdB);
          let wdD := step (step wdC);
          let wdE := plusW (step wdC);
          let wdF := minusW (step wdC);
          let wdG := stack S (stack 1 (@Pack.Slots.nil 73786976294838206468));
          let wdH := step (start wdG);
          let wdI := @RealTerm.scale 18446744073709551616 1;
          let wdJ := stack wak (stack waw (stack wax (stack 1 (@Pack.Slots.nil 135948))));
          let wdK := step (start wdJ);
          let wdL := Pack.Env.mk 135948 (Pack.up 135948 (Pack.up 135948 (Pack.up 135948 (Pack.up 135948 1)))) wdJ;
          let wdM := step (step wdK);
          let wdN := @Rules.L true (D ^ 100 * P);
          let wdO := start (stack wak (stack wdN (stack 1 (@Pack.Slots.nil 127756))));
          let wdP := step (step wdO);
          let wdQ := @Rules.L true (D ^ 100);
          let wdR := stack was (stack wdQ (stack 1 (stack wdN (@Pack.Slots.nil 127884))));
          let wdS := step (start wdR);
          let wdT := step (step wdS);
          let wdU := start (stack waq (stack wdQ (stack 1 (@Pack.Slots.nil 561712))));
          let wdV := step (step wdU);
          let wdW := @Pack.Slots.nil 6124;
          let wdX := start (stack waq (stack way (stack 1 wdW)));
          let wdY := step (step wdX);
          let wdZ := start (stack wav (stack 1 (stack way wdW)));
          let wea := step (step wdZ);
          let web := start (stack wab (stack wau (stack wav (stack 1 (@Pack.Slots.nil 7660)))));
          let wec := step (step web);
          let wed := minusW (step wec);
          let wee := start (stack wat (stack wau (stack 1 (@Pack.Slots.nil 5612))));
          let wef := step (step wee);
          let weg := start (stack wat (stack waw (stack 1 (@Pack.Slots.nil 5776))));
          let weh := step (step weg);
          let wei := wbR.2.2.2.2.2.2.2.2.2.2.1 wbT;
          let wej := @liftLe true (D ^ 100 * P) S hs wbT;
          let wek := stack (m * S * D⁻¹) (stack ((∑ i, (Nat.cast (q i).totalDegree : ℝ)) * S * (D ^ 3)⁻¹) waP);
          let wel := Pack.Env.mk 20 (Pack.up 20 (Pack.up 20 1)) wek;
          let wem := step (start wek);
          let wen := stack wab (stack wac (stack wad (stack wae (stack wap (stack waq (stack war (stack was (stack
              wag (stack wdQ (stack wah (stack wdN (stack wai (stack (@Rules.L true (-(m * S / D))) (stack wak
              (stack wal (stack wat (stack wau (stack wav (stack waw (stack wax (stack way (stack 1 (@Pack.Slots.nil
              2987440)))))))))))))))))))))));
          let weo := step (start wen);
          let wep := step (step weo);
          let weq := step (step wep);
          let wer := step (step weq);
          let wes := step (step wer);
          let wet := step (step wes);
          let weu := step (step wet);
          let wev := step (step weu);
          let wew := Pack.zeroM (Pack.Env.mk 2987440 (Pack.up 2987440 (Pack.up 2987440 (Pack.up 2987440 (Pack.up
              2987440 (Pack.up 2987440 (Pack.up 2987440 (Pack.up 2987440 (Pack.up 2987440 (Pack.up 2987440 (Pack.up
              2987440 (Pack.up 2987440 (Pack.up 2987440 (Pack.up 2987440 (Pack.up 2987440 (Pack.up 2987440 (Pack.up
              2987440 (Pack.up 2987440 (Pack.up 2987440 (Pack.up 2987440 (Pack.up 2987440 (Pack.up 2987440 (Pack.up
              2987440 (Pack.up 2987440 1))))))))))))))))))))))) wen);
          let wex := step (step wev);
          let wey := step (step wex);
          let wez := step (step wey);
          let weA := plusW (start wen);
          let weB := stack (-(m * S / D)) (@Pack.Slots.nil 4);
          let weC := Pack.zeroP (Pack.Env.mk 4 (Pack.up 4 1) weB);
          let weD := stack (m * S * D⁻¹) (stack (-(m * S / D)) (@Pack.Slots.nil 8));
          let weE := step (start weD);
          let weF := Pack.zeroM (Pack.Env.mk 8 (Pack.up 8 (Pack.up 8 1)) weD);
          let weG := @Rules.neg_rule (m * S / D);
          let weH := start (stack (S / (P * D ^ 6) * (D * m * P + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast
              (q i).totalDegree : ℝ)) + (-(m * S / D) + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q
              i).totalDegree : ℝ))) (stack (-((∑ i, (Nat.cast (q i).totalDegree : ℝ)) * S / D ^ 3)) (stack (m * S *
              D⁻¹) (stack (-(m * S / D) + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q i).totalDegree : ℝ))
              (stack (S / (P * D ^ 6) * (D * m * P + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q
              i).totalDegree : ℝ))) (stack ((∑ i, (Nat.cast (q i).totalDegree : ℝ)) * S * (D ^ 3)⁻¹) (stack (2 *
              (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q i).totalDegree : ℝ)) (stack (-(m * S / D))
              (@Pack.Slots.nil 120)))))))));
          let weI := step (step weH);
          let weJ := step (step weI);
          let weK := step (step weJ);
          let weL := minusW (step weK);
          let weM := @Rules.neg_rule ((∑ i, (Nat.cast (q i).totalDegree : ℝ)) * S / D ^ 3);
          let weN := @Rules.add_rule (S / (P * D ^ 6) * (D * m * P + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i,
              (Nat.cast (q i).totalDegree : ℝ))) (-(m * S / D) + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q
              i).totalDegree : ℝ));
          let weO := @Rules.add_rule (-(m * S / D)) (2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q
              i).totalDegree : ℝ));
          let weP := stack (@Rules.L true ((∑ i, (Nat.cast (q i).totalDegree : ℝ)) * (Nat.cast (Nat.card ι) : ℝ)))
              (stack ((∑ i, (Nat.cast (q i).totalDegree : ℝ)) * (Nat.cast (Nat.card ι) : ℝ)) (stack wab (stack wad
              (stack wae (stack wap (stack waq (stack was (stack wdQ (stack wdN (stack wai (stack wak (stack wat
              (stack wau (stack (2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q i).totalDegree : ℝ)) (stack wav
              (stack waw (stack wax (stack way (stack 1 (@Pack.Slots.nil 1558323212))))))))))))))))))));
          let weQ := Pack.Env.mk 1558323212 (Pack.up 1558323212 (Pack.up 1558323212 (Pack.up 1558323212 (Pack.up
              1558323212 (Pack.up 1558323212 (Pack.up 1558323212 (Pack.up 1558323212 (Pack.up 1558323212 (Pack.up
              1558323212 (Pack.up 1558323212 (Pack.up 1558323212 (Pack.up 1558323212 (Pack.up 1558323212 (Pack.up
              1558323212 (Pack.up 1558323212 (Pack.up 1558323212 (Pack.up 1558323212 (Pack.up 1558323212 (Pack.up
              1558323212 (Pack.up 1558323212 1)))))))))))))))))))) weP;
          let weR := step (start weP);
          let weS := step (step weR);
          let weT := step (step weS);
          let weU := step (step weT);
          let weV := step (step weU);
          let weW := step (step weV);
          let weX := step (step weW);
          let weY := Pack.zeroM weQ;
          let weZ := step (step weX);
          let wfa := step (step weZ);
          let wfb := step (step wfa);
          let wfc := plusW (step weZ);
          let wfd := plusW (step weT);
          let wfe := minusW (step weZ);
          let wff := start (stack (S / (P * D ^ 6) * (D * m * P + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast
              (q i).totalDegree : ℝ)) + (-(m * S / D) + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q
              i).totalDegree : ℝ))) (stack ((∑ i, (Nat.cast (q i).totalDegree : ℝ)) * (Nat.cast (Nat.card ι) : ℝ))
              (stack (-((∑ i, (Nat.cast (q i).totalDegree : ℝ)) * S / D ^ 3)) (stack (m * S * D⁻¹) (stack (-(m * S /
              D) + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q i).totalDegree : ℝ)) (stack (S / (P * D ^ 6)
              * (D * m * P + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q i).totalDegree : ℝ))) (stack ((∑ i,
              (Nat.cast (q i).totalDegree : ℝ)) * S * (D ^ 3)⁻¹) (stack (2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i,
              (Nat.cast (q i).totalDegree : ℝ)) (stack (-(m * S / D)) (@Pack.Slots.nil 160))))))))));
          let wfg := step (step wff);
          let wfh := plusW (step wfg);
          let wfi := step (step wfg);
          let wfj := step (step wfi);
          let wfk := step (step wfj);
          let wfl := @RealTerm.le (2 * (Nat.cast (Nat.card ι) : ℝ)) waJ;
          Classical.byContradiction (fun hB3562 =>
          let wfm := @Asym.realNLt (S / (P * D ^ 6) * (D * m * P + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast
              (q i).totalDegree : ℝ)) + (-(m * S / D) + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q
              i).totalDegree : ℝ))) (-((∑ i, (Nat.cast (q i).totalDegree : ℝ)) * S / D ^ 3)) hB3562;
          @splitGuard (m * S * D⁻¹) (@RealTerm.scale 4 (S / (P * D ^ 6) * (D * m * P + 2 * (Nat.cast (Nat.card ι) :
              ℝ) * ∑ i, (Nat.cast (q i).totalDegree : ℝ)))) (fun hB1758 =>
          let wfn := @Rules.compareLe true false false 0 2 (m * S * D⁻¹) (S / (P * D ^ 6) * (D * m * P + 2 *
              (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q i).totalDegree : ℝ))) wca hB1758;
          let wfo := @RealTerm.notLe (D * m * P + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q i).totalDegree
              : ℝ)) wcY (@revLe (@RealTerm.le (D * m * P + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q
              i).totalDegree : ℝ)) wcY) wam (@RealTerm.add wcZ (@RealTerm.scale 1 waw)) (@Rules.compareLe true false
              false 0 1 (D * m * P + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q i).totalDegree : ℝ)) (D * m
              * P) wcx) (endLT (aP (plusW wdd) (sP 1 wdj)) (minusW wdk) 63 (sumW (sumW (sumW (sumW (mulW 2357
              (testLT (Pack.zeroM (Pack.Env.mk 33968 (Pack.up 33968 (Pack.up 33968 (Pack.up 33968 (Pack.up 33968
              (Pack.up 33968 (Pack.up 33968 (Pack.up 33968 (Pack.up 33968 (Pack.up 33968 (Pack.up 33968 (Pack.up
              33968 (Pack.up 33968 (Pack.up 33968 (Pack.up 33968 (Pack.up 33968 (Pack.up 33968 (Pack.up 33968
              (Pack.up 33968 (Pack.up 33968 (Pack.up 33968 (Pack.up 33968 (Pack.up 33968 1))))))))))))))))))))))
              wda)) (plusW wdm) waU)) (mulW 2357 (testRev (minusW wdm) wdj waV))) (sumW (mulW 63 (testEq (minusW
              wdg) (minusW wde) wbF.1)) (mulW 63 (testRev (nM wdn) (plusW (step wdb)) wbH.1)))) (sumW (sumW (mulW
              767 (testRev wdo (plusW wdb) waY)) (mulW 63 (testRev (sM 6 (minusW (step wdd))) (plusW (start wda))
              wbJ.2.1))) (sumW (mulW 255 (testRev (minusW wdi) (plusW (step wdl)) wbk)) (sumW (mulW 255 (testRev (aM
              (sM 3 (minusW wdb)) (minusW (step wdh))) (plusW wdi) wbi)) (mulW 255 (testRev (sM 3 (minusW wdh))
              (plusW (step wdh)) wbh)))))) (sumW (sumW (sumW (mulW 2 (testLE (sM 594 wdo) (sP 256 (plusW wdh)) wbg))
              (mulW 255 (testLE (minusW (step wdl)) wdn wbp))) (sumW (mulW 63 (testEq (minusW (step wde)) (aP wdn
              (plusW (step wdc))) wby)) (sumW (mulW 63 (testEq (minusW wdd) (aP (plusW (step wde)) (plusW wdf))
              (wci.2.2.2.2.2.2.2.2.2.2.1 wcj))) (mulW 63 (testRev (aM (minusW wdf) (minusW (start wda))) (plusW wde)
              wbP))))) (sumW (sumW (mulW 63 (testEq (minusW (step wdk)) (aP (plusW (step wdg)) (plusW wdg)) wbW))
              (mulW 63 (testRev (aM (minusW wdc) (minusW (step wdb))) (plusW (step wdf)) wcb))) (sumW (mulW 63
              (testRev (aM (minusW (step wdc)) (minusW (step wdg))) (plusW wdc) wcc)) (sumW (mulW 63 (testEq (minusW
              wdl) (aP (plusW (step wdk)) (plusW wdk)) wcy)) (mulW 63 (testLE (minusW (step wdf)) (aP (plusW wdl)
              (sP 2 wdj)) wfn))))))) rfl));
          let wfp := endLT (Pack.zeroP wcD) (minusW (start wcC)) 3 (sumW (sumW (sumW (sumW (mulW 2084351 (testLT wcE
              wcR waU)) (sumW (mulW 131071 (testRev wcE (plusW (step wcP)) wbr)) (mulW 3132927 (testRev (minusW
              (step wcQ)) (plusW wcP) waV)))) (sumW (mulW 1 (testEq (minusW (step wcL)) (aP (plusW wcI) (plusW (step
              wcJ))) wcw)) (sumW (mulW 65535 (testEq (minusW (step wcI)) (minusW wcH) wbF.1)) (mulW 65535 (testRev
              (nM wcS) (plusW wcG) wbH.1))))) (sumW (sumW (mulW 983039 (testRev (minusW wcP) (plusW (step wcF))
              waY)) (sumW (mulW 65535 (testRev (sM 6 (minusW (step wcM))) (plusW wcF) wbJ.2.1)) (mulW 1 (testEq
              (minusW (step wcJ)) (sP 2 (plusW (start wcC))) wcV)))) (sumW (mulW 327679 (testRev (minusW (step wcO))
              (plusW wcQ) wbk)) (sumW (mulW 327679 (testRev (aM (sM 3 (minusW (step wcF))) (minusW wcO)) (plusW
              (step wcO)) wbi)) (mulW 327679 (testRev (sM 3 (minusW (step wcN))) (plusW wcO) wbh)))))) (sumW (sumW
              (sumW (mulW 3839 (testLE (sM 594 (minusW wcP)) (sP 256 (plusW (step wcN))) wbg)) (sumW (mulW 327679
              (testLE (minusW wcQ) wcS wbp)) (mulW 65535 (testLE wcW (plusW wcN) wbL)))) (sumW (mulW 65535 (testLE
              wcW (plusW wcM) wbt)) (sumW (testLT (sM 65536 (minusW wcK)) (aP wcX (sP 1048576 wcR))
              (((@Rules.log_rules true (D * m * P + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q
              i).totalDegree : ℝ))).2).1 (@RealTerm.weaken waJ (D * m * P + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i,
              (Nat.cast (q i).totalDegree : ℝ)) wcx))) (mulW 65535 (testRev (aM (minusW wcN) (minusW wcF)) (plusW
              wcH) wbP))))) (sumW (sumW (mulW 65535 (testEq (minusW (step wcK)) (aP (plusW wcJ) (plusW (step wcI)))
              wbW)) (sumW (mulW 65535 (testRev (aM (minusW (step wcG)) (minusW wcG)) (plusW (step wcH)) wcb)) (mulW
              65535 (testRev (aM (minusW wcM) (minusW wcJ)) (plusW (step wcG)) wcc)))) (sumW (mulW 65535 (testEq
              (minusW wcL) (aP (plusW (step wcK)) (plusW wcK)) wcy)) (sumW (mulW 65535 (testLE (minusW (step wcH))
              (aP (plusW wcL) (sP 2 (plusW wcP))) wfn)) (testLT (sM 2 (minusW wcI)) wcX wfo)))))) rfl;
          let wfq := @RealTerm.notLe ((Nat.cast (Nat.card ι) : ℝ)) waJ (@revLe (@RealTerm.le ((Nat.cast (Nat.card ι)
              : ℝ)) waJ) ((∑ i, (Nat.cast (q i).totalDegree : ℝ)) * (Nat.cast (Nat.card ι) : ℝ)) waJ (wcB.2.1 hdn)
              wfp);
          endW (sumW (sumW (sumW (sumW (mulW 255 (testLE (minusW waF) (plusW waI) wbz)) (sumW (mulW 6625 (testLT wbA
              (plusW (step wbD)) waU)) (mulW 255 (testRev wbA (plusW wbD) wbr)))) (sumW (mulW 6625 (testRev (minusW
              (step wbD)) wbE waV)) (sumW (mulW 255 (testEq (minusW waE) (minusW waC) wbF.1)) (mulW 255 (testRev (nM
              wbG) (plusW waB) wbH.1))))) (sumW (sumW (mulW 2047 (testRev wbI (plusW waA) waY)) (sumW (mulW 255
              (testRev (sM 6 (minusW (step waH))) (plusW (start waz)) wbJ.2.1)) (mulW 767 (testRev (minusW wbC)
              (plusW wbK) wbk)))) (sumW (mulW 767 (testRev (aM (sM 3 (minusW waA)) (minusW (step wbB))) (plusW wbC)
              wbi)) (sumW (mulW 767 (testRev (sM 3 (minusW wbB)) (plusW (step wbB)) wbh)) (mulW 8 (testLE (sM 594
              wbI) (sP 256 (plusW wbB)) wbg)))))) (sumW (sumW (sumW (mulW 767 (testLE (minusW wbK) wbG wbp)) (sumW
              (mulW 255 (testLE (minusW wbD) (plusW (step waI)) wbL)) (mulW 255 (testEq (minusW waI) (aP wbG (plusW
              waH)) wby)))) (sumW (mulW 255 (testRev (aM (minusW (step waI)) (minusW (start waz))) (plusW waC) wbP))
              (sumW (mulW 255 (testEq (minusW waG) (aP (plusW (step waE)) (plusW waE)) wbW)) (mulW 255 (testRev (aM
              (minusW (step waB)) (minusW waB)) (plusW (step waD)) wcb))))) (sumW (sumW (mulW 255 (testRev (aM
              (minusW waH) (minusW (step waE))) (plusW (step waB)) wcc)) (sumW (mulW 255 (testEq (minusW (step waG))
              (aP (plusW waG) (plusW (step waF))) wcy)) (mulW 255 (testLE (minusW (step waA)) wbG wcz)))) (sumW
              (sumW (mulW 255 (testLE (minusW (step waD)) (aP (plusW (step waG)) (sP 2 wbE)) wfn)) (mulW 255 (testEq
              (minusW (step waC)) (aP (plusW (step waA)) (plusW waA)) (wcA.1 wfq)))) (sumW (mulW 255 (testEq (minusW
              waD) (aP (plusW (step waC)) (plusW waF)) (wdq.1 (wck.1 (endLT wcn (minusW wco) 0 (sumW (mulW 1 (testLT
              wcp wcq wfq)) wcv) rfl) (@RealTerm.notLe (∑ i, (Nat.cast (q i).totalDegree : ℝ)) waJ (@revLe wdr ((∑
              i, (Nat.cast (q i).totalDegree : ℝ)) * (Nat.cast (Nat.card ι) : ℝ)) waJ (@skipGuard wdr (@RealTerm.le
              waJ ((Nat.cast (Nat.card ι) : ℝ))) (@RealTerm.le ((∑ i, (Nat.cast (q i).totalDegree : ℝ)) * (Nat.cast
              (Nat.card ι) : ℝ)) waJ) wcB.2.2.1 wcr) wfp)))))) (mulW 255 (testLE (minusW (step waF)) (aP (plusW waD)
              (sP 1 wbE)) (@Rules.compareLe true false false 0 1 (D * m * P + 2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i,
              (Nat.cast (q i).totalDegree : ℝ)) (2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q i).totalDegree
              : ℝ)) wcx (endLE (plusW wdt) (sM 2 (minusW (step wds))) 0 (sumW (mulW 1 (testEq (minusW wdt) (aP
              (plusW wds) (plusW (step wds))) wcw)) (testLT (sM 2 (minusW wds)) (plusW wdt) wfo)) rfl))))))))) rfl)
              (fun hB3560 => @splitGuard (m * S * D⁻¹) (@RealTerm.scale 4 ((∑ i, (Nat.cast (q i).totalDegree : ℝ)) *
              S * (D ^ 3)⁻¹)) (fun hB2601 => endW (sumW (sumW (sumW (sumW (mulW 255 (testLE (minusW wdB) (plusW
              (step wdy)) wbz)) (mulW 2037 (testLT (Pack.zeroM (Pack.Env.mk 41904 (Pack.up 41904 (Pack.up 41904
              (Pack.up 41904 (Pack.up 41904 (Pack.up 41904 (Pack.up 41904 (Pack.up 41904 (Pack.up 41904 (Pack.up
              41904 (Pack.up 41904 (Pack.up 41904 (Pack.up 41904 (Pack.up 41904 (Pack.up 41904 (Pack.up 41904
              (Pack.up 41904 (Pack.up 41904 (Pack.up 41904 (Pack.up 41904 1))))))))))))))))))) wdu)) (plusW (step
              wdD)) waU))) (sumW (mulW 2037 (testRev (minusW (step wdD)) wdE waV)) (mulW 255 (testEq (minusW (start
              wdu)) (minusW (step wdz)) ((@Rules.inv_rules true (D ^ 3)).1))))) (sumW (sumW (mulW 255 (testRev (sM 3
              (minusW wdy)) (plusW (step wdz)) ((((@Rules.npowLit true D 3 rfl).2).2).1))) (mulW 255 (testRev (nM
              (plusW wdy)) (plusW wdw) wbH.1))) (sumW (mulW 767 (testRev wdF (plusW (step wdv)) waY)) (sumW (mulW
              255 (testRev (minusW wdC) (plusW wdD) wbk)) (mulW 255 (testRev (aM (sM 3 (minusW (step wdv))) (minusW
              (step wdB))) (plusW wdC) wbi)))))) (sumW (sumW (sumW (mulW 255 (testRev (sM 3 (minusW (step wdA)))
              (plusW (step wdB)) wbh)) (mulW 2 (testLE (sM 594 wdF) (sP 256 (plusW (step wdA))) wbg))) (sumW (mulW
              255 (testLE (minusW wdD) (plusW wdy) wbp)) (mulW 255 (testEq (minusW (step wdy)) (aP (plusW wdy)
              (plusW (step wdx))) wby)))) (sumW (sumW (mulW 255 (testRev (aM (minusW (step wdw)) (minusW wdw))
              (plusW wdz) wcb)) (mulW 255 (testRev (aM (minusW (step wdx)) (minusW wdA)) (plusW (step wdw)) wcc)))
              (sumW (mulW 255 (testLE (minusW wdv) (aP (plusW wdB) (plusW wdA)) ((@Rules.weak_mul_rules true (∑ i,
              (Nat.cast (q i).totalDegree : ℝ)) S).1 (endLE (plusW wdH) (minusW (start wdG)) 0 (sumW (testLT (sM
              18446744073709551616 (minusW wdH)) (plusW (start wdG)) (@RealTerm.notLe S wdI (@revLe (@RealTerm.le S
              wdI) wak (@RealTerm.add wax (@RealTerm.scale 64 waw)) (@Rules.compareLe true false false 0 64 S 1 wbU)
              (endLT (aP (plusW (step wdK)) (sP 64 (plusW wdK))) (minusW (start wdJ)) 31 (sumW (sumW (mulW 31
              (testLE (minusW (step wdK)) (Pack.zeroP wdL) (@RealTerm.eqLe wax waJ wbr))) (mulW 2047 (testLE (minusW
              wdK) (plusW wdM) (@RealTerm.eqLe waw 1 waV)))) (sumW (testLE (sM 31875 (minusW wdM)) (sP 32 (plusW
              (start wdJ))) (endLE (sP 31875 (plusW wdP)) (sM 32 (minusW wdO)) 0 (sumW (testLE (sM 31875 (minusW
              wdP)) (sP 32 (plusW (step wdO))) (endLE (sP 31875 (plusW (step wdS))) (sM 32 (minusW wdT)) 0 (sumW
              (testLE (sM 31875 (minusW (step wdS))) (sP 32 (plusW wdS)) (endLE (sP 31875 (plusW wdV)) (sM 32
              (minusW (step wdU))) 3 (sumW (mulW 99 (testLE (sM 1275 (minusW wdV)) (sP 128 (plusW wdU)) (endLE (sP
              1275 (plusW wdY)) (sM 128 (minusW wdX)) 0 (sumW (testLE (sM 1275 (minusW wdY)) (sP 128 (plusW (step
              wdX))) (endLE (sP 1275 (plusW (step wdZ))) (sM 128 (minusW wea)) 0 (sumW (testLE (sM 1275 (minusW
              (step wdZ))) (sP 128 (plusW wdZ)) (endLE (sP 1275 (plusW (step wec))) (sM 128 (minusW wec)) 0 (sumW
              (mulW 383 (testLE wed (plusW web) (@chainWW 1 waw wab waW waZ))) (sumW (testLE (sM 891 wed) (sP 128
              (plusW (step web))) (endLE (sP 891 (plusW wef)) (sM 128 (minusW (step wee))) 0 (sumW (mulW 2 (testLE
              (sM 297 (minusW wef)) (sP 128 (plusW wee)) (endLE (sP 297 (plusW weh)) (sM 128 (minusW weg)) 1 (sumW
              (mulW 593 (testLE (minusW weh) (plusW (step weg)) waW)) (testLE (sM 594 (minusW (step weg))) (sP 256
              (plusW weg)) wbg)) rfl))) (mulW 127 (testRev (sM 3 (minusW wee)) (plusW (step wee)) wbh))) rfl)) (mulW
              127 (testRev (aM (sM 3 (minusW web)) (minusW (step web))) (plusW wec) wbi)))) rfl)) (mulW 127 (testRev
              (minusW wdZ) (plusW wea) wbk))) rfl)) (mulW 127 (testLE (minusW (step wdX)) (plusW wdX) wbp))) rfl)))
              (mulW 127 (testRev (sM 100 (minusW wdU)) (plusW (step wdU)) wbS.2.1))) rfl)) (sumW (mulW 31 (testLE
              (Pack.zeroM (Pack.Env.mk 127884 (Pack.up 127884 (Pack.up 127884 (Pack.up 127884 (Pack.up 127884 1))))
              wdR)) (plusW (start wdR)) (@chainWW waJ wax was wbs wbL))) (mulW 31 (testRev (aM (minusW wdS) (minusW
              (start wdR))) (plusW wdT) wei)))) rfl)) (mulW 31 (testLE (minusW (step wdO)) (plusW wdO) wej))) rfl))
              (mulW 29826 (testLT (Pack.zeroM wdL) (plusW wdM) waU)))) rfl)))) (mulW 18446744073709551614 (testLT
              (Pack.zeroM (Pack.Env.mk 73786976294838206468 (Pack.up 73786976294838206468 (Pack.up
              73786976294838206468 1)) wdG)) (plusW wdH) waU))) rfl)))) (sumW (mulW 255 (testEq (minusW wdx) (aP
              (plusW wdv) (plusW (start wdu))) ((((((((((((@Rules.mul_rules true ((∑ i, (Nat.cast (q i).totalDegree
              : ℝ)) * S) ((D ^ 3)⁻¹)).2).2).2).2).2).2).2).2).2).2).1 (endLT (Pack.zeroP wel) (minusW wem) 3 (sumW
              (testLT (Pack.zeroM wel) (plusW (start wek)) wca) (testLE (minusW (start wek)) (sP 4 (plusW wem))
              hB2601)) rfl)))) (mulW 255 (testLE (minusW wdz) (aP (plusW wdx) (sP 2 wdE)) (@Rules.compareLe true
              false false 0 2 (m * S * D⁻¹) ((∑ i, (Nat.cast (q i).totalDegree : ℝ)) * S * (D ^ 3)⁻¹) wca
              hB2601)))))))) rfl) (fun hB3558 =>
          let wfr := endLT (Pack.zeroP weQ) (minusW (step weX)) 0 (sumW (sumW (sumW (sumW (mulW 126895103 (testLT
              weY (plusW wfb) waU)) (mulW 262143 (testRev weY (plusW wfa) wbr))) (sumW (mulW 128992255 (testRev
              (minusW wfb) wfc waV)) (sumW (mulW 131071 (testRev (sM 100 (minusW (step weT))) (plusW (step weU))
              wbS.2.1)) (mulW 131071 (testRev (nM wfd) (plusW weS) wbH.1))))) (sumW (sumW (mulW 38928383 (testRev
              wfe (plusW (step weR)) waY)) (testRev (sM 2 (minusW weR)) (plusW (step weX)) wcV)) (sumW (mulW
              12976127 (testRev (minusW weZ) (plusW (step wfa)) wbk)) (sumW (mulW 12976127 (testRev (aM (sM 3
              (minusW (step weR))) (minusW weX)) (plusW weZ) wbi)) (mulW 12976127 (testRev (sM 3 (minusW (step
              weW))) (plusW weX) wbh)))))) (sumW (sumW (sumW (mulW 152063 (testLE (sM 594 wfe) (sP 256 (plusW (step
              weW))) wbg)) (mulW 12976127 (testLE (minusW (step wfa)) wfd wbp))) (sumW (mulW 131071 (testLE (minusW
              wfa) (plusW weU) wbL)) (sumW (mulW 131071 (testLE (minusW wfa) (plusW weT) wbt)) (mulW 1 (testLT (sM
              65536 (minusW (start weP))) (aP (plusW weR) (sP 1048576 (plusW wfb))) (((@Rules.log_rules true ((∑ i,
              (Nat.cast (q i).totalDegree : ℝ)) * (Nat.cast (Nat.card ι) : ℝ))).2).1 (wcB.1 hdn wcr))))))) (sumW
              (sumW (mulW 131071 (testLE (minusW weV) (plusW weW) wej)) (mulW 131071 (testRev (aM (minusW (step
              weU)) (minusW weU)) (plusW weV) wei))) (sumW (mulW 131071 (testRev (aM (minusW (step weS)) (minusW
              weS)) (plusW (step weV)) wcb)) (sumW (mulW 131071 (testRev (aM (minusW weT) (minusW weW)) (plusW (step
              weS)) wcc)) (mulW 131071 (testLE (minusW (step weV)) (aP (plusW (start weP)) (sP 2 wfc))
              (@Rules.compareLe true false false 0 2 (m * S * D⁻¹) ((∑ i, (Nat.cast (q i).totalDegree : ℝ)) *
              (Nat.cast (Nat.card ι) : ℝ)) wca (endLE wfh (sM 4 (minusW (step wff))) 1 (sumW (sumW (sumW (mulW 3
              (testLE (minusW wfg) (plusW wff) wfm)) (mulW 3 (testRev (nM (plusW wfj)) (plusW wfg) weM))) (sumW
              (mulW 3 (testEq (minusW wff) (aP (plusW (step wfi)) (plusW wfi)) weN)) (mulW 3 (testEq (minusW wfi)
              (aP (plusW wfk) (plusW (step wfj))) weO)))) (sumW (sumW (mulW 3 (testEq (minusW wfk) (minusW (step
              wfg)) weG)) (mulW 3 (testEq (minusW (step wfj)) (sP 2 (plusW (step wff))) wcV))) (sumW (testLT (sM 4
              (minusW (step wfi))) wfh hB3560) (testLT (sM 4 (minusW wfj)) wfh hB3558)))) rfl))))))))) rfl;
          endW (sumW (sumW (sumW (sumW (mulW 255 (testLE (minusW wev) (plusW (step weq)) wbz)) (mulW 246837 (testLT
              wew (plusW (step wez)) waU))) (sumW (mulW 255 (testRev wew (plusW (step wey)) wbr)) (sumW (mulW 246837
              (testRev (minusW (step wez)) (plusW wey) waV)) (mulW 255 (testRev (sM 100 (minusW weq)) (plusW wes)
              wbS.2.1))))) (sumW (sumW (mulW 255 (testRev (minusW (step wet)) (plusW weu) (@Rules.L_neg true (m * S
              / D)))) (sumW (mulW 255 (testRev (nM (plusW weq)) (plusW (step weo)) wbH.1)) (mulW 74239 (testRev
              (minusW wey) weA waY)))) (sumW (mulW 24831 (testRev (minusW (step wex)) (plusW wez) wbk)) (sumW (mulW
              24831 (testRev (aM (sM 3 (minusW (start wen))) (minusW wex)) (plusW (step wex)) wbi)) (mulW 24831
              (testRev (sM 3 (minusW (step wev))) (plusW wex) wbh)))))) (sumW (sumW (sumW (mulW 290 (testLE (sM 594
              (minusW wey)) (sP 256 (plusW (step wev))) wbg)) (sumW (mulW 24831 (testLE (minusW wez) (plusW weq)
              wbp)) (mulW 255 (testLE (minusW (step wey)) (plusW wer) wbL)))) (sumW (mulW 255 (testEq (minusW (step
              weq)) (aP (plusW weq) (plusW (step wep))) wby)) (sumW (mulW 255 (testLE (minusW wet) (plusW (step
              weu)) wej)) (mulW 255 (testRev (aM (minusW wes) (minusW wer)) (plusW wet) wei))))) (sumW (sumW (mulW
              255 (testRev (aM (minusW wep) (minusW (step weo))) (plusW (step wet)) wcb)) (sumW (mulW 255 (testRev
              (aM (minusW (step wep)) (minusW (step weu))) (plusW wep) wcc)) (mulW 255 (testLE (minusW weo) (plusW
              weq) wcz)))) (sumW (mulW 255 (testLE (minusW weu) (aP (plusW (step wes)) (sP 1 (plusW wey)))
              (@Rules.compareLe true true false 0 1 (-(m * S / D)) (2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast
              (q i).totalDegree : ℝ)) (endLT weC (nM (plusW (start weB))) 0 (testLT (minusW (start weB)) weC (endLT
              (plusW weE) weF 0 (sumW (testLT weF (plusW (start weD)) wca) (testEq (minusW weE) (minusW (start weD))
              weG)) rfl)) rfl) (endLE weL (sM 2 (minusW weK)) 1 (sumW (sumW (mulW 3 (testLE (minusW (step weH))
              (plusW weH) wfm)) (sumW (mulW 3 (testRev (nM (plusW (step weJ))) (plusW (step weH)) weM)) (mulW 3
              (testEq (minusW weH) (aP (plusW weJ) (plusW (step weI))) weN)))) (sumW (sumW (mulW 3 (testEq (minusW
              (step weI)) (aP (plusW (step weK)) (plusW weK)) weO)) (mulW 1 (testEq weL (minusW weI) weG))) (sumW
              (testLT (sM 4 (minusW weJ)) (plusW weI) hB3560) (testLT (sM 4 (minusW (step weJ))) (plusW weI)
              hB3558)))) rfl)))) (sumW (mulW 255 (testEq (minusW (step wes)) (aP (plusW (step wer)) (plusW wev))
              (wdq.1 wfr))) (mulW 255 (testEq (minusW (step wer)) (aP (plusW weo) weA) (wcA.1 (endLT wcn wcs 1 (sumW
              (testLT wcp (plusW wco) (@RealTerm.notLe (2 * (Nat.cast (Nat.card ι) : ℝ)) waJ (@revLe wfl (2 *
              (Nat.cast (Nat.card ι) : ℝ) * ∑ i, (Nat.cast (q i).totalDegree : ℝ)) waJ (@skipGuard wfl (@RealTerm.le
              waJ (∑ i, (Nat.cast (q i).totalDegree : ℝ))) (@RealTerm.le (2 * (Nat.cast (Nat.card ι) : ℝ) * ∑ i,
              (Nat.cast (q i).totalDegree : ℝ)) waJ) wdp.1 hdn) wfr))) (testEq (minusW wco) (sP 2 wcq) wcu))
              rfl))))))))) rfl))))
  have hus := (hu i).bound.small_int_nonneg (qne i)
  have hvl := (hv i).bound.int_low (qne i) (by exact (let waa := @Rules.L true 1000;
        let wab := @Rules.L true D;
        let wac := stack waa (stack wab (stack 1 (@Pack.Slots.nil 40134246400)));
        let wad := step (start wac);
        let wae := plusW (step wad);
        let waf := @Rules.L true (D ^ 100);
        let wag := start (stack wab (stack waf (stack 1 (@Pack.Slots.nil 30670852))));
        let wah := step (step wag);
        let wai := @Rules.L true P;
        let waj := @Rules.L true (D ^ 100 * P);
        let wak := stack wai (stack waf (stack waj (stack 1 (@Pack.Slots.nil 4980740))));
        let wal := step (start wak);
        let wam := step (step wal);
        let wan := @RealTerm.zero;
        let wao := @Rules.L true 1;
        let wap := @Rules.one_rule;
        let waq := start (stack waj (stack (D ^ 100 * P) (stack 1 (@Pack.Slots.nil 4456456))));
        let war := step (step waq);
        let was := @Rules.mul_rules true (D ^ 100) P;
        let wat := @chainSW wan 1 P wap hp;
        let wau := (@Rules.npowLit true D 100 rfl).2;
        let wav := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
        let waw := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) wav;
        let wax := step (start wav);
        let way := @Rules.Scale.nat 1000;
        let waz := endLT (Pack.zeroP waw) (minusW (start wav)) 0 (sumW (mulW 999 (testLT (Pack.zeroM waw) (plusW
            wax) wap)) (testRev (sM 1000 (minusW wax)) (plusW (start wav)) (@Rules.Scale.linear 1000 1 false 1000 0
            way))) rfl;
        let waA := @Rules.Scale.K true 1000 1;
        let waB := start (stack waa (stack waA (stack 1 (@Pack.Slots.nil 6124))));
        let waC := step (step waB);
        let waD := @Rules.Scale.K true 125 1;
        let waE := @Rules.Scale.K true 2 1;
        let waF := start (stack waD (stack waE (stack 1 (stack waA (@Pack.Slots.nil 7660)))));
        let waG := step (step waF);
        let waH := @Rules.L true 2;
        let waI := @RealTerm.eqGe waH 1 (@Rules.Scale.linear waH 1 false 1 0 @Rules.Scale.logTwo);
        let waJ := @Rules.Scale.K true 5 1;
        let waK := start (stack waJ (stack waD (stack 1 (@Pack.Slots.nil 5612))));
        let waL := step (step waK);
        let waM := start (stack waH (stack waJ (stack 1 (@Pack.Slots.nil 5776))));
        let waN := step (step waM);
        Classical.byContradiction (fun hB578 => endW (sumW (sumW (mulW 127 (testLT (sM 6553600 (minusW wad)) (sP
            1048577 wae) (endLT (sP 6553600 (plusW wag)) (sM 1048577 (minusW wah)) 0 (sumW (testLT (sM 65536 (minusW
            (step wag))) (sP 1048577 (plusW wah)) (endLT (sP 65536 (plusW wal)) (sM 1048577 (minusW wam)) 0 (sumW
            (mulW 65535 (testLE (Pack.zeroM (Pack.Env.mk 4980740 (Pack.up 4980740 (Pack.up 4980740 (Pack.up 4980740
            (Pack.up 4980740 1)))) wak)) (plusW (start wak)) (@chainWW wan wao wai (@RealTerm.eqGe wao wan
            (@Rules.log_one_rule true)) (@liftLe true 1 P hp wap)))) (sumW (testLT (sM 65536 (minusW (step wal)))
            (sP 1048577 (plusW wam)) (endLT (sP 65536 (plusW waq)) (sM 1048577 (minusW war)) 0 (sumW (testLT (minusW
            (step waq)) (plusW war) (@chainWS (D ^ 100 * P) S 1 hs (@Asym.realNLe 1 S hB578))) (testLT (sM 65536
            (minusW waq)) (aP (plusW (step waq)) (sP 1048576 (plusW war))) (((@Rules.log_rules true (D ^ 100 *
            P)).2).1 (was.2.2.2.2.1 ((@Rules.powEvenRules D 100 (@Rules.powEven 50)).1) (@RealTerm.weaken wan P
            wat))))) rfl)) (mulW 65535 (testRev (aM (minusW wal) (minusW (start wak))) (plusW (step wal))
            (was.2.2.2.2.2.2.2.2.2.2.1 (was.1 (wau.1 (@chainSW wan 1000 D waz hd)) wat)))))) rfl)) (mulW 65535
            (testRev (sM 100 (minusW wag)) (plusW (step wag)) wau.2.1))) rfl))) (mulW 6553599 (testLE (sM 1275
            (minusW (step wad))) (sP 128 (plusW (start wac))) (endLE (sP 1275 (plusW waC)) (sM 128 (minusW waB)) 0
            (sumW (testLE (sM 1275 (minusW waC)) (sP 128 (plusW (step waB))) (endLE (sP 1275 (plusW waG)) (sM 128
            (minusW (step waG))) 0 (sumW (mulW 383 (testLE (minusW waG) (plusW (step waF)) (@chainWW 1 waH waE waI
            (@RealTerm.eqGe waE waH (@Rules.Scale.K2 true))))) (sumW (testLE (sM 891 (minusW waG)) (sP 128 (plusW
            waF)) (endLE (sP 891 (plusW waL)) (sM 128 (minusW (step waK))) 0 (sumW (mulW 2 (testLE (sM 297 (minusW
            waL)) (sP 128 (plusW waK)) (endLE (sP 297 (plusW waN)) (sM 128 (minusW (step waM))) 1 (sumW (mulW 593
            (testLE (minusW waN) (plusW waM) waI)) (testLE (sM 594 (minusW waM)) (sP 256 (plusW (step waM)))
            ((@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1))) rfl))) (mulW 127 (testRev (sM 3 (minusW waK))
            (plusW (step waK)) (@Rules.Scale.Kpower true 125 3 5 rfl)))) rfl)) (mulW 127 (testRev (aM (sM 3 (minusW
            (step waF))) (minusW waF)) (plusW (step waG)) (@Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl)))))
            rfl)) (mulW 127 (testRev (minusW (step waB)) (plusW waB) (@Rules.Scale.liftUnit true 1000 false 1000 1
            way)))) rfl)))) (sumW (mulW 8221622143 (testLT (Pack.zeroM (Pack.Env.mk 40134246400 (Pack.up 40134246400
            (Pack.up 40134246400 (Pack.up 40134246400 1))) wac)) wae wap)) (mulW 838860799 (testLE (minusW (start
            wac)) (plusW wad) (@liftLe true 1000 D hd waz))))) rfl))) hz
  have hpos : 0 < (q i).totalDegree := by
    exact (let waa := stack (S / (P * D ^ 6) * u i + v i) (stack (v i) (stack (S / (P * D ^ 6) * u i)
              (@Pack.Slots.nil 12)));
          let wab := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) waa;
          let wac := Pack.zeroM wab;
          let wad := step (start waa);
          let wae := @RealTerm.zero;
          let waf := @RealTerm.weaken wae P (@chainSW wae 1 P @Rules.one_rule hp);
          let wag := @Pack.Slots.nil 8;
          let wah := stack (-(5 * S * (Nat.cast (q i).totalDegree : ℝ))) (stack (5 * S * (Nat.cast (q i).totalDegree
              : ℝ)) wag);
          let wai := Pack.zeroP (Pack.Env.mk 8 (Pack.up 8 (Pack.up 8 1)) wah);
          let waj := step (start wah);
          let wak := (@Rules.nat_rules ((q i).totalDegree)).1;
          let wal := stack (-((Nat.cast (q i).totalDegree : ℝ) * S / D ^ 3)) (stack ((Nat.cast (q i).totalDegree :
              ℝ) * S * (D ^ 3)⁻¹) wag);
          let wam := Pack.zeroM (Pack.Env.mk 8 (Pack.up 8 (Pack.up 8 1)) wal);
          let wan := step (start wal);
          Classical.byContradiction (fun hB260 =>
          let wao := @chainWW ((Nat.cast (q i).totalDegree : ℝ)) ((Nat.cast 0 : ℝ)) wae (@Asym.natNLt 0 ((q
              i).totalDegree) hB260) (@RealTerm.eqLe ((Nat.cast 0 : ℝ)) wae (@Rules.Scale.zeroLinear ((Nat.cast 0 :
              ℝ)) 1 false 1 (@Rules.Scale.nat 0)));
          let wap := (((((((((@Rules.mul_rules true ((Nat.cast (q i).totalDegree : ℝ)) S).2).2).2).2).2).2).2).2).1
              wak wao;
          endW (sumW (sumW (testLE wac (plusW (step wad)) ((((((@Rules.mul_rules true (S / (P * D ^ 6)) (u
              i)).2).2).2).2).1 ((((((@Rules.mul_rules true S ((P * D ^ 6)⁻¹)).2).2).2).2).1 (@chainWW wae (D ^ 100
              * P) S ((((((@Rules.mul_rules true (D ^ 100) P).2).2).2).2).1 ((@Rules.powEvenRules D 100
              (@Rules.powEven 50)).1) waf) hs) (((((@Rules.inv_rules true (P * D ^ 6)).2).2).2).1
              ((((((@Rules.mul_rules true P (D ^ 6)).2).2).2).2).1 waf ((@Rules.powEvenRules D 6 (@Rules.powEven
              3)).1)))) hus)) (testLE wac (plusW wad) (@chainWW wae (-(5 * S * (Nat.cast (q i).totalDegree : ℝ))) (v
              i) (endLE wai (minusW (start wah)) 0 (sumW (testLE (minusW waj) wai (@RealTerm.eqLe (5 * S * (Nat.cast
              (q i).totalDegree : ℝ)) wae (((((((((((@Rules.mul_rules true (5 * S) ((Nat.cast (q i).totalDegree :
              ℝ))).2).2).2).2).2).2).2).2).2).1 wak wao))) (testRev (nM (plusW waj)) (plusW (start wah))
              (@Rules.neg_rule (5 * S * (Nat.cast (q i).totalDegree : ℝ))))) rfl) hvl))) (sumW (testLT (minusW
              (start waa)) (Pack.zeroP wab) (@chainSW (S / (P * D ^ 6) * u i + v i) (-((Nat.cast (q i).totalDegree :
              ℝ) * S / D ^ 3)) wae hi (endLE (plusW (start wal)) wam 0 (sumW (testLE wam (plusW wan) (@RealTerm.eqGe
              ((Nat.cast (q i).totalDegree : ℝ) * S * (D ^ 3)⁻¹) wae ((((((((((@Rules.mul_rules true ((Nat.cast (q
              i).totalDegree : ℝ) * S) ((D ^ 3)⁻¹)).2).2).2).2).2).2).2).2).1 (@RealTerm.eqGe ((Nat.cast (q
              i).totalDegree : ℝ) * S) wae wap) (@RealTerm.eqLe ((Nat.cast (q i).totalDegree : ℝ) * S) wae wap))))
              (testEq (minusW (start wal)) (minusW wan) (@Rules.neg_rule ((Nat.cast (q i).totalDegree : ℝ) * S / D ^
              3)))) rfl))) (testRev (aM (minusW (step wad)) (minusW wad)) (plusW (start waa)) (@Rules.add_rule (S /
              (P * D ^ 6) * u i) (v i))))) rfl))
  refine ⟨q i, qpr i hpos, hpos, (hu i).bound.mono ?_, (hv i).bound.mono ?_⟩
  · exact (let waa := @Rules.L true D;
        let wab := @Rules.Scale.K true 125 1;
        let wac := @Rules.L true (D ^ 10 * (Nat.cast (q i).totalDegree : ℝ));
        let wad := @Rules.Scale.K true 2 1;
        let wae := @Rules.L true (D ^ 10 * (Nat.cast (q i).totalDegree : ℝ) * P);
        let waf := @Rules.Scale.K true 1000 1;
        let wag := @Rules.L true 1000;
        let wah := @Rules.L true (D ^ 6);
        let wai := @Rules.L true (P * D ^ 6);
        let waj := @Rules.L true P;
        let wak := @Rules.L true ((P * D ^ 6)⁻¹);
        let wal := @Rules.Scale.K true 5 1;
        let wam := @Rules.L true S;
        let wan := @Rules.L true (D ^ 10);
        let wao := @Rules.L true ((Nat.cast (q i).totalDegree : ℝ) * S);
        let wap := @Rules.L true (u i);
        let waq := @Rules.L true (S * (P * D ^ 6)⁻¹);
        let war := @Rules.L true (S / (P * D ^ 6) * u i);
        let was := @Rules.L true 2;
        let wat := @Rules.L true ((Nat.cast (q i).totalDegree : ℝ));
        let wau := stack waa (stack wab (stack wac (stack wad (stack wae (stack waf (stack (@Rules.L true (v i))
            (stack wag (stack wah (stack wai (stack waj (stack wak (stack wal (stack wam (stack wan (stack wao
            (stack wap (stack waq (stack war (stack was (stack wat (stack 1 (@Pack.Slots.nil
            34992))))))))))))))))))))));
        let wav := step (start wau);
        let waw := step (step wav);
        let wax := step (step waw);
        let way := step (step wax);
        let waz := step (step way);
        let waA := step (step waz);
        let waB := step (step waA);
        let waC := step (step waB);
        let waD := step (step waC);
        let waE := step (step waD);
        let waF := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
        let waG := step (step waE);
        let waH := @Rules.one_rule;
        let waI := @Rules.Scale.linear was 1 false 1 0 @Rules.Scale.logTwo;
        let waJ := (@Rules.npowLit true D 10 rfl).2;
        let waK := @Rules.inv_rules true (P * D ^ 6);
        let waL := plusW (start wau);
        let waM := (@Rules.npowLit true D 6 rfl).2;
        let waN := @Rules.Scale.nat 1000;
        let waO := @Rules.Scale.liftUnit true 1000 false 1000 1 waN;
        let waP := @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl;
        let waQ := @Rules.Scale.K2 true;
        let waR := @Rules.Scale.Kpower true 125 3 5 rfl;
        let waS := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
        let waT := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) waS;
        let waU := step (start waS);
        let waV := endLT (Pack.zeroP waT) (minusW (start waS)) 0 (sumW (mulW 999 (testLT (Pack.zeroM waT) (plusW
            waU) waH)) (testRev (sM 1000 (minusW waU)) (plusW (start waS)) (@Rules.Scale.linear 1000 1 false 1000 0
            waN))) rfl;
        let waW := @liftLe true 1000 D hd waV;
        let waX := @Rules.mul_rules true (D ^ 10) ((Nat.cast (q i).totalDegree : ℝ));
        let waY := @RealTerm.zero;
        let waZ := @chainSW waY 1000 D waV hd;
        let wba := @chainWS waY ((Nat.cast 0 : ℝ)) ((Nat.cast (q i).totalDegree : ℝ)) (@RealTerm.eqGe ((Nat.cast 0 :
            ℝ)) waY (@Rules.Scale.zeroLinear ((Nat.cast 0 : ℝ)) 1 false 1 (@Rules.Scale.nat 0))) ((@Asym.natLt 0 ((q
            i).totalDegree) hpos).1);
        let wbb := waX.1 (waJ.1 waZ) wba;
        let wbc := waX.2.2.2.2.2.2.2.2.2.2.1 wbb;
        let wbd := @Rules.mul_rules true P (D ^ 6);
        let wbe := @chainSW waY 1 P waH hp;
        let wbf := wbd.1 wbe (waM.1 waZ);
        let wbg := wbd.2.2.2.2.2.2.2.2.2.2.1 wbf;
        let wbh := @Rules.mul_rules true (D ^ 10 * (Nat.cast (q i).totalDegree : ℝ)) P;
        let wbi := wbh.1 wbb wbe;
        let wbj := wbh.2.2.2.2.2.2.2.2.2.2.1 wbi;
        let wbk := @Rules.mul_rules true S ((P * D ^ 6)⁻¹);
        let wbl := @Rules.mul_rules true (D ^ 100) P;
        let wbm := (@Rules.npowLit true D 100 rfl).2;
        let wbn := wbl.1 (wbm.1 waZ) wbe;
        let wbo := @chainSW waY (D ^ 100 * P) S wbn hs;
        let wbp := wbk.1 wbo (waK.2.1 wbf);
        let wbq := wbk.2.2.2.2.2.2.2.2.2.2.1 wbp;
        let wbr := @Rules.mul_rules true ((Nat.cast (q i).totalDegree : ℝ)) S;
        let wbs := wbr.1 wba wbo;
        let wbt := wbr.2.2.2.2.2.2.2.2.2.2.1 wbs;
        let wbu := @Rules.mul_rules true (S / (P * D ^ 6)) (u i);
        let wbv := @Rules.nat_rules ((q i).totalDegree);
        let wbw := @RealTerm.weaken waY P wbe;
        let wbx := stack (S / (P * D ^ 6) * u i + v i) (stack (v i) (stack (S / (P * D ^ 6) * u i) (@Pack.Slots.nil
            12)));
        let wby := step (start wbx);
        let wbz := plusW (step wby);
        let wbA := @Rules.add_rule (S / (P * D ^ 6) * u i) (v i);
        let wbB := testRev (aM (minusW (step wby)) (minusW wby)) (plusW (start wbx)) wbA;
        let wbC := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wbx;
        let wbD := stack (-((Nat.cast (q i).totalDegree : ℝ) * S / D ^ 3)) (stack ((Nat.cast (q i).totalDegree : ℝ)
            * S * (D ^ 3)⁻¹) (@Pack.Slots.nil 8));
        let wbE := Pack.zeroM (Pack.Env.mk 8 (Pack.up 8 (Pack.up 8 1)) wbD);
        let wbF := step (start wbD);
        let wbG := @Rules.mul_rules true ((Nat.cast (q i).totalDegree : ℝ) * S) ((D ^ 3)⁻¹);
        let wbH := @chainWW waY (D ^ 100 * P) S (wbl.2.2.2.2.1 ((@Rules.powEvenRules D 100 (@Rules.powEven 50)).1)
            wbw) hs;
        let wbI := @Rules.inv_rules true (D ^ 3);
        let wbJ := (@Rules.npowLit true D 3 rfl).2;
        let wbK := wbI.2.1 (wbJ.1 waZ);
        let wbL := wbG.2.2.2.2.1 (wbr.2.2.2.2.1 wbv.1 wbH) (@RealTerm.weaken waY ((D ^ 3)⁻¹) wbK);
        let wbM := @Rules.neg_rule ((Nat.cast (q i).totalDegree : ℝ) * S / D ^ 3);
        let wbN := testLE (minusW (start wbx)) (Pack.zeroP wbC) (@RealTerm.weaken (S / (P * D ^ 6) * u i + v i) waY
            (@chainSW (S / (P * D ^ 6) * u i + v i) (-((Nat.cast (q i).totalDegree : ℝ) * S / D ^ 3)) waY hi (endLE
            (plusW (start wbD)) wbE 0 (sumW (testLE wbE (plusW wbF) wbL) (testEq (minusW (start wbD)) (minusW wbF)
            wbM)) rfl)));
        let wbO := stack (v i) (@Pack.Slots.nil 4);
        let wbP := Pack.zeroP (Pack.Env.mk 4 (Pack.up 4 1) wbO);
        let wbQ := Pack.zeroM wbC;
        let wbR := stack wab (stack wad (stack waf (stack wag (stack wah (stack wai (stack (@Rules.L true (D ^ 3))
            (stack wak (stack wal (stack wam (stack wan (stack (@Rules.L true ((D ^ 3)⁻¹)) (stack wao (stack
            ((Nat.cast (q i).totalDegree : ℝ) * S) (stack wap (stack waq (stack war (stack wat (stack waa (stack wac
            (stack wae (stack (@Rules.L true ((Nat.cast (q i).totalDegree : ℝ) * S * (D ^ 3)⁻¹)) (stack ((Nat.cast
            (q i).totalDegree : ℝ) * S * (D ^ 3)⁻¹) (stack (S / (P * D ^ 6) * u i) (stack (5 * S * (Nat.cast (q
            i).totalDegree : ℝ)) (stack waj (stack (@Rules.L true (D ^ 100)) (stack (@Rules.L true (D ^ 100 * P))
            (stack (-((Nat.cast (q i).totalDegree : ℝ) * S / D ^ 3)) (stack (S / (P * D ^ 6) * u i + v i) (stack (v
            i) (stack (-(5 * S * (Nat.cast (q i).totalDegree : ℝ))) (stack was (stack (@Rules.L true 1) (stack 1
            (@Pack.Slots.nil 4758933808)))))))))))))))))))))))))))))))))));
        let wbS := step (start wbR);
        let wbT := step (step wbS);
        let wbU := step (step wbT);
        let wbV := step (step wbU);
        let wbW := step (step wbV);
        let wbX := step (step wbW);
        let wbY := step (step wbX);
        let wbZ := step (step wbY);
        let wca := step (step wbZ);
        let wcb := step (step wca);
        let wcc := step (step wcb);
        let wcd := step (step wcc);
        let wce := step (step wcd);
        let wcf := step (step wce);
        let wcg := step (step wcf);
        let wch := minusW (step wcg);
        let wci := step (step wcg);
        let wcj := step (step wci);
        let wck := Pack.zeroM (Pack.Env.mk 4758933808 (Pack.up 4758933808 (Pack.up 4758933808 (Pack.up 4758933808
            (Pack.up 4758933808 (Pack.up 4758933808 (Pack.up 4758933808 (Pack.up 4758933808 (Pack.up 4758933808
            (Pack.up 4758933808 (Pack.up 4758933808 (Pack.up 4758933808 (Pack.up 4758933808 (Pack.up 4758933808
            (Pack.up 4758933808 (Pack.up 4758933808 (Pack.up 4758933808 (Pack.up 4758933808 (Pack.up 4758933808
            (Pack.up 4758933808 (Pack.up 4758933808 (Pack.up 4758933808 (Pack.up 4758933808 (Pack.up 4758933808
            (Pack.up 4758933808 (Pack.up 4758933808 (Pack.up 4758933808 (Pack.up 4758933808 (Pack.up 4758933808
            (Pack.up 4758933808 (Pack.up 4758933808 (Pack.up 4758933808 (Pack.up 4758933808 (Pack.up 4758933808
            (Pack.up 4758933808 (Pack.up 4758933808 1))))))))))))))))))))))))))))))))))) wbR);
        let wcl := plusW (step wcj);
        let wcm := minusW (step wca);
        let wcn := minusW (step wci);
        let wco := plusW (step wca);
        let wcp := @Monomial.Proof.single ((Nat.cast (q i).totalDegree : ℝ));
        let wcq := @Monomial.Proof.single (5 * S);
        let wcr := sP 1048576 wcl;
        Classical.byContradiction (fun hB1356 =>
        let wcs := @Asym.realNLe (u i) (D ^ 10 * (Nat.cast (q i).totalDegree : ℝ) * P) hB1356;
        let wct := @liftLt true (D ^ 10 * (Nat.cast (q i).totalDegree : ℝ) * P) (u i) wcs wbi;
        let wcu := wbu.1 wbp (@chainWS waY (D ^ 10 * (Nat.cast (q i).totalDegree : ℝ) * P) (u i) (wbh.2.2.2.2.1
            (waX.2.2.2.2.1 ((@Rules.powEvenRules D 10 (@Rules.powEven 5)).1) wbv.1) wbw) wcs);
        let wcv := wbu.2.2.2.2.2.2.2.2.2.2.1 wcu;
        endW (sumW (sumW (sumW (sumW (mulW 2 (testLE (sM 594 (minusW waE)) (sP 256 (plusW (step waA))) waF)) (mulW
            2357 (testLT (Pack.zeroM (Pack.Env.mk 34992 (Pack.up 34992 (Pack.up 34992 (Pack.up 34992 (Pack.up 34992
            (Pack.up 34992 (Pack.up 34992 (Pack.up 34992 (Pack.up 34992 (Pack.up 34992 (Pack.up 34992 (Pack.up 34992
            (Pack.up 34992 (Pack.up 34992 (Pack.up 34992 (Pack.up 34992 (Pack.up 34992 (Pack.up 34992 (Pack.up 34992
            (Pack.up 34992 (Pack.up 34992 (Pack.up 34992 (Pack.up 34992 1)))))))))))))))))))))) wau)) (plusW waG)
            waH))) (sumW (mulW 2357 (testRev (minusW waG) (plusW waE) waI)) (sumW (mulW 63 (testRev (sM 10 (minusW
            (start wau))) (plusW (step waB)) waJ.2.1)) (mulW 63 (testRev (nM (plusW waz)) (plusW waA) waK.1)))))
            (sumW (sumW (mulW 63 (testEq (minusW (step way)) (sP 6 waL) waM.2.1)) (mulW 255 (testRev (minusW wax)
            (plusW way) waO))) (sumW (mulW 255 (testRev (aM (sM 3 (minusW waw)) (minusW wav)) (plusW wax) waP))
            (sumW (mulW 767 (testRev (minusW waE) (plusW waw) waQ)) (mulW 255 (testRev (sM 3 (minusW (step waA)))
            (plusW wav) waR)))))) (sumW (sumW (sumW (mulW 255 (testLE (minusW way) waL waW)) (mulW 63 (testRev (aM
            (minusW (step waB)) (minusW (step waE))) (plusW (step wav)) wbc))) (sumW (mulW 63 (testEq (minusW waz)
            (aP (plusW (step waz)) (plusW (step way))) wbg)) (sumW (mulW 63 (testLT (minusW (step waw)) (plusW (step
            waC)) wct)) (mulW 63 (testRev (aM (minusW (step wav)) (minusW (step waz))) (plusW (step waw)) wbj)))))
            (sumW (sumW (mulW 63 (testRev (aM (minusW waB) (minusW waA)) (plusW waD) wbq)) (mulW 63 (testEq (minusW
            waC) (aP (plusW (step waE)) (plusW waB)) wbt))) (sumW (mulW 63 (testRev (aM (minusW waD) (minusW (step
            waC))) (plusW (step waD)) wcv)) (sumW (mulW 63 (testLE (minusW (step waD)) (plusW (step wax))
            (@Rules.compareLe true false true 0 0 (S / (P * D ^ 6) * u i) (v i) wcu (endLE wbz (nM (plusW wby)) 0
            (sumW wbB wbN) rfl)))) (mulW 63 (testLE (minusW (step wax)) (aP (plusW waC) (sP 3 (plusW waE)))
            (@Rules.compareLe true true false 0 3 (v i) ((Nat.cast (q i).totalDegree : ℝ) * S) (endLT wbP (nM (plusW
            (start wbO))) 0 (testLT (minusW (start wbO)) wbP (endLT (plusW wby) wbQ 0 (sumW (testLT wbQ wbz wcu)
            (sumW wbN wbB)) rfl)) rfl) (endLE wch (sM 8 (minusW wbY)) 4 (sumW (sumW (sumW (sumW (sumW (mulW 393215
            (testLE (minusW wcj) (plusW wce) (@liftLe true 1 P hp waH))) (mulW 387346943 (testLT wck wcl waH)))
            (sumW (mulW 786431 (testRev wck (plusW wcj) (@Rules.log_one_rule true))) (mulW 7 (testLE (minusW wci)
            (plusW (step wcg)) hvl)))) (sumW (sumW (mulW 2 (testLT (minusW wcg) (plusW (step wcf)) hi)) (mulW
            393638399 (testRev (minusW (step wcj)) (plusW (step wci)) waI))) (sumW (mulW 7 (testRev (nM (plusW (step
            wcd))) (plusW wci) (@Rules.neg_rule (5 * S * (Nat.cast (q i).totalDegree : ℝ))))) (mulW 2 (testRev (aM
            (minusW wcd) wch) (plusW wcg) wbA))))) (sumW (sumW (sumW (mulW 2 (testEq (minusW (step wcf)) (minusW
            (step wcc)) wbM)) (mulW 393215 (testRev (sM 100 wcm) (plusW (step wce)) wbm.2.1))) (sumW (mulW 196607
            (testRev (nM (plusW (step wbU))) (plusW wbX) wbI.1)) (mulW 196607 (testRev (sM 10 wcm) (plusW (step
            wbW)) waJ.2.1)))) (sumW (sumW (mulW 463103 (testLE (sM 594 wcn) (sP 256 (plusW (step wbV))) waF)) (mulW
            196607 (testRev (nM (plusW wbU)) (plusW wbV) waK.1))) (sumW (mulW 196607 (testEq (minusW (step wbU)) (sP
            3 wco) wbJ.2.1)) (sumW (mulW 196607 (testEq (minusW (step wbT)) (sP 6 wco) waM.2.1)) (mulW 7 (testEq
            (minusW (step wcd)) (sP 5 (plusW wbY)) (@Monomial.Proof.dist ((Nat.cast (q i).totalDegree : ℝ)) (5 * S)
            (@RealTerm.scale 5 S) (5 * S * (Nat.cast (q i).totalDegree : ℝ)) (@RealTerm.scale 5 ((Nat.cast (q
            i).totalDegree : ℝ) * S)) (@Monomial.Proof.join ((Nat.cast (q i).totalDegree : ℝ) * (5 * S)) (5 * S *
            (Nat.cast (q i).totalDegree : ℝ)) ((Nat.cast (q i).totalDegree : ℝ) * (5 * S * 1))
            (@Monomial.Proof.merge ((Nat.cast (q i).totalDegree : ℝ)) (5 * S) ((Nat.cast (q i).totalDegree : ℝ) * 1)
            (5 * S * 1) ((Nat.cast (q i).totalDegree : ℝ) * (5 * S * 1)) wcp wcq (@Monomial.Proof.takeL ((Nat.cast
            (q i).totalDegree : ℝ)) 1 (5 * S * 1) (5 * S * 1) (@Monomial.Proof.left (5 * S * 1))))
            (@Monomial.Proof.merge (5 * S) ((Nat.cast (q i).totalDegree : ℝ)) (5 * S * 1) ((Nat.cast (q
            i).totalDegree : ℝ) * 1) ((Nat.cast (q i).totalDegree : ℝ) * (5 * S * 1)) wcq wcp (@Monomial.Proof.takeR
            ((Nat.cast (q i).totalDegree : ℝ)) (5 * S * 1) 1 (5 * S * 1) (@Monomial.Proof.right (5 * S * 1)))))
            (@Monomial.Proof.scale ((Nat.cast (q i).totalDegree : ℝ)) 5 S ((Nat.cast (q i).totalDegree : ℝ) * S)
            (@Monomial.Proof.rfl' ((Nat.cast (q i).totalDegree : ℝ) * S))) (@Rules.Scale.linear (5 * S) S false 5 0
            (@Rules.Scale.left 5 S false 5 1 (@Rules.Scale.nat 5))))))))))) (sumW (sumW (sumW (sumW (mulW 39518207
            (testRev (minusW (step wbS)) (plusW wbT) waO)) (mulW 39518207 (testRev (aM (sM 3 (minusW wbS)) (minusW
            (start wbR))) (plusW (step wbS)) waP))) (sumW (mulW 118554623 (testRev wcn (plusW wbS) waQ)) (mulW
            39518207 (testRev (sM 3 (minusW (step wbV))) (plusW (start wbR)) waR)))) (sumW (sumW (mulW 39518207
            (testLE (minusW wbT) wco waW)) (mulW 393215 (testLE (minusW wcj) (plusW wca) (@liftLe true 1 ((Nat.cast
            (q i).totalDegree : ℝ)) (wbv.2 wba) waH)))) (sumW (mulW 393215 (testLE (minusW wcf) (plusW wbW) (@liftLe
            true (D ^ 100 * P) S hs wbn))) (sumW (mulW 393215 (testRev (aM (minusW (step wce)) (minusW wce)) (plusW
            wcf) (wbl.2.2.2.2.2.2.2.2.2.2.1 wbn))) (mulW 196607 (testRev (aM (minusW (step wbW)) (minusW wca))
            (plusW wcb) wbc)))))) (sumW (sumW (sumW (mulW 196607 (testEq (minusW wbU) (aP (plusW wce) (plusW (step
            wbT))) wbg)) (mulW 196607 (testLT (minusW (step wcb)) (plusW (step wbY)) wct))) (sumW (mulW 196607
            (testRev (aM (minusW wcb) (minusW wce)) (plusW (step wcb)) wbj)) (mulW 2 (testLT (sM 65536 (minusW wcc))
            (aP (plusW (step wcc)) wcr) (((@Rules.log_rules true ((Nat.cast (q i).totalDegree : ℝ) * S * (D ^
            3)⁻¹)).2).1 wbL))))) (sumW (sumW (mulW 2 (testLT (sM 65536 (minusW (step wbZ))) (aP (plusW wcd) wcr)
            (((@Rules.log_rules true (S / (P * D ^ 6) * u i)).2).1 (wbu.2.2.2.2.1 (wbk.2.2.2.2.1 wbH (waK.2.2.2.1
            (wbd.2.2.2.2.1 wbw ((@Rules.powEvenRules D 6 (@Rules.powEven 3)).1)))) hus)))) (mulW 196607 (testRev (aM
            (minusW (step wbX)) (minusW wbX)) (plusW wcc) (wbG.2.2.2.2.2.2.2.2.2.2.1 (wbG.1 wbs wbK))))) (sumW (mulW
            196607 (testRev (aM (minusW wbW) (minusW wbV)) (plusW wbZ) wbq)) (sumW (mulW 196607 (testRev (aM (minusW
            wca) (minusW wbW)) (plusW (step wbX)) wbt)) (mulW 196607 (testRev (aM (minusW wbZ) (minusW (step wbY)))
            (plusW (step wbZ)) wcv)))))))) rfl))))))))) rfl))
  · refine le_trans ?_ hi.le
    exact le_add_of_nonneg_left (mul_nonneg (by exact (let waa := stack (S * (P * D ^ 6)⁻¹) (@Pack.Slots.nil 4);
          let wab := Pack.Env.mk 4 (Pack.up 4 1) waa;
          let wac := @RealTerm.zero;
          let wad := @RealTerm.weaken wac P (@chainSW wac 1 P @Rules.one_rule hp);
          Classical.byContradiction (fun hB105 => endW (sumW (testLT (minusW (start waa)) (Pack.zeroP wab)
              (@Asym.realNLe 0 (S / (P * D ^ 6)) hB105)) (testLE (Pack.zeroM wab) (plusW (start waa))
              ((((((@Rules.mul_rules true S ((P * D ^ 6)⁻¹)).2).2).2).2).1 (@chainWW wac (D ^ 100 * P) S
              ((((((@Rules.mul_rules true (D ^ 100) P).2).2).2).2).1 ((@Rules.powEvenRules D 100 (@Rules.powEven
              50)).1) wad) hs) (((((@Rules.inv_rules true (P * D ^ 6)).2).2).2).1 ((((((@Rules.mul_rules true P (D ^
              6)).2).2).2).2).1 wad ((@Rules.powEvenRules D 6 (@Rules.powEven 3)).1)))))) rfl))) hus)

end OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc

end
end
