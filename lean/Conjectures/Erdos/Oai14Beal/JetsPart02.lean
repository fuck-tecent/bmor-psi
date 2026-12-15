import Conjectures.Erdos.Oai14Beal.Projection
import Conjectures.Erdos.Oai14Beal.TranscendencePart01
import Conjectures.Erdos.Oai14Beal.TranscendencePart02
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithLocal
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Teichmuller

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Jets/Prism.lean -/
section
section

noncomputable section

open NumberField

namespace OAI.NumberTheory.Beal.Jets

variable (p : Nat.Primes) (E : Type) [Field E] [NumberField E]

scoped instance : Fact (Nat.Prime p) := ⟨p.prop⟩

abbrev Slot := ℕ × (E →+* ℂ_[p])

structure Prism where

  R : Type
  [ring : CommRing R]

  of : 𝓞 E →+* R

  ev : Slot p E → R →+* ℂ_[p]
  ev_of (i) (x : 𝓞 E) : ev i (of x) = i.2 x
  norm_ev_le_one (i) (x : R) : ‖ev i x‖ ≤ 1

  isTeich : R → Prop
  teich_zero : isTeich 0
  teich_one : isTeich 1
  teich_mul {x y} : isTeich x → isTeich y → isTeich (x * y)
  teich_ne {x} : isTeich x → x ≠ 0 → ∀ i, ev i x ≠ 0
  teich_consistent {x} (hx : isTeich x) (s n : ℕ) (σ τ) :
    ev (s+n, τ) x = (ev (s, σ) x) ^ (p.val ^ n)

  teich : ℕ → ℂ_[p] → R
  isTeich_teich (s x) : isTeich (teich s x)
  ev_teich (s σ x) : ‖x‖ ≤ 1 → ev (s, σ) (teich s x) = x

  xi : ℕ → R
  xi_def (s) : xi s = p.val - teich s p.val
  eta : Slot p E → R
  xi_eq_prod (s) : xi s = ∏ σ, eta (s, σ)
  xi_regular (s) : xi s ∈ nonZeroDivisors _
  ker (i x) : ev i x = 0 ↔ eta i ∣ x
  ev_eta_ne {i j} : i ≠ j → ev i (eta j) ≠ 0

  D : ℂ_[p] → ℂ_[p]
  D_zero : D 0 = 0
  D_add (x y) : ‖D (x+y) - D x - D y‖ ≤ max ‖x‖ ‖y‖
  D_mul (x y) : ‖D (x*y) - x * D y - y * D x‖ ≤ ‖x‖ * ‖y‖

  clear (i : Slot p E) (a b : 𝓞 E) (x z : ℂ_[p]) (hx : ‖x‖ ≤ 1)
      (hz : ‖z‖ ≤ 1) (h : ‖z * D x‖ ≤ 1)
      (he : i.2 b = i.2 a * x) :
    eta i ^ 2 ∣ teich i.1 z * of b -
      of a * (teich i.1 z * teich i.1 x + xi i.1 * teich i.1 (z * D x))

  contact_discr [LinearOrder (E →+* ℂ_[p])] (s) :
    Real.log ‖(discr E : ℂ_[p])‖ ≥
      2 * ∑ σ, ∑ τ ∈ Finset.univ.filter (· < σ), Real.log ‖ev (s, σ) (eta (s, τ))‖
  contact_unram (hu : ‖(discr E : ℂ_[p])‖ = 1)
      (s) {σ τ} (hne : σ ≠ τ) :
    ‖ev (s, σ) (eta (s, τ))‖ = 1
  contact_frob (hu : ‖(discr E : ℂ_[p])‖ = 1)
      (s) (σ τ : E →+* ℂ_[p])
      (hf : ∀ x : 𝓞 E, ‖τ x - σ x ^ p.val‖ < 1) :
    ‖ev (s + 1, τ) (eta (s, σ))‖ = ‖(p.val : ℂ_[p])‖

instance instNumberTheoryBealJetsPrismPrismring : OAI.fieldType (@Prism.ring) := @Prism.ring

namespace Prism

variable {p E} (P : Prism p E)

def w (i : Slot p E) (x : P.R) : ℝ := -Real.log ‖P.ev i x‖ / p.val ^ i.1

lemma w_nonneg (i : Slot p E) (x : P.R) : 0 ≤ P.w i x :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (P.norm_ev_le_one ..)))
    (by positivity)

@[simp] lemma w_one (i : Slot p E) : P.w i 1 = 0 := by
  simp [w]

lemma w_mul {i : Slot p E} {x y : P.R} (hx : P.ev i x ≠ 0) (hy : P.ev i y ≠ 0) :
    P.w i (x * y) = P.w i x + P.w i y := by
  unfold w
  rw [map_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy),
    neg_add, add_div]

@[simp] lemma w_pow (i : Slot p E) (x : P.R) (n : ℕ) :
    P.w i (x ^ n) = n * P.w i x := by
  unfold w
  rw [map_pow, norm_pow, Real.log_pow, ← mul_div_assoc, mul_neg]

lemma teich_w {x} (hx : P.isTeich x) (i j : Slot p E) :
    P.w i x = P.w j x := by
  obtain ⟨s,σ⟩ := i
  obtain ⟨n,τ⟩ := j
  unfold w
  dsimp
  rw [← zero_add s, ← zero_add n,
    P.teich_consistent hx _ _ σ, P.teich_consistent hx _ _ σ]
  simp
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  field_simp

lemma eta_dvd_xi (i : Slot p E) : P.eta i ∣ P.xi i.1 := by
  rw [P.xi_eq_prod]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i.2)

lemma eta_regular (i : Slot p E) : P.eta i ∈ nonZeroDivisors _ := by
  obtain ⟨y, hy⟩ := P.eta_dvd_xi i
  have := P.xi_regular i.1
  rw [hy, mul_mem_nonZeroDivisors] at this
  exact this.1

@[simp] lemma ev_eta_self (i : Slot p E) : P.ev i (P.eta i) = 0 := (P.ker ..).mpr dvd_rfl

lemma eta_prime (i : Slot p E) : Prime (P.eta i) := by
  have : Nontrivial P.R := (P.ev i).domain_nontrivial
  refine ⟨nonZeroDivisors.ne_zero (P.eta_regular _), ?_, fun a b => ?_⟩
  · exact fun h => (h.map (P.ev i)).ne_zero (P.ev_eta_self _)
  · simp only [← P.ker, map_mul, mul_eq_zero]
    exact id

lemma teich_pow {x} (hx : P.isTeich x) (n : ℕ) : P.isTeich (x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using P.teich_one
  | succ n ih => rw [pow_succ]; exact P.teich_mul ih hx

lemma teich_prod {ι : Type*} (s : Finset ι) (x : ι → P.R) (h : ∀ i ∈ s, P.isTeich (x i)) :
    P.isTeich (∏ i ∈ s, x i) :=
  Finset.prod_induction x P.isTeich (fun _ _ => P.teich_mul) P.teich_one h

lemma w_prod {ι : Type*} (s : Finset ι) (x : ι → P.R) (i)
    (h : ∀ j ∈ s, P.ev i (x j) ≠ 0) :
    P.w i (∏ j ∈ s, x j) = ∑ j ∈ s, P.w i (x j) := by
  unfold w
  rw [map_prod, norm_prod, Real.log_prod (fun j hj => norm_ne_zero_iff.mpr (h j hj)),
    ← Finset.sum_neg_distrib, Finset.sum_div]

lemma common_teich {ι : Type*} (s : Finset ι) (f : ι → Slot p E) (n : ℕ) (c : P.R)
    (h : ∀ i ∈ s, P.ev (f i) c ≠ 0) :
    ∃ z b : P.R, P.isTeich z ∧ z ≠ 0 ∧
      (∀ j, P.w j z = n * ∑ i ∈ s, P.w (f i) c) ∧
      (∏ i ∈ s, P.eta (f i)) ^ n ∣ z - c * b := by
  let t (i : ι) := P.teich (f i).1 (P.ev (f i) c)
  have tt i : P.isTeich (t i) := P.isTeich_teich ..
  have et i : P.ev (f i) (t i) = P.ev (f i) c :=
    P.ev_teich _ (f i).2 _ (P.norm_ev_le_one ..)
  have nt j i (hi : i ∈ s) : P.ev j (t i) ≠ 0 := by
    apply P.teich_ne (tt i)
    intro h0
    exact h i hi ((et i).symm.trans (by rw [h0, map_zero]))
  obtain ⟨b, hb⟩ : c ∣ (∏ i ∈ s, t i) ^ n - (∏ i ∈ s, (t i - c)) ^ n := by
    rw [← Ideal.Quotient.eq_zero_iff_dvd]
    simp [map_prod]
  refine ⟨(∏ i ∈ s, t i) ^ n, b, P.teich_pow (P.teich_prod s t (fun i _ => tt i)) _, ?_, ?_, ?_⟩
  · intro h0
    let i : Slot p E := (0, Classical.ofNonempty)
    have := congrArg (P.ev i) h0
    rw [map_pow, map_prod, map_zero] at this
    exact (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (nt i))) this
  · intro j
    rw [w_pow, P.w_prod s t j (nt j)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [P.teich_w (tt i) j (f i)]
    simp [w, et]
  · rw [← hb, sub_sub_cancel]
    refine pow_dvd_pow_of_dvd (Finset.prod_dvd_prod_of_dvd _ _ (fun i hi => ?_)) _
    rw [← P.ker, map_sub, et, sub_self]

open scoped Classical

def coeta (i : Slot p E) : P.R := ∏ τ ∈ Finset.univ.erase i.2, P.eta (i.1, τ)

lemma coeta_mul (i) : P.coeta i * P.eta i = P.xi i.1 := by
  rw [mul_comm, P.xi_eq_prod]
  exact Finset.mul_prod_erase _ (fun τ => P.eta (i.1, τ)) (Finset.mem_univ i.2)

lemma ev_coeta_self (i) : P.ev i (P.coeta i) ≠ 0 := by
  rw [coeta, map_prod, Finset.prod_ne_zero_iff]
  intro τ hτ
  refine P.ev_eta_ne fun h => (Finset.mem_erase.mp hτ).1 ?_
  exact (congrArg Prod.snd h).symm

lemma ev_coeta_other {σ τ : E →+* ℂ_[p]} (h : σ ≠ τ) (s) :
    P.ev (s, σ) (P.coeta (s, τ)) = 0 := by
  rw [P.ker]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)

lemma bezout (s : ℕ) (c : P.R) (hc : ∀ σ, P.ev (s, σ) c ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    ∃ z b : P.R, P.isTeich z ∧ z ≠ 0 ∧
      P.xi s ^ n ∣ z - ∑ σ, P.coeta (s, σ) ^ n * c * b := by
  let x := ∑ σ, P.coeta (s, σ) ^ n * c
  have hx σ : P.ev (s, σ) x ≠ 0 := by
    unfold x
    rw [map_sum, Finset.sum_eq_single_of_mem σ (Finset.mem_univ _)]
    · rw [map_mul, map_pow]
      exact mul_ne_zero (pow_ne_zero _ (P.ev_coeta_self _)) (hc _)
    · rintro τ _ h
      rw [map_mul, map_pow, P.ev_coeta_other (Ne.symm h), zero_pow hn, zero_mul]
  obtain ⟨z, b, hz, hnz, _, hd⟩ := P.common_teich Finset.univ (fun σ => (s, σ)) n x (fun σ _ => hx σ)
  refine ⟨z, b, hz, hnz, ?_⟩
  rw [P.xi_eq_prod, ← Finset.sum_mul]
  exact hd

end Prism
end OAI.NumberTheory.Beal.Jets

end
end
end

/- OAI/NumberTheory/Beal/Jets/PrismLift.lean -/
section
section

noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open NumberField

open OAI.NumberTheory.Transcendence.Arith.Local in
abbrev OC (p : Nat.Primes) := OAI.NumberTheory.Transcendence.Arith.Local.integers ℂ_[p]

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]

structure Prism.Lifts (P : Prism p K) : Prop where
  lift (m : ℕ) {A B : Type} [CommRing A] [CommRing B]
    (hp : (p.val : B) = 0) (c : OC p →+* B)
    (o : 𝓞 K →+* A) (f : WittVector p B →+* A) :
    ∃ φ : P.R →+* A, (∀ x, φ (P.of x) = o x) ∧
      ∀ x, P.isTeich x → ∃ z : OC p,
        φ x = f (WittVector.teichmuller p (c z)) ∧
        ∀ σ, P.ev (0, σ) x = (z : ℂ_[p]) ^ (p.val ^ m)

  hom_ext {A : Type} [CommRing A] (hp : IsNilpotent (p.val : A)) (f g : P.R →+* A)
    (ho : ∀ x, f (P.of x) = g (P.of x))
    (ht : ∀ x, P.isTeich x → f x = g x) :
    f = g

def Prisms (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ p : Nat.Primes, ∃ P : Prism p K, P.Lifts

end OAI.NumberTheory.Beal.Jets

end
end
end

/- OAI/NumberTheory/Beal/Jets/FontaineBase.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets

open OAI.NumberTheory.Transcendence.Arith.Local

structure Fontaine (p : Nat.Primes) where
  A : Type
  [ring : CommRing A]
  [domain : IsDomain A]
  θ : A →+* ℂ_[p]
  norm_le (x) : ‖θ x‖ ≤ 1
  unit {x} : ‖θ x‖ = 1 → IsUnit x
  T : Submonoid A
  T_zero : 0 ∈ T
  T_dvd {x y} : x ∈ T → y ∈ T → ‖θ y‖ ≤ ‖θ x‖ → x ∣ y
  bracket : ℂ_[p] → A
  bracket_mem (x) : bracket x ∈ T
  bracket_spec {x} : ‖x‖ ≤ 1 → θ (bracket x) = x
  ker (x) : θ x = 0 → p.val - bracket p.val ∣ x
  frob (s : ℕ) : A ≃+* A
  frob_mem (s) {x} : x ∈ T → (frob s).symm x ∈ T
  frob_teich (s) {x} : x ∈ T → frob s x = x ^ (p.val ^ s)

  lift (m : ℕ) {B : Type} [CommRing B] (hp : (p.val : B) = 0) (c : OC p →+* B) :
    ∃ f : A →+* WittVector p B, ∀ x ∈ T, ∃ z : OC p,
      f x = WittVector.teichmuller p (c z) ∧ θ x = (z : ℂ_[p]) ^ (p.val ^ m)
  hom_ext {B : Type} [CommRing B] (hp : IsNilpotent (p.val : B)) (f g : A →+* B) :
    (∀ x ∈ T, f x = g x) → f = g

namespace Fontaine

instance instNumberTheoryBealJetsFontaineBasering : OAI.fieldType (@ring) := @ring
instance instNumberTheoryBealJetsFontaineBasedomain : OAI.fieldType (@domain) := @domain

variable {p : Nat.Primes} (F : Fontaine p)

lemma T_zero_of {x} (h : x ∈ F.T) (hx : F.θ x = 0) : x = 0 :=
  zero_dvd_iff.mp <| F.T_dvd F.T_zero h (by simp [hx])

@[simp] lemma bracket_zero : F.bracket 0 = 0 :=
  F.T_zero_of (F.bracket_mem _) (F.bracket_spec (by simp))

def atShift (s) := F.θ.comp (F.frob s).toRingHom

lemma atShift_apply (s x) : F.atShift s x = F.θ (F.frob s x) := rfl

lemma norm_atShift_le (s x) : ‖F.atShift s x‖ ≤ 1 := F.norm_le _

lemma unit_atShift {s x} (h : ‖F.atShift s x‖ = 1) : IsUnit x := by
  rw [atShift_apply] at h
  simpa using (F.unit h).map (F.frob s).symm

lemma atShift_T (s) {x} (hx : x ∈ F.T) : F.atShift s x = F.θ x ^ (p.val ^ s) := by
  rw [atShift_apply, F.frob_teich s hx, map_pow]

lemma atShift_T_ne (s) {x} (hx : x ∈ F.T) (hne : x ≠ 0) : F.atShift s x ≠ 0 := by
  rw [F.atShift_T s hx]
  exact pow_ne_zero _ (mt (F.T_zero_of hx) hne)

lemma atShift_add_T (s n) {x} (hx : x ∈ F.T) :
    F.atShift (s+n) x = F.atShift s x ^ (p.val ^ n) := by
  rw [F.atShift_T _ hx, F.atShift_T _ hx, pow_add, pow_mul]

def br (s) (x) := (F.frob s).symm (F.bracket x)

lemma br_mem (s x) : F.br s x ∈ F.T := F.frob_mem s (F.bracket_mem _)

@[simp] lemma frob_br (s x) : F.frob s (F.br s x) = F.bracket x :=
  (F.frob s).apply_symm_apply _

lemma br_spec (s) {x} (hx : ‖x‖ ≤ 1) : F.atShift s (F.br s x) = x := by
  rw [atShift_apply, frob_br, F.bracket_spec hx]

lemma br_succ (s) {x} (hx : ‖x‖ ≤ 1) : F.atShift (s+1) (F.br s x) = x ^ p.val := by
  rw [F.atShift_add_T _ _ (F.br_mem ..), F.br_spec _ hx, pow_one]

def param := p.val - F.bracket p.val

@[simp] lemma θ_param : F.θ F.param = 0 := by
  rw [param, map_sub, map_natCast, F.bracket_spec (norm_p_lt_one _ _).le, sub_self]

def ξ (s) := p.val - F.br s p.val

@[simp] lemma frob_ξ (s) : F.frob s (F.ξ s) = F.param := by simp [ξ, param]

@[simp] lemma atShift_ξ (s) : F.atShift s (F.ξ s) = 0 := by simp [atShift_apply]

lemma dvd_of_atShift {s x} (hx : F.atShift s x = 0) : F.ξ s ∣ x := by
  have h : F.param ∣ F.frob s x := F.ker _ hx
  rw [← F.frob_ξ s] at h
  simpa only [RingEquiv.symm_apply_apply] using map_dvd (F.frob s).symm h

lemma norm_sub_of_lt {x y : ℂ_[p]} (h : ‖y‖ < ‖x‖) : ‖x-y‖ = ‖x‖ := by
  have : ‖-y‖ < ‖x‖ := by simpa
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne',
    max_eq_left this.le]

lemma normP_pos (p : Nat.Primes) : 0 < ‖(p.val : ℂ_[p])‖ := by
  exact norm_pos_iff.mpr (by exact_mod_cast p.prop.ne_zero)

lemma normP_pow_lt {k} (hk : 1 < k) :
    ‖(p.val : ℂ_[p]) ^ k‖ < ‖(p.val : ℂ_[p])‖ := by
  simpa only [norm_pow, pow_one] using
    pow_lt_pow_right_of_lt_one₀ (normP_pos p) (norm_p_lt_one _ _) hk

lemma norm_succ_ξ (s) : ‖F.atShift (s+1) (F.ξ s)‖ = ‖(p.val : ℂ_[p])‖ := by
  rw [ξ, map_sub, map_natCast, F.br_succ _ (norm_p_lt_one _ _).le]
  exact norm_sub_of_lt (normP_pow_lt p.prop.one_lt)

lemma atShift_ξ_ne {s t} (hne : t ≠ s) : F.atShift t (F.ξ s) ≠ 0 := by
  rw [ξ, map_sub, map_natCast, sub_ne_zero, ne_comm]
  intro ht
  have hs := F.br_spec s (norm_p_lt_one p _).le
  have H {x} (hx : x ∈ F.T) {i j} (h : i < j)
      (hi : F.atShift i x = p.val) (hj : F.atShift j x = p.val) : False := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h.le
    rw [F.atShift_add_T _ _ hx, hi] at hj
    exact (normP_pow_lt (one_lt_pow₀ p.prop.one_lt (by omega))).ne (congrArg norm hj)
  rcases hne.lt_or_gt with h|h
  · exact H (F.br_mem ..) h ht hs
  · exact H (F.br_mem ..) h hs ht

lemma ξ_ne (s) : F.ξ s ≠ 0 := fun h =>
  F.atShift_ξ_ne (Nat.succ_ne_self s) (by rw [h, map_zero])

lemma param_ne : F.param ≠ 0 := by
  rw [← F.frob_ξ 0]
  exact (map_ne_zero_iff _ (F.frob _).injective).mpr (F.ξ_ne _)

end Fontaine
end OAI.NumberTheory.Beal.Jets

end
end
end

/- OAI/NumberTheory/Beal/Jets/FontaineDual.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets

namespace Fontaine

open DualNumber TrivSqZeroExt

section

variable {K : Type} [Field K] [CharZero K] {S : Type} [CommRing S]

private lemma dual_sq_zero (f : S →+* K) (u : S)
    (surj : Function.Surjective f)
    (ker : ∀ x, f x = 0 ↔ u ∣ x) (hu : u ≠ 0) (hsq : u^2 = 0) :
    ∃ g : S →+* K[ε], (∀ x, fst (g x) = f x) ∧ snd (g u) = -1 := by
  have := OAI.NumberTheory.Transcendence.formallySmooth_charZero ℚ K
  have : Algebra.FormallySmooth ℤ ℚ := .of_isLocalization (nonZeroDivisors ℤ)
  have : Algebra.FormallySmooth ℤ K := .comp ℤ ℚ K
  have nil : IsNilpotent (RingHom.ker f.toIntAlgHom) := by
    have : RingHom.ker f.toIntAlgHom = Ideal.span {u} := by
      ext x
      exact (ker x).trans Ideal.mem_span_singleton.symm
    exact ⟨2, by rw [this, Ideal.span_singleton_pow, hsq, Ideal.span_singleton_eq_bot.mpr rfl]; rfl⟩
  let a := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id ℤ K) f.toIntAlgHom surj nil
  have ha x : f (a x) = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id ℤ K) f.toIntAlgHom surj nil x
  let b := DualNumber.lift ⟨(a,-u), by simpa [sq] using hsq, fun _ => Commute.all ..⟩
  have hb (x : K[ε]) : b x = a (fst x) + a (snd x) * -u := rfl
  have hf x : f (b x) = fst x := by simp [hb, ha, (ker _).mpr dvd_rfl]
  have lift x : u ∣ x - a (f x) := (ker _).mp (by simp [ha])
  have bij : Function.Bijective b := by
    constructor
    · refine (injective_iff_map_eq_zero b).mpr ?_
      intro x hx
      have h : fst x = 0 := by rw [← hf, hx, map_zero]
      refine TrivSqZeroExt.ext h ?_
      change snd x = 0
      by_contra hn
      rw [hb, h, map_zero, zero_add] at hx
      exact neg_ne_zero.mpr hu (((isUnit_iff_ne_zero.mpr hn).map a).mul_right_eq_zero.mp hx)
    · intro x
      obtain ⟨y,hy⟩ := lift x
      obtain ⟨z,hz⟩ := lift y
      refine ⟨⟨f x, -f y⟩, (hb _).trans ?_⟩
      change a (f x) + a (-f y) * -u = x
      rw [map_neg]
      linear_combination -hy - u * hz - z * hsq
  let e := AlgEquiv.ofBijective b bij
  refine ⟨e.symm.toRingEquiv.toRingHom, fun x => ?_, ?_⟩
  · exact (hf (e.symm x)).symm.trans (congrArg f (e.apply_symm_apply x))
  · have : e.symm u = ⟨0,-1⟩ := e.symm_apply_eq.mpr
      ((hb ⟨0,-1⟩).trans (show a 0 + a (-1) * -u = u from by simp)).symm
    exact congrArg snd this

private lemma dual_surj [IsDomain S] (f : S →+* K) (u : S)
    (surj : Function.Surjective f)
    (ker : ∀ x, f x = 0 ↔ u ∣ x) (hu : u ≠ 0) :
    ∃ g : S →+* K[ε], (∀ x, fst (g x) = f x) ∧ snd (g u) = -1 := by
  have h0 := (ker _).mpr dvd_rfl
  let q := Ideal.Quotient.mk (Ideal.span {u^2})
  let f' := Ideal.Quotient.lift (Ideal.span {u^2}) f
    (by
      intro x hx
      exact (ker x).mpr ((dvd_pow_self _ two_ne_zero).trans (Ideal.mem_span_singleton.mp hx)))
  have hne : q u ≠ 0 := by
    intro h
    unfold q at h
    rw [Ideal.Quotient.eq_zero_iff_dvd] at h
    obtain ⟨x,hx⟩ := h
    have : 1 = u*x := mul_left_cancel₀ hu (by linear_combination hx)
    have := congrArg f this
    simp [h0] at this
  have hk y : f' y = 0 ↔ q u ∣ y := by
    constructor
    · obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
      exact fun h => map_dvd q ((ker x).mp h)
    · rintro ⟨z,rfl⟩
      rw [map_mul, show f' (q u) = 0 from h0, zero_mul]
  have hsq : q u ^ 2 = 0 := by
    unfold q
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_dvd]
  obtain ⟨g,hg,hgu⟩ := dual_sq_zero f' (q u)
    (Ideal.Quotient.lift_surjective_of_surjective _ _ surj) hk hne hsq
  exact ⟨g.comp q, fun x => hg (q x), hgu⟩

end

variable {p : Nat.Primes} (F : Fontaine p)

lemma exists_dual :
    ∃ g : F.A →+* DualNumber ℂ_[p], (∀ x, fst (g x) = F.θ x) ∧ snd (g F.param) = -1 := by
  let P := RingHom.ker F.θ
  have : P.IsPrime := RingHom.ker_isPrime _
  let L := Localization.AtPrime P
  let i := algebraMap F.A L
  have hu (y : P.primeCompl) : IsUnit (F.θ y) := isUnit_iff_ne_zero.mpr y.property
  let f : L →+* ℂ_[p] := IsLocalization.lift hu
  have hf x : f (i x) = F.θ x := IsLocalization.lift_eq hu x
  have surj : Function.Surjective f := by
    refine (IsLocalization.lift_surjective_iff hu).mpr (fun x => ?_)
    by_cases hx : ‖x‖ ≤ 1
    · exact ⟨(F.bracket x,1), by simp [F.bracket_spec hx]⟩
    have hn : x ≠ 0 := by rintro rfl; simp at hx
    have he : F.θ (F.bracket x⁻¹) = x⁻¹ :=
      F.bracket_spec (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.mp hx).le)
    have : F.θ (F.bracket x⁻¹) ≠ 0 := he.symm ▸ inv_ne_zero hn
    exact ⟨(1, ⟨F.bracket x⁻¹, this⟩), by simp [he,hn]⟩
  have hk x : f x = 0 ↔ i F.param ∣ x := by
    have h : (RingHom.ker f).under F.A = Ideal.span {F.param} := by
      ext y
      rw [Ideal.mem_span_singleton]
      change f (i y) = 0 ↔ _
      rw [hf]
      refine ⟨F.ker y, ?_⟩
      rintro ⟨z,rfl⟩
      simp
    rw [← RingHom.mem_ker, ← IsLocalization.map_under P.primeCompl L (RingHom.ker f), h,
      Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  have hinj : Function.Injective i := IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors
  obtain ⟨g,hg,hgu⟩ := dual_surj f _ surj hk ((map_ne_zero_iff _ hinj).mpr F.param_ne)
  exact ⟨g.comp i, fun x => (hg (i x)).trans (hf x), hgu⟩

def dual := F.exists_dual.choose

@[simp] lemma fst_dual x : fst (F.dual x) = F.θ x := F.exists_dual.choose_spec.1 x

@[simp] lemma snd_dual_param : snd (F.dual F.param) = -1 := F.exists_dual.choose_spec.2

def Fraction (x : DualNumber ℂ_[p]) : Prop :=
  ∃ a ∈ F.T, ∃ b ∈ F.T, F.θ b ≠ 0 ∧ x * F.dual b = F.dual a

lemma frac_mul {x y} (hx : F.Fraction x) (hy : F.Fraction y) : F.Fraction (x*y) := by
  obtain ⟨a,ha,b,hb,b0,he⟩ := hx
  obtain ⟨c,hc,d,hd,d0,he'⟩ := hy
  exact ⟨_, mul_mem ha hc, _, mul_mem hb hd, by rw [map_mul]; exact mul_ne_zero b0 d0,
    by rw [map_mul, mul_mul_mul_comm, he, he', map_mul]⟩

lemma frac_range {x} (hx : F.Fraction x) (h : ‖fst x‖ ≤ 1) : x ∈ F.dual.range := by
  obtain ⟨a,ha,b,hb,b0,he⟩ := hx
  have hn : ‖F.θ a‖ ≤ ‖F.θ b‖ := by
    rw [← F.fst_dual a, ← he, fst_mul, F.fst_dual, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  obtain ⟨c,rfl⟩ := F.T_dvd hb ha hn
  have hu : IsUnit (F.dual b) := by rwa [isUnit_iff_isUnit_fst, F.fst_dual, isUnit_iff_ne_zero]
  exact ⟨c, hu.mul_left_cancel (by rw [← map_mul, ← he, mul_comm])⟩

def jet (x : ℂ_[p]) : DualNumber ℂ_[p] :=
  if ‖x‖ ≤ 1 then F.dual (F.bracket x) else (F.dual (F.bracket x⁻¹))⁻¹

lemma jet_spec x : fst (F.jet x) = x ∧ F.Fraction (F.jet x) := by
  unfold jet
  split
  next h =>
    rw [F.fst_dual, F.bracket_spec h]
    exact ⟨rfl, _, F.bracket_mem x, _, F.T.one_mem, by simp, by simp⟩
  next h =>
    have hn : x ≠ 0 := by rintro rfl; simp at h
    have hs : F.θ (F.bracket x⁻¹) = x⁻¹ :=
      F.bracket_spec (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.mp h).le)
    rw [fst_inv, F.fst_dual, hs, inv_inv]
    have hne : F.θ (F.bracket x⁻¹) ≠ 0 := by rw [hs]; exact inv_ne_zero hn
    refine ⟨rfl, _, F.T.one_mem, _, F.bracket_mem _, hne, ?_⟩
    rw [map_one]
    exact TrivSqZeroExt.inv_mul_cancel (by rwa [F.fst_dual])

@[simp] lemma fst_jet x : fst (F.jet x) = x := (F.jet_spec x).1

def D (x : ℂ_[p]) := snd (F.jet x)

lemma D_of {x} (hx : ‖x‖ ≤ 1) : snd (F.dual (F.bracket x)) = F.D x := by
  rw [D, jet, ite_eq_left hx]

@[simp] lemma D_zero : F.D 0 = 0 := by rw [← F.D_of (by simp)]; simp

lemma range_bound {x} (hx : x ∈ F.dual.range) (h0 : fst x = 0) : ‖snd x‖ ≤ 1 := by
  obtain ⟨a,rfl⟩ := hx
  rw [F.fst_dual] at h0
  obtain ⟨b,rfl⟩ : F.param ∣ a := F.ker _ h0
  rw [map_mul, DualNumber.snd_mul, F.snd_dual_param, F.fst_dual,
    F.fst_dual, F.θ_param, zero_mul, zero_add, neg_one_mul, norm_neg]
  exact F.norm_le _

lemma scale_mem (z : ℂ_[p]) {x} (hx : F.Fraction x) (h : ‖fst x‖ ≤ ‖z‖) :
    F.jet z⁻¹ * x ∈ F.dual.range := by
  refine F.frac_range (F.frac_mul (F.jet_spec _).2 hx) ?_
  rw [fst_mul, F.fst_jet, norm_mul, norm_inv, ← div_eq_inv_mul]
  exact div_le_one_of_le₀ h (norm_nonneg _)

lemma scale_bound {x} {z : ℂ_[p]} (hz : z ≠ 0) (h0 : fst x = 0)
    (hr : F.jet z⁻¹ * x ∈ F.dual.range) :
    ‖snd x‖ ≤ ‖z‖ := by
  have := F.range_bound hr (by rw [fst_mul, h0, mul_zero])
  rwa [DualNumber.snd_mul, F.fst_jet, h0, mul_zero, add_zero, norm_mul, norm_inv,
    ← div_eq_inv_mul, div_le_one (norm_pos_iff.mpr hz)] at this

lemma D_add x y : ‖F.D (x+y) - F.D x - F.D y‖ ≤ max ‖x‖ ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨z, hz⟩ : ∃ z : ℂ_[p], ‖z‖ = max ‖x‖ ‖y‖ :=
    (max_choice ..).elim (fun h => ⟨x, h.symm⟩) (fun h => ⟨y, h.symm⟩)
  have hn : 0 < ‖z‖ := hz.symm ▸ lt_of_lt_of_le (norm_pos_iff.mpr hx) (le_max_left ..)
  rw [← hz]
  refine F.scale_bound (x := F.jet (x+y) - F.jet x - F.jet y) (norm_pos_iff.mp hn)
    (by simp) ?_
  rw [mul_sub, mul_sub]
  refine sub_mem (sub_mem ?_ ?_) ?_
  all_goals
    apply F.scale_mem _ (F.jet_spec _).2
    rw [F.fst_jet, hz]
  · exact IsUltrametricDist.norm_add_le_max ..
  · exact le_max_left ..
  · exact le_max_right ..

lemma D_mul x y : ‖F.D (x*y) - x * F.D y - y * F.D x‖ ≤ ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have h : ‖snd (F.jet (x*y) - F.jet x * F.jet y)‖ ≤ ‖x*y‖ := by
    refine F.scale_bound (x := F.jet (x*y) - F.jet x * F.jet y)
      (mul_ne_zero hx hy) (by rw [fst_sub, fst_mul, F.fst_jet, F.fst_jet, F.fst_jet, sub_self]) ?_
    rw [mul_sub]
    exact sub_mem (F.scale_mem (x*y) (F.jet_spec (x*y)).2 (by rw [F.fst_jet]))
      (F.scale_mem (x*y) (F.frac_mul (F.jet_spec x).2 (F.jet_spec y).2)
        (by rw [fst_mul, F.fst_jet, F.fst_jet]))
  rw [snd_sub, DualNumber.snd_mul, F.fst_jet, F.fst_jet, norm_mul] at h
  rw [sub_sub, mul_comm y (F.D x)]
  exact h

end Fontaine
end OAI.NumberTheory.Beal.Jets

end
end
end

/- OAI/NumberTheory/Beal/Jets/FontaineWitt.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets

namespace WittBuild

open OAI.NumberTheory.Transcendence.Arith.Local

variable (p : Nat.Primes)

local instance : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun h => (norm_p_integers_lt_one p ℂ_[p]).ne (isUnit_iff_norm.mp h)⟩

abbrev B := PreTilt (OC p) p
abbrev W := WittVector p (B p)

local instance : IsDomain (B p) :=
  PreTilt.isDomain _ _ _ valuation_integers _

open Perfection

def seq : B p ≃* Perfection (OC p) p :=
  (quotientMulEquiv p (Ideal.span {(p.val : OC p)})).symm

variable {p}

lemma seq_zero (x : B p) :
    coeffMonoidHom _ _ 0 (seq p x) = x.untilt :=
  coeff_zero_symm_quotientMulEquiv _

lemma seq_dvd {x y : Perfection (OC p) p}
    (h : ‖coeffMonoidHom _ _ 0 y‖ ≤ ‖coeffMonoidHom _ _ 0 x‖) : x ∣ y := by
  let a i : ℂ_[p] := coeffMonoidHom (OC p) p i x
  let b i : ℂ_[p] := coeffMonoidHom (OC p) p i y
  have hi i : ‖b i‖ ≤ ‖a i‖ := by
    change ‖coeffMonoidHom _ _ i y‖ ≤ ‖coeffMonoidHom _ _ i x‖
    apply le_of_pow_le_pow_left₀ (pow_ne_zero i p.prop.ne_zero) (norm_nonneg _)
    rwa [← norm_pow, ← norm_pow, coeffMonoidHom_pow_p_pow_self, coeffMonoidHom_pow_p_pow_self]
  let z i : OC p := ⟨b i / a i, by
    change ‖_‖ ≤ 1
    rw [norm_div]
    exact div_le_one_of_le₀ (hi i) (norm_nonneg _)⟩
  have hz i : z (i+1) ^ p.val = z i := by
    apply Subtype.ext
    change (b (i+1) / a (i+1)) ^ p.val = b i / a i
    rw [div_pow]
    exact congrArg₂ (· / ·)
      (congrArg Subtype.val (coeffMonoidHom_pow_p' y i))
      (congrArg Subtype.val (coeffMonoidHom_pow_p' x i))
  refine ⟨⟨z,hz⟩, extMonoid fun i => Subtype.ext ?_⟩
  change b i = a i * (b i / a i)
  by_cases ha : a i = 0
  · have : b i = 0 := by simpa [ha] using hi i
    rw [this, ha, zero_mul]
  · rw [mul_div_cancel₀ _ ha]

lemma dvd_of_untilt {x y : B p} (h : ‖y.untilt‖ ≤ ‖x.untilt‖) : x ∣ y := by
  have h' : seq p x ∣ seq p y := seq_dvd (by rwa [seq_zero, seq_zero])
  simpa using map_dvd (seq p).symm h'

lemma surj_untilt (z : OC p) : ∃ x : B p, x.untilt = z := by
  have H (x : OC p) : ∃ y, y ^ p.val = x := by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ_[p]) p.prop.pos
    exact ⟨⟨a, show ‖a‖ ≤ 1 from le_of_pow_le_pow_left₀ p.prop.ne_zero zero_le_one
      (by rw [one_pow, ← norm_pow, ha]; exact x.property)⟩, Subtype.ext ha⟩
  choose f hf using H
  let y : Perfection (OC p) p := ⟨fun i => f^[i] z, fun i => by
    dsimp only
    rw [Function.iterate_succ_apply', hf]⟩
  obtain ⟨x, hx⟩ := (seq p).surjective y
  exact ⟨x, by rw [← seq_zero, hx]; rfl⟩

lemma adic_dvd {R} [CommRing R] (c : R) [IsAdicComplete (Ideal.span {c}) R]
    (N : Ideal R) {x} (hx : x ∈ N)
    (h : ∀ y ∈ N, ∃ a, ∃ z ∈ N, y - a * x = c * z)
    (y) (hy : y ∈ N) : x ∣ y := by
  let f : R →ₗ[R] N := LinearMap.toSpanSingleton R N ⟨x, hx⟩
  have : IsHausdorff (Ideal.span {c}) N := by
    refine AdicCompletion.of_injective_iff.mp (fun a b hab => N.injective_subtype ?_)
    apply AdicCompletion.of_injective (Ideal.span {c})
    rw [← AdicCompletion.map_of, ← AdicCompletion.map_of, hab]
  have hs : Function.Surjective f := by
    apply surjective_of_mkQ_comp_surjective (I := Ideal.span {c})
    intro q
    obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨a, z, hz, he⟩ := h t t.property
    refine ⟨a, Eq.symm ((Submodule.Quotient.eq _ (y := f a)).mpr ?_)⟩
    rw [show t - f a = c • (⟨z, hz⟩ : N) from Subtype.ext he]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
  obtain ⟨a, ha⟩ := hs ⟨y, hy⟩
  exact ⟨a, (show y = a * x from congrArg Subtype.val ha.symm).trans (mul_comm ..)⟩

open WittVector

def θ (p : Nat.Primes) : W p →+* ℂ_[p] :=
  (algebraMap (OC p) _).comp (fontaineTheta (OC p) p)

lemma norm_le (x : W p) : ‖θ p x‖ ≤ 1 :=
  (fontaineTheta (OC p) p x).property

lemma θ_t (x : B p) : θ p (WittVector.teichmuller p x) = x.untilt :=
  congrArg Subtype.val (fontaineTheta_teichmuller x)

lemma diff (x : W p) :
    ‖θ p x - ((constantCoeff x).untilt : ℂ_[p])‖ ≤ ‖(p.val : ℂ_[p])‖ := by
  have h : (p.val : OC p) ∣ fontaineTheta (OC p) p x - (constantCoeff x).untilt := by
    rw [← Ideal.Quotient.eq_zero_iff_dvd, map_sub, mk_fontaineTheta,
      PreTilt.mk_untilt_eq_coeff_zero, constantCoeff_apply, sub_self]
  exact dvd_iff_norm_le.mp h

lemma unit {x : W p} (hx : ‖θ p x‖ = 1) : IsUnit x := by
  have h : ‖(constantCoeff x).untilt‖ = 1 := by
    have hd := (diff x).trans_lt ((norm_p_lt_one _ _).trans_eq hx.symm)
    have := Fontaine.norm_sub_of_lt hd
    rw [sub_sub_cancel, hx] at this
    exact this
  have h₀ : IsUnit (constantCoeff x) := isUnit_iff_dvd_one.mpr
    (dvd_of_untilt (by rw [h, map_one]; exact (1 : OC p).property))
  exact (mkUnit (A := x) (a := h₀.unit) rfl).isUnit

lemma ker {u : B p} (hu : (u.untilt : ℂ_[p]) = p.val)
    (x : W p) (hx : θ p x = 0) :
    p.val - WittVector.teichmuller p u ∣ x := by
  let ξ : W p := p.val - WittVector.teichmuller p u
  have hξ : θ p ξ = 0 := by simp [ξ, θ_t, hu]
  refine adic_dvd (p.val : W p) (RingHom.ker (θ p)) hξ ?_ x hx
  intro y hy
  change θ p y = 0 at hy
  obtain ⟨a,ha⟩ : u ∣ constantCoeff y := by
    apply dvd_of_untilt
    have := diff y
    rw [hy, zero_sub, norm_neg, ← hu] at this
    exact this
  obtain ⟨z,hz⟩ : (p.val : W p) ∣ y - -(WittVector.teichmuller p a) * ξ := by
    rw [← Ideal.mem_span_singleton, ← ker_constantCoeff, RingHom.mem_ker]
    unfold ξ
    rw [map_sub, map_mul, map_sub, map_neg, map_natCast, CharP.cast_eq_zero, ha]
    simp [mul_comm]
  refine ⟨_, z, ?_, hz⟩
  have := congrArg (θ p) hz.symm
  rw [map_mul, map_natCast, map_sub, hy, map_mul, hξ, mul_zero, sub_zero] at this
  exact (mul_eq_zero.mp this).resolve_left (norm_ne_zero_iff.mp (Fontaine.normP_pos p).ne')

variable (p)

abbrev φ (s) := iterateFrobeniusEquiv (B p) p s

def Φ (s : ℕ) : W p ≃+* W p :=
  RingEquiv.ofBijective (WittVector.map (φ p s).toRingHom)
    ⟨map_injective _ (φ p s).injective, map_surjective _ (φ p s).surjective⟩

abbrev t : B p →* W p := WittVector.teichmuller p

lemma Φ_t (s) (x) : Φ p s (t p x) = t p (φ p s x) :=
  map_teichmuller p (φ p s).toRingHom x

lemma root (s) (x) : ((φ p s).symm x) ^ (p.val ^ s) = x := by
  exact (φ p s).apply_symm_apply x

def flat (x : ℂ_[p]) : B p :=
  if h : ‖x‖ ≤ 1 then (surj_untilt (p := p) ⟨x,h⟩).choose else 0

lemma untilt_flat (x) (hx : ‖x‖ ≤ 1) :
    ((flat p x).untilt : ℂ_[p]) = x := by
  rw [flat, dite_eq_left hx]
  exact congrArg Subtype.val (surj_untilt _).choose_spec

lemma lift (m : ℕ) {S : Type} [CommRing S] (hp : (p.val : S) = 0) (c : OC p →+* S) :
    ∃ f : W p →+* WittVector p S, ∀ x ∈ MonoidHom.mrange (t p), ∃ z : OC p,
      f x = WittVector.teichmuller p (c z) ∧ θ p x = (z : ℂ_[p]) ^ (p.val ^ m) := by
  have hc : Ideal.span {(p.val : OC p)} ≤ RingHom.ker c := by
    rwa [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
  let g := Ideal.Quotient.lift _ c hc
  let j := (g.comp (PreTilt.coeff 0)).comp (φ p m).symm.toRingHom
  refine ⟨WittVector.map j, ?_⟩
  rintro _ ⟨x,rfl⟩
  let y := (φ p m).symm x
  refine ⟨y.untilt, (map_teichmuller p j x).trans (congrArg _ ?_), (θ_t x).trans ?_⟩
  · exact congrArg g (PreTilt.mk_untilt_eq_coeff_zero y).symm
  · exact congrArg Subtype.val (show x.untilt = y.untilt ^ (p.val ^ m) from
      (congrArg PreTilt.untilt (root p m x).symm).trans (map_pow _ y _))

def model : Fontaine p where
  A := W p
  θ := θ p
  norm_le := norm_le
  unit := unit
  T := MonoidHom.mrange (t p)
  T_zero := ⟨0, by simp [t]⟩
  T_dvd := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ h
    unfold t at h
    rw [θ_t, θ_t] at h
    exact map_dvd (t p) (dvd_of_untilt h)
  bracket x := t p (flat p x)
  bracket_mem _ := ⟨_, rfl⟩
  bracket_spec hx := (θ_t _).trans (untilt_flat p _ hx)
  ker := ker (untilt_flat p _ (norm_p_lt_one _ _).le)
  frob := Φ p
  frob_mem := by
    rintro s _ ⟨x,rfl⟩
    refine ⟨(φ p s).symm x, (Φ p s).injective ?_⟩
    rw [Φ_t, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  frob_teich := by
    rintro s _ ⟨x,rfl⟩
    rw [Φ_t, ← map_pow]
    rfl
  lift m := lift p m
  hom_ext hp f g h := eq_of_apply_teichmuller_eq f g hp (fun x => h _ ⟨x,rfl⟩)

end WittBuild

theorem nonempty_fontaine (p : Nat.Primes) : Nonempty (Fontaine p) :=
  ⟨WittBuild.model p⟩

end OAI.NumberTheory.Beal.Jets

end
end

/- OAI/NumberTheory/Beal/Jets/PrismTensor.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets

namespace Fontaine

open NumberField Module
open OAI.NumberTheory.Transcendence Arith

abbrev Branch (p : Nat.Primes) (K : Type) [Field K] := K →+* ℂ_[p]

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]

lemma branch_norm (σ : Branch p K) (x : 𝓞 K) : ‖σ x‖ ≤ 1 := by
  rw [← PPlace.abv_ofHom p]
  exact (PPlace.ofHom p σ).val.abv_le_one x

omit [NumberField K] in
def restriction (σ : Branch p K) : 𝓞 K →+* ℂ_[p] :=
  σ.comp (algebraMap (𝓞 K) K)

lemma branch_ext {σ τ : Branch p K} (h : ∀ x : 𝓞 K, σ x = τ x) : σ = τ :=
  IsFractionRing.ringHom_ext (A := 𝓞 K) h

variable (p K) in
lemma branch_card : Fintype.card (Branch p K) = finrank ℤ (𝓞 K) := by
  rw [RingOfIntegers.rank]
  exact NumberField.Embeddings.card ..

variable (p K) in
def arithBasis : Basis (Branch p K) ℤ (𝓞 K) :=
  (Module.finBasis ℤ (𝓞 K)).reindex (Fintype.equivFinOfCardEq (branch_card p K)).symm

lemma branch_det [DecidableEq (Branch p K)] :
    (Matrix.of fun σ τ : Branch p K => σ (arithBasis p K τ)).det ^ 2 =
      (discr K : ℂ_[p]) := by
  let s (σ : Branch p K) : Sol (Int.castRingHom ℂ_[p]) (𝓞 K) :=
    ⟨restriction σ, fun x => by rw [eq_intCast (algebraMap ℤ (𝓞 K)) x, map_intCast]; rfl⟩
  have hs : Sol.IsSplitting s := .of_injective
    (fun _ _ h => branch_ext (fun x => congrArg (fun t => t x) h)) (branch_card ..)
  exact (hs.discr (arithBasis p K)).symm.trans (by rw [discr_eq_discr]; rfl)

open IsLocalRing in
lemma unram_ext (hd : ‖(discr K : ℂ_[p])‖ = 1)
    {σ τ : Branch p K} (h : ∀ x : 𝓞 K, ‖σ x - τ x‖ < 1) : σ = τ := by
  classical
  let s (σ : Branch p K) : Sol (Int.castRingHom (OC p)) (𝓞 K) :=
    ⟨(restriction σ).codRestrict _ (branch_norm σ),
      fun x => by rw [eq_intCast (algebraMap ℤ (𝓞 K)) x, map_intCast]; rfl⟩
  have hs : Sol.IsSplitting s := by
    rw [Sol.IsSplitting.iff_isUnit_det (arithBasis p K), Local.isUnit_iff_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow]
    change ‖algebraMap (OC p) ℂ_[p] _‖ ^ 2 = 1
    rw [RingHom.map_det, ← norm_pow]
    exact (congrArg norm branch_det).trans hd
  apply (hs.map (residue (OC p))).injective
  refine Sol.ext (fun x => ?_)
  rw [Sol.map_apply, Sol.map_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
    Local.mem_maximalIdeal_iff_norm]
  exact h x

open scoped TensorProduct

variable (F : Fontaine p)

section
omit [NumberField K]

variable (K) in
abbrev R := F.A ⊗[ℤ] 𝓞 K

variable (K) in
def incl := algebraMap F.A (F.R K)

variable (K) in
def const : 𝓞 K →+* F.R K :=
  Algebra.TensorProduct.includeRight.toRingHom

variable {S : Type} [CommRing S]

def pair (f : F.A →+* S) (g : 𝓞 K →+* S) : F.R K →+* S :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom (fun _ _ => Commute.all ..)).toRingHom

@[simp] lemma pair_incl (f : F.A →+* S) (g : 𝓞 K →+* S) (x) :
    F.pair f g (F.incl K x) = f x := by
  change f x * g 1 = _
  simp

@[simp] lemma pair_const (f : F.A →+* S) (g : 𝓞 K →+* S) (x) :
    F.pair f g (F.const K x) = g x := by
  change f 1 * g x = _
  simp

lemma pair_ext {f g : F.R K →+* S}
    (hi : ∀ x, f (F.incl K x) = g (F.incl K x))
    (hc : ∀ x, f (F.const K x) = g (F.const K x)) : f = g :=
  Algebra.TensorProduct.ringHom_ext (RingHom.ext hi) (RingHom.ext hc)

def ev (s : ℕ) (σ : Branch p K) : F.R K →+* ℂ_[p] :=
  F.pair (F.atShift s) (restriction σ)

@[simp] lemma ev_incl (s) (σ : Branch p K) (x) :
    F.ev s σ (F.incl K x) = F.atShift s x := F.pair_incl ..

@[simp] lemma ev_const (s) (σ : Branch p K) (x) :
    F.ev s σ (F.const K x) = σ x := F.pair_const ..

end

lemma norm_ev_le (s) (σ : Branch p K) (x) : ‖F.ev s σ x‖ ≤ 1 := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    change ‖F.atShift s a * σ b‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (F.norm_atShift_le ..)).trans (branch_norm ..)
  | add x y hx hy =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)

lemma norm_ev_le_of_dvd (s) (σ : Branch p K) {x y} (h : x ∣ y) :
    ‖F.ev s σ y‖ ≤ ‖F.ev s σ x‖ := by
  obtain ⟨_, rfl⟩ := h
  rw [map_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_ev_le ..)

variable (K) in
def basis : Basis (Branch p K) F.A (F.R K) :=
  (arithBasis p K).baseChange F.A

lemma basis_apply (τ : Branch p K) :
    F.basis K τ = F.const K (arithBasis p K τ) :=
  Basis.baseChange_apply ..

omit [NumberField K] in
def point (s) (σ : Branch p K) : Sol (F.atShift s) (F.R K) :=
  ⟨F.ev s σ, F.ev_incl s σ⟩

variable (K) in
lemma split (s) : Sol.IsSplitting (F.point (K := K) s) := by
  refine .of_injective ?_ (finrank_eq_card_basis (F.basis K)).symm
  intro σ τ h
  apply branch_ext
  intro x
  rw [← F.ev_const s σ, ← F.ev_const s τ]
  exact congrArg (fun t => t (F.const K x)) h

lemma norm_prod_ev (s) (x : F.R K) :
    ∏ σ, ‖F.ev s σ x‖ = ‖F.atShift s (Algebra.norm F.A x)‖ := by
  rw [(F.split K s).norm, norm_prod]
  rfl

variable (K) in
def xi (s : ℕ) := F.incl K (F.ξ s)

omit [NumberField K] in
@[simp] lemma ev_xi (s) (σ : Branch p K) : F.ev s σ (F.xi K s) = 0 := by simp [xi]

omit [NumberField K] in
lemma norm_ev_xi_succ (s) (σ : Branch p K) :
    ‖F.ev (s+1) σ (F.xi K s)‖ = ‖(p.val : ℂ_[p])‖ := by
  rw [xi, ev_incl, F.norm_succ_ξ]

lemma xi_dvd (s) (x : F.R K) (h : ∀ σ, F.ev s σ x = 0) : F.xi K s ∣ x := by
  rw [← (F.basis K).sum_repr x]
  refine Finset.dvd_sum fun τ _ => ?_
  rw [Algebra.smul_def _ ((F.basis K) τ)]
  apply dvd_mul_of_dvd_left
  apply map_dvd (F.incl K)
  apply F.dvd_of_atShift
  rw [← (F.split K s).isChange.basis_repr,
    show Sol.evalMap (F.point s) x = 0 from funext h, map_zero]
  rfl

variable (K) in
lemma xi_regular (s) : F.xi K s ∈ nonZeroDivisors _ := by
  rw [mem_nonZeroDivisors_iff_left, xi, incl]
  intro x hx
  rw [← Algebra.smul_def, smul_eq_zero] at hx
  exact hx.resolve_left (F.ξ_ne _)

lemma unit_of_prod (s) (x : F.R K) (h : 1 ≤ ∏ σ, ‖F.ev s σ x‖) : IsUnit x := by
  rw [norm_prod_ev] at h
  have hu := F.unit_atShift ((F.norm_atShift_le ..).antisymm h)
  rw [Algebra.norm_apply, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff] at hu
  obtain ⟨y, hy⟩ := hu.2 1
  exact isUnit_iff_dvd_one.mpr ⟨y, hy.symm⟩

lemma kernel_prod_bound {s} {σ : Branch p K} {x}
    (h : F.ev s σ x = 0) : ∏ τ, ‖F.ev (s+1) τ x‖ ≤ ‖(p.val : ℂ_[p])‖ := by
  obtain ⟨z,hz⟩ : F.ξ s ∣ Algebra.norm F.A x := by
    apply F.dvd_of_atShift
    rw [(F.split K s).norm]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) h
  rw [norm_prod_ev, hz, map_mul, norm_mul, norm_succ_ξ]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_atShift_le ..)

lemma ev_det_bound [DecidableEq (Branch p K)] (s) (x : Branch p K → F.R K) :
    ‖(Matrix.of fun σ τ => F.ev s σ (x τ)).det‖ ^ 2 ≤ ‖(discr K : ℂ_[p])‖ := by
  let E := Matrix.of fun σ τ : Branch p K => σ (arithBasis p K τ)
  let M := Matrix.of fun σ τ => (F.basis K).repr (x τ) σ
  have h : (Matrix.of fun σ τ => F.ev s σ (x τ)) = E * (F.atShift s).mapMatrix M := by
    ext σ τ
    rw [Matrix.of_apply, Matrix.mul_apply, ← (F.basis K).sum_repr (x τ), map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Algebra.smul_def _ (F.basis K j)]
    change F.ev _ _ (F.incl K _ * _) = _
    rw [map_mul, ev_incl, basis_apply, ev_const, mul_comm]
    rfl
  have he : E.det ^ 2 = discr K := branch_det
  rw [h, Matrix.det_mul, ← RingHom.map_det, norm_mul, mul_pow, ← norm_pow E.det, he]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (F.norm_atShift_le ..))

end Fontaine
end OAI.NumberTheory.Beal.Jets

end
end
end

/- OAI/NumberTheory/Beal/Jets/PrismSeparation.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets

namespace Fontaine

open NumberField OAI.NumberTheory.Transcendence.Arith

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]

def Match (σ τ : Branch p K) :=
  ∀ x : 𝓞 K, ‖τ x - σ x ^ p.val‖ < 1

private lemma residue_trans {x y z : ℂ_[p]} (hx : ‖x-y‖ < 1) (hy : ‖z-y‖ < 1) :
    ‖x-z‖ < 1 := by
  rw [show x-z = _ from (sub_add_sub_cancel x y z).symm]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
    (max_lt hx ((norm_sub_rev ..).trans_lt hy))

omit [NumberField K] in
lemma Match.overlap {σ τ υ : Branch p K} (ht : Match σ τ) (hu : Match σ υ)
    (x : 𝓞 K) : ‖τ x - υ x‖ < 1 :=
  residue_trans (ht x) (hu x)

private def v (σ : Branch p K) : FinPlace K := (PPlace.ofHom p σ).val

@[simp] private lemma v_abv (σ : Branch p K) x : (v σ).abv x = ‖σ x‖ :=
  PPlace.abv_ofHom ..

private lemma Match.place {σ τ : Branch p K} (h : Match σ τ) : v σ = v τ := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  refine Ideal.IsMaximal.eq_of_le inferInstance (v τ).isPrime.ne_top (fun x hx => ?_)
  rw [← FinPlace.abv_lt_one_iff, v_abv] at hx ⊢
  have hlt : ‖σ x ^ p.val‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx p.prop.ne_zero
  rw [← sub_add_cancel (τ x) (σ x ^ p.val)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (h x) hlt)

section Inertia

variable [IsGalois ℚ K]

private lemma card_inertia (P : FinPlace K) :
    Nat.card (P.asIdeal.inertia Gal(K/ℚ)) = P.e := by
  rw [Ideal.card_inertia_eq_ramificationIdxIn (P.asIdeal.under ℤ),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ P.asIdeal Gal(K/ℚ)]
  rfl

private lemma card_match (σ : Branch p K) :
    Nat.card {τ // Match σ τ} ≤ (v σ).e := by
  rcases isEmpty_or_nonempty {τ // Match σ τ} with h|⟨⟨τ,ht⟩⟩
  · simp
  let := τ.toAlgebra
  let e : Branch p K ≃ Gal(K/ℚ) :=
    (RingHom.equivRatAlgHom K ℂ_[p]).trans (Normal.algHomEquivAut ℚ ℂ_[p] K)
  have he υ x : τ (e υ x) = υ x := RingHom.congr_fun (e.symm_apply_apply υ) x
  rw [ht.place, ← card_inertia]
  have hm υ (hu : Match σ υ) : e υ ∈ (v τ).asIdeal.inertia Gal(K/ℚ) := by
    intro x
    change _ ∈ (v τ).asIdeal
    rw [← FinPlace.abv_lt_one_iff, v_abv]
    change ‖τ (e υ x - x)‖ < 1
    rw [map_sub, he]
    exact hu.overlap ht x
  exact Nat.card_le_card_of_injective (fun υ => ⟨_, hm υ υ.property⟩)
    (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))

end Inertia

private def radius (σ : Branch p K) := (v σ).step⁻¹

private lemma rad_pos (σ : Branch p K) : 0 < radius σ :=
  inv_pos.mpr (v σ).step_pos

private lemma rad_lt (σ : Branch p K) : radius σ < 1 :=
  inv_lt_one_of_one_lt₀ (v σ).one_lt_step

private lemma rad_pow (σ : Branch p K) :
    radius σ ^ (v σ).e = ‖(p.val : ℂ_[p])‖ := by
  rw [radius, inv_pow, FinPlace.step_pow_e, Local.norm_p, v, (PPlace.ofHom p σ).property]

private lemma rad_attained (σ : Branch p K) : ∃ x : 𝓞 K, ‖σ x‖ = radius σ := by
  obtain ⟨x,hx⟩ := (v σ).valuation_exists_uniformizer' K
  refine ⟨x, ?_⟩
  rw [← v_abv, radius, ← zpow_neg_one, FinPlace.abv_eq_step_zpow_iff]
  exact hx

variable (F : Fontaine p)

def test (s : ℕ) (σ : Branch p K) (x : 𝓞 K) : F.R K :=
  F.const K x - F.incl K (F.br s (σ x))

lemma ev_test (s) (σ τ : Branch p K) (x) :
    F.ev s τ (F.test s σ x) = τ x - σ x := by
  rw [test, map_sub, ev_const, ev_incl, F.br_spec _ (branch_norm ..)]

lemma ev_test_self (s) (σ : Branch p K) (x) :
    F.ev s σ (F.test s σ x) = 0 := by rw [ev_test, sub_self]

lemma ev_succ_test (s) (σ τ : Branch p K) (x) :
    F.ev (s+1) τ (F.test s σ x) = τ x - σ x ^ p.val := by
  rw [test, map_sub, ev_const, ev_incl, F.br_succ _ (branch_norm ..)]

open Filter in

private lemma mismatch (s) {σ τ : Branch p K} (h : ¬ Match σ τ) :
    ∃ x, F.ev s σ x = 0 ∧ F.ev (s+1) τ x = 1 ∧
       ∀ υ, Match σ υ → ‖F.ev (s+1) υ x‖ < radius σ := by
  have : ∃ y : 𝓞 K, 1 ≤ ‖τ y - σ y ^ p.val‖ := by
    unfold Match at h
    simpa using h
  obtain ⟨y,hy⟩ := this
  rw [← F.ev_succ_test s] at hy
  let c := (F.ev (s+1) τ (F.test s σ y))⁻¹
  have hc : ‖c‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hy
  let z := F.test s σ y * F.incl K (F.br (s+1) c)
  have hp : ∀ᶠ n : ℕ in atTop, ∀ υ, Match σ υ → ‖F.ev (s+1) υ z‖ ^ n < radius σ := by
    refine eventually_all.mpr (fun υ => eventually_all.mpr (fun hu => ?_))
    apply (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ?_).eventually
      (gt_mem_nhds (rad_pos σ))
    calc
      _ ≤ ‖F.ev (s+1) υ (F.test s σ y)‖ := F.norm_ev_le_of_dvd _ _ (dvd_mul_right ..)
      _ < 1 := by rw [ev_succ_test]; exact hu _
  obtain ⟨n,hn,hp'⟩ := ((eventually_gt_atTop 0).and hp).exists
  refine ⟨z ^ n, ?_, ?_, fun υ hu => by rw [map_pow, norm_pow]; exact hp' υ hu⟩
  · rw [map_pow, show F.ev s σ z = 0 by rw [map_mul, ev_test_self, zero_mul], zero_pow hn.ne']
  · rw [map_pow, map_mul, ev_incl, F.br_spec _ hc,
      mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le hy)), one_pow]

private lemma separate (s) (σ : Branch p K) (T : Finset (Branch p K))
    (h : ∀ τ ∈ T, ¬ Match σ τ) :
    ∃ x, F.ev s σ x = 0 ∧ (∀ τ ∈ T, F.ev (s+1) τ x = 1) ∧
       ∀ υ, Match σ υ → ‖F.ev (s+1) υ x‖ = radius σ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨y,hy⟩ := rad_attained σ
    refine ⟨F.test s σ y, F.ev_test_self .., by simp, fun υ hu => ?_⟩
    have h' : ‖υ y‖ = radius σ := by rwa [← v_abv, ← hu.place, v_abv]
    rw [ev_succ_test, norm_sub_of_lt, h']
    rw [norm_pow, hy, h']
    simpa using pow_lt_pow_right_of_lt_one₀ (rad_pos σ) (rad_lt σ) p.prop.one_lt
  | @insert τ T _ ih =>
    obtain ⟨x,hx,hxT,hxm⟩ := ih (fun υ hu => h _ (Finset.mem_insert_of_mem hu))
    obtain ⟨y,hy,hyt,hym⟩ := F.mismatch s (h _ (Finset.mem_insert_self τ T))
    refine ⟨x - (x-1)*y, by simp [hx,hy], ?_, ?_⟩
    · intro υ hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · simp [hyt]
      · simp [hxT _ hu]
    · intro υ hu
      rw [map_sub, norm_sub_of_lt, hxm _ hu]
      rw [hxm _ hu]
      exact (F.norm_ev_le_of_dvd _ _ (dvd_mul_left ..)).trans_lt (hym _ hu)

variable [IsGalois ℚ K]

private lemma candidate (s) (σ : Branch p K) :
    ∃ x, F.ev s σ x = 0 ∧ (∏ τ, ‖F.ev (s+1) τ x‖) = ‖(p.val : ℂ_[p])‖ := by
  classical
  obtain ⟨x,hx,hxt,hxm⟩ := F.separate s σ (Finset.univ.filter (fun τ => ¬ Match σ τ))
    (fun τ ht => (Finset.mem_filter.mp ht).2)
  refine ⟨x,hx,(F.kernel_prod_bound hx).antisymm ?_⟩
  rw [← rad_pow σ, ← Fintype.prod_subtype_mul_prod_subtype (Match σ)]
  have h1 (τ : {τ // Match σ τ}) := hxm τ τ.property
  have h2 (τ : {τ // ¬ Match σ τ}) := hxt τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,τ.property⟩)
  simp only [h1,h2,norm_one,Finset.prod_const,one_pow,mul_one,Finset.card_univ]
  apply pow_le_pow_of_le_one (rad_pos σ).le (rad_lt σ).le
  simpa [Nat.card_eq_fintype_card] using card_match σ

variable (K) in

lemma factor (s) :
    ∃ e : Branch p K → F.R K, F.xi K s = ∏ σ, e σ ∧ ∀ σ, F.ev s σ (e σ) = 0 := by
  classical
  choose e he hp using F.candidate (K := K) s

  obtain ⟨u,hu⟩ := F.xi_dvd s (∏ σ, e σ) (fun σ => by
    rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ _) (he σ))
  have hu' : IsUnit u := by
    apply F.unit_of_prod (s+1)
    have h : (∏ τ, ‖F.ev (s+1) τ (∏ σ, e σ)‖) =
        ‖(p.val : ℂ_[p])‖ ^ Fintype.card (Branch p K) := by
      simp only [map_prod,norm_prod]
      rw [Finset.prod_comm]
      simp only [hp,Finset.prod_const,Finset.card_univ]
    rw [hu] at h
    simp only [map_mul,norm_mul,norm_ev_xi_succ,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ] at h
    exact (mul_eq_left₀ (pow_pos (normP_pos p) _).ne').mp h |>.ge

  obtain ⟨z,hz⟩ := isUnit_iff_dvd_one.mp hu'
  let τ : Branch p K := Classical.ofNonempty
  refine ⟨fun σ => e σ * (if σ = τ then z else 1), ?_, fun σ => by rw [map_mul, he, zero_mul]⟩
  rw [Finset.prod_mul_distrib, hu, mul_assoc, Fintype.prod_ite_eq', ← hz, mul_one]

end Fontaine
end OAI.NumberTheory.Beal.Jets

end
end
end

/- OAI/NumberTheory/Beal/Jets/PrismConstruction.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets

open NumberField

namespace Fontaine

variable {p : Nat.Primes} (F : Fontaine p)
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

def eta (s : ℕ) : Branch p K → F.R K := (F.factor K s).choose

variable (K) in
lemma xi_eq (s) : F.xi K s = ∏ σ, F.eta s σ :=
  (F.factor K s).choose_spec.1

lemma eta_dvd (s) (σ : Branch p K) : F.eta s σ ∣ F.xi K s := by
  rw [F.xi_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ σ)

lemma ev_eta (s) (σ : Branch p K) : F.ev s σ (F.eta s σ) = 0 :=
  (F.factor K s).choose_spec.2 σ

lemma kernel (s) (σ : Branch p K) (x) : F.ev s σ x = 0 ↔ F.eta s σ ∣ x := by
  classical
  constructor
  · intro hx
    let c := ∏ τ ∈ Finset.univ.erase σ, F.eta s τ
    have hc : F.xi K s = F.eta s σ * c := by
      rw [F.xi_eq]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ σ)).symm
    have reg := F.xi_regular K s
    rw [hc, mul_mem_nonZeroDivisors] at reg
    have h (τ) : F.ev s τ (x*c) = 0 := by
      rw [map_mul, mul_eq_zero]
      by_cases h : τ = σ
      · exact Or.inl (by rwa [h])
      right
      unfold c
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩) (F.ev_eta ..)
    obtain ⟨y,hy⟩ := F.xi_dvd s _ h
    exact ⟨y, (mul_cancel_right_mem_nonZeroDivisors reg.2).mp
      (by rw [hy, hc, mul_right_comm])⟩
  · rintro ⟨_,rfl⟩
    rw [map_mul, F.ev_eta, zero_mul]

lemma test_dvd (s) (σ : Branch p K) (x) : F.eta s σ ∣ F.test s σ x :=
  (F.kernel ..).mp (F.ev_test_self ..)

lemma ev_eta_ne {s t} {σ τ : Branch p K} (hne : (s,σ) ≠ (t,τ)) :
    F.ev s σ (F.eta t τ) ≠ 0 := by
  intro h
  have vanish {x} (hx : F.eta t τ ∣ x) : F.ev s σ x = 0 := by
    obtain ⟨_,rfl⟩ := hx
    rw [map_mul, h, zero_mul]
  by_cases hs : s = t
  · subst t
    refine hne (Prod.ext rfl (branch_ext (fun x => sub_eq_zero.mp ?_)))
    rw [← F.ev_test s]
    exact vanish (F.test_dvd ..)
  · have := vanish (F.eta_dvd ..)
    rw [xi, F.ev_incl] at this
    exact F.atShift_ξ_ne hs this

lemma contact_unram (hd : ‖(discr K : ℂ_[p])‖ = 1)
    (s) {σ τ : Branch p K} (hne : σ ≠ τ) : ‖F.ev s σ (F.eta s τ)‖ = 1 := by
  refine (F.norm_ev_le ..).eq_or_lt.resolve_right (fun h => ?_)
  refine hne (unram_ext hd (fun x => ?_))
  rw [← F.ev_test s]
  exact lt_of_le_of_lt (F.norm_ev_le_of_dvd _ _ (F.test_dvd ..)) h

lemma contact_frob (hd : ‖(discr K : ℂ_[p])‖ = 1)
    (s) (σ τ : Branch p K) (hm : Match σ τ) :
    ‖F.ev (s+1) τ (F.eta s σ)‖ = ‖(p.val : ℂ_[p])‖ := by
  refine le_antisymm ?_ ?_
  · have := F.kernel_prod_bound (F.ev_eta s σ)
    rwa [Finset.prod_eq_single_of_mem τ (Finset.mem_univ _) ?_] at this
    intro υ _ hne
    refine (F.norm_ev_le ..).eq_or_lt.resolve_right (fun h => ?_)
    have hu : Match σ υ := by
      intro x
      rw [← F.ev_succ_test s]
      exact lt_of_le_of_lt (F.norm_ev_le_of_dvd _ _ (F.test_dvd ..)) h
    exact hne (unram_ext hd (hu.overlap hm))
  · rw [← F.norm_ev_xi_succ s τ]
    exact F.norm_ev_le_of_dvd _ _ (F.eta_dvd ..)

variable (K) in
lemma contact_discr [LinearOrder (Branch p K)] (s) :
    Real.log ‖(discr K : ℂ_[p])‖ ≥
      2 * ∑ σ : Branch p K, ∑ τ ∈ Finset.univ.filter (· < σ),
        Real.log ‖F.ev s σ (F.eta s τ)‖ := by
  let T (σ : Branch p K) := Finset.univ.filter (· < σ)
  let x σ := ∏ τ ∈ T σ, F.eta s τ
  let M := Matrix.of fun σ τ => F.ev s σ (x τ)
  have ht : M.BlockTriangular OrderDual.toDual := by
    intro σ τ h
    change F.ev s σ (∏ υ ∈ T τ, F.eta s υ) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ σ,h⟩) (F.ev_eta ..)
  have hm σ : ‖M σ σ‖ = ∏ τ ∈ T σ, ‖F.ev s σ (F.eta s τ)‖ := by
    rw [← norm_prod, ← map_prod]
    rfl
  have hp σ τ (h : τ ∈ T σ) : 0 < ‖F.ev s σ (F.eta s τ)‖ := by
    have : τ < σ := (Finset.mem_filter.mp h).2
    exact norm_pos_iff.mpr (F.ev_eta_ne (fun e => this.ne' (congrArg Prod.snd e)))
  have hdiag σ : 0 < ‖M σ σ‖ := (hm σ).symm ▸ Finset.prod_pos (hp σ)
  have h : ‖M.det‖ ^ 2 ≤ _ := F.ev_det_bound s x
  rw [M.det_of_isLowerTriangular ht, norm_prod] at h
  refine le_trans (le_of_eq ?_) (Real.log_le_log
    (pow_pos (Finset.prod_pos (fun σ _ => hdiag σ)) _) h)
  rw [Real.log_pow, Real.log_prod (fun σ _ => (hdiag σ).ne'), Nat.cast_ofNat]
  refine congrArg _ (Finset.sum_congr rfl (fun σ _ => ?_))
  rw [hm, Real.log_prod (fun τ h => (hp σ τ h).ne')]

open DualNumber TrivSqZeroExt

omit [NumberField K] [IsGalois ℚ K] in
def dualEv (s : ℕ) (σ : Branch p K) : F.R K →+* DualNumber ℂ_[p] :=
  F.pair (F.dual.comp (F.frob s).toRingHom)
    ((algebraMap ℂ_[p] _).comp (restriction σ))

section
omit [NumberField K] [IsGalois ℚ K]

lemma dualEv_incl (s) (σ : Branch p K) (x) :
    F.dualEv s σ (F.incl K x) = F.dual (F.frob s x) := F.pair_incl ..

lemma dualEv_const (s) (σ : Branch p K) (x) :
    F.dualEv s σ (F.const K x) = ⟨σ x, 0⟩ := F.pair_const ..

lemma fst_dualEv (s) (σ : Branch p K) (x) : fst (F.dualEv s σ x) = F.ev s σ x := by
  let r := (fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom
  have : r.comp (F.dualEv s σ) = F.ev s σ := by
    apply F.pair_ext <;> intro y
    · rw [RingHom.comp_apply, dualEv_incl, ev_incl]
      exact F.fst_dual _
    · rw [RingHom.comp_apply, dualEv_const, ev_const]; rfl
  exact RingHom.congr_fun this x

lemma dualEv_xi (s) (σ : Branch p K) :
    F.dualEv s σ (F.xi K s) = ⟨0,-1⟩ := by
  rw [xi, dualEv_incl, F.frob_ξ]
  ext <;> simp

variable (K) in
def teich (s) (x) := F.incl K (F.br s x)

lemma dualEv_teich (s) (σ : Branch p K) {x} (hx : ‖x‖ ≤ 1) :
    F.dualEv s σ (F.teich K s x) = ⟨x, F.D x⟩ := by
  rw [teich, dualEv_incl, F.frob_br]
  exact TrivSqZeroExt.ext ((F.fst_dual _).trans (F.bracket_spec hx)) (F.D_of hx)

end

lemma dualSq (s) (σ : Branch p K) (x) (h : F.dualEv s σ x = 0) :
    F.eta s σ ^ 2 ∣ x := by
  obtain ⟨y,rfl⟩ := (F.kernel s σ x).mp (by rw [← fst_dualEv, h]; rfl)
  obtain ⟨z,hz⟩ := F.eta_dvd s σ
  have : snd (F.dualEv s σ (F.xi K s * y)) = 0 := by
    rw [hz, mul_right_comm, map_mul, h, zero_mul]
    rfl
  rw [map_mul, DualNumber.snd_mul, dualEv_xi, fst_dualEv] at this
  rw [sq]
  exact mul_dvd_mul_left _ ((F.kernel s σ y).mp (by simpa using this))

variable (K)

def prism : Prism p K where
  R := F.R K
  of := F.const K
  ev i := F.ev i.1 i.2
  ev_of i := F.ev_const i.1 i.2
  norm_ev_le_one i := F.norm_ev_le i.1 i.2
  isTeich x := ∃ y ∈ F.T, F.incl K y = x
  teich_zero := ⟨_, F.T_zero, map_zero _⟩
  teich_one := ⟨_, F.T.one_mem, map_one _⟩
  teich_mul := by
    rintro _ _ ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩
    exact ⟨_, F.T.mul_mem hx hy, map_mul ..⟩
  teich_ne := by
    rintro _ ⟨y,hy,rfl⟩ hn i
    rw [ev_incl]
    exact F.atShift_T_ne _ hy (fun h => hn (by rw [h, map_zero]))
  teich_consistent := by
    rintro _ ⟨y,hy,rfl⟩ s n σ τ
    rw [ev_incl, ev_incl]
    exact F.atShift_add_T s n hy
  teich := F.teich K
  isTeich_teich s x := ⟨_, F.br_mem s x, rfl⟩
  ev_teich s σ x hx := (F.ev_incl ..).trans (F.br_spec s hx)
  xi := F.xi K
  xi_def s := by rw [xi, ξ, map_sub, map_natCast]; rfl
  eta i := F.eta i.1 i.2
  xi_eq_prod := F.xi_eq K
  xi_regular := F.xi_regular K
  ker i := F.kernel i.1 i.2
  ev_eta_ne h := F.ev_eta_ne h
  D := F.D
  D_zero := F.D_zero
  D_add := F.D_add
  D_mul := F.D_mul
  clear i a b x z hx hz h he := by
    apply F.dualSq
    rw [map_sub, map_mul, map_mul, map_add, map_mul, map_mul]
    apply TrivSqZeroExt.ext <;>
      simp only [fst_sub, snd_sub, fst_add, snd_add, fst_mul, DualNumber.snd_mul] <;>
      simp [dualEv_teich _ _ _ hz, dualEv_teich _ _ _ hx, dualEv_teich _ _ _ h,
        dualEv_const, dualEv_xi, he] <;> ring
  contact_discr := F.contact_discr K
  contact_unram := F.contact_unram
  contact_frob := F.contact_frob

lemma lifts : (F.prism K).Lifts where
  lift m A B _ _ hp c o f := by
    obtain ⟨g,hg⟩ := F.lift m hp c
    refine ⟨F.pair (f.comp g) o, F.pair_const _ _, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,hθ⟩ := hg y hy
    refine ⟨z,(F.pair_incl ..).trans (congrArg f hz), fun σ => (F.ev_incl ..).trans ?_⟩
    rw [F.atShift_T _ hy, hθ, pow_zero, pow_one]
  hom_ext hp f g ho ht := by
    have h := F.hom_ext hp (f.comp (F.incl K)) (g.comp (F.incl K)) (fun x hx =>
      ht _ ⟨x,hx,rfl⟩)
    exact F.pair_ext (RingHom.congr_fun h) ho

end Fontaine

theorem prisms (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] : Prisms K := by
  intro p
  obtain ⟨F⟩ := nonempty_fontaine p
  exact ⟨_, F.lifts K⟩

end OAI.NumberTheory.Beal.Jets

end
end
