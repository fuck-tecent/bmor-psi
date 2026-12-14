import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC006
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC014
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC015
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC016
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC017
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC097
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC001
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC002
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC112

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Basic
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt Filter NumberField OAI.LinearAlgebra OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Transport (EvenFibers discrepancy)

variable {d s : ℕ} {ι κ : Type}

abbrev Family (d s : ℕ) := ∀ (p : ℕ) [Fact p.Prime], Packet (G d (W p s (ZMod p))) p

def Leaks [Fintype ι] {p : ℕ} [Fact p.Prime] {V : Type} (P : Packet V p)
    (x y : ι → V) (M : Matrix ι ι (ZMod p)) (ℓ : ℝ) : Prop :=
  LowRank (ℓ * Fintype.card ι * Fintype.card P.B)
    (discrepancy (P.F ∘ x) (P.F ∘ y) M)

variable (K : Type) [Field K] [NumberField K]

def RowCost [Fintype κ] (M : Matrix ι κ (𝓞 K)) (h : ℝ) : Prop :=
  ∀ (v : InfinitePlace K) (i : ι), ∑ j, v (M i j) ≤ Real.exp h

variable [NeZero s] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable [Fintype ι] [Fintype κ]

abbrev residue {p : ℕ} [Fact p.Prime] (φ : R →+* W p s (ZMod p)) :=
  (W.base.comp φ).comp (algebraMap (𝓞 K) R)

structure Good (P : Family d s) (x y : ι → G d R)
    (M : Matrix ι ι (𝓞 K)) (h ℓ : ℝ) : Prop where
  det_ne [DecidableEq ι] : M.det ≠ 0
  row : RowCost K M h
  leaks : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : R →+* W p s (ZMod p))
    (g : G d (W p s (ZMod p))),
    Leaks (P p) (fun i => g * Unitriangular.map φ (x i)) (fun i => g * Unitriangular.map φ (y i))
      (M.map (residue K φ)) ℓ

def Trip (P : Family d s) (x y : ι → G d R) (h ℓ : ℝ) : Prop :=
  ∃ M, Good K P x y M h ℓ

structure Ride (P : Family d s) (x y : ι → G d R) (h ℓ : ℝ) : Prop where
  forward : Trip K P x y h ℓ
  backward : Trip K P y x h ℓ

structure Shuttle (P : Family d s) (x : ι → G d R) (y : κ → G d R) (h ℓ : ℝ) (D : ℕ) : Prop where
  pos : 0 < D
  left : Fintype.card ι ∣ D
  right : Fintype.card κ ∣ D
  ride {τ : Type} [Fintype τ] {f : τ → ι} {g : τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      Ride K P (x ∘ f) (y ∘ g) h ℓ

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Transport
section
section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder

structure Shape (d s : ℕ) where
  wt : Fin (d+1) → Fin (s+1)
  mono : Monotone wt
  onto : Function.Surjective wt

variable {d s : ℕ}

def Shape.jump (S : Shape d s) (r : Root d) : ℕ :=
  (S.wt r.j).val - (S.wt r.i).val

structure Horizontal {R : Type} [CommRing R] (S : Shape d s)
    (g : G d (Polynomial R)) (D : ℕ) : Prop where
  pos : 0 < D
  deg (r : Root d) : (entry g r).natDegree ≤ D
  dvd {A : Type} [CommRing A] (f : R →+* A) (x z : A) (r : Root d) :
    z ^ S.jump r ∣
      entry ((Unitriangular.map (eval₂RingHom f x) g)⁻¹ * Unitriangular.map (eval₂RingHom f (x+z)) g) r

abbrev Reduct (d s p : ℕ) [Fact p.Prime] :=
  G d (W p s (ZMod p))

abbrev Families (d s : ℕ) :=
  ∀ (p : ℕ) [Fact p.Prime], Packet (Reduct d s p) p

def Families.onInt (P : Families d s) : PacketSys (G d ℤ) :=
  fun p _ => { P p with
    F := fun g => (P p).F (Unitriangular.map (Int.castRingHom _) g)
    left_inv := fun _ => (P p).left_inv _ }

variable [NeZero s]

structure Supports {p : ℕ} [Fact p.Prime] (S : Shape d s)
    (P : Packet (Reduct d s p) p) (a : ℝ) (q : ℕ) : Prop where
  dim : (Fintype.card P.V : ℝ) ≤ (8 * (d : ℝ)^2 / a)^(d^3 : ℕ) * Fintype.card P.B
  pop : Fintype.card P.V ≤ (4 * d^2 * q * p^d + 1)^(d^3)
  curve : ∀ (σ : ℝ), 0 < σ → σ ≤ a / (2 * (d : ℝ)^3) → (d : ℝ)^3 ≤ σ * q →
    ∃ B : Reduct d s p → Submodule (ZMod p) (P.V → ZMod p),
      (∀ g, LinearMap.range (P.F g).mulVecLin ≤ B g) ∧
      (∀ g, (Module.finrank (ZMod p) (B g) : ℝ) ≤
        (1 + 4 * (d : ℝ)^3 * σ / a) * Fintype.card P.B) ∧
      ∀ g D, Horizontal S g D → ∀ (t : W p s (ZMod p)) (b : P.B),
        ∃ w : P.V → Polynomial (ZMod p),
          (∀ v, (w v).natDegree ≤ D * (4 * d^2 * q)) ∧
          (∀ v, (w v).eval (W.base t) = P.F (Unitriangular.map (evalRingHom t) g) v b) ∧
          ∀ x (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
            (fun v => (taylor (W.base x) (w v)).coeff h) ∈ B (Unitriangular.map (evalRingHom x) g)

def Families.Strong (S : Shape d s) (P : Families d s) (a : ℝ) (q : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Supports S (P p) a q

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CentralShift
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra Filter Real NumberField HorizontalPacket
open OAI.NumberTheory.ABC.Transport (Box)

def box (R : Type) [CommRing R] (d : ℕ) (L : ℝ) : Box d L → G d R :=
  fun x ↦ Unitriangular.map (Int.castRingHom R) x.val

def ShiftBound : Prop :=
  ∀ (s r : ℕ) [NeZero s], 10^6 ≤ s → 0 < r →
    ∃ d ≥ s, ∃ S : Shape d s, ∀ [NeZero d],
      ∀ {a R L : ℝ}, 0 < a → a ≤ 1 / 4 → (d : ℝ) ≤ R → 1 / a ≤ R → R^8 ≤ L →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ {K : Type} [Field K] [NumberField K]
          {y : 𝓞 K} {J budget : ℝ},
        0 ≤ J → 1 ≤ budget → Encoding.Encoded s r y J budget →
        ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong S a q →
          ∃ D : ℕ, D ≤ q^e ∧
            AlgebraicTransport.Shuttle K P (box (𝓞 K) d L) (fun x ↦ box _ d L x * central d y)
              ((q : ℝ) * C * (J + budget)) (8 * exp (-L / (64 * (d : ℝ)))) D

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite

open Polynomial Filter NumberField OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder HorizontalPacket

def nodes (σ : ℝ) (D : ℕ) : ℕ := ⌈2 * D / σ ^ 2⌉₊

def copies (σ : ℝ) (q : ℕ) : ℕ := ⌊σ * q⌋₊

def InterpolationBound : Prop :=
  ∀ {d s : ℕ} [NeZero s] (S : Shape d s) {a σ : ℝ}, 2 ≤ d → 0 < a → a ≤ 1 / 4 →
    0 < σ → σ ≤ a / (2 * (d : ℝ)^3) →
    ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong S a q →
      ∀ (K : Type) [Field K] [NumberField K]
        {R : Type} [CommRing R] [Algebra (𝓞 K) R]
        {D : ℕ} {g : G d (Polynomial R)},
        Horizontal S g D →
        ∀ (t : R) (H : ℝ), 0 ≤ H →
          (∃ x y : 𝓞 K, y ≠ 0 ∧
            algebraMap (𝓞 K) R y * t = algebraMap (𝓞 K) R x ∧
            ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) →
          let m := nodes σ D
          let ν := copies σ q
          Ride K P (fun j : Fin m × Fin ν => Unitriangular.map (evalRingHom (j.1.val : R)) g)
            (fun j => Unitriangular.map (evalRingHom (t + j.1.val)) g)
            (10 * m * ν * (Real.log (2 + m) + H))
            (10 * (d : ℝ)^3 * σ / a)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.JetIndex
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

abbrev Multi (r : ℕ) := Fin r →₀ ℕ

structure JetIndex (s r d : ℕ) where
  power : Fin d → Multi r
  lt (j) : (power j).degree < s
  anti : Antitone (fun j ↦ (power j).degree)
  inj : Function.Injective power
  cover (u : Multi r) : u.degree < s → ∃ j, power j = u

theorem jetIndex_exists (s r : ℕ) : ∃ d, Nonempty (JetIndex s r d) := by
  let T : Set (Multi r) := {u | u.degree < s}
  let : Fintype T := (Finsupp.finite_of_degree_lt s).fintype
  let e := (Fintype.equivFin T).symm
  let f i := OrderDual.toDual (e i).val.degree
  let p := (Tuple.sort f).trans e
  refine ⟨_, ⟨⟨fun i ↦ (p i).val, fun i ↦ (p i).property, ?_, ?_, ?_⟩⟩⟩
  · exact Tuple.monotone_sort f
  · exact Subtype.val_injective.comp p.injective
  · intro u hu
    exact ⟨p.symm ⟨u, hu⟩, congrArg Subtype.val (p.apply_symm_apply _)⟩

namespace JetIndex

variable {s r d : ℕ} (J : JetIndex s r d)

def wt : Fin (d + 1) → Fin (s + 1) :=
  Fin.cases 0 (fun j ↦ ⟨s - (J.power j).degree, by omega⟩)

@[simp] theorem wt_zero : J.wt 0 = 0 := rfl

@[simp] theorem val_wt_succ (j : Fin d) :
    (J.wt j.succ).val = s - (J.power j).degree := by simp [wt]

theorem monotone_wt : Monotone J.wt := by
  refine Fin.cases (fun i _ ↦ by simp) (fun i ↦ ?_)
  refine Fin.cases ?_ (fun j hij ↦ ?_)
  · simp
  rw [Fin.le_def, J.val_wt_succ, J.val_wt_succ]
  exact Nat.sub_le_sub_left (J.anti (Fin.succ_le_succ_iff.mp hij)) s

theorem wt_onto [NeZero r] : Function.Surjective J.wt := by
  refine Fin.cases ⟨0, rfl⟩ fun i ↦ ?_
  let u : Multi r := Finsupp.single 0 (s - i.val - 1)
  have deg : u.degree = s - i.val - 1 := Finsupp.degree_single ..
  obtain ⟨j, hj⟩ := J.cover u (by omega)
  refine ⟨j.succ, Fin.ext ?_⟩
  rw [J.val_wt_succ, hj, deg, Fin.val_succ]
  omega

include J in
theorem le [NeZero r] : s ≤ d := by
  simpa using Fintype.card_le_of_surjective _ J.wt_onto

theorem power_eq_zero_iff (j : Fin d) :
    J.power j = 0 ↔ j.succ = Fin.last d := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    have hs := J.lt j
    obtain ⟨k, hk⟩ := J.cover 0 (by simp; omega)
    have hl : J.power (Fin.last d) = 0 := by
      simpa [hk, Finsupp.degree_eq_zero_iff] using J.anti (Fin.le_last k)
    rw [← hl, J.inj.eq_iff, ← Fin.succ_inj]
    rfl

theorem not_power_le {i j : Fin d} (h : i < j) : ¬ J.power i ≤ J.power j := by
  intro hij
  obtain ⟨u, hu⟩ := exists_add_of_le hij
  have deg : u.degree = 0 := by
    simpa [hu] using J.anti h.le
  rw [Finsupp.degree_eq_zero_iff] at deg
  rw [deg, add_zero] at hu
  exact h.ne' (J.inj hu)

end JetIndex

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.TaylorMatrix
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra MvPolynomial

namespace JetIndex

variable {s r d : ℕ} (J : JetIndex s r d)
variable (F : MvPolynomial (Fin r) ℤ)
variable {R A : Type*} [CommRing R] [CommRing A]

def row : Fin (d + 1) → MvPolynomial (Fin r) ℤ :=
  Fin.cases F fun i ↦ monomial (J.power i) 1

@[simp] theorem row_zero : J.row F 0 = F := rfl

@[simp] theorem row_succ (i : Fin d) :
    J.row F i.succ = monomial (J.power i) 1 := by simp [row]

def motion (t : Fin r → R) : G d R where
  toMatrix := Matrix.of fun i ↦ Fin.cases (if i = 0 then 1 else 0) fun j ↦
    eval₂Hom (Int.castRingHom R) t (hasse (J.power j) (J.row F i))
  diag_one := by
    refine Fin.cases (by simp) fun i ↦ ?_
    simp [hasse_monomial]
  below_diag_zero := by
    intro i j
    cases i using Fin.cases
    · simp
    cases j using Fin.cases
    · simp
    intro h
    simp [hasse_monomial_eq_zero (J.not_power_le (Fin.succ_lt_succ_iff.mp h))]

theorem motion_succ (t : Fin r → R) (i) (j : Fin d) :
    J.motion F t i j.succ =
      eval₂Hom (Int.castRingHom R) t (hasse (J.power j) (J.row F i)) := by
  simp [motion]

theorem map_motion (f : R →+* A) (t : Fin r → R) :
    Unitriangular.map f (J.motion F t) = J.motion F (f ∘ t) := by
  refine Unitriangular.ext_lt fun i ↦ Fin.cases (by simp) fun j _ ↦ ?_
  rw [Unitriangular.map_apply, motion_succ, motion_succ, ← RingHom.comp_apply, comp_eval₂Hom]
  rw [Subsingleton.elim (f.comp (Int.castRingHom R)) (Int.castRingHom A)]
  rfl

private theorem linear_combination (g : G d R) (i : Fin (d + 1)) :
    ∃ P : MvPolynomial (Fin r) R, ∀ t (j : Fin d),
      coeff (J.power j) (translate t P) = (g * J.motion F t) i j.succ := by
  refine ⟨∑ k, g i k • map (Int.castRingHom R) (J.row F k), fun t j ↦ ?_⟩
  rw [Unitriangular.mul_apply, map_sum, coeff_sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, coeff_smul_apply, coeff_translate, hasse_map, eval_map, motion_succ]
  rfl

private theorem dvd_coeff_translate {n : ℕ} {P : MvPolynomial (Fin r) R}
    (ord : ∀ u ∈ P.support, n ≤ u.degree)
    {v : Fin r → R} {z : R} (hv : ∀ i, z ∣ v i) (u : Multi r) :
    z ^ (n - u.degree) ∣ coeff u (translate v P) := by
  rw [coeff_translate, (hasse u P).as_sum, map_sum]
  refine Finset.dvd_sum fun m hm ↦ ?_
  have hdeg : n - u.degree ≤ m.degree := by
    rw [Nat.sub_le_iff_le_add, ← map_add]
    exact ord _ (mem_support_of_mem_support_hasse hm)
  rw [eval_monomial]
  apply dvd_mul_of_dvd_right
  apply (pow_dvd_pow z hdeg).trans
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ pow_dvd_pow_of_dvd (hv i) _

theorem dvd_motion {t t' : Fin r → R} {z : R} (ht : ∀ k, z ∣ t' k - t k)
    (i j : Fin (d + 1)) :
    z ^ ((J.wt j).val - (J.wt i).val) ∣ ((J.motion F t)⁻¹ * J.motion F t') i j := by
  obtain ⟨P, hP⟩ := J.linear_combination F (J.motion F t)⁻¹ i
  have ord : ∀ u ∈ (translate t P).support, s - (J.wt i).val ≤ u.degree := by
    intro u hu
    by_contra! hsmall
    obtain ⟨k, rfl⟩ := J.cover u (by omega)
    have hne : i ≠ k.succ := by
      rintro rfl
      rw [J.val_wt_succ] at hsmall
      omega
    rw [mem_support_iff] at hu
    change coeff (J.power k) (translate t P) ≠ 0 at hu
    rw [hP, inv_mul_cancel, Unitriangular.one_apply_ne hne] at hu
    exact hu rfl
  cases j using Fin.cases with
  | zero => simp
  | succ j =>
    rw [← hP, J.val_wt_succ, Nat.sub_right_comm]
    have step := dvd_coeff_translate (v := t' - t) ord ht (J.power j)
    rwa [translate_translate, sub_add_cancel] at step

theorem motion_add [NeZero d] (t : Fin r → R)
    {f : MvPolynomial (Fin r) ℤ} {y : R}
    (h : ∀ u : Multi r, u.degree < s →
      eval₂Hom (Int.castRingHom R) t (hasse u f) = if u = 0 then y else 0) :
    J.motion (F + f) t = J.motion F t * central d y := by
  apply entry_ext
  rintro ⟨i, j, hij⟩
  cases j using Fin.cases with
  | zero => simp at hij
  | succ j =>
    rw [entry_mul_central]
    simp only [entry, motion_succ]
    cases i using Fin.cases with
    | zero =>
      rw [row_zero, row_zero, map_add, map_add, h _ (J.lt _)]
      simp [J.power_eq_zero_iff, Root.ext_iff, eq_comm (a := j.succ)]
    | succ i =>
      simp [Root.ext_iff, Ne.symm (Fin.succ_ne_zero i)]

theorem degree_row (i) {D : ℕ} (hD : s ≤ D) (hF : totalDegree F ≤ D) :
    (J.row F i).totalDegree ≤ D := by
  cases i using Fin.cases with
  | zero => exact hF
  | succ i =>
    rw [row_succ]
    exact (totalDegree_monomial_le ..).trans ((J.lt _).le.trans hD)

end JetIndex

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Shared.LinearNormalization
section
section
namespace OAI.NumberTheory.Transcendence.Shared.LinearNormalization

section

variable {I E A : Type*} [CommSemiring E] [CommSemiring A] [Algebra E A]

noncomputable def line (p : MvPolynomial I E) (h : I → A) (v : I → E) : Polynomial A :=
  MvPolynomial.aeval (fun i => Polynomial.C (h i) + Polynomial.C (algebraMap E A (v i)) * Polynomial.X) p

private theorem top_product (s : Finset I) (f : I → Polynomial A) (d : I → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hds, hcs⟩ := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    have hdi := hd i (Finset.mem_insert_self i s)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdi hds),
      (Polynomial.coeff_mul_add_eq_of_natDegree_le hdi hds).trans (congrArg (_ * ·) hcs)⟩

private theorem line_monomial (e : I →₀ ℕ) (r : E) (h : I → A) (v : I → E) :
    (line (MvPolynomial.monomial e r) h v).natDegree ≤ e.degree ∧
    (line (MvPolynomial.monomial e r) h v).coeff e.degree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.monomial e r)) := by
  let f (i : I) := Polynomial.C (h i) + Polynomial.C (algebraMap E A (v i)) * Polynomial.X
  have hf (i : I) : (f i).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hc (i : I) : (f i).coeff 1 = algebraMap E A (v i) := by simp [f]
  have hfd (i : I) : (f i ^ e i).natDegree ≤ e i := by
    simpa using Polynomial.natDegree_pow_le_of_le (e i) (hf i)
  have hfc (i : I) : (f i ^ e i).coeff (e i) = algebraMap E A (v i) ^ e i := by
    simpa [hc] using Polynomial.coeff_pow_of_natDegree_le (m := e i) (hf i)
  obtain ⟨hdeg, hcoeff⟩ := top_product e.support (fun i => f i ^ e i) e (fun i _ => hfd i)
  simp only [line, MvPolynomial.aeval_monomial, Polynomial.algebraMap_apply, Finsupp.prod,
    Finsupp.degree_apply, MvPolynomial.eval_monomial, map_mul, map_prod, map_pow]
  exact ⟨(Polynomial.natDegree_C_mul_le _ _).trans hdeg,
    by rw [Polynomial.coeff_C_mul, hcoeff]; simp_rw [hfc]⟩

private theorem line_eq_sum (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    line p h v = ∑ e ∈ p.support, line (MvPolynomial.monomial e (p.coeff e)) h v := by
  unfold line
  conv_lhs => rw [p.as_sum, map_sum]

theorem natDegree_line_le (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).natDegree ≤ p.totalDegree := by
  rw [line_eq_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he =>
    (line_monomial e _ h v).1.trans (MvPolynomial.le_totalDegree he)

theorem coeff_line_totalDegree (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).coeff p.totalDegree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p)) := by
  classical
  rw [line_eq_sum, Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply,
    map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases hd : e.degree = p.totalDegree
  · simpa only [hd, ite_true] using (line_monomial e (p.coeff e) h v).2
  · rw [ite_eq_right hd]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((line_monomial e _ h v).1.trans_lt
      (lt_of_le_of_ne (MvPolynomial.le_totalDegree he) hd))

end

section

variable {K B A I : Type*} [Field K] [CommRing B] [Nontrivial B] [Algebra K B]
    [CommRing A] [Algebra B A]

theorem isIntegral_of_line_root (p : MvPolynomial I K) (h : I → B) (v : I → K) (x : A)
    (ht : MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p) ≠ 0)
    (hx : Polynomial.aeval x (line p h v) = 0) : IsIntegral B x := by
  have htop : IsUnit ((line p h v).coeff p.totalDegree) := by
    rw [coeff_line_totalDegree]
    exact ht.isUnit.map (algebraMap K B)
  have hdegree := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_line_le p h v) htop.ne_zero
  have hu : IsUnit (line p h v).leadingCoeff := by simpa [Polynomial.leadingCoeff, hdegree] using htop
  refine ⟨hu.unit⁻¹.val • line p h v, Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hu, ?_⟩
  change Polynomial.aeval x (hu.unit⁻¹.val • line p h v) = 0
  rw [map_smul, hx, smul_zero]

end

section

variable {K A I : Type*} [CommRing K] [CommRing A] [Algebra K A]

theorem integral_over_new_generators (B : Subalgebra K A) (g : I → A)
    (hgen : ∀ i, IsIntegral B (g i)) (a : A)
    (ha : IsIntegral (Algebra.adjoin K (Set.range g)) a) : IsIntegral B a := by
  let T := integralClosure B A
  have hle : Algebra.adjoin K (Set.range g) ≤ T.restrictScalars K :=
    Algebra.adjoin_le (by rintro x ⟨i, rfl⟩; exact hgen i)
  let f := Subalgebra.inclusion hle
  have h : IsIntegral T a :=
    RingHom.IsIntegralElem.of_comp (f := f.toRingHom) (g := algebraMap T A) ha
  exact isIntegral_trans (A := T) a h

end

section

open MvPolynomial

theorem topComponent_ne_zero {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    (hp : p ≠ 0) : homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨d, hd, hdeg⟩ :=
    p.support.exists_mem_eq_sup (support_nonempty.mpr hp) (fun d => d.degree)
  change p.totalDegree = d.degree at hdeg
  intro h
  apply mem_support_iff.mp hd
  simpa [coeff_homogeneousComponent, hdeg.symm] using
    congrArg (fun q : MvPolynomial σ R => q.coeff d) h

end

section

open MvPolynomial

theorem exists_base_nonzero (K : Type*) [Field K] [Infinite K] {E ι : Type*} [Field E]
    [Algebra K E] {p : MvPolynomial ι E} (hp : p ≠ 0) :
    ∃ a : ι → K, eval (algebraMap K E ∘ a) p ≠ 0 := by
  by_contra! he
  apply hp
  apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap K E))
    (fun _ => Set.infinite_range_of_injective (algebraMap K E).injective)
  intro x hx
  choose a ha using fun i => hx i (Set.mem_univ i)
  have h : x = algebraMap K E ∘ a := by
    funext i
    exact (ha i).symm
  simp [h, he]

variable {K E A : Type*} [Field K] [Infinite K] [Field E] [Algebra K E]
  [CommRing A] [Nontrivial A] [Algebra E A] [Algebra K A] [IsScalarTower K E A]

private theorem base_shear {n : ℕ} (g : Fin (n+1) → A)
    (dep : ¬ Function.Injective (aeval g : MvPolynomial (Fin (n+1)) E →ₐ[E] A)) :
    ∃ v : Fin n → K, ∀ i : Fin (n+1),
      IsIntegral (Algebra.adjoin E (Set.range (fun j : Fin n => g j.succ - v j • g 0))) (g i) := by
  classical
  rw [injective_iff_map_eq_zero] at dep
  push Not at dep
  obtain ⟨p, hp, hne⟩ := dep
  obtain ⟨w, hw⟩ := exists_base_nonzero K (mul_ne_zero (X_ne_zero (R := E) (0 : Fin (n+1)))
    (topComponent_ne_zero hne))
  rw [map_mul, mul_ne_zero_iff, eval_X] at hw
  let v := algebraMap K E ∘ w
  let slopes (j : Fin n) := w j.succ * (w 0)⁻¹
  let sh (j : Fin n) := g j.succ - slopes j • g 0
  let B := Algebra.adjoin E (Set.range sh)
  let h : Fin (n+1) → B := Fin.cons 0 (fun j => ⟨sh j, Algebra.subset_adjoin ⟨j, rfl⟩⟩)
  let x := (v 0)⁻¹ • g 0
  have coords (i : Fin (n+1)) : algebraMap B A (h i) + v i • x = g i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change (0 : A) + v 0 • ((v 0)⁻¹ • g 0) = _
      simp [smul_smul, show v 0 ≠ 0 from hw.1]
    · change (g j.succ - slopes j • g 0) + v j.succ • ((v 0)⁻¹ • g 0) = _
      rw [smul_smul, ← algebraMap_smul E (slopes j) (g 0)]
      simp [v, slopes]
  have root : Polynomial.aeval x (line p h v) = 0 := by
    let f : Polynomial B →ₐ[E] A := (Polynomial.aeval x).restrictScalars E
    change f (aeval _ p) = 0
    rw [MvPolynomial.comp_aeval_apply]
    have hsub : (fun i => f (Polynomial.C (h i) + Polynomial.C (algebraMap E B (v i)) *
        Polynomial.X)) = g := by
      funext i
      simpa [f, Algebra.smul_def, ← IsScalarTower.algebraMap_apply E B A] using coords i
    change aeval _ p = 0
    rw [show (fun i => f ((Polynomial.C (h i) + Polynomial.C (algebraMap E B (v i)) *
      Polynomial.X))) = g from hsub]
    exact hp
  have hx := isIntegral_of_line_root p h v x hw.2 root
  refine ⟨slopes, fun i => ?_⟩
  change IsIntegral B (g i)
  rw [← coords i]
  exact isIntegral_algebraMap.add (hx.smul (v i))

theorem normalize_over_base {n : ℕ} (g : Fin n → A)
    (hg : ∀ a : A, IsIntegral (Algebra.adjoin E (Set.range g)) a) :
    ∃ r ≤ n, ∃ Q : Fin r → A,
      (∀ j, Q j ∈ Submodule.span K (Set.range g)) ∧
      Function.Injective (aeval Q : MvPolynomial (Fin r) E →ₐ[E] A) ∧
      ∀ a : A, IsIntegral (Algebra.adjoin E (Set.range Q)) a := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, g, fun j => j.elim0, ?_, hg⟩
    intro p q eq
    rw [eq_C_of_isEmpty p, eq_C_of_isEmpty q] at eq ⊢
    exact congrArg C ((algebraMap E A).injective (by simpa only [aeval_C] using eq))
  | succ n ih =>
    by_cases hi : Function.Injective (aeval g : MvPolynomial (Fin (n+1)) E →ₐ[E] A)
    · exact ⟨_, le_rfl, g, fun j => Submodule.subset_span ⟨j, rfl⟩, hi, hg⟩
    obtain ⟨v, hv⟩ := base_shear (K := K) g hi
    let g' (j : Fin n) := g j.succ - v j • g 0
    obtain ⟨r, hr, Q, hQ, hinj, hint⟩ := ih g' (fun a =>
      integral_over_new_generators (Algebra.adjoin E (Set.range g')) g hv a (hg a))
    have hs : Submodule.span K (Set.range g') ≤ Submodule.span K (Set.range g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.succ, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    exact ⟨r, hr.trans (Nat.le_succ _), Q, fun j => hs (hQ j), hinj, hint⟩

end

end OAI.NumberTheory.Transcendence.Shared.LinearNormalization
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CoordinateRestriction
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra MvPolynomial HorizontalPacket

namespace JetIndex

variable {s r d : ℕ} (J : JetIndex s r d)
variable (F : MvPolynomial (Fin r) ℤ)
variable {R : Type} [CommRing R] (base : Fin r → R) (i : Fin r)

def shape [NeZero r] : Shape d s where
  wt := J.wt
  mono := J.monotone_wt
  onto := J.wt_onto

def axis : Fin r → Polynomial R :=
  Function.update (Polynomial.C ∘ base) i Polynomial.X

open OAI.NumberTheory.Transcendence.Shared.LinearNormalization in
private theorem degree_axis :
    (eval₂Hom (Int.castRingHom (Polynomial R)) (axis base i) F).natDegree ≤
      F.totalDegree := by
  let b := Function.update base i 0
  let v := fun k ↦ if k = i then (1 : ℤ) else 0
  have heq : axis base i = fun k ↦
      Polynomial.C (b k) + Polynomial.C (algebraMap ℤ R (v k)) * Polynomial.X := by
    ext1 k
    by_cases h : k = i <;> simp [axis, b, v, h]
  rw [heq]
  exact natDegree_line_le F b v

def wire : G d (Polynomial R) :=
  J.motion F (axis base i)

theorem eval_wire (t : R) :
    Unitriangular.map (Polynomial.evalRingHom t) (J.wire F base i) =
      J.motion F (Function.update base i t) := by
  unfold wire
  rw [map_motion]
  congr 1
  funext k
  by_cases h : k = i <;> simp [axis, h]

theorem horizontal_wire [NeZero r] {D : ℕ} (hs : 0 < s) (hD : s ≤ D)
    (hF : F.totalDegree ≤ D) :
    Horizontal J.shape (J.wire F base i) D where
  pos := hs.trans_le hD
  deg := by
    rintro ⟨j, k, hjk⟩
    cases k using Fin.cases with
    | zero => simp at hjk
    | succ k =>
      simp only [entry, wire, motion_succ]
      exact (degree_axis ..).trans <| (totalDegree_hasse_le ..).trans <|
        (Nat.sub_le ..).trans <| J.degree_row F j hD hF
  dvd := by
    intro A _ f x z root
    rw [wire, map_motion, map_motion]
    refine J.dvd_motion F ?_ root.i root.j
    intro k
    by_cases h : k = i <;> simp [axis, h]

end JetIndex

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Parameters
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open Real Filter AlgebraicTransport.Hermite

def wireCost (m ν : ℕ) (H : ℝ) : ℝ :=
  10 * m * ν * (Real.log (2 + m) + H)

def wireLeak (d : ℕ) (a σ : ℝ) : ℝ :=
  10 * (d : ℝ)^3 * σ / a

def slack (d : ℕ) (L : ℝ) : ℝ :=
  exp (-L / (64 * (d : ℝ)))

theorem slack_pos (d : ℕ) (L : ℝ) : 0 < slack d L :=
  exp_pos _

structure Parameters (r d : ℕ) (a L : ℝ) where
  σ : ℝ
  pos : 0 < σ
  small : σ ≤ a / (2 * (d : ℝ)^3)
  one : σ ≤ 1
  leak : (r : ℝ) * wireLeak d a σ ≤ slack d L
  M : ℕ
  wrap : 1 ≤ slack d L * (M + 1 : ℝ)

namespace Parameters

variable {r d : ℕ} {a L : ℝ}

theorem exists_parameters (hr : 0 < r) (hd : 0 < d) (ha : 0 < a) (L : ℝ) :
    Nonempty (Parameters r d a L) := by
  have hp := slack_pos d L
  let σ := min (slack d L * a / (r * (10 * (d : ℝ)^3))) (min (a / (2 * (d : ℝ)^3)) 1)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / slack d L)
  refine ⟨⟨σ, by unfold σ; positivity, min_le_of_right_le (min_le_left ..),
    min_le_of_right_le (min_le_right ..), ?_, M, ?_⟩⟩
  · rw [wireLeak, ← mul_div_assoc, div_le_iff₀ ha, ← mul_assoc,
      ← le_div_iff₀' (by positivity)]
    exact min_le_left ..
  · rw [← div_le_iff₀' hp]
    exact hM.le.trans (le_add_of_nonneg_right zero_le_one)

variable (p : Parameters r d a L)

def slope : ℝ := 2 / p.σ ^ 2 + 1

theorem slope_nonneg : 0 ≤ p.slope := by unfold slope; positivity

def radius : ℝ := 1 + (r + 2) * p.slope + p.M

theorem nodes_pos {D : ℕ} (hD : 1 ≤ D) : 0 < nodes p.σ D := by
  have := p.pos
  unfold nodes
  positivity

theorem nodes_le {D : ℕ} (hD : 1 ≤ D) :
    (nodes p.σ D : ℝ) ≤ p.slope * D := by
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  rw [mul_comm 2, mul_div_assoc, slope, add_mul, one_mul, mul_comm (D : ℝ)]
  exact add_le_add_right (by exact_mod_cast hD) _

theorem copies_pos : ∀ᶠ q : ℕ in atTop, 0 < copies p.σ q := by
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop p.pos
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with q hq
  exact Nat.floor_pos.mpr hq

theorem copies_le (q : ℕ) : copies p.σ q ≤ q := by
  have := p.pos
  apply Nat.cast_le (α := ℝ) |>.mp
  exact (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (by positivity) p.one)

private def factor : ℝ := 10 * p.slope * (p.slope + 2)

private theorem wire_bound {D : ℕ} (hD : 1 ≤ D) {H W : ℝ} (hH : 1 + D ≤ H)
    (budget : D * H ≤ W) (q : ℕ) :
    wireCost (nodes p.σ D) (copies p.σ q) H ≤ q * p.factor * W := by
  have hB := p.slope_nonneg
  have hf : 0 ≤ p.factor := by unfold factor; positivity
  have hH0 : 0 ≤ H := (by positivity : (0 : ℝ) ≤ 1 + D).trans hH
  have hl : Real.log (2 + nodes p.σ D) + H ≤ (p.slope + 2) * H := by
    have log := Real.log_le_sub_one_of_pos
      (by positivity : 0 < (2 : ℝ) + nodes p.σ D)
    linear_combination log + p.nodes_le hD + (p.slope + 1) * hH + hB +
      (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
  unfold wireCost
  calc
    _ ≤ 10 * (p.slope * D) * q * ((p.slope + 2) * H) :=
      mul_le_mul_of_nonneg_left hl (by positivity) |>.trans (by
        gcongr
        · exact p.nodes_le hD
        · exact p.copies_le q)
    _ = q * p.factor * (D * H) := by unfold factor; ring
    _ ≤ _ := by gcongr

private theorem grid {u x s : ℝ} (hs : 1 ≤ s) (hu : 0 < u) (hx : u ≤ x) :
    ∃ v, (∃ t : ℕ, v = (1 + 1 / (8 * s)) ^ t * u) ∧ x ≤ v ∧ v ≤ 2 * x := by
  let r := 1 + 1 / (8 * s)
  have hs' : 0 < 8 * s := by positivity
  have hr : 1 < r := lt_add_of_pos_right _ (by positivity)
  have hr' : r ≤ 2 :=
    (add_le_add_right ((div_le_one hs').mpr (by linarith)) 1).trans (by norm_num)
  obtain ⟨t, h, h'⟩ := exists_nat_pow_near ((one_le_div hu).mpr hx) hr
  refine ⟨_, ⟨t+1, rfl⟩, ((div_lt_iff₀ hu).mp h').le, ?_⟩
  change r ^ _ * _ ≤ _
  rw [pow_succ', mul_assoc]
  have hr0 : 0 ≤ r := by positivity
  exact mul_le_mul hr' ((le_div_iff₀ hu).mp h) (by positivity) (by norm_num)

theorem budgets (hd : (1 : ℝ) ≤ d) (hL : 0 < L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {D : ℕ} {H W : ℝ},
      1 ≤ D → 1 + D ≤ H → D * H ≤ W → 1 ≤ W →
      ∃ T ≥ L, (∃ t : ℕ, T = (1 + 1 / (8 * (d : ℝ))) ^ t * L) ∧
        p.radius * W ≤ T / 2 ∧
        ∀ q : ℕ,
          2 * (q * T * exp L + r * wireCost (nodes p.σ D) (copies p.σ q) H) ≤
            q * C * W := by
  let b := max L (2 * p.radius)
  let c := 2 * (2 * b * exp L + r * p.factor)
  refine ⟨max 1 c, le_max_left .., ?_⟩
  intro D H W hD hH budget hW
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have lo : L ≤ b * W := (le_mul_of_one_le_right hL.le hW).trans (by gcongr; exact le_max_left ..)
  obtain ⟨T, heq, lower, upper⟩ := grid hd hL lo
  refine ⟨T, lo.trans lower, heq, ?_, fun q ↦ ?_⟩
  · rw [le_div_iff₀' (by norm_num), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_right ..) hW0).trans lower
  · calc
      _ ≤ 2 * (q * (2 * (b * W)) * exp L + r * (q * p.factor * W)) := by
        gcongr
        exact p.wire_bound hD hH budget q
      _ = q * c * W := by unfold c; ring
      _ ≤ _ := by gcongr; exact le_max_right ..

end Parameters

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Grid
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open MvPolynomial OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport

variable {s r d m M : ℕ}

abbrev Node (r m : ℕ) := Fin r → Fin m

def point (R : Type) [CommRing R] (j : Node r m) : Fin r → R :=
  fun i ↦ (j i).val

abbrev Color (r m M : ℕ) := Node r m → Fin (M+1)

def Jet (s : ℕ) (f : MvPolynomial (Fin r) ℤ) {R : Type} [CommRing R]
    (a : Fin r → R) (y : R) : Prop :=
  ∀ u : Multi r, u.degree < s →
    eval₂Hom (Int.castRingHom R) a (hasse u f) = if u = 0 then y else 0

def paint (f : MvPolynomial (Fin r) ℤ) (c : Color r m M) : MvPolynomial (Fin r) ℤ :=
  ∑ j : Node r m, (c j).val • translate (- point ℤ j) f

theorem degree_paint (f : MvPolynomial (Fin r) ℤ) (c : Color r m M) :
    (paint f c).totalDegree ≤ f.totalDegree :=
  totalDegree_finsetSum_le fun _ _ ↦
    (totalDegree_smul_le ..).trans (totalDegree_translate_le ..)

private theorem exists_turn (f : MvPolynomial (Fin r) ℤ) (j : Node r m) :
    ∃ e : Equiv.Perm (Color r m M), ∀ c, c j ≠ Fin.last M →
      paint f (e c) = paint f c + translate (- point ℤ j) f := by
  let e : Equiv.Perm (Color r m M) :=
    Equiv.piCongrRight fun k ↦ if k = j then finRotate _ else Equiv.refl _
  refine ⟨e, fun c h ↦ ?_⟩
  have val (k) : (e c k).val = (c k).val + if k = j then 1 else 0 := by
    by_cases hk : k = j <;> simp only [e, Equiv.piCongrRight_apply, Pi.map]
    · subst k
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact coe_finRotate_of_ne_last h
    · simp [hk]
  simp only [paint, val, add_smul, Finset.sum_add_distrib]
  simp [ite_smul]

variable {f : MvPolynomial (Fin r) ℤ}
variable {R : Type} [CommRing R] {a : Fin r → R} {y : R}

theorem Jet.translate (jet : Jet s f a y) (j : Node r m) :
    Jet s (translate (- point ℤ j) f) (a + point R j) y := by
  intro u hu
  have eq : Int.castRingHom R ∘ (- point ℤ j) + (a + point R j) = a := by
    ext; simp [point]
  rw [hasse_translate, eval₂Hom_translate, eq, jet _ hu]

private theorem wraparound (j : Node r m) {δ : ℝ} (h : 1 ≤ δ * (M+1 : ℝ)) :
    (Nat.card {c : Color r m M // c j = Fin.last M} : ℝ) ≤
      δ * Fintype.card (Color r m M) := by
  have even : EvenFibers (fun c : Color r m M ↦ c j) :=
    EvenFibers.of_prod (Equiv.piSplitAt j _) fun _ ↦ rfl
  rw [← even.card_mul (Fin.last M), Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, ← mul_assoc]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) h

theorem JetIndex.motion_match [NeZero d] (J : JetIndex s r d) (jet : Jet s f a y)
    (j : Node r m) {δ : ℝ} (h : 1 ≤ δ * (M+1 : ℝ)) :
    Match (fun c : Color r m M ↦ J.motion (paint f c) (a + point R j))
      (fun c ↦ central d y * J.motion (paint f c) (a + point R j)) δ := by
  obtain ⟨e, he⟩ := exists_turn (M := M) f j
  refine Match.symm ⟨e, le_trans (Nat.cast_le.mpr ?_) (wraparound j h)⟩
  refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
  intro c hne
  by_contra hc
  dsimp only at hne
  rw [he c hc, J.motion_add _ _ (jet.translate j), central_comm] at hne
  exact hne rfl

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Localization
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open NumberField MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {K : Type} [Field K]

structure Code (s r : ℕ) (y : 𝓞 K) (W : ℝ)
    (R : Type) [CommRing R] [Algebra (𝓞 K) R] where
  D : ℕ
  s_le : s ≤ D
  H : ℝ
  D_le : 1 + D ≤ H
  budget : D * H ≤ W
  f : MvPolynomial (Fin r) ℤ
  deg : f.totalDegree ≤ D
  size : ‖f‖ ≤ Real.exp W
  t : Fin r → R
  shift (i) : ∃ b c : 𝓞 K, c ≠ 0 ∧
    algebraMap (𝓞 K) R c * t i = algebraMap (𝓞 K) R b ∧
    ∀ v : InfinitePlace K, v b ≤ Real.exp H ∧ v c ≤ Real.exp H
  jet : Jet s f t (algebraMap (𝓞 K) R y)

variable {s r : ℕ} {y : 𝓞 K}

namespace Code

variable {W : ℝ} {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable (C : Code s r y W R)

theorem positive [NeZero s] : 1 ≤ C.D :=
  (NeZero.one_le (n := s)).trans C.s_le

theorem nonneg : 0 ≤ C.H :=
  le_trans (by positivity) C.D_le

theorem square : (C.D : ℝ)^2 ≤ W := by
  rw [pow_two]
  apply le_trans _ C.budget
  gcongr
  exact (le_add_of_nonneg_left zero_le_one).trans C.D_le

end Code

variable [NumberField K]

open scoped nonZeroDivisors in
private theorem away (a : Fin r → K) :
    ∃ (u : 𝓞 K) (R : Subalgebra (𝓞 K) K), u ≠ 0 ∧
      IsLocalization.Away u R ∧ ∀ i, a i ∈ R := by
  obtain ⟨⟨u, hu⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 K)⁰ a
  refine ⟨u, Localization.subalgebra K _ (Submonoid.powers_le.mpr hu),
    nonZeroDivisors.ne_zero hu, inferInstance, fun i ↦ ?_⟩
  obtain ⟨b, hb⟩ := h i
  refine ⟨b, u, Submonoid.mem_powers _, (IsLocalization.mk'_eq_iff_eq_mul.mpr ?_).symm⟩
  rw [hb, Algebra.smul_def, mul_comm]

theorem exists_code {J cost : ℝ} (hJ : 0 ≤ J) (enc : Encoding.Encoded s r y J cost) :
    ∃ (u : 𝓞 K) (R : Subalgebra (𝓞 K) K), u ≠ 0 ∧ IsLocalization.Away u R ∧
      Nonempty (Code s r y (J + cost) R) := by
  obtain ⟨D, hs, H, hD, budget, f, deg, size, a, shift, jet⟩ := enc
  obtain ⟨u, R, hu, loc, mem⟩ := away a
  let t : Fin r → R := fun i ↦ ⟨a i, mem i⟩
  refine ⟨u, R, hu, loc, ⟨⟨D, hs, H, hD, budget.trans (le_add_of_nonneg_left hJ),
    f, deg, size, t, ?_, ?_⟩⟩⟩
  · intro i
    obtain ⟨b, c, hc, ha, bounds⟩ := shift i
    refine ⟨b, c, hc, ?_, bounds⟩
    rw [mul_comm]
    exact Subtype.ext ha
  · intro v hv
    let φ : R →+* K := R.val.toRingHom
    have inj : Function.Injective φ := Subtype.val_injective
    apply inj
    rw [← RingHom.comp_apply, comp_eval₂Hom,
      Subsingleton.elim (φ.comp (Int.castRingHom R)) (Int.castRingHom K),
      apply_ite φ, map_zero]
    exact jet _ hv

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CoefficientBounds
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open Real MvPolynomial OAI.NumberTheory.ABC.Decoder
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s r d m M D : ℕ}

private theorem point_norm (j : Node r m) (i : Fin r) :
    ‖point ℤ j i‖ ≤ (m : ℝ) := by
  simp [point, (j i).isLt.le]

private theorem shifted {t : Fin r → ℤ}
    (ht : ∀ i, ‖t i‖ ≤ (m : ℝ)) {b : ℝ} {f : MvPolynomial (Fin r) ℤ}
    (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp b) :
    ‖translate t f‖ ≤ exp (b + D * m) := by
  have one : 1 ≤ exp (m : ℝ) := one_le_exp (by positivity)
  rw [exp_add, exp_nat_mul]
  refine (norm_bind₁_le_pow one ?_ f).trans ?_
  · intro i
    refine (norm_add_le ..).trans (le_trans ?_ (add_one_le_exp _))
    rw [norm_C, norm_X]
    gcongr
    exact ht i
  · exact mul_le_mul size (pow_le_pow_right₀ one deg) (by positivity) (by positivity)

private theorem paint_norm {b : ℝ} {f : MvPolynomial (Fin r) ℤ}
    (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp b)
    (c : Color r m M) :
    ‖paint f c‖ ≤ exp (r * m + (M + (b + D * m))) := by
  have card : (Fintype.card (Node r m) : ℝ) ≤ exp (r * (m : ℝ)) := by
    simp only [Node, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (add_one_le_exp (m : ℝ) |>.trans' (by linarith)) r
  rw [exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right card (exp_pos _).le)
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  unfold paint
  apply norm_sum_le_of_le
  intro j _
  rw [exp_add]
  refine (norm_nsmul_le ..).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (exp_pos _).le)
  · refine le_trans ?_ (add_one_le_exp M)
    exact_mod_cast (c j).isLt.le
  · exact shifted (by simpa using point_norm j) deg size

private theorem motion_size (J : JetIndex s r d) {b : ℝ} (hb : 0 ≤ b)
    {f : MvPolynomial (Fin r) ℤ} (hD : s ≤ D) (deg : f.totalDegree ≤ D)
    (size : ‖f‖ ≤ exp b) (j : Node r m) (root : Root d) :
    |(entry (R := ℤ) (J.motion f (point ℤ j)) root : ℝ)| ≤ exp (b + D * m) := by
  rw [← Int.norm_eq_abs]
  rcases root with ⟨i, k, lt⟩
  cases k using Fin.cases with
  | zero => simp at lt
  | succ k =>
    have coef :
        (J.motion f (point ℤ j)) i k.succ =
          coeff (J.power k) (translate (point ℤ j) (J.row f i)) := by
      rw [J.motion_succ, Subsingleton.elim (Int.castRingHom ℤ) (RingHom.id ℤ),
        coeff_translate]
      rfl
    change ‖(J.motion f (point ℤ j)) i k.succ‖ ≤ _
    rw [coef]
    refine (norm_coeff_le ..).trans <|
      shifted (point_norm _) (J.degree_row f _ hD deg) ?_
    cases i using Fin.cases with
    | zero => exact size
    | succ i => simpa using one_le_exp hb

theorem JetIndex.palette_bound (J : JetIndex s r d)
    {B W : ℝ} (hB : 0 ≤ B) (hm : (m : ℝ) ≤ B * D)
    (hW : 1 ≤ W) (hs : s ≤ D) (hd : 1 ≤ D) (hD : (D : ℝ)^2 ≤ W)
    {f : MvPolynomial (Fin r) ℤ} (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp W)
    (c : Color r m M) (j : Node r m) (root : Root d) :
    |(entry (R := ℤ) (J.motion (paint f c) (point ℤ j)) root : ℝ)| ≤
      exp ((1 + (r + 2) * B + M) * W) := by
  have nW : 0 ≤ W := zero_le_one.trans hW
  refine (motion_size J (by positivity) hs ((degree_paint ..).trans deg)
    (paint_norm deg size c) j root).trans ?_
  rw [exp_le_exp]
  have hd' : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have v : (D : ℝ) * m ≤ B * W :=
    calc
      _ ≤ (D : ℝ) * (B * D) := by gcongr
      _ = B * D^2 := by ring
      _ ≤ _ := by gcongr
  have u : (m : ℝ) ≤ B * W := (le_mul_of_one_le_left (by positivity) hd').trans v
  linear_combination (r : ℝ) * u + 2 * v + (M : ℝ) * hW

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.GridEnvelope
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open Real OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport BoxAux OAI.LinearAlgebra

variable {d : ℕ} {L T : ℝ}

private theorem envelope (hd : 1000 ≤ d) (hL : (d : ℝ)^4 ≤ L) (hT : L ≤ T)
    {z : G d ℤ} (hz : ∀ e : Root d, |(entry (R := ℤ) z e : ℝ)| ≤ exp (T/2)) :
    Match (fun x : Box d T ↦ x.val) (fun x ↦ x.val * z) (slack d L) := by
  have sc := Scales.of_ge hd hL
  have hT0 : 0 ≤ T := sc.L_nonneg.trans hT
  have small : Bound (dil T z - 1) (-(L / (8 * d))) := by
    refine bound_dil_sub fun e ↦ (hz e).trans <| exp_le_exp.mpr ?_
    have hw : (1 : ℝ) ≤ e.step := by exact_mod_cast e.step_pos
    linarith only [le_mul_of_one_le_left hT0 hw, hT, sc.large_gap, sc.d_nonneg]
  obtain ⟨p, hp⟩ := (Box.match_right sc small).symm
  refine ⟨p, hp.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))⟩
  linear_combination (3 / 8) * sc.d_nonneg

open MvPolynomial AlgebraicTransport.Hermite
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

theorem Parameters.absorb {r s D : ℕ} {a W : ℝ} (p : Parameters r d a L)
    (J : JetIndex s r d) (hd : 1000 ≤ d) (hL : (d : ℝ)^4 ≤ L) (hT : L ≤ T)
    (hW : 1 ≤ W) (range : p.radius * W ≤ T / 2)
    (hs : s ≤ D) (pos : 1 ≤ D) (sq : (D : ℝ)^2 ≤ W)
    {f : MvPolynomial (Fin r) ℤ} (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp W)
    (R : Type) [CommRing R]
    (c : Color r (nodes p.σ D) p.M) (j : Node r (nodes p.σ D)) :
    Match (box R d T) (fun x ↦ box R d T x * J.motion (paint f c) (point R j)) (slack d L) := by
  have small := J.palette_bound p.slope_nonneg (p.nodes_le pos) hW hs pos sq deg size c j
  have source := envelope hd hL hT fun e ↦ (small e).trans (exp_le_exp.mpr range)
  have cast : Int.castRingHom R ∘ point ℤ j = point R j := by
    ext; simp [point]
  unfold box
  simpa only [map_mul, J.map_motion, cast]
    using source.map (Unitriangular.map (Int.castRingHom R))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost
section
section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost

open Matrix NumberField

variable {ι κ τ K : Type} [Field K]
variable [Fintype κ] {R : Matrix ι κ (𝓞 K)} {h k : ℝ}

theorem mono (hR : RowCost K R h) (hh : h ≤ k) : RowCost K R k :=
  fun v i => (hR v i).trans (Real.exp_le_exp.mpr hh)

theorem entry_le (hR : RowCost K R h) (v : InfinitePlace K) (i : ι) (j : κ) :
    v (R i j) ≤ Real.exp h :=
  (Finset.single_le_sum (fun x _ => apply_nonneg v (R i x : K))
    (Finset.mem_univ j)).trans (hR v i)

theorem one [DecidableEq κ] : RowCost K (1 : Matrix κ κ (𝓞 K)) 0 := by
  intro v i
  simp [Matrix.one_apply, apply_ite]

theorem submatrix {σ : Type} [Fintype σ] (hR : RowCost K R h)
    (f : τ → ι) (g : σ ≃ κ) : RowCost K (R.submatrix f g) h := by
  intro v t
  exact le_trans (g.sum_comp (fun j => v (R (f t) j))).le (hR v (f t))

theorem blockDiagonal [Fintype τ] [DecidableEq τ] {Q : τ → Matrix ι κ (𝓞 K)}
    (hQ : ∀ t, RowCost K (Q t) h) : RowCost K (blockDiagonal Q) h := by
  rintro v ⟨i, t⟩
  simpa [Fintype.sum_prod_type, blockDiagonal_apply, apply_ite] using hQ t v i

theorem mul [Fintype τ] {S : Matrix κ τ (𝓞 K)}
    (hR : RowCost K R h) (hS : RowCost K S k) : RowCost K (R * S) (h + k) := by
  intro v i
  calc
    _ ≤ ∑ t, ∑ j, v (R i j) * v (S j t) := by
      simp only [Matrix.mul_apply, map_sum, map_mul (algebraMap (𝓞 K) K), ← map_mul v]
      exact Finset.sum_le_sum fun _ _ => v.1.sum_le _ _
    _ ≤ ∑ j, v (R i j) * Real.exp k := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hS v j) (apply_nonneg _ _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hR v i) (Real.exp_pos _).le

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Composition
section
section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Transport (discrepancy discrepancy_apply discrepancy_mul discrepancy_blockDiagonal)
open OAI.NumberTheory.ABC.Decoder NumberField Matrix OAI.NumberTheory.Transcendence.MatrixApprox Filter

variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Leaks.reindex {p : ℕ} [Fact p.Prime] {V : Type} {P : Packet V p}
    {x y : ι → V} {M : Matrix ι ι (ZMod p)} {ℓ : ℝ} (t : Leaks P x y M ℓ)
    (e f : κ ≃ ι) :
    Leaks P (x ∘ e) (y ∘ f) (M.submatrix f e) ℓ := by
  have eq :
      discrepancy (P.F ∘ (x ∘ e)) (P.F ∘ (y ∘ f)) (M.submatrix f e) =
        (discrepancy (P.F ∘ x) (P.F ∘ y) M).submatrix
          (fun i => (f i.1, i.2)) (fun j => (e j.1, j.2)) := by
    ext
    rfl
  rw [Leaks, Fintype.card_congr e, eq]
  exact LowRank.submatrix t _ _

namespace Good

section

variable {P : Family d s} {x y z : ι → G d A}
  {R S : Matrix ι ι (𝓞 K)} {h h' ℓ ℓ' : ℝ}

theorem mk' [i : DecidableEq ι]
    (hd : R.det ≠ 0) (hr : RowCost K R h)
    (hl : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : A →+* W p s (ZMod p))
      (g : G d (W p s (ZMod p))),
      Leaks (P p) (fun i => g * Unitriangular.map φ (x i)) (fun i => g * Unitriangular.map φ (y i))
        (R.map (residue K φ)) ℓ) :
    Good K P x y R h ℓ := by
  refine ⟨?_, hr, hl⟩
  intro i'
  obtain rfl : i' = i := Subsingleton.elim _ _
  exact hd

theorem mono (t : Good K P x y R h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Good K P x y R h' ℓ' := by
  refine ⟨t.det_ne, t.row.mono hh, ?_⟩
  filter_upwards [t.leaks] with p hp
  intro _ φ g
  apply LowRank.mono (hp φ g)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem trans (t : Good K P x y R h ℓ) (u : Good K P y z S h' ℓ') :
    Good K P x z (S * R) (h + h') (ℓ + ℓ') := by
  constructor
  · intro _
    rw [det_mul]
    exact mul_ne_zero u.det_ne t.det_ne
  · rw [add_comm]; exact u.row.mul t.row
  filter_upwards [t.leaks, u.leaks] with p ht hu
  intro _ φ g
  unfold Leaks
  rw [Matrix.map_mul, discrepancy_mul _ ((P p).F ∘ (fun i => g * Unitriangular.map φ (y i))), add_mul, add_mul]
  exact (LowRank.mul_left (ht φ g) _).add (LowRank.mul_right (hu φ g) _)

theorem reindex (t : Good K P x y R h ℓ) (e f : κ ≃ ι) :
    Good K P (x ∘ e) (y ∘ f) (R.submatrix f e) h ℓ := by
  classical
  apply mk'
  · change (Matrix.reindex f.symm e.symm R).det ≠ 0
    rw [det_reindex]
    apply mul_ne_zero _ t.det_ne
    exact ((Units.isUnit _).map (Int.castRingHom _)).ne_zero
  · exact t.row.submatrix f e
  filter_upwards [t.leaks] with p ht
  intro _ φ g
  exact (ht φ g).reindex e f

theorem blockDiagonal [DecidableEq κ] {B : κ → Matrix ι ι (𝓞 K)}
    {x y : ι × κ → G d A}
    (t : ∀ k, Good K P (fun i => x (i, k)) (fun i => y (i, k)) (B k) h ℓ) :
    Good K P x y (blockDiagonal B) h ℓ := by
  classical
  apply mk'
  · rw [det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => (t k).det_ne
  · exact RowCost.blockDiagonal (fun k => (t k).row)
  filter_upwards [eventually_all.mpr fun k => (t k).leaks] with p ht
  intro _ φ g
  unfold Leaks
  rw [blockDiagonal_map _ _ (map_zero _), discrepancy_blockDiagonal]
  refine ((LowRank.blockDiagonal (fun k => ht k φ g)).submatrix _ _).mono ?_
  rw [Fintype.card_prod, Nat.cast_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem one [DecidableEq ι] (P : Family d s)
    (hxy : (Nat.card {i // x i ≠ y i} : ℝ) ≤ ℓ * Fintype.card ι) :
    Good K P x y 1 0 ℓ := by
  classical
  refine mk' (by rw [det_one]; exact one_ne_zero) RowCost.one ?_
  apply Eventually.of_forall
  intro p _ φ g
  unfold Leaks
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  refine (LowRank.of_cols (fun j => x j.1 ≠ y j.1) ?_).mono ?_
  · rintro ⟨i, v⟩ ⟨j, b⟩ h
    have hj : x j = y j := not_not.mp h
    by_cases hij : i = j
    · subst j
      simp only [discrepancy_apply, Function.comp_apply, hj, sub_self, mul_zero]
    · simp only [discrepancy_apply, one_apply_ne hij, zero_mul]
  · rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
          (p := fun i => x i ≠ y i)), Fintype.card_prod, Nat.cast_mul,
          ← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _)

end

theorem leftTranslate {P : Family d s} {x y : ι → G d A}
    {R : Matrix ι ι (𝓞 K)} {h ℓ : ℝ} (t : Good K P x y R h ℓ) (g : G d A) :
    Good K P (g * x ·) (g * y ·) R h ℓ := by
  refine ⟨t.det_ne, t.row, ?_⟩
  filter_upwards [t.leaks] with p ht
  intro _ φ a
  simpa only [mul_assoc, map_mul] using ht φ (a * Unitriangular.map φ g)

theorem eventually_leaks {P : Family d s} {x y : ι → G d A}
    {R : Matrix ι ι (𝓞 K)} {h ℓ : ℝ} (t : Good K P x y R h ℓ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : A →+* W p s (ZMod p)),
      Leaks (P p) (Unitriangular.map φ ∘ x) (Unitriangular.map φ ∘ y) (R.map (residue K φ)) ℓ := by
  filter_upwards [t.leaks] with p ht
  intro _ φ
  simpa only [one_mul, Function.comp_def] using ht φ 1

end Good

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.List
section
section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open OAI.NumberTheory.ABC.Transport (Match)
open OAI.NumberTheory.ABC.Decoder NumberField

variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ : Type} [Fintype ι] [Fintype κ] {x y z : ι → G d A} {h h' ℓ ℓ' : ℝ}

section

variable {P : Family d s}

namespace Trip

theorem mono (t : Trip K P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Trip K P x y h' ℓ' := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.mono hh hl⟩

theorem trans (t : Trip K P x y h ℓ) (u : Trip K P y z h' ℓ') :
    Trip K P x z (h + h') (ℓ + ℓ') := by
  obtain ⟨_, t⟩ := t
  obtain ⟨_, u⟩ := u
  exact ⟨_, t.trans u⟩

theorem reindex (t : Trip K P x y h ℓ) (e f : κ ≃ ι) :
    Trip K P (x ∘ e) (y ∘ f) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.reindex e f⟩

theorem of_match (P : Family d s) (hm : Match x y ℓ) :
    Trip K P x y 0 ℓ := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : Trip K P x (y ∘ e) 0 ℓ := ⟨_, Good.one P he⟩
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm

theorem batch {x y : ι × κ → G d A}
    (t : ∀ i, Trip K P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Trip K P x y h ℓ := by
  classical
  choose R ht using t
  have u : Trip K P (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    ⟨_, Good.blockDiagonal ht⟩
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)

end Trip

namespace Ride

theorem mono (t : Ride K P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Ride K P x y h' ℓ' :=
  ⟨t.forward.mono hh hl, t.backward.mono hh hl⟩

theorem symm (t : Ride K P x y h ℓ) : Ride K P y x h ℓ :=
  ⟨t.backward, t.forward⟩

theorem trans (t : Ride K P x y h ℓ) (u : Ride K P y z h' ℓ') :
    Ride K P x z (h + h') (ℓ + ℓ') := by
  refine ⟨t.forward.trans u.forward, ?_⟩
  rw [add_comm h, add_comm ℓ]
  exact u.backward.trans t.backward

theorem reindex₂ (t : Ride K P x y h ℓ) (e f : κ ≃ ι) :
    Ride K P (x ∘ e) (y ∘ f) h ℓ :=
  ⟨t.forward.reindex e f, t.backward.reindex f e⟩

theorem reindex (t : Ride K P x y h ℓ) (e : κ ≃ ι) :
    Ride K P (x ∘ e) (y ∘ e) h ℓ :=
  t.reindex₂ e e

theorem of_match (P : Family d s) (hm : Match x y ℓ) :
    Ride K P x y 0 ℓ :=
  ⟨Trip.of_match P hm, Trip.of_match P hm.symm⟩

theorem refl (P : Family d s) (x : ι → G d A) : Ride K P x x 0 0 := by
  apply of_match
  exact ⟨.refl _, by simp⟩

theorem batch {x y : ι × κ → G d A}
    (t : ∀ i, Ride K P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Ride K P x y h ℓ :=
  ⟨Trip.batch fun i => (t i).forward, Trip.batch fun i => (t i).backward⟩

end Ride

end

section Translation

variable {P : Family d s}

theorem Trip.leftTranslate (t : Trip K P x y h ℓ) (g : G d A) :
    Trip K P (g * x ·) (g * y ·) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.leftTranslate g⟩

theorem Ride.leftTranslate (t : Ride K P x y h ℓ) (g : G d A) :
    Ride K P (g * x ·) (g * y ·) h ℓ :=
  ⟨t.forward.leftTranslate g, t.backward.leftTranslate g⟩

end Translation

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end
