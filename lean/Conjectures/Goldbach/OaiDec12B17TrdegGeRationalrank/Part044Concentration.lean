import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part032Specialization
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part035Feasibility
import Mathlib.Topology.MetricSpace.Contracting
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part002ConcentrationSpec
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part013TateLocal
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part017MassConstruction
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part031ValuativePairs

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.AlgebraicHeightBounds
section

section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula

open OAI.NumberTheory.Transcendence.Schanuel
open MvPolynomial

open scoped MvPolynomialNorm

lemma alg_sized (m : ℕ) {x : ℂ} (hx : IsAlgebraic ℚ x) :
    ∃ H, ∀ a : Fin m → ℂ, PolynomialGap.SizedRoot a H x := by
  have := (IsFractionRing.isAlgebraic_iff' ℤ ℤ ℚ).mp inferInstance
  obtain ⟨P,hp,e⟩ := hx.restrictScalars ℤ
  let Q : MvPolynomial (Option (Fin m)) ℤ := Polynomial.aeval (X none) P
  have hq : Q ≠ 0 := fun h => hp (by
    apply_fun aeval (fun _ => (Polynomial.X : Polynomial ℤ)) at h
    unfold Q at h
    rw [← Polynomial.aeval_algHom_apply, aeval_X,
      Polynomial.aeval_X_left, map_zero] at h
    exact h)
  obtain ⟨H,bH⟩ := exists_nat_gt ‖Q‖
  refine ⟨max H Q.totalDegree, fun a => ⟨Q,le_max_right ..,fun j => ?_,hq,?_⟩⟩
  · exact (norm_coeff_le j Q).trans <| bH.le.trans <|
      (Nat.cast_le.mpr (le_max_left ..)).trans <|
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  · unfold Q
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
    exact e

lemma alg_height {x : ℂ} (hx : IsAlgebraic ℚ x) :
    ∃ C : ℝ, ∀ μ : Places.Law, μ.h x ≤ C := by
  obtain ⟨H,r⟩ := alg_sized 0 hx
  have h (μ : Places.Law) : Places.Supports μ Fin.elim0 0 :=
    fun hf hn => μ.nonneg hf fun v => hn v fun i => i.elim0
  exact ⟨_, fun μ =>
    Places.Box.height (h μ) le_rfl algebraicIndependent_empty_type (r _)⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.HenselTransport
section

/-!
# Hensel transport along a p-adic line segment

When an algebraically independent tuple moves a short distance, a common field
automorphism can transport algebraic coordinates over the tuple by a controlled
distance while preserving a marker. The bound uses the derivatives of equations
for the algebraic coordinates.

Hensel iteration in a Tate algebra lifts the coordinates along the joining line
segment. The endpoints are algebraically independent, so specializing at either
endpoint gives the same algebraic relations.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula

open Polynomial

namespace Transport

variable {ι : Type}

-- Build stronger divisibility for Newton correction
lemma correct {R : Type} [NormedCommRing R] [CompleteSpace R]
    (h : ∀ x : R, ‖x‖ ≤ 1)
    (q : R[X]) (x e : R) (he : ‖e‖ < 1)
    (hd : e * ((derivative q).eval x)^2 ∣ q.eval x) :
    ∃ y, q.eval y = 0 ∧ e ∣ y - x := by
  obtain ⟨b,hb⟩ := hd
  rw [mul_right_comm] at hb
  have small : ‖e*b‖ < 1 := (norm_mul_le ..).trans_lt <|
    (mul_le_of_le_one_right (norm_nonneg _) (h b)).trans_lt he
  have fixed (g : R[X]) : ∃ t, t = -1 + (e*b) * g.eval t := by
    let F t := -1 + (e*b) * g.eval t
    have c : ContractingWith ‖e*b‖₊ F := by
      refine ⟨small, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
      obtain ⟨z,hz⟩ := g.sub_dvd_eval_sub u v
      unfold F
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, hz]
      exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left
        ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (h z))) (norm_nonneg _))
    obtain ⟨t,ht,_⟩ := c.exists_fixedPoint 0 (edist_ne_top _ _)
    exact ⟨t,ht.symm⟩
  obtain ⟨y,hy,hy'⟩ := PeriodRelations.FinitePlaces.PolynomialModel.contracts.correct q x _ hb fixed
  exact ⟨y,hy,dvd_trans (dvd_mul_right ..) hy'⟩

-- Ring-hom polynomial specialization
def poly {R : Type} [CommRing R] (A : ι → R) : MvPolynomial ι ℤ →+* R :=
  (MvPolynomial.aeval A).toRingHom

lemma comp_poly {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {A : ι → R} {B : ι → S} (h : ∀ i, f (A i) = B i) :
    f.comp (poly A) = poly B := by
  ext <;> simp [poly,h]

/-- Given a root, perturb base coordinates by multiples of d²e,
d the initial derivative and e a small element. The derivative
at the old root, after base perturbation, thus agrees with d up to a unit
factor. Newton gives a corresponding new root congruent modulo e. -/
lemma deform {R : Type} [NormedCommRing R] [CompleteSpace R]
    (h : ∀ x : R, ‖x‖ ≤ 1)
    (q : Polynomial (MvPolynomial ι ℤ)) (A B : ι → R) (x e : R) (he : ‖e‖ < 1)
    (hx : (q.map (poly A)).eval x = 0)
    (hd : ∀ i, e * (((derivative q).map (poly A)).eval x)^2 ∣ B i - A i) :
    ∃ y, (q.map (poly B)).eval y = 0 ∧ e ∣ y - x := by
  let d := ((derivative q).map (poly A)).eval x
  let c := e * d^2
  have heval (g : Polynomial (MvPolynomial ι ℤ)) :
      c ∣ (g.map (poly B)).eval x - (g.map (poly A)).eval x := by
    let f := Ideal.Quotient.mk (Ideal.span {c})
    have iff (u v) : f u = f v ↔ c ∣ u - v :=
      Ideal.Quotient.eq.trans Ideal.mem_span_singleton
    rw [← iff, ← eval_map_apply, ← eval_map_apply, map_map, map_map,
      comp_poly f (show ∀ i, f (B i) = f (A i) from fun i => (iff ..).mpr (hd i)),
      comp_poly f (A := A) (fun _ => rfl)]
  obtain ⟨z,hz⟩ := heval (derivative q)
  have hu : IsUnit (1 + e * (d*z)) := by
    rw [← sub_neg_eq_add]
    apply isUnit_one_sub_of_norm_lt_one
    rw [norm_neg]
    exact (norm_mul_le ..).trans_lt <|
      (mul_le_of_le_one_right (norm_nonneg _) (h _)).trans_lt he
  have hd' : (derivative (q.map (poly B))).eval x ∣ d := by
    rw [derivative_map, show ((derivative q).map (poly B)).eval x = d * (1 + e * (d*z)) from by
      rw [sub_eq_iff_eq_add.mp hz]; change e * d^2 * z + d = _; ring]
    simpa using mul_dvd_mul_left d (hu.dvd (a := 1))
  apply correct h _ x e he
  refine dvd_trans (mul_dvd_mul_left e (pow_dvd_pow_of_dvd hd' _)) ?_
  simpa only [hx, sub_zero] using heval q

open PowerSeries (Tate)
open PowerSeries.Tate

variable {p : ℕ} [Fact p.Prime]

lemma step_size [Finite ι] (u : ι → (ℂ_[p])) {r : ℝ} (hr : 0 < r)
    (h : ∀ i, ‖u i‖ ≤ r) : ∃ δ : (ℂ_[p]), 0 < ‖δ‖ ∧ ‖δ‖ ≤ r ∧ ∀ i, ‖u i‖ ≤ ‖δ‖ := by
  obtain ⟨v,hv,hv'⟩ := NormedField.exists_norm_lt (ℂ_[p]) hr
  let f : Option ι → (ℂ_[p]) := fun i => i.elim v u
  let := Fintype.ofFinite ι
  obtain ⟨i,_,m⟩ := Finset.univ.exists_max_image (fun i => ‖f i‖) Finset.univ_nonempty
  refine ⟨_,hv.trans_le (m none (Finset.mem_univ _)), ?_, fun a => m (some a) (Finset.mem_univ _)⟩
  cases i with
  | none => exact hv'.le
  | some a => exact h a

abbrev left : (Tate (ℂ_[p]) 1) →ₐ[(ℂ_[p])] (ℂ_[p]) := Tate.eval (x := 0) (by simp)
abbrev right : (Tate (ℂ_[p]) 1) →ₐ[(ℂ_[p])] (ℂ_[p]) := Tate.eval (x := 1) (by simp)

def segment (a b : (ℂ_[p])) : (Tate (ℂ_[p]) 1) := (algebraMap (ℂ_[p]) (Tate (ℂ_[p]) 1)) a + (algebraMap (ℂ_[p]) (Tate (ℂ_[p]) 1)) (b-a) * var

/-- Apply to the straight line from a to b. Realize the needed
divisibility with e = δ times the variable, δ chosen of appropriate
size. Thus the resulting root path starts at our given root, and
has controlled endpoint. -/
lemma bridge [Finite ι]
    {a b : ι → (ℂ_[p])} (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, dist (b i) (a i) < 1)
    {x : (ℂ_[p])} (hx : ‖x‖ ≤ 1) (q : Polynomial (MvPolynomial ι ℤ))
    (root : (q.map (poly a)).eval x = 0)
    {η r : ℝ} (hη : 0 < η) (hd : η ≤ ‖(derivative (q.map (poly a))).eval x‖)
    (hr : 0 < r) (hr' : r < 1) (near : ∀ i, dist (b i) (a i) ≤ r * η^2) :
    ∃ Y : (Tate (ℂ_[p]) 1), (q.map (poly (fun i => segment (a i) (b i)))).eval Y = 0 ∧
      left Y = x ∧ dist (right Y) x ≤ r := by
  rw [derivative_map] at hd
  let d := ((derivative q).map (poly a)).eval x
  have pos : 0 < ‖d‖ := hη.trans_le hd
  obtain ⟨δ,posδ,sz,bnd⟩ := step_size (fun i => (b i - a i) / d^2) hr (fun i => by
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos pos _), ← dist_eq_norm]
    exact (near i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hη.le hd _) hr.le))
  let A i : (localRing (ℂ_[p])) := ⟨_, const_mem (ha i)⟩
  let B i : (localRing (ℂ_[p])) := ⟨segment (a i) (b i), mem_localRing (ha i)
    (by simpa [segment, dist_eq_norm, -map_sub] using hb i)⟩
  have he : ‖(algebraMap (ℂ_[p]) (Tate (ℂ_[p]) 1)) δ * var‖ < 1 := by simpa using sz.trans_lt hr'
  let e : (localRing (ℂ_[p])) := ⟨_, small_mem he⟩
  let y : (localRing (ℂ_[p])) := ⟨_, const_mem hx⟩
  let f := (localRing (ℂ_[p])).subtype
  have map (g : Polynomial (MvPolynomial ι ℤ)) :
      f ((g.map (poly A)).eval y) = (algebraMap (ℂ_[p]) (Tate (ℂ_[p]) 1)) ((g.map (poly a)).eval x) := by
    rw [← eval_map_apply, ← eval_map_apply, map_map, map_map,
      comp_poly f (A := A) (B := (algebraMap (ℂ_[p]) (Tate (ℂ_[p]) 1)) ∘ a) (fun _ => rfl),
      comp_poly (algebraMap (ℂ_[p]) (Tate (ℂ_[p]) 1)) (A := a) (B := (algebraMap (ℂ_[p]) (Tate (ℂ_[p]) 1)) ∘ a) (fun _ => rfl)]
    rfl
  have inj : Function.Injective f := Subtype.val_injective
  obtain ⟨z,hz,u,hu⟩ := deform local_bound q A B y e he
    (inj <| by rw [map, root, map_zero, map_zero]) (fun i => by
      let t := (b i - a i) / d^2 / δ
      have ht : ‖t‖ ≤ 1 := by
        unfold t; rw [norm_div, div_le_one posδ]; exact bnd i
      refine ⟨⟨_,const_mem ht⟩, inj ?_⟩
      rw [map_sub, map_mul, map_mul, map_pow, map]
      change segment .. - (algebraMap (ℂ_[p]) (Tate (ℂ_[p]) 1)) (a i) = (algebraMap (ℂ_[p]) (Tate (ℂ_[p]) 1)) δ * var * ((algebraMap (ℂ_[p]) (Tate (ℂ_[p]) 1)) d)^2 * (algebraMap (ℂ_[p]) (Tate (ℂ_[p]) 1)) t
      have fact : b i - a i = δ * d^2 * t := by
        unfold t; field_simp [norm_pos_iff.mp posδ, norm_pos_iff.mp pos]
      rw [segment, fact, map_mul, map_mul, map_pow]; ring)
  apply_fun f at hu
  rw [map_sub, map_mul] at hu
  change f z - (algebraMap (ℂ_[p]) (Tate (ℂ_[p]) 1)) x = (algebraMap (ℂ_[p]) (Tate (ℂ_[p]) 1)) δ * var * f u at hu
  refine ⟨f z, ?_, ?_, ?_⟩
  · apply_fun f at hz
    rwa [← eval_map_apply, map_map,
      comp_poly f (A := B) (B := fun i => segment (a i) (b i)) (fun _ => rfl),
      map_zero] at hz
  · apply_fun left at hu
    simpa [left, sub_eq_zero] using hu
  · rw [dist_eq_norm]
    have hx' : right ((algebraMap (ℂ_[p]) (Tate (ℂ_[p]) 1)) x) = x := by simp
    rw [← hx', ← map_sub, hu]
    refine (norm_eval_le ..).trans ?_
    rw [norm_mul, norm_mul, norm_var, mul_one, norm_algebraMap']
    exact (mul_le_of_le_one_right (norm_nonneg _) (local_bound u)).trans sz

/-! ## Conjugacy of endpoints -/

variable {κ : Type}

/-- Two specializations from a domain that are independent on a
tuple are conjugate on that tuple, a finite collection of other
functions algebraic over that tuple, and a constant marker. -/
lemma endpoints [Finite ι] [Finite κ]
    {D : Type} [CommRing D] [IsDomain D] [Algebra ℚ D]
    (A : ι → D) (Y : κ → D) (t : D) (ht : IsAlgebraic ℚ t)
    (hy : ∀ i, ∃ q : Polynomial (MvPolynomial ι ℤ), q ≠ 0 ∧
      (q.map (poly A)).eval (Y i) = 0)
    (e : PadicAlgEquiv p) (l r : D →+* (ℂ_[p]))
    (al : AlgebraicIndependent ℚ (l ∘ A))
    (ar : AlgebraicIndependent ℚ (r ∘ A)) :
    ∃ g : (ℂ_[p]) ≃ₐ[ℚ] (ℂ_[p]), (∀ i, g (l (A i)) = r (A i)) ∧
      (∀ i, g (l (Y i)) = r (Y i)) ∧ g (l t) = r t := by
  let := (poly A).toAlgebra
  let B := MvPolynomial ι ℤ
  have up (x : D) (h : IsAlgebraic ℚ x) : IsAlgebraic B x := by
    have := (IsFractionRing.isAlgebraic_iff' ℤ ℤ ℚ).mp inferInstance
    exact (h.restrictScalars ℤ).extendScalars (Int.cast_injective (α := B))

  let S := insert t (Set.range A ∪ Set.range Y)
  have sf : S.Finite := ((Set.finite_range _).union (Set.finite_range _)).insert _
  let F := Algebra.adjoin ℚ S
  have : Algebra.FiniteType ℚ F :=
    F.fg_iff_finiteType.mp ⟨sf.toFinset, by rw [sf.coe_toFinset]⟩
  have alg (x : D) (hx : x ∈ F) : IsAlgebraic B x := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with h|⟨i,rfl⟩|⟨i,rfl⟩
      · exact h.symm ▸ up t ht
      · rw [← show algebraMap B D (MvPolynomial.X i) = A i from MvPolynomial.aeval_X ..]
        exact isAlgebraic_algebraMap _
      · obtain ⟨q,n,h⟩ := hy i
        exact ⟨q,n,(eval_map_algebraMap ..).symm.trans h⟩
    | algebraMap => exact up _ (isAlgebraic_algebraMap _)
    | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
    | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂

  let f (f : D →+* (ℂ_[p])) := e.symm.toAlgHom.comp (f.toRatAlgHom.comp F.val)
  have inj (u : D →+* (ℂ_[p])) (au : AlgebraicIndependent ℚ (u ∘ A)) :
      Function.Injective (f u) := by
    have bu : Function.Injective (poly (u ∘ A)) := by
      -- ℤ action diamond
      unfold poly
      rw [Subsingleton.elim (Ring.toIntAlgebra (ℂ_[p])) (inferInstance : Algebra ℤ (ℂ_[p]))]
      exact au.restrictScalars (Int.cast_injective (α := ℚ))
    refine (injective_iff_map_eq_zero _).mpr fun x hx => Subtype.ext ?_
    by_contra n
    have zero : u x.val = 0 := e.symm.injective (hx.trans (map_zero _).symm)
    obtain ⟨q,ne,d⟩ := (alg x x.property).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero n)
    have dv : u x ∣ (u.comp (poly A)) q := map_dvd u d
    rw [zero, zero_dvd_iff, comp_poly u (B := u ∘ A) (fun _ => rfl)] at dv
    exact ne (bu (dv.trans (map_zero _).symm))
  obtain ⟨g,hg⟩ := Groups.conjugate_embeddings (inj l al) (inj r ar)
  let g' := e.symm.trans (g.trans e)
  have good (x : D) (hx : x ∈ S) : g' (l x) = r x :=
    (congrArg e (hg ⟨x, Algebra.subset_adjoin hx⟩)).trans (e.apply_symm_apply _)
  exact ⟨g',
    fun i => good _ (Or.inr (Or.inl ⟨i,rfl⟩)),
    fun i => good _ (Or.inr (Or.inr ⟨i,rfl⟩)),
    good _ (Or.inl rfl)⟩

end Transport

open Transport
open PowerSeries (Tate)

variable {p : ℕ} [Fact p.Prime]

/-- Controlled transport along a near move. -/
lemma transport {ι κ : Type} [Finite ι] [Finite κ]
    (e : PadicAlgEquiv p)
    {a b : ι → (ℂ_[p])} (aa : AlgebraicIndependent ℚ a) (ab : AlgebraicIndependent ℚ b)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, dist (b i) (a i) < 1)
    {η r : ℝ} (hη : 0 < η) (hr : 0 < r) (hr' : r < 1)
    (near : ∀ i, dist (b i) (a i) ≤ r * η^2)
    {x : κ → (ℂ_[p])} (hx : ∀ i, ‖x i‖ ≤ 1)
    (root : ∀ i, ∃ q : Polynomial (MvPolynomial ι ℤ),
      let Q := q.map (MvPolynomial.aeval a).toRingHom
      Q.eval (x i) = 0 ∧ η ≤ ‖(derivative Q).eval (x i)‖)
    (t : (ℂ_[p])) (ht : IsAlgebraic ℚ t) :
    ∃ g : (ℂ_[p]) ≃ₐ[ℚ] (ℂ_[p]), g t = t ∧ (∀ i, g (a i) = b i) ∧
      ∀ i, dist (g (x i)) (x i) ≤ r := by
  have eq : poly a = (MvPolynomial.aeval a).toRingHom := by
    ext <;> simp [poly]
  rw [←eq] at root
  choose q z d using root
  choose Y hy yl yr using fun i =>
    bridge ha hb (hx i) (q i) (z i) hη (d i) hr hr' near
  let A i := Transport.segment (a i) (b i)
  have la : left.toRingHom ∘ A = a := by funext i; simp [A, Transport.segment, left]
  have ra : right.toRingHom ∘ A = b := by funext i; simp [A, Transport.segment, right]
  have n i : q i ≠ 0 := fun h => hη.not_ge (by simpa [h] using d i)
  let j := algebraMap (ℂ_[p]) (Tate (ℂ_[p]) 1)
  let := (j.comp (algebraMap ℚ (ℂ_[p]))).toAlgebra
  obtain ⟨g,gA,gY,gt⟩ := endpoints A Y (j t) (ht.algHom j.toRatAlgHom)
    (fun i => ⟨q i,n i,hy i⟩) e left.toRingHom right.toRingHom
    (by rwa [la]) (by rwa [ra])
  refine ⟨g, by simpa [j] using gt, fun i => ?_, fun i => ?_⟩
  · rw [← la, ← ra]
    exact gA i
  · have h : g (x i) = right (Y i) := by rw [← yl]; exact gY i
    rw [h]; exact yr i

end OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.Concentration
section

/-!
# Concentration under a split product formula

Counting joint orbits gives a finite family of automorphisms realizing all
relevant conjugates over the base. Hensel transport moves the tuple along a small
perturbation of the base. Together they give a lower bound on the mass of events
that can hold at every nearby base point.

The orbit count reuses the representative construction from
`OAI.NumberTheory.Transcendence.Schanuel.Places.Mass`.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula

open Approximation Metric Filter
open OAI.NumberTheory.Transcendence.Schanuel
open PolynomialGap (SizedRoot)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} [Fintype ι]

lemma payout {x : Fin m → ℂ_[p]} (hx : ∀ i, ‖x i‖ ≤ 1)
    (ha : AlgebraicIndependent ℚ x) (e : PadicAlgEquiv p)
    {r R θ : ℝ} (hr : r ≤ 1) (hR : 1 ≤ R) (hf : 0 ≤ θ) (ht : Test x r R θ)
    {good : Law p → Prop} (hg : Adjustable good)
    {H D : ℕ} {z : ι → ℂ}
    (hz : ∀ i, ∃ k : ℕ, 0 < k ∧ k ≤ D ∧ SizedRoot (e.symm ∘ x) H (z i ^ k)) :
    ∃ ν : Law p, good ν ∧
      (∀ H y, SizedRoot (e.symm ∘ x) H y →
        ν.h y ≤ 1 + (m + 1 + (R + 1)) * H) ∧
      ∀ T : Set (PadicAlgEquiv p),
        (∀ σ τ : PadicAlgEquiv p, (∀ i, σ (z i) = τ (z i)) → σ ∈ T → τ ∈ T) →
        (∀ s ∈ ball x r, AlgebraicIndependent ℚ s →
          ∃ τ ∈ T, ∀ i, τ (e.symm (x i)) = s i) →
        ∀ β : ℝ, 0 ≤ β → β * ((H : ℝ) * D) ^ Fintype.card ι ≤ θ → β ≤ ν.mass T := by
  have ai : AlgebraicIndependent ℚ (e.symm ∘ x) :=
    ha.map' (f := e.symm.toAlgHom) e.symm.injective
  obtain ⟨J,_,_,g,b,hg',rep⟩ := Places.representatives ai hz
  obtain ⟨μ,supp,mass⟩ := spread hx ha e hr hR hf ht g hg'
  obtain ⟨ν,hν,eq,pres⟩ := hg μ
  refine ⟨ν,hν,fun h y hy => ?_,fun T cyl lift β hn hb => ?_⟩
  · rw [eq]
    exact Places.Box.height supp (by linarith only [hR]) ai hy
  rw [pres _ _ (Set.finite_range z) (fun _ _ e =>
    cyl _ _ (fun i => e _ (Set.mem_range_self i)))]
  refine le_trans ?_ (mass T ?_)
  · apply (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast b) hn).trans hb
  intro σ hσ
  obtain ⟨τ,inT,hτ⟩ := lift _ hσ (ai.map' (f := σ.toAlgHom) σ.injective)
  obtain ⟨j,hj⟩ := rep (τ.trans σ.symm) (fun i => by simp [hτ])
  exact ⟨j,cyl _ _ (fun i => by simp [hj]) inT⟩

open Polynomial

def Root (a : Fin m → ℂ_[p]) (η : ℝ) (y : ℂ_[p]) : Prop :=
  ∃ q : Polynomial (MvPolynomial (Fin m) ℤ),
    let Q := q.map (MvPolynomial.aeval a).toRingHom
    Q.eval y = 0 ∧ η ≤ ‖(derivative Q).eval y‖

lemma powered {a : Fin m → ℂ_[p]} {η : ℝ} {y : ℂ_[p]} {M : ℕ}
    (cp : M.Coprime p) (n : ‖y‖ = 1) (h : Root a η (y^M)) : Root a η y := by
  obtain ⟨q,z,d⟩ := h
  refine ⟨q.comp (X^M),?_⟩
  dsimp only
  rw [map_comp, Polynomial.map_pow, map_X, derivative_comp, derivative_X_pow]
  have mn : ‖(M : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr cp.symm
  rw [eval_comp, eval_mul, eval_mul, eval_comp, eval_pow, eval_pow, eval_X]
  exact ⟨z, by simpa [mn,n] using d⟩

variable {κ : Type} [Fintype κ]

-- Conjugate over the base and transport along the perturbation.
lemma shift {a : Fin m → ℂ_[p]} (ha : ∀ i, ‖a i‖ ≤ 1)
    (ai : AlgebraicIndependent ℚ a) (e : PadicAlgEquiv p) {tc : ℂ} (ht : IsAlgebraic ℚ tc)
    {η d δ : ℝ} (pos : 0 < η) (d0 : 0 < d) (d1 : d < 1)
    (small : δ ≤ d * η^2) (small' : δ ≤ d)
    {x w : ι → ℂ_[p]} (hw : ∀ i, ‖w i‖ ≤ 1) (near : dist w x ≤ δ)
    (roots : ∀ i, Root a η (w i))
    {sel : κ → ι} {M : ℕ} (cp : M.Coprime p)
    {r : κ → ℂ_[p]} (pow : ∀ j, r j ^ M = w (sel j)) (rn : ∀ j, ‖r j - 1‖ < 1)
    {ζ : ℂ_[p]} (nz : ζ ≠ 0)
    (α : κ → ℕ) (g : ℂ_[p] ≃ₐ[ℚ] ℂ_[p]) (gt : g (e tc) = e tc)
    (ga : ∀ i, g (a i) = a i) (gw : ∀ i, g (w i) = w i) (gr : ∀ j, g (r j) = r j * g ζ ^ α j)
    (s) (hs : s ∈ ball a δ) (asi : AlgebraicIndependent ℚ s) :
    ∃ τ : PadicAlgEquiv p, (τ tc = e tc ∧
      (∀ i, dist (τ (e.symm (w i))) (x i) ≤ d) ∧
      ∀ j, ‖τ (e.symm (r j)) / τ (e.symm ζ) ^ α j - 1‖ < 1) ∧
      ∀ i, τ (e.symm (a i)) = s i := by
  have one j : ‖r j‖ = 1 :=
    calc
      _ = ‖(-1 : ℂ_[p])‖ :=
        IsUltrametricDist.norm_eq_of_add_norm_lt_max
          (lt_of_lt_of_le (by simpa [←sub_eq_add_neg] using rn j) (le_max_right ..))
      _ = 1 := by simp
  have u : ∀ i, Root a η (Sum.elim w r i)
    | .inl i => roots i
    | .inr j => powered (y := r j) cp (one j) (by rw [pow]; exact roots _)
  have close i : dist (s i) (a i) < δ := (dist_le_pi_dist ..).trans_lt hs
  obtain ⟨f,ft,fa,fr⟩ := transport e ai asi ha
    (fun i => ((close i).trans_le small').trans d1) pos d0 d1
    (fun i => (close i).le.trans small)
    (x := Sum.elim w r)
    (fun | .inl i => hw i | .inr j => (one j).le) u (e tc) (ht.algHom e.toAlgHom)
  refine ⟨(e.trans g).trans f, ⟨by simp [gt, ft],fun i => ?_,fun j => ?_⟩,
    fun i => by simp [ga, fa]⟩
  · simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, gw]
    exact (IsUltrametricDist.dist_triangle_max _ (w i) _).trans <|
      max_le (fr (.inl i)) ((dist_le_pi_dist ..).trans (near.trans small'))
  · simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
    have v : f (g ζ) ≠ 0 := by simpa
    rw [gr, map_mul, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ v), ← dist_eq_norm]
    exact (IsUltrametricDist.dist_triangle_max _ (r j) _).trans_lt <|
      max_lt ((fr (.inr j)).trans_lt d1) (by rw [dist_eq_norm]; exact rn j)

open Real

lemma separation {K ξ : ℝ} (hK : 1 ≤ K) (hx : 0 < ξ) (big : 3 ≤ K ^ (2*ξ)) :
    exp (-(K ^ (1+4*ξ))) ≤ exp (-(K ^ (1+2*ξ))) * exp (-(K ^ (1-ξ)))^2 ∧
    exp (-(K ^ (1+4*ξ))) ≤ exp (-(K ^ (1+2*ξ))) := by
  constructor
  · have pos := zero_lt_one.trans_le hK
    have s := mul_le_mul_of_nonneg_right big (rpow_nonneg pos.le (1+2*ξ))
    rw [← rpow_add pos, show 2*ξ+(1+2*ξ) = 1+4*ξ by ring] at s
    rw [sq, ← exp_add, ← exp_add, exp_le_exp]
    linarith only [s, rpow_le_rpow_of_exponent_le hK (by linarith : 1-ξ ≤ 1+2*ξ)]
  · rw [exp_le_exp, neg_le_neg_iff]
    exact rpow_le_rpow_of_exponent_le hK (by linarith)

lemma cost {K ξ : ℝ} (hK : 0 < K) {N H D : ℕ} (hp : 0 < (N : ℝ))
    (h : (H : ℝ) ≤ K ^ (ξ/(4*N)))
    (d : (D : ℝ) ≤ K ^ (ξ/(4*N))) :
    K ^ (ξ/2-1) * ((H:ℝ)*D)^N ≤ K ^ (ξ-1) := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul h d (by positivity) (by positivity)) _) (by positivity)).trans_eq ?_
  rw [← rpow_add hK, ← rpow_mul_natCast hK.le, ← rpow_add hK]
  congr 1
  field_simp
  ring

theorem PacketConcentration.holds : PacketConcentration := by
  constructor
  intro p hp good hg ι _ x hx m idx S e tc ht κ _
  obtain ⟨T,c⟩ := alg_sized m ht
  obtain ⟨U,b⟩ := alg_sized m (x := 1) isAlgebraic_one
  let N := Fintype.card (Option (Option (ι ⊕ κ)))
  have np : 0 < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let ε := S.ξ / (4*N)
  have pos := S.hξ.1
  have pe : 0 < ε := div_pos pos (mul_pos (by norm_num) np)
  have high (u : ℝ) (hu : 0 < u) (y : ℝ) : ∀ᶠ n in atTop, y ≤ (S.k n : ℝ)^u :=
    ((tendsto_rpow_atTop hu).comp (tendsto_natCast_atTop_atTop.comp S.scales)).eventually
      (eventually_ge_atTop _)
  filter_upwards [high (2*S.ξ) (by positivity) 3, S.subpower ε pe,
    high ε pe ((max T U : ℕ) : ℝ)] with n big low low' sel M cp cm r pow rn ζ zm
  let K : ℝ := S.k n
  let H := max (S.H n) (max T U)
  have lowH : (H : ℝ) ≤ K ^ ε := by
    unfold H; rw [Nat.cast_max]; exact max_le low low'
  have lowM : (M : ℝ) ≤ K ^ ε := by
    have val : (N : ℝ) = Fintype.card ι + Fintype.card κ + 2 := by simp [N]; ring
    unfold ε; rw [val]; exact cm
  have hK : 1 ≤ K := by
    unfold K
    exact_mod_cast (Nat.le_trans (by decide) (S.k_large n) : 1 ≤ _)
  have kp := zero_lt_one.trans_le hK
  have mp : 0 < M := Nat.pos_of_ne_zero (by
    rintro rfl; exact (Fact.out : p.Prime).ne_one (by simpa using cp))
  have nz : ζ ≠ 0 := by rintro rfl; simp [mp.ne'] at zm
  have d1 : exp (-(K ^ (1+2*S.ξ))) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  obtain ⟨small,small'⟩ := separation hK pos big
  let a := x ∘ idx
  have ha (i) : ‖a i‖ ≤ 1 := hx _
  have sw i := (S.sheet n).sizedRoot e.symm i
  -- Tuple for orbit count and cylinder effectiveness.
  let z : Option (Option (ι ⊕ κ)) → ℂ :=
    fun i => i.elim tc fun i => i.elim (e.symm ζ)
      (Sum.elim (e.symm ∘ S.w n) (e.symm ∘ r))
  have hz : ∀ i, ∃ k : ℕ, 0 < k ∧ k ≤ M ∧ SizedRoot (e.symm ∘ a) H (z i ^ k) := by
    rintro (_|(_|(i|j)))
    · refine ⟨1, Nat.one_pos, mp, ?_⟩
      rw [pow_one]
      exact (c _).mono ((le_max_left ..).trans (le_max_right ..))
    · refine ⟨M, mp, le_rfl, ?_⟩
      change SizedRoot _ _ (e.symm ζ ^ M)
      rw [← map_pow, zm, map_one]
      exact (b _).mono ((le_max_right ..).trans (le_max_right ..))
    · refine ⟨1, Nat.one_pos, mp, ?_⟩
      rw [pow_one]
      exact (sw i).mono (le_max_left ..)
    · refine ⟨M, mp, le_rfl, ?_⟩
      change SizedRoot _ _ (e.symm (r j)^M)
      rw [← map_pow, pow]
      exact (sw _).mono (le_max_left ..)
  obtain ⟨ν,goodν,height,mass⟩ := payout ha S.indep e (small'.trans d1.le)
    S.hR (rpow_nonneg kp.le _) (S.sheet n).test hg hz
  refine ⟨ν,goodν,fun i => height _ _ (sw i), ?_⟩
  rintro α ⟨g,gt,gw,gr⟩
  -- It remains that this event is a cylinder for z and has lifts.
  refine mass _ ?_ ?_ _ (rpow_nonneg kp.le _) (cost kp np lowH lowM)
  · rintro σ τ eq ⟨t,w,u⟩
    refine ⟨(eq none).symm.trans t, fun i => ?_, fun j => ?_⟩
    · have ew : σ (e.symm (S.w n i)) = _ := eq (some (some (.inl i)))
      exact ew ▸ w i
    · have er : σ (e.symm (r j)) = τ (e.symm (r j)) := eq (some (some (.inr j)))
      have ez : σ (e.symm ζ) = τ (e.symm ζ) := eq (some none)
      rw [←er, ←ez]
      exact u j
  · have ga i : g (a i) = a i := by
      rw [← show S.w n (idx i) = a i from congrFun (S.sheet n).base i]
      exact gw _
    have hw i : ‖S.w n i‖ ≤ 1 := unit_near (hx i)
      ((dist_le_pi_dist ..).trans <| (S.sheet n).close.trans <| small'.trans d1.le)
    refine shift ha S.indep e ht (exp_pos _) (exp_pos _) d1 small small' hw
      (S.sheet n).close ?_ cp pow rn nz α g gt ga gw gr
    intro i
    obtain ⟨P,_,_,_,root,d⟩ := (S.sheet n).root i
    rw [Arith.Elim.atTuple_eq_map] at root d
    exact ⟨_,root,d⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula

end
