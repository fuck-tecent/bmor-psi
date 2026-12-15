import Conjectures.Goldbach.Anon16Fermat7p11.Part13HeightChars
import Conjectures.Goldbach.Anon16Fermat7p11.Part7QReduced

noncomputable section
namespace F711.HeightData
open Polynomial Descent D0 Height
open scoped nonZeroDivisors

/-- Reduced, unramified Mumford data. -/
structure Pair (p : K[X]) where
  u : K[X]
  v : K[X]
  monic : u.Monic
  small : u.natDegree ≤ 5
  rem : v.degree < u.degree
  cop : IsCoprime p u
  div : u ∣ p - v^2

namespace Pair
variable {p : K[X]} (a : Pair p)

def ideal := pairIdeal p a.u a.v
def point := cls a.ideal
def bar : Pair p := ⟨a.u,-a.v,a.monic,a.small,by simpa using a.rem,a.cop,by simpa using a.div⟩

theorem nz : a.ideal ≠ 0 := pair_ne _ _ _

theorem bar_ideal : a.bar.ideal = conjIdeal a.ideal := by
  have hx : starRingAut (base p a.u) = base p a.u := by
    change star (⟨a.u,0⟩ : Coord p) = _
    rw [QuadraticAlgebra.star_mk,zero_mul,add_zero,neg_zero]
    rfl
  have hy : starRingAut (sectionY p a.v) = -sectionY p (-a.v) := by
    change star (⟨-a.v,1⟩ : Coord p) = _
    rw [QuadraticAlgebra.star_mk]
    simp [sectionY]
  rw [conj_map]
  unfold ideal pairIdeal embed
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,hx,hy,
    Ideal.span_insert,Ideal.span_insert (base p a.u),Ideal.span_singleton_neg]
  rfl

theorem product : a.ideal * a.bar.ideal = Ideal.span {base p a.u} := by
  rw [bar_ideal]
  exact pair_product a.cop a.div

theorem bar_point : a.bar.point = -a.point := by
  rw [eq_neg_iff_add_eq_zero,add_comm,point,point,← cls_mul a.nz a.bar.nz,a.product,cls_principal]

theorem exists_pair (hp : Irreducible p) (hd : p.natDegree = 11) (P : Jac p) :
    ∃ a : Pair p, a.point = P := by
  obtain ⟨u,v,hm,hs,hr,hc,hv,hP⟩ := D0.reduced_pair hp hd P
  let a : Pair p := ⟨u,v,hm,hs,hr,hc,hv⟩
  rcases hP with h|h
  · exact ⟨a,h.symm⟩
  exact ⟨a.bar,a.bar_point.trans h.symm⟩

def rep (hp : Irreducible p) (hd : p.natDegree = 11) (P : Jac p) : Pair p :=
  (exists_pair hp hd P).choose

theorem rep_point (hp : Irreducible p) (hd : p.natDegree = 11) (P : Jac p) :
    (rep hp hd P).point = P := (exists_pair hp hd P).choose_spec

theorem supported : Supports a.point a.u :=
  ⟨a.monic,a.small,a.ideal,⟨a.bar.ideal,a.product.symm⟩,Or.inl rfl⟩

/-- Remainders of the monomials of pole order at most twenty. -/
def row : Fin 11 ⊕ Fin 5 → K[X]
  | .inl i => X ^ (i : ℕ) %ₘ a.u
  | .inr j => (a.v * X ^ (j : ℕ)) %ₘ a.u

abbrev MinorIndex := Fin a.u.natDegree → Fin 11 ⊕ Fin 5

def minor (s : a.MinorIndex) : K :=
  Matrix.det (Matrix.of fun i j : Fin a.u.natDegree => (a.row (s i)).coeff j)

/-- Include the pure coefficient powers to make the lower bound immediate. -/
def tuple : Fin 7 ⊕ a.MinorIndex → K :=
  Sum.elim (coeffs a.u ^ (11 - a.u.natDegree)) a.minor

def weight : ℝ :=
  2 * logHeight a.tuple - (16 - (a.u.natDegree : ℝ)) * logHeight (coeffs a.u)

theorem weight_lower : logHeight (coeffs a.u) ≤ a.weight := by
  have hl : logHeight (coeffs a.u ^ (11 - a.u.natDegree)) ≤ logHeight a.tuple :=
    logHeight_comp_le Sum.inl a.tuple
  rw [logHeight_pow,Nat.cast_sub (by have := a.small; omega),Nat.cast_ofNat] at hl
  have hb : (a.u.natDegree : ℝ) ≤ 5 := by exact_mod_cast a.small
  unfold weight
  nlinarith [logHeight_nonneg (coeffs a.u)]

theorem weight_northcott (hp : Irreducible p) (hd : p.natDegree = 11) :
    Northcott (fun P => (rep hp hd P).weight) := by
  have hf (z : Fin 7 × Fin 7 → K) :
      {P | ratios (coeffs (rep hp hd P).u) = z}.Finite := by
    by_cases h : ∃ P, ratios (coeffs (rep hp hd P).u) = z
    · obtain ⟨Q,rfl⟩ := h
      apply (finite_support hp hd (rep hp hd Q).u).subset
      intro P he
      have hs := (rep hp hd P).supported
      rw [rep_point,coeffs_inj (rep hp hd P).small (rep hp hd Q).small he] at hs
      exact hs
    exact Set.finite_empty.subset fun P hP => (h ⟨P,hP⟩).elim
  let k := fun P => coeffs (rep hp hd P).u
  let := finite_height k hf
  constructor
  intro b
  exact (Northcott.finite_le (h := fun P => logHeight (k P)) b).subset
    fun P hP => (rep hp hd P).weight_lower.trans hP

end Pair
end F711.HeightData
end
