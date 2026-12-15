import Conjectures.Goldbach.Anon16Fermat7p11.Part12Height

noncomputable section
namespace F711.HeightData
open Polynomial Descent D0 Height

variable {p : K[X]}

/-- The ideal lies over a divisor of a polynomial ideal of degree at most five. -/
def Supports (P : Jac p) (u : K[X]) : Prop :=
  u.Monic ∧ u.natDegree ≤ 5 ∧ ∃ I : Ideal (Coord p),
    I ∣ Ideal.span {base p u} ∧ (P = cls I ∨ P = -cls I)

theorem exists_support (hp : Irreducible p) (hd : p.natDegree = 11) (P : Jac p) :
    ∃ u, Supports P u := by
  obtain ⟨u,v,hu,_,_,hb,_,he⟩ := Descent.reduced_pair hp hd P
  let := coord_dedekind (by rw [hd]; decide) hp.separable.squarefree
  exact ⟨u,hu,hb,pairIdeal p u v,Ideal.dvd_iff_le.mpr
    (by rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.subset_span (by simp [embed])),he⟩

/-- This argument does not require the polynomial to be squarefree. -/
theorem finite_support (hp : Irreducible p) (hd : p.natDegree = 11) (u : K[X]) :
    {P : Jac p | Supports P u}.Finite := by
  let := coord_dedekind (by rw [hd]; decide) hp.separable.squarefree
  by_cases hu : u = 0
  · subst u
    simp [Supports]
  let J := Ideal.span {base p u}
  have hj : J ≠ 0 := fun e => hu (congrArg QuadraticAlgebra.re
    (Ideal.span_singleton_eq_bot.mp e))
  let := UniqueFactorizationMonoid.fintypeSubtypeDvd J hj
  let f (I : {I // I ∣ J}) := cls I.val
  refine ((Set.finite_range f).union (Set.finite_range fun I => -f I)).subset ?_
  rintro P ⟨_,_,I,hI,h|h⟩
  · exact Or.inl ⟨⟨I,hI⟩, h.symm⟩
  · exact Or.inr ⟨⟨I,hI⟩, h.symm⟩

def support (hp : Irreducible p) (hd : p.natDegree = 11) (P : Jac p) : K[X] :=
  (exists_support hp hd P).choose

theorem support_spec (hp : Irreducible p) (hd : p.natDegree = 11) (P : Jac p) :
    Supports P (support hp hd P) := (exists_support hp hd P).choose_spec

/-- Projective coefficients, with a leading coordinate fixed to one. -/
def coeffs (u : K[X]) : Fin 7 → K := Fin.cons 1 (fun i : Fin 6 => u.coeff i)

theorem coeffs_recover (u : K[X]) (i : Fin 6) :
    ratios (coeffs u) (i.succ, 0) = u.coeff i := by
  simp [ratios,coeffs]

theorem coeffs_inj {u v : K[X]} (hu : u.natDegree ≤ 5) (hv : v.natDegree ≤ 5)
    (he : ratios (coeffs u) = ratios (coeffs v)) : u = v := by
  ext i
  by_cases hi : i < 6
  · exact (coeffs_recover u ⟨i,hi⟩).symm.trans
      ((congrFun he _).trans (coeffs_recover v ⟨i,hi⟩))
  rw [coeff_eq_zero_of_natDegree_lt (show u.natDegree < i by omega),
    coeff_eq_zero_of_natDegree_lt (show v.natDegree < i by omega)]

theorem finite_coeffs (hp : Irreducible p) (hd : p.natDegree = 11)
    (z : Fin 7 × Fin 7 → K) :
    {P : Jac p | ratios (coeffs (support hp hd P)) = z}.Finite := by
  by_cases h : ∃ P : Jac p, ratios (coeffs (support hp hd P)) = z
  · obtain ⟨Q,rfl⟩ := h
    apply (finite_support hp hd (support hp hd Q)).subset
    intro P he
    have hP := support_spec hp hd P
    have e := coeffs_inj hP.2.1 (support_spec hp hd Q).2.1 he
    exact e ▸ hP
  exact Set.finite_empty.subset fun P hP => (h ⟨P,hP⟩).elim

def suppHeight (hp : Irreducible p) (hd : p.natDegree = 11) (P : Jac p) : ℝ :=
  logHeight (coeffs (support hp hd P))

theorem northcott_suppHeight (hp : Irreducible p) (hd : p.natDegree = 11) :
    Northcott (suppHeight hp hd) :=
  finite_height (fun P => coeffs (support hp hd P)) (finite_coeffs hp hd)

end F711.HeightData
end
