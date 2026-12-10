import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Scout25Square
import Mathlib.Algebra.MvPolynomial.Eval

namespace GoldbachNode

variable {R S k : Type*} [CommRing R] [CommRing S] [Field k]

noncomputable abbrev nodeIdeal (b : R) : Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C b}
abbrev NodeRing (b : R) := MvPolynomial (Fin 2) R ⧸ nodeIdeal b
noncomputable abbrev coord (b : R) (i : Fin 2) : NodeRing b :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)
noncomputable abbrev scalar (b : R) : R →+* NodeRing b :=
  (Ideal.Quotient.mk _).comp MvPolynomial.C
noncomputable abbrev constant (k : Type*) [Field k] (n : ℕ) : k →+* Trunc k n :=
  (Ideal.Quotient.mk _).comp Polynomial.C

theorem coord_mul (b : R) : coord b 0 * coord b 1 = scalar b b := by
  change (Ideal.Quotient.mk _) _ * (Ideal.Quotient.mk _) _ = (Ideal.Quotient.mk _) _
  rw [← map_mul, Ideal.Quotient.eq]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem eps_sq_zero (k : Type*) [Field k] : eps k 2 * eps k 2 = 0 := by
  change (Ideal.Quotient.mk _) _ * (Ideal.Quotient.mk _) _ = _
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← pow_two]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem truncate_eps_two (k : Type*) [Field k] :
    truncate k (by decide : 1 ≤ 2) (eps k 2) = 0 := by
  change Ideal.Quotient.mk (truncIdeal k 1) Polynomial.X = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton.mpr (by simp)

/-- If the two crossing coordinates of a node both vanish in a residue field,
two formally smooth maps into its local chart cannot be compatible over the base. -/
theorem no_smooth_node (b : R) (r : R →+* S) (t : NodeRing b →+* S) (s : S →+* k)
    (hcomm : ∀ z, r z = t (scalar b z))
    (hcoord : ∀ i, s (t (coord b i)) = 0) (ht : t.FormallySmooth) :
    ¬ r.FormallySmooth := by
  let a := s.comp r
  have hrel : r b = t (coord b 0) * t (coord b 1) := by
    rw [hcomm, ← coord_mul, map_mul]
  have hzero : a b = 0 := by
    change s (r b) = 0
    rw [hrel, map_mul, hcoord, zero_mul]
  let d := MvPolynomial.eval₂Hom ((constant k 2).comp a) (fun _ : Fin 2 => eps k 2)
  have hd : ∀ v ∈ nodeIdeal b, d v = 0 := by
    change nodeIdeal b ≤ RingHom.ker d
    apply Ideal.span_le.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    change d _ = 0
    simp [d, eps_sq_zero, hzero]
  let u : NodeRing b →+* Trunc k 2 := Ideal.Quotient.lift _ d hd
  have hu (i : Fin 2) : u (coord b i) = eps k 2 := by
    change d (MvPolynomial.X i) = _
    simp [d]
  have huc (z : R) : u (scalar b z) = constant k 2 (a z) := by
    change d (MvPolynomial.C z) = _
    simp [d]
  let σ := (constant k 1).comp s
  let ρ := (constant k 3).comp a
  have hsq : (truncate k (by decide : 1 ≤ 2)).comp u = σ.comp t := by
    apply RingHom.ext
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    let lhs := ((truncate k (by decide : 1 ≤ 2)).comp u).comp (Ideal.Quotient.mk (nodeIdeal b))
    let rhs := (σ.comp t).comp (Ideal.Quotient.mk (nodeIdeal b))
    have h : lhs = rhs := by
      apply MvPolynomial.ringHom_ext
      · intro z
        change truncate k (by decide : 1 ≤ 2) (u (scalar b z)) = constant k 1 (s (t (scalar b z)))
        rw [huc, ← hcomm]
        rfl
      · intro i
        change truncate k (by decide : 1 ≤ 2) (u (coord b i)) = constant k 1 (s (t (coord b i)))
        rw [hu, truncate_eps_two, hcoord, map_zero]
    exact DFunLike.congr_fun h p
  apply obstruction_of_two_lifts r t ht b (coord b 0) (coord b 1) hrel u σ ρ hsq
    (hu 0) (hu 1) (by change constant k 3 (a b) = 0; rw [hzero, map_zero])
  intro l hlt
  apply RingHom.ext
  intro z
  change constant k 2 (a z) = l (r z)
  rw [hcomm, ← huc]
  exact (DFunLike.congr_fun hlt _).symm

end GoldbachNode
