import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Gate27PlaneCoords
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27BranchExtension
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27QuotChart

open AlgebraicGeometry CategoryTheory KaehlerDifferential MvPolynomial Module GoldbachNode

namespace ParshinThickness.Plane

variable {R S k : Type} [CommRing R] [CommRing S] [Algebra R S] [Field k] [IsAlgClosed k]

private theorem eval_node_equation (uv : Fin 2 → S) (h : R) :
    aeval uv (X 0 * X 1 - C (-h)) = uv 0 * uv 1 + algebraMap R S h := by
  simp

/-- An exact quadratic expansion around a critical section gives the original
website's étale node chart at the specified point of the hypersurface. -/
theorem node_of_quadratic_expansion [Algebra.Smooth R S] (φ : S →+* k) (e : Basis (Fin 2) S Ω[S⁄R])
    (F x y a b c : S) (h : R) (hF : F = algebraMap R S h + (a*x^2+b*x*y+c*y^2))
    (he₀ : D R S x = e 0) (he₁ : D R S y = e 1) (hx : φ x = 0) (hy : φ y = 0)
    (hd : (φ b)^2 - 4*φ a*φ c ≠ 0)
    (q : PrimeSpectrum (S ⧸ Ideal.span {F}))
    (hq : ∀ s : S, Ideal.Quotient.mk _ s ∈ q.asIdeal ↔ φ s = 0) :
    Node (Spec.map (CommRingCat.ofHom (algebraMap R (S ⧸ Ideal.span {F})))) q (-h) := by
  letI := φ.toAlgebra
  let T := SplitAmbient a b c
  let g := algebraMap S T
  let t := rootOnSurface a b c
  obtain ⟨z,hz⟩ := lift_to_split_surface a b c (k := k) hd
  have hg (v : S) : z (g v) = φ v := z.commutes v
  let E := (e.baseChange T).map (tensorKaehlerEquivOfFormallyEtale R S T)
  have diff (s : S) (i : Fin 2) (hs : D R S s = e i) : D R T (g s) = E i := by
    simp [E,← hs]
    rfl
  have hx' := (hg x).trans hx
  have hy' := (hg y).trans hy
  have hroot : z (g b) - 2*z (g a)*z t ≠ 0 := by rw [hg,hg]; exact hz
  have : Algebra.Smooth R T := Algebra.Smooth.comp R S T
  obtain ⟨hEt,w,hw⟩ := etale_branch_coordinates z.toRingHom E (g x) (g y) (g a) (g b) t
    (diff x 0 he₀) (diff y 1 he₁) hx' hy' hroot
  let uv : Fin 2 → T := ![g x+t*g y,g a*g x+(g b-g a*t)*g y]
  let Δ := (differentialMatrix E uv).det
  let L := Localization.Away Δ
  let j := algebraMap T L
  let l := j.comp g
  let P := MvPolynomial (Fin 2) R
  let m : P →ₐ[R] T := aeval uv
  letI := m.toAlgebra
  let r := j.comp m.toRingHom
  have : Algebra.Etale P L := hEt
  have : Algebra.Etale S L := Algebra.Etale.comp S T L
  have : Etale (Spec.map (CommRingCat.ofHom l)) := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    change ((algebraMap T L).comp (algebraMap S T)).Etale
    rw [← IsScalarTower.algebraMap_eq S T L]
    exact RingHom.etale_algebraMap.mpr inferInstance
  have : Etale (Spec.map (CommRingCat.ofHom r)) := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    change ((algebraMap T L).comp (algebraMap P T)).Etale
    rw [← IsScalarTower.algebraMap_eq P T L]
    exact RingHom.etale_algebraMap.mpr inferInstance
  have compat : l.comp (algebraMap R S) = r.comp C := by
    ext n
    change j (g (algebraMap R S n)) = j (aeval uv (C n))
    rw [aeval_C]
    exact congrArg j (IsScalarTower.algebraMap_apply R S T n).symm
  let I := Ideal.span {F}
  let J := Ideal.span {l F}
  have h₁ : I.map l = J := by simp [I,J,Ideal.map_span]
  have h₂ : (nodeIdeal (-h)).map r = J := by
    apply Eq.trans (Ideal.map_span ..)
    rw [Set.image_singleton]
    apply congrArg (fun u : L => Ideal.span {u})
    change j (m (X 0 * X 1 - C (-h))) = j (g F)
    apply congrArg j
    rw [hF,map_add,split_surface_factor a b c x y]
    rw [show m (X 0 * X 1 - C (-h)) = uv 0 * uv 1 + algebraMap R T h from
      eval_node_equation uv h]
    change _ + algebraMap R T h = g (algebraMap R S h) + _
    rw [show g (algebraMap R S h) = algebraMap R T h from (IsScalarTower.algebraMap_apply R S T h).symm, add_comm]
    rfl
  have wl (s : S) : w (l s) = φ s := (DFunLike.congr_fun hw (g s)).trans (hg s)
  have wF : w (l F) = 0 := (wl F).trans ((hq F).mp ((Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton F))) ▸ q.asIdeal.zero_mem))
  let ψ : L ⧸ J →+* k := Ideal.Quotient.lift J w (by
    change J ≤ RingHom.ker w
    exact Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr wF)
  let Q : PrimeSpectrum (L ⧸ J) := PrimeSpectrum.comap ψ ⊥
  have hQ : PrimeSpectrum.comap (onQuotients l I J h₁) Q = q := by
    apply PrimeSpectrum.ext
    ext s
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective s
    change w (l p) ∈ (⊥ : Ideal k) ↔ _
    rw [Ideal.mem_bot, wl, hq]
  rw [← hQ]
  apply node_of_ambient_chart (-h) l r compat I J h₁ h₂ Q
  intro i
  change w (j (m (X i))) ∈ (⊥ : Ideal k)
  rw [Ideal.mem_bot, show m (X i) = uv i from aeval_X ..]
  change (w.comp j) (uv i) = 0
  rw [hw]
  have hi : i=0 ∨ i=1 := by omega
  rcases hi with rfl | rfl <;> simp [uv,hx',hy']

end ParshinThickness.Plane
