import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27BranchMap

open MvPolynomial

namespace ParshinThickness.Plane

variable {S : Type} [CommRing S]

noncomputable def oneBranch (a b c : S) (_ : Fin 1) : MvPolynomial (Fin 1) S :=
  C a * X 0 ^ 2 - C b * X 0 + C c

noncomputable abbrev SplitAmbient (a b c : S) := SystemEtaleRing (oneBranch a b c)

noncomputable def rootOnSurface (a b c : S) : SplitAmbient a b c :=
  algebraMap (SystemRing (oneBranch a b c)) _ (Ideal.Quotient.mk _ (X 0))

theorem rootOnSurface_eq (a b c : S) :
    algebraMap S _ a * (rootOnSurface a b c)^2 -
      algebraMap S _ b * rootOnSurface a b c + algebraMap S _ c = 0 := by
  let f := oneBranch a b c
  let j := (algebraMap (SystemRing f) (SplitAmbient a b c)).comp (Ideal.Quotient.mk (Ideal.span (Set.range f)))
  have hj : j (f 0) = 0 := by
    change algebraMap (SystemRing f) (SplitAmbient a b c) (Ideal.Quotient.mk (Ideal.span (Set.range f)) (f 0)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self 0)), map_zero]
  have hk (r : S) : j (C r) = algebraMap S (SplitAmbient a b c) r :=
    (IsScalarTower.algebraMap_apply S (SystemRing f) (SplitAmbient a b c) r).symm
  have hx : j (X (0 : Fin 1)) = rootOnSurface a b c := rfl
  simpa only [oneBranch,f,map_add,map_sub,map_mul,map_pow,hk,hx] using hj

theorem split_surface_factor (a b c x y : S) :
    let T := SplitAmbient a b c
    let g := algebraMap S T
    let t := rootOnSurface a b c
    g (a*x^2+b*x*y+c*y^2) = (g x+t*g y)*(g a*g x+(g b-g a*t)*g y) := by
  dsimp only
  simp only [map_add,map_mul,map_pow]
  linear_combination (algebraMap S (SplitAmbient a b c) y)^2 * rootOnSurface_eq a b c

theorem lift_to_split_surface {k : Type} [Field k] [IsAlgClosed k] [Algebra S k]
    (a b c : S) (hd : (algebraMap S k b)^2-4*algebraMap S k a*algebraMap S k c ≠ 0) :
    ∃ z : SplitAmbient a b c →ₐ[S] k,
      algebraMap S k b - 2*algebraMap S k a*z (rootOnSurface a b c) ≠ 0 := by
  let f := oneBranch a b c
  obtain ⟨t,ht,dt⟩ := exists_simple_branch _ _ _ hd
  let s : Fin 1 → k := fun _ => t
  have h (i : Fin 1) : aeval s (f i) = 0 := by simpa [f,oneBranch,s] using ht
  let q := systemPoint f s h
  have hq : IsUnit (q (systemPresentation f).jacobian) := by
    rw [show q = systemPoint f s h from rfl,systemPoint_jacobian,Matrix.det_fin_one]
    apply isUnit_iff_ne_zero.mpr
    simpa [f,oneBranch,s,Matrix.of_apply,mul_assoc,mul_comm,mul_left_comm] using dt
  let z : SplitAmbient a b c →ₐ[S] k := IsLocalization.Away.liftAlgHom (systemPresentation f).jacobian hq
  have hz : z (rootOnSurface a b c) = t := by
    change IsLocalization.Away.lift _ hq (algebraMap _ _ _) = _
    rw [IsLocalization.Away.lift_eq]
    change aeval s (X 0) = t
    exact aeval_X .. 
  exact ⟨z,by rw [hz]; exact sub_ne_zero.mpr (sub_ne_zero.mp dt).symm⟩

end ParshinThickness.Plane
