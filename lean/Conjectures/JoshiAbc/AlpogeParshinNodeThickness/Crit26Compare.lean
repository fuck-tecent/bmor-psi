import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Crit26NodeDerivations
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Crit26DerivationRank
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Crit26Contraction

open GoldbachNode
namespace ParshinNodeThickness

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

noncomputable def chartEvaluation (b : R) (g : NodeRing b →ₐ[R] S) (B : Type*)
    [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower R S B] :
    Derivation R S B →ₗ[B] (Fin 2 → B) where
  toFun d i := d (g (coord b i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem chartEvaluation_properties (b : R) (g : NodeRing b →ₐ[R] S)
    (hg : g.toRingHom.FormallyEtale) (B : Type*) [CommRing B]
    [Algebra R B] [Algebra S B] [IsScalarTower R S B] :
    Function.Injective (chartEvaluation b g B) ∧
      ((∀ i, algebraMap S B (g (coord b i)) = 0) → Function.Surjective (chartEvaluation b g B)) := by
  let := g.toRingHom.toAlgebra
  have : IsScalarTower R (NodeRing b) S := IsScalarTower.of_algebraMap_eq
    (R := R) (S := NodeRing b) (A := S) (fun r => (g.commutes r).symm)
  let := ((algebraMap S B).comp g.toRingHom).toAlgebra
  have : IsScalarTower (NodeRing b) S B := IsScalarTower.of_algebraMap_eq'
    (R := NodeRing b) (S := S) (A := B) rfl
  have : IsScalarTower R (NodeRing b) B := IsScalarTower.of_algebraMap_eq
    (R := R) (S := NodeRing b) (A := B) (fun r => by
      change algebraMap R B r = algebraMap S B (g (algebraMap R (NodeRing b) r))
      rw [g.commutes, ← IsScalarTower.algebraMap_apply])
  have : Algebra.FormallyEtale (NodeRing b) S := hg
  have bij := formallyEtale_bijective_restrict_derivations R (NodeRing b) S B
  exact ⟨(node_derivative_coordinates_injective b B).comp bij.1,
    fun hc => (node_derivative_coordinates_surjective_at_crossing b B hc).comp bij.2⟩

theorem etale_crossing_le (b c : R) (g : NodeRing b →ₐ[R] S) (j : NodeRing c →ₐ[R] S)
    (hg : g.toRingHom.FormallyEtale) (hj : j.toRingHom.FormallyEtale) :
    (crossing c).map j.toRingHom ≤ (crossing b).map g.toRingHom := by
  let I := (crossing b).map g.toRingHom
  let B := S ⧸ I
  have hc (i : Fin 2) : algebraMap S B (g (coord b i)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem g.toRingHom (Ideal.subset_span (Set.mem_range_self i)))
  obtain ⟨hgi,hgs⟩ := chartEvaluation_properties b g hg B
  let e := LinearEquiv.ofBijective (chartEvaluation b g B) ⟨hgi,hgs hc⟩
  let L := (chartEvaluation c j B).comp e.symm.toLinearMap
  have hL : Function.Injective L := (chartEvaluation_properties c j hj B).1.comp e.symm.injective
  have h (v : Fin 2 → B) : algebraMap S B (j (coord c 1)) * L v 0 +
      algebraMap S B (j (coord c 0)) * L v 1 = 0 := by
    let D := e.symm v
    have he : D (j (coord c 0) * j (coord c 1)) = 0 := by
      rw [← map_mul, coord_mul]
      change D (j (algebraMap R (NodeRing c) c)) = 0
      rw [j.commutes]
      exact D.map_algebraMap c
    change algebraMap S B (j (coord c 1)) * D (j (coord c 0)) +
      algebraMap S B (j (coord c 0)) * D (j (coord c 1)) = 0
    rw [add_comm]
    rw [D.leibniz, Algebra.smul_def, Algebra.smul_def] at he
    exact he
  have hz := coefficients_zero_of_injective_coordinate_pair L hL _ _ h
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change j (coord c i) ∈ I
  fin_cases i
  · exact Ideal.Quotient.eq_zero_iff_mem.mp hz.2
  · exact Ideal.Quotient.eq_zero_iff_mem.mp hz.1

theorem etale_crossing_eq (b c : R) (g : NodeRing b →ₐ[R] S) (j : NodeRing c →ₐ[R] S)
    (hg : g.toRingHom.FormallyEtale) (hj : j.toRingHom.FormallyEtale) :
    (crossing b).map g.toRingHom = (crossing c).map j.toRingHom :=
  le_antisymm (etale_crossing_le c b j g hj hg) (etale_crossing_le b c g j hg hj)

end ParshinNodeThickness
