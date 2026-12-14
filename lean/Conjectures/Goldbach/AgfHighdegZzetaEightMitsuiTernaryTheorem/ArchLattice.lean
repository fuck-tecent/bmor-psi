import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Coordinates

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ArchLattice (Apache-2.0). -/

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]


lemma emb_mul (x y : 𝓞 K) : emb (x*y) = emb x * emb y := by
  funext v
  exact v.embedding.map_mul (x : K) (y : K)

lemma emb_add (x y : 𝓞 K) : emb (x+y) = emb x + emb y := by
  funext v
  exact v.embedding.map_add (x : K) (y : K)

lemma emb_sub (x y : 𝓞 K) : emb (x-y) = emb x - emb y := by
  funext v
  exact map_sub v.embedding (x : K) (y : K)

lemma emb_neg (x : 𝓞 K) : emb (-x) = -emb x := by
  funext v
  exact map_neg v.embedding (x : K)

@[simp] lemma emb_zero : emb (0 : 𝓞 K) = 0 := by
  funext v
  exact v.embedding.map_zero

@[simp] lemma emb_one : emb (1 : 𝓞 K) = 1 := by
  funext v
  exact v.embedding.map_one

lemma emb_ne_zero {x : 𝓞 K} (hx : x ≠ 0) (v : InfinitePlace K) : emb x v ≠ 0 :=
  (map_ne_zero v.embedding).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hx)

lemma emb_center (K : Type) [Field K] [NumberField K] (c : ℤ) (X : ℕ)
    (v : InfinitePlace K) : emb (center K c X) v = (c:ℂ) * X := by
  change v.embedding (algebraMap (𝓞 K) K ((c : 𝓞 K) * X)) = _
  rw [map_mul,map_intCast,map_natCast,map_mul,map_intCast,map_natCast]

lemma norm_emb_center (K : Type) [Field K] [NumberField K] (c : ℤ) (X : ℕ)
    (v : InfinitePlace K) : ‖emb (center K c X) v‖ = |(c:ℝ)| * X := by
  rw [emb_center,norm_mul,Complex.norm_intCast,Complex.norm_natCast]

lemma prod_norm_emb (x : 𝓞 K) : ∏ v, ‖emb x v‖ ^ v.mult = (nrm x : ℝ) := by
  simp only [emb,InfinitePlace.norm_embedding_eq]
  rw [InfinitePlace.prod_eq_abs_norm,←Algebra.coe_norm_int,nrm,Nat.cast_natAbs]
  norm_cast

lemma nrm_upper_of_emb_le {x : 𝓞 K} {r : ℝ} (_hr : 0 ≤ r)
    (hx : ∀ v, ‖emb x v‖ ≤ r) : (nrm x : ℝ) ≤ r ^ deg K := by
  rw [←prod_norm_emb,deg_eq,←InfinitePlace.sum_mult_eq,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun v _ => pow_le_pow_left₀ (norm_nonneg _) (hx v) _)

lemma nrm_lower_of_le_emb {x : 𝓞 K} {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ v, r ≤ ‖emb x v‖) : r ^ deg K ≤ (nrm x : ℝ) := by
  rw [←prod_norm_emb,deg_eq,←InfinitePlace.sum_mult_eq,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun v _ => pow_le_pow_left₀ hr (hx v) _)

lemma two_mul_card_inf (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    2 * Fintype.card (InfinitePlace K) = deg K := by
  rw [deg_eq,←InfinitePlace.sum_mult_eq]
  simp_rw [fun v : InfinitePlace K => (IsTotallyComplex.isComplex v).mult_eq_two]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm]

lemma prod_norm_emb_sq [IsTotallyComplex K] (x : 𝓞 K) :
    ∏ v, ‖emb x v‖ ^ 2 = (nrm x : ℝ) := by
  rw [←prod_norm_emb]
  exact Finset.prod_congr rfl (fun v _ => by rw [(IsTotallyComplex.isComplex v).mult_eq_two])

/- The mixed embedding identifies the real span of the integral
lattice with its coordinate space. -/
def mixedCoord (K : Type) [Field K] [NumberField K] :
    mixedEmbedding.mixedSpace K ≃L[ℝ] (Idx K → ℝ) :=
  (mixedEmbedding.latticeBasis K).equivFunL

lemma mixedCoord_apply (x : 𝓞 K) :
    mixedCoord K (mixedEmbedding K (x : K)) = fun i => (coord x i : ℝ) := by
  funext i
  change (mixedEmbedding.latticeBasis K).repr
    (mixedEmbedding K (algebraMap (𝓞 K) K x)) i = _
  rw [mixedEmbedding.latticeBasis_repr_apply,integralBasis_repr_apply]
  simp [coord]

lemma norm_mixedEmbedding_eq (x : 𝓞 K) : ‖mixedEmbedding K (x : K)‖ = ‖emb x‖ := by
  apply le_antisymm
  · rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
    apply Finset.sup'_le
    intro v _
    rw [mixedEmbedding.normAtPlace_apply,←InfinitePlace.norm_embedding_eq]
    exact norm_le_pi_norm (emb x) v
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro v
    rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ v))
    rw [mixedEmbedding.normAtPlace_apply]
    exact (InfinitePlace.norm_embedding_eq v (x : K)).le

section ComplexPlaces

variable [IsTotallyComplex K]

private def mixedArch (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    mixedEmbedding.mixedSpace K ≃ₗ[ℝ] Arch K where
  toFun x := fun v => x.2 ⟨v,IsTotallyComplex.isComplex v⟩
  invFun f := (0,fun v => f v.val)
  left_inv x := by
    apply Prod.ext
    · funext v
      exact ((InfinitePlace.not_isReal_iff_isComplex.mpr
        (IsTotallyComplex.isComplex v.val)) v.property).elim
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def archFw (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    (Idx K → ℝ) ≃L[ℝ] Arch K :=
  (mixedCoord K).symm.trans (mixedArch K).toContinuousLinearEquiv

def archInv (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    Arch K ≃L[ℝ] (Idx K → ℝ) := (archFw K).symm

lemma archFw_coord (x : 𝓞 K) : archFw K (fun i => (coord x i : ℝ)) = emb x := by
  rw [←mixedCoord_apply]
  change mixedArch K ((mixedCoord K).symm (mixedCoord K (mixedEmbedding K (x : K)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

lemma archInv_emb (x : 𝓞 K) : archInv K (emb x) = fun i => (coord x i : ℝ) := by
  rw [←archFw_coord,archInv,ContinuousLinearEquiv.symm_apply_apply]

lemma archFw_archInv (x : Arch K) : archFw K (archInv K x) = x :=
  (archFw K).apply_symm_apply _

lemma archInv_archFw (x : Idx K → ℝ) : archInv K (archFw K x) = x :=
  (archFw K).symm_apply_apply _

end ComplexPlaces
end CMGold
end
