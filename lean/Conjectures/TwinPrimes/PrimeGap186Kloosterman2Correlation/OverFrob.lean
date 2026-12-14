import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.DiffSocle

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.OverFrob.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
# The Frobenius action on overconvergent differential subspaces

We use the formal fraction field and Frobenius of the community module
`Deligne1977HyperKloostermanKl3PrimeBound.FrobeniusDescent`.
The connection calculation follows the corresponding calculation of Google
DeepMind formal-papers (Apache-2.0), now over the overconvergent field.
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/FrobeniusDescent.lean
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section

namespace Dwork.Birch

open scoped BigOperators Matrix

section

variable {p : ℕ} [Fact p.Prime]

private lemma frobPS_mem_over {f : PowerSeries ℂ_[p]} (hf : f ∈ OverconvergentRing p) :
    frobPS p f ∈ OverconvergentRing p := by
  obtain ⟨r, hr, g, rfl⟩ := hf
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let s : PosReal := ⟨r.1 ^ (p : ℝ)⁻¹, Real.rpow_pos_of_pos r.2 _⟩
  have hs : 1 < s.1 := Real.one_lt_rpow hr (by positivity)
  have hpw : PosReal.pow s p = r := Subtype.ext (Real.rpow_inv_natCast_pow r.2.le hp.ne')
  let g' : TateDisk p (PosReal.pow s p) :=
    TateDisk.restrict (show (PosReal.pow s p).1 ≤ r.1 by rw [hpw]) g
  refine ⟨s, hs, TateDisk.frob p hp g', ?_⟩
  rw [← frobPS_toPowerSeries]
  exact congrArg (frobPS p) (by ext; rfl)

private def frobOverRing (p : ℕ) [Fact p.Prime] :
    OverconvergentRing p →ₐ[ℂ_[p]] OverconvergentRing p where
  toFun f := ⟨frobPS p f.1, frobPS_mem_over f.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' f g := Subtype.ext (map_mul _ f.1 g.1)
  map_zero' := Subtype.ext (map_zero _)
  map_add' f g := Subtype.ext (map_add _ f.1 g.1)
  commutes' c := Subtype.ext (AlgHom.commutes _ c)

private lemma frobOverRing_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (frobOverRing p) := by
  intro x y h
  exact Subtype.ext (frobPS_injective p (congrArg Subtype.val h))

/-- The substitution `s ↦ sᵖ` on the overconvergent fraction field. -/
def frobOver (p : ℕ) [Fact p.Prime] :
    OverconvergentField p →ₐ[ℂ_[p]] OverconvergentField p :=
  liftFractionAlgHom (frobOverRing p) (frobOverRing_injective p)

lemma toFormalField_frobOver (x : OverconvergentField p) :
    toFormalField p (frobOver p x) = frobFormal p (toFormalField p x) := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := OverconvergentRing p) x
  simp only [map_div₀, frobOver, liftFractionAlgHom_algebraMap, toFormalField_algebraMap,
    frobFormal_algebraMap]
  rfl

lemma frobOver_ofTateDiskField {r : PosReal} (hr : 1 < r.1)
    (f : TateDisk p (PosReal.pow r p)) :
    frobOver p (ofTateDiskField (p := p) (PosReal.one_lt_pow hr (Fact.out : p.Prime).pos) f) =
      ofTateDiskField (p := p) hr (TateDisk.frob p (Fact.out : p.Prime).pos f) := by
  apply toFormalField_injective p
  rw [toFormalField_frobOver, toFormalField_ofTateDiskField, toFormalField_ofTateDiskField,
    frobFormal_algebraMap, frobPS_toPowerSeries]

lemma deriv_frobOver (x : OverconvergentField p) :
    overconvergentFieldDeriv p (frobOver p x) = (p : ℂ_[p]) •
      frobOver p (overconvergentFieldDeriv p x) := by
  apply toFormalField_injective p
  rw [← formalFieldDeriv_toFormalField, toFormalField_frobOver, formalFieldDeriv_frobFormal,
    map_smul, toFormalField_frobOver, formalFieldDeriv_toFormalField]

end

section

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}

lemma nabla_neg_eq (D : Derivation K L L) (G : Matrix (Fin n) (Fin n) L)
    (x : Fin n → L) :
    (DiffMod.ofMatrix D (-G)).nabla x =
      (fun i => D (x i)) + G *ᵥ x := by
  ext i
  simp only [DiffMod.ofMatrix_nabla, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib,
    sub_neg_eq_add, Pi.add_apply, Matrix.mulVec, dotProduct]

lemma deriv_mulVec (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    (x : Fin n → L) :
    (fun i => D ((A *ᵥ x) i)) =
    A.map D *ᵥ x + A *ᵥ (fun i => D (x i)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul,
    Matrix.map_apply, Finset.sum_add_distrib, Pi.add_apply]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Passing to the span is unnecessary here. The ordinary semilinear action on
vectors suffices to find a Frobenius-stable space. -/
theorem semisimple_of_no_intertwined [Nonempty (Fin n)]
    {D : Derivation K L L} (G A : Matrix (Fin n) (Fin n) L)
    (σ : L →ₐ[K] L) (c : K)
    (hσ : ∀ x, D (σ x) = c • σ (D x))
    (hA : IsUnit A.det)
    (hode : A.map D + c • (G.map σ * A) = A * G)
    (hfixed : ∀ W : Submodule L (Fin n → L), W ≠ ⊥ →
      (∀ v ∈ W, (fun i => D (v i) + (G *ᵥ v) i) ∈ W) →
      (∀ x ∈ W, A⁻¹ *ᵥ (σ ∘ x) ∈ W) → W = ⊤) :
    IsDiffSemisimple (DiffMod.ofMatrix D (-G)) := by
  let F : (Fin n → L) → Fin n → L := fun x => A⁻¹ *ᵥ (σ ∘ x)
  have hF : ∀ x, A *ᵥ F x = σ ∘ x := fun x => by
    simp only [F, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
  have hconn : ∀ x,
      A *ᵥ ((DiffMod.ofMatrix D (-G)).nabla x) =
        (fun i => D ((A *ᵥ x) i)) + c • (G.map σ *ᵥ (A *ᵥ x)) := by
    intro x
    rw [nabla_neg_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← hode,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
      deriv_mulVec]
    abel
  refine semisimple_of_no_fixed F ?_ ?_ ?_ ?_ ?_ ?_
  · have hzero : σ ∘ (0 : Fin n → L) = 0 := by ext; simp
    rw [show F 0 = A⁻¹ *ᵥ (σ ∘ (0 : Fin n → L)) from rfl, hzero, Matrix.mulVec_zero]
  · intro x y h
    have he := congrArg (A *ᵥ ·) h
    rw [hF, hF] at he
    exact funext fun i => σ.toRingHom.injective (congrFun he i)
  · intro x y
    have he : σ ∘ (x+y) = σ ∘ x + σ ∘ y := by ext; simp
    simp only [F, he, Matrix.mulVec_add]
  · intro a x
    have he : σ ∘ (a • x) = σ a • (σ ∘ x) := by ext; simp
    exact ⟨σ a, by simp only [F, he, Matrix.mulVec_smul]⟩
  · intro x
    refine ⟨algebraMap K L c, ?_⟩
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr hA)
    rw [hconn, Matrix.mulVec_smul, hF, hF, nabla_neg_eq]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply]
    simp only [smul_eq_mul, Function.comp_apply, Pi.add_apply, hσ, Matrix.mulVec, dotProduct, Matrix.map_apply, map_add, map_sum, map_mul,
      Algebra.smul_def, mul_add]
  · intro V hV hf
    refine hfixed V.toSubmodule hV ?_ hf
    intro v hv
    have h := V.nabla_mem hv
    rw [nabla_neg_eq] at h
    exact h

end

section Pivot

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n d : ℕ}

/-- A pivot basis and the inclusion A⁻¹ σW ⊆ W already give the exact
intertwining formula. Indeed, taking pivot rows supplies a right inverse. -/
lemma pivot_intertwined (σ : L →ₐ[K] L) (A : Matrix (Fin n) (Fin n) L)
    (hA : IsUnit A.det)
    (W : Submodule L (Fin n → L))
    (hW : ∀ x ∈ W, A⁻¹ *ᵥ (σ ∘ x) ∈ W)
    (I : Fin d → Fin n) (M : Matrix (Fin n) (Fin d) L)
    (hcols : ∀ c : Fin d, (fun i => M i c) ∈ W)
    (hsub : M.submatrix I id = 1)
    (hrep : ∀ v ∈ W, v = M *ᵥ (v ∘ I)) :
    IsUnit ((A * M).submatrix I id).det ∧
      M.map σ = (A * M) * ((A * M).submatrix I id)⁻¹ := by
  let U : Matrix (Fin d) (Fin d) L :=
    fun i c => (A⁻¹ *ᵥ (σ ∘ (fun j => M j c))) (I i)
  have he : M.map σ = (A * M) * U := by
    ext i c
    have hv := hrep _ (hW (fun j => M j c) (hcols c))
    have hh := congrArg (A *ᵥ ·) hv
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec,
      Matrix.mulVec_mulVec] at hh
    exact congrFun hh i
  have hu : (A * M).submatrix I id * U = 1 := by
    have hsub' : (M.map σ).submatrix I id = 1 := by
      ext i j
      have hh := congrFun (congrFun hsub i) j
      simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply, Matrix.map_apply] at hh ⊢
      rw [hh]
      split_ifs <;> simp
    rw [he, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_id_id] at hsub'
    exact hsub'
  refine ⟨?_, by rw [Matrix.inv_eq_right_inv hu, ← he]⟩
  rw [isUnit_iff_ne_zero]
  intro h
  have hd := congrArg Matrix.det hu
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at hd
  exact zero_ne_one hd

end Pivot


section Disk

variable {p n : ℕ} [Fact p.Prime] {r : PosReal}

set_option maxHeartbeats 800000 in
lemma unit_of_invertible_constant
    (hr : 1 < r.1) (A : Matrix (Fin n) (Fin n) (TateDisk p r))
    (hA : (A.map TateDisk.evalZero).det ≠ 0) :
    IsUnit (A.map (ofTateDiskField (p := p) hr)).det := by
  have hdet : A.det ≠ 0 := by
    intro h
    have h' := congrArg (TateDisk.evalZero (p := p) (r := r)) h
    rw [map_zero, AlgHom.map_det] at h'
    exact hA h'
  rw [isUnit_iff_ne_zero]
  have hm : ofTateDiskField (p := p) hr A.det ≠ 0 :=
    (map_ne_zero_iff _ (ofTateDiskField_injective (p := p) hr)).mpr hdet
  rw [AlgHom.map_det] at hm
  exact hm

lemma over_frob_ode (hr : 1 < r.1)
    (G : Matrix (Fin n) (Fin n) (TateDisk p (PosReal.pow r p)))
    (A : Matrix (Fin n) (Fin n) (TateDisk p r))
    (hFrob : ∀ i j, TateDisk.D (A i j) +
      (p : ℂ_[p]) • ∑ k, TateDisk.frob p (Fact.out : p.Prime).pos (G i k) * A k j =
      ∑ k, A i k * TateDisk.restrict (PosReal.le_pow hr.le (Fact.out : p.Prime).one_le)
        (G k j)) :
    let M := A.map (ofTateDiskField (p := p) hr)
    let B := G.map (ofTateDiskField (p := p) (PosReal.one_lt_pow hr (Fact.out : p.Prime).pos))
    M.map (overconvergentFieldDeriv p) + (p : ℂ_[p]) • (B.map (frobOver p) * M) = M * B := by
  dsimp only
  ext i j
  have hh := congrArg (ofTateDiskField (p := p) hr) (hFrob i j)
  have hres := ofTateDiskField_restrict (p := p) hr
    (PosReal.one_lt_pow hr (Fact.out : p.Prime).pos)
    (PosReal.le_pow hr.le (Fact.out : p.Prime).one_le)
  simp only [map_add, map_smul, map_sum, map_mul, hres] at hh
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply,
    overconvergentFieldDeriv_ofTateDiskField, frobOver_ofTateDiskField hr]
  exact hh

end Disk

end Dwork.Birch
