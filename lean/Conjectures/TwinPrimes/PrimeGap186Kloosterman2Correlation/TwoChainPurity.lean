import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.TwoChainWeights

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TwoChainPurity.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
# Horizontal Frobenius eigenvalues on tensor powers of the two-chain system

The residue is the same in every factor. Its two chains have common weight
center 5/2. The tensor product of the factors is semisimple as a differential
module, so a nonzero horizontal eigenvector provides both a primitive vector
and one in the transposed kernel at zero. These force the exponent to be 5k.
-/

/- Adapted from Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/TensorDiffPurity.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section

namespace Dwork.Birch

open scoped BigOperators Matrix TensorProduct

theorem eigenvalue_eq_of_dwork_tensor_frob
    {p k N : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (q : ℕ) (hq : 2 ≤ q) (r_q : PosReal) (hr_q : 1 < r_q.1)
    (eIdx : (Fin (2 * k) → Fin 6) ≃ Fin N)
    (G_fac : Fin (2 * k) → Matrix (Fin 6) (Fin 6) (TateDisk p (PosReal.pow r_q q)))
    (M_fac : Fin (2 * k) → Matrix (Fin 6) (Fin 6) (TateDisk p r_q))
    (hG0 : ∀ r i j, TateDisk.evalZero (G_fac r i j) = L6 i j)
    (hM0_lower : ∀ r (i j : Fin 6), i ≠ j → wt6 i ≤ wt6 j → TateDisk.evalZero (M_fac r i j) = 0)
    (hM0_diag : ∀ r (j : Fin 6), TateDisk.evalZero (M_fac r j j) = (q : ℂ_[p]) ^ wt6 j)
    (hode_fac : ∀ r i j,
      TateDisk.D (M_fac r i j) +
        (q : ℂ_[p]) • ∑ l, TateDisk.frob q (by omega) (G_fac r i l) * M_fac r l j =
      ∑ l, M_fac r i l * TateDisk.restrict (PosReal.le_pow hr_q.le (by omega)) (G_fac r l j))
    (hss_fac : ∀ r : Fin (2 * k),
      IsDiffSemisimple (DiffMod.ofMatrix (overconvergentFieldDeriv p)
        (-((G_fac r).map (ofTateDiskField (p := p) (PosReal.one_lt_pow hr_q (by omega)))))))
    (v : Fin N → TateDisk p r_q) (hv_ne : v ≠ 0)
    (hv_ode : ∀ i : Fin N,
      TateDisk.D (v i) +
        ∑ j : Fin N,
          TateDisk.restrict (PosReal.le_pow hr_q.le (by omega))
            (((tensorMatrixSum G_fac).reindex eIdx eIdx) i j) * v j = 0)
    {μ : ℂ_[p]}
    (hv_eig : (((tensorMatrixProd M_fac).reindex eIdx eIdx).map TateDisk.evalZero) *ᵥ
        (fun i => TateDisk.evalZero (v i)) =
      μ • (fun i => TateDisk.evalZero (v i))) :
    μ = (q : ℂ_[p]) ^ (5 * k) := by
  have _ := hk
  have hqpos : 0 < q := by omega
  have hrq_pow : 1 < (PosReal.pow r_q q).1 := PosReal.one_lt_pow hr_q hqpos
  let G_tot : Matrix (Fin N) (Fin N) (TateDisk p (PosReal.pow r_q q)) :=
    (tensorMatrixSum G_fac).reindex eIdx eIdx
  let M_tot : Matrix (Fin N) (Fin N) (TateDisk p r_q) :=
    (tensorMatrixProd M_fac).reindex eIdx eIdx
  let A : Fin (2 * k) → Matrix (Fin 6) (Fin 6) ℂ_[p] :=
    fun r => (M_fac r).map TateDisk.evalZero
  have hG_tot_eval : G_tot.map TateDisk.evalZero =
      (Weights.rep (2 * k) (L6 (R := ℂ_[p]))).reindex eIdx eIdx := by
    ext i j
    simp only [G_tot, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    change TateDisk.evalZero (tensorMatrixSum G_fac (eIdx.symm i) (eIdx.symm j)) =
      tensorMatrixSum (fun _ : Fin (2 * k) => L6 (R := ℂ_[p])) (eIdx.symm i) (eIdx.symm j)
    have hmap := congrArg (fun X => X (eIdx.symm i) (eIdx.symm j))
      (tensorMatrixSum_map (TateDisk.evalZero (p := p) (r := PosReal.pow r_q q)).toRingHom G_fac)
    simpa only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      show (fun r => (G_fac r).map TateDisk.evalZero) =
        fun _ : Fin (2 * k) => L6 (R := ℂ_[p]) from
        funext fun r => Matrix.ext fun a b => hG0 r a b] using hmap
  have hGtot_nil : (G_tot.map TateDisk.evalZero) ^ N = 0 := by
    rw [hG_tot_eval]
    exact Weights.nil_reindex eIdx
  have hM_tot_eval : M_tot.map TateDisk.evalZero = (tensorMatrixProd A).reindex eIdx eIdx := by
    ext i j
    simp only [M_tot, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hmap := congrArg (fun X => X (eIdx.symm i) (eIdx.symm j))
      (tensorMatrixProd_map (TateDisk.evalZero (p := p) (r := r_q)).toRingHom M_fac)
    simpa only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, A] using hmap
  let v₀ : Fin N → ℂ_[p] := fun i => TateDisk.evalZero (v i)
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    let G_res : Matrix (Fin N) (Fin N) (TateDisk p r_q) :=
      G_tot.map (TateDisk.restrict (PosReal.le_pow hr_q.le (by omega)))
    have hGres_nil : (G_res.map TateDisk.evalZero) ^ N = 0 := by
      have heq : G_res.map TateDisk.evalZero = G_tot.map TateDisk.evalZero := by
        ext i j; simp [G_res, TateDisk.evalZero_apply]
      rw [heq]; exact hGtot_nil
    exact hv_ne (TateDisk.eq_zero_of_ode_evalZero_eq_zero G_res hGres_nil v hv_ode
      fun i => congrFun h0 i)
  have hv₀_ker : (G_tot.map TateDisk.evalZero) *ᵥ v₀ = 0 := by
    ext i
    have hi := congrArg TateDisk.evalZero (hv_ode i)
    have hD0 : TateDisk.evalZero (TateDisk.D (v i)) = 0 := by simp [TateDisk.evalZero_apply]
    have hres0 : ∀ f : TateDisk p (PosReal.pow r_q q),
        TateDisk.evalZero (TateDisk.restrict (PosReal.le_pow hr_q.le (by omega)) f) =
          TateDisk.evalZero f := fun _ => rfl
    simp only [map_add, map_sum, map_mul, map_zero, hD0, zero_add, hres0] at hi
    simpa [Matrix.mulVec, dotProduct, G_tot, v₀] using hi
  let v_tup : (Fin (2 * k) → Fin 6) → ℂ_[p] := fun α => v₀ (eIdx α)
  have hv_tup_ne : v_tup ≠ 0 := fun h0 => hv₀_ne (funext fun i => by
    have hi := congrFun h0 (eIdx.symm i)
    simpa [v_tup] using hi)
  have hv_tup_ker : Weights.rep (2 * k) (L6 (R := ℂ_[p])) *ᵥ v_tup = 0 := by
    ext α
    have h0 := congrFun hv₀_ker (eIdx α)
    rw [hG_tot_eval] at h0
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Pi.zero_apply] at h0 ⊢
    rw [← eIdx.sum_comp] at h0
    simpa [v_tup] using h0
  have hv_tup_eig : tensorMatrixProd A *ᵥ v_tup = μ • v_tup := by
    ext α
    have h0 := congrFun hv_eig (eIdx α)
    rw [show ((tensorMatrixProd M_fac).reindex eIdx eIdx).map TateDisk.evalZero =
      (tensorMatrixProd A).reindex eIdx eIdx from hM_tot_eval] at h0
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Pi.smul_apply, smul_eq_mul] at h0 ⊢
    rw [← eIdx.sum_comp] at h0
    simpa [v_tup, v₀] using h0
  have hode_tot := tensorMatrixProd_reindex_ode q hq r_q hr_q eIdx G_fac M_fac hode_fac
  have hss_tot : IsDiffSemisimple (DiffMod.ofMatrix (overconvergentFieldDeriv p)
      (-(G_tot.map (ofTateDiskField (p := p) hrq_pow)))) := by
    have hG_map : G_tot.map (ofTateDiskField (p := p) hrq_pow) =
        (tensorMatrixSum (fun r => (G_fac r).map (ofTateDiskField (p := p) hrq_pow))).reindex
          eIdx eIdx := by
      ext i j
      simp only [G_tot, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      have hmap := congrArg (fun X => X (eIdx.symm i) (eIdx.symm j))
        (tensorMatrixSum_map (ofTateDiskField (p := p) hrq_pow).toRingHom G_fac)
      simpa only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hmap
    rw [hG_map]
    exact isDiffSemisimple_ofMatrix_tensorMatrixSum (isConstField_overconvergentField p) eIdx
      (fun r => (G_fac r).map (ofTateDiskField (p := p) hrq_pow)) hss_fac
  obtain ⟨φ, hφ_ne, hφ_ker, hφ_eig⟩ :=
    exists_dual_evalZero_eigenvector_of_isDiffSemisimple hq hr_q G_tot M_tot hGtot_nil hode_tot
      hss_tot v hv_ne hv_ode hv_eig
  let φ_tup : (Fin (2 * k) → Fin 6) → ℂ_[p] := fun α => φ (eIdx α)
  have hφ_tup_ne : φ_tup ≠ 0 := fun h0 => hφ_ne (funext fun i => by
    have hi := congrFun h0 (eIdx.symm i)
    simpa [φ_tup] using hi)
  have hφ_tup_ker : (Weights.rep (2 * k) (L6 (R := ℂ_[p])))ᵀ *ᵥ φ_tup = 0 := by
    ext α
    have h0 := congrFun hφ_ker (eIdx α)
    rw [hG_tot_eval] at h0
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Pi.zero_apply] at h0 ⊢
    rw [← eIdx.sum_comp] at h0
    simpa [φ_tup] using h0
  have hφ_tup_eigA : (tensorMatrixProd A)ᵀ *ᵥ φ_tup = μ • φ_tup := by
    ext α
    have h0 := congrFun hφ_eig (eIdx α)
    rw [hM_tot_eval] at h0
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Pi.smul_apply, smul_eq_mul] at h0 ⊢
    rw [← eIdx.sum_comp] at h0
    simpa [φ_tup] using h0
  exact Weights.eigenvalue hq A hM0_lower hM0_diag hv_tup_ne hv_tup_ker hv_tup_eig
    hφ_tup_ne hφ_tup_ker hφ_tup_eigA

end Dwork.Birch
