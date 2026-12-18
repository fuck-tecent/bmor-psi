import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.PhaseRate

namespace FullMoment
open Dwork Finset TgfqtLongProof TgfqtLongProof.EvalSum FullMoment.Germ
open scoped Classical
noncomputable section
variable {r d k M : ℕ} {b : Fin (2*r) → Poly} {Δ : Poly} {c : FF 3 d 1} {hd : 0 < d}
    {ρ : Radius} {P : MvPolynomial (Fin 6) K}

def FastChain (b : Fin (2*r) → Poly) (Δ : Poly) (k M : ℕ) (c : FF 3 d 1) : Prop :=
  ∃ (X Y V : ℕ) (q : ℝ), 1 ≤ q ∧ q^(M+overhead X Y V b Δ) ≤ Action.maxDist 3 ∧
    ∃ (J : Type) (_ : Fintype J) (x : J → K) (W : J → Index (Option (ChainBlock k)))
      (e : Forms.Order (Option (ChainBlock k))), phaseForm x W = logPolynomial b Δ 1 k M c ∧
      Forms.ClearFast (chainCost k (blockCost X Y V M)) q (chainPlusMask k) {none} x W e (k*6+1)

lemma sectionModel_fast_sign
    (Z : PaddedSplitReal b Δ k M c (logPolynomial b Δ 1 k M c) hd ρ) (hZ : splitNear b Δ k M c (logPolynomial b Δ 1 k M c) ρ)
    (hc : FastChain b Δ k M c) (z : K) (hz : z ≠ 0) :
    0 ≤ (sectionModel Z hZ).mult z ∧
      (DirWitness (Z.trim.logOp (chainPlusMask k) none univ)
        (fun i => Realization.logDir none i (Action.deriv ρ (chainPlusMask k)
          (chainA c k M b Δ) (chainSplitIndices k M b Δ) i)) z →
        0 < (sectionModel Z hZ).mult z) := by
  have hn : Fintype.card (Option (ChainBlock k)) = k*6+1 := by
    simp [ChainBlock]
  obtain ⟨X,Y,V,q,hq,hw,J,j,x,W,e,hP,hc⟩ := hc
  have ht : Forms.HasRate (chainCost k (blockCost X Y V M)) q
      (Z.logConjugated (chainPlusMask k) none hZ) := section_rate X Y V Z hZ hq hw
  have hcl := hc.transport ((padTarget_form (chainSplitCoeffs c k M b Δ)
    (chainSplitIndices k M b Δ) _).trans hP.symm)
  have hs := fast_padded_sign Z (chainPlusMask k) none hZ hn hz (by simp [chainPlusMask]) ht hcl
  have hodd : Odd (k*6+1) := ⟨k*3,by omega⟩
  rw [hodd.neg_one_pow,neg_one_mul] at hs
  rw [sectionModel_mult,Pi.neg_apply]
  exact hs

theorem sectionModel_fast_hit {e : Forms.Order (Fin 6)}
    (B : PaddedSixReal b Δ P ρ) (hB : sixNear b Δ P ρ)
    (Z : PaddedSplitReal b Δ k M c (logPolynomial b Δ 1 k M c) hd ρ) (hZ : splitNear b Δ k M c (logPolynomial b Δ 1 k M c) ρ)
    (hb : sixClear b Δ P e) (hc : FastChain b Δ k M c)
    (A : Model (sixSeq b Δ)) (z : K) (hz : z ≠ 0) (hp : 0 < A.mult z) :
    0 < (sectionModel Z hZ).mult ((z^k)^d) := by
  rw [A.mult_unique (plainModel B hB) hz,plainModel_mult] at hp
  have hn : Fintype.card (Fin 6) = 5+1 := by simp
  have hw := padded_witness B sixMask hB hn hz hb (by norm_num; exact hp)
  exact (sectionModel_fast_sign Z hZ hc _ (by positivity)).2 (transfer_witness B.trim Z.trim hw)


end
end FullMoment
