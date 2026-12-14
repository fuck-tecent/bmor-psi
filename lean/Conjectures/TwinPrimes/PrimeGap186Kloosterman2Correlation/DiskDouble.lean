import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.DiskPivot

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.DiskDouble.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
# Double reduction of a connection on the large disk

For an invariant space write `z = u⁻¹ (D + H) y`. Applying the same
connection once more to z produces the second reduced endomorphism.
This formulation uses the integral derivative estimate twice and does
not differentiate a matrix of coefficients.
-/

noncomputable section

namespace Dwork.Birch

open scoped BigOperators Matrix Polynomial

section

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}

/-- Invariance is transported through a constant diagonal change of basis. -/
private lemma noStable_of_diagonal (D : Derivation K L L)
    (G H : Matrix (Fin n) (Fin n) L) (S : Fin n → K) (hS : ∀ i, S i ≠ 0)
    (hshear : ∀ i j, H i j = algebraMap K L (S i / S j) * G i j)
    (hH : ∀ V : Submodule L (Fin n → L), V ≠ ⊥ → V ≠ ⊤ →
      (∀ v ∈ V, (fun i => D (v i) + (H *ᵥ v) i) ∈ V) → False) :
    ∀ W : Submodule L (Fin n → L), W ≠ ⊥ → W ≠ ⊤ →
      (∀ v ∈ W, (fun i => D (v i) + (G *ᵥ v) i) ∈ W) → False := by
  intro W hW hW' hG
  let f : (Fin n → L) →ₗ[L] (Fin n → L) := {
    toFun := fun v i => algebraMap K L (S i)⁻¹ * v i
    map_add' := fun _ _ => funext fun _ => mul_add _ _ _
    map_smul' := fun c v => by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring }
  have hsurj : Function.Surjective f := by
    intro v
    refine ⟨fun i => algebraMap K L (S i) * v i, funext fun i => ?_⟩
    change algebraMap K L (S i)⁻¹ * (algebraMap K L (S i) * v i) = v i
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hS i), map_one, one_mul]
  apply hH (W.comap f)
  · intro hbot
    apply hW
    apply bot_unique
    intro v hv
    obtain ⟨x, rfl⟩ := hsurj v
    have hx : x ∈ W.comap f := hv
    rw [hbot, Submodule.mem_bot] at hx
    rw [Submodule.mem_bot, hx, map_zero]
  · intro htop
    apply hW'
    apply top_unique
    intro v _
    obtain ⟨x, rfl⟩ := hsurj v
    change x ∈ W.comap f
    rw [htop]; trivial
  · intro v hv
    change f (fun i => D (v i) + (H *ᵥ v) i) ∈ W
    have he : f (fun i => D (v i) + (H *ᵥ v) i) =
        fun i => D (f v i) + (G *ᵥ (f v)) i := by
      ext i
      have hf : ∀ y j, f y j = algebraMap K L (S j)⁻¹ * y j := fun _ _ => rfl
      simp only [hf, Derivation.leibniz, D.map_algebraMap, mul_zero, add_zero, smul_eq_mul,
        Matrix.mulVec, dotProduct, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hshear, div_eq_mul_inv, map_mul]
      have hcancel : (algebraMap K L) (S i)⁻¹ * (algebraMap K L) (S i) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (hS i), map_one]
      linear_combination algebraMap K L (S j)⁻¹ * G i j * v j * hcancel
    rw [he]
    exact hG _ hv

private lemma split_second (D : Derivation K L L)
    (H : Matrix (Fin n) (Fin n) L) (q r c : L)
    (y z : Fin n → L)
    (hz : z = q • ((fun i => D (y i)) + H *ᵥ y)) :
    r • ((fun i => D (z i)) + H *ᵥ z) + (q * r * c) • y =
      r • (fun i => D (z i)) + ((q • H) *ᵥ (r • (fun i => D (y i)))) +
        (((q*r) • (H * H + c • (1 : Matrix (Fin n) (Fin n) L))) *ᵥ y) := by
  rw [hz]
  simp only [smul_add, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, smul_smul,
    mul_comm r q, add_assoc]

end

section

variable {p n : ℕ} [Fact p.Prime] {r : PosReal}

private lemma map_smul_disk (c : ℂ_[p]) (x : TateDisk p r) :
    (algebraMap (TateDisk p r) (FractionRing (TateDisk p r))) (c • x) = (algebraMap ℂ_[p] (FractionRing (TateDisk p r))) c * (algebraMap (TateDisk p r) (FractionRing (TateDisk p r))) x := by
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℂ_[p] (TateDisk p r) (FractionRing (TateDisk p r))]

private lemma map_smul_matrix (c : ℂ_[p]) (H : Matrix (Fin n) (Fin n) (TateDisk p r)) :
    (c • H).map (algebraMap (TateDisk p r) (FractionRing (TateDisk p r))) = ((algebraMap ℂ_[p] (FractionRing (TateDisk p r))) c) • H.map (algebraMap (TateDisk p r) (FractionRing (TateDisk p r))) := by
  ext i j
  exact map_smul_disk c (H i j)

private lemma map_shifted_square (H : Matrix (Fin n) (Fin n) (TateDisk p r)) (x : TateDisk p r) :
    (H*H + x • (1 : Matrix (Fin n) (Fin n) (TateDisk p r))).map (algebraMap (TateDisk p r) (FractionRing (TateDisk p r))) =
      (H.map (algebraMap (TateDisk p r) (FractionRing (TateDisk p r))) * H.map (algebraMap (TateDisk p r) (FractionRing (TateDisk p r)))) + ((algebraMap (TateDisk p r) (FractionRing (TateDisk p r))) x) • (1 : Matrix (Fin n) (Fin n) (FractionRing (TateDisk p r))) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply,
    smul_eq_mul, map_add, map_mul, map_sum, Matrix.one_apply]
  split <;> simp

private theorem noStable_by_two_steps
    (H : Matrix (Fin n) (Fin n) (TateDisk p r))
    (u v α : ℂ_[p]) (hu : 1 < ‖u‖) (hv : 1 < ‖v‖) (hα : ‖α‖ * r.1 = 1)
    (x : TateDisk p r) (A B : Matrix (Fin n) (Fin n) (FractionRing (Polynomial (PadicResField p))))
    (hA : DiskRed α hα (u⁻¹ • H) A)
    (hB : DiskRed α hα ((u*v)⁻¹ • (H*H + x • 1)) B)
    (hno : NoCommonStable A B) : NoStable H := by
  let D := fractionRingDeriv (tateDiskDeriv p r)
  let P := H.map (algebraMap (TateDisk p r) (FractionRing (TateDisk p r)))
  let q := (algebraMap ℂ_[p] (FractionRing (TateDisk p r))) u⁻¹
  let t := (algebraMap ℂ_[p] (FractionRing (TateDisk p r))) v⁻¹
  intro W hW hW' hinv
  let action := fun y : Fin n → (FractionRing (TateDisk p r)) => (fun i => D (y i)) + P *ᵥ y
  have hfirst : ∀ {y : Fin n → (FractionRing (TateDisk p r))} {a : Fin n → (FractionRing (Polynomial (PadicResField p)))}, VecRed hα y a →
      VecRed hα (q • action y) (A *ᵥ a) := by
    intro y a hy
    have h₁ := hy.smul_deriv hu
    have h₂ := hA.mulVec hy
    rw [map_smul_matrix, Matrix.smul_mulVec] at h₂
    have hs := h₁.add h₂
    rw [zero_add, ← smul_add] at hs
    exact hs
  refine no_common_lifts hα W hW hW' A B ?_ ?_ hno
  · intro y hy a ha
    exact ⟨q • action y, W.smul_mem q (hinv _ hy), hfirst ha⟩
  · intro y hy a ha
    let z := q • action y
    have hz : z ∈ W := W.smul_mem q (hinv _ hy)
    have hza : VecRed hα z (A *ᵥ a) := hfirst ha
    have h₁ := hza.smul_deriv hv
    have h₂ := hA.mulVec (ha.smul_deriv hv)
    rw [map_smul_matrix, Matrix.mulVec_zero] at h₂
    have h₃ := hB.mulVec ha
    rw [map_smul_matrix, mul_inv, map_mul, map_shifted_square] at h₃
    refine ⟨t • action z + (q*t*(algebraMap (TateDisk p r) (FractionRing (TateDisk p r))) x) • y,
      W.add_mem (W.smul_mem t (hinv _ hz)) (W.smul_mem _ hy), ?_⟩
    have hs := (h₁.add h₂).add h₃
    rw [zero_add, zero_add] at hs
    change VecRed hα (t • ((fun i => D (z i)) + P *ᵥ z) + (q*t*(algebraMap (TateDisk p r) (FractionRing (TateDisk p r))) x) • y) _
    rw [split_second D P q t ((algebraMap (TateDisk p r) (FractionRing (TateDisk p r))) x) y z rfl]
    exact hs

end

theorem noStable_of_double_red {p n : ℕ} [Fact p.Prime] {r : PosReal}
    (G H : Matrix (Fin n) (Fin n) (TateDisk p r))
    (S : Fin n → ℂ_[p]) (hS : ∀ i, S i ≠ 0)
    (hshear : ∀ i j, H i j = (S i / S j) • G i j)
    (u v α : ℂ_[p]) (hu : 1 < ‖u‖) (hv : 1 < ‖v‖) (hα : ‖α‖ * r.1 = 1)
    (x : TateDisk p r)
    (A B : Matrix (Fin n) (Fin n) (FractionRing (Polynomial (PadicResField p))))
    (hA : DiskRed α hα (u⁻¹ • H) A)
    (hB : DiskRed α hα ((u*v)⁻¹ • (H*H + x • 1)) B)
    (hno : NoCommonStable A B) : NoStable G := by
  have hH := noStable_by_two_steps H u v α hu hv hα x A B hA hB hno
  let φ := algebraMap (TateDisk p r) (FractionRing (TateDisk p r))
  refine noStable_of_diagonal (fractionRingDeriv (tateDiskDeriv p r))
    (G.map φ) (H.map φ) S hS ?_ hH
  intro i j
  rw [Matrix.map_apply, hshear]
  exact map_smul_disk _ _

end Dwork.Birch
