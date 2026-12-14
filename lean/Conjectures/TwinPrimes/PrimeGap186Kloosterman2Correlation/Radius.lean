import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.RadiusDefs
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.RadiusBoost
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.OverFrob

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.Radius.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
# Descent of the minimal differential subspaces

The pivot matrix extends to the large disk by Frobenius. We then take the
preimage of the original differential space under the coefficient embedding.
One nonzero column of the pivot matrix suffices to show that this preimage
is nonzero, and the standard coordinate vectors detect whether it is full.
-/

noncomputable section

namespace Dwork.Birch

open scoped BigOperators Matrix

section

variable {p n d : ℕ} [Fact p.Prime] {r : PosReal}

private lemma unit_intertwined_formal (hr : 1 < r.1)
    (A : Matrix (Fin n) (Fin n) (TateDisk p r)) (I : Fin d → Fin n)
    (M : Matrix (Fin n) (Fin d) (OverconvergentField p))
    (hu : IsUnit (((A.map (ofTateDiskField (p := p) hr)) * M).submatrix I id).det)
    (he : M.map (frobOver p) = ((A.map (ofTateDiskField (p := p) hr)) * M) *
      (((A.map (ofTateDiskField (p := p) hr)) * M).submatrix I id)⁻¹) :
    ∀ i c, toFormalField p (M i c) ∈ Set.range (tateFracToFormal p (PosReal.pow r p)) := by
  let φ := toFormalField p
  let P := A.map (ofTateDiskField (p := p) hr) * M
  let Q := P.submatrix I id
  let R := A.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p)
    (TateDisk.toPowerSeries g)) * M.map φ
  have hP : P.map φ = R := by
    have hA : (A.map (ofTateDiskField (p := p) hr)).map φ =
        A.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p)
          (TateDisk.toPowerSeries g)) := by
      ext i j
      exact toFormalField_ofTateDiskField hr (A i j)
    dsimp only [P, R]
    rw [Matrix.map_mul, hA]
  have hQ : Q.map φ = R.submatrix I id := by rw [← hP]; rfl
  have hm : (Q.map φ) * (Q⁻¹.map φ) = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv Q hu]
    ext i j
    simp [Matrix.one_apply]
  refine boost_intertwined hr A I M ?_ ?_
  · change IsUnit (R.submatrix I id).det
    rw [← hQ]
    have hdet := (AlgHom.map_det φ Q).symm
    change IsUnit (φ.mapMatrix Q).det
    rw [hdet]
    exact hu.map φ
  · change (M.map φ).map (frobFormal p) = R * (R.submatrix I id)⁻¹
    have he' : (M.map φ).map (frobFormal p) = (M.map (frobOver p)).map φ := by
      ext i j
      exact (toFormalField_frobOver (M i j)).symm
    rw [he', he]
    change (P * Q⁻¹).map φ = R * (R.submatrix I id)⁻¹
    rw [Matrix.map_mul, hP, ← hQ, Matrix.inv_eq_right_inv hm]

private def toOver (p : ℕ) [Fact p.Prime] (hr : 1 < r.1) :
    FractionRing (TateDisk p r) →ₐ[ℂ_[p]] OverconvergentField p :=
  liftFractionAlgHom (ofTateDisk hr) (ofTateDisk_injective hr)

private lemma toOver_map (hr : 1 < r.1) (x : TateDisk p r) :
    toOver p hr (algebraMap (TateDisk p r) _ x) = ofTateDiskField (p := p) hr x :=
  liftFractionAlgHom_algebraMap (ofTateDisk hr) (ofTateDisk_injective hr) x

private lemma toOver_D (hr : 1 < r.1) (x : FractionRing (TateDisk p r)) :
    overconvergentFieldDeriv p (toOver p hr x) =
      toOver p hr (fractionRingDeriv (tateDiskDeriv p r) x) :=
  fractionRingDeriv_liftFractionAlgHom (D_R := tateDiskDeriv p r) (D_S := overconvergentDeriv p)
    (ofTateDisk hr) (ofTateDisk_injective hr) (overconvergentDeriv_ofTateDisk hr) x

private lemma toOver_formal (hr : 1 < r.1) (x : FractionRing (TateDisk p r)) :
    toFormalField p (toOver p hr x) = tateFracToFormal p r x := by
  obtain ⟨b, c, _, rfl⟩ := IsFractionRing.div_surjective (A := TateDisk p r) x
  simp only [map_div₀, toOver_map, toFormalField_ofTateDiskField, tateFracToFormal_algebraMap]

private lemma eq_top_of_mapped_vectors {K L : Type*} [Field K] [Field L]
    (φ : K →+* L) (W : Submodule L (Fin n → L))
    (hall : ∀ v : Fin n → K, φ ∘ v ∈ W) : W = ⊤ := by
  refine top_unique fun v _ => ?_
  have hsum : (∑ i, v i • (φ ∘ Pi.single i (1 : K))) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hsum]
  exact W.sum_mem fun i _ => W.smul_mem _ (hall _)

set_option maxHeartbeats 500000 in
private lemma top_of_disk_column
    (hr : 1 < r.1) (G : Matrix (Fin n) (Fin n) (TateDisk p r))
    (hno : NoStable G)
    (W : Submodule (OverconvergentField p) (Fin n → OverconvergentField p))
    (hW : ∀ v ∈ W, (fun i => overconvergentFieldDeriv p (v i) +
      (G.map (ofTateDiskField (p := p) hr) *ᵥ v) i) ∈ W)
    (x : Fin n → FractionRing (TateDisk p r)) (hx : x ≠ 0)
    (hcol : toOver p hr ∘ x ∈ W) : W = ⊤ := by
  let K := FractionRing (TateDisk p r)
  let φ := toOver p hr
  let f : (Fin n → K) →ₛₗ[φ.toRingHom] (Fin n → OverconvergentField p) := {
    toFun := fun v => φ ∘ v
    map_add' := fun _ _ => by ext; simp
    map_smul' := fun _ _ => by ext; simp }
  let V := W.comap f
  have hne : V ≠ ⊥ := by
    have h : x ∈ V := hcol
    intro heq
    rw [heq, Submodule.mem_bot] at h
    exact hx h
  have htop : V = ⊤ := by
    by_contra h
    refine hno V hne h ?_
    intro v hv
    change φ ∘ (fun i => fractionRingDeriv (tateDiskDeriv p r) (v i) +
      (G.map (algebraMap (TateDisk p r) K) *ᵥ v) i) ∈ W
    have hmem := hW (φ ∘ v) hv
    convert hmem using 1
    ext i
    simp only [φ, K, Function.comp_apply, toOver_D, Matrix.mulVec, dotProduct,
      Matrix.map_apply, map_add, map_sum, map_mul, toOver_map]
  refine eq_top_of_mapped_vectors φ.toRingHom W ?_
  have hall : ∀ v, v ∈ V := by rw [htop]; intro; trivial
  exact hall

end

theorem semisimple_of_no_stable {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {r_c : PosReal} (hr_c : 1 < r_c.1)
    (G : Matrix (Fin n) (Fin n) (TateDisk p (PosReal.pow r_c p)))
    (A_p : Matrix (Fin n) (Fin n) (TateDisk p r_c))
    (hAp0 : (A_p.map TateDisk.evalZero).det ≠ 0)
    (hFrob : ∀ i j, TateDisk.D (A_p i j) +
      (p : ℂ_[p]) • ∑ k, TateDisk.frob p (Fact.out : p.Prime).pos (G i k) * A_p k j =
      ∑ k, A_p i k * TateDisk.restrict (PosReal.le_pow hr_c.le (Fact.out : p.Prime).one_le)
        (G k j))
    (hno : NoStable G) :
    IsDiffSemisimple (DiffMod.ofMatrix (overconvergentFieldDeriv p)
      (-(G.map (ofTateDiskField (p := p)
        (PosReal.one_lt_pow hr_c (Fact.out : p.Prime).pos))))) := by
  have hp : p.Prime := Fact.out
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let hr₁ := PosReal.one_lt_pow hr_c hp.pos
  let A := A_p.map (ofTateDiskField (p := p) hr_c)
  have hA := unit_of_invertible_constant hr_c A_p hAp0
  refine semisimple_of_no_intertwined _ A (frobOver p) (p : ℂ_[p])
    deriv_frobOver hA (over_frob_ode hr_c G A_p hFrob) ?_
  intro W hne hW hF
  let d := Module.finrank (OverconvergentField p) W
  have hd : d ≠ 0 := fun h => hne (Submodule.finrank_eq_zero.mp h)
  let c : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
  obtain ⟨I, M, hcols, hsub, hrep⟩ := exists_pivot_basis_matrix W (d := d) rfl
  obtain ⟨hu, he⟩ := pivot_intertwined (frobOver p) A hA W hF I M hcols hsub hrep
  have hboost := unit_intertwined_formal hr_c A_p I M hu he
  let x := fun i => (hboost i c).choose
  have hx : toOver p hr₁ ∘ x = fun i => M i c := by
    ext i
    apply toFormalField_injective p
    rw [Function.comp_apply, toOver_formal]
    exact (hboost i c).choose_spec
  refine top_of_disk_column hr₁ G hno W hW x ?_ (hx.symm ▸ hcols c)
  intro h
  have hpiv : M (I c) c = 1 := by
    simpa using congrFun (congrFun hsub c) c
  have hz := congrFun hx (I c)
  rw [hpiv, h, Function.comp_apply, Pi.zero_apply, map_zero] at hz
  exact zero_ne_one hz

end Dwork.Birch
