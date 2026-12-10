import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.PrincipalActionCode
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.CompositeMotionRank
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.PrimeScalarLevel
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.FixedSquareRoots

section

open scoped BigOperators Classical MatrixGroups
open Matrix hiding mul_inv_rev

namespace BlomerPascadiResearch

variable (G X : Type*) [Group G] [Fintype X] [MulAction G X]

noncomputable def permutationHilbertAction : Representation ℂ G (EuclideanSpace ℂ X) where
  toFun g := {
    toFun := fun f => WithLp.toLp 2 (fun x => f (g⁻¹ • x))
    map_add' := by intro f u; ext x; rfl
    map_smul' := by intro a f; ext x; rfl }
  map_one' := by ext f x; change f ((1:G)⁻¹ • x)=f x; simp
  map_mul' g h := by ext f x; change f ((g*h)⁻¹ • x)=f (h⁻¹ • (g⁻¹ • x)); simp only [mul_inv_rev,mul_smul]

theorem permutation_hilbert_isometry (g : G) (f : EuclideanSpace ℂ X) : ‖permutationHilbertAction G X g f‖=‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp (MulAction.toPermHom G X g⁻¹) (fun x => ‖f x‖^2)

theorem permutation_hilbert_matrix [DecidableEq X] (g : G) (x y : X) :
    LinearMap.toMatrix (EuclideanSpace.basisFun X ℂ).toBasis (EuclideanSpace.basisFun X ℂ).toBasis
      (permutationHilbertAction G X g) x y = if g⁻¹ • x=y then 1 else 0 := by
  rw [LinearMap.toMatrix_apply]
  change (permutationHilbertAction G X g (EuclideanSpace.basisFun X ℂ y)) x=_
  rw [EuclideanSpace.basisFun_apply]
  change (EuclideanSpace.single y (1:ℂ)) (g⁻¹ • x)=_
  simp [PiLp.single_apply,eq_comm]

end BlomerPascadiResearch

end

section

open scoped BigOperators MatrixGroups Classical
open Matrix

namespace BlomerPascadiResearch

variable {R : Type*} [CommRing R]

noncomputable def ringActionMatrix [DecidableEq (RingLine R)] (g : SL(2, R)) :
    Matrix (RingLine R) (RingLine R) ℂ := (MulAction.toPermHom SL(2, R) (RingLine R) g).permMatrix ℂ

theorem ring_action_apply [Fintype (RingLine R)] [DecidableEq (RingLine R)] (g : SL(2, R))
    (f : RingLine R → ℂ) : ringActionMatrix g *ᵥ f = fun z => f (g • z) := Matrix.permMatrix_mulVec ..

theorem ring_action_mul [Fintype (RingLine R)] [DecidableEq (RingLine R)] (g h : SL(2, R)) :
    ringActionMatrix g * ringActionMatrix h = ringActionMatrix (h * g) := by
  simp only [ringActionMatrix, Matrix.permMatrix_mul, map_mul]

theorem ring_action_adjoint [DecidableEq (RingLine R)] (g : SL(2, R)) :
    (ringActionMatrix g).conjTranspose = ringActionMatrix g⁻¹ := by
  simp only [ringActionMatrix, Matrix.conjTranspose_permMatrix, map_inv]

theorem ring_inversion_adjoint [DecidableEq (RingLine R)] :
    (ringActionMatrix (ringInversion R)).conjTranspose = ringActionMatrix (ringInversion R) := by
  rw [ringActionMatrix, Matrix.conjTranspose_permMatrix]
  congr 1
  ext z
  change (ringInversion R)⁻¹ • z = ringInversion R • z
  apply (MulAction.toPerm (ringInversion R)).injective
  change ringInversion R • ((ringInversion R)⁻¹ • z) = ringInversion R • ringInversion R • z
  rw [smul_inv_smul, inversion_twice_action]

theorem sum_ring_affine {A : Type*} [AddCommMonoid A] [Fintype R] [Fintype (RingLine R)]
    (f : RingLine R → A) (hf : ∀ z, (¬∃ x, affineRingPoint x = z) → f z = 0) :
    (∑ z, f z) = ∑ x, f (affineRingPoint x) := by
  classical
  let s := (Finset.univ : Finset R).image affineRingPoint
  calc
    _ = ∑ z ∈ s, f z := (Finset.sum_subset (Finset.subset_univ s) (fun z _ h => hf z (fun ⟨x,hx⟩ =>
      h (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hx⟩)))).symm
    _ = _ := Finset.sum_image affine_ring_injective.injOn

theorem ring_lift_energy [Fintype R] [Fintype (RingLine R)] (f : R → ℂ) :
    (∑ z, ‖ringLift f z‖ ^ 2) = ∑ x, ‖f x‖ ^ 2 := by
  rw [sum_ring_affine (fun z => ‖ringLift f z‖ ^ 2) (fun z hz => by simp [ring_lift_outside f hz])]
  simp only [ring_lift_affine]

theorem ring_inversion_pairing [Fintype R] [DecidableEq R] [Fintype (RingLine R)] [DecidableEq (RingLine R)] (f g : R → ℂ) :
    ringLift f ⬝ᵥ (ringActionMatrix (ringInversion R) *ᵥ ringLift (fun x => g (-x))) =
      ∑ u : Rˣ, f (u : R) * g ((u⁻¹ : Rˣ) : R) := by
  classical
  rw [ring_action_apply]
  let W (x : R) := f x * ringLift (fun y => g (-y)) (ringInversion R • affineRingPoint x)
  have hchart : (∑ z : RingLine R, ringLift f z * ringLift (fun y => g (-y)) (ringInversion R • z)) = ∑ x, W x := by
    rw [sum_ring_affine _ (fun z hz => by rw [ring_lift_outside f hz, zero_mul])]
    simp only [W, ring_lift_affine]
  have hnon (x : R) (hx : ¬ IsUnit x) : W x = 0 := by
    dsimp only [W]
    rw [ring_lift_outside _ (inversion_nonunit_outside hx), mul_zero]
  have hunit (u : Rˣ) : W (u : R) = f u * g ((u⁻¹ : Rˣ) : R) := by
    simp only [W, inversion_unit_affine, ring_lift_affine, neg_neg]
  change (∑ z, ringLift f z * ringLift (fun y => g (-y)) (ringInversion R • z)) = _
  rw [hchart]
  symm
  calc
    _ = ∑ x ∈ Finset.univ.filter IsUnit, W x := by
      apply Finset.sum_bij (fun (u : Rˣ) _ => (u : R))
      · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u.isUnit⟩
      · intro u _ v _ he; exact Units.ext he
      · intro x hx; exact ⟨(Finset.mem_filter.mp hx).2.unit, Finset.mem_univ _, (Finset.mem_filter.mp hx).2.unit_spec⟩
      · intro u _; exact (hunit u).symm
    _ = _ := Finset.sum_subset (Finset.filter_subset ..) fun x hx hnx => hnon x
      (fun hu => hnx (Finset.mem_filter.mpr ⟨hx,hu⟩))

theorem frozen_all_projective {c : ℕ} [NeZero c] [Fintype (RingLine (ZMod c))] [DecidableEq (RingLine (ZMod c))]
    (s t : Finset ℕ) (a b : ℕ → ℂ) :
    (∑ m ∈ s, ∑ n ∈ t, a m * b n * frozenKernel c m n) =
      ringLift (packet s (fun m => (m : ZMod c)) a) ⬝ᵥ
        (ringActionMatrix (ringInversion (ZMod c)) *ᵥ ringLift (fun x => packet t (fun n => (n : ZMod c)) b (-x))) := by
  rw [ring_inversion_pairing, frozen_as_reciprocal_packets]

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

/-- An individual scalar level, including the degenerate words. The bound is uniform
in the square root of one attached to the scalar and in both coefficient functions. -/
theorem individual_scalar_level {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q d H : ℕ) [NeZero q] [NeZero d], Squarefree q →
      (¬ 2 ∣ q) → d.Coprime q → 0 < H → H ^ 2 ≤ d * q →
      ∀ (γ : ZMod d), γ ^ 2 = 1 → ∀ (a : ShiftTriple → ℂ) (w : ℤ → ℂ),
      (∀ t ∈ tripleBox H, ‖a t‖ ≤ 1) → (∀ r ∈ symmetricInterval H, ‖w r‖ ≤ 1) →
        (d : ℝ) * ‖scalarLevelSum q d H γ a w‖ ≤ C * ((d : ℝ) * q) ^ (15 / 8 + η) := by
  obtain ⟨C, hC, hrows⟩ := scalar_good_sum_fourth (show 0 < 4 * η by positivity)
  obtain ⟨V, hV, htau⟩ := Conjectures.Goldbach.LinnikK3EhOnly.BundledOutside.LinnikK3Outside.MinorDivisorBounds.divisor_card_le_rpow hη
  let K := max 1 C
  have hK : 1 ≤ K := le_max_left _ _
  have hCK : C ≤ K ^ 4 := (le_max_right _ _).trans (le_self_pow₀ hK (by decide : (4 : ℕ) ≠ 0))
  refine ⟨K + 54 + 54 * (V + 1), by positivity, ?_⟩
  intro q d H _ _ hq ho hcop hH hsq γ hγ a w ha hw
  let c : ℝ := (d : ℝ) * q
  let U : ℝ := c ^ (1 / 2 : ℝ)
  let R : ℝ := c ^ (15 / 8 + η)
  have hdN := Nat.pos_of_ne_zero (NeZero.ne d)
  have hqN := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdN
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqN
  have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hdc : (d : ℝ) ≤ c := le_mul_of_one_le_right hd0 hq1
  have hc1 : 1 ≤ c := hd1.trans hdc
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have hU0 : 0 ≤ U := Real.rpow_nonneg hc.le _
  have hR : 0 ≤ R := Real.rpow_nonneg hc.le _
  have hHU : (H : ℝ) ≤ U := by
    dsimp only [U]; rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by dsimp only [c]; exact_mod_cast hsq)
  have hI : ((symmetricInterval H).card : ℝ) ≤ 3 * H := by
    rw [centered_interval_card]; push_cast
    linarith [show (1 : ℝ) ≤ H by exact_mod_cast hH]
  have hnorm (s : Finset Quadruple) (hs : s ⊆ shiftBox H) :
      ‖∑ v ∈ s, mixedWordTerm q a w v‖ ≤ s.card := by
    simpa using norm_sum_le_card_times s (mixedWordTerm q a w) 1 (fun _ hv => mixed_word_norm_le ha hw (hs hv))
  change (d : ℝ) * _ ≤ (K + 54 + 54 * (V + 1)) * R
  by_cases hsmall : d ≤ H
  · let B := scalarBadSet d H γ
    have hB : B.card ≤ 2 * (symmetricInterval H).card ^ 2 * (2 * H / d + 1) := by
      apply level_degenerate_count d H γ hγ
      intro v hv
      obtain ⟨hbox, hbad, hsc⟩ := Finset.mem_filter.mp hv
      change ¬(v.2.1 ≠ 0 ∧ v.1 + v.2.2.1 ≠ 0) at hbad
      exact ⟨hbox, by tauto, hsc⟩
    have hquot : (2 * H / d + 1) * d ≤ 3 * H := by
      rw [Nat.add_mul, Nat.one_mul]
      have h := Nat.div_mul_le_self (2 * H) d
      omega
    have hB' : (d : ℝ) * B.card ≤ 54 * (H : ℝ) ^ 3 := by
      have hb : (B.card : ℝ) ≤ 2 * ((symmetricInterval H).card : ℝ) ^ 2 * ((2 * H / d + 1 : ℕ) : ℝ) := by exact_mod_cast hB
      have hquot' : ((2 * H / d + 1 : ℕ) : ℝ) * d ≤ 3 * H := by exact_mod_cast hquot
      calc
        _ ≤ (2 * ((symmetricInterval H).card : ℝ) ^ 2) * (((2 * H / d + 1 : ℕ) : ℝ) * d) := by
          simpa [mul_comm, mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left hb hd0
        _ ≤ (2 * (3 * (H : ℝ)) ^ 2) * (3 * H) := by gcongr
        _ = _ := by ring
    have hexp : c ^ (4 * η) * U ^ 11 * c ^ 2 = R ^ 4 := by
      dsimp only [U, R]
      rw [← Real.rpow_mul_natCast hc.le (1 / 2) 11, ← Real.rpow_natCast c 2,
        ← Real.rpow_add hc, ← Real.rpow_add hc, ← Real.rpow_mul_natCast hc.le (15 / 8 + η) 4]
      congr 1
      push_cast; ring
    have hgood : (d : ℝ) * ‖scalarGoodSum q d H γ a w‖ ≤ K * R := by
      apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (mul_nonneg (by linarith) hR)
      have hd49 : (d : ℝ) ^ 4 ≤ (d : ℝ) ^ 9 := pow_le_pow_right₀ hd1 (by decide)
      calc
        _ = (d : ℝ) ^ 4 * ‖scalarGoodSum q d H γ a w‖ ^ 4 := mul_pow ..
        _ ≤ (d : ℝ) ^ 9 * ‖scalarGoodSum q d H γ a w‖ ^ 4 := by gcongr
        _ ≤ _ := hrows q d H hq ho hcop hsmall hsq γ hγ a w ha hw
        _ ≤ K ^ 4 * c ^ (4 * η) * U ^ 11 * c ^ 2 := by change C * c ^ _ * _ * c ^ 2 ≤ _; gcongr
        _ = (K * R) ^ 4 := by rw [mul_pow K R 4, ← hexp]; ring
    have hH3 : (H : ℝ) ^ 3 ≤ R := by
      calc
        _ ≤ U ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hHU 3
        _ = c ^ (3 / 2 : ℝ) := by dsimp only [U]; rw [← Real.rpow_mul_natCast hc.le]; norm_num
        _ ≤ R := Real.rpow_le_rpow_of_exponent_le hc1 (by linarith)
    have hbad := mul_le_mul_of_nonneg_left (hnorm B (Finset.filter_subset ..)) hd0
    rw [scalar_level_split]
    have htri := mul_le_mul_of_nonneg_left (norm_add_le (scalarGoodSum q d H γ a w)
      (∑ v ∈ B, mixedWordTerm q a w v)) hd0
    rw [mul_add] at htri
    change _ ≤ (K + 54 + 54 * (V + 1)) * R
    linarith [mul_nonneg (show 0 ≤ 54 * (V + 1) by positivity) hR]
  · let D := ⌊V * c ^ η⌋₊
    let S := (shiftBox H).filter (scalarAt d γ)
    have hce : 1 ≤ c ^ η := Real.one_le_rpow hc1 hη.le
    have hD (n : ℕ) (hn : 0 < n) (hs : n ≤ H ^ 2) : n.divisors.card ≤ D := by
      apply Nat.le_floor
      exact (htau n hn).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by dsimp only [c]; exact_mod_cast hs.trans hsq) hη.le) hV.le)
    have hbig := large_scalar_level_count d H D (by omega) γ hγ S hD
      (fun _ hv => ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩)
    have hbig' : (S.card : ℝ) ≤ 18 * ((D : ℝ) + 1) * (symmetricInterval H).card := by exact_mod_cast hbig
    have hfloor : (D : ℝ) ≤ V * c ^ η := Nat.floor_le (by positivity)
    have hcoef : (D : ℝ) + 1 ≤ (V + 1) * c ^ η := by linarith
    have he : c * (c ^ η * U) ≤ R := by
      calc
        _ = c ^ (1 + (η + 1 / 2)) := by simp only [U, Real.rpow_add hc, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hc1 (by linarith)
    have h : (d : ℝ) * ‖scalarLevelSum q d H γ a w‖ ≤ 54 * (V + 1) * R := by
      calc
        _ ≤ (d : ℝ) * S.card := mul_le_mul_of_nonneg_left (hnorm S (Finset.filter_subset ..)) hd0
        _ ≤ c * (18 * (((V + 1) * c ^ η)) * (3 * U)) := by
          have hI' := hI.trans (mul_le_mul_of_nonneg_left hHU (by norm_num : (0 : ℝ) ≤ 3))
          apply mul_le_mul hdc _ (Nat.cast_nonneg _) hc.le
          exact hbig'.trans (by gcongr)
        _ = (54 * (V + 1)) * (c * (c ^ η * U)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
    linarith [mul_nonneg (show 0 ≤ K + 54 by linarith) hR]

end BlomerPascadiResearch

end
