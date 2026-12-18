import Conjectures.Erdos.P269.Part39
noncomputable section
/- Inlined local module OrdinaryWallHinge. -/
section


/-! Near an ordinary wall the weighted clock minimum is one affine piece plus one hinge. -/

namespace Erdos269Proof

open Filter Topology
open scoped Topology

theorem ordinaryWall_weightedMinimum_hinge {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (prime : ι → ℝ) (phase : ι → V →L[ℝ] ℝ)
    (before after : List ι) (p q : ι) (x₀ : V)
    (hn : (before ++ p :: q :: after).Nodup)
    (hbefore : before.Pairwise fun i j => phase i x₀ < phase j x₀)
    (hafter : after.Pairwise fun i j => phase i x₀ < phase j x₀)
    (hfront : ∀ i ∈ before, phase i x₀ < phase p x₀)
    (hback : ∀ i ∈ after, phase p x₀ < phase i x₀)
    (htie : phase p x₀ = phase q x₀) :
    ∀ᶠ x in 𝓝 x₀,
      forcingWeightedMinimum prime (fun i => phase i x) (before ++ p :: q :: after).toFinset =
        clockOrderFunctional prime phase (before ++ p :: q :: after) x -
          ((prime p - 1) * (prime q - 1) * (after.map prime).prod) *
            max 0 ((phase p - phase q) x) := by
  filter_upwards [ordinaryWall_weightedMinimum_near_tied_pair prime phase before after p q x₀
    hn hbefore hafter hfront hback htie] with x hx
  dsimp only at hx
  by_cases h : phase p x ≤ phase q x
  · rw [hx.1 h, sub_apply, max_eq_left (sub_nonpos.mpr h), mul_zero, sub_zero]
  · have h' := (le_of_not_ge h : phase q x ≤ phase p x)
    rw [hx.2 h', max_eq_right (show 0 ≤ (phase p - phase q) x from sub_nonneg.mpr h')]
    have hi := congrArg (fun a : V →L[ℝ] ℝ => a x)
      (clockOrderFunctional_adjacent_jump prime phase before after p q)
    simp only [sub_apply, smul_apply, smul_eq_mul] at hi
    rw [sub_apply]
    linarith only [hi]

theorem max_zero_mul_eq_linear_add_abs_hinge (u t : ℝ) :
    max 0 (t * u) = min 0 u * t + |u| * max 0 t := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 t with ht | ht
  · rw [max_eq_right (mul_nonneg ht hu), min_eq_left hu, abs_of_nonneg hu,
      max_eq_right ht, zero_mul, zero_add, mul_comm]
  · rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg ht hu), min_eq_left hu, abs_of_nonneg hu,
      max_eq_left ht, zero_mul, mul_zero, zero_add]
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos ht hu), min_eq_right hu, abs_of_nonpos hu,
      max_eq_right ht]
    ring
  · rw [max_eq_right (mul_nonneg_of_nonpos_of_nonpos ht hu), min_eq_right hu, abs_of_nonpos hu,
      max_eq_left ht, mul_zero, add_zero, mul_comm]

theorem ordinaryWall_weightedMinimum_line_hinge {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (prime : ι → ℝ) (phase : ι → V →L[ℝ] ℝ)
    (before after : List ι) (p q : ι) (x₀ v : V)
    (hn : (before ++ p :: q :: after).Nodup)
    (hbefore : before.Pairwise fun i j => phase i x₀ < phase j x₀)
    (hafter : after.Pairwise fun i j => phase i x₀ < phase j x₀)
    (hfront : ∀ i ∈ before, phase i x₀ < phase p x₀)
    (hback : ∀ i ∈ after, phase p x₀ < phase i x₀)
    (htie : phase p x₀ = phase q x₀) :
    ∃ m : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      forcingWeightedMinimum prime (fun i => phase i (x₀ + t • v)) (before ++ p :: q :: after).toFinset =
        forcingWeightedMinimum prime (fun i => phase i x₀) (before ++ p :: q :: after).toFinset + m * t -
          (((prime p - 1) * (prime q - 1) * (after.map prime).prod) * |(phase p - phase q) v|) *
            max 0 t := by
  let W := (prime p - 1) * (prime q - 1) * (after.map prime).prod
  let δ := (phase p - phase q) v
  let F := clockOrderFunctional prime phase (before ++ p :: q :: after)
  refine ⟨F v - W * min 0 δ, ?_⟩
  have hnear := ordinaryWall_weightedMinimum_hinge prime phase before after p q x₀
    hn hbefore hafter hfront hback htie
  have h₀ : forcingWeightedMinimum prime (fun i => phase i x₀) (before ++ p :: q :: after).toFinset =
      F x₀ := by
    have hh := hnear.self_of_nhds
    simpa only [sub_apply, htie, sub_self, max_self, mul_zero, sub_zero] using hh
  have hcont : Continuous (fun t : ℝ => x₀ + t • v) :=
    (continuous_const : Continuous fun _ : ℝ => x₀).add (continuous_id.smul continuous_const)
  have hline : Tendsto (fun t : ℝ => x₀ + t • v) (𝓝 0) (𝓝 x₀) := by
    simpa only [ContinuousAt, zero_smul, add_zero] using (hcont.continuousAt (x := (0 : ℝ)))
  filter_upwards [hline.eventually hnear] with t ht
  rw [ht, h₀]
  change F (x₀ + t • v) - W * max 0 ((phase p - phase q) (x₀ + t • v)) = _
  have hδ : (phase p - phase q) x₀ = 0 := by simp [htie]
  have hell : (phase p - phase q) (x₀ + t • v) = t * δ := by
    simp only [δ, map_add, map_smul, smul_eq_mul, hδ, zero_add]
  rw [hell, max_zero_mul_eq_linear_add_abs_hinge]
  simp only [map_add, map_smul, smul_eq_mul]
  change _ = F x₀ + (F v - W * min 0 δ) * t - (W * |δ|) * max 0 t
  ring

end Erdos269Proof

end

/- Inlined local module OrdinaryWallSlopeJump. -/
section



/-! The transverse slope-jump coefficient on the ordinary wall is its prime sign density. -/

namespace Erdos269Proof

open Filter
open scoped Topology

theorem hinge_coefficient_eq_of_eventually {x m n c d : ℝ}
    (h : ∀ᶠ t in 𝓝 x, m * (t - x) + c * max 0 (t - x) =
      n * (t - x) + d * max 0 (t - x)) : c = d := by
  obtain ⟨r, hr, hneigh⟩ := Metric.eventually_nhds_iff.mp h
  have hminus : (x - r / 2) - x < 0 := by linarith
  have hplus : 0 < (x + r / 2) - x := by linarith
  have hl := hneigh (y := x - r / 2) (by rw [Real.dist_eq, abs_of_neg hminus]; linarith)
  rw [max_eq_left hminus.le, mul_zero, mul_zero, add_zero, add_zero] at hl
  have hmn : m = n := mul_right_cancel₀ (ne_of_lt hminus) hl
  have hu := hneigh (y := x + r / 2) (by rw [Real.dist_eq, abs_of_pos hplus]; linarith)
  rw [hmn, max_eq_right hplus.le, add_right_inj] at hu
  exact mul_right_cancel₀ (ne_of_gt hplus) hu

theorem ordinaryWall_weightedSlopeJump {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (prime : ι → ℝ) (phase : ι → V →L[ℝ] ℝ)
    (before after : List ι) (p q : ι) (x₀ v : V)
    (hn : (before ++ p :: q :: after).Nodup)
    (hbefore : before.Pairwise fun i j => phase i x₀ < phase j x₀)
    (hafter : after.Pairwise fun i j => phase i x₀ < phase j x₀)
    (hfront : ∀ i ∈ before, phase i x₀ < phase p x₀)
    (hback : ∀ i ∈ after, phase p x₀ < phase i x₀)
    (htie : phase p x₀ = phase q x₀) :
    forcingWeightedSlopeJump (before ++ p :: q :: after).toFinset prime
      (fun i => phase i v) (fun i => phase i x₀) 0 =
      -(((prime p - 1) * (prime q - 1) * (after.map prime).prod) * |(phase p - phase q) v|) := by
  let s := (before ++ p :: q :: after).toFinset
  obtain ⟨m, hm⟩ := forcingWeightedMinimum_eventually_hinge s prime (fun i => phase i v)
    (fun i => phase i x₀) 0
  obtain ⟨n, hn'⟩ := ordinaryWall_weightedMinimum_line_hinge prime phase before after p q x₀ v
    hn hbefore hafter hfront hback htie
  apply hinge_coefficient_eq_of_eventually (x := 0) (m := m) (n := n)
  filter_upwards [hm, hn'] with t h₁ h₂
  have hphase (i : ι) : phase i (x₀ + t • v) = phase i v * t + phase i x₀ := by
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  simp only [mul_zero, zero_add, sub_zero] at h₁ ⊢
  simp_rw [hphase] at h₂
  change forcingWeightedMinimum prime (fun i => phase i v * t + phase i x₀) s = _ at h₂
  linear_combination h₂ - h₁

end Erdos269Proof

end

/- Inlined local module WallSymbolChart. -/
section




/-! Exact rational chart coordinates and determinant weights from integral ray data. -/

namespace Erdos269Proof

open Matrix

theorem wall_chart_rational_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (b : ι → ℤ) (x : ι → ℝ)
    (hsolve : (A.map (Int.castRingHom ℝ)) *ᵥ x = fun j => (b j : ℝ))
    (hdet : A.det ≠ 0) {H : ℝ}
    (hA : ∀ i j, |(A i j : ℝ)| ≤ H) (hb : ∀ i, |(b i : ℝ)| ≤ H) :
    ∃ q : ι → ℚ, (∀ i, (q i : ℝ) = x i) ∧
      (∀ i, (q i).den ∣ A.det.natAbs) ∧
      ((A.det.natAbs : ℕ) : ℝ) ≤ (Nat.factorial (Fintype.card ι) : ℝ) * H ^ Fintype.card ι ∧
      (∀ i, |(q i : ℝ)| ≤ (Nat.factorial (Fintype.card ι) : ℝ) * H ^ Fintype.card ι) := by
  let q (i : ι) : ℚ := Rat.divInt (Matrix.cramer A b i) A.det
  let AR := A.map (Int.castRingHom ℝ)
  let bR (i : ι) : ℝ := b i
  have hsolve' : AR *ᵥ x = bR := hsolve
  have hcramer : Matrix.cramer AR bR = AR.det • x := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← hsolve', Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hAR : AR.det = (A.det : ℝ) := ((Int.castRingHom ℝ).map_det A).symm
  have hcast (i : ι) : (q i : ℝ) = x i := by
    have hmap : Matrix.cramer AR bR i = (Matrix.cramer A b i : ℝ) := by
      rw [Matrix.cramer_apply, Matrix.cramer_apply]
      have heq : AR.updateCol i bR = (A.updateCol i b).map (Int.castRingHom ℝ) := by
        ext a c
        by_cases hc : c = i <;> simp [AR, bR, Matrix.updateCol, hc]
      rw [heq]
      exact ((Int.castRingHom ℝ).map_det (A.updateCol i b)).symm
    have he := congrFun hcramer i
    simp only [hmap, hAR, Pi.smul_apply, smul_eq_mul] at he
    have hdetR : ((A.det : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hdet
    dsimp [q]
    rw [Rat.cast_divInt, div_eq_iff hdetR]
    simpa only [mul_comm] using he
  have hden (i : ι) : (q i).den ∣ A.det.natAbs := by
    have hd : ((q i).den : ℤ) ∣ A.det := Rat.den_dvd _ _
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  have hD : ((A.det.natAbs : ℕ) : ℝ) ≤ (Nat.factorial (Fintype.card ι) : ℝ) * H ^ Fintype.card ι := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← hAR]
    simpa only [AbsoluteValue.abs_apply, nsmul_eq_mul] using
      (Matrix.det_le (A := AR) (abv := AbsoluteValue.abs) hA)
  refine ⟨q, hcast, hden, hD, ?_⟩
  intro i
  rw [hcast i]
  have hdet' : 1 ≤ |AR.det| := integer_matrix_det_abs_lower A hdet
  simpa only [div_one] using
    (source_cramer_coordinate_bound AR bR x hsolve' (by norm_num : (0 : ℝ) < 1) hdet' hA hb i)

noncomputable def wallDeterminantWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ℤ) (A : Matrix ι ι ℚ) : ℚ :=
  (z : ℚ) * |A.det|

theorem wallDeterminantWeight_integer_clear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ℤ) (A : Matrix ι ι ℚ) (N : Matrix ι ι ℤ) {D : ℕ} (hD : 0 < D)
    (hA : ∀ i j, (D : ℚ) * A i j = (N i j : ℚ)) :
    (D : ℚ) ^ Fintype.card ι * wallDeterminantWeight z A = ((z * |N.det| : ℤ) : ℚ) := by
  have hm : (D : ℚ) • A = N.map (Int.castRingHom ℚ) := by
    ext i j
    exact hA i j
  have hd : (D : ℚ) ^ Fintype.card ι * A.det = (N.det : ℚ) := by
    rw [← Matrix.det_smul, hm]
    exact ((Int.castRingHom ℚ).map_det N).symm
  have hn : 0 ≤ (D : ℚ) ^ Fintype.card ι := by positivity
  rw [wallDeterminantWeight, Int.cast_mul, Int.cast_abs, ← hd, abs_mul, abs_of_nonneg hn]
  ring

theorem wallDeterminantWeight_height {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ℤ) (A : Matrix ι ι ℚ) (N : Matrix ι ι ℤ) {D : ℕ} (hD : 0 < D)
    (hclear : ∀ i j, (D : ℚ) * A i j = (N i j : ℚ))
    {H B : ℝ} (hA : ∀ i j, |(A i j : ℝ)| ≤ H) (hz : |(z : ℝ)| ≤ B) :
    (wallDeterminantWeight z A).den ∣ D ^ Fintype.card ι ∧
      |(wallDeterminantWeight z A : ℝ)| ≤ B * (Nat.factorial (Fintype.card ι) : ℝ) * H ^ Fintype.card ι := by
  constructor
  · have hk : (((D ^ Fintype.card ι : ℕ) : ℤ) : ℚ) ≠ 0 := by positivity
    have he : wallDeterminantWeight z A = Rat.divInt (z * |N.det|) ((D ^ Fintype.card ι : ℕ) : ℤ) := by
      rw [Rat.divInt_eq_div, eq_div_iff hk, Int.cast_natCast, Nat.cast_pow]
      rw [mul_comm]
      exact wallDeterminantWeight_integer_clear z A N hD hclear
    rw [he, ← Int.natCast_dvd_natCast]
    exact Rat.den_dvd _ _
  · have ha : |((A.det : ℚ) : ℝ)| ≤ (Nat.factorial (Fintype.card ι) : ℝ) * H ^ Fintype.card ι := by
      change |Rat.castHom ℝ A.det| ≤ _
      rw [(Rat.castHom ℝ).map_det]
      change |(A.map (Rat.castHom ℝ)).det| ≤ _
      simpa only [AbsoluteValue.abs_apply, nsmul_eq_mul] using
        (Matrix.det_le (A := A.map (Rat.castHom ℝ)) (abv := AbsoluteValue.abs) hA)
    rw [wallDeterminantWeight, Rat.cast_mul, Rat.cast_intCast, Rat.cast_abs, abs_mul, abs_abs,
      mul_assoc]
    exact mul_le_mul hz ha (abs_nonneg _) ((abs_nonneg (z : ℝ)).trans hz)

end Erdos269Proof

end

/- Inlined local module SignDensityWallWeights. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! The ordinary clock block has a common jump and Haar factor in its rational coordinates. -/
namespace Erdos269Proof

open MeasureTheory Matrix

theorem pullingTopFaceWeight_eq_rational_determinant {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    {n d : ℕ} (ray : Fin n → V) (b : Module.Basis (Fin d) ℝ V) (μ : Measure V)
    (S : pullingTopFaces ray d) (coord : Matrix (Fin d) (Fin d) ℚ)
    (hcoord : ∀ i j, b.repr
      (pullingFaceRayList ray S.val (Fin.cast (pullingTopFace_card ray S).symm j)) i =
      (coord i j : ℝ)) :
    pullingTopFaceWeight ray b μ S = coneHaarConversion b μ * ((|coord.det| : ℚ) : ℝ) := by
  let e := finCongr (pullingTopFace_card ray S).symm
  rw [pullingTopFaceWeight, pullingTopFaceBasis, Module.Basis.det_reindex]
  have hmat : b.toMatrix (pullingFaceRayList ray S.val ∘ e) = coord.map (Rat.castHom ℝ) := by
    ext i j
    exact hcoord i j
  have hdet : (coord.map (Rat.castHom ℝ)).det = (coord.det : ℝ) :=
    ((Rat.castHom ℝ).map_det coord).symm
  rw [Module.Basis.det_apply, hmat, hdet, ← Rat.cast_abs]

private theorem forcingCoincidentJump_pair_eq_of_order_jump {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prime a : ι → ℝ) {p q : ι} (hpq : p ≠ q) :
    forcingCoincidentJump {p, q} prime a = -((prime p - 1) * (prime q - 1) * |a p - a q|) := by
  let phase (i : ι) : ℝ →L[ℝ] ℝ := a i • ContinuousLinearMap.id ℝ ℝ
  have h := ordinaryWall_weightedSlopeJump prime phase [] [] p q (0 : ℝ) (1 : ℝ)
    (by simp [hpq]) (by simp) (by simp) (by simp) (by simp) (by simp)
  simpa [forcingCoincidentJump, phase, smul_eq_mul] using h

theorem forcingCoincidentJump_pair_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prime : ι → ℕ) (hprime : ∀ i, (prime i).Prime) (a : ι → ℝ)
    {p q : ι} (htrans : a p ≠ a q) :
    forcingCoincidentJump {p, q} (fun i => (prime i : ℝ)) a ≠ 0 := by
  have hpq : p ≠ q := fun h => htrans (congrArg a h)
  rw [forcingCoincidentJump_pair_eq_of_order_jump _ a hpq]
  have hp : (2 : ℝ) ≤ prime p := by exact_mod_cast (hprime p).two_le
  have hq : (2 : ℝ) ≤ prime q := by exact_mod_cast (hprime q).two_le
  exact neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (by linarith) (by linarith)) (abs_ne_zero.mpr (sub_ne_zero.mpr htrans)))

end Erdos269Proof

end

/- Inlined local module SignDensityClockBlock. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The actual block coefficients and cone distributions in the intrinsic clock slice. -/
namespace Erdos269Proof

open MeasureTheory MeasureTheory.Measure
open scoped Distributions

section ClockBlock

variable {r d : ℕ} {E : Type*} [NormedAddCommGroup E] [wallNormed : NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {u : EuclideanSpace ℝ (Fin r)}
  {ref : Fin r} {split : clockReferenceSection W ref ≃L[ℝ] E × ℝ} {s : Finset (Fin r)}
  {H : ℝ} (D : WeightedMinClockRosterData W u ref split s H)
  (hu : u ∈ W) (hs : ∀ i, 0 < u i) (base : Module.Basis (Fin d) ℝ E)
  (μ : Measure E) (prime : Fin r → ℕ)














noncomputable def weightedMinClockCellPrimeProduct (k : (Erdos269Proof.WeightedMinClockBlocks W u ref split s))
    (sign : WeightedMinClockCellIndices D k) : ℕ :=
  ∏ i ∈ s.filter (fun i => i ∈ wallCoordinateActive ((Erdos269Proof.WeightedMinClockWallSlice W u ref split s (D.pair (k)))) ∧
    0 < wallCoordinateSign sign i), prime i

noncomputable def weightedMinClockRationalConeWeight
    (coordinate : WeightedMinClockCones D d × Fin d → Fin d → ℚ)
    (c : WeightedMinClockCones D d) : ℚ :=
  wallDeterminantWeight (weightedMinClockCellPrimeProduct D prime c.1 c.2.1 : ℤ)
    (Matrix.of fun i j => coordinate (c, j) i)

noncomputable def weightedMinClockWallCommonScale (k : (Erdos269Proof.WeightedMinClockBlocks W u ref split s)) : ℝ :=
  ((Erdos269Proof.forcingCoincidentJump (Erdos269Proof.wallBlockLabels s (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) (Subtype.val (Sigma.fst (k))) (Subtype.val (Sigma.snd (k)))) (fun i => (prime i : ℝ)) (Erdos269Proof.clockGraphSlope W u ref split))) * coneHaarConversion ((Erdos269Proof.weightedMinClockSliceBasis D hu hs base (k))) ((Erdos269Proof.clockWallGraphHaar W u ref split (Erdos269Proof.WeightedMinClockBlockPair.p (D.pair (k))) (Erdos269Proof.WeightedMinClockBlockPair.q (D.pair (k))) hu hs (Erdos269Proof.WeightedMinClockBlockPair.transverse (D.pair (k))) μ))

theorem weightedMinClockConeWeight_eq_common_factor
    (coordinate : WeightedMinClockCones D d × Fin d → Fin d → ℚ)
    (c : WeightedMinClockCones D d)
    (hcoordinate : ∀ i j, ((Erdos269Proof.weightedMinClockSliceBasis D hu hs base (c.1))).repr (weightedMinClockIntrinsicRay D c j) i =
      (coordinate (c, j) i : ℝ)) :
    (Erdos269Proof.weightedMinClockConeWeight D hu hs base μ (fun i => (prime i : ℝ))) c = weightedMinClockWallCommonScale D hu hs base μ prime c.1 *
      (weightedMinClockRationalConeWeight D prime coordinate c : ℝ) := by
  have hcast : (weightedMinClockCellPrimeProduct D prime c.1 c.2.1 : ℝ) =
      ∏ i ∈ s.filter (fun i => i ∈ wallCoordinateActive ((Erdos269Proof.WeightedMinClockWallSlice W u ref split s (D.pair (c.1)))) ∧
        0 < wallCoordinateSign c.2.1 i), (prime i : ℝ) := by
    rw [weightedMinClockCellPrimeProduct, Nat.cast_prod]
  have hdet := pullingTopFaceWeight_eq_rational_determinant (D.cell c.1 c.2.1).ray
    ((Erdos269Proof.weightedMinClockSliceBasis D hu hs base (c.1))) ((Erdos269Proof.clockWallGraphHaar W u ref split (Erdos269Proof.WeightedMinClockBlockPair.p (D.pair (c.1))) (Erdos269Proof.WeightedMinClockBlockPair.q (D.pair (c.1))) hu hs (Erdos269Proof.WeightedMinClockBlockPair.transverse (D.pair (c.1))) μ)) c.2.2 (Matrix.of fun i j => coordinate (c, j) i)
    hcoordinate
  unfold weightedMinClockConeWeight weightedMinClockCellJump weightedMinClockRationalConeWeight
    weightedMinClockWallCommonScale
  dsimp only
  rw [hdet, wallDeterminantWeight, Rat.cast_mul, Rat.cast_intCast, Int.cast_natCast, hcast]
  ring

private theorem intrinsicConeDistribution_cast {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    {n l : ℕ} (h : n = l) (ray : Fin n → V) :
    simplicialConeDistribution 0 (ray ∘ Fin.cast h.symm) = simplicialConeDistribution 0 ray := by
  subst l
  rfl


theorem weightedMinClockBlock_intrinsic_cone_sum [IsAddHaarMeasure μ]
    (k : WeightedMinClockBlocks W u ref split s) :
    let slice := WeightedMinClockWallSlice W u ref split s (D.pair k)
    let sliceHaar : Measure slice :=
      clockWallGraphHaar W u ref split (D.pair k).p (D.pair k).q hu hs
        (D.pair k).transverse μ
    let cones : 𝓓'((⊤ : TopologicalSpace.Opens slice), ℝ) :=
      ∑ c : WeightedMinClockFaces D d k,
        weightedMinClockConeWeight D hu hs base μ (fun i => (prime i : ℝ)) ⟨k, c⟩ •
          (@simplicialConeDistribution slice _ _ _ _ d 0
            (weightedMinClockIntrinsicRay D (d := d) ⟨k, c⟩))
    let jump : ℝ :=
      forcingCoincidentJump
        (wallBlockLabels s (clockGraphSlope W u ref split) (clockGraphOffset W u ref split)
          k.1.val k.2.val) (fun i => (prime i : ℝ)) (clockGraphSlope W u ref split)
    let density : 𝓓'((⊤ : TopologicalSpace.Opens slice), ℝ) :=
      Distribution.ofFun ⊤ (primeSignProduct s prime (wallCoordinateForm slice)) sliceHaar ⊤
    @Eq (𝓓'((⊤ : TopologicalSpace.Opens slice), ℝ)) cones (jump • density) := by
  classical
  intro slice sliceHaar cones jump density
  let : IsAddHaarMeasure sliceHaar :=
    clockWallGraphHaar_isAddHaarMeasure W u ref split (D.pair k).p (D.pair k).q
      hu hs (D.pair k).transverse μ
  have hdensity := primeSignProduct_coordinate_slice_eq_pulling_sum slice s prime sliceHaar
    (weightedMinClockSliceBasis D hu hs base k) (fun sign => (D.cell k sign).n)
    (fun sign => (D.cell k sign).ray) (fun sign => (D.cell k sign).section_pos)
    (fun sign => (D.cell k sign).hull_eq)
  dsimp only [cones, jump, density]
  rw [hdensity, Fintype.sum_sigma, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro sign _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro S _
  have hc : simplicialConeDistribution 0 (weightedMinClockIntrinsicRay D (d := d) ⟨k, sign, S⟩) =
      simplicialConeDistribution 0 (pullingFaceRayList (D.cell k sign).ray S.val) :=
    intrinsicConeDistribution_cast (pullingTopFace_card (D.cell k sign).ray S) _
  rw [hc, weightedMinClockConeWeight, weightedMinClockCellJump, smul_smul]
  dsimp only
  rw [mul_assoc]

end ClockBlock

end Erdos269Proof

end

/- Inlined local module OrdinaryWallClockTargetScale. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The roster's exact target coefficient equals the signed intrinsic Haar-jump scale. -/
namespace Erdos269Proof

open MeasureTheory



section TargetScale

variable {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
  (ref p q : Fin r) (hwall : clockWallTargetForm W u ref p q ≠ 0)







variable {d : ℕ} {H : ℝ} {s : Finset (Fin r)} (hp : p ∈ s) (hq : q ∈ s)
  (hu : u ∈ W) (hs : ∀ i, 0 < u i)




/-- The canonical pair ordering makes the intrinsic basis and Haar in the roster literally the target ones. -/
theorem weightedMinClockWallCommonScale_target
    (D : WeightedMinClockRosterData (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref
      (clockWallTargetSplit W u ref p q hwall) s H)
    (basis : Module.Basis (Fin d) ℝ (coordinateZeroSubspace W {p,q}))
    (hpq : p ≠ q) (prime : Fin r → ℕ)
    (hpick : (WeightedMinClockBlockPair.p (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (W := W) (u := u) (ref := ref) (split := clockWallTargetSplit W u ref p q hwall) (s := s) (k := clockWallTargetBlockIndex W u ref p q hwall s hp hq)
        (WeightedMinClockRosterData.pair (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) D (clockWallTargetBlockIndex W u ref p q hwall s hp hq))) = p) (hqick : (WeightedMinClockBlockPair.q (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (W := W) (u := u) (ref := ref) (split := clockWallTargetSplit W u ref p q hwall) (s := s) (k := clockWallTargetBlockIndex W u ref p q hwall s hp hq)
        (WeightedMinClockRosterData.pair (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) D (clockWallTargetBlockIndex W u ref p q hwall s hp hq))) = q)
    (hlabels :
      @wallBlockLabels (Fin r) (clockWallTargetBase W u ref p q) _
      (clockReferenceWallNormedSpace W u ref p q) s (clockWallTargetSlope W u ref p q hwall)
        (clockWallTargetOffset W u ref p q hwall) 0
        (clockWallTargetOffset W u ref p q hwall p) = {p, q}) :
    let ν := clockWallGraphHaar (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) p q hu hs
      (clockWallTargetSplit_transverse W u ref p q hwall) (@volume (clockWallTargetBase W u ref p q) _)
    weightedMinClockWallCommonScale (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (d := d) D hu hs (basis.map (clockWallTargetSliceEquiv W u ref p q hu hs).toLinearEquiv) (@volume (clockWallTargetBase W u ref p q) _) prime (clockWallTargetBlockIndex W u ref p q hwall s hp hq) =
      -(coneHaarConversion basis ν * clockWallTargetJump W u ref p q prime) := by
  dsimp only
  unfold weightedMinClockWallCommonScale weightedMinClockSliceBasis
  have hlabels' : @wallBlockLabels (Fin r) (clockWallTargetBase W u ref p q) _
      (clockReferenceWallNormedSpace W u ref p q) s (clockWallTargetSlope W u ref p q hwall) (clockWallTargetOffset W u ref p q hwall) (clockWallTargetBlockIndex W u ref p q hwall s hp hq).1.val (clockWallTargetBlockIndex W u ref p q hwall s hp hq).2.val = {p, q} := hlabels
  rw [hlabels', clockWallTargetCoincidentJump_eq W u ref p q hwall hpq prime]
  have hconvert (P : WeightedMinClockBlockPair (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) s (clockWallTargetBlockIndex W u ref p q hwall s hp hq))
      (hp' : (WeightedMinClockBlockPair.p (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (W := W) (u := u) (ref := ref) (split := clockWallTargetSplit W u ref p q hwall) (s := s) (k := clockWallTargetBlockIndex W u ref p q hwall s hp hq) P) = p) (hq' : (WeightedMinClockBlockPair.q (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (W := W) (u := u) (ref := ref) (split := clockWallTargetSplit W u ref p q hwall) (s := s) (k := clockWallTargetBlockIndex W u ref p q hwall s hp hq) P) = q) :
      coneHaarConversion ((basis.map (clockWallTargetSliceEquiv W u ref p q hu hs).toLinearEquiv).map
        (clockWallGraphBaseEquiv (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) (WeightedMinClockBlockPair.p (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (W := W) (u := u) (ref := ref) (split := clockWallTargetSplit W u ref p q hwall) (s := s) (k := clockWallTargetBlockIndex W u ref p q hwall s hp hq) P) (WeightedMinClockBlockPair.q (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (W := W) (u := u) (ref := ref) (split := clockWallTargetSplit W u ref p q hwall) (s := s) (k := clockWallTargetBlockIndex W u ref p q hwall s hp hq) P) hu hs (WeightedMinClockBlockPair.transverse (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (W := W) (u := u) (ref := ref) (split := clockWallTargetSplit W u ref p q hwall) (s := s) (k := clockWallTargetBlockIndex W u ref p q hwall s hp hq) P)).symm.toLinearEquiv)
        (clockWallGraphHaar (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) (WeightedMinClockBlockPair.p (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (W := W) (u := u) (ref := ref) (split := clockWallTargetSplit W u ref p q hwall) (s := s) (k := clockWallTargetBlockIndex W u ref p q hwall s hp hq) P) (WeightedMinClockBlockPair.q (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (W := W) (u := u) (ref := ref) (split := clockWallTargetSplit W u ref p q hwall) (s := s) (k := clockWallTargetBlockIndex W u ref p q hwall s hp hq) P) hu hs (WeightedMinClockBlockPair.transverse (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (W := W) (u := u) (ref := ref) (split := clockWallTargetSplit W u ref p q hwall) (s := s) (k := clockWallTargetBlockIndex W u ref p q hwall s hp hq) P) (@volume (clockWallTargetBase W u ref p q) _)) =
      coneHaarConversion basis (clockWallGraphHaar (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) p q hu hs
        (clockWallTargetSplit_transverse W u ref p q hwall) (@volume (clockWallTargetBase W u ref p q) _)) := by
    obtain ⟨p', q', _, _, _, _, htrans, _⟩ := P
    change p' = p at hp'
    change q' = q at hq'
    subst p'
    subst q'
    change coneHaarConversion ((basis.map (clockWallTargetSliceEquiv W u ref p q hu hs).toLinearEquiv).map
      (clockWallGraphBaseEquiv (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) p q hu hs htrans).symm.toLinearEquiv)
      (clockWallGraphHaar (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) p q hu hs htrans (@volume (clockWallTargetBase W u ref p q) _)) = _
    exact congrArg (fun b => coneHaarConversion b
      (clockWallGraphHaar (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref
        (clockWallTargetSplit W u ref p q hwall) p q hu hs htrans
        (@volume (clockWallTargetBase W u ref p q) _)))
      (clockWallTargetBasis_pullback W u ref p q hwall hu hs basis)
  rw [hconvert (WeightedMinClockRosterData.pair (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) D (clockWallTargetBlockIndex W u ref p q hwall s hp hq)) hpick hqick]
  ring

end TargetScale

end Erdos269Proof

end

/- Inlined local module OrdinaryWallQuantitativeSymbolInputs. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Quantitative ordinary-wall input for ambient polynomial coefficient extraction. -/
namespace Erdos269Proof

open scoped Classical

/-- Match the spectral ray labels, normal gap and nodal lifts with the ambient symbol chart. -/
theorem clockReferenceWall_symbol_inputs {r d : ℕ} {σ ι : Type*} [Fintype σ]
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
    (ref p q : Fin r) (hpq : p ≠ q)
    (chart : clockReferenceSection W ref ≃L[ℝ] (σ → ℝ))
    (b : Module.Basis (Fin d) ℝ (clockReferenceWall W u ref p q))
    (rays : Finset ι) (v : ι → clockReferenceSection W ref)
    (z : ι → Fin r → ℤ) (rationalCoord : ι → Fin d → ℚ)
    (hproj : ∀ i ∈ rays, (v i : EuclideanSpace ℝ (Fin r)) =
      clockWallReferenceProjection u ref (integerEuclideanCast r (z i)))
    {prime : Fin r → ℕ} {c κ R bHeight δ m : ℝ}
    (hsep : PrimeLogSeparation prime c κ) (hc : 0 < c) (hκ : 0 ≤ κ) (hR : 1 ≤ R)
    (hb : 0 ≤ bHeight) (hm : 0 < m) (hu : ∀ i, m ≤ u i)
    (hv : ∀ i, m ≤ spectralReciprocals prime i)
    (hnear : ∀ i, |u i - spectralReciprocals prime i| ≤ δ)
    (hbudget : 2 * R ^ bHeight * (δ / m ^ 2) ≤ c * (R ^ bHeight) ^ (-κ) / 2)
    (hheight : ∀ i ∈ rays, ∀ j, |(z i j : ℝ)| ≤ R ^ bHeight)
    (hcompat : ∀ i ∈ rays, ∀ (hi : v i ∈ clockReferenceWall W u ref p q) j,
      (rationalCoord i j : ℝ) = b.equivFunL ⟨v i, hi⟩ j)
    {k : ℕ} {M A : ℝ} (hM : 0 ≤ M) (hchart : ‖b.equivFunL.toContinuousLinearMap‖ ≤ M)
    (hAnormal : (2 / m) * ‖chart.symm.toContinuousLinearMap‖ ≤ A)
    (hAlift : (d : ℝ) * M * (k : ℝ) * ‖chart.symm.toContinuousLinearMap‖ ≤ A) :
    let ℓ := (clockWallCovector u p q).comp (clockReferenceSection W ref).subtypeL
    let normal := wallCovectorCoordinates chart ℓ
    let coordinate := fun i => chart (v i)
    let wallRays := ordinarySymbolWallRays rays coordinate normal
    let g := min 1 (c / 2) * R ^ (-(bHeight * κ))
    (∀ j, |normal j| ≤ A) ∧ 0 < g ∧ g ≤ 1 ∧
      (∀ i ∈ rays, (∑ j, coordinate i j * normal j) ≠ 0 →
        g ≤ |∑ j, coordinate i j * normal j|) ∧
      (∀ i ∈ rays, i ∈ wallRays ↔ z i p = 0 ∧ z i q = 0) ∧
      (∀ x : Fin d → ℕ, (∀ j, x j ≤ k) →
        ∃ base : σ → ℝ, (∀ j, |base j| ≤ A) ∧ ∀ i ∈ wallRays,
          (∑ j, coordinate i j * base j) = ((∑ j, rationalCoord i j * (x j : ℚ) : ℚ) : ℝ)) := by
  let ℓ := (clockWallCovector u p q).comp (clockReferenceSection W ref).subtypeL
  let normal := wallCovectorCoordinates chart ℓ
  let coordinate := fun i => chart (v i)
  let wallRays := ordinarySymbolWallRays rays coordinate normal
  let g := min 1 (c / 2) * R ^ (-(bHeight * κ))
  have hnormal (j : σ) : |normal j| ≤ A := (wallCovectorCoordinates_abs_le chart ℓ j).trans
    ((mul_le_mul_of_nonneg_right
      (clockWallCovector_restrict_norm_le u p q (clockReferenceSection W ref) hm (hu p) (hu q))
      (norm_nonneg chart.symm.toContinuousLinearMap)).trans hAnormal)
  have hpow : 0 < R ^ (-(bHeight * κ)) := Real.rpow_pos_of_pos (by linarith) _
  have hg : 0 < g := mul_pos (lt_min (by norm_num) (half_pos hc)) hpow
  have hg₁ : g ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (min_le_left 1 (c / 2)) hpow.le).trans ?_
    rw [one_mul]
    exact Real.rpow_le_one_of_one_le_of_nonpos hR (neg_nonpos.mpr (mul_nonneg hb hκ))
  have heval (i : ι) : (∑ j, coordinate i j * normal j) = ℓ (v i) :=
    wallCovectorCoordinates_eval chart ℓ (v i)
  have hsepRay {i : ι} (hi : i ∈ rays) :
      (ℓ (v i) = 0 ↔ z i p = 0 ∧ z i q = 0) ∧
        (ℓ (v i) ≠ 0 → g ≤ |ℓ (v i)|) := by
    change (clockWallCovector u p q (v i : EuclideanSpace ℝ (Fin r)) = 0 ↔ _) ∧ _
    have he : ℓ (v i) =
        clockWallCovector u p q (clockWallReferenceProjection u ref (integerEuclideanCast r (z i))) := by
      change clockWallCovector u p q (v i : EuclideanSpace ℝ (Fin r)) = _
      rw [hproj i hi]
    obtain ⟨_, _, hzero, hgap⟩ := clockWallCovector_reference_integer_quantitative
      u hsep hc hκ hR hb hm hu hv hnear hbudget hpq ref (z i) (hheight i hi p) (hheight i hi q)
    exact ⟨(he ▸ hzero), (he ▸ hgap)⟩
  change (∀ j, |normal j| ≤ A) ∧ 0 < g ∧ g ≤ 1 ∧ _ ∧ _ ∧ _
  refine ⟨hnormal, hg, hg₁, ?_, ?_, ?_⟩
  · intro i hi
    rw [heval]
    exact (hsepRay hi).2
  · intro i hi
    change i ∈ rays.filter (fun i => (∑ j, coordinate i j * normal j) = 0) ↔ _
    rw [Finset.mem_filter, and_iff_right hi, heval]
    exact (hsepRay hi).1
  · intro x hx
    have hw {i : ι} (hi : i ∈ wallRays) : v i ∈ clockReferenceWall W u ref p q := by
      change ℓ (v i) = 0
      rw [← heval]
      exact (Finset.mem_filter.mp hi).2
    let vp (i : ι) : clockReferenceWall W u ref p q := if hi : i ∈ wallRays then ⟨v i, hw hi⟩ else 0
    have hvp {i : ι} (hi : i ∈ wallRays) : vp i = ⟨v i, hw hi⟩ := dite_eq_left hi
    obtain ⟨base, hbase, hlift⟩ := exists_wall_grid_covector_lift_of_chart chart
      (clockReferenceWall W u ref p q) b wallRays vp rationalCoord
      (fun i hi j => by rw [hvp hi]; exact hcompat i (Finset.mem_filter.mp hi).1 (hw hi) j)
      hM hchart hAlift x hx
    refine ⟨base, hbase, fun i hi => ?_⟩
    simpa only [hvp hi] using hlift i hi

end Erdos269Proof

end

/- Inlined local module OrdinaryWallPointGeometry. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Bounds and a fixed Haar model for the product phase of the clock wall operator. -/
namespace Erdos269Proof

open MeasureTheory
open scoped Classical

theorem clockReference_integer_ray_norm_le {r : ℕ}
    (u : EuclideanSpace ℝ (Fin r)) (ref : Fin r) (z : Fin r → ℤ)
    {B : ℝ} (hB : 0 ≤ B) (hz : ∀ i, |(z i : ℝ)| ≤ B) :
    ‖clockWallReferenceProjection u ref (integerEuclideanCast r z)‖ ≤
      (1 + ‖u‖ / |u ref|) * (Real.sqrt r * B) := by
  by_cases hzero : z = 0
  · rw [hzero, map_zero, map_zero, norm_zero]
    positivity
  · exact (clockWallReferenceProjection_norm u _ ref).trans
      (mul_le_mul_of_nonneg_left (integerEuclideanCast_norm_bounds z hzero hB hz).2 (by positivity))

theorem clockWall_split_integer_ray_norm_le {r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
    (ref : Fin r) (split : clockReferenceSection W ref ≃L[ℝ] E × ℝ)
    (v : clockReferenceSection W ref) (z : Fin r → ℤ)
    (hv : (v : EuclideanSpace ℝ (Fin r)) =
      clockWallReferenceProjection u ref (integerEuclideanCast r z))
    {B S : ℝ} (hB : 0 ≤ B) (hS : ‖split.toContinuousLinearMap‖ ≤ S)
    (hz : ∀ i, |(z i : ℝ)| ≤ B) :
    ‖split v‖ ≤ S * ((1 + ‖u‖ / |u ref|) * (Real.sqrt r * B)) := by
  have hnorm : ‖v‖ ≤ (1 + ‖u‖ / |u ref|) * (Real.sqrt r * B) := by
    change ‖(v : EuclideanSpace ℝ (Fin r))‖ ≤ _
    rw [hv]
    exact clockReference_integer_ray_norm_le u ref z hB hz
  exact (split.toContinuousLinearMap.le_opNorm v).trans
    (mul_le_mul hS hnorm (norm_nonneg _) ((norm_nonneg split.toContinuousLinearMap).trans hS))

/-- Orthonormal wall coordinates preserve the max norm of the phase product and its Haar measure. -/
noncomputable def clockWallPhaseIsometry {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : OrthonormalBasis (Fin d) ℝ E) :
    (E × ℝ) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin d) × ℝ) where
  toLinearEquiv := b.repr.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)
  norm_map' x := by
    rw [Prod.norm_def, Prod.norm_def]
    change max ‖b.repr x.1‖ ‖x.2‖ = max ‖x.1‖ ‖x.2‖
    rw [b.repr.norm_map]

theorem clockWallPhaseIsometry_measurePreserving {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : OrthonormalBasis (Fin d) ℝ E) :
    MeasurePreserving (clockWallPhaseIsometry b)
      ((volume : Measure E).prod volume)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) := by
  exact b.measurePreserving_repr.prod (MeasurePreserving.id volume)

/-- In the product phase, the same rational wall coordinate bounds certify the actual directions. -/
theorem clockWall_product_symbol_inputs {r d : ℕ} {U σ ι : Type*} [Fintype σ]
    [NormedAddCommGroup U] [wallNormed : NormedSpace ℝ U]
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
    (ref p q : Fin r) (hpq : p ≠ q)
    (split : clockReferenceSection W ref ≃L[ℝ] U × ℝ) (coord : (U × ℝ) ≃L[ℝ] (σ → ℝ))
    (b : Module.Basis (Fin d) ℝ (clockReferenceWall W u ref p q))
    (rays : Finset ι) (v : ι → clockReferenceSection W ref)
    (z : ι → Fin r → ℤ) (rationalCoord : ι → Fin d → ℚ)
    (hproj : ∀ i ∈ rays, (v i : EuclideanSpace ℝ (Fin r)) =
      clockWallReferenceProjection u ref (integerEuclideanCast r (z i)))
    {prime : Fin r → ℕ} {c κ R bHeight δ m : ℝ}
    (hsep : PrimeLogSeparation prime c κ) (hc : 0 < c) (hκ : 0 ≤ κ) (hR : 1 ≤ R)
    (hb : 0 ≤ bHeight) (hm : 0 < m) (hu : ∀ i, m ≤ u i)
    (hv : ∀ i, m ≤ spectralReciprocals prime i)
    (hnear : ∀ i, |u i - spectralReciprocals prime i| ≤ δ)
    (hbudget : 2 * R ^ bHeight * (δ / m ^ 2) ≤ c * (R ^ bHeight) ^ (-κ) / 2)
    (hheight : ∀ i ∈ rays, ∀ j, |(z i j : ℝ)| ≤ R ^ bHeight)
    (hcompat : ∀ i ∈ rays, ∀ (hi : v i ∈ clockReferenceWall W u ref p q) j,
      (rationalCoord i j : ℝ) = b.equivFunL ⟨v i, hi⟩ j)
    {k : ℕ} {M A S : ℝ} (hM : 0 ≤ M) (hchart : ‖b.equivFunL.toContinuousLinearMap‖ ≤ M)
    (hsplit : ‖split.symm.toContinuousLinearMap‖ ≤ S)
    (hAnormal : (2 / m) * (S * ‖coord.symm.toContinuousLinearMap‖) ≤ A)
    (hAlift : (d : ℝ) * M * (k : ℝ) * (S * ‖coord.symm.toContinuousLinearMap‖) ≤ A) :
    let ℓ := (clockWallCovector u p q).comp (clockReferenceSection W ref).subtypeL
    let normal := wallCovectorCoordinates (split.trans coord) ℓ
    let coordinate := fun i => coord (split (v i))
    let wallRays := ordinarySymbolWallRays rays coordinate normal
    let g := min 1 (c / 2) * R ^ (-(bHeight * κ))
    (∀ j, |normal j| ≤ A) ∧ 0 < g ∧ g ≤ 1 ∧
      (∀ i ∈ rays, (∑ j, coordinate i j * normal j) ≠ 0 →
        g ≤ |∑ j, coordinate i j * normal j|) ∧
      (∀ i ∈ rays, i ∈ wallRays ↔ z i p = 0 ∧ z i q = 0) ∧
      (∀ x : Fin d → ℕ, (∀ j, x j ≤ k) →
        ∃ base : σ → ℝ, (∀ j, |base j| ≤ A) ∧ ∀ i ∈ wallRays,
          (∑ j, coordinate i j * base j) = ((∑ j, rationalCoord i j * (x j : ℚ) : ℚ) : ℝ)) := by
  have hchartBound : ‖(split.trans coord).symm.toContinuousLinearMap‖ ≤
      S * ‖coord.symm.toContinuousLinearMap‖ := by
    change ‖split.symm.toContinuousLinearMap.comp coord.symm.toContinuousLinearMap‖ ≤ _
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hsplit (norm_nonneg _))
  exact clockReferenceWall_symbol_inputs W u ref p q hpq (split.trans coord) b rays v z
    rationalCoord hproj hsep hc hκ hR hb hm hu hv hnear hbudget hheight hcompat hM hchart
    ((mul_le_mul_of_nonneg_left hchartBound (by positivity)).trans hAnormal)
    ((mul_le_mul_of_nonneg_left hchartBound (by positivity)).trans hAlift)

end Erdos269Proof

end

/- Inlined local module WallSymbolRectangularChart. -/
section


/-! The common coordinate denominator for a rectangular integral slice basis. -/

namespace Erdos269Proof

open Matrix
open scoped BigOperators

theorem wall_rectangular_chart_rational_coordinates {ι σ : Type*}
    [Fintype ι] [Fintype σ] [DecidableEq σ]
    (A : Matrix ι σ ℤ) (hAinj : Function.Injective A.mulVec)
    (b : ι → ℤ) (x : σ → ℝ)
    (hsolve : (A.map (Int.castRingHom ℝ)) *ᵥ x = fun j => (b j : ℝ))
    {H : ℝ}
    (hA : ∀ i j, |(A i j : ℝ)| ≤ H)
    (hb : ∀ i, |(b i : ℝ)| ≤ H) :
    let D := (Aᵀ * A).det.natAbs
    let B := (Nat.factorial (Fintype.card σ) : ℝ) * ((Fintype.card ι : ℝ) * H ^ 2) ^ Fintype.card σ
    0 < D ∧ (D : ℝ) ≤ B ∧
      ∃ q : σ → ℚ, (∀ i, (q i : ℝ) = x i) ∧
        (∀ i, (q i).den ∣ D) ∧ (∀ i, |(q i : ℝ)| ≤ B) := by
  let G := Aᵀ * A
  let rhs := Aᵀ *ᵥ b
  have hdet : G.det ≠ 0 := integer_injection_gram_det_ne_zero A hAinj
  have hsystem : (G.map (Int.castRingHom ℝ)) *ᵥ x = fun j => (rhs j : ℝ) := by
    let f := Int.castRingHom ℝ
    change ((Aᵀ * A).map f) *ᵥ x = f ∘ (Aᵀ *ᵥ b)
    rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hsolve]
    exact funext (fun i => (f.map_mulVec Aᵀ b i).symm)
  have hG (i j : σ) : |(G i j : ℝ)| ≤ (Fintype.card ι : ℝ) * H ^ 2 := by
    simpa only [G, Matrix.transpose_transpose] using
      integer_gram_entry_bound Aᵀ (fun i j => hA j i) i j
  have hR (i : σ) : |(rhs i : ℝ)| ≤ (Fintype.card ι : ℝ) * H ^ 2 := by
    have h := integer_log_coefficients_pullback_bound Aᵀ (fun _ : Unit => b)
      (fun i j => hA j i) (fun _ i => hb i) i ()
    simpa only [rhs, Matrix.mulVec, dotProduct, pow_two, mul_assoc] using h
  obtain ⟨q, hq, hden, hB, habs⟩ :=
    wall_chart_rational_coordinates G rhs x hsystem hdet hG hR
  exact ⟨Int.natAbs_pos.mpr hdet, hB, q, hq, hden, habs⟩

end Erdos269Proof

end

/- Inlined local module OrdinaryWallPointRationalChart. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! One bounded rational coordinate family for every ambient ray retained by the wall filter. -/
namespace Erdos269Proof

open Matrix
open scoped Classical

theorem clockWall_ray_rational_coordinates {r d : ℕ} {ι : Type*}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
    (ref p q : Fin r) (hu : u ∈ W) (href : u ref ≠ 0) (hp : u p ≠ 0) (hq : u q ≠ 0)
    (b : Module.Basis (Fin d) ℝ (coordinateZeroSubspace W {p, q}))
    (A : Matrix (Fin r) (Fin d) ℤ) (hAinj : Function.Injective A.mulVec)
    (hb : ∀ j, (b j : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (A.col j))
    (rays : Finset ι) (v : ι → clockReferenceSection W ref) (z : ι → Fin r → ℤ)
    (hproj : ∀ i ∈ rays, (v i : EuclideanSpace ℝ (Fin r)) =
      clockWallReferenceProjection u ref (integerEuclideanCast r (z i)))
    (hzW : ∀ i ∈ rays, integerEuclideanCast r (z i) ∈ W)
    (hwall : ∀ i ∈ rays, v i ∈ clockReferenceWall W u ref p q → z i p = 0 ∧ z i q = 0)
    {H : ℝ} (hH : 0 ≤ H) (hA : ∀ i j, |(A i j : ℝ)| ≤ H)
    (hz : ∀ i ∈ rays, ∀ j, |(z i j : ℝ)| ≤ H) :
    let F := clockWallSliceToReference W u ref p q hu href hp hq
    let bp := b.map F.toLinearEquiv
    let D := (Aᵀ * A).det.natAbs
    let B := (Nat.factorial d : ℝ) * ((r : ℝ) * H ^ 2) ^ d
    ∃ rationalCoord : ι → Fin d → ℚ, 0 < D ∧ (D : ℝ) ≤ B ∧
      ∀ i ∈ rays, ∀ (hi : v i ∈ clockReferenceWall W u ref p q) j,
        (rationalCoord i j : ℝ) = bp.equivFunL ⟨v i, hi⟩ j ∧
        (rationalCoord i j).den ∣ D ∧ |(rationalCoord i j : ℝ)| ≤ B := by
  let F := clockWallSliceToReference W u ref p q hu href hp hq
  let bp := b.map F.toLinearEquiv
  let D := (Aᵀ * A).det.natAbs
  let B := (Nat.factorial d : ℝ) * ((r : ℝ) * H ^ 2) ^ d
  let validCoordinates (i : ι) (x : Fin d → ℚ) : Prop :=
      ∀ hi : i ∈ rays, ∀ hw : v i ∈ clockReferenceWall W u ref p q, ∀ j,
        (x j : ℝ) = bp.equivFunL ⟨v i, hw⟩ j ∧ (x j).den ∣ D ∧ |(x j : ℝ)| ≤ B
  have hfamily (i : ι) : ∃ x : Fin d → ℚ, validCoordinates i x := by
    by_cases hi : i ∈ rays
    · by_cases hw : v i ∈ clockReferenceWall W u ref p q
      · obtain ⟨hzp, hzq⟩ := hwall i hi hw
        let x : coordinateZeroSubspace W {p, q} := ⟨integerEuclideanCast r (z i), by
          apply (mem_coordinateZeroSubspace W {p, q} _).mpr
          refine ⟨hzW i hi, ?_⟩
          intro j hj
          rcases Finset.mem_insert.mp hj with hj | hj
          · subst j
            change (z i p : ℝ) = 0
            rw [hzp, Int.cast_zero]
          · rw [Finset.mem_singleton] at hj
            subst j
            change (z i q : ℝ) = 0
            rw [hzq, Int.cast_zero]⟩
        have hx : F x = ⟨v i, hw⟩ := by
          apply Subtype.ext
          apply Subtype.ext
          exact (hproj i hi).symm
        have heq : bp.equivFunL ⟨v i, hw⟩ = b.equivFunL x := by
          rw [← hx]
          funext j
          change ((b.map F.toLinearEquiv).repr (F.toLinearEquiv x)) j = b.repr x j
          rw [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
        obtain ⟨_, _, qv, hqv, hden, hbound⟩ := wall_rectangular_chart_rational_coordinates A hAinj
          (z i) (b.equivFunL x) (wall_integer_basis_mulVec b A hb x) hA (hz i hi)
        exact ⟨qv, fun _ _ j => ⟨(hqv j).trans (congrFun heq j).symm, hden j,
          by simpa only [B, Fintype.card_fin] using hbound j⟩⟩
      · exact ⟨0, fun _ h _ => (hw h).elim⟩
    · exact ⟨0, fun h _ _ => (hi h).elim⟩
  choose qv hqv using hfamily
  obtain ⟨hD, hDB, _⟩ := wall_rectangular_chart_rational_coordinates A hAinj
    (0 : Fin r → ℤ) (0 : Fin d → ℝ) (by funext i; simp)
    hA (fun _ => by simpa using hH)
  exact ⟨qv, hD, by simpa only [B, Fintype.card_fin] using hDB, hqv⟩

end Erdos269Proof

end

/- Inlined local module OrdinaryWallClockPointInputs. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Transport the common rational coordinates to the actual horizontal cone roster. -/
namespace Erdos269Proof

open Matrix MeasureTheory
open scoped Classical




section Canonical

variable {r d : ℕ} {σ : Type*} [Fintype σ]
variable (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
  (ref p q : Fin r) (hwall : clockWallTargetForm W u ref p q ≠ 0)





variable {s : Finset (Fin r)} {H : ℝ}
  (D : WeightedMinClockRosterData (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) s H)
  (hu : u ∈ W) (hs : ∀ i, 0 < u i)
  (basis : Module.Basis (Fin d) ℝ (coordinateZeroSubspace W {p, q}))








private noncomputable abbrev clockWallPointLabels (d : ℕ) :=
  (WeightedMinClockCones (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) D d) × Fin d

private noncomputable abbrev clockWallPointDirection (d : ℕ)
    (i : clockWallPointLabels W u ref p q hwall D d) :=
  weightedMinClockRay (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (d := d) D hu hs i.1 i.2

private noncomputable abbrev clockWallPointReferenceRay (d : ℕ)
    (i : clockWallPointLabels W u ref p q hwall D d) :=
  weightedMinClockReferenceRay (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (d := d) D hu hs i.1 i.2

private noncomputable abbrev clockWallPointIntegerRay (d : ℕ)
    (i : clockWallPointLabels W u ref p q hwall D d) :=
  weightedMinClockIntegerRay (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (d := d) D i.1 i.2

private theorem clockWallPointSplit_apply_referenceRay
    (i : clockWallPointLabels W u ref p q hwall D d) :
    clockWallTargetSplit W u ref p q hwall (clockWallPointReferenceRay W u ref p q hwall D hu hs d i) =
      clockWallPointDirection W u ref p q hwall D hu hs d i :=
  (clockWallTargetSplit W u ref p q hwall).apply_symm_apply
    (clockWallPointDirection W u ref p q hwall D hu hs d i)

theorem weightedMinClock_horizontalCoordinate_of_reference (i : (clockWallPointLabels W u ref p q hwall D d))
    (hw : (clockWallPointReferenceRay W u ref p q hwall D hu hs d) i ∈ clockReferenceWall W u ref p q) (j : Fin d) :
    ((basis.map (ContinuousLinearEquiv.toLinearEquiv (Erdos269Proof.clockWallTargetSliceEquiv W u ref p q hu hs)))).repr ((clockWallPointDirection W u ref p q hwall D hu hs d) i).1 j = ((basis.map (ContinuousLinearEquiv.toLinearEquiv (Erdos269Proof.clockWallTargetSliceEquiv W u ref p q hu hs)))).equivFunL ⟨(clockWallPointReferenceRay W u ref p q hwall D hu hs d) i, hw⟩ j := by
  have hsplit : (Erdos269Proof.clockWallTargetSplit W u ref p q hwall) ((clockWallPointReferenceRay W u ref p q hwall D hu hs d) i) = (⟨(clockWallPointReferenceRay W u ref p q hwall D hu hs d) i, hw⟩, 0) := wallNormalSplit_apply_wall (Erdos269Proof.clockWallTargetForm W u ref p q) hwall ⟨(clockWallPointReferenceRay W u ref p q hwall D hu hs d) i, hw⟩
  have heq := clockWallPointSplit_apply_referenceRay W u ref p q hwall D hu hs i
  have he : ((clockWallPointDirection W u ref p q hwall D hu hs d) i).1 = ⟨(clockWallPointReferenceRay W u ref p q hwall D hu hs d) i, hw⟩ := congrArg Prod.fst (heq.symm.trans hsplit)
  exact congrArg (fun x => ((basis.map (ContinuousLinearEquiv.toLinearEquiv (Erdos269Proof.clockWallTargetSliceEquiv W u ref p q hu hs)))).repr x j) he

/-- The same rational coordinates certify the wall chart, sign density, and nodal lifting. -/
theorem exists_weightedMinClock_rational_coordinate_family
    (A : Matrix (Fin r) (Fin d) ℤ) (hAinj : Function.Injective A.mulVec)
    (hbasis : ∀ j, (basis j : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (A.col j))
    {B : ℝ} (hB : 0 ≤ B) (hA : ∀ i j, |(A i j : ℝ)| ≤ B) (hH : H ≤ B)
    (hkernel : ∀ i : (clockWallPointLabels W u ref p q hwall D d), (Erdos269Proof.clockWallTargetForm W u ref p q) ((clockWallPointReferenceRay W u ref p q hwall D hu hs d) i) = 0 → (clockWallPointIntegerRay W u ref p q hwall D d) i p = 0 ∧ (clockWallPointIntegerRay W u ref p q hwall D d) i q = 0) :
    let den := (Aᵀ * A).det.natAbs
    let coordBound := (Nat.factorial d : ℝ) * ((r : ℝ) * B ^ 2) ^ d
    ∃ coordinate : (clockWallPointLabels W u ref p q hwall D d) → Fin d → ℚ, 0 < den ∧ (den : ℝ) ≤ coordBound ∧
      (∀ i : (clockWallPointLabels W u ref p q hwall D d), ∀ hw : (clockWallPointReferenceRay W u ref p q hwall D hu hs d) i ∈ clockReferenceWall W u ref p q, ∀ j,
        (coordinate i j : ℝ) = ((basis.map (ContinuousLinearEquiv.toLinearEquiv (Erdos269Proof.clockWallTargetSliceEquiv W u ref p q hu hs)))).equivFunL ⟨(clockWallPointReferenceRay W u ref p q hwall D hu hs d) i, hw⟩ j ∧
          (coordinate i j).den ∣ den ∧ |(coordinate i j : ℝ)| ≤ coordBound) ∧
      (∀ (i : (clockWallPointLabels W u ref p q hwall D d)), ((clockWallPointDirection W u ref p q hwall D hu hs d) i).2 = 0 → ∀ j,
        ((basis.map (ContinuousLinearEquiv.toLinearEquiv (Erdos269Proof.clockWallTargetSliceEquiv W u ref p q hu hs)))).repr ((clockWallPointDirection W u ref p q hwall D hu hs d) i).1 j = (coordinate i j : ℝ)) := by
  intro den coordBound
  have hzW (i : (clockWallPointLabels W u ref p q hwall D d)) : integerEuclideanCast r ((clockWallPointIntegerRay W u ref p q hwall D d) i) ∈ W := by
    rw [← weightedMinClockIntrinsicRay_cast (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (d := d) D i.1 i.2]
    exact ((mem_coordinateZeroSubspace W _ _).mp (weightedMinClockIntrinsicRay (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (d := d) D i.1 i.2).property).1
  obtain ⟨coordinate, hden, hdenB, hcoord⟩ := clockWall_ray_rational_coordinates W u ref p q hu
    (hs ref).ne' (hs p).ne' (hs q).ne' basis A hAinj hbasis (Finset.univ : Finset (clockWallPointLabels W u ref p q hwall D d)) (clockWallPointReferenceRay W u ref p q hwall D hu hs d) (clockWallPointIntegerRay W u ref p q hwall D d)
    (fun i _ => weightedMinClockReferenceRay_coe (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (d := d) D hu hs i.1 i.2) (fun i _ => hzW i)
    (fun i _ hi => hkernel i hi) hB hA (fun i _ j => (weightedMinClockIntegerRay_height (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (d := d) D i.1 i.2 j).trans hH)
  refine ⟨coordinate, hden, hdenB, fun i => hcoord i (Finset.mem_univ i), ?_⟩
  intro i hi j
  have hw : (clockWallPointReferenceRay W u ref p q hwall D hu hs d) i ∈ clockReferenceWall W u ref p q := by
    change (Erdos269Proof.clockWallTargetForm W u ref p q) ((clockWallPointReferenceRay W u ref p q hwall D hu hs d) i) = 0
    apply (clockWallTargetForm_zero_iff_vertical W u ref p q hwall ((clockWallPointReferenceRay W u ref p q hwall D hu hs d) i)).mpr
    exact (congrArg Prod.snd (clockWallPointSplit_apply_referenceRay W u ref p q hwall D hu hs i)).trans hi
  exact (weightedMinClock_horizontalCoordinate_of_reference W u ref p q hwall D hu hs basis i hw j).trans
    ((hcoord i (Finset.mem_univ i) hw j).1).symm

/-- Spectral separation certifies the horizontal ray filter and its nodal dual lifts. -/
theorem exists_weightedMinClock_quantitative_coordinates
    (A : Matrix (Fin r) (Fin d) ℤ) (hAinj : Function.Injective A.mulVec)
    (hbasis : ∀ j, (basis j : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (A.col j))
    (chart : ((Erdos269Proof.clockWallTargetBase W u ref p q) × ℝ) ≃L[ℝ] (σ → ℝ))
    {prime : Fin r → ℕ} {c κ R h δ m : ℝ} (hpq : p ≠ q)
    (hsep : PrimeLogSeparation prime c κ) (hc : 0 < c) (hκ : 0 ≤ κ) (hR : 1 ≤ R)
    (hh : 0 ≤ h) (hm : 0 < m) (hmin : ∀ i, m ≤ u i) (hprimeMin : ∀ i, m ≤ spectralReciprocals prime i)
    (hnear : ∀ i, |u i - spectralReciprocals prime i| ≤ δ)
    (hbudget : 2 * R ^ h * (δ / m ^ 2) ≤ c * (R ^ h) ^ (-κ) / 2)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ R ^ h) (hH : H ≤ R ^ h)
    {B : ℝ} :
    let M := wallIntegerBasisCoordinateBound r d (R ^ h) * (1 + ‖u‖ / |u p|)
    let ambient := fun i : (clockWallPointLabels W u ref p q hwall D d) => chart ((clockWallPointDirection W u ref p q hwall D hu hs d) i)
    let normal := wallCovectorCoordinates (((Erdos269Proof.clockWallTargetSplit W u ref p q hwall)).trans chart) (Erdos269Proof.clockWallTargetForm W u ref p q)
    let wallRays := ordinarySymbolWallRays (Finset.univ : Finset (clockWallPointLabels W u ref p q hwall D d)) ambient normal
    let gap := min 1 (c / 2) * R ^ (-(h * κ))
    let den := (Aᵀ * A).det.natAbs
    let bound := (Nat.factorial d : ℝ) * ((r : ℝ) * (R ^ h) ^ 2) ^ d
    (2 / m) * (2 * ‖chart.symm.toContinuousLinearMap‖) ≤ B →
    (d : ℝ) * M * (((wallRays).card - d : ℕ) : ℝ) * (2 * ‖chart.symm.toContinuousLinearMap‖) ≤ B →
    ∃ coordinate : (clockWallPointLabels W u ref p q hwall D d) → Fin d → ℚ, 0 < den ∧ (den : ℝ) ≤ bound ∧
      (∀ j, |normal j| ≤ B) ∧
      (∀ i, (∑ j, ambient i j * normal j) = 0 ↔ ((clockWallPointDirection W u ref p q hwall D hu hs d) i).2 = 0) ∧
      (∀ i, (∑ j, ambient i j * normal j) ≠ 0 → gap ≤ |∑ j, ambient i j * normal j|) ∧
      (∀ i, ((clockWallPointDirection W u ref p q hwall D hu hs d) i).2 = 0 → ∀ j,
        (coordinate i j).den ∣ den ∧ |(coordinate i j : ℝ)| ≤ bound) ∧
      (∀ i, ((clockWallPointDirection W u ref p q hwall D hu hs d) i).2 = 0 → ∀ j, ((basis.map (ContinuousLinearEquiv.toLinearEquiv (Erdos269Proof.clockWallTargetSliceEquiv W u ref p q hu hs)))).repr ((clockWallPointDirection W u ref p q hwall D hu hs d) i).1 j = (coordinate i j : ℝ)) ∧
      (∀ x : Fin d → ℕ, (∀ j, x j ≤ (wallRays).card - d) →
        ∃ dual : σ → ℝ, (∀ j, |dual j| ≤ B) ∧ ∀ i ∈ wallRays,
          (∑ j, ambient i j * dual j) = ((∑ j, coordinate i j * (x j : ℚ) : ℚ) : ℝ)) := by
  intro M ambient normal wallRays gap den bound hnormalBound hliftBound
  have hpow : 1 ≤ R ^ h := Real.one_le_rpow hR hh
  have hproj (i : (clockWallPointLabels W u ref p q hwall D d)) : ((clockWallPointReferenceRay W u ref p q hwall D hu hs d) i : EuclideanSpace ℝ (Fin r)) =
      clockWallReferenceProjection u ref (integerEuclideanCast r ((clockWallPointIntegerRay W u ref p q hwall D d) i)) :=
    weightedMinClockReferenceRay_coe (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (d := d) D hu hs i.1 i.2
  have hheight (i : (clockWallPointLabels W u ref p q hwall D d)) (j : Fin r) : |((clockWallPointIntegerRay W u ref p q hwall D d) i j : ℝ)| ≤ R ^ h :=
    (weightedMinClockIntegerRay_height (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (d := d) D i.1 i.2 j).trans hH
  have hkernel (i : (clockWallPointLabels W u ref p q hwall D d)) (hi : (Erdos269Proof.clockWallTargetForm W u ref p q) ((clockWallPointReferenceRay W u ref p q hwall D hu hs d) i) = 0) : (clockWallPointIntegerRay W u ref p q hwall D d) i p = 0 ∧ (clockWallPointIntegerRay W u ref p q hwall D d) i q = 0 := by
    change clockWallCovector u p q ((clockWallPointReferenceRay W u ref p q hwall D hu hs d) i : EuclideanSpace ℝ (Fin r)) = 0 at hi
    rw [hproj i] at hi
    exact (clockWallCovector_reference_integer_quantitative u hsep hc hκ hR hh hm hmin hprimeMin
      hnear hbudget hpq ref ((clockWallPointIntegerRay W u ref p q hwall D d) i) (hheight i p) (hheight i q)).2.2.1.mp hi
  obtain ⟨coordinate, hden, hdenB, hcoordinate, hbasisAt⟩ :=
    exists_weightedMinClock_rational_coordinate_family W u ref p q hwall D hu hs basis A hAinj hbasis
      (zero_le_one.trans hpow) hA hH hkernel
  have hM : 0 ≤ M := mul_nonneg (wallIntegerBasisCoordinateBound_pos r d (R ^ h)).le (by positivity)
  have hMchart : ‖((basis.map (ContinuousLinearEquiv.toLinearEquiv (Erdos269Proof.clockWallTargetSliceEquiv W u ref p q hu hs)))).equivFunL.toContinuousLinearMap‖ ≤ M :=
    clockWallSliceToReference_chart_norm W u ref p q hu (hs ref).ne' (hs p).ne' (hs q).ne'
      basis A hAinj hbasis hpow hA
  have hinputs := clockWall_product_symbol_inputs (U := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (k := wallRays.card - d) (M := M) (A := B) (S := 2) W u ref p q hpq (Erdos269Proof.clockWallTargetSplit W u ref p q hwall) chart (basis.map (ContinuousLinearEquiv.toLinearEquiv (Erdos269Proof.clockWallTargetSliceEquiv W u ref p q hu hs)))
    (Finset.univ : Finset (clockWallPointLabels W u ref p q hwall D d)) (clockWallPointReferenceRay W u ref p q hwall D hu hs d) (clockWallPointIntegerRay W u ref p q hwall D d) coordinate (fun i _ => hproj i)
    hsep hc hκ hR hh hm hmin
    hprimeMin hnear hbudget (fun i _ j => hheight i j) (fun i _ hw j => (hcoordinate i hw j).1)
    hM hMchart
    (clockWallTargetSplit_symm_norm_le W u ref p q hwall) hnormalBound hliftBound
  simp only [clockWallPointSplit_apply_referenceRay] at hinputs
  obtain ⟨hnormal, _, _, hgap, _, hlift⟩ := hinputs
  have heval (i : (clockWallPointLabels W u ref p q hwall D d)) : (∑ j, ambient i j * normal j) = (Erdos269Proof.clockWallTargetForm W u ref p q) ((clockWallPointReferenceRay W u ref p q hwall D hu hs d) i) := by
    have hchart : (((Erdos269Proof.clockWallTargetSplit W u ref p q hwall)).trans chart) ((clockWallPointReferenceRay W u ref p q hwall D hu hs d) i) = ambient i := by
      exact congrArg chart (clockWallPointSplit_apply_referenceRay W u ref p q hwall D hu hs i)
    rw [← hchart]
    exact wallCovectorCoordinates_eval (((Erdos269Proof.clockWallTargetSplit W u ref p q hwall)).trans chart) (Erdos269Proof.clockWallTargetForm W u ref p q) ((clockWallPointReferenceRay W u ref p q hwall D hu hs d) i)
  have hzero (i : (clockWallPointLabels W u ref p q hwall D d)) : (∑ j, ambient i j * normal j) = 0 ↔ ((clockWallPointDirection W u ref p q hwall D hu hs d) i).2 = 0 := by
    rw [heval, ← clockWallPointSplit_apply_referenceRay W u ref p q hwall D hu hs i]
    exact
      clockWallTargetForm_zero_iff_vertical W u ref p q hwall ((clockWallPointReferenceRay W u ref p q hwall D hu hs d) i)
  refine ⟨coordinate, hden, hdenB, hnormal, hzero, (fun i => hgap i (Finset.mem_univ i)), ?_, hbasisAt, hlift⟩
  intro i hi j
  have hw : (clockWallPointReferenceRay W u ref p q hwall D hu hs d) i ∈ clockReferenceWall W u ref p q := by
    change (Erdos269Proof.clockWallTargetForm W u ref p q) ((clockWallPointReferenceRay W u ref p q hwall D hu hs d) i) = 0
    rw [← heval]
    exact (hzero i).mpr hi
  exact (hcoordinate i hw j).2

end Canonical

end Erdos269Proof

end

/- Inlined local module WallSymbolJacobianRoster. -/
section



/-! The determinant factor and residual directional factors share one chart denominator. -/

namespace Erdos269Proof

open scoped BigOperators

theorem wallDeterminantWeight_height_of_den_divides {σ : Type*} [Fintype σ] [DecidableEq σ]
    (jump : ℤ) (T : Matrix σ σ ℚ) {D : ℕ} (hD : 0 < D)
    (hden : ∀ i j, (T i j).den ∣ D)
    {H B : ℝ} (hentry : ∀ i j, |(T i j : ℝ)| ≤ H) (hjump : |(jump : ℝ)| ≤ B) :
    (wallDeterminantWeight jump T).den ∣ D ^ Fintype.card σ ∧
      |(wallDeterminantWeight jump T : ℝ)| ≤ B * (Nat.factorial (Fintype.card σ) : ℝ) * H ^ Fintype.card σ := by
  have he (i j : σ) : ∃ z : ℤ, (D : ℚ) * T i j = z := by
    have hh : ((T i j).den : ℤ) ∣ (D : ℤ) := Int.natCast_dvd_natCast.mpr (hden i j)
    simpa only [Int.cast_natCast] using rational_denominator_clears hh
  choose z hz using he
  exact wallDeterminantWeight_height jump T z hD hz hentry hjump

theorem wallRosterSymbol_clear_with_chart_determinants {σ ι J : Type*}
    [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (rays : Finset ι) (coordinate : ι → σ → ℚ)
    (cones : Finset J) (coneRays : J → Finset ι)
    (coneColumn : J → σ → ι) (jump : J → ℤ)
    (z : ι → σ → ℤ) {D : ℕ} (hD : 0 < D)
    {k : ℕ} (hsize : ∀ c ∈ cones, (rays \ coneRays c).card = k)
    (hcolumn : ∀ c ∈ cones, ∀ j, coneColumn c j ∈ rays)
    (hcoordinate : ∀ i ∈ rays, ∀ j, (D : ℚ) * coordinate i j = (z i j : ℚ)) :
    let w (c : J) := wallDeterminantWeight (jump c) (fun i j => coordinate (coneColumn c j) i)
    let wℤ (c : J) := jump c * |Matrix.det (fun i j => z (coneColumn c j) i)|
    MvPolynomial.C ((D ^ (Fintype.card σ + k) : ℕ) : ℚ) *
      wallRosterSymbol rays coordinate cones coneRays w =
      MvPolynomial.map (Int.castRingHom ℚ) (wallRosterSymbol rays z cones coneRays wℤ) := by
  intro w wℤ
  rw [pow_add]
  apply wallRosterSymbol_clear rays coordinate cones coneRays w z wℤ D (D ^ Fintype.card σ) k hsize hcoordinate
  intro c hc
  rw [Nat.cast_pow]
  exact wallDeterminantWeight_integer_clear (jump c) (fun i j => coordinate (coneColumn c j) i)
    (fun i j => z (coneColumn c j) i) hD
    (fun i j => hcoordinate _ (hcolumn c hc j) i)

theorem exists_wallRosterSymbol_grid_lower_bound_of_common_chart {σ ι J : Type*}
    [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (rays : Finset ι) (coordinate : ι → σ → ℚ)
    (cones : Finset J) (coneRays : J → Finset ι) (coneColumn : J → σ → ι) (jump : J → ℤ)
    {D : ℕ} (hD : 0 < D) {H : ℝ} (hDH : (D : ℝ) ≤ H)
    {k : ℕ} (hsize : ∀ c ∈ cones, (rays \ coneRays c).card = k)
    (hcolumn : ∀ c ∈ cones, ∀ j, coneColumn c j ∈ rays)
    (hcoordinate : ∀ i ∈ rays, ∀ j, (coordinate i j).den ∣ D) :
    let w (c : J) := wallDeterminantWeight (jump c) (fun i j => coordinate (coneColumn c j) i)
    let P := wallRosterSymbol rays coordinate cones coneRays w
    P ≠ 0 →
    ∃ x : σ → ℕ, (∀ i, x i ≤ k) ∧
      1 / H ^ (Fintype.card σ + k) ≤ |(MvPolynomial.eval (fun i => (x i : ℚ)) P : ℝ)| := by
  classical
  intro w P hP
  have he (i : ι) (j : σ) : ∃ z : ℤ, i ∈ rays → (D : ℚ) * coordinate i j = (z : ℚ) := by
    by_cases hi : i ∈ rays
    · have hd : ((coordinate i j).den : ℤ) ∣ (D : ℤ) :=
        Int.natCast_dvd_natCast.mpr (hcoordinate i hi j)
      obtain ⟨z, hz⟩ := rational_denominator_clears hd
      exact ⟨z, fun _ => by simpa only [Int.cast_natCast] using hz⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose z hz using he
  have hclear := wallRosterSymbol_clear_with_chart_determinants rays coordinate cones coneRays
    coneColumn jump z hD hsize hcolumn (fun i hi j => hz i j hi)
  have hp : P.totalDegree ≤ k :=
    wallRosterSymbol_totalDegree_le rays coordinate cones coneRays w (fun c hc => (hsize c hc).le)
  have hpow : ((D ^ (Fintype.card σ + k) : ℕ) : ℝ) ≤ H ^ (Fintype.card σ + k) := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hDH _
  exact exists_rational_symbol_grid_lower_bound hP hp (pow_pos hD _) hpow hclear

end Erdos269Proof

end

/- Inlined local module WeightedMinClockPointSymbol. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Quantitative point coefficient for the actual weighted-clock ordinary wall. -/
namespace Erdos269Proof

open MeasureTheory MeasureTheory.Measure
open scoped Classical



variable {r d : ℕ} {E σ : Type*} [NormedAddCommGroup E] [wallNormed : NormedSpace ℝ E]
  [wallFinite : FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype σ]
variable {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {u : EuclideanSpace ℝ (Fin r)}
  {ref : Fin r} {split : clockReferenceSection W ref ≃L[ℝ] E × ℝ}
  {s : Finset (Fin r)} {H : ℝ} (D : WeightedMinClockRosterData W u ref split s H)
  (hu : u ∈ W) (hs : ∀ i, 0 < u i) (base : Module.Basis (Fin d) ℝ E)
  (μ : Measure E) (prime : Fin r → ℕ)











omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weightedMinClockCellPrimeProduct_le (hprime : ∀ i, (prime i).Prime)
    (c : (Erdos269Proof.WeightedMinClockCones D d)) : (weightedMinClockCellPrimeProduct D prime c.1 c.2.1 : ℝ) ≤ ∏ i, (prime i : ℝ) := by
  rw [weightedMinClockCellPrimeProduct, Nat.cast_prod]
  exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
    (fun i _ => Nat.cast_nonneg (prime i)) (fun i _ _ => by exact_mod_cast (hprime i).one_le)

theorem weightedMinClock_cone_weight_height (coordinate : (Erdos269Proof.WeightedMinClockCones D d × Fin d) → Fin d → ℚ)
    (c : (Erdos269Proof.WeightedMinClockCones D d)) {den : ℕ} {B P : ℝ} (hden : 0 < den)
    (hdvd : ∀ i j, (coordinate (c, j) i).den ∣ den)
    (hentry : ∀ i j, |(coordinate (c, j) i : ℝ)| ≤ B)
    (hprod : (weightedMinClockCellPrimeProduct D prime c.1 c.2.1 : ℝ) ≤ P) :
    ((weightedMinClockRationalConeWeight D prime coordinate c).den : ℝ) ≤ (den : ℝ) ^ d ∧
      |(weightedMinClockRationalConeWeight D prime coordinate c : ℝ)| ≤
        P * (Nat.factorial d : ℝ) * B ^ d := by
  have hprod' : |((weightedMinClockCellPrimeProduct D prime c.1 c.2.1 : ℤ) : ℝ)| ≤ P := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact hprod
  obtain ⟨hdiv, habs⟩ := wallDeterminantWeight_height_of_den_divides
    (weightedMinClockCellPrimeProduct D prime c.1 c.2.1 : ℤ)
    (Matrix.of fun i j : Fin d => coordinate (c, j) i) hden hdvd hentry hprod'
  rw [Fintype.card_fin] at hdiv habs
  refine ⟨?_, habs⟩
  exact_mod_cast Nat.le_of_dvd (pow_pos hden _) hdiv

/-- The physical wall's rational data bound a coefficient of the exact forcing operator. -/
theorem exists_weightedMinClock_point_coefficient
    (hprime : ∀ i, (prime i).Prime)
    (target : (Erdos269Proof.WeightedMinClockBlocks W u ref split s)) (hunique : ∀ k : (Erdos269Proof.WeightedMinClockBlocks W u ref split s), k.1.val = 0 ↔ k = target)
    (coord : (E × ℝ) ≃L[ℝ] (σ → ℝ)) (normal : σ → ℝ)
    (hnormal_zero : ∀ i : (Erdos269Proof.WeightedMinClockCones D d × Fin d),
      (∑ j, coord ((Erdos269Proof.weightedMinClockDirection D hu hs) i) j * normal j) = 0 ↔ ((Erdos269Proof.weightedMinClockDirection D hu hs) i).2 = 0)
    (coordinate : (Erdos269Proof.WeightedMinClockCones D d × Fin d) → Fin d → ℚ)
    (hcoordinate : ∀ i : (Erdos269Proof.WeightedMinClockCones D d × Fin d), ((Erdos269Proof.weightedMinClockDirection D hu hs) i).2 = 0 →
      ∀ j, base.repr ((Erdos269Proof.weightedMinClockDirection D hu hs) i).1 j = (coordinate i j : ℝ))
    {R scaleDepth chartHeight dualHeight gapDepth : ℝ}
    (hR : 1 ≤ R) (hchartHeight : 0 ≤ chartHeight) (hdualHeight : 0 ≤ dualHeight) (hgapDepth : 0 ≤ gapDepth)
    (hscale : R ^ (-scaleDepth) ≤ |weightedMinClockWallCommonScale D hu hs base μ prime target|)
    (hnormal : ∀ j, |normal j| ≤ R ^ dualHeight)
    (hgap : ∀ i : (Erdos269Proof.WeightedMinClockCones D d × Fin d), (∑ j, coord ((Erdos269Proof.weightedMinClockDirection D hu hs) i) j * normal j) ≠ 0 →
      R ^ (-gapDepth) ≤ |∑ j, coord ((Erdos269Proof.weightedMinClockDirection D hu hs) i) j * normal j|)
    {den : ℕ} {B : ℝ} (hden : 0 < den)
    (hdvd : ∀ i : (Erdos269Proof.WeightedMinClockCones D d × Fin d), ((Erdos269Proof.weightedMinClockDirection D hu hs) i).2 = 0 → ∀ j, (coordinate i j).den ∣ den)
    (hcoordB : ∀ i : (Erdos269Proof.WeightedMinClockCones D d × Fin d), ((Erdos269Proof.weightedMinClockDirection D hu hs) i).2 = 0 → ∀ j, |(coordinate i j : ℝ)| ≤ B)
    (hdenR : (den : ℝ) ≤ R ^ chartHeight) (hdenPow : (den : ℝ) ^ d ≤ R ^ chartHeight)
    (hBR : B ≤ R ^ chartHeight)
    (hweightR : (∏ i, (prime i : ℝ)) * (Nat.factorial d : ℝ) * B ^ d ≤ R ^ chartHeight) :
    let wallRays := ordinarySymbolWallRays ((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d))) (fun i => coord ((Erdos269Proof.weightedMinClockDirection D hu hs) i)) normal
    let wallCones := ordinarySymbolWallCones ((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d))) ((fun c : (Erdos269Proof.WeightedMinClockCones D d) => Finset.univ.image (Prod.mk c : Fin d → (Erdos269Proof.WeightedMinClockCones D d × Fin d)))) (fun i => coord ((Erdos269Proof.weightedMinClockDirection D hu hs) i)) normal
    let kWall := (wallRays).card - d
    let q := wallCones.card + (wallRays).card * Fintype.card (Fin d) * kWall
    let exponent := scaleDepth + chartHeight * (q : ℝ) +
      (gapDepth + dualHeight) * ((((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).card : ℝ)
    let cost := wallInterpolationCost (((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).card * ((((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).card + 1 : ℝ) ^ Fintype.card σ *
      ((((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).card + 1 : ℝ) ^ (((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).card
    wallRosterSymbol wallRays coordinate wallCones ((fun c : (Erdos269Proof.WeightedMinClockCones D d) => Finset.univ.image (Prod.mk c : Fin d → (Erdos269Proof.WeightedMinClockCones D d × Fin d)))) (weightedMinClockRationalConeWeight D prime coordinate) ≠ 0 →
    (∀ x : Fin d → ℕ, (∀ j, x j ≤ kWall) →
      ∃ dual : σ → ℝ, (∀ j, |dual j| ≤ R ^ dualHeight) ∧ ∀ i ∈ wallRays,
        (∑ j, coord ((Erdos269Proof.weightedMinClockDirection D hu hs) i) j * dual j) = ((∑ j, coordinate i j * (x j : ℚ) : ℚ) : ℝ)) →
    ∃ α, 0 < R ^ (-exponent) / cost ∧ R ^ (-exponent) / cost ≤
      |(pointDistributionCoordinateSymbol (({()} : Finset Unit) ×ˢ ((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d))))
        (fun jc => (1 : ℝ) * (Erdos269Proof.weightedMinClockConeWeight D hu hs base μ (fun i => (prime i : ℝ))) jc.2) coord
        (fun jc => pointDirectionTuple ((((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)))).card - d) ((((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d))) \ ((fun c : (Erdos269Proof.WeightedMinClockCones D d) => Finset.univ.image (Prod.mk c : Fin d → (Erdos269Proof.WeightedMinClockCones D d × Fin d)))) jc.2).toList.map (Erdos269Proof.weightedMinClockDirection D hu hs)))).coeff α| := by
  classical
  intro wallRays wallCones kWall q exponent cost hwall hlift
  have hRay (i : (Erdos269Proof.WeightedMinClockCones D d × Fin d)) (hi : i ∈ wallRays) : ((Erdos269Proof.weightedMinClockDirection D hu hs) i).2 = 0 :=
    (hnormal_zero i).mp (Finset.mem_filter.mp hi).2
  have hCone (c : (Erdos269Proof.WeightedMinClockCones D d)) (hc : c ∈ wallCones) (j : Fin d) : ((Erdos269Proof.weightedMinClockDirection D hu hs) (c, j)).2 = 0 := by
    apply hRay
    exact ordinarySymbolWallCones_own_subset ((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d))) ((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d))) ((fun c : (Erdos269Proof.WeightedMinClockCones D d) => Finset.univ.image (Prod.mk c : Fin d → (Erdos269Proof.WeightedMinClockCones D d × Fin d)))) (fun _ _ => Finset.subset_univ _)
      (fun i => coord ((Erdos269Proof.weightedMinClockDirection D hu hs) i)) normal hc (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have htarget (c : (Erdos269Proof.WeightedMinClockCones D d)) (hc : c ∈ wallCones) : c.1 = target :=
    (hunique c.1).mp ((weightedMinClockRay_tangent_iff_graph_zero D hu hs base c).mp (hCone c hc))
  have hheight (c : (Erdos269Proof.WeightedMinClockCones D d)) (hc : c ∈ wallCones) :=
    weightedMinClock_cone_weight_height D prime coordinate c hden
      (fun i j => hdvd _ (hCone c hc j) i) (fun i j => hcoordB _ (hCone c hc j) i)
      (weightedMinClockCellPrimeProduct_le D prime hprime c)
  apply exists_ordinaryWall_packet_coefficient coord ((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d))) (Erdos269Proof.weightedMinClockDirection D hu hs) ((Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d))) ((fun c : (Erdos269Proof.WeightedMinClockCones D d) => Finset.univ.image (Prod.mk c : Fin d → (Erdos269Proof.WeightedMinClockCones D d × Fin d)))) (Erdos269Proof.weightedMinClockConeWeight D hu hs base μ (fun i => (prime i : ℝ)))
    (fun _ _ => Finset.subset_univ _) (fun c _ => wallRoster_own_occurrences_card c)
    normal coordinate (weightedMinClockRationalConeWeight D prime coordinate)
    hR hchartHeight hdualHeight hgapDepth hscale hnormal (fun i _ => hgap i) hwall
  · intro i hi j
    have hle : ((coordinate i j).den : ℝ) ≤ den := by exact_mod_cast Nat.le_of_dvd hden (hdvd i (hRay i hi) j)
    exact hle.trans hdenR
  · exact fun i hi j => (hcoordB i (hRay i hi) j).trans hBR
  · exact fun c hc => (hheight c hc).1.trans hdenPow
  · exact fun c hc => (hheight c hc).2.trans hweightR
  · intro c hc
    have hcoordIntr (i j : Fin d) : ((Erdos269Proof.weightedMinClockSliceBasis D hu hs base (c.1))).repr (weightedMinClockIntrinsicRay D c j) i =
        (coordinate (c, j) i : ℝ) := by
      let g := clockWallGraphBaseEquiv W u ref split (D.pair c.1).p (D.pair c.1).q
        hu hs (D.pair c.1).transverse
      change (base.map g.symm.toLinearEquiv).repr (weightedMinClockIntrinsicRay D c j) i = _
      rw [Module.Basis.map_repr, LinearEquiv.trans_apply]
      change base.repr (g (weightedMinClockIntrinsicRay D c j)) i = _
      exact (congrArg (fun x => base.repr x i) (weightedMinClockRay_fst_eq_intrinsic D hu hs c j).symm).trans
        (hcoordinate (c, j) (hCone c hc j) i)
    simpa only [htarget c hc] using
      weightedMinClockConeWeight_eq_common_factor D hu hs base μ prime coordinate c hcoordIntr
  · exact hlift

end Erdos269Proof

end

/- Inlined local module SignDensityFamilies. -/
section


/-! Induction for a family closed under the transverse sign-density reductions. -/

namespace Erdos269Proof

open scoped Distributions

theorem HasNonzeroPointResolution.scale {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)} {c : ℝ}
    (hc : c ≠ 0) (hT : HasNonzeroPointResolution T) :
    HasNonzeroPointResolution (c • T) := by
  obtain ⟨ds, P, hP, a, ha⟩ := hT
  refine ⟨ds, P.map (fun t => (c * t.1, t.2)), ?_, a, ?_⟩
  · rw [map_smul, hP, pointDirectionExpressionDistribution_scale]
  · rw [pointDirectionExpressionSymbol_scale]
    exact mul_ne_zero hc ha

theorem signDensity_family_projection_induction
    (family : (n : ℕ) → 𝓓'((⊤ : TopologicalSpace.Opens (Fin n → ℝ)), ℝ) → Prop)
    (hBase : ∀ T, family 0 T → ∃ c : ℝ, c ≠ 0 ∧
      T = c • (Distribution.delta (0 : Fin 0 → ℝ) : 𝓓'(⊤, ℝ)))
    (hStep : ∀ n T, family (n + 1) T →
      ∃ U, family n U ∧ Nonempty (SignDensityProjectionData T U)) :
    ∀ n T, family n T → HasNonzeroPointResolution T := by
  intro n
  induction n with
  | zero =>
    intro T hT
    obtain ⟨c, hc, hTc⟩ := hBase T hT
    rw [hTc]
    exact HasNonzeroPointResolution.of_nonzero_delta hc
  | succ n ih =>
    intro T hT
    obtain ⟨U, hU, ⟨step⟩⟩ := hStep n T hT
    exact step.resolve (ih U hU)

end Erdos269Proof

end

/- Inlined local module ConeWallPointSymbol. -/
section




/-! The ordinary wall's symbol detects the full cone combination. -/

namespace Erdos269Proof

open Polynomial Filter
open scoped Classical Distributions Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def conePointSymbol {ι κ : Type*} [DecidableEq ι]
    (rays : Finset ι) (direction : ι → E) (cones : Finset κ) (coneRays : κ → Finset ι)
    (weight : κ → ℝ) (a : E →L[ℝ] ℝ) : ℝ :=
  ∑ c ∈ cones, weight c * ∏ i ∈ rays \ coneRays c, a (direction i)

theorem exists_nonzero_conePointSymbol_of_wall {ι κ : Type*} [DecidableEq ι]
    (rays : Finset ι) (direction : ι → E) (cones : Finset κ) (coneRays : κ → Finset ι)
    (hsub : ∀ c ∈ cones, coneRays c ⊆ rays) (weight : κ → ℝ)
    (a normal : E →L[ℝ] ℝ)
    (hwall : (∑ c ∈ cones with (∀ i ∈ coneRays c, normal (direction i) = 0),
      weight c * ∏ i ∈ rays \ coneRays c with normal (direction i) = 0, a (direction i)) ≠ 0) :
    ∃ t : ℝ, conePointSymbol rays direction cones coneRays weight (a + t • normal) ≠ 0 := by
  let P : ℝ[X] := ∑ c ∈ cones, C (weight c) *
    ∏ i ∈ rays \ coneRays c, (C (a (direction i)) + C (normal (direction i)) * X)
  have hcoeff := pointSymbol_wall_isolation rays cones coneRays hsub weight
    (fun i => a (direction i)) (fun i => normal (direction i))
  have hproduct : (∏ i ∈ rays with normal (direction i) ≠ 0, normal (direction i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i hi => (Finset.mem_filter.mp hi).2)
  have hP : P ≠ 0 := by
    intro heq
    change P.coeff (rays.filter (fun i => normal (direction i) ≠ 0)).card = _ at hcoeff
    rw [heq, coeff_zero] at hcoeff
    exact (mul_ne_zero hproduct hwall) hcoeff.symm
  have heval (t : ℝ) : P.eval t =
      conePointSymbol rays direction cones coneRays weight (a + t • normal) := by
    simp only [P, conePointSymbol, eval_finsetSum, eval_mul, eval_prod, eval_C, eval_add,
      eval_X, add_apply, smul_apply, smul_eq_mul, mul_comm _ t]
  by_contra hnone
  push Not at hnone
  apply hP
  apply Polynomial.funext
  intro t
  rw [heval, eval_zero, hnone t]

theorem distributionDirections_coneSum_symbol
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {ι κ : Type*} [DecidableEq ι] (rays : Finset ι) (direction : ι → E)
    (cones : Finset κ) (coneRays : κ → Finset ι) (weight : κ → ℝ)
    {n : ℕ} (x : E) (ray : κ → Fin n → E) (directions : List E)
    (hlinear : ∀ c ∈ cones, LinearIndependent ℝ (ray c))
    (hperm : ∀ c ∈ cones, directions.Perm
      (List.ofFn (ray c) ++ (rays \ coneRays c).toList.map direction))
    (a : E →L[ℝ] ℝ) (c : ℝ) (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ))
    (hφ : (φ : E → ℝ) =ᶠ[𝓝 x] fun y => c * Real.exp (a (y - x))) :
    distributionDirections directions (∑ j ∈ cones, weight j • simplicialConeDistribution x (ray j)) φ =
      ((-1 : ℝ) ^ (directions.length - n) * c) *
        conePointSymbol rays direction cones coneRays weight a := by
  let rest := fun j => (rays \ coneRays j).toList.map direction
  have hl (j : κ) (hj : j ∈ cones) : (rest j).length = directions.length - n := by
    have hlen := (hperm j hj).length_eq
    change directions.length = (List.ofFn (ray j) ++ rest j).length at hlen
    rw [List.length_append, List.length_ofFn] at hlen
    omega
  rw [distributionDirections_cone_sum_to_points cones (fun _ => n) (fun _ => x)
    ray weight directions rest hlinear hperm]
  have hs := pointDistribution_sum_exponential_symbol cones x (directions.length - n)
    rest weight hl a c φ hφ
  simpa only [rest, List.map_map, Finset.prod_map_toList, Function.comp_def, conePointSymbol] using hs

end Erdos269Proof

end

/- Inlined local module SignDensityWallSymbol. -/
section



/-! An ordinary wall's sign density makes its indexed residual symbol nonzero. -/

namespace Erdos269Proof

open scoped Distributions

theorem signDensity_cone_roster_symbol_nonzero {E ι J : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (rays : Finset ι) (direction : ι → E) (cones : Finset J) (coneRays : J → Finset ι)
    (weight : J → ℝ) {n : ℕ} (ray : J → Fin n → E)
    (hlinear : ∀ j ∈ cones, LinearIndependent ℝ (ray j))
    (hperm : ∀ j ∈ cones, (rays.toList.map direction).Perm
      (List.ofFn (ray j) ++ (rays \ coneRays j).toList.map direction))
    (hnz : ∀ i ∈ rays, direction i ≠ 0)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) (hT : HasNonzeroPointResolution T)
    {c : ℝ} (hc : c ≠ 0)
    (hConeSum : (∑ j ∈ cones, weight j • simplicialConeDistribution 0 (ray j)) = c • T) :
    ∃ a : E →L[ℝ] ℝ, conePointSymbol rays direction cones coneRays weight a ≠ 0 := by
  have hResolution : HasNonzeroPointResolution
      (∑ j ∈ cones, weight j • simplicialConeDistribution 0 (ray j)) := by
    rw [hConeSum]
    exact hT.scale hc
  have hdirs : ∀ v ∈ rays.toList.map direction, v ≠ 0 := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact hnz i (Finset.mem_toList.mp hi)
  obtain ⟨a, ha⟩ := signDensity_cone_residual_unsigned_nonzero cones ray weight
    (rays.toList.map direction) (fun j => (rays \ coneRays j).toList.map direction)
    hlinear hperm hdirs hResolution
  exact ⟨a, by
    simpa only [List.map_map, Finset.prod_map_toList, Function.comp_def, conePointSymbol] using ha⟩

end Erdos269Proof

end

/- Inlined local module SignDensityRationalSymbol. -/
section



/-! A nonzero wall symbol gives a nonzero polynomial in the wall's rational chart. -/
namespace Erdos269Proof

theorem wallRosterSymbol_ne_zero_of_conePointSymbol
    {E σ ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype σ] [DecidableEq ι]
    (basis : Module.Basis σ ℝ E) (rays : Finset ι) (direction : ι → E)
    (cones : Finset J) (coneRays : J → Finset ι) (weight : J → ℝ)
    (coordinate : ι → σ → ℚ) (rationalWeight : J → ℚ) (scale : ℝ)
    (hcoordinate : ∀ i ∈ rays, ∀ j, basis.repr (direction i) j = (coordinate i j : ℝ))
    (hweight : ∀ c ∈ cones, weight c = scale * (rationalWeight c : ℝ))
    (a : E →L[ℝ] ℝ) (hne : conePointSymbol rays direction cones coneRays weight a ≠ 0) :
    wallRosterSymbol rays coordinate cones coneRays rationalWeight ≠ 0 := by
  let x : σ → ℝ := fun j => a (basis j)
  have hvalue (i : ι) (hi : i ∈ rays) :
      a (direction i) = ∑ j, (coordinate i j : ℝ) * x j := by
    conv_lhs => rw [← basis.sum_repr (direction i)]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, hcoordinate i hi, smul_eq_mul]
  have hcompare : conePointSymbol rays direction cones coneRays weight a =
      scale * ∑ c ∈ cones, (rationalWeight c : ℝ) *
        ∏ i ∈ rays \ coneRays c, (∑ j, (coordinate i j : ℝ) * x j) := by
    rw [conePointSymbol, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    rw [hweight c hc, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl (fun i hi => hvalue i (Finset.mem_sdiff.mp hi).1)
  apply wallRosterSymbol_ne_zero_of_real_eval rays coordinate cones coneRays rationalWeight x
  intro hzero
  rw [hcompare, hzero, mul_zero] at hne
  exact hne rfl

end Erdos269Proof

end

/- Inlined local module SignDensityWallRoster. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! A finite cone roster representing the target sign density has a nonzero rational symbol. -/
namespace Erdos269Proof

open MeasureTheory MeasureTheory.Measure
open scoped Distributions

theorem point_roster_partition_of_columns {E ι J : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rays : Finset ι) (direction : ι → E) (cones : Finset J)
    (own : J → Finset ι) {d : ℕ} (column : J → Fin d → ι)
    (hsub : ∀ c ∈ cones, own c ⊆ rays)
    (hown : ∀ c ∈ cones, own c = Finset.univ.image (column c))
    (hinj : ∀ c ∈ cones, Function.Injective (column c)) :
    ∀ c ∈ cones, (rays.toList.map direction).Perm
      (List.ofFn (direction ∘ column c) ++ (rays \ own c).toList.map direction) := by
  intro c hc
  have hcol : ((own c).toList).Perm (List.ofFn (column c)) := by
    apply List.perm_of_nodup_nodup_toFinset_eq (own c).nodup_toList
      (List.nodup_ofFn_ofInjective (hinj c hc))
    rw [Finset.toList_toFinset, hown c hc]
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_ofFn]
  have hmap : ((own c).toList.map direction).Perm (List.ofFn (direction ∘ column c)) := by
    simpa only [List.map_ofFn] using hcol.map direction
  exact (point_roster_partition rays (own c) (hsub c hc) direction).trans
    (hmap.append_right _)

theorem wallRosterSymbol_ne_zero_of_coordinate_density {r d : ℕ} {ι J σ : Type*}
    [DecidableEq ι] [Fintype σ]
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (s : Finset (Fin r))
    (hactive : wallCoordinateActive W ⊆ s)
    (prime : Fin r → ℕ) (hprime : ∀ i, (prime i).Prime) (hprimeInj : Function.Injective prime)
    (μ : Measure W) [IsAddHaarMeasure μ]
    (rays : Finset ι) (direction : ι → W) (cones : Finset J)
    (own : J → Finset ι) (column : J → Fin d → ι) (weight : J → ℝ)
    (hsub : ∀ c ∈ cones, own c ⊆ rays)
    (hown : ∀ c ∈ cones, own c = Finset.univ.image (column c))
    (hcolumn : ∀ c ∈ cones, Function.Injective (column c))
    (hlinear : ∀ c ∈ cones, LinearIndependent ℝ (direction ∘ column c))
    (hnz : ∀ i ∈ rays, direction i ≠ 0)
    {jump : ℝ} (hjump : jump ≠ 0)
    (hsum : (∑ c ∈ cones, weight c • simplicialConeDistribution 0 (direction ∘ column c)) =
      jump • Distribution.ofFun ⊤ (primeSignProduct s prime (wallCoordinateForm W)) μ ⊤)
    (basis : Module.Basis σ ℝ W) (rationalCoordinate : ι → σ → ℚ)
    (rationalWeight : J → ℚ) (haarScale : ℝ)
    (hcoordinate : ∀ i ∈ rays, ∀ j, basis.repr (direction i) j = (rationalCoordinate i j : ℝ))
    (hweight : ∀ c ∈ cones, weight c = haarScale * (rationalWeight c : ℝ)) :
    wallRosterSymbol rays rationalCoordinate cones own rationalWeight ≠ 0 := by
  obtain ⟨a, ha⟩ := signDensity_cone_roster_symbol_nonzero rays direction cones own weight
    (fun c => direction ∘ column c) hlinear
    (point_roster_partition_of_columns rays direction cones own column hsub hown hcolumn)
    hnz _
    (prime_sign_density_resolution_of_coordinate_slice W s hactive μ prime hprime hprimeInj)
    hjump hsum
  exact wallRosterSymbol_ne_zero_of_conePointSymbol basis rays direction cones own weight
    rationalCoordinate rationalWeight haarScale hcoordinate hweight a ha

end Erdos269Proof

end

/- Inlined local module SignDensityClockTargetSymbol. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Nonvanishing for the actual target wall filter of the weighted clock cone roster. -/
namespace Erdos269Proof

open MeasureTheory MeasureTheory.Measure
open scoped Distributions

section TargetSymbol

variable {r d : ℕ} {E σ : Type*} [NormedAddCommGroup E] [wallNormed : NormedSpace ℝ E]
  [wallFinite : FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype σ]
variable {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {u : EuclideanSpace ℝ (Fin r)}
  {ref : Fin r} {split : clockReferenceSection W ref ≃L[ℝ] E × ℝ} {s : Finset (Fin r)}
  {H : ℝ} (D : WeightedMinClockRosterData W u ref split s H)
  (hu : u ∈ W) (hs : ∀ i, 0 < u i) (base : Module.Basis (Fin d) ℝ E)
  (μ : Measure E) [IsAddHaarMeasure μ] (prime : Fin r → ℕ)



















noncomputable def weightedMinClockRayOnSlice (k : (Erdos269Proof.WeightedMinClockBlocks W u ref split s)) (i : (Erdos269Proof.WeightedMinClockCones D d × Fin d)) : (Erdos269Proof.WeightedMinClockWallSlice W u ref split s (D.pair (k))) :=
  ((Erdos269Proof.clockWallGraphBaseEquiv W u ref split (Erdos269Proof.WeightedMinClockBlockPair.p (D.pair (k))) (Erdos269Proof.WeightedMinClockBlockPair.q (D.pair (k))) hu hs (Erdos269Proof.WeightedMinClockBlockPair.transverse (D.pair (k))))).symm (weightedMinClockRay D hu hs i.1 i.2).1

theorem weightedMinClockRayOnSlice_same_block (k : (Erdos269Proof.WeightedMinClockBlocks W u ref split s)) (c : WeightedMinClockFaces D d k)
    (i : Fin d) :
    weightedMinClockRayOnSlice D hu hs (d := d) k (⟨k, c⟩, i) =
      weightedMinClockIntrinsicRay D (d := d) ⟨k, c⟩ i := by
  unfold weightedMinClockRayOnSlice
  rw [weightedMinClockRay_fst_eq_intrinsic, ContinuousLinearEquiv.symm_apply_apply]

open scoped Classical in
theorem weightedMinClock_mem_horizontalWallCones
    (ambientCoordinate : (Erdos269Proof.WeightedMinClockCones D d × Fin d) → σ → ℝ) (normal : σ → ℝ)
    (hnormal : ∀ i : (Erdos269Proof.WeightedMinClockCones D d × Fin d),
      (∑ j, ambientCoordinate i j * normal j) = 0 ↔ (weightedMinClockRay D hu hs i.1 i.2).2 = 0)
    (c : (Erdos269Proof.WeightedMinClockCones D d)) :
    c ∈ ordinarySymbolWallCones (Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d))
      (fun j => Finset.univ.image (Prod.mk j : Fin d → (Erdos269Proof.WeightedMinClockCones D d × Fin d))) ambientCoordinate normal ↔
      ∀ j : Fin d, (weightedMinClockRay D hu hs c j).2 = 0 := by
  classical
  simp only [ordinarySymbolWallCones, Finset.mem_filter, Finset.mem_univ, true_and, hnormal]
  constructor
  · intro h i
    exact h (c, i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · intro h i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact h j

theorem weightedMinClockConeWeight_eq_target_factor
    (k : (Erdos269Proof.WeightedMinClockBlocks W u ref split s)) (coordinate : (Erdos269Proof.WeightedMinClockCones D d × Fin d) → Fin d → ℚ)
    (c : (Erdos269Proof.WeightedMinClockCones D d)) (hc : c.1 = k)
    (hcoordinate : ∀ i j,
      ((Erdos269Proof.weightedMinClockSliceBasis D hu hs base (k))).repr (weightedMinClockRayOnSlice D hu hs k (c, j)) i =
        (coordinate (c, j) i : ℝ)) :
    (Erdos269Proof.weightedMinClockConeWeight D hu hs base μ (fun i => (prime i : ℝ))) c = weightedMinClockWallCommonScale D hu hs base μ prime k *
      (weightedMinClockRationalConeWeight D prime coordinate c : ℝ) := by
  rcases c with ⟨g, c⟩
  change g = k at hc
  subst g
  apply weightedMinClockConeWeight_eq_common_factor D hu hs base μ prime coordinate
  intro i j
  rw [← weightedMinClockRayOnSlice_same_block D hu hs k c j]
  exact hcoordinate i j

private theorem weightedMinClockRayOnSlice_independent (k : (Erdos269Proof.WeightedMinClockBlocks W u ref split s)) (c : (Erdos269Proof.WeightedMinClockCones D d)) :
    LinearIndependent ℝ (weightedMinClockRayOnSlice D hu hs (d := d) k ∘ Prod.mk c) :=
  (weightedMinClockRay_projected_independent D hu hs c).map' ((Erdos269Proof.clockWallGraphBaseEquiv W u ref split (Erdos269Proof.WeightedMinClockBlockPair.p (D.pair (k))) (Erdos269Proof.WeightedMinClockBlockPair.q (D.pair (k))) hu hs (Erdos269Proof.WeightedMinClockBlockPair.transverse (D.pair (k))))).symm.toLinearEquiv.toLinearMap
    (LinearMap.ker_eq_bot.mpr ((Erdos269Proof.clockWallGraphBaseEquiv W u ref split (Erdos269Proof.WeightedMinClockBlockPair.p (D.pair (k))) (Erdos269Proof.WeightedMinClockBlockPair.q (D.pair (k))) hu hs (Erdos269Proof.WeightedMinClockBlockPair.transverse (D.pair (k))))).symm.injective)

private theorem weightedMinClockRayOnSlice_ne_zero (k : (Erdos269Proof.WeightedMinClockBlocks W u ref split s)) (i : (Erdos269Proof.WeightedMinClockCones D d × Fin d)) :
    weightedMinClockRayOnSlice D hu hs (d := d) k i ≠ 0 :=
  (weightedMinClockRayOnSlice_independent D hu hs k i.1).ne_zero i.2


private theorem weightedMinClockBlock_intrinsic_sum_on_filter (k : (Erdos269Proof.WeightedMinClockBlocks W u ref split s)) (cones : Finset (Erdos269Proof.WeightedMinClockCones D d))
    (hcones : ∀ c : (Erdos269Proof.WeightedMinClockCones D d), c ∈ cones ↔ c.1 = k) :
    (∑ c ∈ cones, (Erdos269Proof.weightedMinClockConeWeight D hu hs base μ (fun i => (prime i : ℝ))) c • simplicialConeDistribution 0
      (weightedMinClockRayOnSlice D hu hs (d := d) k ∘ Prod.mk c)) =
    ((Erdos269Proof.forcingCoincidentJump (Erdos269Proof.wallBlockLabels s (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) (Subtype.val (Sigma.fst (k))) (Subtype.val (Sigma.snd (k)))) (fun i => (prime i : ℝ)) (Erdos269Proof.clockGraphSlope W u ref split))) • Distribution.ofFun ⊤ (primeSignProduct s prime (wallCoordinateForm ((Erdos269Proof.WeightedMinClockWallSlice W u ref split s (D.pair (k)))))) ((Erdos269Proof.clockWallGraphHaar W u ref split (Erdos269Proof.WeightedMinClockBlockPair.p (D.pair (k))) (Erdos269Proof.WeightedMinClockBlockPair.q (D.pair (k))) hu hs (Erdos269Proof.WeightedMinClockBlockPair.transverse (D.pair (k))) μ)) ⊤ := by
  classical
  have hfilter : cones = (Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d)).filter (fun c => c.1 = k) := by
    ext c
    simp only [hcones, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilter, Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single k]
  · rw [← weightedMinClockBlock_intrinsic_cone_sum D hu hs base μ prime k]
    apply Finset.sum_congr rfl
    intro c _
    rw [ite_eq_left rfl]
    rw [show weightedMinClockRayOnSlice D hu hs (d := d) k ∘ Prod.mk ⟨k, c⟩ =
      weightedMinClockIntrinsicRay D (d := d) ⟨k, c⟩ from
        funext (weightedMinClockRayOnSlice_same_block D hu hs k c)]
  · intro g _ hne
    simp [hne]
  · simp


include μ in
private theorem weightedMinClock_horizontal_symbol_nonzero_of_filters [DecidableEq (Erdos269Proof.WeightedMinClockCones D d × Fin d)]
    (hprime : ∀ i, (prime i).Prime) (hprimeInj : Function.Injective prime)
    (k : (Erdos269Proof.WeightedMinClockBlocks W u ref split s))
    (hlabels : wallBlockLabels s (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) k.1.val k.2.val = {(D.pair k).p, (D.pair k).q})
    (hactive : wallCoordinateActive ((Erdos269Proof.WeightedMinClockWallSlice W u ref split s (D.pair (k)))) ⊆ s)
    (wallRays : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)) (wallCones : Finset (Erdos269Proof.WeightedMinClockCones D d)) (own : (Erdos269Proof.WeightedMinClockCones D d) → Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d))
    (hown : ∀ c ∈ wallCones, own c = Finset.univ.image (Prod.mk c))
    (hRay : ∀ i : (Erdos269Proof.WeightedMinClockCones D d × Fin d), i ∈ wallRays ↔ (weightedMinClockRay D hu hs i.1 i.2).2 = 0)
    (hConeTangent : ∀ c ∈ wallCones, ∀ i : Fin d, (weightedMinClockRay D hu hs c i).2 = 0)
    (hCone : ∀ c : (Erdos269Proof.WeightedMinClockCones D d), c ∈ wallCones ↔ c.1 = k)
    (coordinate : (Erdos269Proof.WeightedMinClockCones D d × Fin d) → Fin d → ℚ)
    (hcoordinate : ∀ (i : (Erdos269Proof.WeightedMinClockCones D d × Fin d)), (weightedMinClockRay D hu hs i.1 i.2).2 = 0 →
      ∀ j, ((Erdos269Proof.weightedMinClockSliceBasis D hu hs base (k))).repr (weightedMinClockRayOnSlice D hu hs k i) j = (coordinate i j : ℝ)) :
    wallRosterSymbol wallRays coordinate wallCones own
      (weightedMinClockRationalConeWeight D prime coordinate) ≠ 0 := by
  let dir : (Erdos269Proof.WeightedMinClockCones D d × Fin d) → (Erdos269Proof.WeightedMinClockWallSlice W u ref split s (D.pair (k))) := weightedMinClockRayOnSlice D hu hs (d := d) k
  have hsub (c : (Erdos269Proof.WeightedMinClockCones D d)) (hc : c ∈ wallCones) : own c ⊆ wallRays := by
    intro i hi
    rw [hown c hc] at hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact (hRay (c, j)).mpr (hConeTangent c hc j)
  let : IsAddHaarMeasure ((Erdos269Proof.clockWallGraphHaar W u ref split (Erdos269Proof.WeightedMinClockBlockPair.p (D.pair (k))) (Erdos269Proof.WeightedMinClockBlockPair.q (D.pair (k))) hu hs (Erdos269Proof.WeightedMinClockBlockPair.transverse (D.pair (k))) μ)) :=
    clockWallGraphHaar_isAddHaarMeasure W u ref split (D.pair k).p (D.pair k).q
      hu hs (D.pair k).transverse μ
  have hjump : ((Erdos269Proof.forcingCoincidentJump (Erdos269Proof.wallBlockLabels s (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) (Subtype.val (Sigma.fst (k))) (Subtype.val (Sigma.snd (k)))) (fun i => (prime i : ℝ)) (Erdos269Proof.clockGraphSlope W u ref split))) ≠ 0 := by
    rw [hlabels]
    exact forcingCoincidentJump_pair_ne_zero prime hprime (Erdos269Proof.clockGraphSlope W u ref split) (D.pair k).transverse
  let T : 𝓓'((⊤ : TopologicalSpace.Opens ((Erdos269Proof.WeightedMinClockWallSlice W u ref split s (D.pair (k))))), ℝ) :=
    Distribution.ofFun ⊤ (primeSignProduct s prime (wallCoordinateForm ((Erdos269Proof.WeightedMinClockWallSlice W u ref split s (D.pair (k)))))) ((Erdos269Proof.clockWallGraphHaar W u ref split (Erdos269Proof.WeightedMinClockBlockPair.p (D.pair (k))) (Erdos269Proof.WeightedMinClockBlockPair.q (D.pair (k))) hu hs (Erdos269Proof.WeightedMinClockBlockPair.transverse (D.pair (k))) μ)) ⊤
  have hresolution : HasNonzeroPointResolution T :=
    prime_sign_density_resolution_of_coordinate_slice ((Erdos269Proof.WeightedMinClockWallSlice W u ref split s (D.pair (k)))) s hactive ((Erdos269Proof.clockWallGraphHaar W u ref split (Erdos269Proof.WeightedMinClockBlockPair.p (D.pair (k))) (Erdos269Proof.WeightedMinClockBlockPair.q (D.pair (k))) hu hs (Erdos269Proof.WeightedMinClockBlockPair.transverse (D.pair (k))) μ)) prime hprime hprimeInj
  let column : (Erdos269Proof.WeightedMinClockCones D d) → Fin d → (Erdos269Proof.WeightedMinClockCones D d × Fin d) := Prod.mk
  have hperm := point_roster_partition_of_columns wallRays dir wallCones own column hsub hown
    (fun _ _ _ _ hij => congrArg Prod.snd hij)
  have hsum : (∑ c ∈ wallCones, (Erdos269Proof.weightedMinClockConeWeight D hu hs base μ (fun i => (prime i : ℝ))) c • simplicialConeDistribution 0 (dir ∘ column c)) =
      ((Erdos269Proof.forcingCoincidentJump (Erdos269Proof.wallBlockLabels s (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) (Subtype.val (Sigma.fst (k))) (Subtype.val (Sigma.snd (k)))) (fun i => (prime i : ℝ)) (Erdos269Proof.clockGraphSlope W u ref split))) • T :=
    weightedMinClockBlock_intrinsic_sum_on_filter D hu hs base μ prime k wallCones hCone
  obtain ⟨covector, hcovector⟩ := signDensity_cone_roster_symbol_nonzero
    (E := (Erdos269Proof.WeightedMinClockWallSlice W u ref split s (D.pair (k)))) (ι := (Erdos269Proof.WeightedMinClockCones D d × Fin d)) (J := (Erdos269Proof.WeightedMinClockCones D d)) wallRays dir wallCones own (Erdos269Proof.weightedMinClockConeWeight D hu hs base μ (fun i => (prime i : ℝ)))
    (fun c => dir ∘ column c) (fun c _ => weightedMinClockRayOnSlice_independent D hu hs k c)
    hperm (fun i _ => weightedMinClockRayOnSlice_ne_zero D hu hs k i)
    T hresolution hjump hsum
  have hweight (c : (Erdos269Proof.WeightedMinClockCones D d)) (hc : c ∈ wallCones) :
      (Erdos269Proof.weightedMinClockConeWeight D hu hs base μ (fun i => (prime i : ℝ))) c = weightedMinClockWallCommonScale D hu hs base μ prime k *
        (weightedMinClockRationalConeWeight D prime coordinate c : ℝ) :=
    weightedMinClockConeWeight_eq_target_factor D hu hs base μ prime k coordinate c
      ((hCone c).mp hc) (fun i j => hcoordinate (c, j) (hConeTangent c hc j) i)
  exact wallRosterSymbol_ne_zero_of_conePointSymbol ((Erdos269Proof.weightedMinClockSliceBasis D hu hs base (k))) wallRays dir wallCones own (Erdos269Proof.weightedMinClockConeWeight D hu hs base μ (fun i => (prime i : ℝ))) coordinate
    (weightedMinClockRationalConeWeight D prime coordinate)
    (weightedMinClockWallCommonScale D hu hs base μ prime k)
    (fun i hi => hcoordinate i ((hRay i).mp hi)) hweight covector hcovector


include μ in
open scoped Classical in
theorem weightedMinClock_horizontalWall_symbol_nonzero
    (hprime : ∀ i, (prime i).Prime) (hprimeInj : Function.Injective prime)
    (k : (Erdos269Proof.WeightedMinClockBlocks W u ref split s)) (hunique : ∀ g : (Erdos269Proof.WeightedMinClockBlocks W u ref split s), g.1.val = 0 ↔ g = k)
    (hlabels : wallBlockLabels s (Erdos269Proof.clockGraphSlope W u ref split) (Erdos269Proof.clockGraphOffset W u ref split) k.1.val k.2.val = {(D.pair k).p, (D.pair k).q})
    (hactive : wallCoordinateActive ((Erdos269Proof.WeightedMinClockWallSlice W u ref split s (D.pair (k)))) ⊆ s)
    (ambientCoordinate : (Erdos269Proof.WeightedMinClockCones D d × Fin d) → σ → ℝ) (normal : σ → ℝ)
    (hnormal : ∀ i : (Erdos269Proof.WeightedMinClockCones D d × Fin d),
      (∑ j, ambientCoordinate i j * normal j) = 0 ↔ (weightedMinClockRay D hu hs i.1 i.2).2 = 0)
    (coordinate : (Erdos269Proof.WeightedMinClockCones D d × Fin d) → Fin d → ℚ)
    (hcoordinate : ∀ (i : (Erdos269Proof.WeightedMinClockCones D d × Fin d)), (weightedMinClockRay D hu hs i.1 i.2).2 = 0 →
      ∀ j, ((Erdos269Proof.weightedMinClockSliceBasis D hu hs base (k))).repr (weightedMinClockRayOnSlice D hu hs k i) j = (coordinate i j : ℝ)) :
    let own (c : (Erdos269Proof.WeightedMinClockCones D d)) := Finset.univ.image (Prod.mk c : Fin d → (Erdos269Proof.WeightedMinClockCones D d × Fin d))
    let wallRays := ordinarySymbolWallRays (Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d × Fin d)) ambientCoordinate normal
    let wallCones := ordinarySymbolWallCones (Finset.univ : Finset (Erdos269Proof.WeightedMinClockCones D d)) own ambientCoordinate normal
    wallRosterSymbol wallRays coordinate wallCones own
      (weightedMinClockRationalConeWeight D prime coordinate) ≠ 0 := by
  classical
  intro own wallRays wallCones
  have hRay (i : (Erdos269Proof.WeightedMinClockCones D d × Fin d)) : i ∈ wallRays ↔ (weightedMinClockRay D hu hs i.1 i.2).2 = 0 := by
    simpa only [wallRays, ordinarySymbolWallRays, Finset.mem_filter, Finset.mem_univ, true_and]
      using hnormal i
  have hConeTangent (c : (Erdos269Proof.WeightedMinClockCones D d)) : c ∈ wallCones ↔
      ∀ i : Fin d, (weightedMinClockRay D hu hs c i).2 = 0 :=
    weightedMinClock_mem_horizontalWallCones D hu hs ambientCoordinate normal hnormal c
  have hCone (c : (Erdos269Proof.WeightedMinClockCones D d)) : c ∈ wallCones ↔ c.1 = k :=
    (hConeTangent c).trans ((weightedMinClockRay_tangent_iff_graph_zero D hu hs base c).trans
      (hunique c.1))
  exact weightedMinClock_horizontal_symbol_nonzero_of_filters D hu hs base μ prime
    hprime hprimeInj k hlabels hactive wallRays wallCones own (fun _ _ => rfl) hRay
    (fun c hc => (hConeTangent c).mp hc) hCone coordinate hcoordinate

end TargetSymbol

end Erdos269Proof

end

/- Inlined local module OrdinaryWallClockPointBounds. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Assemble the ordinary-wall coefficient from the bounded clock geometry. -/
namespace Erdos269Proof

open Matrix MeasureTheory
open scoped Classical




variable {r d : ℕ} {σ : Type*} [Fintype σ]
variable (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
  (ref p q : Fin r) (hwall : clockWallTargetForm W u ref p q ≠ 0)








variable {H : ℝ} (D : WeightedMinClockRosterData (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) Finset.univ H)
  (hu : u ∈ W) (hs : ∀ i, 0 < u i)
  (basis : Module.Basis (Fin d) ℝ (coordinateZeroSubspace W {p, q}))









private noncomputable abbrev canonicalClockCones (d : ℕ) :=
  WeightedMinClockCones (E := clockWallTargetBase W u ref p q)
    (wallNormed := clockReferenceWallNormedSpace W u ref p q) D d

private noncomputable abbrev canonicalClockDirection (d : ℕ)
    (i : canonicalClockCones W u ref p q hwall D d × Fin d) :
    clockWallTargetBase W u ref p q × ℝ :=
  weightedMinClockRay (E := clockWallTargetBase W u ref p q)
    (wallNormed := clockReferenceWallNormedSpace W u ref p q) D hu hs i.1 i.2


private noncomputable abbrev canonicalClockPair
    (k : WeightedMinClockBlocks (E := clockWallTargetBase W u ref p q)
      (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref
      (clockWallTargetSplit W u ref p q hwall) Finset.univ) :=
  WeightedMinClockRosterData.pair (E := clockWallTargetBase W u ref p q)
    (wallNormed := clockReferenceWallNormedSpace W u ref p q) D k

theorem exists_weightedMinClock_canonical_point_coefficient
    (A : Matrix (Fin r) (Fin d) ℤ) (hAinj : Function.Injective A.mulVec)
    (hbasis : ∀ j, (basis j : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (A.col j))
    (chart : ((Erdos269Proof.clockWallTargetBase W u ref p q) × ℝ) ≃L[ℝ] (σ → ℝ)) (hpq : p ≠ q)
    (hlevels : @transverseWallPhaseBlocks (Fin r) (clockWallTargetBase W u ref p q) _
      (clockReferenceWallNormedSpace W u ref p q) ((Finset.univ : Finset (Fin r))) (clockWallTargetSlope W u ref p q hwall) (clockWallTargetOffset W u ref p q hwall) 0 = {(clockWallTargetOffset W u ref p q hwall) p})
    (hlabels : @wallBlockLabels (Fin r) (clockWallTargetBase W u ref p q) _
      (clockReferenceWallNormedSpace W u ref p q) ((Finset.univ : Finset (Fin r))) (clockWallTargetSlope W u ref p q hwall) (clockWallTargetOffset W u ref p q hwall) 0 ((clockWallTargetOffset W u ref p q hwall) p) = {p, q})
    (hpick : WeightedMinClockBlockPair.p (E := clockWallTargetBase W u ref p q)
      (wallNormed := clockReferenceWallNormedSpace W u ref p q)
      (canonicalClockPair W u ref p q hwall D (clockWallTargetBlockIndex W u ref p q hwall
        Finset.univ (Finset.mem_univ p) (Finset.mem_univ q))) = p)
    (hqick : WeightedMinClockBlockPair.q (E := clockWallTargetBase W u ref p q)
      (wallNormed := clockReferenceWallNormedSpace W u ref p q)
      (canonicalClockPair W u ref p q hwall D (clockWallTargetBlockIndex W u ref p q hwall
        Finset.univ (Finset.mem_univ p) (Finset.mem_univ q))) = q)
    (prime : Fin r → ℕ) (hprime : ∀ i, (prime i).Prime) (hprimeInj : Function.Injective prime)
    {c κ R h δ m scaleDepth chartHeight dualHeight gapDepth G : ℝ}
    (hsep : PrimeLogSeparation prime c κ) (hc : 0 < c) (hκ : 0 ≤ κ) (hR : 1 ≤ R)
    (hh : 0 ≤ h) (hm : 0 < m) (hmin : ∀ i, m ≤ u i) (hprimeMin : ∀ i, m ≤ spectralReciprocals prime i)
    (hnear : ∀ i, |u i - spectralReciprocals prime i| ≤ δ)
    (hbudget : 2 * R ^ h * (δ / m ^ 2) ≤ c * (R ^ h) ^ (-κ) / 2)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ R ^ h) (hH : H ≤ R ^ h)
    (hchartHeight : 0 ≤ chartHeight) (hdualHeight : 0 ≤ dualHeight) (hgapDepth : 0 ≤ gapDepth)
    (hG : 0 < G) (hjump : G ≤ |clockWallTargetJump W u ref p q prime|)
    (hgap : R ^ (-gapDepth) ≤ min 1 (c / 2) * R ^ (-(h * κ))) :
    let wallSpace := clockReferenceWallNormedSpace W u ref p q
    let split := clockWallTargetSplit W u ref p q hwall
    let cones : Finset (canonicalClockCones W u ref p q hwall D d) := Finset.univ
    let rays : Finset (canonicalClockCones W u ref p q hwall D d × Fin d) := Finset.univ
    let own (k : canonicalClockCones W u ref p q hwall D d) := Finset.univ.image (Prod.mk k)
    let direction := canonicalClockDirection W u ref p q hwall D hu hs d
    let base := basis.map (clockWallTargetSliceEquiv W u ref p q hu hs).toLinearEquiv
    let μ := @volume (clockWallTargetBase W u ref p q) _
    let weight : canonicalClockCones W u ref p q hwall D d → ℝ :=
      @weightedMinClockConeWeight witnessLatticeDiscrete columnSpaceLatticeFull r d (clockWallTargetBase W u ref p q) _ wallSpace _
        W u ref split Finset.univ H D hu hs base μ (fun i => (prime i : ℝ))
    let M := wallIntegerBasisCoordinateBound r d (R ^ h) * (1 + ‖u‖ / |u p|)
    let normal := wallCovectorCoordinates ((clockWallTargetSplit W u ref p q hwall).trans chart)
      (clockWallTargetForm W u ref p q)
    let wallRays := ordinarySymbolWallRays rays (fun i => chart (direction i)) normal
    let wallCones := ordinarySymbolWallCones cones own (fun i => chart (direction i)) normal
    let bound := (Nat.factorial d : ℝ) * ((r : ℝ) * (R ^ h) ^ 2) ^ d
    let qcount := wallCones.card + wallRays.card * Fintype.card (Fin d) * (wallRays.card - d)
    let exponent := scaleDepth + chartHeight * (qcount : ℝ) +
      (gapDepth + dualHeight) * (rays.card : ℝ)
    let cost := wallInterpolationCost rays.card * (rays.card + 1 : ℝ) ^ Fintype.card σ *
      (rays.card + 1 : ℝ) ^ rays.card
    R ^ (-scaleDepth) ≤ ((Nat.factorial d : ℝ) * M ^ d)⁻¹ * G →
    bound ≤ R ^ chartHeight → bound ^ d ≤ R ^ chartHeight →
    (∏ i, (prime i : ℝ)) * (Nat.factorial d : ℝ) * bound ^ d ≤ R ^ chartHeight →
    (2 / m) * (2 * ‖chart.symm.toContinuousLinearMap‖) ≤ R ^ dualHeight →
    (d : ℝ) * M * ((wallRays.card - d : ℕ) : ℝ) * (2 * ‖chart.symm.toContinuousLinearMap‖) ≤
      R ^ dualHeight →
    ∃ α, 0 < R ^ (-exponent) / cost ∧ R ^ (-exponent) / cost ≤
      |(@pointDistributionCoordinateSymbol (clockWallTargetBase W u ref p q × ℝ) σ _
        (@Prod.normedSpace ℝ (clockWallTargetBase W u ref p q) ℝ _ _ _ wallSpace _) _ _ _
        (({()} : Finset Unit) ×ˢ cones)
        (fun jc => (1 : ℝ) * weight jc.2) chart
        (fun jc => pointDirectionTuple (rays.card - d) ((rays \ own jc.2).toList.map direction))).coeff α| := by
  intro wallSpace split cones rays own direction base μ weight M normal wallRays wallCones bound qcount exponent cost
    hscale hbound hboundPow hweight hnormal hlift
  have wallFinite : FiniteDimensional ℝ (clockWallTargetBase W u ref p q) := Module.Finite.of_basis base
  obtain ⟨coordinate, hden, hdenBound, hnormal', hzero, hgap', hgeometry, hcoord, hlift'⟩ :=
    exists_weightedMinClock_quantitative_coordinates W u ref p q hwall D hu hs basis A hAinj hbasis chart
      hpq hsep hc hκ hR hh hm hmin hprimeMin hnear hbudget hA hH (B := R ^ dualHeight) hnormal hlift
  let target := clockWallTargetBlockIndex W u ref p q hwall Finset.univ
    (Finset.mem_univ p) (Finset.mem_univ q)
  let pair := canonicalClockPair W u ref p q hwall D target
  let left := WeightedMinClockBlockPair.p (E := clockWallTargetBase W u ref p q)
    (wallNormed := wallSpace) pair
  let right := WeightedMinClockBlockPair.q (E := clockWallTargetBase W u ref p q)
    (wallNormed := wallSpace) pair
  have hLeft : left = p := hpick
  have hRight : right = q := hqick
  have hpow : 1 ≤ R ^ h := Real.one_le_rpow hR hh
  have hScaleAbs : R ^ (-scaleDepth) ≤ |weightedMinClockWallCommonScale
      (E := clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q)
      D hu hs base μ prime target| := by
    rw [weightedMinClockWallCommonScale_target W u ref p q hwall (Finset.mem_univ p) (Finset.mem_univ q)
      hu hs D basis hpq prime hpick hqick hlabels, abs_neg]
    exact hscale.trans (clockWallTarget_scale_lower W u ref p q hwall hu hs basis A hAinj hbasis
      prime hpow hA hG hjump).2
  have hunique (k : WeightedMinClockBlocks (E := clockWallTargetBase W u ref p q)
      (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref split Finset.univ) :
      k.1.val = 0 ↔ k = target := by
    constructor
    · exact clockWallTargetBlockIndex_unique W u ref p q hwall Finset.univ (Finset.mem_univ p)
        (Finset.mem_univ q) hlevels k
    · rintro rfl
      rfl
  have hlabels' : @wallBlockLabels (Fin r) (clockWallTargetBase W u ref p q) _
      (clockReferenceWallNormedSpace W u ref p q) Finset.univ
      (clockWallTargetSlope W u ref p q hwall) (clockWallTargetOffset W u ref p q hwall)
      target.1.val target.2.val = {left, right} := by
    rw [hLeft, hRight]
    exact hlabels
  have hcoordTarget (i : canonicalClockCones W u ref p q hwall D d × Fin d)
      (hi : (direction i).2 = 0) (j : Fin d) :
      (@weightedMinClockSliceBasis witnessLatticeDiscrete columnSpaceLatticeFull r d (clockWallTargetBase W u ref p q) _ wallSpace
        W u ref split Finset.univ H D hu hs base target).repr
        (@weightedMinClockRayOnSlice witnessLatticeDiscrete columnSpaceLatticeFull r d (clockWallTargetBase W u ref p q) _ wallSpace
          W u ref split Finset.univ H D hu hs target i) j = (coordinate i j : ℝ) := by
    let g := clockWallGraphBaseEquiv (E := clockWallTargetBase W u ref p q)
      (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref split
      left right hu hs
      (WeightedMinClockBlockPair.transverse (E := clockWallTargetBase W u ref p q)
        (wallNormed := wallSpace) pair)
    change (base.map g.symm.toLinearEquiv).repr (g.symm (direction i).1) j = _
    rw [Module.Basis.map_repr, LinearEquiv.trans_apply]
    change base.repr (g (g.symm (direction i).1)) j = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hcoord i hi j
  have hnonzero := weightedMinClock_horizontalWall_symbol_nonzero
    (r := r) (d := d) (E := clockWallTargetBase W u ref p q) (σ := σ)
    (wallNormed := wallSpace) (wallFinite := wallFinite) (split := split)
    D hu hs base μ prime hprime hprimeInj target hunique hlabels' (Finset.subset_univ _)
    (fun i => chart (direction i)) normal hzero coordinate hcoordTarget
  exact exists_weightedMinClock_point_coefficient
    (r := r) (d := d) (E := clockWallTargetBase W u ref p q) (σ := σ)
    (wallNormed := wallSpace) (wallFinite := wallFinite) (split := split)
    D hu hs base μ prime hprime target hunique chart normal hzero coordinate hcoord
    (scaleDepth := scaleDepth) hR hchartHeight hdualHeight hgapDepth hScaleAbs hnormal'
    (fun i hi => hgap.trans (hgap' i hi)) (B := bound) hden
    (fun i hi j => (hgeometry i hi j).1) (fun i hi j => (hgeometry i hi j).2) (hdenBound.trans hbound)
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) hdenBound d).trans hboundPow) hbound hweight hnonzero hlift'

end Erdos269Proof

end

/- Inlined local module OrdinaryWallPointLoss. -/
section


/-! Uniform inverse-power costs from dimension and roster ceilings. -/
namespace Erdos269Proof

noncomputable def wallPointCoefficientCost (N dim : ℕ) : ℝ :=
  wallInterpolationCost N * (N + 1 : ℝ) ^ dim * (N + 1 : ℝ) ^ N

theorem wallPointCoefficientCost_pos (N dim : ℕ) : 0 < wallPointCoefficientCost N dim := by
  unfold wallPointCoefficientCost
  exact mul_pos (mul_pos (wallInterpolationCost_pos _) (by positivity)) (by positivity)

theorem exists_wallPointCoefficientCost_cap (rayMax dim : ℕ) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ N ≤ rayMax, wallPointCoefficientCost N dim ≤ cap := by
  let S := Finset.range (rayMax + 1)
  let cap := 1 + ∑ N ∈ S, wallPointCoefficientCost N dim
  refine ⟨cap, add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun N _ => (wallPointCoefficientCost_pos N dim).le)), ?_⟩
  intro N hN
  exact (Finset.single_le_sum (fun k _ => (wallPointCoefficientCost_pos k dim).le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hN) : N ∈ S)).trans (le_add_of_nonneg_left zero_le_one)

theorem wall_point_coefficient_exponent_le
    {nWallCones nWallRays nRays kWall d coneMax rayMax : ℕ}
    (hcones : nWallCones ≤ coneMax) (hwallRays : nWallRays ≤ nRays)
    (hRays : nRays ≤ rayMax) (hk : kWall ≤ nWallRays)
    {scaleDepth chartHeight gapDepth dualHeight : ℝ}
    (hchart : 0 ≤ chartHeight) (hgap : 0 ≤ gapDepth) (hdual : 0 ≤ dualHeight) :
    scaleDepth + chartHeight * ((nWallCones + nWallRays * d * kWall : ℕ) : ℝ) +
      (gapDepth + dualHeight) * (nRays : ℝ) ≤
    scaleDepth + chartHeight * ((coneMax + rayMax * d * rayMax : ℕ) : ℝ) +
      (gapDepth + dualHeight) * (rayMax : ℝ) := by
  have hwallRayCap := hwallRays.trans hRays
  have hkCap := hk.trans hwallRayCap
  have hN := Nat.add_le_add hcones
    (Nat.mul_le_mul (Nat.mul_le_mul_right d hwallRayCap) hkCap)
  have hNreal : ((nWallCones + nWallRays * d * kWall : ℕ) : ℝ) ≤
      ((coneMax + rayMax * d * rayMax : ℕ) : ℝ) := by exact_mod_cast hN
  have hRaysReal : (nRays : ℝ) ≤ rayMax := by exact_mod_cast hRays
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hNreal hchart))
    (mul_le_mul_of_nonneg_left hRaysReal (add_nonneg hgap hdual))

/-- Combining the coefficient and operator estimates loses one fixed inverse power of height. -/
theorem wall_point_bump_power_lower {R w cost cap normBound C exponent exponentCap rayExponent : ℝ}
    (hR : 1 ≤ R) (hw : 0 < w) (hcost : 0 < cost) (hnorm : 0 < normBound) (hC : 0 < C)
    (hcostCap : cost ≤ cap) (hNormCap : normBound ≤ R ^ rayExponent)
    (hExponent : exponent ≤ exponentCap) :
    w * R ^ (-(exponentCap + rayExponent)) / (2 * cap * C) ≤
      (R ^ (-exponent) / cost) * w / (2 * normBound * C) := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hcap : 0 < cap := hcost.trans_le hcostCap
  have hleft : w * R ^ (-(exponentCap + rayExponent)) / (2 * cap * C) =
      (R ^ (-exponentCap) / cap) * w / (2 * R ^ rayExponent * C) := by
    rw [neg_add, Real.rpow_add hRpos, Real.rpow_neg hRpos.le rayExponent]
    field_simp [hcap.ne', hC.ne', (Real.rpow_pos_of_pos hRpos rayExponent).ne']
  rw [hleft]
  have hp := Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg hExponent)
  gcongr

theorem exists_wall_height_constant_exponent (C : ℝ) :
    ∃ a : ℕ, ∀ R ≥ (2 : ℝ), C ≤ R ^ (a : ℝ) := by
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨a, fun R hR => ?_⟩
  rw [Real.rpow_natCast]
  exact ha.le.trans (pow_le_pow_left₀ (by norm_num) hR _)

theorem exists_wall_height_constant_inverse_exponent {C : ℝ} (hC : 0 < C) :
    ∃ a : ℕ, ∀ R ≥ (2 : ℝ), R ^ (-(a : ℝ)) ≤ C := by
  obtain ⟨a, ha⟩ := exists_wall_height_constant_exponent C⁻¹
  refine ⟨a, fun R hR => ?_⟩
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  rw [Real.rpow_neg hRpos.le]
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hC) (ha R hR)

theorem wall_ray_product_power_le {R B h : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B) (hh : 0 ≤ h)
    (hRay : B ≤ R ^ h) {n N : ℕ} (hn : n ≤ N) : B ^ n ≤ R ^ (h * (N : ℝ)) := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  calc
    _ ≤ (R ^ h) ^ n := pow_le_pow_left₀ hB hRay _
    _ = R ^ (h * (n : ℝ)) := (Real.rpow_mul_natCast hRpos.le h _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hh)

end Erdos269Proof

end
