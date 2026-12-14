import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part042MeasurementScales
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part058SubmoduleValuation
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part092Obstruction

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds.MeasurementContrasts
section

/-!
# The comparison of test measurements

A linear combination of the measurements must be nonpositive for a feasible
test system. Apply the lower or upper rank bound as appropriate to each term.
The leading terms cancel, and each active layer contributes a gain proportional
to the polynomial dimension. The errors are controlled when the truncation
order is a sufficiently large fixed multiple of the polynomial degree.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds

open PolyAction FilteredTestSystem

/-! ## Choosing the degrees -/

private lemma growth {n h L : ℕ} (d : ℕ) (hn : h ≤ n) (hL : 1 ≤ L) :
    (L * d) ^ h ≤ L ^ n * n.factorial * Fintype.card (Mon (Fin h) d) := by
  rw [mul_pow, mul_assoc, Mon.card, Fintype.card_fin]
  apply Nat.mul_le_mul (pow_le_pow_right₀ hL hn)
  calc
    d ^ h ≤ (d + 1) ^ h := Nat.pow_le_pow_left (Nat.le_succ _) h
    _ ≤ (d + 1).ascFactorial h := Nat.pow_succ_le_ascFactorial ..
    _ = _ := Nat.ascFactorial_eq_factorial_mul_choose d h
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.factorial_le hn)

/-- Choose the ratio R/d first, then d. -/
theorem ExistsSeparatedDegrees.holds : ExistsSeparatedDegrees := by
  intro η hη n
  obtain ⟨L, hL⟩ := exists_nat_gt (max 1 (13 / η))
  obtain ⟨hL₁, hL₂⟩ := max_lt_iff.mp hL
  rw [div_lt_iff₀ hη] at hL₂
  have hL : 1 < L := by exact_mod_cast hL₁
  let d := L ^ n * n.factorial
  have hd : 0 < d := Nat.mul_pos (Nat.pow_pos (by omega)) n.factorial_pos
  refine ⟨d, L * d, hd, ?_, ?_⟩
  · simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hL hd
  intro h _hh hn q
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hsmall : (↑(L * d) : ℝ) ^ h ≤ (d : ℝ) * q := by
    unfold q
    exact_mod_cast growth d hn hL.le
  calc
    _ ≤ _ := add_le_add le_rfl hsmall
    _ = (q * d) * 13 := by ring
    _ < (q * d) * (L * η) :=
      mul_lt_mul_of_pos_left hL₂ (mul_pos hq (Nat.cast_pos.mpr hd))
    _ = _ := by rw [Nat.cast_mul L d]; ring

/-! ## Targets -/

/-- Signed comparison between measurements. -/
def Signed (a b : Test → ℝ) : Prop :=
  ∀ t, if t.lower then a t ≤ b t else b t ≤ a t

variable (r : FilteredTestSystem)

/-- Raw value given a weight on each wire and an overall bonus B. -/
def raw (w : r.Wire → ℝ) (B : ℝ) (t : Test) : ℝ :=
  ∑ j : r.Keys t, (B + w j.val)

/-- Layer k, jet order R − 1 − k. -/
def fee (Δ : ℕ → ℝ) (k : ℕ) (t : Test) : ℝ :=
  Δ k * r.bound true t (r.R - 1 - k) +
  (1 - Δ k) * r.bound false t (r.R - 1 - k)

/-- The target as a function of test. -/
def target (w : r.Wire → ℝ) (B : ℝ) (Δ : ℕ → ℝ) (t : Test) : ℝ :=
  2 * (raw r w B t - ∑ k ∈ Finset.range r.R, fee r Δ k t)

/-! ## The contrast -/

private def q : ℝ := Fintype.card r.shape.Pin

private lemma q_nn : 0 ≤ q r := Nat.cast_nonneg _

private def contrast : (Test → ℝ) →ₗ[ℝ] ℝ :=
  let p : Test → (Test → ℝ) →ₗ[ℝ] ℝ := fun t => LinearMap.proj t
  p .PI - p .I - q r •
    (p .Top + p .B + p .V + p .Pc + p .XTV -
      p .G - p .VB - p .VQ - p .PcTN - p .XTVout)

private lemma contrast_apply (m : Test → ℝ) :
    contrast r m = m .PI - m .I - q r *
      (m .Top + m .B + m .V + m .Pc + m .XTV -
        m .G - m .VB - m .VQ - m .PcTN - m .XTVout) := by
  simp [contrast]

private lemma contrast_mono {a b : Test → ℝ} (h : Signed a b) :
    contrast r a ≤ contrast r b := by
  rw [contrast_apply, contrast_apply]
  refine sub_le_sub (sub_le_sub (h .PI) (h .I)) (mul_le_mul_of_nonneg_left ?_ (q_nn r))
  refine sub_le_sub ?_ (h .XTVout)
  refine sub_le_sub ?_ (h .PcTN)
  refine sub_le_sub ?_ (h .VQ)
  refine sub_le_sub ?_ (h .VB)
  refine sub_le_sub ?_ (h .G)
  refine add_le_add ?_ (h .XTV)
  refine add_le_add ?_ (h .Pc)
  refine add_le_add ?_ (h .V)
  exact add_le_add (h .Top) (h .B)

private lemma contrast_feas {m : Test → ℝ} (h : r.Feasible m) :
    contrast r m ≤ 0 := by
  rw [contrast_apply]
  exact sub_nonpos.mpr h

/-! ## Contrast of raw values

All contributions cancel except polynomial wires and the debit of
one constant wire per dimension.
-/

private def hit (s : Shade) (z : ℝ) (t : Test) : ℝ := if t.picks s then z else 0

private def toll (s : Shade) (z : ℝ) : ℝ :=
  match s with
  | .Ph => z
  | .Pc => z - q r * z
  | _ => 0

private lemma contrast_hit (s : Shade) (z : ℝ) :
    contrast r (hit s z) = toll r s z := by
  rw [contrast_apply]
  cases s <;> simp +decide [hit, toll]

private lemma sum_toll (z : r.Wire → ℝ) :
    ∑ i, toll r (r.shade i) (z i) = (∑ j, z (r.pin j)) - q r * z (r.pin 0) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have ho i : toll r (r.shade (.inl i)) (z (.inl i)) = 0 := rfl
  have ht i : toll r (r.shade (.inr (.inl i))) (z (r.tag i)) = 0 := by
    cases i <;> rfl
  have hp i : toll r (r.shade (.inr (.inr i))) (z (r.pin i)) =
      z (r.pin i) - if i = 0 then q r * z (r.pin i) else 0 := by
    rw [r.shade_pin]
    split
    · rfl
    · rw [sub_zero]; rfl
  simp only [ho, ht, hp, Finset.sum_sub_distrib, Finset.sum_const_zero, zero_add,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable (w : r.Wire → ℝ) (B : ℝ)

private lemma contrast_raw :
    contrast r (raw r w B) = (∑ j, w (r.pin j)) - q r * w (r.pin 0) := by
  have rebuild : raw r w B = ∑ i, hit (r.shade i) (B + w i) := by
    funext t
    rw [Finset.sum_apply]
    symm
    change (∑ i, if r.allowed t i then (B + w i) else 0) = _
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  rw [rebuild, map_sum]
  simp_rw [contrast_hit]
  rw [sum_toll r (fun i => B + w i), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  unfold q
  ring

private lemma contrast_raw_lower (hw : ∀ i, 0 ≤ w i) (hpc : w (r.pin 0) ≤ 10 * r.d) :
    -(q r * (10 * r.d)) ≤ contrast r (raw r w B) := by
  rw [contrast_raw, ← zero_sub]
  exact sub_le_sub (Finset.sum_nonneg fun _ _ => hw _)
    (mul_le_mul_of_nonneg_left hpc (q_nn r))

/-! ## Contrast of a layer's fees -/

private def error (i : ℕ) : ℝ := Fintype.card (Mon (Fin (r.h - 1)) i)

private lemma contrast_bound (active : Bool) (i : ℕ) :
    contrast r (fun t => r.bound active t i) =
      r.pinCount (r.R - 1 - i) + q r * r.constCount (r.R - 1 - i) +
      (if active then 1 else 0 : ℝ) * (error r i - q r) := by
  rw [contrast_apply]
  simp only [bound, error]
  ring

variable (Δ : ℕ → ℝ)

private lemma contrast_fee {k : ℕ} (hk : k < r.R) :
    contrast r (fee r Δ k) =
      r.pinCount k + q r * r.constCount k +
      (Δ k * error r (r.R - 1 - k) - Δ k * q r) := by
  let i := r.R - 1 - k
  have hi : r.R - 1 - i = k := by unfold i; omega
  change contrast r (Δ k • (fun t => r.bound true t i)
        + (1 - Δ k) • (fun t => r.bound false t i)) = _
  rw [map_add, map_smul, map_smul, contrast_bound, contrast_bound, hi]
  simp only [Bool.false_eq_true, ite_true, ite_false, smul_eq_mul]
  ring

private lemma pin_upper (k : ℕ) : r.pinCount k ≤ q r * r.constCount k := by
  rw [constCount]
  split
  · rw [mul_one]
    exact Nat.cast_le.mpr (Fintype.card_subtype_le _)
  · rw [mul_zero]
    have : IsEmpty {j : r.shape.Pin // k < r.shape.grade (r.pin j)} := ⟨by
      rintro ⟨j, hj⟩
      rw [r.grade_pin] at hj
      omega⟩
    simp [pinCount]

private lemma error_upper {i : ℕ} (hi : i < r.R) :
    error r i ≤ (r.R : ℝ) ^ (r.h - 1) := by
  unfold error
  have := Mon.card_le (Fin (r.h - 1)) i
  rw [Fintype.card_fin] at this
  exact_mod_cast this.trans (Nat.pow_le_pow_left hi _)

private lemma sum_constCount :
    ∑ k ∈ Finset.range r.R, r.constCount k = (r.d : ℝ) := by
  have hcut : {k ∈ Finset.range r.R | k < r.d} = Finset.range r.d := by
    ext
    simp only [Finset.mem_filter, Finset.mem_range]
    have := r.hdR
    omega
  simp_rw [constCount]
  rw [← Finset.sum_filter, hcut]
  simp

variable {η : ℝ}

private lemma fees_upper (hh : 0 < r.h) (hΔ : ∀ k < r.R, η ≤ Δ k ∧ Δ k ≤ 1) :
    contrast r (∑ k ∈ Finset.range r.R, fee r Δ k) ≤
    q r * r.d + q r * r.d + ((r.R : ℝ) ^ r.h - r.R * (η * q r)) := by
  rw [map_sum]
  calc
    _ ≤ ∑ k ∈ Finset.range r.R,
          (q r * r.constCount k + q r * r.constCount k +
            ((r.R : ℝ) ^ (r.h - 1) - η * q r)) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_range] at hk
        rw [contrast_fee r Δ hk]
        refine add_le_add (add_le_add (pin_upper ..) le_rfl)
          (sub_le_sub ?_ (mul_le_mul_of_nonneg_right (hΔ k hk).1 (q_nn r)))
        exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (hΔ k hk).2).trans
          (error_upper r (by omega))
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_constCount,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
          ← pow_succ', Nat.sub_add_cancel hh]

/-- The numerical obstruction. -/
lemma not_feasible
    (hw : ∀ i, 0 ≤ w i) (hpc : w (r.pin 0) ≤ 10 * r.d)
    (hh : 0 < r.h) (hn : r.h ≤ r.n)
    (hΔ : ∀ k < r.R, η ≤ Δ k ∧ Δ k ≤ 1)
    (space : DegreesSeparated η r.n r.d r.R)
    {m : Test → ℝ} (meet : Signed (target r w B Δ) m) :
    ¬ r.Feasible m := by
  intro h
  apply not_lt_of_ge ((contrast_mono r meet).trans (contrast_feas r h))
  have : target r w B Δ = (2 : ℝ) • (raw r w B - ∑ k ∈ Finset.range r.R, fee r Δ k) := by
    funext t
    simp only [target, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
  rw [this, map_smul, map_sub, smul_eq_mul]
  apply mul_pos (by norm_num)
  apply lt_of_lt_of_le _ (sub_le_sub (contrast_raw_lower r w B hw hpc)
    (fees_upper r Δ hh hΔ))
  specialize space r.h hh hn
  change q r * 12 * r.d + _ < q r * η * r.R at space
  linear_combination space

end OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds.LengthObstruction
section

/-!
# Length bounds for restricted filtrations

Restrict the filtration along an integral injection that splits compatibly
with the weights. The lower bound uses frames over two residue fields to turn
layer ranks into counts. The upper bound keeps the ranks from a third
reduction on those layers where the coordinates split. The two resulting
frames may differ.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds
open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Specialization LocalJets MatrixModels Matrix

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Weighted split injection. -/
structure Weighted (w : I → ℕ) (v : J → ℕ) (M : Matrix I J ℤ) : Prop where
  forward : PreservesWeights v w M
  split : ∃ L : Matrix J I ℤ, L * M = 1 ∧ PreservesWeights w v L

variable {w : I → ℕ} {v : J → ℕ} {M : Matrix I J ℤ}

omit [DecidableEq I] in
lemma Weighted.injective (h : Weighted w v M) (R : Type) [CommRing R] :
    Function.Injective (intMatrixCast R M).mulVecLin := by
  obtain ⟨L, hs, -⟩ := h.split
  apply Function.LeftInverse.injective (g := (intMatrixCast R L).mulVecLin)
  intro x
  change _ *ᵥ (_ *ᵥ x) = _
  rw [mulVec_mulVec, intMatrixCast_mul_eq_one _ hs, one_mulVec]

variable {ι : Type}

section Frames

variable {u : Ultrafilter ι} {K S : LogScale u} {a : WeightScale K}
variable {N D : ℕ} {X : Profile u I}

/-- Both filtrations bounded by D. -/
def Depth (D : ℕ) (X : Profile u I) : Prop :=
  (∀ i, X.act.degree i ≤ D) ∧ (∀ i, X.dorm.degree i ≤ D)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma glow_const (M : Matrix I J ℤ) :
    (matrixGerm u (fun _ => M)).map (glow u) = intMatrixCast _ M := by
  rw [matrixGerm_const, Matrix.map_map]
  change M.map ⇑((glow u).comp (constGerm u)) = _
  rw [RingHom.ext_int ((glow u).comp (constGerm u)) (Int.castRingHom _)]

lemma RealizesLayerRanks.bound {F : Type} [Field F] {p : RZ.Place (UltraGerm u ℂ) F}
    {A : Frame I (UltraGerm u ℂ)} {B : Frame J (UltraGerm u ℂ)} (h : RealizesLayerRanks p A M B)
    (b : ∀ i, A.degree i ≤ D) : ∀ j, B.degree j ≤ D := by
  intro j
  obtain ⟨i, eq⟩ := h.inherits j
  exact eq ▸ b i

omit [Fintype J] [DecidableEq I] in
lemma Weighted.fwd (h : Weighted w v M) : PreservesWeights v w (matrixGerm u (fun _ => M)) := by
  rw [matrixGerm_const]
  exact h.forward.map' _ (map_zero _)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma sub_const (r : LogScale u) (M : Matrix I J ℤ) :
    r.All .sub (matrixGerm u (fun _ => M)) :=
  fun i j => r.sub_const (M i j)

lemma lower_profile (mid : IntermediateScale K S)
    (hX : X.ScaledTame a S N) (h : Weighted X.wt v M) (hv : ∀ j, v j ≤ N) :
    ∃ Y : Profile u J, Y.wt = v ∧ Y.ScaledTame a S N ∧
      RealizesLayerRanks (moderatePlace K) X.act M Y.act ∧ RealizesLayerRanks (LocalJets.subexponentialPlace S) X.dorm M Y.dorm ∧
      Y.Arrow K S X (matrixGerm u (fun _ => M)) := by
  have fog (x : UltraGerm u ℂ) (hx : K.log.Mild x) : x ∈ (LocalJets.subexponentialPlace S).dom :=
    (mem_subexponentialPlace S).mpr (hx.stepUp mid.lower)
  have flare (x : UltraGerm u ℂ) (hx : S.Mild x) : x ∈ (moderatePlace K).dom :=
    (mem_moderatePlace K).mpr (hx.stepUp mid.upper).toMild
  obtain ⟨L, hs, -⟩ := h.split
  obtain ⟨U, rU, gU, hU⟩ := lower_frame (moderatePlace K) X.act a v hs
    (fun _ hx => flare _ (hx.stepUp mid.lower).toMild)
    (fun i j => flare _ (hX.act.val i j)) (fun i j => flare _ (hX.act.rev i j))
  obtain ⟨V, rV, gV, hV⟩ := lower_frame (LocalJets.subexponentialPlace S) X.dorm a v hs fog
    (fun i j => fog _ (hX.mild.val i j)) (fun i j => fog _ (hX.mild.rev i j))
  refine ⟨⟨v, U, V⟩, rfl, ?_, rU, rV, ?_⟩
  · exact ⟨hv, rU.bound hX.act_le, rV.bound hX.dorm_le,
      ((a.mild_of_dress v gU).stepUp mid.lower).toMild, gV⟩
  · refine ⟨sub_const _ _, h.fwd, ?_, ?_⟩
    · intro i j hij
      rw [glow_const]
      exact (moderatePlace_maps_zero K).mp (hU i j hij)
    · intro i j hij
      rw [glow_const]
      exact (subexponentialPlace_maps_zero S).mp (hV i j hij)

lemma arrow_flat {A : Frame I (UltraGerm u ℂ)} {B : Frame J (UltraGerm u ℂ)}
    (h : A.degree = fun _ => 0) {P : Matrix I J (UltraGerm u ℂ)} : B.Arrow A P := by
  intro i j hij
  rw [h] at hij
  dsimp at hij
  omega

lemma upper_profile (hX : X.ScaledTame a S N)
    (h : Weighted X.wt v M) (hv : ∀ j, v j ≤ N) :
    ∃ (Y : Profile u J) (Z : Profile u I),
      Y.wt = v ∧ Y.ScaledTame a S N ∧ Z.ScaledTame a S N ∧
      RealizesLayerRanks (moderatePlace S) X.act M Y.act ∧ (∀ j, Y.dorm.degree j = 0) ∧
      X.Arrow K S Z 1 ∧ Y.Inj K S Z (matrixGerm u (fun _ => M)) := by
  obtain ⟨L, hs, hw⟩ := h.split
  obtain ⟨B, rB, gB, d, hd, aB, ret⟩ := upper_frame X.act hX.act hs
  let Y : Profile u J := ⟨v, B, ⟨fun _ => 0, 1⟩⟩
  let Z : Profile u I := ⟨X.wt, regrade X.act d, regrade X.dorm (fun _ => 0)⟩
  refine ⟨Y, Z, rfl, ?_, ?_, rB, fun _ => rfl, ?_, ?_⟩
  · refine ⟨hv, rB.bound hX.act_le, fun _ => Nat.zero_le _, gB, ?_⟩
    change K.log.Guard .sub (a.dress v 1)
    rw [WeightScale.dress, mul_one, inv_mul_cancel]
    exact LogScale.Guard.one
  · exact ⟨hX.wt_le, fun i => (hd i).trans (hX.act_le i),
      fun _ => Nat.zero_le _, hX.act, hX.dorm⟩
  · refine Profile.Arrow.strict LogScale.All.sub_one ShiftGE.one ?_ (arrow_flat rfl)
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact arrow_regrade X.act hd
  · refine ⟨?_, ?_, ?_⟩
    · refine Profile.Arrow.strict (sub_const _ _) h.fwd ?_ (arrow_flat rfl)
      rw [glow_const]
      exact aB
    · rw [glow_const]
      exact ret
    · rw [glow_const]
      refine ⟨intMatrixCast _ L, intMatrixCast_mul_eq_one _ hs, ?_, hw.map' _ (map_zero _), arrow_flat rfl⟩
      rw [← glow_const]
      exact (sub_const _ L).glow

end Frames

/-! ## Length estimates -/

omit [DecidableEq I] in
lemma layers {D : ℕ} (f : ℕ → ℝ) (h0 : f 0 = 0)
    {d : I → ℕ} (hd : ∀ i, d i ≤ D) :
    ∑ i, f (d i) = ∑ k ∈ Finset.range D, (f (k+1) - f k) * countAboveDegree d k := by
  calc
    _ = ∑ i, ∑ k ∈ Finset.range D, (if k < d i then f (k+1) - f k else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have : {k ∈ Finset.range D | k < d i} = Finset.range (d i) := by
        ext
        simp only [Finset.mem_filter, Finset.mem_range]
        have := hd i
        omega
      rw [← Finset.sum_filter, this, Finset.sum_range_sub, h0, sub_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, countAboveDegree,
        Fintype.card_subtype, mul_comm]

/-- Price given a schedule of charges per layer. -/
def price (r D : ℕ) (w : I → ℕ) (charge : ℕ → ℝ) : ℝ :=
  2 * ((∑ i, ((r : ℝ) + w i)) - ∑ k ∈ Finset.range D, charge k)

omit [DecidableEq I] in
lemma price_le {r D : ℕ} {f g : ℕ → ℝ} (h : ∀ k < D, g k ≤ f k) :
    price r D w f ≤ price r D w g :=
  mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl (Finset.sum_le_sum (fun k hk => h k (Finset.mem_range.mp hk))))
    (by norm_num)

open OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Growth

variable [StateSpace.Facts] {B : ScaledFamily ι} {K S : LogScale B.U} {a : WeightScale K}
variable {N r D : ℕ} {η : ℝ}
variable (m : Measurement B K S N r η) {X : Profile B.U I}

def delta (k : ℕ) : ℝ := m.a (k+1) - m.a k

lemma length_eq_price (hX : X.ScaledTame a S N) (hd : Depth D X) :
    (m.x X).length.toReal =
      price r D X.wt (fun k =>
        delta m k * countAboveDegree X.act.degree k + (1 - delta m k) * countAboveDegree X.dorm.degree k) := by
  let f (k : ℕ) := (k : ℝ) - m.a k
  have df (k : ℕ) : f (k+1) - f k = 1 - delta m k := by
    dsimp [delta, f]
    push_cast
    ring
  have sumd := layers f (by simp [f, m.a_zero]) hd.2
  simp_rw [df] at sumd
  rw [m.lengthDial hX, RealGerm.toReal_ofReal]
  unfold Profile.degreeSum price
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    layers m.a m.a_zero hd.1, sumd,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold delta
  ring

variable (fit : Fits B K N r)
variable (L : ℕ) [Fact L.Prime] [HasSubmoduleCharts]

include fit

/-- Lower estimate via restriction. -/
lemma price_le_valAt (hX : X.ScaledTame a S N) (hd : Depth D X)
    (h : Weighted X.wt v M) (hv : ∀ j, v j ≤ N) :
    price r D v (fun k =>
        delta m k * scores (moderatePlace K) X.act M k +
          (1 - delta m k) * scores (LocalJets.subexponentialPlace S) X.dorm M k)
      ≤ valAt (L := L) (m.x X) (fun _ => (intMatrixCast _ M).mulVecLin.range) := by
  obtain ⟨Y, wy, hY, ca, cd, arr⟩ := lower_profile m.midscale hX h hv
  have dy : Depth D Y := ⟨ca.bound hd.1, cd.bound hd.2⟩
  have cost := length_eq_price m hY dy
  simp_rw [ca.counts, cd.counts, wy] at cost
  rw [← cost]
  exact fit.width.length_le_of_injective (.of_forall fun _ => h.injective _)
    (m.bandDial hY) (m.bandDial hX)
    (fit.maps_approximateAction_of_scaled L m hY hX (arr.dial a))

/-- Upper estimate via restriction. -/
lemma valAt_le_price (hX : X.ScaledTame a S N) (hd : Depth D X)
    (h : Weighted X.wt v M) (hv : ∀ j, v j ≤ N) :
    valAt (L := L) (m.x X) (fun _ => (intMatrixCast _ M).mulVecLin.range)
      ≤ price r D v (fun k => delta m k * scores (moderatePlace S) X.act M k) := by
  obtain ⟨Y, Z, wy, hY, hZ, ca, flat, arr, inj⟩ := upper_profile hX h hv
  have dy : Depth D Y := ⟨ca.bound hd.1, fun j => (flat j).trans_le (Nat.zero_le _)⟩
  have noDorm k : countAboveDegree Y.dorm.degree k = 0 := by
    simp [countAboveDegree, flat]
  have cost := length_eq_price m hY dy
  simp only [ca.counts, noDorm, Nat.cast_zero, mul_zero, add_zero, wy] at cost
  apply le_trans (fit.width.valAt_mono_left (m.leDial hX hZ (arr.dial a)) _)
  rw [← cost, ← fit.matrixPreimage_of_scaled L m hY hZ inj]
  exact (fit.width.length_matrixPreimage_of_injective (.of_forall fun _ => h.injective _)
    (m.bandDial hZ)).ge

end OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds

/-! ## Application to the rig and final obstruction -/
open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Specialization LocalJets MatrixModels Matrix FilteredTestSystem

variable (r : FilteredTestSystem) (E : ℕ) (t : Test)

abbrev slotWt : r.Keys t → ℕ := fun j => r.shape.weight E j.val

lemma parent_weight (i) :
    r.shape.weight E (r.parent i) = r.shape.weight E i := by
  rcases i with _ | (_ | _) <;> rfl

lemma weighted_mat :
    Weighted (r.shape.weight E) (slotWt r E t) (r.mat t ℤ) where
  forward := by
    intro i j hij
    have h : r.shape.weight E i ≠ r.shape.weight E j.val := by
      dsimp [slotWt] at hij
      omega
    have h₁ : i ≠ j.val := fun e => h (congrArg _ e)
    have h₂ : r.parent i ≠ j.val := fun e => h (by rw [← e, parent_weight])
    simp [mat, h₁, h₂]
  split := by
    refine ⟨of (fun j i => if j.val = i then 1 else 0), ?_, ?_⟩
    · ext
      simp [Matrix.mul_apply, row_project, Matrix.one_apply]
    · intro i j hij
      rw [of_apply, ite_eq_right]
      rintro rfl
      dsimp [slotWt] at hij
      omega

lemma zmat_mat (F : Type) [Ring F] :
    intMatrixCast F (r.mat t ℤ) = r.mat t F := r.mat_map _ _

lemma nAbove_sum {I J : Type} [Fintype I] [Fintype J] (d : I ⊕ J → ℕ) (k : ℕ) :
    countAboveDegree d k = countAboveDegree (fun i => d (.inl i)) k + countAboveDegree (fun j => d (.inr j)) k := by
  simp only [countAboveDegree, Fintype.card_subtype]
  simpa only [Finset.sum_boole, Nat.cast_id] using
    Fintype.sum_sum_type (fun i => if k < d i then 1 else (0 : ℕ))

lemma count_grade (k : ℕ) :
    (countAboveDegree r.shape.grade k : ℝ) = r.pinCount k + r.outCount k := by
  have low : countAboveDegree (fun i => r.shape.grade (r.tag i)) k = 0 := by
    simp [countAboveDegree, grade_tag]
  rw [nAbove_sum, nAbove_sum, low, zero_add, Nat.cast_add, add_comm]
  rfl

lemma top_target (r₀ : ℕ) (Δ : ℕ → ℝ) :
    target r (fun i => r.shape.weight E i) r₀ Δ .Top =
      price r₀ r.R (r.shape.weight E) (fun k => fee r Δ k .Top) := by
  have h : raw r (fun i => r.shape.weight E i) r₀ .Top =
      ∑ i, ((r₀ : ℝ) + r.shape.weight E i) := by
    unfold raw
    symm
    exact Finset.sum_subtype _ (fun _ => iff_of_true (Finset.mem_univ _) rfl) _
  rw [target, h]; rfl

lemma flip_lt {R k : ℕ} (hk : k < R) : R - 1 - k < R := by omega
lemma flip_flip {R k : ℕ} (hk : k < R) : R - 1 - (R - 1 - k) = k := by omega

lemma upper_info (ht : t ≠ .Top) (hl : t.lower = false) :
    t.arc = false ∧ ∀ i, r.bound false t i = 0 := by
  cases t <;> simp only [Test.lower] at hl <;>
    simp_all [Test.arc, bound]

lemma trace_scores {ι : Type} {u : Ultrafilter ι} {F : Type} [Field F]
    (p : RZ.Place (UltraGerm u ℂ) F)
    {A : Frame r.Wire (UltraGerm u ℂ)} (ha : A.degree = r.shape.grade)
    (ht : t ≠ .Top) {slot : Slot} (hl : t.lower = slot.lower)
    (h : r.TraceRankBounds t.arc slot (A.coor.map p.eval)) {k} (hk : k < r.R) :
    let x := (scores p A (r.mat t ℤ) k : ℝ)
    let y := r.bound slot.active t (r.R - 1 - k)
    if slot.lower then x ≤ y else y ≤ x := by
  dsimp only
  rw [scores, ha, zmat_mat]
  have hr := h t ht rfl hl _ (flip_lt hk)
  rw [hl, FilteredTestSystem.rank, flip_flip hk] at hr
  exact hr

/-- Read off the layer ranks and finish by contrast. -/
theorem Obstruction.of_submoduleCharts [HasSubmoduleCharts] : Obstruction := by
  intro _ p _ j r s L _ hh hn space E B X cap tame ready
  have dep (arc) : Depth r.R (X arc) :=
    ⟨r.shape.grade_le, r.shape.grade_le⟩
  have Δ : ∀ k < r.R, j.d.clock.activity ≤ delta s.m k ∧ delta s.m k ≤ 1 :=
    fun k hk => s.m.inc k (by omega)
  have nn (k) (hk : k < r.R) := j.d.clock.activity_pos.le.trans (Δ k hk).1
  refine not_feasible r (fun i => r.shape.weight E i) s.R (delta s.m)
    (fun _ => Nat.cast_nonneg _) ?_ hh hn Δ space ?_
  · rw [Polylogarithm.Shape.weight_inr, r.grade_pin]
    exact_mod_cast Nat.mul_le_mul_left 10 (Nat.sub_le r.d _)
  intro t
  by_cases ht : t = .Top
  · subst t
    rw [top_target, ite_eq_right (by decide)]
    unfold FilteredTestSystem.measurements
    refine (s.mirrorWidth.valAt_le_length ..).trans ?_
    rw [length_eq_price _ (tame _) (dep _)]
    apply price_le
    intro k hk
    change fee r (delta s.m) k .Top ≤
      delta s.m k * countAboveDegree r.shape.grade k + (1 - delta s.m k) * countAboveDegree r.shape.grade k
    simp only [fee, bound, flip_flip hk, count_grade, le_refl]
  have slotBound : ∀ j, slotWt r E t j ≤ s.N := fun j =>
    (r.shape.weight_le E j.val).trans cap
  have targetPrice :
      target r (fun i => r.shape.weight E i) s.R (delta s.m) t =
      price s.R r.R (slotWt r E t) (fun k => fee r (delta s.m) k t) := rfl
  obtain ⟨flare, fog, window⟩ := ready t.arc
  have ha : (X t.arc).act.degree = r.shape.grade := rfl
  rw [targetPrice]
  split
  · next hl =>
      have low := price_le_valAt s.m s.fits L (tame t.arc) (dep _)
        (weighted_mat r E t) slotBound
      simp_rw [zmat_mat] at low
      refine le_trans ?_ low
      apply price_le
      intro k hk
      unfold fee
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (nn k hk))
        (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (Δ k hk).2))
      · exact trace_scores r t (moderatePlace s.K) ha ht (slot := .flare) hl flare hk
      · exact trace_scores r t (LocalJets.subexponentialPlace s.S) ha ht (slot := .fog) hl fog hk
  · next hl =>
      have up := valAt_le_price s.m s.fits L (tame t.arc) (dep _)
        (weighted_mat r E t) slotBound
      simp_rw [zmat_mat] at up
      have hl := Bool.eq_false_iff.mpr hl
      obtain ⟨common, free⟩ := upper_info r t ht hl
      refine up.trans (price_le ?_)
      intro k hk
      rw [fee, free, mul_zero, add_zero]
      refine mul_le_mul_of_nonneg_left ?_ (nn k hk)
      exact trace_scores r t (moderatePlace s.S) ha ht (slot := .window) hl (window common) hk

end OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds

end
end
