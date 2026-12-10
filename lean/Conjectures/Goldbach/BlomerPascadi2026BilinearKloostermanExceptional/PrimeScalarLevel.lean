import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.SquarefreeBilinearSandwich
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.GroupAction.Quotient

section

open scoped BigOperators Classical
open Matrix

namespace BlomerPascadiResearch

theorem matrix_pairing_fourth {X : Type*} [Fintype X] [DecidableEq X] (F G : X → ℂ) (K : Matrix X X ℂ) :
    ‖F ⬝ᵥ (K *ᵥ G)‖ ^ 4 ≤
      (∑ x, ‖F x‖ ^ 2) ^ 2 * (∑ x, ‖G x‖ ^ 2) ^ 2 * ‖((K.conjTranspose * K) ^ 2).trace‖ := by
  let E := ∑ z ∈ (Finset.univ : Finset X) ×ˢ Finset.univ, ‖∑ i, K i z.1 * star (K i z.2)‖ ^ 2
  have h0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : E = ‖((K.conjTranspose * K) ^ 2).trace‖ := by
    have h := congrArg norm (gram_trace_as_fourth K)
    change ‖(E : ℂ)‖ = _ at h
    simpa [abs_of_nonneg h0] using h
  have hform : (F ⬝ᵥ (K *ᵥ G)) = ∑ i, F i * ∑ j, G j * K i j := by
    unfold dotProduct Matrix.mulVec
    simp only [dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hform, ← he]
  exact bilinear_fourth_le Finset.univ Finset.univ F G K

private theorem product_packet_energy_le {q : ℕ} [NeZero q] (hq : Squarefree q) (s : Finset ℕ)
    (freq : ℕ → ZMod q) (hi : Set.InjOn freq (s : Set ℕ)) (a : ℕ → ℂ) (ha : ∀ m ∈ s, ‖a m‖ ≤ 2) :
    (∑ x, ‖productPacket hq s freq a x‖ ^ 2) ≤ 4 * (q : ℝ) * s.card := by
  rw [product_packet_energy _ _ _ _ hi]
  have h : (∑ i ∈ s, ‖a i‖ ^ 2) ≤ ∑ _i ∈ s, (2 : ℝ) ^ 2 :=
    Finset.sum_le_sum (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (ha i hi) 2)
  calc
    _ ≤ (q : ℝ) * ∑ _i ∈ s, (2 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _ := by simp; ring

theorem squarefree_packet_fourth {q H L : ℕ} [NeZero q] (hq : Squarefree q) (hH : 0 < H)
    (hphase : 6 * L * (H - 1) ≤ q) (s t : Finset ℕ) (hs : ∀ m ∈ s, m ≤ L)
    (ht : ∀ n ∈ t, n ≤ L) (hs0 : ∀ m ∈ s, IsUnit (m : ZMod q)) (ht0 : ∀ n ∈ t, IsUnit (n : ZMod q))
    (hsi : Set.InjOn (fun m : ℕ => (m : ZMod q)) (s : Set ℕ))
    (hti : Set.InjOn (fun n : ℕ => (n : ZMod q)) (t : Set ℕ))
    (a b : ℕ → ℂ) (ha : ∀ m ∈ s, ‖a m‖ ≤ 1) (hb : ∀ n ∈ t, ‖b n‖ ≤ 1) :
    (H : ℝ) ^ 8 * ‖∑ m ∈ s, ∑ n ∈ t, a m * b n * frozenKernel q m n‖ ^ 4 ≤
      (4 * (q : ℝ) * s.card) ^ 2 * (4 * (q : ℝ) * t.card) ^ 2 * (H : ℝ) ^ 4 * ‖productShiftMoment q H‖ := by
  obtain ⟨a', b', ha', hb', hbil⟩ :=
    squarefree_bilinear_sandwich hq hH hphase s t hs ht hs0 ht0 a b ha hb
  let F := productPacket hq s (fun m => (m : ZMod q)) a'
  let G := productPacket hq t (fun n => -(n : ZMod q)) b'
  let K := squarefreeSandwich q H
  have hF := product_packet_energy_le hq s _ hsi a' ha'
  have hti' : Set.InjOn (fun n : ℕ => -(n : ZMod q)) (t : Set ℕ) :=
    fun _ hx _ hy h => hti hx hy (neg_inj.mp h)
  have hG := product_packet_energy_le hq t _ hti' b' hb'
  change (∑ x, ‖F x‖ ^ 2) ≤ _ at hF
  change (∑ x, ‖G x‖ ^ 2) ≤ _ at hG
  change (H : ℂ) ^ 2 * _ = F ⬝ᵥ (K *ᵥ G) at hbil
  have h := matrix_pairing_fourth F G K
  rw [← hbil, norm_mul, norm_pow, Complex.norm_natCast, show ((K.conjTranspose * K) ^ 2).trace =
    (H : ℂ) ^ 4 * productShiftMoment q H from product_sandwich_fourth q H hH,
    norm_mul, norm_pow, Complex.norm_natCast] at h
  calc
    _ = (((H : ℝ) ^ 2) * ‖∑ m ∈ s, ∑ n ∈ t, a m * b n * frozenKernel q m n‖) ^ 4 := by ring
    _ ≤ _ := h
    _ ≤ (4 * (q : ℝ) * s.card) ^ 2 * (4 * (q : ℝ) * t.card) ^ 2 *
        ((H : ℝ) ^ 4 * ‖productShiftMoment q H‖) := by gcongr
    _ = _ := by ring

end BlomerPascadiResearch

end

section

open scoped BigOperators MatrixGroups Classical
open Matrix

namespace BlomerPascadiResearch

variable {R : Type*} [CommRing R]

def lineStabilizer (R : Type*) [CommRing R] : Subgroup SL(2, R) where
  carrier := {g | g.val 1 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change a.val 1 0 = 0 at ha
    change b.val 1 0 = 0 at hb
    change (a.val * b.val) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  inv_mem' := by
    intro a ha
    change a.val 1 0 = 0 at ha
    change a.val.adjugate 1 0 = 0
    simp [Matrix.adjugate_fin_two, ha]

abbrev RingLine (R : Type*) [CommRing R] := SL(2, R) ⧸ lineStabilizer R

def ringStep (x : R) : SL(2, R) := ⟨stepMatrix x, by simp [stepMatrix, Matrix.det_fin_two_of]⟩

def ringTranslation (x : R) : SL(2, R) := ⟨!![1,x;0,1], by simp [Matrix.det_fin_two_of]⟩

def ringInversion (R : Type*) [CommRing R] : SL(2, R) := ringStep 0

def affineRingPoint (x : R) : RingLine R := QuotientGroup.mk (ringStep x)

theorem ring_line_eq (g h : SL(2, R)) :
    (QuotientGroup.mk g : RingLine R) = QuotientGroup.mk h ↔
      -(g.val 1 0) * h.val 0 0 + g.val 0 0 * h.val 1 0 = 0 := by
  rw [QuotientGroup.eq]
  change (g.val.adjugate * h.val) 1 0 = 0 ↔ _
  simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem affine_ring_injective : Function.Injective (affineRingPoint (R := R)) := by
  intro x y he
  have h := (ring_line_eq (ringStep x) (ringStep y)).mp he
  simp only [ringStep, stepMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  change -1 * y + x * 1 = 0 at h
  linear_combination h

theorem ring_translation_step (x h : R) : ringTranslation h * ringStep x = ringStep (h+x) := by
  apply Subtype.ext
  change !![1,h;0,1] * !![x,-1;1,0] = !![h+x,-1;1,0]
  simp [add_comm]

theorem ring_translation_add (a b : R) : ringTranslation a * ringTranslation b = ringTranslation (a+b) := by
  apply Subtype.ext
  change !![1,a;0,1] * !![1,b;0,1] = !![1,a+b;0,1]
  simp [add_comm]

theorem ring_translation_neg (x : R) : (ringTranslation x)⁻¹ = ringTranslation (-x) := by
  apply Subtype.ext
  change (!![1,x;0,1] : Matrix (Fin 2) (Fin 2) R).adjugate = !![1,-x;0,1]
  simp [Matrix.adjugate_fin_two_of]

theorem ring_translation_affine (x h : R) :
    ringTranslation h • affineRingPoint x = affineRingPoint (h+x) := by
  change (QuotientGroup.mk (ringTranslation h * ringStep x) : RingLine R) = _
  rw [ring_translation_step]
  rfl

theorem ring_inversion_affine_iff (x y : R) :
    ringInversion R • affineRingPoint x = affineRingPoint y ↔ x * y = -1 := by
  change (QuotientGroup.mk (ringStep (0 : R) * ringStep x) : RingLine R) = QuotientGroup.mk (ringStep y) ↔ _
  rw [ring_line_eq]
  change -((!![0,-1;1,0] * !![x,-1;1,0] : Matrix (Fin 2) (Fin 2) R) 1 0) * y +
    ( (!![0,-1;1,0] * !![x,-1;1,0] : Matrix (Fin 2) (Fin 2) R) 0 0) * 1 = 0 ↔ x * y = -1
  simp
  constructor <;> intro h <;> linear_combination -h

theorem inversion_unit_affine (u : Rˣ) :
    ringInversion R • affineRingPoint (u : R) = affineRingPoint (-((u⁻¹ : Rˣ) : R)) := by
  rw [ring_inversion_affine_iff]
  simp

theorem inversion_nonunit_outside {x : R} (hx : ¬IsUnit x) :
    ¬ ∃ y : R, affineRingPoint y = ringInversion R • affineRingPoint x := by
  rintro ⟨y,hy⟩
  have he := (ring_inversion_affine_iff x y).mp hy.symm
  exact hx (isUnit_of_mul_isUnit_left (he ▸ isUnit_one.neg))

theorem inversion_twice_action (z : RingLine R) : ringInversion R • ringInversion R • z = z := by
  induction z using Quotient.inductionOn with
  | _ g =>
    change (QuotientGroup.mk (ringInversion R * (ringInversion R * g)) : RingLine R) = QuotientGroup.mk g
    rw [ring_line_eq]
    change -((!![0,-1;1,0] * (!![0,-1;1,0] * g.val) : Matrix (Fin 2) (Fin 2) R) 1 0) * g.val 0 0 +
      ((!![0,-1;1,0] * (!![0,-1;1,0] * g.val) : Matrix (Fin 2) (Fin 2) R) 0 0) * g.val 1 0 = 0
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm]

noncomputable def ringLift (f : R → ℂ) : RingLine R → ℂ := Function.extend affineRingPoint f (fun _ => 0)

theorem ring_lift_affine (f : R → ℂ) (x : R) : ringLift f (affineRingPoint x) = f x :=
  affine_ring_injective.extend_apply f _ x

theorem ring_lift_outside (f : R → ℂ) {z : RingLine R} (h : ¬ ∃ x, affineRingPoint x = z) :
    ringLift f z = 0 := Function.extend_apply' _ _ _ h

theorem ring_lift_translate (f : R → ℂ) (h : R) (z : RingLine R) :
    ringLift f (ringTranslation h • z) = ringLift (fun x => f (h+x)) z := by
  by_cases hz : ∃ x, affineRingPoint x = z
  · obtain ⟨x,rfl⟩ := hz
    rw [ring_translation_affine, ring_lift_affine, ring_lift_affine]
  · rw [ring_lift_outside _ hz, ring_lift_outside]
    rintro ⟨y,hy⟩
    apply hz
    refine ⟨-h+y, ?_⟩
    rw [← ring_translation_affine, hy, ← ring_translation_neg, inv_smul_smul]

end BlomerPascadiResearch

end

section

open scoped BigOperators
open Matrix

namespace BlomerPascadiResearch

abbrev Quadruple := ℤ × ℤ × ℤ × ℤ

def shiftBox (H : ℕ) : Finset Quadruple :=
  symmetricInterval H ×ˢ (symmetricInterval H ×ˢ (symmetricInterval H ×ˢ symmetricInterval H))

def firstShifts (v : Quadruple) : Fin 3 → ℤ := ![v.1, v.2.1, v.2.2.1]

def scalarAt (q : ℕ) (γ : ZMod q) (v : Quadruple) : Prop :=
  scalarTriple q γ (firstShifts v, (v.2.2.2 : ZMod q))

theorem interval_cast_injective {q H : ℕ} (hq : 2 * H < q) :
    Set.InjOn (fun x : ℤ => (x : ZMod q)) (symmetricInterval H : Set ℤ) := by
  intro x hx y hy he
  have hxy := ((ZMod.intCast_eq_intCast_iff ..).mp he).add_right (H : ℤ)
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_Icc.mp hx
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_Icc.mp hy
  change (x + H) % (q : ℤ) = (y + H) % (q : ℤ) at hxy
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hxy
  omega

private theorem scalar_rows_unique {p : ℕ} [Fact p.Prime] {γ : ZMod p} (hγ : γ ≠ 0)
    {u v : Quadruple} (hu : scalarAt p γ u) (hv : scalarAt p γ v)
    (hy : u.2.1 = v.2.1)
    (hxory : (u.2.1 : ZMod p) ≠ 0 ∨ u.1 = v.1) :
    (u.1 : ZMod p) = v.1 ∧ (u.2.2.1 : ZMod p) = v.2.2.1 ∧ (u.2.2.2 : ZMod p) = v.2.2.2 := by
  have hform (t : Quadruple) : scalarAt p γ t ↔
      (t.1 : ZMod p) * t.2.1 - 1 = -γ ∧ (t.2.1 : ZMod p) * t.2.2.1 - 1 = -γ ∧
      (t.1 : ZMod p) * t.2.1 * t.2.2.1 - t.1 - t.2.2.1 = 0 ∧ (t.2.1 : ZMod p) = -γ * t.2.2.2 := Iff.rfl
  obtain ⟨ux, uy, uz, ur⟩ := (hform u).mp hu
  obtain ⟨vx, vy, vz, vr⟩ := (hform v).mp hv
  rw [hy] at ux uy uz ur
  rw [hy] at hxory
  have hx : (u.1 : ZMod p) = v.1 := by
    rcases hxory with hn | he
    · exact mul_right_cancel₀ hn (sub_left_inj.mp (ux.trans vx.symm))
    · exact congrArg (fun n : ℤ => (n : ZMod p)) he
  have hz : (u.2.2.1 : ZMod p) = v.2.2.1 := by
    by_cases hn : (v.2.1 : ZMod p) = 0
    · rw [hn, hx] at uz
      rw [hn] at vz
      linear_combination vz - uz
    · exact mul_left_cancel₀ hn (sub_left_inj.mp (uy.trans vy.symm))
  exact ⟨hx, hz, mul_left_cancel₀ (neg_ne_zero.mpr hγ) (ur.symm.trans vr)⟩

/-- For a fixed scalar and a prime larger than the interval width, a nonzero middle
shift determines the other three variables. If it is zero, the first shift does. -/
theorem prime_scalar_level_count {p H : ℕ} [Fact p.Prime] (hwidth : 2 * H < p)
    (γ : ZMod p) (hγ : γ ^ 2 = 1) (s : Finset Quadruple)
    (hbox : s ⊆ shiftBox H) (hs : ∀ v ∈ s, scalarAt p γ v) :
    s.card ≤ 2 * (symmetricInterval H).card := by
  classical
  let I := symmetricInterval H
  let e (v : Quadruple) : Bool × ℤ := if v.2.1 = 0 then (true, v.1) else (false, v.2.1)
  have mem {v : Quadruple} (hv : v ∈ s) :
      v.1 ∈ I ∧ v.2.1 ∈ I ∧ v.2.2.1 ∈ I ∧ v.2.2.2 ∈ I := by
    simpa only [shiftBox, I, Finset.mem_product] using hbox hv
  have hzero : (0 : ℤ) ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hg : γ ≠ 0 := by rintro rfl; simp at hγ
  calc
    s.card ≤ ((Finset.univ : Finset Bool) ×ˢ I).card := by
      apply Finset.card_le_card_of_injOn e
      · intro v hv
        by_cases hy : v.2.1 = 0
        · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, by simpa [e, hy] using (mem hv).1⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, by simpa [e, hy] using (mem hv).2.1⟩
      · intro u hu v hv he
        have hyx : u.2.1 = v.2.1 ∧ ((u.2.1 : ZMod p) ≠ 0 ∨ u.1 = v.1) := by
          by_cases hu0 : u.2.1 = 0 <;> by_cases hv0 : v.2.1 = 0 <;> simp [e, hu0, hv0] at he
          · exact ⟨hu0.trans hv0.symm, Or.inr he⟩
          · refine ⟨he, Or.inl (fun h => hu0 ?_)⟩
            apply interval_cast_injective hwidth (mem hu).2.1 hzero
            simpa only [Int.cast_zero] using h
        obtain ⟨hx, hz, hr⟩ := scalar_rows_unique hg (hs u hu) (hs v hv) hyx.1 hyx.2
        exact Prod.ext (interval_cast_injective hwidth (mem hu).1 (mem hv).1 hx)
          (Prod.ext hyx.1 (Prod.ext (interval_cast_injective hwidth (mem hu).2.2.1 (mem hv).2.2.1 hz)
            (interval_cast_injective hwidth (mem hu).2.2.2 (mem hv).2.2.2 hr)))
    _ = _ := by simp [I]

end BlomerPascadiResearch

end
