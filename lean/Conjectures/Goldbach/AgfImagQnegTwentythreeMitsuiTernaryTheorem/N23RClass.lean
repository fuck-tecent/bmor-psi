import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23Rescale
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23VaughanBoxes
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMMinorReduction

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold.NP
open CMGold.Minor

variable {K : Type} [Field K] [NumberField K]

def liftWeight (F : Ideal (𝓞 K)) (U : ℕ) (b : Ideal (𝓞 K) → ℂ) (L : Ideal (𝓞 K)) : ℂ :=
  if F ∣ L ∧ U < Ideal.absNorm (idealDiv L F) then b (idealDiv L F) else 0

theorem liftWeight_bound {F : Ideal (𝓞 K)} (hF : F ≠ 0) (U : ℕ)
    (b : Ideal (𝓞 K) → ℂ) (hb : ∀ I, ‖b I‖ ≤ ((idealDivisors I).card : ℝ)) :
    ∀ L, ‖liftWeight F U b L‖ ≤ ((idealDivisors L).card : ℝ) := by
  intro L
  unfold liftWeight
  split_ifs with h
  · have hn : idealDiv L F ≠ 0 :=
      fun hz => (Nat.zero_le U).not_gt (by simpa [hz] using h.2)
    have hL : L ≠ 0 := by rw [← mul_idealDiv h.1]; exact mul_ne_zero hF hn
    refine (hb _).trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro I hI
    exact (mem_idealDivisors hL).mpr (dvd_trans ((mem_idealDivisors hn).mp hI) (idealDiv_dvd h.1))
  · rw [norm_zero]
    positivity

def largeRight (F : Ideal (𝓞 K)) (U : ℕ) (y : 𝓞 K) : Prop :=
  F ∣ spanI y ∧ U < Ideal.absNorm (idealDiv (spanI y) F)

theorem largeRight_nrm {F : Ideal (𝓞 K)} {U : ℕ} {y : 𝓞 K}
    (hF : F ≠ 0) (hy : largeRight F U y) : U < nrm y := by
  rw [← absNorm_spanI, ← mul_idealDiv hy.1, map_mul]
  exact hy.2.trans_le (Nat.le_mul_of_pos_left _ (absNorm_pos hF))

section Class

variable {I J F : Ideal (𝓞 K)} {m : 𝓞 K} {d : ℕ}
    (hI : I ≠ 0) (hJ : J ≠ 0) (hF : F ≠ 0)
    (hm : spanI m = I * J) (hdF : spanI (d : 𝓞 K) = J * F)

include hm hdF in
theorem divide_forward {x : 𝓞 K} (hx : I ∣ spanI x) : m ∣ (d : 𝓞 K) * x := by
  apply Ideal.span_singleton_le_span_singleton.mp
  change spanI ((d : 𝓞 K) * x) ≤ spanI m
  rw [← Ideal.dvd_iff_le, spanI_mul, hm, hdF]
  obtain ⟨L,hL⟩ := hx
  rw [hL]
  exact ⟨F * L, by ac_rfl⟩

include hm hdF in
theorem divide_reverse {y : 𝓞 K} (hy : F ∣ spanI y) : (d : 𝓞 K) ∣ m * y := by
  apply Ideal.span_singleton_le_span_singleton.mp
  change spanI (m * y) ≤ spanI (d : 𝓞 K)
  rw [← Ideal.dvd_iff_le, spanI_mul, hm, hdF]
  obtain ⟨L,hL⟩ := hy
  rw [hL]
  exact ⟨I * L, by ac_rfl⟩

include hJ hm hdF in
theorem divide_identity {x y : 𝓞 K} (e : (d : 𝓞 K) * x = m * y) :
    I * spanI y = F * spanI x := by
  have he := congrArg spanI e
  rw [spanI_mul, spanI_mul, hm, hdF] at he
  apply mul_left_cancel₀ hJ
  calc
    _ = (I * J) * spanI y := by ac_rfl
    _ = (J * F) * spanI x := he.symm
    _ = _ := mul_assoc _ _ _

include hI hJ hm hdF in
theorem divide_cofactor {x y : 𝓞 K} (e : (d : 𝓞 K) * x = m * y) (hx : I ∣ spanI x) :
    spanI y = F * idealDiv (spanI x) I := by
  apply mul_left_cancel₀ hI
  calc
    _ = F * spanI x := divide_identity hJ hm hdF e
    _ = F * (I * idealDiv (spanI x) I) := by rw [mul_idealDiv hx]
    _ = _ := by ac_rfl

include hF hJ hm hdF in
theorem divide_cofactor_rev {x y : 𝓞 K} (e : (d : 𝓞 K) * x = m * y) (hy : F ∣ spanI y) :
    spanI x = I * idealDiv (spanI y) F := by
  apply mul_left_cancel₀ hF
  calc
    _ = I * spanI y := (divide_identity hJ hm hdF e).symm
    _ = I * (F * idealDiv (spanI y) F) := by rw [mul_idealDiv hy]
    _ = _ := by ac_rfl

end Class

def scaledBox (c : ℤ) (d X : ℕ) (m : 𝓞 K) : Finset (𝓞 K) :=
  if hm : m ≠ 0 then (box K c (d * X)).preimage (fun y => m * y)
    (mul_right_injective₀ hm).injOn else ∅

theorem mem_scaledBox {c : ℤ} {d X : ℕ} {m y : 𝓞 K} (hm : m ≠ 0) :
    y ∈ scaledBox c d X m ↔ m * y ∈ box K c (d * X) := by
  rw [scaledBox, dite_eq_left hm, Finset.mem_preimage]

theorem class_sum {I J F : Ideal (𝓞 K)} {m : 𝓞 K} {d : ℕ}
    (hI : I ≠ 0) (hJ : J ≠ 0) (hF : F ≠ 0) (hd : 0 < d)
    (hm : spanI m = I * J) (hdF : spanI (d : 𝓞 K) = J * F)
    (c : ℤ) (X U : ℕ) (b : Ideal (𝓞 K) → ℂ) (u : Fr K) :
    (∑ x ∈ (quotientBox c X I).filter (fun x => U < Ideal.absNorm (idealDiv (spanI x) I)),
      b (idealDiv (spanI x) I) * (bump c X x : ℂ) * wave (d • u) x) =
    ∑ y ∈ (scaledBox c d X m).filter (fun y => U < nrm y),
      liftWeight F U b (spanI y) * (bump c (d * X) (m * y) : ℂ) * wave u (m * y) := by
  have hm0 : m ≠ 0 := fun h0 => mul_ne_zero hI hJ (hm.symm.trans (spanI_eq_zero.mpr h0))
  have hd0 : (d : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let T := (quotientBox c X I).filter (fun x => U < Ideal.absNorm (idealDiv (spanI x) I))
  have hxdiv : ∀ x ∈ T, m ∣ (d : 𝓞 K) * x := fun x hx =>
    divide_forward hm hdF (mem_quotientBox.mp (Finset.mem_filter.mp hx).1).2
  have hsub : (scaledBox c d X m).filter (largeRight F U) ⊆
      (scaledBox c d X m).filter (fun y => U < nrm y) := by
    intro y hy
    obtain ⟨hy,h⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hy,largeRight_nrm hF h⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_bij (fun x hx => Classical.choose (hxdiv x hx)) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx',hu⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxB,hxI⟩ := mem_quotientBox.mp hx'
      have e := Classical.choose_spec (hxdiv x hx)
      rw [Finset.mem_filter, mem_scaledBox hm0, ← e, box_dilate hd, largeRight,
        divide_cofactor hI hJ hm hdF e hxI, idealDiv_mul_right hF]
      exact ⟨hxB, dvd_mul_right _ _, hu⟩
    · intro x hx x' hx' h
      apply mul_left_cancel₀ hd0
      rw [Classical.choose_spec (hxdiv x hx), Classical.choose_spec (hxdiv x' hx'), h]
    · intro y hy
      obtain ⟨hyB,hyF,hu⟩ := Finset.mem_filter.mp hy
      obtain ⟨x,ex⟩ := divide_reverse hm hdF hyF
      have hxB := (mem_scaledBox hm0).mp hyB
      rw [ex, box_dilate hd] at hxB
      have hxe := divide_cofactor_rev hJ hF hm hdF ex.symm hyF
      have hx : x ∈ T := by
        rw [Finset.mem_filter, mem_quotientBox, hxe, idealDiv_mul_right hI]
        exact ⟨⟨hxB,dvd_mul_right _ _⟩,hu⟩
      exact ⟨x, hx, mul_left_cancel₀ hm0 ((Classical.choose_spec (hxdiv x hx)).symm.trans ex.symm)⟩
    · intro x hx
      obtain ⟨hx',hu⟩ := Finset.mem_filter.mp hx
      have hxI := (mem_quotientBox.mp hx').2
      have e := Classical.choose_spec (hxdiv x hx)
      rw [← e, bump_dilate hd, wave_dilate, liftWeight, divide_cofactor hI hJ hm hdF e hxI,
        idealDiv_mul_right hF, ite_eq_left ⟨dvd_mul_right _ _,hu⟩]
  · intro y hy hn
    have hn' : ¬ largeRight F U y :=
      fun h => hn (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,h⟩)
    unfold largeRight at hn'
    rw [liftWeight, ite_eq_right hn', zero_mul, zero_mul]

end CMGold.NP
end
