import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.LogGeometry
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Torus
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.CharShifts

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.TypeIShift (Apache-2.0). -/

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]


/- Compare the original sum to its translate on the union of the two
supports. This also accounts for points crossing the boundary. -/
private lemma typeI_shift_kernel (S : Finset (𝓞 K)) (x b : 𝓞 K) (t : Fr K)
    (f : 𝓞 K → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hs : ∀ y ∉ S, f y = 0) (hd : ∀ y, |f (y-b) - f y| ≤ B) :
    ‖∑ y ∈ S, (f y : ℂ) * wave t (x*y)‖ * ‖wave t (x*b)-1‖ ≤
      2 * (S.card : ℝ) * B := by
  let T := S.image (fun y => y+b)
  let U := T ∪ S
  have hcard : (U.card : ℝ) ≤ 2 * S.card := by
    have hc : U.card ≤ 2 * S.card := by
      have hT : T.card ≤ S.card := Finset.card_image_le
      have hU : U.card ≤ T.card + S.card := Finset.card_union_le _ _
      omega
    exact_mod_cast hc
  have hshift : (∑ y ∈ S, (f y : ℂ) * wave t (x*y)) * wave t (x*b) =
      ∑ y ∈ U, (f (y-b) : ℂ) * wave t (x*y) := by
    have hno : ∀ y ∈ U, y ∉ T → (f (y-b) : ℂ) * wave t (x*y) = 0 := by
      intro y _ hy
      have hn : y-b ∉ S := fun h => hy (Finset.mem_image.mpr ⟨y-b,h,sub_add_cancel _ _⟩)
      rw [hs _ hn,Complex.ofReal_zero,zero_mul]
    rw [←Finset.sum_subset (show T ⊆ U from Finset.subset_union_left) hno,
      Finset.sum_mul]
    unfold T
    rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
    apply Finset.sum_congr rfl
    intro y _
    rw [add_sub_cancel_right,mul_add,wave_add,mul_assoc]
  have hbase : (∑ y ∈ S, (f y : ℂ) * wave t (x*y)) =
      ∑ y ∈ U, (f y : ℂ) * wave t (x*y) := by
    apply Finset.sum_subset Finset.subset_union_right
    intro y _ hn
    rw [hs _ hn,Complex.ofReal_zero,zero_mul]
  rw [←norm_mul,mul_sub,mul_one,hshift,hbase,←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _y ∈ U, B := by
      apply Finset.sum_le_sum
      intro y _
      rw [←sub_mul,norm_mul,norm_wave,mul_one,←Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs]
      exact hd y
    _ = U.card * B := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hb

private lemma typeI_product_difference {a b p q L D u : ℝ}
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hu : 0 ≤ u) (hq : |q| ≤ 1)
    (hpq : |p-q| ≤ u) (ha : p ≠ 0 → |a| ≤ L) (hb : q ≠ 0 → |b| ≤ L)
    (hab : p ≠ 0 → q ≠ 0 → |a-b| ≤ D*u) :
    |a*p - b*q| ≤ (L+D)*u := by
  have hLu : L*u ≤ (L+D)*u :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hu
  by_cases hp0 : p = 0
  · rw [hp0,mul_zero,zero_sub,abs_neg,abs_mul]
    by_cases hq0 : q = 0
    · simp only [hq0,abs_zero,mul_zero]
      positivity
    rw [hp0,zero_sub,abs_neg] at hpq
    exact (mul_le_mul (hb hq0) hpq (abs_nonneg _) hL).trans hLu
  by_cases hq0 : q = 0
  · rw [hq0,mul_zero,sub_zero,abs_mul]
    rw [hq0,sub_zero] at hpq
    exact (mul_le_mul (ha hp0) hpq (abs_nonneg _) hL).trans hLu
  rw [show a*p - b*q = a*(p-q) + (a-b)*q by ring,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul (ha hp0) hpq (abs_nonneg _) hL)
    ((mul_le_of_le_one_right (abs_nonneg _) hq).trans (hab hp0 hq0))

private lemma typeI_count {x : 𝓞 K} (hx : x ≠ 0) {c : ℤ} {X : ℕ} (hX : 0 < X)
    {S : Finset (𝓞 K)} (hS : ∀ y, y ∈ S ↔ x*y ∈ box K c X) :
    (S.card : ℝ) ≤ (3:ℝ)^deg K * (X : ℝ)^deg K := by
  have hcard : S.card ≤ (box K c X).card :=
    Finset.card_le_card_of_injOn (x * ·) (fun y h => (hS y).mp h)
      (fun _ _ _ _ h => mul_left_cancel₀ hx h)
  rw [card_box] at hcard
  rw [←mul_pow]
  exact_mod_cast hcard.trans (Nat.pow_le_pow_left (show 2*X+1 ≤ 3*X by omega) _)

private lemma typeI_inner_bound {c : ℤ} {X : ℕ} (hX : 0 < X)
    {x : 𝓞 K} (hx : x ≠ 0) {S : Finset (𝓞 K)} (hS : ∀ y, y ∈ S ↔ x*y ∈ box K c X)
    (t : Fr K) (i : Idx K) {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
    (W : 𝓞 K → ℝ) (hW : ∀ y, x*y ∈ box K c X → |W y| ≤ L)
    (hDW : ∀ y z, x*y ∈ box K c X → x*z ∈ box K c X →
      |W y - W z| ≤ D * ht (x*y - x*z) / X) :
    ‖∑ y ∈ S, (W y : ℂ) * (bump c X (x*y) : ℂ) * wave t (x*y)‖ *
      ‖wave t (nrm x • RingOfIntegers.basis K i) - 1‖ ≤
      2 * ((3:ℝ)^deg K * (X:ℝ)^deg K) * ((L+D) * ((nrm x:ℝ)/X)) := by
  have hdiv : x ∣ nrm x • RingOfIntegers.basis K i := by
    rw [nsmul_eq_mul]
    exact dvd_mul_of_dvd_left (dvd_natCast_nrm x) _
  obtain ⟨b,hb⟩ := hdiv
  let f (y : 𝓞 K) := W y * bump c X (x*y)
  have hs : ∀ y ∉ S, f y = 0 := by
    intro y hy
    exact mul_eq_zero_of_right _ (bump_eq_zero_of_notMem_box hX (mt (hS y).mpr hy))
  have hm (y : 𝓞 K) (hy : bump c X (x*y) ≠ 0) : x*y ∈ box K c X :=
    of_not_not (mt (bump_eq_zero_of_notMem_box hX) hy)
  have hd (y : 𝓞 K) : |f (y-b) - f y| ≤ (L+D) * ((nrm x:ℝ)/X) := by
    have hht : ht (x*(y-b) - x*y) = (nrm x:ℝ) := by
      rw [mul_sub,sub_sub_cancel_left,ht_neg,←hb]
      simpa [ht_basis] using ht_zsmul (nrm x) (RingOfIntegers.basis K i)
    have hbp := bump_lipschitz c X (x * (y-b)) (x*y)
    rw [hht] at hbp
    have hq : |bump c X (x*y)| ≤ 1 := by rw [abs_of_nonneg (bump_nonneg _ _ _)]; exact bump_le_one _ _ _
    refine typeI_product_difference hL hD (by positivity) hq hbp
      (fun h => hW _ (hm _ h)) (fun h => hW _ (hm _ h)) ?_
    intro hp hq'
    have h := hDW _ _ (hm _ hp) (hm _ hq')
    rwa [hht,mul_div_assoc] at h
  have hsum := typeI_shift_kernel S x b t f (by positivity) hs hd
  simp only [f,Complex.ofReal_mul] at hsum
  rw [hb]
  apply hsum.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (typeI_count hx hX hS) (by norm_num)) (by positivity)

private lemma typeI_nrm_pos {c : ℤ} {X : ℕ} (hc : geoConst K + 1 ≤ |(c:ℝ)|)
    (hX : 0 < X) {x y : 𝓞 K} (hy : x*y ∈ box K c X) :
    (0:ℝ) < nrm y := by
  apply Nat.cast_pos.mpr
  exact Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr (right_ne_zero_of_mul (ne_zero_of_mem_box hc hX hy)))

private lemma typeI_log_bound {c : ℤ} {X : ℕ} (hc : geoConst K + 1 ≤ |(c:ℝ)|)
    (hX : 0 < X) {x y : 𝓞 K} (hy : x*y ∈ box K c X) :
    |Real.log (nrm y : ℝ)| ≤ 1 + (deg K : ℝ) * Real.log ((|(c:ℝ)| + geoConst K) * X) := by
  have hxn : 1 ≤ nrm x := Nat.pos_of_ne_zero
    (nrm_eq_zero.not.mpr (left_ne_zero_of_mul (ne_zero_of_mem_box hc hX hy)))
  have hle : nrm y ≤ nrm (x*y) := by
    rw [nrm_mul]
    exact Nat.le_mul_of_pos_left _ hxn
  have h := (Nat.cast_le.mpr hle).trans (nrm_box_bounds hc hy).2
  have hl := Real.log_le_log (typeI_nrm_pos hc hX hy) h
  rw [Real.log_pow] at hl
  rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
  exact hl.trans (le_add_of_nonneg_left zero_le_one)

private lemma typeI_log_difference {c : ℤ} {X : ℕ} (hc : geoConst K + 1 ≤ |(c:ℝ)|)
    (hX : 0 < X) {x y z : 𝓞 K} (hy : x*y ∈ box K c X) (hz : x*z ∈ box K c X) :
    |Real.log (nrm y : ℝ) - Real.log (nrm z : ℝ)| ≤
      (deg K : ℝ) * geoConst K * ht (x*y - x*z) / X := by
  have hxn : (nrm x : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (nrm_eq_zero.not.mpr (left_ne_zero_of_mul (ne_zero_of_mem_box hc hX hy)))
  have h := log_nrm_box_sub hc hX hy hz
  rw [nrm_mul,nrm_mul,Nat.cast_mul,Nat.cast_mul,
    Real.log_mul hxn (typeI_nrm_pos hc hX hy).ne',
    Real.log_mul hxn (typeI_nrm_pos hc hX hz).ne',add_sub_add_left_eq_sub] at h
  exact h

/- A multiple of the field norm in any basis direction is divisible
by the fixed outer factor. Shifting the cofactor accordingly yields
the same bound for the logarithmic and unweighted inner sums. -/
theorem typeI_shift (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (c : ℤ) (hc : geoConst K + 1 ≤ |(c : ℝ)|) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → ∀ x : 𝓞 K, x ≠ 0 →
      ∀ S : Finset (𝓞 K), (∀ y, y ∈ S ↔ x * y ∈ box K c X) →
      ∀ (t : Fr K) (i : Idx K),
        let E := C * nrm x * Real.log (X : ℝ) * (X : ℝ) ^ deg K / X
        let D := ‖wave t (nrm x • RingOfIntegers.basis K i) - 1‖
        (‖∑ y ∈ S, (Real.log (nrm y : ℝ) : ℂ) *
          (bump c X (x * y) : ℂ) * wave t (x * y)‖ * D ≤ E) ∧
        (‖∑ y ∈ S, (bump c X (x * y) : ℂ) * wave t (x * y)‖ * D ≤ E) := by
  let M := |(c:ℝ)| + geoConst K
  have hM : 1 ≤ M := (one_le_geoConst K).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  let D := (deg K : ℝ) * geoConst K
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) (geoConst_pos K).le
  let A := 1 + (deg K : ℝ) * Real.log M + D
  have hA : 0 ≤ A := by
    unfold A
    have := Real.log_nonneg hM
    positivity
  let L := (deg K : ℝ) + A / Real.log 2
  let C := max 1 (2 * (3:ℝ)^deg K * L)
  refine ⟨C,le_max_left _ _,?_⟩
  intro X hX x hx S hS t i
  have hX0 : 0 < X := by omega
  have hX1 : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hX2 : (1:ℝ) ≤ X := by linarith
  have hX3 : (0:ℝ) < X := Nat.cast_pos.mpr hX0
  have hln := Real.log_le_log (by norm_num : (0:ℝ) < 2) hX1
  have hlnX := Real.log_nonneg hX2
  have hln2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let B := 1 + (deg K : ℝ) * Real.log (M * X)
  have hB : 1 ≤ B := le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hM hX2)))
  have hBL : B + D ≤ L * Real.log X := by
    have hA' : A ≤ A / Real.log 2 * Real.log X := by
      calc
        _ = A / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hln2.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hln (div_nonneg hA hln2.le)
    unfold B L
    rw [Real.log_mul hM0.ne' hX3.ne']
    unfold A at *
    linarith only [hA']
  have hE : 2 * ((3:ℝ)^deg K * (X:ℝ)^deg K) * ((B+D) * ((nrm x:ℝ)/X)) ≤
      C * nrm x * Real.log (X:ℝ) * (X:ℝ)^deg K / X := by
    calc
      _ ≤ 2 * ((3:ℝ)^deg K * (X:ℝ)^deg K) * ((L * Real.log X) * ((nrm x:ℝ)/X)) := by
        gcongr
      _ = 2 * (3:ℝ)^deg K * L * nrm x * Real.log (X:ℝ) * (X:ℝ)^deg K / X := by ring
      _ ≤ _ := by
        have hc' : 2 * (3:ℝ)^deg K * L ≤ C := le_max_right _ _
        gcongr
  constructor
  · apply le_trans _ hE
    exact typeI_inner_bound hX0 hx hS t i (zero_le_one.trans hB) hD
      (fun y => Real.log (nrm y : ℝ)) (fun _ hy => typeI_log_bound hc hX0 hy)
      (fun _ _ hy hz => typeI_log_difference hc hX0 hy hz)
  · apply le_trans _ hE
    have h := typeI_inner_bound hX0 hx hS t i (zero_le_one.trans hB) hD
      (fun _ => 1) (fun _ _ => by simpa only [abs_one] using hB)
      (fun y z _ _ => by
        rw [sub_self,abs_zero]
        exact div_nonneg (mul_nonneg hD (ht_nonneg _)) hX3.le)
    simpa only [Complex.ofReal_one,one_mul] using h

end CMGold
end
