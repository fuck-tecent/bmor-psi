import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.GramEvaluator

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace KernelCert

def tickShift (t : ℤ) : ℝ := (t:ℝ)/(latticeP:ℝ)

def gramProfile (q : ℕ) := if q=5 then Fit.Bvec else Fit.B2vec

def tickDifferences (f : RealL2) (s v : ℤ) (mode : ℕ) :=
  if mode=0 ∨ mode=3 then f
  else if mode=1 then diffL (tickShift v) f
  else diffL (tickShift v) (diffL (tickShift s) f)

def rawNormVector (q : ℕ) (l s v : ℤ) (mode : ℕ) (spec : Bool) :=
  let f := tickDifferences (gramProfile q) s v mode
  if spec then projected (tickShift l) f else f

def differenceNumerator (F : ℤ → ℤ) (s v : ℤ) (mode : ℕ) :=
  if mode=0 ∨ mode=3 then F 0
  else if mode=1 then 2*(F 0-F v)
  else 4*(F 0-F v-F s)+2*(F (s-v)+F (s+v))

def rawNormNum (q : ℕ) (l s v : ℤ) (mode : ℕ) (spec : Bool) :=
  differenceNumerator (if spec then gramSpecAt q l else gramNumAt q) s v mode

def rawNormDen (q : ℕ) (spec : Bool) : ℤ :=
  gramDen q * (if spec then 34359738368^2 else 1)

theorem rawNormDen_pos (q : ℕ) (spec : Bool) : 0 < rawNormDen q spec := by
  have hden : 0 < gramDen q := by
    unfold gramDen latticeP
    have h : 0 < (if q=5 then 120 else (1:ℤ)) := by split <;> decide
    positivity
  cases spec <;> simp only [rawNormDen,Bool.false_eq_true,ite_false,ite_true,mul_one]
  · exact hden
  · exact mul_pos hden (by decide)

theorem tickShift_zero : tickShift 0 = 0 := by simp [tickShift]

theorem tickShift_add (a b : ℤ) : tickShift (a+b) = tickShift a+tickShift b := by
  simp [tickShift,add_div]

theorem tickShift_sub (a b : ℤ) : tickShift (a-b) = tickShift a-tickShift b := by
  simp [tickShift,sub_div]

theorem tickShift_projected_offset {l : ℤ} (h : 16 ∣ l) (t k : ℤ) :
    tickShift t + tickShift l*(k:ℝ)/16 = tickShift (t+k*(l/16)) := by
  have hc : ((l/16:ℤ):ℝ)*(16:ℝ) = (l:ℝ) := by exact_mod_cast Int.ediv_mul_cancel h
  have hh := (eq_div_iff (by norm_num : (16:ℝ) ≠ 0)).mpr hc
  simp only [tickShift,Int.cast_add,Int.cast_mul,hh]
  ring

theorem gramProfile_corr {q : ℕ} (hq : q=1 ∨ q=5) (t : ℤ) :
    vecCorr (gramProfile q) (tickShift t) = (gramNumAt q t:ℝ)/(gramDen q:ℝ) := by
  have hp : 0 < latticeP := by decide
  rw [gramNumAt_correct hq]
  rcases hq with rfl | rfl
  · change vecCorr (Fit.B2_memLp.toLp Fit.B2) _ = _
    rw [vecCorr_toLp,tickShift,Fit.corr_B2_integer hp]
    simp only [gramDen,show ¬ (1:ℕ)=5 by decide,ite_false,one_mul,pow_one,Int.cast_neg,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  · change vecCorr (Fit.B_memLp.toLp Fit.B) _ = _
    rw [vecCorr_toLp,tickShift,Fit.corr_B_integer hp]
    simp only [gramDen,ite_true,Int.cast_neg,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]

theorem integer_sum_divide {ι : Type*} (S : Finset ι) (W A : ι → ℤ) (D M : ℤ) :
    (∑ i ∈ S, (W i:ℝ)*((A i:ℝ)/(D:ℝ)))/(M:ℝ)^2 =
      ((∑ i ∈ S, W i*A i : ℤ):ℝ)/((D*M^2:ℤ):ℝ) := by
  have he : (∑ i ∈ S, (W i:ℝ)*((A i:ℝ)/(D:ℝ))) =
      ((∑ i ∈ S, W i*A i : ℤ):ℝ)/(D:ℝ) := by
    simp only [Int.cast_sum,Int.cast_mul,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  push_cast
  ring

theorem gramProfile_projected_corr {q : ℕ} (hq : q=1 ∨ q=5) {l : ℤ} (hl : 0 < l) (h16 : 16 ∣ l) (t : ℤ) :
    vecCorr (projected (tickShift l) (gramProfile q)) (tickShift t) =
      (gramSpecAt q l t:ℝ)/(rawNormDen q true:ℝ) := by
  let A := fun k : ℤ ↦ -Fit.gramNumerator q latticeP (t+k*(l/16))
  have he (k : ℤ) : vecCorr (gramProfile q) (tickShift t+tickShift l*(k:ℝ)/16) =
      (A k:ℝ)/(gramDen q:ℝ) := by
    rw [tickShift_projected_offset h16,gramProfile_corr hq,gramNumAt_correct hq]
  have hsum := integer_sum_divide offsets diagonal A (gramDen q) 34359738368
  rw [projected_corr]
  simp only [he]
  calc
    _ = ((∑ k ∈ offsets, diagonal k*A k : ℤ):ℝ)/((gramDen q*34359738368^2:ℤ):ℝ) := hsum
    _ = _ := by rw [gramSpecAt_correct hq hl h16]; rfl

theorem tickDifferences_sq (f : RealL2) (F : ℤ → ℤ) (D : ℤ)
    (h : ∀ t, vecCorr f (tickShift t) = (F t:ℝ)/(D:ℝ)) (s v : ℤ) (mode : ℕ) :
    ‖tickDifferences f s v mode‖^2 = (differenceNumerator F s v mode:ℝ)/(D:ℝ) := by
  have h0 := h 0
  rw [tickShift_zero] at h0
  by_cases hm : mode=0 ∨ mode=3
  · rw [tickDifferences,differenceNumerator,ite_eq_left hm,ite_eq_left hm,← vecCorr_zero]
    exact h0
  rw [tickDifferences,differenceNumerator,ite_eq_right hm,ite_eq_right hm]
  by_cases ho : mode=1
  · rw [ite_eq_left ho,ite_eq_left ho,diff_sq,h0,h]
    push_cast
    ring
  rw [ite_eq_right ho,ite_eq_right ho,double_diff_sq,h0,h,h,← tickShift_sub,← tickShift_add,h,h]
  push_cast
  ring

theorem projected_tickDifferences (l : ℝ) (f : RealL2) (s v : ℤ) (mode : ℕ) :
    projected l (tickDifferences f s v mode) = tickDifferences (projected l f) s v mode := by
  by_cases h : mode=0 ∨ mode=3
  · simp only [tickDifferences,ite_eq_left h]
  by_cases h1 : mode=1
  · simp only [tickDifferences,ite_eq_right h,ite_eq_left h1,projected_diff]
  · simp only [tickDifferences,ite_eq_right h,ite_eq_right h1,projected_diff]

theorem rawNorm_sq {q : ℕ} (hq : q=1 ∨ q=5) {l : ℤ} (hl : 0 < l) (h16 : 16 ∣ l)
    (s v : ℤ) (mode : ℕ) (spec : Bool) :
    ‖rawNormVector q l s v mode spec‖^2 = (rawNormNum q l s v mode spec:ℝ)/(rawNormDen q spec:ℝ) := by
  cases spec
  · simpa only [rawNormVector,rawNormNum,rawNormDen,Bool.false_eq_true,ite_false,mul_one] using
      tickDifferences_sq (gramProfile q) (gramNumAt q) (gramDen q) (gramProfile_corr hq) s v mode
  · simp only [rawNormVector,rawNormNum,ite_true,projected_tickDifferences]
    exact tickDifferences_sq _ _ _ (gramProfile_projected_corr hq hl h16) s v mode

theorem rawNormNum_nonneg {q : ℕ} (hq : q=1 ∨ q=5) {l : ℤ} (hl : 0 < l) (h16 : 16 ∣ l)
    (s v : ℤ) (mode : ℕ) (spec : Bool) : 0 ≤ rawNormNum q l s v mode spec := by
  have hh := (sq_nonneg _).trans_eq (rawNorm_sq hq hl h16 s v mode spec)
  have hd : (0:ℝ) < rawNormDen q spec := by exact_mod_cast rawNormDen_pos q spec
  have h := (le_div_iff₀ hd).mp hh
  rw [zero_mul] at h
  exact_mod_cast h

end KernelCert
end AquilaSpline
