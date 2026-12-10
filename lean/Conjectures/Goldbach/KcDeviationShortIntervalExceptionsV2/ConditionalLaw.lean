import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.EntropyCover

open Finset Real
open scoped BigOperators Pointwise NNReal
namespace ShortIntervalExceptions.Spectrum
noncomputable section

def givenSum (X Z : Law) (s : ℤ) : Law :=
  AddMonoidAlgebra.ofCoeff (Finsupp.indicator (atoms X) fun x _ =>
    X.coeff x * Z.coeff (s-x) / (X*Z).coeff s)

lemma givenSum_support (X Z : Law) (s : ℤ) : atoms (givenSum X Z s) ⊆ atoms X :=
  Finsupp.support_indicator_subset _ _

lemma givenSum_weight (X Z : Law) (s x : ℤ) :
    wt (givenSum X Z s) x = wt X x * wt Z (s-x) / wt (X*Z) s := by
  by_cases hx : x ∈ atoms X
  · simp [wt,givenSum,Finsupp.indicator_apply,hx]
  · rw [atom_zero X hx,zero_mul,zero_div,atom_zero _ (fun h => hx (givenSum_support X Z s h))]

lemma sum_atoms_eq (X Z : Law) : atoms (X*Z) = atoms X+atoms Z := by
  apply Subset.antisymm (atoms_mul_subset ..)
  intro s hs
  obtain ⟨x,hx,z,hz,rfl⟩ := mem_add.mp hs
  have h := single_le_sum (s := atoms X) (f := fun a => wt X a * wt Z (x+z-a))
    (fun _ _ => by positivity) hx
  rw [← conv_weight,add_sub_cancel_left] at h
  have pos (P : Law) (a) (ha : a ∈ atoms P) : 0 < wt P a :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha))
  exact Finsupp.mem_support_iff.mpr (ne_of_gt (NNReal.coe_pos.mp ((mul_pos (pos _ _ hx) (pos _ _ hz)).trans_le h)))

lemma givenSum_total (X Z : Law) {s : ℤ} (hs : s ∈ atoms (X*Z)) : total (givenSum X Z s) = 1 := by
  unfold total
  rw [sum_subset (givenSum_support X Z s) (fun x _ hx => atom_zero _ hx)]
  simp_rw [givenSum_weight]
  rw [← sum_div,← conv_weight,div_self]
  exact NNReal.coe_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)

/-- Summing the conditional laws against the law of the sum recovers X. -/
lemma givenSum_average (X Z : Law) (hZ : total Z=1) (x : ℤ) :
    ∑ s ∈ atoms (X*Z), wt (X*Z) s * wt (givenSum X Z s) x = wt X x := by
  by_cases hx : x ∈ atoms X
  · have he (s) (hs : s ∈ atoms (X*Z)) : wt (X*Z) s * wt (givenSum X Z s) x =
        wt X x * wt Z (s-x) := by
      rw [givenSum_weight]; field_simp [show wt (X*Z) s ≠ 0 from NNReal.coe_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)]
    rw [sum_congr rfl he,← mul_sum,sum_atoms_eq,shift_sum _ _ hx _ (fun _ => atom_zero Z)]
    change wt X x * total Z = _
    rw [hZ,mul_one]
  · rw [atom_zero X hx]
    exact sum_eq_zero fun s _ => by rw [atom_zero _ (fun h => hx (givenSum_support X Z s h)),mul_zero]

/-- The entropy lost by conditioning the first summand is exactly the entropy
gained by adding it to Z. The statement includes zero atoms in every fiber. -/
theorem givenSum_entropy (X Z : Law) (hX : total X=1) (hZ : total Z=1) :
    ∑ s ∈ atoms (X*Z), wt (X*Z) s * entropy (givenSum X Z s) =
      entropy X + entropy Z - entropy (X*Z) := by
  let S := atoms (X*Z)
  let w (s x : ℤ) := wt X x * wt Z (s-x)
  have he (s) (hs : s ∈ S) :
      wt (X*Z) s * entropy (givenSum X Z s) =
      wt (X*Z) s * Real.log (wt (X*Z) s) -
        ∑ x ∈ atoms X, (w s x * Real.log (wt X x)+w s x * Real.log (wt Z (s-x))) := by
    have hsp : wt (X*Z) s ≠ 0 := by exact NNReal.coe_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)
    rw [entropy,sum_subset (givenSum_support X Z s) (fun x _ hx => by simp [atom_zero _ hx]),mul_neg,mul_sum]
    have term (x) (hx : x ∈ atoms X) :
        wt (X*Z) s * (wt (givenSum X Z s) x * Real.log (wt (givenSum X Z s) x)) =
        (w s x * Real.log (wt X x)+w s x * Real.log (wt Z (s-x))) -
        w s x*Real.log (wt (X*Z) s) := by
      rw [givenSum_weight]
      dsimp only [w]
      by_cases hz : wt Z (s-x)=0
      · simp [hz]
      have hx' : wt X x ≠ 0 := by exact NNReal.coe_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)
      rw [Real.log_div (mul_ne_zero hx' hz) hsp,Real.log_mul hx' hz]
      field_simp
    rw [sum_congr rfl term,sum_sub_distrib,← sum_mul]
    change -(_ - (∑ x ∈ atoms X, wt X x*wt Z (s-x))*_) = _
    rw [← conv_weight]; ring
  have first (x) (hx : x ∈ atoms X) :
      ∑ s ∈ S, w s x*Real.log (wt X x) = wt X x*Real.log (wt X x) := by
    simp only [w,← sum_mul,← mul_sum]
    change _ * (∑ s ∈ atoms (X*Z), _) * _ = _
    rw [sum_atoms_eq,shift_sum _ _ hx _ (fun _ => atom_zero Z)]
    change wt X x * total Z * _ = _
    rw [hZ,mul_one]
  have second (x) (hx : x ∈ atoms X) :
      ∑ s ∈ S, w s x*Real.log (wt Z (s-x)) = wt X x*(-entropy Z) := by
    simp only [w,mul_assoc,← mul_sum]
    congr 1
    rw [show S=atoms X+atoms Z from sum_atoms_eq ..,entropy,neg_neg]
    exact shift_sum _ _ hx (fun z => wt Z z*Real.log (wt Z z)) (fun z hz => by simp [atom_zero Z hz])
  rw [sum_congr rfl he,sum_sub_distrib,sum_comm (s := S) (t := atoms X)]
  simp_rw [sum_add_distrib]
  rw [sum_congr rfl first,sum_congr rfl second,← sum_mul]
  change _ - (_+ total X*(-entropy Z)) = _
  rw [hX]; unfold entropy; ring

lemma givenSum_smoothed_average (X Z U : Law) (hZ : total Z=1) (x : ℤ) :
    ∑ s ∈ atoms (X*Z), wt (X*Z) s * wt (givenSum X Z s * U) x = wt (X*U) x := by
  simp_rw [mul_comm (givenSum X Z _) U,conv_weight U, mul_sum]
  rw [sum_comm,mul_comm X U,conv_weight]
  exact sum_congr rfl fun a _ => by
    simp_rw [mul_left_comm (wt (X*Z) _) (wt U a)]
    rw [← mul_sum,givenSum_average X Z hZ]

lemma total_mul_law (X Z : Law) (hX : total X=1) (hZ : total Z=1) : total (X*Z)=1 := by
  have h : tr (X*Z) 0 = tr X 0 * tr Z 0 := by simp only [tr_eq,map_mul]
  rw [tr_zero,tr_zero,tr_zero,hX,hZ] at h
  exact_mod_cast (show (total (X*Z):ℂ) = 1 by simpa using h)

/-- After an independent smoothing, conditioning lowers entropy in expectation. -/
lemma givenSum_smoothed_entropy (X Z U : Law) (hX : total X=1) (hZ : total Z=1) :
    ∑ s ∈ atoms (X*Z), wt (X*Z) s * entropy (givenSum X Z s * U) ≤ entropy (X*U) := by
  let W := atoms (X*U)
  let C (s : ℤ) := givenSum X Z s * U
  let f (x : ℝ) := x*Real.log x
  have hc (s) : atoms (C s) ⊆ W := by
    dsimp only [C,W]
    rw [sum_atoms_eq,sum_atoms_eq]
    exact add_subset_add_right (givenSum_support X Z s)
  have he (s) : entropy (C s) = -(∑ x ∈ W, f (wt (C s) x)) := by
    unfold entropy
    rw [sum_subset (hc s) (fun x _ hx => by simp [atom_zero _ hx])]
  have hj (x : ℤ) : f (wt (X*U) x) ≤ ∑ s ∈ atoms (X*Z), wt (X*Z) s * f (wt (C s) x) := by
    rw [← givenSum_smoothed_average X Z U hZ x]
    exact Real.convexOn_mul_log.map_sum_le (fun i _ => NNReal.coe_nonneg _)
      (total_mul_law X Z hX hZ) (fun i _ => show wt (C i) x ∈ Set.Ici (0:ℝ) from NNReal.coe_nonneg _)
  change (∑ s ∈ atoms (X*Z), wt (X*Z) s * entropy (C s)) ≤ _
  simp_rw [he,mul_neg,mul_sum]
  rw [sum_neg_distrib, sum_comm]
  exact neg_le_neg (sum_le_sum (fun x _ => hj x))

/-- Half the single entropy increment pays for the mean increase in
the reference-law distance. -/
theorem givenSum_distUniform (X Z : Law) (hX : total X=1) (hZ : total Z=1) (A : Finset ℤ) :
    ∑ s ∈ atoms (X*Z), wt (X*Z) s * distUniform (givenSum X Z s) A ≤
      distUniform X A + (entropy (X*Z)-entropy Z)/2 := by
  have hu := givenSum_smoothed_entropy X Z (uniform (-A)) hX hZ
  unfold distUniform
  simp_rw [mul_sub, mul_div_assoc',mul_add]
  rw [sum_sub_distrib,← sum_div,sum_add_distrib,← sum_mul,givenSum_entropy X Z hX hZ]
  change _ - (_ + total (X*Z)*_) / 2 ≤ _
  rw [total_mul_law X Z hX hZ]
  linarith

def mean (P : Law) (f : ℤ → ℝ) := ∑ x ∈ atoms P, wt P x*f x

private lemma mean_const {P : Law} (hP : total P=1) (r : ℝ) : mean P (fun _ => r) = r := by
  rw [mean,← sum_mul]; change total P * r = r; rw [hP,one_mul]

private lemma mean_add (P : Law) (f g : ℤ → ℝ) :
    mean P (fun x => f x+g x) = mean P f+mean P g := by simp [mean,mul_add,sum_add_distrib]

private lemma mean_mul (P : Law) (a : ℝ) (f : ℤ → ℝ) :
    mean P (fun x => a*f x) = a*mean P f := by
  simp only [mean,mul_sum]; exact sum_congr rfl fun _ _ => by ring

private lemma mean_mono (P : Law) {f g : ℤ → ℝ} (h : ∀ x ∈ atoms P, f x ≤ g x) :
    mean P f ≤ mean P g := sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (by positivity)

/-- Lower bound for the average conditional distance, for any pair minimizing
the indicated penalized cost over laws supported on A. -/
theorem conditional_competitors (A : Finset ℤ) (X Y Z W : Law) (cost : Law → Law → ℝ)
    (hX : total X=1) (hY : total Y=1) (hZ : total Z=1) (hW : total W=1)
    (hxA : atoms X ⊆ A) (hyA : atoms Y ⊆ A) {lam : ℝ} (hlam : 0 ≤ lam)
    (hmin : ∀ P Q : Law, total P=1 → total Q=1 → atoms P ⊆ A → atoms Q ⊆ A →
      cost X Y+lam*(distUniform X A+distUniform Y A) ≤
      cost P Q+lam*(distUniform P A+distUniform Q A)) :
    cost X Y-lam/2*((entropy (X*Z)-entropy Z)+(entropy (Y*W)-entropy W)) ≤
      mean (X*Z) (fun s => mean (Y*W) (fun t => cost (givenSum X Z s) (givenSum Y W t))) := by
  let P := givenSum X Z
  let Q := givenSum Y W
  let base := cost X Y+lam*(distUniform X A+distUniform Y A)
  have h1 := total_mul_law X Z hX hZ
  have h2 := total_mul_law Y W hY hW
  have inner (s) (hs : s ∈ atoms (X*Z)) :
      base ≤ mean (Y*W) (fun t => cost (P s) (Q t))+lam*(distUniform (P s) A+
        mean (Y*W) (fun t => distUniform (Q t) A)) := by
    have hh := mean_mono (Y*W) (f := fun _ => base) (fun t ht =>
      hmin (P s) (Q t) (givenSum_total X Z hs) (givenSum_total Y W ht)
        ((givenSum_support ..).trans hxA) ((givenSum_support ..).trans hyA))
    simpa only [mean_add,mean_mul,mean_const h2] using hh
  have hh := mean_mono (X*Z) (f := fun _ => base) inner
  simp only [mean_const h1,mean_add,mean_mul] at hh
  have hx := givenSum_distUniform X Z hX hZ A
  have hy := givenSum_distUniform Y W hY hW A
  change mean (X*Z) (fun s => distUniform (P s) A) ≤ _ at hx
  change mean (Y*W) (fun t => distUniform (Q t) A) ≤ _ at hy
  dsimp only [base] at hh
  change _ ≤ mean (X*Z) (fun s => mean (Y*W) (fun t => cost (P s) (Q t)))
  linarith only [hh,mul_le_mul_of_nonneg_left (add_le_add hx hy) hlam]

end
end ShortIntervalExceptions.Spectrum
