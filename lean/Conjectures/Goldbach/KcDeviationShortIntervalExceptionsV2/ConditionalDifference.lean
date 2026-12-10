import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.DyadicEntropy

open Finset Real
open scoped BigOperators Pointwise NNReal
namespace ShortIntervalExceptions.Spectrum
noncomputable section

lemma mean_swap (X Y : Law) (f : ℤ → ℤ → ℝ) :
    mean X (fun x => mean Y (f x)) = mean Y (fun y => mean X (fun x => f x y)) := by
  simp only [mean,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [mul_comm (wt X _) (wt Y _)]

lemma mean_disintegrate (X Z : Law) (f : ℤ → ℤ → ℝ) :
    mean (X*Z) (fun s => mean (givenSum X Z s) (f s)) =
      mean X (fun x => mean Z (fun z => f (x+z) x)) := by
  have inner (s) (hs : s ∈ atoms (X*Z)) :
      wt (X*Z) s * mean (givenSum X Z s) (f s) =
        ∑ x ∈ atoms X, wt X x * (wt Z (s-x) * f s x) := by
    rw [mean,sum_subset (givenSum_support ..) (fun a _ ha => by simp [atom_zero _ ha]),mul_sum]
    apply sum_congr rfl
    intro x _
    rw [givenSum_weight]
    field_simp [show wt (X*Z) s ≠ 0 from NNReal.coe_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)]
  unfold mean at *
  rw [sum_congr rfl inner,sum_comm,sum_atoms_eq]
  apply sum_congr rfl
  intro x hx
  rw [← mul_sum]
  congr 1
  simpa using shift_sum (atoms X) (atoms Z) hx (fun z => wt Z z*f (x+z) x)
    (fun z hz => by simp [atom_zero _ hz])

def reflected (P : Law) : Law :=
  AddMonoidAlgebra.ofCoeff (Finsupp.indicator (-atoms P) fun z _ => P.coeff (-z))

lemma wt_reflected (P : Law) (a : ℤ) : wt (reflected P) a = wt P (-a) := by
  by_cases ha : -a ∈ atoms P
  · simp [wt,reflected,Finsupp.indicator_apply,ha]
  · have h := atom_zero P ha
    simpa [wt,reflected,Finsupp.indicator_apply,ha] using h.symm

lemma atom_pos {P : Law} {x : ℤ} : 0 < wt P x ↔ x ∈ atoms P := by
  exact NNReal.coe_pos.trans (pos_iff_ne_zero.trans Finsupp.mem_support_iff.symm)

lemma atoms_reflected (P : Law) : atoms (reflected P) = -atoms P := by
  ext a
  rw [← atom_pos,wt_reflected,atom_pos]
  simp

lemma mean_reflected (P : Law) (f : ℤ → ℝ) :
    mean (reflected P) f = mean P (fun x => f (-x)) := by
  simp only [mean,atoms_reflected,wt_reflected,Finset.sum_neg_index,neg_neg]

lemma mean_convolution (X Z : Law) (f : ℤ → ℝ) :
    mean (X*Z) f = mean X (fun x => mean Z (fun z => f (x+z))) := by
  have h (s) (hs : s ∈ atoms (X*Z)) : mean (givenSum X Z s) (fun _ => f s) = f s := by
    rw [mean,← sum_mul]
    change total (givenSum X Z s) * _ = _
    rw [givenSum_total X Z hs,one_mul]
  convert mean_disintegrate X Z (fun s _ => f s) using 1
  unfold mean
  exact sum_congr rfl fun s hs => congrArg (wt (X*Z) s * ·) (h s hs).symm

def difference (X Y : Law) : Law := X * reflected Y

lemma mean_difference (X Y : Law) (f : ℤ → ℝ) :
    mean (difference X Y) f = mean X (fun x => mean Y (fun y => f (x-y))) := by
  simp [difference,mean_convolution,mean_reflected,sub_eq_add_neg]

/-- Both conditionings compute the same joint law of the total difference
and the difference of the first summands. -/
theorem difference_disintegrate (X Z Y W : Law) (f : ℤ → ℤ → ℝ) :
    mean (X*Z) (fun s => mean (Y*W) (fun t =>
      mean (difference (givenSum X Z s) (givenSum Y W t)) (f (s-t)))) =
    mean (difference X Y * difference Z W) (fun h =>
      mean (givenSum (difference X Y) (difference Z W) h) (f h)) := by
  simp_rw [mean_difference]
  have step (s) :
      mean (Y*W) (fun t => mean (givenSum X Z s) (fun x =>
        mean (givenSum Y W t) (fun y => f (s-t) (x-y)))) =
      mean (givenSum X Z s) (fun x =>
        mean Y (fun y => mean W (fun w => f (s-(y+w)) (x-y)))) := by
    rw [mean_swap]
    simp_rw [mean_disintegrate Y W (fun t y => f (s-t) (_-y))]
  simp_rw [step]
  rw [mean_disintegrate X Z (fun s x => mean Y (fun y =>
    mean W (fun w => f (s-(y+w)) (x-y)))),mean_disintegrate]
  simp_rw [mean_difference]
  congr 1
  funext x
  rw [mean_swap Z Y]
  simp only [sub_add_sub_comm]

lemma mem_givenSum {X Z : Law} {s x : ℤ} (hs : s ∈ atoms (X*Z)) :
    x ∈ atoms (givenSum X Z s) ↔ x ∈ atoms X ∧ s-x ∈ atoms Z := by
  rw [← atom_pos,givenSum_weight,div_pos_iff_of_pos_right (atom_pos.mpr hs),← atom_pos,← atom_pos]
  constructor
  · intro hp
    exact ⟨lt_of_le_of_ne (NNReal.coe_nonneg _) (fun h => by simp [← h] at hp),
      lt_of_le_of_ne (NNReal.coe_nonneg _) (fun h => by simp [← h] at hp)⟩
  · exact fun ⟨hx,hz⟩ => mul_pos hx hz

lemma mem_difference (X Y : Law) (d : ℤ) :
    d ∈ atoms (difference X Y) ↔ ∃ x ∈ atoms X, ∃ y ∈ atoms Y, x-y=d := by
  rw [difference,sum_atoms_eq,atoms_reflected]
  constructor
  · intro hd
    obtain ⟨x,hx,b,hb,rfl⟩ := mem_add.mp hd
    exact ⟨x,hx,-b,by simpa using hb,by simp⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact mem_add.mpr ⟨x,hx,-y,by simpa using hy,by abel⟩

lemma conditional_difference_support (X Z Y W : Law) {s t : ℤ}
    (hs : s ∈ atoms (X*Z)) (ht : t ∈ atoms (Y*W)) :
    atoms (difference (givenSum X Z s) (givenSum Y W t)) ⊆
      atoms (givenSum (difference X Y) (difference Z W) (s-t)) := by
  intro d hd
  obtain ⟨x,hx,y,hy,rfl⟩ := (mem_difference ..).mp hd
  obtain ⟨hx,hz⟩ := (mem_givenSum hs).mp hx
  obtain ⟨hy,hw⟩ := (mem_givenSum ht).mp hy
  have hD := (mem_difference X Y (x-y)).mpr ⟨x,hx,y,hy,rfl⟩
  have hE := (mem_difference Z W (s-t-(x-y))).mpr ⟨s-x,hz,t-y,hw,by abel⟩
  have hsum : s-t ∈ atoms (difference X Y * difference Z W) := by
    rw [sum_atoms_eq]
    exact mem_add.mpr ⟨_,hD,_,hE,by abel⟩
  exact (mem_givenSum hsum).mpr ⟨hD,hE⟩

lemma total_reflected (P : Law) : total (reflected P) = total P := by
  simpa [total,mean] using mean_reflected P (fun _ => 1)

lemma total_difference (X Y : Law) (hX : total X=1) (hY : total Y=1) :
    total (difference X Y)=1 := total_mul_law X _ hX ((total_reflected Y).trans hY)

private lemma mean_atom (P : Law) (a : ℤ) :
    mean P (fun x => if x=a then 1 else 0) = wt P a := by
  by_cases ha : a ∈ atoms P
  · simp [mean,mul_ite,ha]
  · simp [mean,mul_ite,ha,atom_zero P ha]

lemma reflected_convolution (Y W : Law) : reflected (Y*W)=reflected Y * reflected W := by
  have eqmean (f : ℤ → ℝ) :
      mean (reflected (Y*W)) f = mean (reflected Y * reflected W) f := by
    rw [mean_reflected,mean_convolution,mean_convolution,mean_reflected]
    simp_rw [mean_reflected,neg_add]
  ext a
  change wt _ a = wt _ a
  simpa only [mean_atom] using eqmean (fun x => if x=a then 1 else 0)

lemma difference_convolution (X Z Y W : Law) :
    difference (X*Z) (Y*W) = difference X Y * difference Z W := by
  simp only [difference,reflected_convolution]
  ac_rfl

lemma entropy_le_cross (L R : Law) (hL : total L=1) (hR : total R=1)
    (hsub : atoms L ⊆ atoms R) : entropy L ≤ mean L (fun a => -Real.log (wt R a)) := by
  have point (a) (ha : a ∈ atoms L) :
      wt L a * Real.log (wt R a) - wt L a * Real.log (wt L a) ≤ wt R a-wt L a := by
    have hp := atom_pos.mpr ha
    have hq := atom_pos.mpr (hsub ha)
    have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at h
    have hh := mul_le_mul_of_nonneg_left h hp.le
    have he : wt L a * (wt R a / wt L a - 1) = wt R a - wt L a := by field_simp
    rw [he,mul_sub] at hh
    exact hh
  have h := sum_le_sum point
  simp only [sum_sub_distrib] at h
  have hmass := sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => show 0 ≤ wt R a from NNReal.coe_nonneg _)
  change _ ≤ total R at hmass
  unfold total at hL
  simp only [entropy,mean,mul_neg,sum_neg_distrib]
  linarith

private lemma avg_le (P : Law) {f g : ℤ → ℝ} (h : ∀ a ∈ atoms P, f a ≤ g a) :
    mean P f ≤ mean P g := sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (NNReal.coe_nonneg _)

theorem conditional_difference_entropy (X Z Y W : Law)
    (hX : total X=1) (hZ : total Z=1) (hY : total Y=1) (hW : total W=1) :
    mean (X*Z) (fun s => mean (Y*W) (fun t =>
      entropy (difference (givenSum X Z s) (givenSum Y W t)))) ≤
    entropy (difference X Y)+entropy (difference Z W)-entropy (difference (X*Z) (Y*W)) := by
  let D := difference X Y
  let E := difference Z W
  let f (h d : ℤ) := -Real.log (wt (givenSum D E h) d)
  calc
    _ ≤ mean (X*Z) (fun s => mean (Y*W) (fun t =>
        mean (difference (givenSum X Z s) (givenSum Y W t)) (f (s-t)))) := by
      apply avg_le
      intro s hs
      apply avg_le
      intro t ht
      have hst : s-t ∈ atoms (D*E) := by
        rw [← difference_convolution]
        exact (mem_difference ..).mpr ⟨s,hs,t,ht,rfl⟩
      exact entropy_le_cross _ _ (total_difference _ _ (givenSum_total _ _ hs) (givenSum_total _ _ ht))
        (givenSum_total D E hst) (conditional_difference_support _ _ _ _ hs ht)
    _ = mean (D*E) (fun h => mean (givenSum D E h) (f h)) := difference_disintegrate X Z Y W f
    _ = mean (D*E) (fun h => entropy (givenSum D E h)) := by
      congr 1
      funext h
      simp [entropy,mean,f]
    _ = _ := by
      rw [difference_convolution]
      exact givenSum_entropy D E (total_difference _ _ hX hY) (total_difference _ _ hZ hW)


def ruzsaDistance (X Y : Law) : ℝ :=
  entropy (difference X Y) - (entropy X + entropy Y)/2

private lemma avg_sub_half (P : Law) (f g j : ℤ → ℝ) :
    mean P (fun x => f x - (g x + j x)/2) = mean P f - (mean P g + mean P j)/2 := by
  simp only [mean,mul_sub,mul_div_assoc',mul_add,sum_sub_distrib,sum_add_distrib,← sum_div]

private lemma avg_constant {P : Law} (hP : total P=1) (r : ℝ) : mean P (fun _ => r)=r := by
  rw [mean,← sum_mul]
  change total P * r = r
  rw [hP,one_mul]

/-- The distance of two separate sums plus the mean conditional distance
is bounded by the sum of the two input distances. -/
theorem ruzsa_chain (X Z Y W : Law) (hX : total X=1) (hZ : total Z=1)
    (hY : total Y=1) (hW : total W=1) :
    ruzsaDistance (X*Z) (Y*W) + mean (X*Z) (fun s => mean (Y*W) (fun t =>
      ruzsaDistance (givenSum X Z s) (givenSum Y W t))) ≤
      ruzsaDistance X Y + ruzsaDistance Z W := by
  have h := conditional_difference_entropy X Z Y W hX hZ hY hW
  have hx : mean (X*Z) (fun s => entropy (givenSum X Z s)) =
    entropy X+entropy Z-entropy (X*Z) := givenSum_entropy X Z hX hZ
  have hy : mean (Y*W) (fun t => entropy (givenSum Y W t)) =
    entropy Y+entropy W-entropy (Y*W) := givenSum_entropy Y W hY hW
  simp only [ruzsaDistance,avg_sub_half,avg_constant (total_mul_law Y W hY hW),
    avg_constant (total_mul_law X Z hX hZ),hx,hy]
  linarith only [h]

/-- Equation (78) for any minimizing pair of probability laws on A. -/
theorem distance_for_minimizer (A : Finset ℤ) (X Y : Law)
    (hX : total X=1) (hY : total Y=1) (hxA : atoms X ⊆ A) (hyA : atoms Y ⊆ A)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hmin : ∀ P Q : Law, total P=1 → total Q=1 → atoms P ⊆ A → atoms Q ⊆ A →
      ruzsaDistance X Y+lam*(distUniform X A+distUniform Y A) ≤
      ruzsaDistance P Q+lam*(distUniform P A+distUniform Q A)) {n : ℕ} (hn : 1 ≤ n) :
    ruzsaDistance (X^n) (Y^n) ≤ ruzsaDistance X Y+(lam/2)*jointGain X Y n := by
  apply distance_of_chain A X Y ruzsaDistance hX hY hxA hyA hlam hmin _ hn
  intro k _
  simpa only [pow_succ' X k,pow_succ' Y k,conditionalCost] using
    ruzsa_chain X (X^k) Y (Y^k) hX (total_pow X hX k) hY (total_pow Y hY k)

end
end ShortIntervalExceptions.Spectrum
