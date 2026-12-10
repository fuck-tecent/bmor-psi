import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.SpectralOverlap

open Finset Real
open scoped BigOperators Pointwise NNReal
namespace ShortIntervalExceptions.Spectrum
noncomputable section

lemma atom_zero (P : Law) {x : ℤ} (hx : x ∉ atoms P) : wt P x = 0 := by
  simp [wt,Finsupp.notMem_support_iff.mp hx]

lemma conv_weight (X Y : Law) (z : ℤ) :
    wt (X*Y) z = ∑ a ∈ atoms X, wt X a*wt Y (z-a) := by
  simp [wt,AddMonoidAlgebra.coeff_mul_apply_left,Finsupp.sum,atoms,sub_eq_neg_add]

lemma atoms_mul_subset (X Y : Law) : atoms (X*Y) ⊆ atoms X+atoms Y := by
  intro z hz
  by_contra h
  have he : wt (X*Y) z = 0 := by
    rw [conv_weight]
    apply sum_eq_zero
    intro a ha
    have hn : z-a ∉ atoms Y := fun hy => h (by simpa using add_mem_add ha hy)
    rw [atom_zero Y hn,mul_zero]
  exact Finsupp.mem_support_iff.mp hz (NNReal.coe_eq_zero.mp he)

lemma shift_sum (A T : Finset ℤ) {a : ℤ} (ha : a ∈ A) (f : ℤ → ℝ)
    (hz : ∀ x ∉ T, f x = 0) :
    ∑ z ∈ A+T, f (z-a) = ∑ x ∈ T, f x := by
  let F := T.image (fun x => a+x)
  have hFT : F ⊆ A+T := by
    rintro z hz; obtain ⟨x,hx,rfl⟩ := mem_image.mp hz; exact add_mem_add ha hx
  calc
    _ = ∑ z ∈ F, f (z-a) := (sum_subset hFT (fun z _ hz' => hz _ (fun hx =>
      hz' (mem_image.mpr ⟨z-a,hx,by abel⟩)))).symm
    _ = _ := by rw [Finset.sum_image (fun _ _ _ _ h => add_left_cancel h)]; simp

private lemma hell_atom {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (habs : 0 < p → 0 < q) :
    (√p-√q)^2 ≤ p*Real.log p-p*Real.log q - p + q := by
  rcases hp.eq_or_lt with rfl|hp'
  · simp [Real.sq_sqrt hq]
  have hq' := habs hp'
  have hrp := Real.sqrt_pos.mpr hp'
  have hrq := Real.sqrt_pos.mpr hq'
  have hh := Real.log_le_sub_one_of_pos (div_pos hrq hrp)
  rw [Real.log_div hrq.ne' hrp.ne',Real.log_sqrt hq,Real.log_sqrt hp] at hh
  have h := mul_le_mul_of_nonneg_left hh hp
  have he : p*(√q/√p-1) = √p*√q-p := by
    field_simp
    nlinarith [congrArg (fun t : ℝ => √q*t) (Real.sq_sqrt hp)]
  rw [he] at h
  nlinarith [Real.sq_sqrt hp,Real.sq_sqrt hq]

private lemma l1_of_hell (W : Finset ℤ) (p q : ℤ → ℝ)
    (hp : ∀ z ∈ W, 0 ≤ p z) (hq : ∀ z ∈ W, 0 ≤ q z)
    (hm : ∑ z ∈ W, p z = 1) (hn : ∑ z ∈ W, q z = 1)
    (h : ∑ z ∈ W, (√(p z)-√(q z))^2 ≤ 1/16) :
    ∑ z ∈ W, |p z-q z| ≤ 1/2 := by
  let u := fun z => |√(p z)-√(q z)|
  let v := fun z => √(p z)+√(q z)
  have he (z) (hz : z ∈ W) : |p z-q z| = u z*v z := by
    have hid : p z-q z = (√(p z)-√(q z))*v z := by
      dsimp only [v]; nlinarith [Real.sq_sqrt (hp z hz),Real.sq_sqrt (hq z hz)]
    rw [hid,abs_mul,abs_of_nonneg (show 0 ≤ v z by dsimp [v]; positivity)]
  have hv : ∑ z ∈ W, (v z)^2 ≤ 4 := calc
    _ ≤ ∑ z ∈ W, (2*p z+2*q z) := sum_le_sum fun z hz => by
      dsimp only [v]; nlinarith [sq_nonneg (√(p z)-√(q z)),Real.sq_sqrt (hp z hz),Real.sq_sqrt (hq z hz)]
    _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum,hm,hn]; norm_num
  have hu : ∑ z ∈ W, (u z)^2 ≤ 1/16 := by simpa only [u,sq_abs] using h
  have hcs := sum_mul_sq_le_sq_mul_sq W u v
  have hlim := mul_le_mul hu hv (sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num)
  rw [sum_congr rfl he]
  nlinarith only [hcs,hlim,sq_nonneg ((∑ z ∈ W, u z*v z)-1/2)]

/-- A small entropy increment produces a single set of translates, of total
X-mass at least one half, with uniform pairwise overlap. -/
theorem entropy_overlap (X Y : Law) (hX : total X=1) (hY : total Y=1)
    (hinc : entropy (X*Y)-entropy Y ≤ 1/32) :
    ∃ V ⊆ atoms X, 1/2 ≤ ∑ a ∈ V, wt X a ∧
      ∀ a ∈ V, ∀ b ∈ V, 1/2 ≤ overlap Y (a-b) := by
  classical
  let W := atoms X+atoms Y
  let p := fun a z => wt Y (z-a)
  let q := wt (X*Y)
  let D := fun a => ∑ z ∈ W, (√(p a z)-√(q z))^2
  have hnorm (a) (ha : a ∈ atoms X) : ∑ z ∈ W, p a z = 1 :=
    (shift_sum _ _ ha _ (fun _ => atom_zero Y)).trans hY
  have hlog (a) (ha : a ∈ atoms X) :
      ∑ z ∈ W, p a z*Real.log (p a z) = -entropy Y := by
    rw [entropy,neg_neg]
    apply shift_sum (atoms X) (atoms Y) ha (fun x => wt Y x*Real.log (wt Y x))
    intro x hx; simp [atom_zero Y hx]
  have hw (z : ℤ) : ∑ a ∈ atoms X, wt X a*p a z = q z := (conv_weight X Y z).symm
  have weighted (f : ℤ → ℝ) :
      ∑ a ∈ atoms X, wt X a*(∑ z ∈ W, p a z*f z) = ∑ z ∈ W, q z*f z := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => by rw [← hw, sum_mul]; simp only [mul_assoc]
  have hq : ∑ z ∈ W, q z = 1 := by
    have hh := weighted (fun _ => 1)
    simp only [mul_one] at hh
    rw [← hh,sum_congr rfl (fun a ha => by rw [hnorm _ ha,mul_one])]
    exact hX
  have hqlog : ∑ z ∈ W, q z*Real.log (q z) = -entropy (X*Y) := by
    rw [entropy,neg_neg]
    exact (sum_subset (atoms_mul_subset X Y) (fun x _ hx => by simp [q,atom_zero _ hx])).symm
  have hD (a) (ha : a ∈ atoms X) : D a ≤ -entropy Y - ∑ z ∈ W, p a z*Real.log (q z) := by
    have hp : 0 < wt X a := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha))
    have hh (z : ℤ) : 0 < p a z → 0 < q z := fun h => (mul_pos hp h).trans_le
      ((single_le_sum (f := fun t => wt X t*p t z) (fun _ _ => by dsimp only [p]; positivity) ha).trans_eq (hw z))
    have h := sum_le_sum (s := W) (fun z _ => hell_atom (p := p a z) (q := q z) (by dsimp only [p]; positivity) (by dsimp only [q]; positivity) (hh z))
    simpa only [D,sum_add_distrib,sum_sub_distrib,hlog a ha,hnorm a ha,hq,sub_add_cancel] using h
  have hav : ∑ a ∈ atoms X, wt X a*D a ≤ 1/32 := by
    refine le_trans (sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (hD a ha) (by positivity))) ?_
    simp_rw [mul_sub]
    rw [sum_sub_distrib,← sum_mul,weighted,hqlog]
    change total X*_ - _ ≤ _
    rw [hX]
    linarith
  let V := (atoms X).filter (fun a => D a ≤ 1/16)
  have hbad (a) (ha : a ∈ atoms X) :
      wt X a ≤ (if D a ≤ 1/16 then wt X a else 0) + 16*(wt X a*D a) := by
    by_cases h : D a ≤ 1/16
    · simp only [h,ite_true,le_add_iff_nonneg_right]
      have : 0 ≤ D a := sum_nonneg fun _ _ => sq_nonneg _
      positivity
    · simp only [h,ite_false,zero_add]
      nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge h)) (show 0≤wt X a by positivity)]
  have hb := sum_le_sum hbad
  rw [sum_add_distrib,← sum_filter,← mul_sum] at hb
  change total X ≤ (∑ a ∈ V, wt X a)+_ at hb
  refine ⟨V,filter_subset ..,by linarith,?_⟩
  intro a ha b hb'
  have hl (c) (hc : c ∈ V) := l1_of_hell W (p c) q
    (fun _ _ => by dsimp only [p]; positivity) (fun _ _ => by dsimp only [q]; positivity)
    (hnorm _ (mem_filter.mp hc).1) hq (mem_filter.mp hc).2
  have ht : ∑ z ∈ W, |p a z-p b z| ≤ 1 := calc
    _ ≤ ∑ z ∈ W, (|p a z-q z|+|p b z-q z|) := sum_le_sum fun z _ => by
      simpa only [Real.dist_eq,abs_sub_comm (q z)] using dist_triangle (p a z) (q z) (p b z)
    _ ≤ _ := by rw [sum_add_distrib]; linarith [hl a ha,hl b hb']
  have hs : ∑ z ∈ W, min (p a z) (p b z) = overlap Y (a-b) := by
    let f := fun x => min (wt Y x) (wt Y (x+(a-b)))
    have he : ∀ z, min (p a z) (p b z) = f (z-a) := fun z => by
      dsimp only [f,p]; rw [show z-a+(a-b)=z-b by abel]
    simp_rw [he]
    apply shift_sum _ _ (mem_filter.mp ha).1 f
    intro x hx; simp [f,atom_zero Y hx]
  have hid (z) : 2*min (p a z) (p b z) = p a z+p b z-|p a z-p b z| := by
    rcases le_total (p a z) (p b z) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hid' := sum_congr (s₁ := W) rfl (fun z _ => hid z)
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,hnorm _ (mem_filter.mp ha).1,
    hnorm _ (mem_filter.mp hb').1,hs] at hid'
  linarith

lemma total_pow (X : Law) (hX : total X=1) (n : ℕ) : total (X^n)=1 := by
  have h : tr (X^n) 0 = (tr X 0)^n := by simp only [tr_eq,map_pow]
  rw [tr_zero,tr_zero,hX] at h
  exact_mod_cast (show (total (X^n):ℂ) = 1 by simpa using h)

/-- Mixing translates cannot decrease the entropy of a finite law. -/
lemma entropy_mul_mono (X Y : Law) (hX : total X=1) : entropy Y ≤ entropy (X*Y) := by
  let W := atoms X+atoms Y
  let f := fun t : ℝ => t*Real.log t
  have hzero : f 0=0 := by simp [f]
  have hj (z : ℤ) : f (wt (X*Y) z) ≤ ∑ a ∈ atoms X, wt X a*f (wt Y (z-a)) := by
    rw [conv_weight]
    simpa only [f,smul_eq_mul] using Real.convexOn_mul_log.map_sum_le
      (fun a (_ : a ∈ atoms X) => show 0 ≤ wt X a by positivity) hX
      (fun a (_ : a ∈ atoms X) => show wt Y (z-a) ∈ Set.Ici (0:ℝ) by exact NNReal.coe_nonneg _)
  have h := sum_le_sum (s := W) (fun z _ => hj z)
  rw [sum_comm] at h
  have hid (a) (ha : a ∈ atoms X) : ∑ z ∈ W, wt X a*f (wt Y (z-a)) = wt X a*(-entropy Y) := by
    rw [← mul_sum,entropy,neg_neg]
    congr 1
    exact shift_sum (atoms X) (atoms Y) ha (fun t => f (wt Y t)) (fun t ht => by rw [atom_zero Y ht,hzero])
  have hq : ∑ z ∈ W, f (wt (X*Y) z) = -entropy (X*Y) := by
    rw [entropy,neg_neg]
    exact (sum_subset (atoms_mul_subset X Y) (fun z _ hz => by rw [atom_zero _ hz]; exact hzero)).symm
  rw [sum_congr rfl hid,← sum_mul,hq] at h
  change -entropy (X*Y) ≤ total X*(-entropy Y) at h
  linarith [show total X*(-entropy Y) = -entropy Y by rw [hX,one_mul]]


end
end ShortIntervalExceptions.Spectrum
