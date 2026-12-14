import Conjectures.Goldbach.Ogp05Divisor.AdAInner

open Finset Real Filter GaussianChen GaussDisk As05 As05.Radial
open scoped Classical ComplexConjugate
noncomputable section
namespace Dv05Aux
namespace Repel

def pval (u : ℝ) (χ : Fn) (t y : ℝ) (z : G) : ℝ :=
  1 - (phase u * star (χ z) * ph t y).re

def pcost (u : ℝ) (χ : Fn) (t : ℝ) (z : G) : ℝ :=
  pval u χ t (Real.log (N z)) z / N z

lemma cost_nn (u : ℝ) {q : G} {χ : Fn} (h : Twist q χ 0) (t : ℝ) (z : G) :
    0 ≤ pcost u χ t z := by
  have hn := Complex.re_le_norm (phase u * star (χ z) * ph t (Real.log (N z)))
  rw [norm_mul, norm_mul, phase_abs, norm_star, ph_norm, mul_one, one_mul] at hn
  exact div_nonneg (sub_nonneg.mpr (hn.trans (h.bound z))) (N_nn _)

lemma full (u : ℝ) (χ : Fn) (t X : ℝ) :
    (∑ z ∈ (disk X).filter Prime, pcost u χ t z) = 4 * B2.twistLoss X (F u) 0 χ 0 t := by
  let f : G → ℝ := fun z =>
    (1 - (F u z * star (χ z) * Complex.exp
      (-Complex.I * (((0 : ℝ) + (0:ℤ)) * Complex.arg (ι z) + t * Real.log (N z)))).re)/N z
  change _ = 4 * ((∑' z : G, if Prime z ∧ N z ≤ X then f z else 0) / 4)
  rw [tsum_eq_sum (s := (disk X).filter Prime), mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  · refine sum_congr rfl ?_
    intro z hz
    obtain ⟨hd,hz⟩ := mem_filter.mp hz
    rw [ite_eq_left ⟨hz,mem_disk.mp hd⟩]
    simp [f, pcost, pval, ph, F_prime u hz]
  · intro z hz
    exact ite_eq_right fun h => hz (mem_filter.mpr ⟨mem_disk.mpr h.2,h.1⟩)

lemma eval_pair {q : G} [Fintype (GMod q)] [Fintype (GMod q)ˣ] {χ : Fn}
    (u : ℝ) (h : Twist q χ 0) (t y : ℝ) :
    (gPhi q : ℝ) * (gap u / 40) ≤
      (∑ a : (GMod q)ˣ, (pval u χ t y (reprU a) - gap u/1000)) +
      (∑ a : (GMod q)ˣ, (pval u χ t (2*y) (reprU a) - gap u/1000)) := by
  have hφ : (0:ℝ) ≤ gPhi q := by positivity
  have hsum (x : ℝ) : (∑ a : (GMod q)ˣ, (pval u χ t x (reprU a) - gap u/1000)) =
      (gPhi q : ℝ) * (1 - gap u/1000) -
      (phase u * (∑ a : (GMod q)ˣ, star (χ (reprU a))) * ph t x).re := by
    unfold pval
    rw [sum_sub_distrib, sum_sub_distrib, ← Complex.re_sum, ← sum_mul, ← mul_sum, sum_const,
      sum_const, card_univ, card_gMod_units h.nz, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [hsum,hsum,ph_double]
  rcases class_sum h with h0|h0
  · rw [h0, mul_zero, zero_mul, zero_mul, Complex.zero_re]
    linarith [mul_le_mul_of_nonneg_left (gap_upper u) hφ]
  rw [h0,mul_comm (phase u),mul_assoc,mul_assoc]
  simp only [Complex.mul_re (gPhi q : ℂ), Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero]
  linarith [mul_le_mul_of_nonneg_left (pair_chord u (ph_norm t y)) hφ]

variable {u : ℝ} {q : G} {χ : Fn} {t X y d : ℝ}

lemma val_bound (h : Twist q χ 0) (ht : |t| * d ≤ gap u/1000) (hd : d ≤ 1) (hy : 1 ≤ y)
    {a z : G} (ha : gModMk q z = gModMk q a) (hz : z ∈ shell X y d) :
    (pval u χ t y a - gap u/1000) * log (N z) ≤ (6*y*exp y) * pcost u χ t z := by
  obtain ⟨hz', hv, hv'⟩ := mem_filter.mp hz
  have h0 := N_pos (mem_filter.mp hz').2.ne_zero
  have hχ := h.periodic _ _ (gModMk_eq_iff.mp ha)
  have hdiff : (phase u * star (χ z) * ph t (log (N z)) - phase u * star (χ z) * ph t y).re ≤ gap u/1000 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [← mul_sub,norm_mul,norm_mul,phase_abs,one_mul,norm_star,norm_sub_rev]
    simpa using mul_le_mul (h.bound z) ((ph_variation hv.le hv').trans ht) (norm_nonneg _) zero_le_one
  have ve : pval u χ t y a - gap u/1000 ≤ pval u χ t (log (N z)) z := by
    rw [pval, pval, ← hχ]
    rw [Complex.sub_re] at hdiff
    linarith
  have hv0 : 0 ≤ pval u χ t (log (N z)) z := by
    have hc := cost_nn u h t z
    rw [pcost,le_div_iff₀ h0, zero_mul] at hc
    exact hc
  have hn : N z ≤ exp y * 3 := by
    refine ((log_le_iff_le_exp h0).mp hv').trans ?_
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr hd).trans exp_one_lt_three.le) (exp_pos y).le
  rw [pcost, ← mul_div_assoc, le_div_iff₀ h0]
  calc
    _ ≤ pval u χ t (log (N z)) z * (2*y) * (exp y * 3) :=
      mul_le_mul (mul_le_mul ve (by linarith) (by linarith) hv0) hn h0.le
        (mul_nonneg hv0 (by linarith))
    _ = _ := by ring

lemma class_bound (h : Twist q χ 0) (ht : |t| * d ≤ gap u/1000) (hd : d ≤ 1) (hy : 1 ≤ y)
    (hd' : 0 ≤ d) (a : G) (hw : d * exp y ≤ (gPhi q : ℝ) *
          (∑ p ∈ (shell X y d).filter (fun z => gModMk q z = gModMk q a), log (N p))) :
    d * (pval u χ t y a - gap u/1000) ≤ (gPhi q : ℝ) * (6*y) *
      ∑ p ∈ (shell X y d).filter (fun z => gModMk q z = gModMk q a), pcost u χ t p := by
  have hp : (0:ℝ) ≤ gPhi q := by positivity
  let U := (shell X y d).filter (fun z => gModMk q z = gModMk q a)
  by_cases he : pval u χ t y a - gap u/1000 ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hd' he).trans
      (mul_nonneg (mul_nonneg hp (by linarith)) (sum_nonneg fun z _ => cost_nn u h t z))
  have hsum := sum_le_sum (s:=U) (fun p hp =>
    val_bound h ht hd hy (mem_filter.mp hp).2 (mem_filter.mp hp).1)
  rw [← mul_sum,← mul_sum] at hsum
  apply le_of_mul_le_mul_right _ (exp_pos y)
  calc
    _ = (pval u χ t y a - gap u/1000) * (d * exp y) := by ring
    _ ≤ (pval u χ t y a - gap u/1000) * ((gPhi q : ℝ) * (∑ p ∈ U, log (N p))) :=
      mul_le_mul_of_nonneg_left hw (le_of_not_ge he)
    _ = (gPhi q : ℝ) * ((pval u χ t y a - gap u/1000) * (∑ p ∈ U, log (N p))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsum hp).trans_eq (by unfold U; ring)

def pmass (u X : ℝ) (χ : Fn) (t y d : ℝ) : ℝ :=
  ∑ p ∈ shell X y d, pcost u χ t p

lemma units_bound (u : ℝ) [Fintype (GMod q)ˣ] (h : Twist q χ 0) (X t y d : ℝ) :
    (∑ a : (GMod q)ˣ,
      ∑ p ∈ (shell X y d).filter (fun z => gModMk q z = gModMk q (reprU a)), pcost u χ t p) ≤
        pmass u X χ t y d := by
  simp only [sum_filter, pmass]
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  by_cases he : ∃ a : (GMod q)ˣ, gModMk q z = gModMk q (reprU a)
  · obtain ⟨a,ha⟩ := he
    rw [sum_eq_single_of_mem a (mem_univ _), ite_eq_left ha]
    intro b _ hb
    refine ite_eq_right ?_
    intro he
    rw [ha,reprU_eq,reprU_eq] at he
    exact hb (Units.ext he.symm)
  · simpa [not_exists.mp he] using cost_nn u h t z

lemma pmass_nn (u : ℝ) (h : Twist q χ 0) (X t y d : ℝ) : 0 ≤ pmass u X χ t y d :=
  sum_nonneg fun z _ => cost_nn u h t z

theorem node :
    ∀ᶠ L : ℝ in atTop, ∀ (q : G) (χ : Fn) (t u : ℝ), 1/L ≤ gap u → Twist q χ 0 →
      N q ≤ L → |t| ≤ L ^ 10 →
      ∀ y X : ℝ, √L ≤ y → exp (2*y+width L) ≤ X →
      gap u * width L ≤ 480*y * (pmass u X χ t y (width L) + pmass u X χ t (2*y) (width L)) := by
  filter_upwards [shell_weight, eventually_ge_atTop 1000] with L hL hl
  intro q χ t u hu h hp ht y X hy hx
  have hL' : 1 ≤ L := by linarith
  have hy' : 1 ≤ y := (show 1 ≤ √L by simpa using sqrt_le_sqrt hL').trans hy
  have hd := width_pos (by linarith : 0 < L)
  let _ := fintypeGMod h.nz
  have h1 (v : ℝ) (hv : y ≤ v) (hv' : v ≤ 2*y) :
      width L * (∑ a : (GMod q)ˣ, (pval u χ t v (reprU a) - gap u/1000)) ≤
       (gPhi q : ℝ) * (6*v) * pmass u X χ t v (width L) := by
    rw [mul_sum]
    have hx' : exp (v + width L) ≤ X :=
      (exp_le_exp.mpr (by linarith : v + width L ≤ 2*y + width L)).trans hx
    refine (sum_le_sum fun a _ => class_bound h (gap_width hl ht hu) (width_le hL')
      (hy'.trans hv) hd.le (reprU a)
        (hL q _ h.nz hp (reprU_cop a) v X (hy.trans hv) hx')).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (units_bound u h X t v (width L))
      (mul_nonneg (by positivity) (by linarith))
  have h2 := mul_le_mul_of_nonneg_left (eval_pair u h t y) hd.le
  rw [mul_add] at h2
  have h3 := h2.trans (add_le_add (h1 y le_rfl (by linarith)) (h1 (2*y) (by linarith) le_rfl))
  have hφ : (0:ℝ) < gPhi q := by exact_mod_cast gPhi_pos h.nz
  have hn := mul_nonneg (mul_nonneg hφ.le (by linarith : 0 ≤ y))
    (pmass_nn u h X t y (width L))
  apply le_of_mul_le_mul_left _ hφ
  linarith

lemma boxes (u : ℝ) {q : G} {χ : Fn} (h : Twist q χ 0) (t X : ℝ) {d v : ℝ}
    (hd : 0 < d) (hv : 1 ≤ v) (s : Finset ℕ) :
    (∑ k ∈ s, pmass u X χ t (v*(k*d)) d) ≤ 4 * B2.twistLoss X (F u) 0 χ 0 t := by
  let W (k : ℕ) := shell X (v*(k*d)) d
  have one {i j : ℕ} (hij : i < j) : Disjoint (W i) (W j) := by
    refine disjoint_left.mpr ?_
    intro z hzi hzj
    have hi := (mem_filter.mp hzi).2.2
    have hj := (mem_filter.mp hzj).2.1
    have hu : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hd.le)
      (by linarith : 0 ≤ v)
    linarith [mul_le_mul_of_nonneg_right hv hd.le]
  have hdis : (↑s : Set ℕ).PairwiseDisjoint W := by
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with he|he
    · exact one he
    · exact (one he).symm
  rw [← full u]
  change (∑ k ∈ s, ∑ p ∈ W k, pcost u χ t p) ≤ _
  rw [← sum_biUnion hdis]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => cost_nn u h t z)
  intro z hz
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hz
  exact (mem_filter.mp hk).1

theorem low :
    ∀ᶠ X : ℝ in atTop, ∀ (q : G) (χ : Fn) (t u : ℝ), 1/log X ≤ gap u →
      Twist q χ 0 → N q ≤ log X → |t| ≤ log X ^ 10 →
      gap u / 15360 * log (log X) ≤ B2.twistLoss X (F u) 0 χ 0 t := by
  filter_upwards [Real.tendsto_log_atTop.eventually node,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4096),
    eventually_gt_atTop 0] with X hw hL hX
  intro q χ t u hu h hp ht
  let d := width (log X)
  have hd : 0 < d := width_pos (by linarith)
  obtain ⟨a,b,ha,hb,hlog,hr⟩ := log_range hL hd (width_le (by linarith))
  have hl : (∑ k ∈ Ico a b, gap u/k) ≤
      480 * (∑ k ∈ Ico a b, (pmass u X χ t (1*(k*d)) d + pmass u X χ t (2*(k*d)) d)) := by
    rw [mul_sum]
    refine sum_le_sum ?_
    intro k hk
    obtain ⟨h1,h2⟩ := hr k hk
    have hx' : exp (2*(k*d)+d) ≤ X := (exp_le_exp.mpr h2).trans_eq (exp_log hX)
    have h3 := hw q χ t u hu h hp ht (k*d) X h1 hx'
    have hk' : (0:ℝ) < k := by exact_mod_cast ha.trans_le (mem_Ico.mp hk).1
    rw [one_mul,div_le_iff₀ hk']
    apply le_of_mul_le_mul_right _ hd
    exact h3.trans_eq (by unfold d; ring)
  rw [sum_add_distrib] at hl
  have hA := boxes u h t X hd (le_refl (1:ℝ)) (Ico a b)
  have hB := boxes u h t X hd (by norm_num : (1:ℝ) ≤ 2) (Ico a b)
  have hh := mul_le_mul_of_nonneg_left (hlog.trans (harmonic ha hb))
    (show 0 ≤ gap u by unfold gap; positivity)
  simp only [mul_sum, ← mul_div_assoc, mul_one] at hh
  linarith only [hl,hh,hA,hB]

end Repel
end Dv05Aux
