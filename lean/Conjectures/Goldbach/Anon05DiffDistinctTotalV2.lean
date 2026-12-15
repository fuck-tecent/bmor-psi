import Mathlib
import Conjectures.Goldbach.Anon05Sign
import Conjectures.Goldbach.Ogp05DiskAll
import Conjectures.Goldbach.Ogp04ShortDifference
/- Adapted from Anon05Diff, yumehanab1 (3c691602c). -/

namespace Conjectures.Goldbach.Anon05Diff_aux
open Finset Filter Topology Real GaussianChen GaussDisk As05
open scoped Classical ComplexConjugate
noncomputable section
/- The radial shell comparison below extends the argument of
Conjectures.Goldbach.Anon05Sign.AsALow (littlett0704, 35ae777ec)
from the sign to any point of the unit circle. Its cost is quadratic
in the chord length. -/
def gap (e : ℂ) : ℝ := ‖1-e‖^2 / 100
lemma gap_nn (e : ℂ) : 0 ≤ gap e := by unfold gap; positivity
lemma gap_small {e : ℂ} (he : ‖e‖ = 1) : gap e ≤ 1 := by
  have h := norm_sub_le (1:ℂ) e
  rw [norm_one,he] at h
  unfold gap
  nlinarith [norm_nonneg (1-e)]

lemma chord_sq {v : ℂ} (h : ‖v‖ = 1) :
    ‖1-v‖^2 = 2 * (1-v.re) := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,Complex.normSq_eq_norm_sq,
    h,one_mul,Complex.conj_re]
  ring

lemma pair_chord {e u : ℂ} (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    gap e/2 ≤ 1 - (e*u).re - gap e/8 + (1 - (e*u^2).re - gap e/8) := by
  have h : ‖1-e‖ ≤ ‖1-e*u^2‖ + 2*‖1-e*u‖ := by
    calc
      _ = ‖e*u^2 - (e*u)^2‖ := by
        rw [show e*u^2-(e*u)^2 = (1-e)*(e*u^2) by ring,norm_mul,norm_mul,norm_pow,hu,he]
        ring
      _ ≤ ‖e*u^2-1‖ + ‖1-(e*u)^2‖ := norm_sub_le_norm_sub_add_norm_sub _ 1 _
      _ ≤ _ := by
        rw [norm_sub_rev,show 1-(e*u)^2 = (1+e*u)*(1-e*u) by ring,norm_mul]
        have hv := norm_add_le (1:ℂ) (e*u)
        rw [norm_one,norm_mul,he,hu] at hv
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have h1 := chord_sq (show ‖e*u‖ = 1 by simp [he,hu])
  have h2 := chord_sq (show ‖e*u^2‖ = 1 by simp [he,hu])
  unfold gap
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,h1,h2,sq_nonneg (‖1-e*u^2‖-2*‖1-e*u‖),
    sq_nonneg ‖1-e*u^2‖,sq_nonneg ‖1-e*u‖]

namespace Shell
open As05.Radial
def val (e : ℂ) (χ : Fn) (t y : ℝ) (z : G) : ℝ :=
  1 - (star (χ z) * (e * ph t y)).re
def costE (e : ℂ) (χ : Fn) (t : ℝ) (z : G) := val e χ t (log (N z)) z / N z

lemma nnE {e : ℂ} (he : ‖e‖ = 1) {q : G} {χ : Fn} (h : Twist q χ 0)
    (t : ℝ) (z : G) : 0 ≤ costE e χ t z := by
  apply div_nonneg _ (N_nn _)
  apply sub_nonneg.mpr
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_star,norm_mul,ph_norm,he,one_mul,mul_one]
  exact h.bound z

lemma pair_gap {e : ℂ} (he : ‖e‖ = 1)
    {q : G} [Fintype (GMod q)] [Fintype (GMod q)ˣ] {χ : Fn}
    (h : Twist q χ 0) (t y : ℝ) :
    (gPhi q : ℝ) * (gap e / 2) ≤
      (∑ a : (GMod q)ˣ, (val e χ t y (reprU a) - gap e/8)) +
      (∑ a : (GMod q)ˣ, (val e χ t (2*y) (reprU a) - gap e/8)) := by
  have hφ : (0:ℝ) ≤ gPhi q := by positivity
  have hsum (x : ℝ) : (∑ a : (GMod q)ˣ, (val e χ t x (reprU a) - gap e/8)) =
      (gPhi q : ℝ) * (1-gap e/8) - ((∑ a : (GMod q)ˣ, star (χ (reprU a))) * (e*ph t x)).re := by
    unfold val
    rw [sum_sub_distrib, sum_sub_distrib, ← Complex.re_sum, ← sum_mul, sum_const, sum_const,
      card_univ, card_gMod_units h.nz, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [hsum,hsum,ph_double]
  rcases class_sum h with h0|h0
  · rw [h0, zero_mul, zero_mul, Complex.zero_re]
    nlinarith [gap_small he]
  rw [h0]
  rw [show ∀ x : ℂ, ((gPhi q:ℂ)*x).re = (gPhi q:ℝ)*x.re from fun x => by simp,
      show ∀ x : ℂ, ((gPhi q:ℂ)*x).re = (gPhi q:ℝ)*x.re from fun x => by simp]
  linarith [mul_le_mul_of_nonneg_left (pair_chord he (ph_norm t y)) hφ]

lemma ph_diff {e : ℂ} {d t y v : ℝ} (he : ‖e‖ = 1) (ht : |t| * d ≤ gap e/16)
    (hv : y ≤ v) (hv' : v ≤ y+d) : ‖ph t y - ph t v‖ ≤ gap e/8 := by
  have h : ‖-Complex.I * (↑(t*(v-y)) : ℂ)‖ ≤ gap e/16 := by
    rw [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr hv)]
    exact (mul_le_mul_of_nonneg_left (by linarith : v-y ≤ d) (abs_nonneg t)).trans ht
  have h' : ph t v = ph t y * ph t (v-y) := by
    rw [ph,ph,ph,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [norm_sub_rev,h',← mul_sub_one,norm_mul,ph_norm,one_mul]
  exact (Complex.norm_exp_sub_one_le (h.trans (by linarith [gap_small he]))).trans (by linarith)

lemma totalE {e : ℂ} {f : Fn} (hf : ∀ p : G, Prime p → f p = e)
    (χ : Fn) (t X : ℝ) :
    (∑ z ∈ (disk X).filter Prime, costE e χ t z) = 4 * B2.twistLoss X f 0 χ 0 t := by
  let F : G → ℝ := fun z =>
    (1 - (f z * star (χ z) * Complex.exp
      (-Complex.I * (((0 : ℝ) + (0:ℤ)) * Complex.arg (ι z) + t * Real.log (N z)))).re)/N z
  change _ = 4 * ((∑' z : G, if Prime z ∧ N z ≤ X then F z else 0) / 4)
  rw [tsum_eq_sum (s := (disk X).filter Prime), mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  · refine sum_congr rfl ?_
    intro z hz
    obtain ⟨hd,hz⟩ := mem_filter.mp hz
    rw [ite_eq_left ⟨hz,mem_disk.mp hd⟩]
    simp [F,costE,val,ph,hf z hz]
    ring
  · intro z hz
    exact ite_eq_right fun h => hz (mem_filter.mpr ⟨mem_disk.mpr h.2,h.1⟩)

variable {e : ℂ} {q : G} {χ : Fn} {t X y d : ℝ}

lemma value_costE (he : ‖e‖ = 1) (h : Twist q χ 0) (ht : |t| * d ≤ gap e/16) (hd : d ≤ 1) (hy : 1 ≤ y)
    {a z : G} (ha : gModMk q z = gModMk q a) (hz : z ∈ shell X y d) :
    (val e χ t y a - gap e/8) * log (N z) ≤ (6*y*exp y) * costE e χ t z := by
  obtain ⟨hz', hv, hv'⟩ := mem_filter.mp hz
  have h0 := N_pos (mem_filter.mp hz').2.ne_zero
  have hχ := h.periodic _ _ (gModMk_eq_iff.mp ha)
  have hdiff : (star (χ z) * (e*ph t (log (N z))) - star (χ z) * (e*ph t y)).re ≤ gap e/8 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [← mul_sub,← mul_sub,norm_mul,norm_star,norm_mul,he,one_mul,norm_sub_rev]
    simpa using mul_le_mul (h.bound z) (ph_diff he ht hv.le hv') (norm_nonneg _) zero_le_one
  have ve : val e χ t y a - gap e/8 ≤ val e χ t (log (N z)) z := by
    rw [val, val, ← hχ]
    rw [Complex.sub_re] at hdiff
    linarith
  have hv0 : 0 ≤ val e χ t (log (N z)) z := by
    have hc := nnE he h t z
    rw [costE,le_div_iff₀ h0, zero_mul] at hc
    exact hc
  have hn : N z ≤ exp y * 3 := by
    refine ((log_le_iff_le_exp h0).mp hv').trans ?_
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr hd).trans exp_one_lt_three.le) (exp_pos y).le
  rw [costE, ← mul_div_assoc, le_div_iff₀ h0]
  calc
    _ ≤ val e χ t (log (N z)) z * (2*y) * (exp y * 3) :=
      mul_le_mul (mul_le_mul ve (by linarith) (by linarith) hv0) hn h0.le
        (mul_nonneg hv0 (by linarith))
    _ = _ := by ring

lemma class_costE (he : ‖e‖ = 1) (h : Twist q χ 0) (ht : |t| * d ≤ gap e/16) (hd : d ≤ 1) (hy : 1 ≤ y)
    (hd' : 0 ≤ d) (a : G) (hw : d * exp y ≤ (gPhi q : ℝ) *
          (∑ p ∈ (shell X y d).filter (fun z => gModMk q z = gModMk q a), log (N p))) :
    d * (val e χ t y a - gap e/8) ≤ (gPhi q : ℝ) * (6*y) *
      ∑ p ∈ (shell X y d).filter (fun z => gModMk q z = gModMk q a), costE e χ t p := by
  have hp : (0:ℝ) ≤ gPhi q := by positivity
  let U := (shell X y d).filter (fun z => gModMk q z = gModMk q a)
  by_cases hneg : val e χ t y a - gap e/8 ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hd' hneg).trans
      (mul_nonneg (mul_nonneg hp (by linarith)) (sum_nonneg fun z _ => nnE he h t z))
  have hsum := sum_le_sum (s:=U) (fun p hp =>
    value_costE he h ht hd hy (mem_filter.mp hp).2 (mem_filter.mp hp).1)
  rw [← mul_sum,← mul_sum] at hsum
  apply le_of_mul_le_mul_right _ (exp_pos y)
  calc
    _ = (val e χ t y a - gap e/8) * (d * exp y) := by ring
    _ ≤ (val e χ t y a - gap e/8) * ((gPhi q : ℝ) * (∑ p ∈ U, log (N p))) :=
      mul_le_mul_of_nonneg_left hw (le_of_not_ge hneg)
    _ = (gPhi q : ℝ) * ((val e χ t y a - gap e/8) * (∑ p ∈ U, log (N p))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsum hp).trans_eq (by unfold U; ring)

def massE (e : ℂ) (X : ℝ) (χ : Fn) (t y d : ℝ) : ℝ :=
  ∑ p ∈ shell X y d, costE e χ t p

lemma units_costE (he : ‖e‖ = 1) [Fintype (GMod q)ˣ] (h : Twist q χ 0) (X t y d : ℝ) :
    (∑ a : (GMod q)ˣ,
      ∑ p ∈ (shell X y d).filter (fun z => gModMk q z = gModMk q (reprU a)), costE e χ t p) ≤
        massE e X χ t y d := by
  simp only [sum_filter, massE]
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  by_cases hneg : ∃ a : (GMod q)ˣ, gModMk q z = gModMk q (reprU a)
  · obtain ⟨a,ha⟩ := hneg
    rw [sum_eq_single_of_mem a (mem_univ _), ite_eq_left ha]
    intro b _ hb
    refine ite_eq_right ?_
    intro he
    rw [ha,reprU_eq,reprU_eq] at he
    exact hb (Units.ext he.symm)
  · simpa [not_exists.mp hneg] using nnE he h t z

lemma mass_nnE (he : ‖e‖ = 1) (h : Twist q χ 0) (X t y d : ℝ) : 0 ≤ massE e X χ t y d :=
  sum_nonneg fun z _ => nnE he h t z


lemma width_gap {L : ℝ} (hl : 16 ≤ L) (ht : |t| ≤ L ^ 10)
    (hg : 1/L ≤ gap e) : |t| * width L ≤ gap e / 16 := by
  have h : 0 < L := by linarith
  refine le_trans ?_ (div_le_div_of_nonneg_right hg (by norm_num))
  rw [width, ← div_eq_mul_inv]
  apply (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ L^12)).trans
  field_simp
  linarith

theorem local_gap :
    ∀ᶠ L : ℝ in atTop, ∀ (e : ℂ), ‖e‖ = 1 → 1/L ≤ gap e → ∀ (q : G) (χ : Fn) (t : ℝ), Twist q χ 0 →
      N q ≤ L → |t| ≤ L ^ 10 →
      ∀ y X : ℝ, √L ≤ y → exp (2*y+width L) ≤ X →
      gap e * width L ≤ 24*y * (massE e X χ t y (width L) + massE e X χ t (2*y) (width L)) := by
  filter_upwards [shell_weight, eventually_ge_atTop 16] with L hL hl
  intro e he hg q χ t h hp ht y X hy hx
  have hL' : 1 ≤ L := by linarith
  have hy' : 1 ≤ y := (show 1 ≤ √L by simpa using sqrt_le_sqrt hL').trans hy
  have hd := width_pos (by linarith : 0 < L)
  let _ := fintypeGMod h.nz
  have h1 (v : ℝ) (hv : y ≤ v) (hv' : v ≤ 2*y) :
      width L * (∑ a : (GMod q)ˣ, (val e χ t v (reprU a) - gap e/8)) ≤
       (gPhi q : ℝ) * (6*v) * massE e X χ t v (width L) := by
    rw [mul_sum]
    have hx' : exp (v + width L) ≤ X :=
      (exp_le_exp.mpr (by linarith : v + width L ≤ 2*y + width L)).trans hx
    refine (sum_le_sum fun a _ => class_costE he h (width_gap hl ht hg) (width_le hL')
      (hy'.trans hv) hd.le (reprU a)
        (hL q _ h.nz hp (reprU_cop a) v X (hy.trans hv) hx')).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (units_costE he h X t v (width L))
      (mul_nonneg (by positivity) (by linarith))
  have h2 := mul_le_mul_of_nonneg_left (pair_gap he h t y) hd.le
  rw [mul_add] at h2
  have h3 := h2.trans (add_le_add (h1 y le_rfl (by linarith)) (h1 (2*y) (by linarith) le_rfl))
  have hφ : (0:ℝ) < gPhi q := by exact_mod_cast gPhi_pos h.nz
  have hn := mul_nonneg (mul_nonneg hφ.le (by linarith : 0 ≤ y))
    (mass_nnE he h X t y (width L))
  apply le_of_mul_le_mul_left _ hφ
  linarith

lemma piecesE {e : ℂ} (he : ‖e‖ = 1) {f : Fn} (hf : ∀ p, Prime p → f p = e) {q : G} {χ : Fn} (h : Twist q χ 0) (t X : ℝ) {d v : ℝ}
    (hd : 0 < d) (hv : 1 ≤ v) (s : Finset ℕ) :
    (∑ k ∈ s, massE e X χ t (v*(k*d)) d) ≤ 4 * B2.twistLoss X f 0 χ 0 t := by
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
  rw [← totalE hf]
  change (∑ k ∈ s, ∑ p ∈ W k, costE e χ t p) ≤ _
  rw [← sum_biUnion hdis]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => nnE he h t z)
  intro z hz
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hz
  exact (mem_filter.mp hk).1


theorem low :
    ∀ᶠ X : ℝ in atTop, ∀ (e : ℂ), ‖e‖ = 1 → 1/log X ≤ gap e →
    ∀ (f : Fn), (∀ p, Prime p → f p = e) →
    ∀ (q : G) (χ : Fn) (t : ℝ),
      Twist q χ 0 → N q ≤ log X → |t| ≤ log X ^ 10 →
      gap e * log (log X) / 768 ≤ B2.twistLoss X f 0 χ 0 t := by
  filter_upwards [Real.tendsto_log_atTop.eventually local_gap,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4096),
    eventually_gt_atTop 0] with X hw hL hX
  intro e he hg f hf q χ t h hp ht
  let d := width (log X)
  have hd : 0 < d := width_pos (by linarith)
  obtain ⟨a,b,ha,hb,hlog,hr⟩ := log_range hL hd (width_le (by linarith))
  have hl : gap e * (∑ k ∈ Ico a b, (1:ℝ)/k) ≤
      24 * (∑ k ∈ Ico a b, (massE e X χ t (1*(k*d)) d + massE e X χ t (2*(k*d)) d)) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum ?_
    intro k hk
    obtain ⟨h1,h2⟩ := hr k hk
    have hx' : exp (2*(k*d)+d) ≤ X := (exp_le_exp.mpr h2).trans_eq (exp_log hX)
    have h3 := hw e he hg q χ t h hp ht (k*d) X h1 hx'
    have hk' : (0:ℝ) < k := by exact_mod_cast ha.trans_le (mem_Ico.mp hk).1
    rw [one_mul,← mul_div_assoc,div_le_iff₀ hk']
    apply le_of_mul_le_mul_right _ hd
    rw [mul_one]
    exact h3.trans_eq (by unfold d; ring)
  rw [sum_add_distrib] at hl
  have hA := piecesE he hf h t X hd (le_refl (1:ℝ)) (Ico a b)
  have hB := piecesE he hf h t X hd (by norm_num : (1:ℝ) ≤ 2) (Ico a b)
  linarith [mul_le_mul_of_nonneg_left (hlog.trans (harmonic ha hb)) (gap_nn e)]

end Shell

/- Taking a bounded positive power moves any prescribed phase close
to one. The power is applied to the entire twist. -/
def cap : ℕ := 100000000000000
lemma cap_pos : 0 < cap := by norm_num [cap]

lemma near_pow {e : ℂ} (he : ‖e‖ = 1) :
    ∃ k : ℕ, 0 < k ∧ k ≤ cap ∧ ‖1-e^k‖ ≤ 1/10^12 := by
  let x := e.arg / (2*π)
  obtain ⟨k,hk,hc,hr⟩ := Real.exists_nat_abs_mul_sub_round_le x cap_pos
  let a := round ((k:ℝ)*x)
  let u : ℝ := (k:ℝ)*e.arg - a*(2*π)
  have heq : u = ((k:ℝ)*x - a)*(2*π) := by
    unfold u x
    field_simp
  have hu : |u| ≤ 1/(2*10^12) := by
    rw [heq,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    refine (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 2*π)).trans ?_
    norm_num [cap]
    linarith [Real.pi_lt_four]
  have hx : ‖(u:ℂ)*Complex.I‖ ≤ 1/(2*10^12) := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hu
  have hex : Complex.exp ((e.arg:ℂ)*Complex.I) = e := by
    simpa [he] using Complex.norm_mul_exp_arg_mul_I e
  have hv : Complex.exp ((u:ℂ)*Complex.I) = e^k := by
    rw [show (u:ℂ)*Complex.I = (k:ℂ)*((e.arg:ℂ)*Complex.I) -
      (a:ℂ)*(2*(π:ℂ)*Complex.I) by unfold u; push_cast; ring]
    rw [Complex.exp_sub,Complex.exp_nat_mul,hex,Complex.exp_int_mul_two_pi_mul_I,div_one]
  refine ⟨k,hk,hc,?_⟩
  rw [norm_sub_rev,← hv]
  refine (Complex.norm_exp_sub_one_le (hx.trans (by norm_num))).trans ?_
  linarith

lemma pow_lip {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (k : ℕ) :
    ‖x^k - y^k‖ ≤ (k:ℝ)*‖x-y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,show x^k*x-y^k*y = (x^k-y^k)*x + y^k*(x-y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy))

lemma powered_cost {e v : ℂ} (he : ‖e‖ = 1) (hv : ‖v‖ ≤ 1) {k : ℕ}
    (hk : k ≤ cap) (hp : ‖1-e^k‖ ≤ 1/10^12) :
    1-(v^k).re ≤ 2/10^12 + 10^41 * (1-(e*conj v).re) := by
  have h2 : ‖e-v‖^2 ≤ 2*(1-(e*conj v).re) := by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,he]
    nlinarith [norm_nonneg v]
  have h3 := (norm_sub_le_norm_sub_add_norm_sub 1 (e^k) (v^k)).trans
    (add_le_add hp (pow_lip he.le hv k))
  have h4 := Complex.re_le_norm (1-v^k)
  rw [Complex.sub_re,Complex.one_re] at h4
  have hc : (k:ℝ) ≤ 10^14 := by unfold cap at hk; exact_mod_cast hk
  have h5 := mul_le_mul_of_nonneg_right hc (norm_nonneg (e-v))
  linarith only [h3,h4,h5,h2,sq_nonneg ‖e-v‖,sq_nonneg (10^26*‖e-v‖-1)]

lemma twist_const {f : Fn} {e : ℂ} (hf : ∀ p, Prime p → f p = e)
    (χ : Fn) (m : ℤ) (t X : ℝ) (hx : 0 ≤ X) :
    B2.twistLoss X f 0 χ m t =
    (∑ p ∈ gPrimeBall ⌊X⌋₊, (1 - (e*conj (wave χ m t p)).re) / N p) / 4 := by
  have hi (p : G) : p ∈ gPrimeBall ⌊X⌋₊ ↔ Prime p ∧ B2.N p ≤ X := by
    change p ∈ gPrimeBall ⌊X⌋₊ ↔ Prime p ∧ N p ≤ X
    rw [mem_gPrimeBall, N_nat, Nat.le_floor_iff hx]
  unfold B2.twistLoss
  rw [tsum_eq_sum (s := gPrimeBall ⌊X⌋₊) (fun p h => ite_eq_right (mt (hi p).mpr h))]
  congr 1
  apply sum_congr rfl
  intro p hp
  have h := (hi p).mp hp
  rw [ite_eq_left h,hf p h.1,wave,ite_eq_right h.1.ne_zero,rot_eq]
  have ht : -Complex.I * (((↑((0:ℕ):ℝ) : ℂ) + ↑m) * ↑(Complex.arg (ι p)) +
      (t:ℂ) * ↑(log (B2.N p))) =
      star (Complex.I * (↑((m:ℝ)*(ι p).arg + 2*t*log ‖ι p‖) : ℂ)) := by
    rw [show B2.N p = ‖ι p‖^2 from N_sq p, Real.log_pow]
    simp
    ring
  rw [ht,Complex.star_def,Complex.exp_conj,map_mul,← mul_assoc]
  rfl

lemma power_twist {q : G} {χ : Fn} {m : ℤ} (h : Twist q χ m) {k : ℕ} (hk : 0 < k) :
    Twist q (fun z => χ z ^ k) ((k:ℤ)*m) := by
  refine ⟨h.nz,fun a b hab => by rw [h.periodic _ _ hab],fun a b => by rw [h.mul,mul_pow],
    fun a ha => by rw [h.vanishes a ha,zero_pow hk.ne'],fun u hu => ?_⟩
  rw [mul_comm (k:ℤ),zpow_mul,zpow_natCast,← mul_pow,h.units u hu,one_pow]

lemma wave_pow (χ : Fn) (m : ℤ) (t : ℝ) (z : G) (k : ℕ) (hk : 0 < k) :
    wave (fun a => χ a ^ k) ((k:ℤ)*m) ((k:ℝ)*t) z = wave χ m t z ^ k := by
  by_cases hz : z = 0
  · simp [hz,zero_pow hk.ne']
  rw [wave,wave,ite_eq_right hz,ite_eq_right hz,mul_pow,rot_eq,rot_eq,← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

lemma log_nat_top : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma ll_nat_top : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_nat_top

lemma log_succ_upper {X : ℕ} (h : 2 ≤ X) : Real.log ((X:ℝ)+1) ≤ 2 * Real.log X := by
  have hx : 2 ≤ (X:ℝ) := by exact_mod_cast h
  have ht := Real.log_le_log (by positivity : 0 < (X:ℝ) + 1)
    (by nlinarith : (X:ℝ) + 1 ≤ (X:ℝ)^2)
  simpa [Real.log_pow] using ht

lemma mertens_upper : ∀ᶠ X : ℕ in atTop,
    ∑ p ∈ gPrimaryPrimes X, (1:ℝ)/gnorm p ≤ 2 * Real.log (Real.log X) := by
  obtain ⟨C,_,hC⟩ := gMertens_sum_inv_error
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 2,
    ll_nat_top.eventually (eventually_ge_atTop (Real.log 2 - Real.log (Real.log 2) + C/Real.log 2))]
    with X hX h
  have hs : gPrimeAnnulus 2 (X+1) = gPrimaryPrimes X := by
    unfold gPrimeAnnulus
    rw [Nat.add_sub_cancel]
    exact filter_true_of_mem (fun p hp => gnorm_prime_ge_two (mem_gPrimaryPrimes.mp hp).1.2)
  have hb := (abs_le.mp (hC 2 (X+1) le_rfl (by omega))).2
  rw [hs] at hb
  push_cast at hb
  have hh : 2 ≤ (X:ℝ) := by exact_mod_cast hX
  have ht := Real.log_pos (by linarith : 1 < (X:ℝ)+1)
  have hm := Real.log_le_log ht (log_succ_upper hX)
  rw [Real.log_mul (by norm_num) (Real.log_pos (by linarith : 1 < (X:ℝ))).ne'] at hm
  rw [Real.log_div ht.ne' hl.ne'] at hb
  change Real.log 2 - Real.log (Real.log 2) + C/Real.log 2 ≤ Real.log (Real.log X) at h
  linarith

lemma small_power {q : G} {χ : Fn} {m : ℤ} {t : ℝ} (h : Twist q χ m)
    {f : Fn} {e : ℂ} (he : ‖e‖ = 1) (hf : ∀ p, Prime p → f p = e)
    {k : ℕ} (hk : 0 < k) (hc : k ≤ cap) (hp : ‖1-e^k‖ ≤ 1/10^12)
    {X : ℕ} (hu : 0 ≤ log (log X))
    (hM : (∑ p ∈ gPrimaryPrimes X, (1:ℝ)/gnorm p) ≤ 2 * log (log X))
    (hh : B2.twistLoss X f 0 χ m t ≤ 1/10^55 * log (log X)) :
    (∑ p ∈ gPrimaryPrimes ⌊(X:ℝ)⌋₊,
      (1 - (wave (fun a => χ a ^ k) ((k:ℤ)*m) ((k:ℝ)*t) p).re)/N p) ≤
      (0.001/100:ℝ)^2 * log (log X) := by
  rw [twist_const hf _ _ _ _ (by positivity),Nat.floor_natCast] at hh
  rw [Nat.floor_natCast]
  let cost (p : G) := (1 - (e * conj (wave χ m t p)).re)/N p
  have hs : gPrimaryPrimes X ⊆ gPrimeBall X := by
    intro p hp
    obtain ⟨hp, hl⟩ := mem_gPrimaryPrimes.mp hp
    exact mem_gPrimeBall.mpr ⟨hp.2,hl⟩
  have hc' (p : G) : 0 ≤ cost p := by
    apply div_nonneg _ (N_nn _)
    apply sub_nonneg.mpr
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,he,one_mul,Complex.norm_conj]
    exact wave_bound h t _
  have hsb := sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => hc' p)
  have h1 (p : G) : (1 - (wave (fun a => χ a ^ k) ((k:ℤ)*m) ((k:ℝ)*t) p).re)/N p ≤
      2/10^12 * (1/(gnorm p:ℝ)) + 10^41 * cost p := by
    rw [wave_pow χ m t p k hk]
    refine (div_le_div_of_nonneg_right (powered_cost he (wave_bound h t p) hc hp) (N_nn p)).trans ?_
    unfold cost
    rw [N_nat]
    exact le_of_eq (by ring)
  refine (sum_le_sum (fun p _ => h1 p)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  dsimp only [cost] at *
  linarith only [hh,hsb,hM,hu]

def maxT (X : ℝ) := X/(cap:ℝ)
lemma cap_cast : (0:ℝ) < cap := by exact_mod_cast cap_pos
lemma scaled_le {X : ℝ} (hx : 0 ≤ X) {k : ℕ} (h : k ≤ cap) {t : ℝ} (ht : t ≤ maxT X) :
    (k:ℝ) * t ≤ X := by
  refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg k)).trans ?_
  have hb : (k:ℝ) ≤ cap := by exact_mod_cast h
  rw [maxT,← mul_div_assoc,div_le_iff₀ cap_cast,mul_comm X]
  exact mul_le_mul_of_nonneg_right hb hx

lemma norm_scaled {X : ℝ} (hx : 0 ≤ X) {k : ℕ} (h : k ≤ cap)
    {m : ℤ} {t : ℝ} (hm : (|m|:ℝ) ≤ maxT X) (ht : |t| ≤ maxT X) :
    ‖freq ((k:ℤ)*m) ((k:ℝ)*t)‖ ≤ 6*X := by
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_intCast,Complex.norm_natCast,
    Complex.norm_I,mul_one,Int.cast_mul,Int.cast_natCast,Complex.norm_ofNat,
    abs_of_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
  linarith [scaled_le hx h hm,scaled_le hx h ht]

lemma powered_shift {q : G} {χ : Fn} {m : ℤ} {t X Y : ℝ}
    (h : Twist q χ m) (hq : N q ≤ log X) (hm : (|m|:ℝ) ≤ maxT X) (ht : |t| ≤ maxT X)
    (ht' : ¬ (m = 0 ∧ |t| ≤ log X ^ 10))
    (hx : 6 ≤ X) (hl : 1 ≤ log X) (he : 2 ≤ log X ^ (0.003995:ℝ))
    (hy : exp (log X ^ (1-0.001:ℝ)) ≤ Y) (hy' : Y ≤ X)
    (hM : AsMiddleAt Y) (hH : AsHighAt Y)
    {k : ℕ} (hk : 0 < k) (hc : k ≤ cap) :
    ‖∑ z ∈ (disk Y).erase 0, wave (fun a => χ a ^ k) ((k:ℤ)*m) ((k:ℝ)*t) z‖ <
      Y / log X ^ 2 := by
  obtain ⟨ha,hb,hc',hd⟩ := range_comp hx hl he hy hy'
  refine lt_of_lt_of_le ?_ hd
  rcases le_total ‖freq ((k:ℤ)*m) ((k:ℝ)*t)‖ (Y^(1/4:ℝ)) with hm'|hm'
  · refine hM q _ _ _ (power_twist h hk) (hq.trans ha) hm' ?_
    by_cases h0 : m = 0
    · right
      have hh : log X^10 < |t| := lt_of_not_ge (fun hle => ht' ⟨h0,hle⟩)
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
      exact (hc'.trans hh.le).trans (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hk))
    exact Or.inl (mul_ne_zero (by exact_mod_cast hk.ne') h0)
  exact hH q _ _ _ (power_twist h hk) (hq.trans ha) hm'
    ((norm_scaled (by linarith) hc hm ht).trans hb)

def delta : ℝ := 1/10^55

theorem separate : ∀ᶠ X : ℕ in atTop, ∀ e : ℂ, ‖e‖ = 1 → 1/log X ≤ gap e →
    ∀ f : Fn, (∀ p : G, Prime p → f p = e) →
    delta * gap e * log (log X) ≤ D X (log X) (maxT X) (maxT X) f 0 := by
  have mids : ∀ᶠ Y : ℝ in atTop, AsMiddleAt Y := As05.medium
  have highs : ∀ᶠ Y : ℝ in atTop, AsHighAt Y := As05.high
  obtain ⟨T,hT⟩ := eventually_atTop.mp (mids.and highs)
  have hh := asLarge (by norm_num : (0:ℝ) < 0.001) (by norm_num)
  have hte := tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1-0.001)).comp log_nat_top)
  have he := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.003995)).comp log_nat_top
  filter_upwards [tendsto_natCast_atTop_atTop.eventually Shell.low,
    tendsto_natCast_atTop_atTop.eventually hh,hte.eventually (eventually_ge_atTop T),
    he.eventually (eventually_ge_atTop 2),tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (6:ℝ)),
    log_nat_top.eventually (eventually_ge_atTop 1),mertens_upper] with X hlo hh' hT' he' hx hl hM
  intro e he hg f hf
  have hx0 : 0 ≤ maxT X := by unfold maxT; positivity
  have hlog := Real.log_nonneg hl
  apply le_csInf
  · refine ⟨_,1,(fun _ => 1),0,0,by simp,by simpa using hl,by simpa using hx0,by simpa using hx0,
      fun _ _ _ => rfl,fun _ _ => by simp,fun z hz => ?_,fun u _ => by simp,rfl⟩
    exact (hz isCoprime_one_right).elim
  rintro _ ⟨q,χ,m,t,hq₁,hq₂,hm,ht,hper,hmul,hvan,hunit,rfl⟩
  have htq : Twist q χ m := ⟨fun h => by norm_num [h] at hq₁,hper,hmul,hvan,hunit⟩
  by_cases hs : m = 0 ∧ |t| ≤ log X ^ 10
  · obtain ⟨rfl,hsmall⟩ := hs
    refine le_trans ?_ (hlo e he hg f hf q χ t htq hq₂ hsmall)
    unfold delta
    linarith only [mul_nonneg (gap_nn e) hlog]
  obtain ⟨k,hk,hc,hp⟩ := near_pow he
  by_contra! hbad
  have hsmall : B2.twistLoss X f 0 χ m t ≤ 1/10^55 * log (log X) :=
    hbad.le.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num [delta]) (gap_small he)) hlog)
  have hcost := small_power htq he hf hk hc hp hlog hM hsmall
  have htw := power_twist htq hk
  obtain ⟨Y,hy,hy',hY⟩ := hh' _ (wave_bound htw ((k:ℝ)*t)) (wave_mul htw ((k:ℝ)*t))
    (fun _ hu => wave_units htw ((k:ℝ)*t) hu) hcost
  obtain ⟨hm',hh''⟩ := hT Y (le_trans hT' hy)
  exact hY.not_gt (powered_shift htq hq₂ hm ht hs hx hl he' hy hy' hm' hh'' hk hc)

open OgpSd (phase phase_zero phase_add phase_neg_t)

def sample (X : ℕ) := (disk X).filter (fun z => z ≠ 0 ∧ z+1 ≠ 0)

lemma sample_mem {X : ℕ} {z : G} : z ∈ sample X ↔ N z ≤ X ∧ z ≠ 0 ∧ z+1 ≠ 0 := by
  rw [sample,mem_filter,mem_disk]

lemma sample_card (X : ℕ) (P : G → Prop) [DecidablePred P] :
    ((S X).filter fun w => P (Z w)).card = ((sample X).filter P).card := by
  refine card_bij (fun w _ => Z w) (fun w h => ?_) (fun _ _ _ _ e => Z_inj e) ?_
  · simpa only [mem_filter,in_S,sample] using h
  intro z hz
  refine ⟨(z.re,z.im),?_,rfl⟩
  rw [mem_filter,in_S]
  exact ⟨mem_filter.mp (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩

lemma sample_eq (X : ℕ) : (S X).card = (sample X).card := by
  simpa using sample_card X (fun _ => True)
lemma sample_lo {X : ℕ} (hx : 10000 ≤ X) : (X:ℝ) ≤ (sample X).card := by
  rw [← sample_eq]
  exact S_lower hx

def Ω (z : G) : ℤ := (UniqueFactorizationMonoid.factors z).card
def coef (t : ℝ) : Fn := fun z => if z = 0 then 0 else phase (Ω z) t
lemma unit_ph (k : ℤ) (t : ℝ) : ‖phase k t‖ = 1 := by simp [phase,Complex.norm_exp]
lemma coef_B (t : ℝ) : B (coef t) := by
  refine ⟨by simp [coef],fun z => ?_,?_⟩
  · unfold coef
    split <;> simp [unit_ph]
  intro x y hx hy _
  simp only [coef,hx,hy,mul_ne_zero hx hy,↓reduceIte,Ω,
    Multiset.card_eq_card_of_rel (UniqueFactorizationMonoid.factors_mul hx hy),
    Multiset.card_add,Nat.cast_add,phase_add]
lemma coef_U (t : ℝ) : U (coef t) 0 := by
  right
  exact ⟨by norm_num,fun u hu => by simp [coef,hu.ne_zero,Ω,
    UniqueFactorizationMonoid.factors_of_isUnit hu,phase_zero]⟩
lemma coef_p (t : ℝ) (p : G) (hp : Prime p) : coef t p = phase 1 t := by
  simp [coef,hp.ne_zero,Ω,UniqueFactorizationMonoid.card_factors_of_irreducible hp.irreducible]

def cf (X : ℕ) (F : G → ℤ) (t : ℝ) : ℂ :=
  (∑ z ∈ sample X, phase (F z) t) / ((sample X).card:ℂ)
def diff (z : G) : ℤ := Ω (z+1) - Ω z

lemma cf_eq_disk (X : ℕ) (t : ℝ) :
    cf X diff t = corr X (coef (-t)) (coef t) 1 1 0 / ((sample X).card:ℂ) := by
  have he : corr X (coef (-t)) (coef t) 1 1 0 =
      ∑ z ∈ sample X, coef (-t) z * coef t (z+1) := by
    simp only [corr,coset,sub_zero,one_dvd,filter_true]
    symm
    refine sum_subset (filter_subset _ _) fun z hz hn => ?_
    by_cases ha : z = 0
    · simp [ha,coef]
    have hb : z+1 = 0 := by_contra fun h => hn (mem_filter.mpr ⟨hz,ha,h⟩)
    simp [hb,coef]
  rw [he,cf]
  congr 1
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨_,ha,hb⟩ := sample_mem.mp hz
  simp [coef,ha,hb,diff,sub_eq_add_neg,phase_neg_t,phase_add,mul_comm]

def size (X : ℕ) : ℝ := log (log X) ^ (1/10:ℝ)
lemma size_top : Tendsto size atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp ll_nat_top
lemma size_pow {X : ℕ} (hx : 0 < log (log X)) : size X ^ 10 = log (log X) := by
  rw [size,← Real.rpow_mul_natCast hx.le]
  norm_num

lemma angle {t : ℝ} (ht : |t| ≤ π) : t^2/400 ≤ gap (phase 1 t) := by
  have he : (phase 1 t).re = cos t := by simp [phase,Complex.exp_re]
  have h1 := mul_le_sin (by positivity : 0 ≤ |t|/2) (by linarith)
  have h2 : |t|/4 ≤ sin (|t|/2) := by
    refine le_trans ?_ h1
    have := mul_le_mul_of_nonneg_right pi_lt_four.le (abs_nonneg t)
    field_simp
    linarith
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [div_pow,sq_abs,sin_sq] at h3
  have h4 := Real.cos_two_mul (|t|/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cos_abs] at h4
  rw [gap,chord_sq (unit_ph _ _),he]
  linarith

lemma gap_growth {s t : ℝ} (hs : 1 ≤ s) (ht : |t| ≤ π) (hz : 1/s^4 ≤ |t|) :
    s^2 / 400 ≤ gap (phase 1 t) * s^10 := by
  have h := pow_le_pow_left₀ (by positivity) hz 2
  rw [div_pow,one_pow,sq_abs,← pow_mul,show 4*2=8 by decide] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (angle ht) (show 0 ≤ s^10 by positivity))
  rw [div_le_iff₀ (by positivity)] at h
  have h' := mul_le_mul_of_nonneg_right h (sq_nonneg s)
  linarith

lemma large_height : ∀ᶠ X : ℕ in atTop,
    4*(log X)^(30/200000:ℝ)*√(X:ℝ) + 20*log X ≤ min (maxT X) (maxT X) := by
  filter_upwards [log_nat_top.eventually (eventually_ge_atTop (24*cap:ℝ)),
    log_bound 2,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))] with X hl hs hX
  have hcap : (1:ℝ) ≤ cap := by exact_mod_cast cap_pos
  have hl' : 1 ≤ log X := by linarith
  have hx1 : 1 ≤ √(X:ℝ) := by simpa using sqrt_le_sqrt hX
  have hm := Real.rpow_le_self_of_one_le hl' (by norm_num : (30:ℝ)/200000 ≤ 1)
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hs
  have hh : 24*(log X)*cap ≤ √(X:ℝ) := by nlinarith
  rw [min_self,maxT,le_div_iff₀ cap_cast]
  calc
    _ ≤ 24*log X*√(X:ℝ)*cap :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hm (sqrt_nonneg X)]) cap_cast.le
    _ = 24*log X*cap*√(X:ℝ) := by ring
    _ ≤ √(X:ℝ)*√(X:ℝ) := mul_le_mul_of_nonneg_right hh (sqrt_nonneg _)
    _ = _ := mul_self_sqrt (by positivity)

def decay : ℝ := b * delta / 16000
lemma decay_pos : 0 < decay := by unfold decay delta; have := b_pos; positivity

lemma high_angle {s l : ℝ} (hs : 1000 ≤ s) (hl : 1 < l) (he : s^10 = log l)
    {t : ℝ} (ht : |t| ≤ π) (hz : 1/s^4 ≤ |t|) :
    let u := gap (phase 1 t)
    1/l ≤ u ∧ 0 < delta*u ∧
    exp (decay*s^2) ≤ l ^ (min (1/200000:ℝ) ((delta*u)/40)*b) := by
  intro u
  have h1 := gap_growth (by linarith : 1 ≤ s) ht hz
  rw [he] at h1
  have hu : 0 ≤ u := gap_nn _
  have hv : u ≤ 1 := gap_small (unit_ph _ _)
  have hl' := Real.log_le_sub_one_of_pos (by linarith : 0 < l)
  have h2 : 1/l ≤ u := by rw [div_le_iff₀ (by linarith)]; dsimp [u] at *; nlinarith
  have h3 : 0 < u := lt_of_lt_of_le (by positivity) h2
  refine ⟨h2,by unfold delta; positivity,?_⟩
  have h4 : delta*u/40 ≤ (1:ℝ)/200000 := by unfold delta; linarith only [hv]
  rw [min_eq_right h4,Real.rpow_def_of_pos (by linarith : 0 < l),Real.exp_le_exp]
  rw [decay]
  exact le_trans (by ring_nf; exact le_rfl : b*delta/16000*s^2 ≤ b*delta/40*(s^2/400))
    ((mul_le_mul_of_nonneg_left h1 (show 0 ≤ b*delta/40 by
      unfold delta; have := b_pos; positivity)).trans_eq (by dsimp [u]; ring))

lemma disk_char :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t| ≤ π → 1/(size X)^4 ≤ |t| →
      ∀ g : Fn, B g → ∀ η : G, N η = 1 →
      ‖corr X (coef t) g η 1 0‖ ≤ K*X / exp (decay * (size X)^2) := by
  have prior : AsDiskAll := Conjectures.Goldbach.Ogp05DiskAll
  obtain ⟨C,hC,hd⟩ := prior
  refine ⟨C*π,by positivity,?_⟩
  filter_upwards [large_height,separate,log_nat_top.eventually (eventually_gt_atTop 1),
    size_top.eventually (eventually_ge_atTop 1000),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (3:ℝ))] with X hh hsep hl hs hx
  intro t ht hz g hg η hη
  let l := log X
  let e := phase 1 t
  let L := min (l^(1/200000 : ℝ)) (exp (D X l (maxT X) (maxT X) (coef t) 0/40))
  let α := min (1/200000:ℝ) ((delta * gap e)/40)
  obtain ⟨ha,hb,he⟩ := high_angle hs hl (size_pow (Real.log_pos hl)) ht hz
  have hL : l^α ≤ L := shift_loss hl.le (hsep e (unit_ph ..) ha _ (coef_p t))
  have hα : 0 < α := lt_min (by norm_num) (div_pos hb (by norm_num))
  have hq : l^(4/200000 : ℝ) ≤ l := Real.rpow_le_self_of_one_le hl.le (by norm_num)
  have hL1 : 1 ≤ L^(1/100 : ℝ) :=
    Real.one_le_rpow ((Real.one_le_rpow hl.le hα.le).trans hL) (by norm_num)
  have hu := hd X l (maxT X) (maxT X) (coef t) g 0 0 hx (coef_B t) hg (coef_U t)
    hq hh η 1 hη.ge (hη.le.trans hL1) one_ne_zero
  change ‖∑' z : G, if N z ≤ X ∧ 1 ∣ z-0 then coef t z*g (z+η) else 0‖/(π*X) ≤ C*L^(-b) at hu
  rw [corr_sum] at hu
  exact (shift_decay (by positivity) hC hl.le hα hL hu).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) he)

lemma high_cf : ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ,
    |t| ≤ π → 1/(size X)^4 ≤ |t| →
      ‖cf X diff t‖ ≤ K / exp (decay * (size X)^2) := by
  obtain ⟨K,hK,h⟩ := disk_char
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_ge_atTop 10000] with X hx hX
  intro t ht hz
  have hp := sample_lo hX
  have hs : 0 < ((sample X).card:ℝ) := lt_of_lt_of_le (by exact_mod_cast (by omega : 0<X)) hp
  rw [cf_eq_disk,norm_div,Complex.norm_natCast,div_le_iff₀ hs]
  have he := hx (-t) (by rwa [abs_neg]) (by rwa [abs_neg]) _ (coef_B t) _ N_one
  refine he.trans ?_
  rw [div_mul_eq_mul_div]
  gcongr

def toPair : G ≃+ (Fin 2 → ℤ) where
  toFun z := ![z.re,z.im]
  invFun x := ⟨x 0, x 1⟩
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl

def gb : Module.Basis (Fin 2) ℤ G := (Pi.basisFun ℤ (Fin 2)).map toPair.toIntLinearEquiv.symm

local instance gfree : Module.Free ℤ G := Module.Free.of_basis gb
local instance gfin : Module.Finite ℤ G := Module.Finite.of_basis gb

lemma gb0 (z : G) : gb.repr z 0 = z.re := by simp [gb]; rfl
lemma gb1 (z : G) : gb.repr z 1 = z.im := by simp [gb]; rfl

def embed (x : Fin 2 → ℝ) : ℂ := (x 0:ℂ) + (x 1:ℂ)*Complex.I
def region := {x : Fin 2 → ℝ | ‖embed x‖ ≤ 1}
lemma embed_cont : Continuous embed := by unfold embed; fun_prop
lemma region_bound : Bornology.IsBounded region := by
  refine Metric.isBounded_closedBall.subset (show region ⊆ Metric.closedBall 0 1 from ?_)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  change ‖embed x‖ ≤ 1 at hx
  fin_cases i
  · simpa [embed] using (Complex.abs_re_le_norm _).trans hx
  · simpa [embed] using (Complex.abs_im_le_norm _).trans hx

lemma region_open : IsOpen {x : Fin 2 → ℝ | ‖embed x‖ < 1} :=
  isOpen_lt embed_cont.norm continuous_const
lemma region_subset : {x : Fin 2 → ℝ | ‖embed x‖ < 1} ⊆ region :=
  fun x h => (show ‖embed x‖ < 1 from h).le
lemma region_vol : 0 < MeasureTheory.volume region :=
  lt_of_lt_of_le (region_open.measure_pos _ ⟨0,by simp [embed]⟩) (MeasureTheory.measure_mono region_subset)
def arc (p : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![cos (2*π*p 0-π),sin (2*π*p 0-π)]

lemma arc_lip : LipschitzWith 8 arc := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hh : |2*π*x 0-π-(2*π*y 0-π)| ≤ 8*dist x y := by
    rw [show 2*π*x 0-π-(2*π*y 0-π) = 2*π*(x 0-y 0) by ring,abs_mul,
      abs_of_pos (by positivity : 0 < 2*π),← Real.dist_eq]
    exact mul_le_mul (by linarith [Real.pi_lt_four]) (dist_le_pi_dist x y 0) dist_nonneg (by norm_num)
  norm_num only [NNReal.coe_ofNat]
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq]
  fin_cases i
  · exact (Real.abs_cos_sub_cos_le _ _).trans hh
  · exact (Real.abs_sin_sub_sin_le _ _).trans hh

lemma arc_range : frontier region ⊆ arc '' Set.Icc 0 1 := by
  intro x hx
  have hlt : ¬ ‖embed x‖ < 1 := fun h => hx.2 ((interior_maximal region_subset region_open) h)
  have hle : ‖embed x‖ ≤ 1 :=
    (isClosed_le embed_cont.norm (continuous_const (y:=(1:ℝ)))).frontier_subset hx
  have he : ‖embed x‖ = 1 := le_antisymm hle (le_of_not_gt hlt)
  have hn : embed x ≠ 0 := by intro h; simp [h] at he
  let u := (Complex.arg (embed x)+π)/(2*π)
  have hu : 0 ≤ u := div_nonneg (by linarith [Complex.neg_pi_lt_arg (embed x)]) (by positivity)
  have hu' : u ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith [Complex.arg_le_pi (embed x)])
  refine ⟨fun _ => u,⟨fun _ => hu,fun _ => hu'⟩,?_⟩
  have he' : 2*π*u-π = Complex.arg (embed x) := by dsimp [u]; field_simp; ring
  ext i
  fin_cases i <;> simp [arc,he',Complex.cos_arg hn,Complex.sin_arg,he]
    <;> simp [embed]

def limitY (X : ℕ) := (X:ℝ)^(1/(100000*((2:ℕ):ℝ)*log (log X)))
def variance (X : ℕ) := log (log (limitY X))
def sm (y : ℝ) (z : G) := OgpSd.smallF y true z
def sd (y : ℝ) (z : G) := sm y (z+1) - sm y z

lemma sample_region {X : ℕ} (hx : 0 < X) :
    {z : G | (fun i => (gb.repr z i : ℝ) / (X:ℝ)^(1/((2:ℕ):ℝ))) ∈ region ∧ z ≠ 0 ∧ z+1 ≠ 0} =
        (↑(sample X) : Set G) := by
  have h : 0 < √(X:ℝ) := by positivity
  ext z
  rw [Set.mem_ofPred_eq,mem_coe,sample_mem]
  apply and_congr_left'
  change ‖embed (fun i => (gb.repr z i:ℝ) / (X:ℝ)^(1/((2:ℕ):ℝ)))‖ ≤ 1 ↔ N z ≤ X
  rw [N_sq,← Real.le_sqrt (norm_nonneg _) (by positivity),embed,gb0,gb1]
  rw [Nat.cast_ofNat,← Real.sqrt_eq_rpow]
  have he : ((z.re:ℂ) + (z.im:ℂ)*Complex.I) = ι z := by
    apply Complex.ext <;> simp [ι]
  push_cast
  rw [show (z.re:ℂ) / ↑√(X:ℝ) + ((z.im:ℂ) / ↑√(X:ℝ)) * Complex.I =
      ι z / ↑√(X:ℝ) by rw [← he]; ring,norm_div,Complex.norm_real,Real.norm_of_nonneg h.le,
      div_le_iff₀ h,one_mul]

abbrev primes (X : ℕ) := OgpSdIdeal.primes G (limitY X)
def rate (X : ℕ) (i : primes X) := 1/(Ideal.absNorm i.val:ℝ)

theorem short_law : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∃ M : ℕ, 2 ≤ M ∧ ∀ P : ℤ → ℤ → Prop,
      |(((sample X).filter (fun z => P (sm (limitY X) z) (sm (limitY X) (z+1)))).card:ℝ) /
        (sample X).card - OgpSd.event (rate X) M true true P| ≤ C/(log X)^10 := by
  have hb : frontier region ⊆ ⋃ f ∈ ({arc} : Finset _), f '' Set.Icc 0 1 := by
    simpa using arc_range
  obtain ⟨C,hc,h⟩ := OgpSd.short_compare gb (by decide) region region_bound region_vol
    ⟨{arc},fun f hf => by rw [mem_singleton.mp hf]; exact ⟨8,arc_lip⟩,hb⟩
  refine ⟨C,hc,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_gt_atTop 0] with X ht hX
  dsimp only at ht
  rw [sample_region hX] at ht
  obtain ⟨M,hm,hM⟩ := ht
  refine ⟨M,hm,?_⟩
  intro P
  have hh := hM true true P
  have hid (f : G → Prop) [DecidablePred f] :
      {z ∈ (↑(sample X) : Set G) | f z}.ncard = ((sample X).filter f).card := by
    have he : {z ∈ (↑(sample X) : Set G) | f z} = (↑((sample X).filter f) : Set G) := by
      ext z; simp
    rw [he,Set.ncard_coe_finset]
  rw [hid,Set.ncard_coe_finset] at hh
  exact hh

open UniqueFactorizationMonoid
open OgpSdIdeal (pr mem_primes aq)
open OgpSdKub (val_pr_iff)

lemma pr_norm {z : G} (hz : z ≠ 0) : Ideal.absNorm (pr z) = gnorm z := by
  let _ := fintypeGMod hz
  rw [Ideal.absNorm_apply,Submodule.cardQuot_apply]
  change Nat.card (GMod z) = _
  rw [Nat.card_eq_fintype_card,card_gMod hz]

lemma pr_ne {z : G} (hz : z ≠ 0) : pr z ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hz

lemma omega_pr (z : G) : Ω z = ((normalizedFactors (pr z)).card:ℤ) := by
  induction z using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => rw [show pr 0 = (0:Ideal G) from Ideal.span_singleton_eq_bot.mpr rfl,normalizedFactors_zero]; simp [Ω]
  | h₂ z h =>
    have hh : pr z = 1 := (Ideal.span_singleton_eq_top.mpr h).trans Ideal.one_eq_top.symm
    rw [hh,normalizedFactors_one]; simp [Ω,factors_of_isUnit h]
  | h₃ z p hz hp ih =>
    have ht : Prime (pr p) := Ideal.prime_of_isPrime (pr_ne hp.ne_zero)
      ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
    have he : pr (p*z) = pr p * pr z := (Ideal.span_singleton_mul_span_singleton _ _).symm
    rw [he,normalizedFactors_mul (pr_ne hp.ne_zero) (pr_ne hz),Multiset.card_add,
      normalizedFactors_irreducible ht.irreducible,Multiset.card_singleton]
    rw [Ω,Multiset.card_eq_card_of_rel (factors_mul hp.ne_zero hz),Multiset.card_add,
      card_factors_of_irreducible hp.irreducible]
    unfold Ω at ih
    omega

lemma sm_full {z : G} {y : ℝ} (hz : z ≠ 0) (hy : N z ≤ y) : sm y z = Ω z := by
  have ht : ∀ p ∈ normalizedFactors (pr z), (Ideal.absNorm p:ℝ) ≤ y := by
    intro p hp
    have hd := ((mem_normalizedFactors_iff (pr_ne hz)).mp hp).2
    have hn := Nat.le_of_dvd (OgpSdIdeal.gnorm_pos_iff (pr z) |>.mpr (pr_ne hz)) (map_dvd Ideal.absNorm hd)
    rw [pr_norm hz] at hn
    rw [N_nat] at hy
    exact (Nat.cast_le.mpr hn).trans hy
  rw [sm,OgpSd.smallF,factors_eq_normalizedFactors]
  change (((normalizedFactors (pr z)).filter _).card:ℤ) = _
  rw [Multiset.filter_eq_self.mpr ht,omega_pr]

lemma sm_sum {z : G} (hz : z ≠ 0) (y : ℝ) :
    sm y z = ∑ p ∈ OgpSdIdeal.primes G y, (OgpSdKub.val (pr z) p:ℤ) := by
  rw [sm,OgpSd.count_vector y _ hz,← sum_coe_sort (OgpSdIdeal.primes G y)]
  rfl

lemma basic_coset {X A : ℝ} (ha : 0 < A) (hx : 0 ≤ X)
    (hb : A ≤ 4*X) :
    π * X / A + (10 * √(X/A) + 33) ≤ 200 * X / A := by
  have h : 1/4 ≤ X/A := (le_div_iff₀ ha).mpr (by linarith)
  have hs : 1/2 ≤ √(X/A) := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hu := Real.sq_sqrt (div_nonneg hx ha.le)
  have ht := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (div_nonneg hx ha.le)
  rw [mul_div_assoc,mul_div_assoc 200]
  nlinarith

lemma coset_hits {X : ℕ} {a : G}
    (h : ∀ z ∈ sample X, z+a ≠ 0 ∧ N (z+a) ≤ 4*X)
    {I : Ideal G} (hi : I ≠ 0) :
    (((sample X).filter (fun z => z+a ∈ I)).card:ℝ) ≤ 200*X/(Ideal.absNorm I) := by
  obtain ⟨q,hq⟩ := Submodule.IsPrincipal.principal I
  change I = pr q at hq
  have hn : q ≠ 0 := by
    intro hq'
    exact hi (hq.trans (Ideal.span_singleton_eq_bot.mpr hq'))
  rw [hq,pr_norm hn,← N_nat]
  let S := (sample X).filter (fun z => z + a ∈ pr q)
  have hm (z : G) (hz : z ∈ S) : q ∣ z+a :=
    Ideal.mem_span_singleton.mp (mem_filter.mp hz).2
  have hs : S ⊆ coset X q (-a) := fun z hz => mem_coset.mpr
    ⟨(sample_mem.mp (mem_filter.mp hz).1).1,by rw [sub_neg_eq_add]; exact hm z hz⟩
  by_cases hh : S.Nonempty
  · obtain ⟨z,hz⟩ := hh
    obtain ⟨hz',ht⟩ := h z (mem_filter.mp hz).1
    have hb := (N_dvd hz' (hm z hz)).trans ht
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    have he := (abs_le.mp (coset_count (X:=(X:ℝ)) (by positivity) hn (-a))).2
    exact (sub_le_iff_le_add'.mp he).trans (basic_coset (N_pos hn) (by positivity) hb)
  change (S.card:ℝ) ≤ _
  rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero]
  exact div_nonneg (by positivity) (N_nn _)

lemma val_hits {X : ℕ} {a : G}
    (h : ∀ z ∈ sample X, z+a ≠ 0 ∧ N (z+a) ≤ 4*X)
    {p : Ideal G} (hp : Prime p) (j : ℕ) :
    (∑ z ∈ sample X, if j+1 ≤ OgpSdKub.val (pr (z+a)) p then (1:ℝ) else 0)
       ≤ 200*X*(aq p)^(j+1) := by
  rw [sum_boole]
  have he : (sample X).filter (fun z => j+1 ≤ OgpSdKub.val (pr (z+a)) p) =
      (sample X).filter (fun z => z+a ∈ p^(j+1)) := by
    refine filter_congr fun z hz => val_pr_iff hp (h _ hz).1 _
  rw [he]
  refine (coset_hits h (pow_ne_zero (j+1) hp.ne_zero)).trans_eq ?_
  rw [map_pow,Nat.cast_pow,aq,div_pow,one_pow,mul_one_div]

lemma msum (m k : ℕ) (h : m ≤ k) :
    (m:ℝ) = ∑ j ∈ range k, if j+1 ≤ m then (1:ℝ) else 0 := by
  rw [sum_boole,show (range k).filter (fun j => j+1 ≤ m) = range m from ?_,card_range]
  ext j
  simp only [mem_filter,mem_range]
  omega

lemma vals_sum {X : ℕ} {a : G} (h : ∀ z ∈ sample X, z+a ≠ 0 ∧ N (z+a) ≤ 4*X)
    {p : Ideal G} (hp : Prime p) :
    (∑ z ∈ sample X, (OgpSdKub.val (pr (z+a)) p : ℝ)) ≤ 400 * X * aq p := by
  let k := (sample X).sup (fun z => OgpSdKub.val (pr (z+a)) p)
  have ha : 0 ≤ aq p := by unfold aq; positivity
  have hb : aq p ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
    exact_mod_cast OgpSdIdeal.gnorm_prime_ge_two hp
  have hs : (∑ j ∈ range k, (aq p)^j) ≤ 2 := by
    have h1 := geom_sum_mul_neg (aq p) k
    have h2 : 0 ≤ ∑ j ∈ range k, (aq p)^j := sum_nonneg fun _ _ => by positivity
    nlinarith [show 0 ≤ aq p ^ k by positivity]
  rw [sum_congr rfl (fun z hz => msum (OgpSdKub.val (pr (z+a)) p) k (le_sup
      (f:=fun z => OgpSdKub.val (pr (z+a)) p) hz)),sum_comm]
  refine (sum_le_sum (fun j _ => val_hits h hp j)).trans ?_
  simp only [pow_succ]
  rw [← mul_sum,← sum_mul]
  nlinarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ (X:ℝ)*aq p by positivity)]

def primeBand (X : ℕ) (y : ℝ) := OgpSdIdeal.primes G (4*X) \ OgpSdIdeal.primes G y

lemma band_sub {X : ℕ} {y : ℝ} (hy : y ≤ 4*X) :
    OgpSdIdeal.primes G y ⊆ OgpSdIdeal.primes G (4*X) := by
  intro p hp
  exact mem_primes.mpr ⟨(mem_primes.mp hp).1,(mem_primes.mp hp).2.trans hy⟩

lemma band_id {X : ℕ} {y : ℝ} (hy : y ≤ 4*X) {z : G} (hz : z ≠ 0) (hn : N z ≤ 4*X) :
    |((Ω z:ℝ) - sm y z)| = ∑ p ∈ primeBand X y, (OgpSdKub.val (pr z) p:ℝ) := by
  rw [← sm_full hz hn,sm_sum hz,sm_sum hz]
  push_cast
  rw [← sum_sdiff_eq_sub (band_sub hy)]
  exact abs_of_nonneg (sum_nonneg fun p _ => by positivity)

lemma omit_sum {X : ℕ} {a : G} {y : ℝ} (h : ∀ z ∈ sample X, z+a ≠ 0 ∧ N (z+a) ≤ 4*X)
    (hy : y ≤ 4*X) :
    (∑ z ∈ sample X, |(Ω (z+a):ℝ) - sm y (z+a)|) ≤
       400*X * ∑ p ∈ primeBand X y, aq p := by
  rw [sum_congr rfl (fun z hz => band_id hy (h z hz).1 (h z hz).2),sum_comm,mul_sum]
  exact sum_le_sum fun p hp => vals_sum h (mem_primes.mp (mem_sdiff.mp hp).1).1

lemma omit_both {X : ℕ} (hx : 1 ≤ (X:ℝ)) {y : ℝ} (hy : y ≤ 4*X) :
    (∑ z ∈ sample X, |(diff z:ℝ) - sd y z|) ≤ 800*X * ∑ p ∈ primeBand X y, aq p := by
  have h0 := omit_sum (X:=X) (a:=0) (by
    intro z hz
    rw [add_zero]
    obtain ⟨hl,hz,_⟩ := sample_mem.mp hz
    exact ⟨hz,by linarith⟩) hy
  simp only [add_zero] at h0
  have h1 := omit_sum (X:=X) (a:=1) (by
    intro z hz
    obtain ⟨hl,_,hz⟩ := sample_mem.mp hz
    exact ⟨hz,by linarith [N_add z 1,N_one]⟩) hy
  have he (z : G) : |(diff z:ℝ) - sd y z| ≤
      |(Ω (z+1):ℝ) - sm y (z+1)| + |(Ω z:ℝ) - sm y z| := by
    rw [diff,sd,Int.cast_sub,Int.cast_sub,sub_sub_sub_comm]
    exact abs_sub _ _
  refine (sum_le_sum fun z _ => he z).trans ?_
  rw [sum_add_distrib]
  linarith only [h0,h1]

lemma spread {X : ℕ} (hx : 1 < (X:ℝ)) (hs : 1 ≤ size X) (hu : 1 ≤ log (log X)) :
    0 ≤ log (log X) - variance X ∧ log (log X) - variance X ≤ 200010 * size X := by
  have hL := Real.log_pos hx
  have hU : 0 < log (log X) := by linarith
  have h1 : log (log X) - variance X = Real.log (200000*log (log X)) := by
    rw [variance,limitY,Real.log_rpow (by linarith : 0 < (X:ℝ))]
    push_cast
    rw [show (100000:ℝ)*2 = 200000 by norm_num, one_div,inv_mul_eq_div,
      Real.log_div hL.ne' (by positivity)]
    ring
  rw [h1]
  refine ⟨Real.log_nonneg (by linarith),?_⟩
  rw [Real.log_mul (by norm_num) hU.ne',← size_pow hU,Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < size X),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<200000)]

lemma log_bump {X : ℕ} (hx : 4 ≤ (X:ℝ)) : log (log (4*X)) ≤ log (log X) + 1 := by
  have hu := Real.log_pos (by linarith : 1 < (X:ℝ))
  have hh : 0 < log (4*X) := Real.log_pos (by linarith)
  have hv : log (4*X) ≤ 2*log X := by
    rw [Real.log_mul (by norm_num) (by linarith : (X:ℝ) ≠ 0)]
    linarith [Real.log_le_log (by norm_num) hx]
  refine (Real.log_le_log hh hv).trans ?_
  rw [Real.log_mul (by norm_num) hu.ne']
  linarith [Real.log_two_lt_d9]

lemma omit_all : ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    (∑ z ∈ sample X, |(diff z:ℝ) - sd (limitY X) z|) ≤ D*X*size X := by
  obtain ⟨C,hC,h⟩ := OgpSd.mertens_short G
  have he := tendsto_natCast_atTop_atTop.eventually (OgpSdKub.k_scale (by decide : 0 < 2))
  refine ⟨800*(2*C+200011),by positivity,?_⟩
  filter_upwards [he,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4:ℝ)),
    size_top.eventually (eventually_ge_atTop 1),ll_nat_top.eventually (eventually_ge_atTop 1)]
      with X hs hx hz hu
  have h1 : 2 ≤ limitY X := hs.1
  have h2 : limitY X ≤ (X:ℝ) := hs.2.1
  have h3 : limitY X ≤ 4*X := by linarith
  have h4 : ∑ p ∈ primeBand X (limitY X), aq p ≤ (2*C+200011)*size X := by
    rw [primeBand,sum_sdiff_eq_sub (band_sub h3)]
    have ht := (abs_le.mp (h (4*X) (by linarith)).1).2
    have hb := (abs_le.mp (h (limitY X) h1).1).1
    have ha := (spread (by linarith : 1 < (X:ℝ)) hz hu).2
    rw [variance] at ha
    nlinarith [log_bump hx]
  exact (omit_both (by linarith : 1 ≤ (X:ℝ)) h3).trans
    ((mul_le_mul_of_nonneg_left h4 (show 0 ≤ 800*(X:ℝ) by positivity)).trans_eq (by ring))

lemma phase_lip (a b : ℤ) (t : ℝ) :
    ‖phase a t - phase b t‖ ≤ 2*|t| * |(a:ℝ)-b| := by
  have he : ‖((a-b:ℤ):ℂ)*Complex.I*t‖ = |t| * |(a:ℝ)-b| := by
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_intCast,
      Complex.norm_real,Real.norm_eq_abs,Int.cast_sub,mul_comm]
  by_cases h : |t| * |(a:ℝ)-b| ≤ 1
  · rw [show phase a t = phase b t * phase (a-b) t by rw [← phase_add];congr 1;omega,
      ← mul_sub_one,norm_mul,unit_ph,one_mul, mul_assoc]
    exact (Complex.norm_exp_sub_one_le (he.le.trans h)).trans (by rw [he])
  refine (norm_sub_le _ _).trans ?_
  rw [unit_ph,unit_ph]
  linarith

lemma omit_cf : ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t| ≤ 1/(size X)^4 →
    ‖cf X diff t - cf X (sd (limitY X)) t‖ ≤ D/(size X)^3 := by
  obtain ⟨C,hc,h⟩ := omit_all
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 10000,size_top.eventually (eventually_gt_atTop 0)]
    with X hx hX hs
  have h1 := sample_lo hX
  have hp : 0 < ((sample X).card:ℝ) := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < X)) h1
  intro t ht
  rw [cf,cf,← sub_div,norm_div,Complex.norm_natCast,← sum_sub_distrib,div_le_iff₀ hp]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun z _ =>
    phase_lip (diff z) (sd (limitY X) z) t)).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)) hx
    (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = (2*C/size X^3)*X := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

lemma total_variation {ι : Type} (S : Finset ι) (u : ι → ℝ)
    (f : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) {B : ℝ}
    (h : ∀ P : ι → Prop, |∑ i ∈ S.filter P, u i| ≤ B) :
    ‖∑ i ∈ S, (u i:ℂ) * f i‖ ≤ 2*B := by
  have hp := (abs_le.mp (h (fun i => 0 ≤ u i))).2
  have hn := (abs_le.mp (h (fun i => ¬0 ≤ u i))).1
  have he : (∑ i ∈ S, |u i|) ≤ 2*B := by
    rw [← sum_filter_add_sum_filter_not S (fun i => 0 ≤ u i)]
    rw [sum_congr rfl (fun i hi => abs_of_nonneg (mem_filter.mp hi).2),
      sum_congr (s₁:=S.filter (fun i => ¬0 ≤ u i)) rfl (fun i hi =>
        abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2)),sum_neg_distrib]
    rw [two_mul]
    apply add_le_add hp
    rw [neg_le]
    convert hn using 3
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => ?_)).trans he)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf i)

section TV
variable {α β γ : Type} [DecidableEq γ]
def fiber (S : Finset α) (μ : α → ℝ) (x : α → γ) (k : γ) :=
  ∑ i ∈ S.filter (fun i => x i = k), μ i

lemma fiber_val (S : Finset α) (μ : α → ℝ) (x : α → γ)
    (W : Finset γ) (hx : ∀ i ∈ S, x i ∈ W) (g : γ → ℂ) :
    ∑ k ∈ W, (fiber S μ x k:ℂ)*g k = ∑ i ∈ S, (μ i:ℂ)*g (x i) := by
  rw [← sum_fiberwise_of_maps_to hx (fun i => (μ i:ℂ)*g (x i))]
  refine sum_congr rfl fun k _ => ?_
  rw [fiber,Complex.ofReal_sum,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

lemma fiber_event (S : Finset α) (μ : α → ℝ) (x : α → γ)
    (W : Finset γ) (hx : ∀ i ∈ S, x i ∈ W) (P : γ → Prop) :
    ∑ k ∈ W.filter P, fiber S μ x k = ∑ i ∈ S.filter (fun i => P (x i)), μ i := by
  simp only [fiber, sum_filter (s:=S)]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  simp only [sum_ite_eq,mem_filter,hx i hi,true_and]

lemma test_event (S : Finset α) (μ : α → ℝ) (x : α → γ)
    (T : Finset β) (ν : β → ℝ) (y : β → γ) (g : γ → ℂ) (hg : ∀ k, ‖g k‖ ≤ 1) {B : ℝ}
    (h : ∀ P : γ → Prop, |(∑ i ∈ S.filter (fun i => P (x i)), μ i) -
      ∑ i ∈ T.filter (fun i => P (y i)), ν i| ≤ B) :
    ‖(∑ i ∈ S, (μ i:ℂ)*g (x i)) - ∑ i ∈ T, (ν i:ℂ)*g (y i)‖ ≤ 2*B := by
  let W := S.image x ∪ T.image y
  have hx : ∀ i ∈ S, x i ∈ W := fun i hi => mem_union_left _ (mem_image_of_mem _ hi)
  have hy : ∀ i ∈ T, y i ∈ W := fun i hi => mem_union_right _ (mem_image_of_mem _ hi)
  rw [← fiber_val S μ x W hx,← fiber_val T ν y W hy,← sum_sub_distrib]
  simp_rw [← sub_mul,← Complex.ofReal_sub]
  apply total_variation _ _ _ hg
  intro P
  rw [sum_sub_distrib,fiber_event _ _ _ _ hx,fiber_event _ _ _ _ hy]
  exact h P
end TV
lemma cf_trim : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∃ M : ℕ, 2 ≤ M ∧ ∀ t : ℝ,
    ‖cf X (sd (limitY X)) t - OgpSd.freq (rate X) M true true (-t) t‖ ≤ C/(log X)^10 := by
  obtain ⟨C,hc,h⟩ := short_law
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h] with X hx
  obtain ⟨M,hm,hM⟩ := hx
  refine ⟨M,hm,fun t => ?_⟩
  rw [mul_div_assoc]
  have ht := test_event (sample X) (fun _ => 1/((sample X).card:ℝ))
    (sd (limitY X)) (OgpSd.sample (↥(primes X)) M) (OgpSd.mass (rate X) M)
    (fun v => OgpSd.right true v - OgpSd.left true v) (fun k => phase k t)
    (fun _ => (unit_ph ..).le) (B:=C/(log X)^10) (fun P => by
      rw [sum_const,nsmul_eq_mul,mul_one_div]
      exact hM (fun a b => P (b-a)))
  rw [OgpSd.freq_eq,cf]
  simp only [phase_neg_t,← phase_add]
  have eqc (n : ℕ) : ((1/(n:ℝ):ℝ):ℂ) = (n:ℂ)⁻¹ := by push_cast; rw [one_div]
  rw [← mul_sum,eqc,inv_mul_eq_div] at ht
  simp only [sub_eq_neg_add] at ht ⊢
  exact ht

def bell (W t : ℝ) := OgpSd.bell W W (-t) * OgpSd.bell W W t

lemma norm_bell (W t : ℝ) : ‖bell W t‖ = exp (-W*t^2) := by
  simp only [bell,OgpSd.bell,← Complex.exp_add,Complex.norm_exp]
  congr 1
  simp [pow_two]
  ring

lemma tame {s U W L : ℝ} (hs : 1 ≤ s) (hu : U ≤ 2*W) (hl : U ≤ L)
    (he : s^10 = U) : s^3 ≤ L^10 ∧ s^3 ≤ 2*√W := by
  have hp : 0 < s := by linarith
  have hL : 1 ≤ L := (one_le_pow₀ hs).trans (he.le.trans hl)
  constructor
  · exact (pow_le_pow_right₀ hs (by decide : 3 ≤ 10)).trans
      (he.le.trans (hl.trans (le_self_pow₀ hL (by decide : 10 ≠ 0))))
  have hw : 0 ≤ W := by linarith [one_le_pow₀ (n:=10) hs]
  have hh : s^6 ≤ s^10 := pow_le_pow_right₀ hs (by decide)
  have h2 : (s^3)^2 ≤ (2*√W)^2 := by
    rw [mul_pow,Real.sq_sqrt hw,← pow_mul]
    norm_num
    linarith
  exact le_of_sq_le_sq h2 (by positivity)

lemma smooth {s W D t : ℝ} {f : ℝ → ℝ → ℂ} (hd : 0 < D)
    (hs : 0 < s) (hw : 1 ≤ W) (hw' : s^3 ≤ 2*√W)
    (h : OgpSd.close f W D) (ht : |t| ≤ π) :
    ‖f (-t) t - bell W t‖ ≤ 2*D/s^3 := by
  have hh := h (-t) t (by rwa [abs_neg]) ht
  have he (a : ℝ) : exp (-(1/100)*W*a^2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  have hw0 : 0 < W := by linarith
  refine hh.trans ((mul_le_of_le_one_right (by positivity) (he _)).trans
    ((mul_le_of_le_one_right (by positivity) (he _)).trans ?_))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hw' hd.le]

lemma trim_bell : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t| ≤ π →
    ‖cf X (sd (limitY X)) t - bell (variance X) t‖ ≤ C/(size X)^3 := by
  obtain ⟨C,hC,h⟩ := cf_trim
  obtain ⟨D,hD,hd⟩ := OgpSd.slog G 2 (by decide)
  have hp : 0 < D := by linarith
  have hk : 0 < 2500*OgpSd.costB D := by unfold OgpSd.costB; positivity
  refine ⟨C+2*(2500*OgpSd.costB D),by positivity,?_⟩
  filter_upwards [h,tendsto_natCast_atTop_atTop.eventually hd,
    size_top.eventually (eventually_ge_atTop 1)] with X hm hv hS
  obtain ⟨M,hM,hx⟩ := hm
  obtain ⟨hw,huw,hdw,hu,hul,hs,hsq,hq⟩ := hv
  have hs0 : 0 < size X := by linarith
  have hv0 : 0 < log (log X) := lt_of_lt_of_le zero_lt_one hu
  obtain ⟨hl,hb⟩ := tame hS huw hul (size_pow hv0)
  have hc := OgpSd.close_freq (rate X) hq hM true true hD hdw hs hsq
  intro t ht
  rw [add_div]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (OgpSd.freq (rate X) M true true (-t) t) _).trans
    (add_le_add ((hx t).trans (div_le_div_of_nonneg_left hC.le (by positivity) hl)) ?_)
  exact smooth hk hs0 hw hb hc ht
lemma expo_tame {c s K : ℝ} (hc : 0 < c) (hs : 0 < s) (hK : 0 < K) :
    K / exp (c*s^2) ≤ (120*K/c^5) / s^10 := by
  have h := Real.pow_div_factorial_le_exp (c*s^2) (by positivity) 5
  rw [mul_pow,← pow_mul] at h
  norm_num [Nat.factorial] at h
  refine (div_le_div_of_nonneg_left hK.le (by positivity) h).trans_eq ?_
  field_simp

lemma bell_high {s W t : ℝ} (hs : 0 < s) (hu : s^10 ≤ 2*W) (ht : 1/s^4 ≤ |t|) :
    ‖bell W t‖ ≤ (120*1/(1/2:ℝ)^5) / s^10 := by
  have hw : 0 ≤ W := by linarith [show 0 < s^10 by positivity]
  have ht' := pow_le_pow_left₀ (by positivity) ht 2
  rw [sq_abs,div_pow,one_pow,← pow_mul] at ht'
  have ha : (1/2)*s^2 ≤ W*t^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht' hw)
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    norm_num
    linarith
  rw [norm_bell,neg_mul,Real.exp_neg,← one_div]
  exact (div_le_div_of_nonneg_left zero_le_one (Real.exp_pos _) (Real.exp_le_exp.mpr ha)).trans
    (expo_tame (by norm_num) hs zero_lt_one)

lemma general_size : ∀ᶠ X : ℕ in atTop, 1 ≤ size X ∧ 1 ≤ variance X ∧
    (size X)^10 ≤ 2*variance X ∧ (size X)^10 = log (log X) ∧ 1 ≤ log (log X) := by
  obtain ⟨D,hD,hd⟩ := OgpSd.slog G 2 (by decide)
  filter_upwards [size_top.eventually (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually hd] with X hS h
  have hu : 1 ≤ log (log X) := h.2.2.2.1
  have he := size_pow (zero_lt_one.trans_le hu)
  exact ⟨hS,h.1,he.le.trans h.2.1,he,hu⟩

open MeasureTheory

lemma arc_bound {s A B : ℝ} (hs : 1 ≤ s) (hB : 0 < B) (f : ℝ → ℂ)
    (hf : Continuous f)
    (hl : ∀ t, |t| ≤ π → |t| ≤ 1/s^4 → ‖f t‖ ≤ A/s^3)
    (hh : ∀ t, |t| ≤ π → 1/s^4 ≤ |t| → ‖f t‖ ≤ B/s^10) :
    ‖∫ t in -π..π, f t‖ ≤ (2*A+2*π*B)/s^7 := by
  let r : ℝ := 1/s^4
  have h0 : 0 < s := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hp : r ≤ π := (div_le_self zero_le_one (one_le_pow₀ hs)).trans
    (by linarith [Real.pi_gt_three])
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable _ _
  have hl' : ‖∫ t in -π..-r, f t‖ ≤ B/s^10 * π := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · intro t ht
      rw [Set.uIoc_of_le (neg_le_neg hp),Set.mem_Ioc] at ht
      exact hh t (by rw [abs_of_neg (by linarith : t < 0)]; linarith)
        (by change r ≤ |t|; rw [abs_of_neg (by linarith : t < 0)]; linarith)
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hm' : ‖∫ t in -r..r, f t‖ ≤ A/s^3 * (2*r) := by
    rw [show 2*r = |r - -r| by rw [abs_of_nonneg (by linarith)];ring]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le (by linarith : -r ≤ r),Set.mem_Ioc] at ht
    have he : |t| ≤ r := abs_le.mpr ⟨ht.1.le,ht.2⟩
    exact hl t (he.trans hp) he
  have hr' : ‖∫ t in r..π, f t‖ ≤ B/s^10 * π := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · intro t ht
      rw [Set.uIoc_of_le hp,Set.mem_Ioc] at ht
      have he : |t| = t := abs_of_pos (hr.trans ht.1)
      exact hh t (he.le.trans ht.2) (ht.1.le.trans he.ge)
    · rw [abs_of_nonneg (by linarith)]; linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-π) r) (hi r π),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-π) (-r)) (hi (-r) r)]
  refine (norm_add_le_of_le (norm_add_le_of_le hl' hm') hr').trans ?_
  have ha : B/s^10 ≤ B/s^7 := div_le_div_of_nonneg_left hB.le (by positivity)
    (pow_le_pow_right₀ hs (by decide))
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha Real.pi_pos.le) le_rfl)
    (mul_le_mul_of_nonneg_right ha Real.pi_pos.le)).trans_eq ?_
  unfold r
  field_simp
  ring

/- The next two orthogonality identities are the finite Fourier extraction
in Conjectures.Goldbach.Ogp04ShortDifference, specialized here to the
empirical probability measure. -/
private lemma phase_integral (j : ℤ) :
    (∫ t in -π..π, phase j t) = if j = 0 then (2 * π : ℂ) else 0 := by
  by_cases h : j = 0
  · simp [h,phase,two_mul,sub_neg_eq_add]
  rw [ite_eq_right h]
  unfold phase
  rw [integral_exp_mul_complex (by exact mul_ne_zero (Int.cast_ne_zero.mpr h) Complex.I_ne_zero)]
  have he : Complex.exp (↑j * Complex.I * ↑π) =
      Complex.exp (↑j * Complex.I * ↑(-π)) := by
    rw [show (↑j : ℂ) * Complex.I * ↑π =
        (↑j : ℂ) * Complex.I * ↑(-π) + (↑j : ℂ)*(2*↑π*Complex.I) by push_cast; ring,
        Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rw [he,sub_self,zero_div]

private lemma extract {α : Type} (T : Finset α) (A : α → ℂ) (M : α → ℤ) (k : ℤ) :
    (∫ t in -π..π, (∑ x ∈ T, A x * phase (M x) t) * phase (-k) t) =
      (∑ x ∈ T.filter (fun x => M x = k), A x) * (2 * π : ℂ) := by
  simp_rw [sum_mul, mul_assoc, ← phase_add]
  rw [intervalIntegral.integral_finsetSum]
  · rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_const_mul,phase_integral]
    by_cases hx : M x = k
    · simp [hx]
    · simp [hx, show M x + -k ≠ 0 by omega]
  · intro i _
    apply Continuous.intervalIntegrable
    unfold phase
    fun_prop


def pmf (X : ℕ) (k : ℤ) : ℝ :=
  (((sample X).filter fun z => diff z = k).card:ℝ) / (sample X).card
def gauss (W : ℝ) (k : ℤ) : ℝ :=
  exp (-((k:ℝ)^2)/(4*W))/(2*√(π*W))

lemma inv_cf (X : ℕ) (k : ℤ) :
    (∫ t in -π..π, cf X diff t * phase (-k) t) / (2*(π:ℂ)) = (pmf X k:ℂ) := by
  have hv := extract (sample X) (fun _ => (1:ℂ)) diff k
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at hv
  unfold cf pmf
  simp_rw [div_mul_eq_mul_div]
  rw [intervalIntegral.integral_div,hv]
  push_cast
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [div_right_comm,mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) hp)]

lemma continuous_cf (X : ℕ) : Continuous (cf X diff) := by
  unfold cf phase
  fun_prop

lemma approx_point {X : ℕ} {A B C : ℝ} (k : ℤ)
    (hs : 1 ≤ size X) (hB : 0 < B)
    (hl : ∀ t, |t| ≤ π → |t| ≤ 1/(size X)^4 →
      ‖cf X diff t - bell (variance X) t‖ ≤ A/(size X)^3)
    (hh : ∀ t, |t| ≤ π → 1/(size X)^4 ≤ |t| →
      ‖cf X diff t - bell (variance X) t‖ ≤ B/(size X)^10)
    (hc : ‖(∫ t in -π..π, bell (variance X) t * phase (-k) t) / (2*(π:ℂ)) -
      (gauss (variance X) k:ℂ)‖ ≤ C/variance X) :
    |pmf X k - gauss (variance X) k| ≤
        (2*A+2*π*B)/(size X)^7 + C/variance X := by
  have h1 : Continuous (fun t => cf X diff t * phase (-k) t) :=
    (continuous_cf X).mul (by unfold phase; fun_prop)
  have h2 : Continuous (fun t => bell (variance X) t * phase (-k) t) := by
    unfold bell OgpSd.bell phase
    fun_prop
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,← inv_cf]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ hc)
  rw [← sub_div,← intervalIntegral.integral_sub (h1.intervalIntegrable _ _)
    (h2.intervalIntegrable _ _),norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg pi_pos.le]
  have he : (1:ℝ) ≤ ‖(2:ℂ)‖ * π := by norm_num; linarith [Real.pi_gt_three]
  refine (div_le_self (norm_nonneg _) he).trans
    (arc_bound hs hB _ (h1.sub h2) (fun t ht hr => ?_) (fun t ht hr => ?_))
  · rw [← sub_mul,norm_mul,unit_ph,mul_one]
    exact hl t ht hr
  rw [← sub_mul,norm_mul,unit_ph,mul_one]
  exact hh t ht hr

lemma exp_shift {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) :
    |exp (-(x*(1+d))) - exp (-x)| ≤ d := by
  rw [show -(x*(1+d)) = -x + -(x*d) by ring,exp_add,← mul_sub_one,
    abs_mul,abs_of_pos (Real.exp_pos _),abs_of_nonpos
      (sub_nonpos.mpr (exp_le_one_iff.mpr (by nlinarith : -(x*d) ≤ 0)))]
  have h1 : -(exp (-(x*d))-1) ≤ x*d := by linarith [Real.add_one_le_exp (-(x*d))]
  refine (mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans ?_
  rw [← mul_assoc,exp_neg]
  apply mul_le_of_le_one_left hd
  rw [inv_mul_le_iff₀ (exp_pos _),mul_one]
  linarith [Real.add_one_le_exp x]

lemma normalizer_shift {U W : ℝ} (hw : 1 ≤ W) (hu : W ≤ U) :
    |1/(2*√(π*W)) - 1/(2*√(π*U))| ≤ (U-W)/W := by
  have hp : 0 < W := by linarith
  have hU : 0 < U := by linarith
  have hs : 1 ≤ √W := by simpa using sqrt_le_sqrt hw
  have he : √W ≤ √U := sqrt_le_sqrt hu
  have hs' : 1 ≤ √π := by simpa using sqrt_le_sqrt (show 1 ≤ π by linarith [pi_gt_three])
  have ha : 0 ≤ √U-√W := sub_nonneg.mpr he
  have hb : √U-√W ≤ U-W := by
    nlinarith [Real.sq_sqrt hU.le,Real.sq_sqrt hp.le,
      mul_nonneg ha (show 0 ≤ √U+√W-1 by linarith)]
  rw [Real.sqrt_mul pi_pos.le,Real.sqrt_mul pi_pos.le,
    show 1/(2*(√π*√W))-1/(2*(√π*√U)) = (√U-√W)/(2*√π*(√W*√U)) by field_simp,
    abs_of_nonneg (by positivity)]
  have hc : W ≤ √W*√U := by nlinarith [Real.sq_sqrt hp.le]
  exact div_le_div₀ (sub_nonneg.mpr hu) hb hp (hc.trans (le_mul_of_one_le_left
    (by positivity) (by linarith)))

lemma gauss_shift {U W : ℝ} (hw : 1 ≤ W) (hu : W ≤ U) (k : ℤ) :
    |gauss W k - gauss U k| ≤ 2*((U-W)/W) := by
  have hp : 0 < W := by linarith
  have hU : 0 < U := by linarith
  have hx : 0 ≤ (k:ℝ)^2/(4*U) := by positivity
  have hd := exp_shift hx (div_nonneg (sub_nonneg.mpr hu) hp.le)
  rw [show -((k:ℝ)^2 / (4*U) * (1+(U-W)/W)) = -((k:ℝ)^2)/(4*W) by field_simp;ring,
    ← neg_div] at hd
  have hn := normalizer_shift hw hu
  have h1 : 1 ≤ √(π*W) := by
    simpa using sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le
      (show 1 ≤ π by linarith [pi_gt_three]) hw)
  have h2 : exp (-(k:ℝ)^2/(4*U)) ≤ 1 := by
    rw [exp_le_one_iff, neg_div]; linarith
  unfold gauss
  rw [two_mul ((U-W)/W)]
  refine (abs_sub_le _ (exp (-(k:ℝ)^2/(4*U))/(2*√(π*W))) _).trans (add_le_add ?_ ?_)
  · rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*√(π*W))]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans hd
  rw [← mul_one_div,← mul_one_div (exp _),← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans hn

lemma error_budget {s U W A C : ℝ} (hs : 1 ≤ s) (hu : 1 ≤ U)
    (he : s^10 = U) (huw : s^10 ≤ 2*W) (hw : 1 ≤ W)
    (hd : U-W ≤ 200010*s) (hA : 0 < A) (hC : 0 < C) :
    (A/s^7+C/W) + 2*((U-W)/W) ≤ (A+2*C+800040)/U^(5/8:ℝ) := by
  have hp : 0 < s := by linarith
  have hw' : 0 < W := by linarith
  have ha : (U^(5/8:ℝ)) ≤ s^7 := by
    rw [← he,← Real.rpow_natCast_mul hp.le,← Real.rpow_natCast s 7]
    exact Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  have hb : C/W ≤ 2*C/s^7 := by
    rw [div_le_div_iff₀ hw' (by positivity)]
    have hh : s^7 ≤ s^10 := pow_le_pow_right₀ hs (by decide)
    nlinarith [mul_le_mul_of_nonneg_left (hh.trans huw) hC.le]
  have hc : 2*((U-W)/W) ≤ 800040/s^7 := by
    rw [← mul_div_assoc,div_le_div_iff₀ hw' (by positivity)]
    have hh : s^8 ≤ s^10 := pow_le_pow_right₀ hs (by decide)
    linarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ s^7 by positivity)]
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity) ha)
  rw [add_div,add_div]
  exact add_le_add (add_le_add le_rfl hb) hc

set_option maxRecDepth 4000 in
lemma conclusion : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ k : ℤ,
    |pmf X k - gauss (log (log X)) k| ≤ C/(log (log X))^(5/8:ℝ) := by
  obtain ⟨H,hH,hh⟩ := high_cf
  obtain ⟨J,hJ,hj⟩ := omit_cf
  obtain ⟨D,hD,hd⟩ := trim_bell
  obtain ⟨C,hC,hc⟩ := OgpSd.bell_diff
  let A := J+D
  let E := (120*H/decay^5)+(120*1/(1/2:ℝ)^5)
  have hE : 0 < E := by unfold E; have := decay_pos; positivity
  have hA : 0 < A := by unfold A; positivity
  refine ⟨2*A+2*π*E+2*C+800040,by positivity,?_⟩
  filter_upwards [general_size,hh,hj,hd,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))]
      with X hz hhigh hcut hmodel hx
  obtain ⟨hs,hw,huw,he,hu⟩ := hz
  obtain ⟨ha,hb⟩ := spread hx hs hu
  have hp : 0 < size X := by linarith
  intro k
  refine (abs_sub_le _ (gauss (variance X) k) _).trans ?_
  refine le_trans (add_le_add ?_ (gauss_shift hw (sub_nonneg.mp ha) k))
    (error_budget (A:=2*A+2*π*E) (C:=C) hs hu he huw hw hb (by positivity) hC)
  have hh0 := hc (variance X) hw k
  refine approx_point (X:=X) (A:=A) (B:=E) (C:=C) k hs hE ?_ ?_ hh0
  · intro t ht hr
    unfold A
    rw [add_div]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hcut t hr) (hmodel t ht))
  intro t ht hr
  unfold E
  rw [add_div]
  exact norm_sub_le_of_le ((hhigh t ht hr).trans (expo_tame decay_pos hp hH))
    (bell_high hp huw hr)

end
end Conjectures.Goldbach.Anon05Diff_aux

/- Mixed-count adaptation of Conjectures.Goldbach.Anon05Diff. -/
namespace Conjectures.Goldbach.Anon05DiffDistinctTotalV2_aux
open Conjectures.Goldbach.Anon05Diff_aux
open Finset Filter Topology Real GaussianChen As05
open GaussDisk hiding sample
open scoped Classical ComplexConjugate
noncomputable section
open OgpSd (phase phase_zero phase_add phase_neg_t)
open UniqueFactorizationMonoid
open OgpSdIdeal (pr mem_primes aq)
local instance : Module.Free ℤ G := gfree
local instance : Module.Finite ℤ G := gfin

def marks (z : G) := (factors z).map Associates.mk
def distinct (z : G) : ℤ := (marks z).toFinset.card
lemma marks_mul {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) :
    marks (x*y) = marks x + marks y := by
  unfold marks
  rw [← Multiset.map_add]
  exact Multiset.map_mk_eq_map_mk_of_rel (factors_mul hx hy)

lemma distinct_mul {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) (h : IsCoprime x y) :
    distinct (x*y) = distinct x + distinct y := by
  unfold distinct
  rw [marks_mul hx hy, Multiset.toFinset_add, card_union_of_disjoint, Nat.cast_add]
  refine disjoint_left.mpr fun a ha hb => ?_
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp ha)
  obtain ⟨q,hq,he⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hb)
  have eq := Associates.mk_eq_mk_iff_associated.mp he
  exact (prime_of_factor p hp).not_isUnit (h.isRelPrime (dvd_of_mem_factors hp)
    (eq.symm.dvd.trans (dvd_of_mem_factors hq)))

def principal : Associates G → Ideal G :=
  Quot.lift (fun z : G => pr z) (fun _ _ h => Ideal.span_singleton_eq_span_singleton.mpr h)

lemma pinj : Function.Injective principal := by
  intro a b
  induction a using Quot.inductionOn with
  | h a =>
    induction b using Quot.inductionOn with
    | h b =>
      intro h
      exact Associates.mk_eq_mk_iff_associated.mpr (Ideal.span_singleton_eq_span_singleton.mp h)

lemma factor_image (z : G) : (marks z).map principal = normalizedFactors (pr z) := by
  induction z using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => rw [show pr 0 = (0:Ideal G) from Ideal.span_singleton_eq_bot.mpr rfl,normalizedFactors_zero]; simp [marks]
  | h₂ z h =>
    have hh : pr z = 1 := (Ideal.span_singleton_eq_top.mpr h).trans Ideal.one_eq_top.symm
    rw [hh,normalizedFactors_one]; simp [marks,factors_of_isUnit h]
  | h₃ z p hz hp ih =>
    have ht : Prime (pr p) := Ideal.prime_of_isPrime (pr_ne hp.ne_zero)
      ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
    have he : pr (p*z) = pr p * pr z := (Ideal.span_singleton_mul_span_singleton _ _).symm
    obtain ⟨b,hb,hf⟩ := factors_eq_singleton_of_irreducible hp.irreducible
    rw [he,normalizedFactors_mul (pr_ne hp.ne_zero) (pr_ne hz),
      normalizedFactors_irreducible ht.irreducible,marks_mul hp.ne_zero hz,Multiset.map_add,ih]
    have eq : marks p = {Associates.mk p} := by
      rw [marks,hf,Multiset.map_singleton,Associates.mk_eq_mk_iff_associated.mpr hb]
    rw [eq,Multiset.map_singleton]
    rw [normalize_eq]
    rfl

lemma dist_pr (z : G) : distinct z = ((normalizedFactors (pr z)).toFinset.card:ℤ) := by
  rw [distinct,← factor_image,Multiset.toFinset_map,card_image_of_injective _ pinj]

def mix_coef (t : ℝ) : Fn := fun z => if z = 0 then 0 else phase (distinct z) t

lemma mix_coef_B (t : ℝ) : B (mix_coef t) := by
  refine ⟨by simp [mix_coef],fun z => ?_,?_⟩
  · unfold mix_coef
    split <;> simp [unit_ph]
  intro x y hx hy h

  simp only [mix_coef,hx,hy,mul_ne_zero hx hy,↓reduceIte,distinct_mul hx hy h,phase_add]
lemma mix_coef_U (t : ℝ) : U (mix_coef t) 0 := by
  right
  exact ⟨by norm_num,fun u hu => by simp [mix_coef,hu.ne_zero,distinct,marks,
    UniqueFactorizationMonoid.factors_of_isUnit hu,phase_zero]⟩

lemma mix_coef_p (t : ℝ) (p : G) (hp : Prime p) : mix_coef t p = phase 1 t := by
  obtain ⟨b,_,hb⟩ := factors_eq_singleton_of_irreducible hp.irreducible
  simp [mix_coef,hp.ne_zero,distinct,marks,hb]

def mix_diff (z : G) : ℤ := Ω (z+1) - distinct z

lemma mix_cf_eq_disk (X : ℕ) (t : ℝ) :
    cf X mix_diff t = corr X (mix_coef (-t)) (coef t) 1 1 0 / ((sample X).card:ℂ) := by
  have he : corr X (mix_coef (-t)) (coef t) 1 1 0 =
      ∑ z ∈ sample X, mix_coef (-t) z * coef t (z+1) := by
    simp only [corr,coset,sub_zero,one_dvd,filter_true]
    symm
    refine sum_subset (filter_subset _ _) fun z hz hn => ?_
    by_cases ha : z = 0
    · simp [ha,mix_coef]
    have hb : z+1 = 0 := by_contra fun h => hn (mem_filter.mpr ⟨hz,ha,h⟩)
    simp [hb,coef]
  rw [he,cf]
  congr 1
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨_,ha,hb⟩ := sample_mem.mp hz
  simp [coef,mix_coef,ha,hb,mix_diff,sub_eq_add_neg,phase_neg_t,phase_add,mul_comm]


lemma mix_disk_char :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t| ≤ π → 1/(size X)^4 ≤ |t| →
      ∀ g : Fn, B g → ∀ η : G, N η = 1 →
      ‖corr X (mix_coef t) g η 1 0‖ ≤ K*X / exp (decay * (size X)^2) := by
  have prior : AsDiskAll := Conjectures.Goldbach.Ogp05DiskAll
  obtain ⟨C,hC,hd⟩ := prior
  refine ⟨C*π,by positivity,?_⟩
  filter_upwards [large_height,separate,log_nat_top.eventually (eventually_gt_atTop 1),
    size_top.eventually (eventually_ge_atTop 1000),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (3:ℝ))] with X hh hsep hl hs hx
  intro t ht hz g hg η hη
  let l := log X
  let e := phase 1 t
  let L := min (l^(1/200000 : ℝ)) (exp (D X l (maxT X) (maxT X) (mix_coef t) 0/40))
  let α := min (1/200000:ℝ) ((delta * gap e)/40)
  obtain ⟨ha,hb,he⟩ := high_angle hs hl (size_pow (Real.log_pos hl)) ht hz
  have hL : l^α ≤ L := shift_loss hl.le (hsep e (unit_ph ..) ha _ (mix_coef_p t))
  have hα : 0 < α := lt_min (by norm_num) (div_pos hb (by norm_num))
  have hq : l^(4/200000 : ℝ) ≤ l := Real.rpow_le_self_of_one_le hl.le (by norm_num)
  have hL1 : 1 ≤ L^(1/100 : ℝ) :=
    Real.one_le_rpow ((Real.one_le_rpow hl.le hα.le).trans hL) (by norm_num)
  have hu := hd X l (maxT X) (maxT X) (mix_coef t) g 0 0 hx (mix_coef_B t) hg (mix_coef_U t)
    hq hh η 1 hη.ge (hη.le.trans hL1) one_ne_zero
  change ‖∑' z : G, if N z ≤ X ∧ 1 ∣ z-0 then mix_coef t z*g (z+η) else 0‖/(π*X) ≤ C*L^(-b) at hu
  rw [corr_sum] at hu
  exact (shift_decay (by positivity) hC hl.le hα hL hu).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) he)

lemma mix_high_cf : ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ,
    |t| ≤ π → 1/(size X)^4 ≤ |t| →
      ‖cf X mix_diff t‖ ≤ K / exp (decay * (size X)^2) := by
  obtain ⟨K,hK,h⟩ := mix_disk_char
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_ge_atTop 10000] with X hx hX
  intro t ht hz
  have hp := sample_lo hX
  have hs : 0 < ((sample X).card:ℝ) := lt_of_lt_of_le (by exact_mod_cast (by omega : 0<X)) hp
  rw [mix_cf_eq_disk,norm_div,Complex.norm_natCast,div_le_iff₀ hs]
  have he := hx (-t) (by rwa [abs_neg]) (by rwa [abs_neg]) _ (coef_B t) _ N_one
  refine he.trans ?_
  rw [div_mul_eq_mul_div]
  gcongr


def mix_sm (y : ℝ) (z : G) := OgpSd.smallF y false z
def mix_sd (y : ℝ) (z : G) := sm y (z+1) - mix_sm y z

theorem mix_short_law : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∃ M : ℕ, 2 ≤ M ∧ ∀ P : ℤ → ℤ → Prop,
      |(((sample X).filter (fun z => P (mix_sm (limitY X) z) (sm (limitY X) (z+1)))).card:ℝ) /
        (sample X).card - OgpSd.event (rate X) M false true P| ≤ C/(log X)^10 := by
  have hb : frontier region ⊆ ⋃ f ∈ ({arc} : Finset _), f '' Set.Icc 0 1 := by
    simpa using arc_range
  obtain ⟨C,hc,h⟩ := OgpSd.short_compare gb (by decide) region region_bound region_vol
    ⟨{arc},fun f hf => by rw [mem_singleton.mp hf]; exact ⟨8,arc_lip⟩,hb⟩
  refine ⟨C,hc,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_gt_atTop 0] with X ht hX
  dsimp only at ht
  rw [sample_region hX] at ht
  obtain ⟨M,hm,hM⟩ := ht
  refine ⟨M,hm,?_⟩
  intro P
  have hh := hM false true P
  have hid (f : G → Prop) [DecidablePred f] :
      {z ∈ (↑(sample X) : Set G) | f z}.ncard = ((sample X).filter f).card := by
    have he : {z ∈ (↑(sample X) : Set G) | f z} = (↑((sample X).filter f) : Set G) := by
      ext z; simp
    rw [he,Set.ncard_coe_finset]
  rw [hid,Set.ncard_coe_finset] at hh
  exact hh


lemma mix_sm_full {z : G} {y : ℝ} (hz : z ≠ 0) (hy : N z ≤ y) : mix_sm y z = distinct z := by
  have ht : ∀ p ∈ normalizedFactors (pr z), (Ideal.absNorm p:ℝ) ≤ y := by
    intro p hp
    have hd := ((mem_normalizedFactors_iff (pr_ne hz)).mp hp).2
    have hn := Nat.le_of_dvd (OgpSdIdeal.gnorm_pos_iff (pr z) |>.mpr (pr_ne hz)) (map_dvd Ideal.absNorm hd)
    rw [pr_norm hz] at hn
    rw [N_nat] at hy
    exact (Nat.cast_le.mpr hn).trans hy
  rw [mix_sm,OgpSd.smallF,factors_eq_normalizedFactors]
  change (((normalizedFactors (pr z)).filter _).toFinset.card:ℤ) = _
  rw [Multiset.filter_eq_self.mpr ht,dist_pr]


lemma mix_sm_sum {z : G} (hz : z ≠ 0) (y : ℝ) :
    mix_sm y z = ∑ p ∈ OgpSdIdeal.primes G y, OgpSd.cnt false (OgpSdKub.val (pr z) p) := by
  rw [mix_sm,OgpSd.count_vector y _ hz,← sum_coe_sort (OgpSdIdeal.primes G y)]

lemma mix_band_id {X : ℕ} {y : ℝ} (hy : y ≤ 4*X) {z : G} (hz : z ≠ 0) (hn : N z ≤ 4*X) :
    |((distinct z:ℝ) - mix_sm y z)| ≤ ∑ p ∈ primeBand X y, (OgpSdKub.val (pr z) p:ℝ) := by
  rw [← mix_sm_full hz hn,mix_sm_sum hz,mix_sm_sum hz,← Int.cast_sub,← sum_sdiff_eq_sub (band_sub hy)]
  rw [Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  generalize OgpSdKub.val (pr z) p = n
  cases n <;> simp [OgpSd.cnt]

lemma mix_omit_sum {X : ℕ} {a : G} {y : ℝ} (h : ∀ z ∈ sample X, z+a ≠ 0 ∧ N (z+a) ≤ 4*X)
    (hy : y ≤ 4*X) :
    (∑ z ∈ sample X, |(distinct (z+a):ℝ) - mix_sm y (z+a)|) ≤
       400*X * ∑ p ∈ primeBand X y, aq p := by
  refine (sum_le_sum fun z hz => mix_band_id hy (h z hz).1 (h z hz).2).trans ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun p hp => vals_sum h (mem_primes.mp (mem_sdiff.mp hp).1).1


lemma mix_omit_both {X : ℕ} (hx : 1 ≤ (X:ℝ)) {y : ℝ} (hy : y ≤ 4*X) :
    (∑ z ∈ sample X, |(mix_diff z:ℝ) - mix_sd y z|) ≤ 800*X * ∑ p ∈ primeBand X y, aq p := by
  have h0 := mix_omit_sum (X:=X) (a:=0) (by
    intro z hz
    rw [add_zero]
    obtain ⟨hl,hz,_⟩ := sample_mem.mp hz
    exact ⟨hz,by linarith⟩) hy
  simp only [add_zero] at h0
  have h1 := omit_sum (X:=X) (a:=1) (by
    intro z hz
    obtain ⟨hl,_,hz⟩ := sample_mem.mp hz
    exact ⟨hz,by linarith [N_add z 1,N_one]⟩) hy
  have he (z : G) : |(mix_diff z:ℝ) - mix_sd y z| ≤
      |(Ω (z+1):ℝ) - sm y (z+1)| + |(distinct z:ℝ) - mix_sm y z| := by
    rw [mix_diff,mix_sd,Int.cast_sub,Int.cast_sub,sub_sub_sub_comm]
    exact abs_sub _ _
  refine (sum_le_sum fun z _ => he z).trans ?_
  rw [sum_add_distrib]
  linarith only [h0,h1]


lemma mix_omit_all : ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    (∑ z ∈ sample X, |(mix_diff z:ℝ) - mix_sd (limitY X) z|) ≤ D*X*size X := by
  obtain ⟨C,hC,h⟩ := OgpSd.mertens_short G
  have he := tendsto_natCast_atTop_atTop.eventually (OgpSdKub.k_scale (by decide : 0 < 2))
  refine ⟨800*(2*C+200011),by positivity,?_⟩
  filter_upwards [he,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4:ℝ)),
    size_top.eventually (eventually_ge_atTop 1),ll_nat_top.eventually (eventually_ge_atTop 1)]
      with X hs hx hz hu
  have h1 : 2 ≤ limitY X := hs.1
  have h2 : limitY X ≤ (X:ℝ) := hs.2.1
  have h3 : limitY X ≤ 4*X := by linarith
  have h4 : ∑ p ∈ primeBand X (limitY X), aq p ≤ (2*C+200011)*size X := by
    rw [primeBand,sum_sdiff_eq_sub (band_sub h3)]
    have ht := (abs_le.mp (h (4*X) (by linarith)).1).2
    have hb := (abs_le.mp (h (limitY X) h1).1).1
    have ha := (spread (by linarith : 1 < (X:ℝ)) hz hu).2
    rw [variance] at ha
    nlinarith [log_bump hx]
  exact (mix_omit_both (by linarith : 1 ≤ (X:ℝ)) h3).trans
    ((mul_le_mul_of_nonneg_left h4 (show 0 ≤ 800*(X:ℝ) by positivity)).trans_eq (by ring))


lemma mix_omit_cf : ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t| ≤ 1/(size X)^4 →
    ‖cf X mix_diff t - cf X (mix_sd (limitY X)) t‖ ≤ D/(size X)^3 := by
  obtain ⟨C,hc,h⟩ := mix_omit_all
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 10000,size_top.eventually (eventually_gt_atTop 0)]
    with X hx hX hs
  have h1 := sample_lo hX
  have hp : 0 < ((sample X).card:ℝ) := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < X)) h1
  intro t ht
  rw [cf,cf,← sub_div,norm_div,Complex.norm_natCast,← sum_sub_distrib,div_le_iff₀ hp]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun z _ =>
    phase_lip (mix_diff z) (mix_sd (limitY X) z) t)).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)) hx
    (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = (2*C/size X^3)*X := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)


lemma mix_cf_trim : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∃ M : ℕ, 2 ≤ M ∧ ∀ t : ℝ,
    ‖cf X (mix_sd (limitY X)) t - OgpSd.freq (rate X) M false true (-t) t‖ ≤ C/(log X)^10 := by
  obtain ⟨C,hc,h⟩ := mix_short_law
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h] with X hx
  obtain ⟨M,hm,hM⟩ := hx
  refine ⟨M,hm,fun t => ?_⟩
  rw [mul_div_assoc]
  have ht := test_event (sample X) (fun _ => 1/((sample X).card:ℝ))
    (mix_sd (limitY X)) (OgpSd.sample (↥(primes X)) M) (OgpSd.mass (rate X) M)
    (fun v => OgpSd.right true v - OgpSd.left false v) (fun k => phase k t)
    (fun _ => (unit_ph ..).le) (B:=C/(log X)^10) (fun P => by
      rw [sum_const,nsmul_eq_mul,mul_one_div]
      exact hM (fun a b => P (b-a)))
  rw [OgpSd.freq_eq,cf]
  simp only [phase_neg_t,← phase_add]
  have eqc (n : ℕ) : ((1/(n:ℝ):ℝ):ℂ) = (n:ℂ)⁻¹ := by push_cast; rw [one_div]
  rw [← mul_sum,eqc,inv_mul_eq_div] at ht
  simp only [sub_eq_neg_add] at ht ⊢
  exact ht


lemma mix_trim_bell : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t| ≤ π →
    ‖cf X (mix_sd (limitY X)) t - bell (variance X) t‖ ≤ C/(size X)^3 := by
  obtain ⟨C,hC,h⟩ := mix_cf_trim
  obtain ⟨D,hD,hd⟩ := OgpSd.slog G 2 (by decide)
  have hp : 0 < D := by linarith
  have hk : 0 < 2500*OgpSd.costB D := by unfold OgpSd.costB; positivity
  refine ⟨C+2*(2500*OgpSd.costB D),by positivity,?_⟩
  filter_upwards [h,tendsto_natCast_atTop_atTop.eventually hd,
    size_top.eventually (eventually_ge_atTop 1)] with X hm hv hS
  obtain ⟨M,hM,hx⟩ := hm
  obtain ⟨hw,huw,hdw,hu,hul,hs,hsq,hq⟩ := hv
  have hs0 : 0 < size X := by linarith
  have hv0 : 0 < log (log X) := lt_of_lt_of_le zero_lt_one hu
  obtain ⟨hl,hb⟩ := tame hS huw hul (size_pow hv0)
  have hc := OgpSd.close_freq (rate X) hq hM false true hD hdw hs hsq
  intro t ht
  rw [add_div]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (OgpSd.freq (rate X) M false true (-t) t) _).trans
    (add_le_add ((hx t).trans (div_le_div_of_nonneg_left hC.le (by positivity) hl)) ?_)
  exact smooth hk hs0 hw hb hc ht

open MeasureTheory
/- The next two orthogonality identities are the finite Fourier extraction
in Conjectures.Goldbach.Ogp04ShortDifference, specialized here to the
empirical probability measure. -/
private lemma phase_integral (j : ℤ) :
    (∫ t in -π..π, phase j t) = if j = 0 then (2 * π : ℂ) else 0 := by
  by_cases h : j = 0
  · simp [h,phase,two_mul,sub_neg_eq_add]
  rw [ite_eq_right h]
  unfold phase
  rw [integral_exp_mul_complex (by exact mul_ne_zero (Int.cast_ne_zero.mpr h) Complex.I_ne_zero)]
  have he : Complex.exp (↑j * Complex.I * ↑π) =
      Complex.exp (↑j * Complex.I * ↑(-π)) := by
    rw [show (↑j : ℂ) * Complex.I * ↑π =
        (↑j : ℂ) * Complex.I * ↑(-π) + (↑j : ℂ)*(2*↑π*Complex.I) by push_cast; ring,
        Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rw [he,sub_self,zero_div]

private lemma extract {α : Type} (T : Finset α) (A : α → ℂ) (M : α → ℤ) (k : ℤ) :
    (∫ t in -π..π, (∑ x ∈ T, A x * phase (M x) t) * phase (-k) t) =
      (∑ x ∈ T.filter (fun x => M x = k), A x) * (2 * π : ℂ) := by
  simp_rw [sum_mul, mul_assoc, ← phase_add]
  rw [intervalIntegral.integral_finsetSum]
  · rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_const_mul,phase_integral]
    by_cases hx : M x = k
    · simp [hx]
    · simp [hx, show M x + -k ≠ 0 by omega]
  · intro i _
    apply Continuous.intervalIntegrable
    unfold phase
    fun_prop


def mix_pmf (X : ℕ) (k : ℤ) : ℝ :=
  (((sample X).filter fun z => mix_diff z = k).card:ℝ) / (sample X).card

lemma mix_inv_cf (X : ℕ) (k : ℤ) :
    (∫ t in -π..π, cf X mix_diff t * phase (-k) t) / (2*(π:ℂ)) = (mix_pmf X k:ℂ) := by
  have hv := extract (sample X) (fun _ => (1:ℂ)) mix_diff k
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at hv
  unfold cf mix_pmf
  simp_rw [div_mul_eq_mul_div]
  rw [intervalIntegral.integral_div,hv]
  push_cast
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [div_right_comm,mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) hp)]

lemma mix_continuous_cf (X : ℕ) : Continuous (cf X mix_diff) := by
  unfold cf phase
  fun_prop

lemma mix_approx_point {X : ℕ} {A B C : ℝ} (k : ℤ)
    (hs : 1 ≤ size X) (hB : 0 < B)
    (hl : ∀ t, |t| ≤ π → |t| ≤ 1/(size X)^4 →
      ‖cf X mix_diff t - bell (variance X) t‖ ≤ A/(size X)^3)
    (hh : ∀ t, |t| ≤ π → 1/(size X)^4 ≤ |t| →
      ‖cf X mix_diff t - bell (variance X) t‖ ≤ B/(size X)^10)
    (hc : ‖(∫ t in -π..π, bell (variance X) t * phase (-k) t) / (2*(π:ℂ)) -
      (gauss (variance X) k:ℂ)‖ ≤ C/variance X) :
    |mix_pmf X k - gauss (variance X) k| ≤
        (2*A+2*π*B)/(size X)^7 + C/variance X := by
  have h1 : Continuous (fun t => cf X mix_diff t * phase (-k) t) :=
    (mix_continuous_cf X).mul (by unfold phase; fun_prop)
  have h2 : Continuous (fun t => bell (variance X) t * phase (-k) t) := by
    unfold bell OgpSd.bell phase
    fun_prop
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,← mix_inv_cf]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ hc)
  rw [← sub_div,← intervalIntegral.integral_sub (h1.intervalIntegrable _ _)
    (h2.intervalIntegrable _ _),norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg pi_pos.le]
  have he : (1:ℝ) ≤ ‖(2:ℂ)‖ * π := by norm_num; linarith [Real.pi_gt_three]
  refine (div_le_self (norm_nonneg _) he).trans
    (arc_bound hs hB _ (h1.sub h2) (fun t ht hr => ?_) (fun t ht hr => ?_))
  · rw [← sub_mul,norm_mul,unit_ph,mul_one]
    exact hl t ht hr
  rw [← sub_mul,norm_mul,unit_ph,mul_one]
  exact hh t ht hr


set_option maxRecDepth 4000 in
lemma mix_conclusion : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ k : ℤ,
    |mix_pmf X k - gauss (log (log X)) k| ≤ C/(log (log X))^(5/8:ℝ) := by
  obtain ⟨H,hH,hh⟩ := mix_high_cf
  obtain ⟨J,hJ,hj⟩ := mix_omit_cf
  obtain ⟨D,hD,hd⟩ := mix_trim_bell
  obtain ⟨C,hC,hc⟩ := OgpSd.bell_diff
  let A := J+D
  let E := (120*H/decay^5)+(120*1/(1/2:ℝ)^5)
  have hE : 0 < E := by unfold E; have := decay_pos; positivity
  have hA : 0 < A := by unfold A; positivity
  refine ⟨2*A+2*π*E+2*C+800040,by positivity,?_⟩
  filter_upwards [general_size,hh,hj,hd,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))]
      with X hz hhigh hcut hmodel hx
  obtain ⟨hs,hw,huw,he,hu⟩ := hz
  obtain ⟨ha,hb⟩ := spread hx hs hu
  have hp : 0 < size X := by linarith
  intro k
  refine (abs_sub_le _ (gauss (variance X) k) _).trans ?_
  refine le_trans (add_le_add ?_ (gauss_shift hw (sub_nonneg.mp ha) k))
    (error_budget (A:=2*A+2*π*E) (C:=C) hs hu he huw hw hb (by positivity) hC)
  have hh0 := hc (variance X) hw k
  refine mix_approx_point (X:=X) (A:=A) (B:=E) (C:=C) k hs hE ?_ ?_ hh0
  · intro t ht hr
    unfold A
    rw [add_div]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hcut t hr) (hmodel t ht))
  intro t ht hr
  unfold E
  rw [add_div]
  exact norm_sub_le_of_le ((hhigh t ht hr).trans (expo_tame decay_pos hp hH))
    (bell_high hp huw hr)

end

end Conjectures.Goldbach.Anon05DiffDistinctTotalV2_aux

open Conjectures.Goldbach.Anon05DiffDistinctTotalV2_aux
open Conjectures.Goldbach.Anon05Diff_aux


theorem Conjectures.Goldbach.Anon05DiffDistinctTotalV2 : (by
  classical
  exact
    let S := fun X : ℕ => ((Finset.Icc (-(X : ℤ)) (X : ℤ)) ×ˢ (Finset.Icc (-(X : ℤ)) (X : ℤ))).filter (fun z => z.1^2+z.2^2 ≤ (X : ℤ) ∧ z ≠ (0,0) ∧ z ≠ (-1,0))
    let U := fun X : ℕ => Real.log (Real.log X)
    let F := fun x y : ℤ => (((UniqueFactorizationMonoid.factors (⟨x,y⟩ : GaussianInt)).map Associates.mk).toFinset.card : ℤ)
    let G := fun x y : ℤ => ((UniqueFactorizationMonoid.factors (⟨x,y⟩ : GaussianInt)).card : ℤ)
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ m : ℤ, |((((S X).filter (fun z => G (z.1+1) z.2 - F z.1 z.2 = m)).card : ℝ)/(S X).card) - Real.exp (-((m : ℝ)^2)/(4*U X))/(2*Real.sqrt (Real.pi*U X))| ≤ C / (U X)^(5/8 : ℝ)) := by
  classical
  obtain ⟨C,hC,h⟩ := mix_conclusion
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨C,hC,N,fun X hX k => ?_⟩
  have he := hN X hX k
  unfold mix_pmf at he
  rw [← sample_card X (fun z => mix_diff z = k),← sample_eq] at he
  have hZ (w : ℤ × ℤ) : As05.Z w + 1 = (⟨w.1+1,w.2⟩ : GaussianInt) := by
    ext <;> simp [As05.Z]
  simp only [mix_diff, hZ] at he
  exact he


