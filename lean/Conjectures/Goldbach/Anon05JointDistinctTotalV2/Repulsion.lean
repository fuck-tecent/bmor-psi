import Conjectures.Goldbach.Anon05JointDistinctTotalV2.Foundation
import Conjectures.Goldbach.Anon05Sign.AsALow
import Conjectures.Goldbach.Anon05Sign.AsHigh
import Conjectures.Goldbach.Anon05Sign.AsLoss
import Conjectures.Goldbach.Anon05Sign.AsPDist
import Conjectures.Goldbach.Anon05Sign.AsPFinish
import Conjectures.Goldbach.Anon05Sign.AsSMedium

/- Adapted from littlett0704, Anon05Joint (d9dbe967b). -/

section
open Finset Real Filter GaussianChen GaussDisk As05 As05.Radial
open scoped Classical ComplexConjugate
noncomputable section
namespace Aj05Aux
namespace Repel

lemma phase_abs (u : ℝ) : ‖phase u‖ = 1 := by
  simp [phase,Complex.norm_exp]

def gap (u : ℝ) := ‖phase u - 1‖^2

lemma gap_upper (u : ℝ) : gap u ≤ 4 := by
  have h := norm_sub_le (phase u) 1
  rw [phase_abs,norm_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)

lemma sq_chord {z : ℂ} (hz : ‖z‖ = 1) : ‖z - 1‖ ^ 2 = 2*(1-z.re) := by
  have hh := Complex.sq_norm_sub_sq_re z
  rw [hz] at hh
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im]
  linarith

lemma pair_chord (u : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    gap u / 40 ≤ 1 - (phase u * z).re - gap u / 1000 +
      (1 - (phase u * z^2).re - gap u / 1000) := by
  have h1 : ‖phase u * z‖ = 1 := by rw [norm_mul,phase_abs,hz,one_mul]
  have h2 : ‖phase u * z^2‖ = 1 := by rw [norm_mul,phase_abs,norm_pow,hz,one_pow,one_mul]
  have hh : ‖phase u - 1‖ ≤ ‖phase u * z^2 - 1‖ + 2 * ‖phase u * z - 1‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((phase u*z)^2) _).trans (add_le_add ?_ ?_)
    · rw [norm_sub_rev, show (phase u*z)^2 - phase u = phase u*(phase u*z^2 - 1) by ring,
        norm_mul,phase_abs,one_mul]
    · rw [show (phase u*z)^2 - 1 = (phase u*z+1)*(phase u*z-1) by ring,norm_mul]
      exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans_eq (by rw [h1,norm_one];norm_num))
        (norm_nonneg _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hh 2
  have haux : gap u ≤ 10 * (‖phase u*z-1‖^2 + ‖phase u*z^2-1‖^2) := by
    unfold gap
    nlinarith [sq_nonneg (‖phase u*z^2-1‖ - 2 * ‖phase u*z-1‖)]
  rw [sq_chord h1,sq_chord h2] at haux
  linarith [show 0 ≤ gap u by unfold gap; positivity]

lemma gap_width {u L t : ℝ} (hl : 1000 ≤ L) (ht : |t| ≤ L^10)
    (hu : 1/L ≤ gap u) : |t| * width L ≤ gap u / 1000 := by
  have hL : 0 < L := by linarith
  refine le_trans ?_ (div_le_div_of_nonneg_right hu (by norm_num))
  calc
    _ ≤ L^10 * (L^12)⁻¹ := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = 1/L/L := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) hl

lemma ph_variation {d t y v : ℝ} (hv : y ≤ v) (hv' : v ≤ y+d) :
    ‖ph t y - ph t v‖ ≤ |t| * d := by
  have h' : ph t v = ph t y * ph t (v-y) := by
    rw [ph,ph,ph,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [norm_sub_rev, h', ← mul_sub_one, norm_mul, ph_norm, one_mul]
  rw [ph,neg_mul, ← mul_neg, ← Complex.ofReal_neg]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hv)]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

lemma phase_loss (u : ℝ) (χ : Fn) (m : ℤ) (t X : ℝ) (hx : 0 ≤ X) :
    B2.twistLoss X (F u) 0 χ m t =
    (∑ p ∈ gPrimeBall ⌊X⌋₊, (1 - (phase u * star (wave χ m t p)).re) / N p) / 4 := by
  have hi (p : G) : p ∈ gPrimeBall ⌊X⌋₊ ↔ Prime p ∧ B2.N p ≤ X := by
    change p ∈ gPrimeBall ⌊X⌋₊ ↔ Prime p ∧ N p ≤ X
    rw [mem_gPrimeBall, N_nat, Nat.le_floor_iff hx]
  unfold B2.twistLoss
  rw [tsum_eq_sum (s := gPrimeBall ⌊X⌋₊) (fun p h => ite_eq_right (mt (hi p).mpr h))]
  congr 1
  apply sum_congr rfl
  intro p hp
  have h := (hi p).mp hp
  rw [ite_eq_left h,F_prime u h.1,wave,ite_eq_right h.1.ne_zero,rot_eq]
  have ht : -Complex.I * (((↑((0:ℕ):ℝ) : ℂ) + ↑m) * ↑(Complex.arg (ι p)) +
      (t:ℂ) * ↑(log (B2.N p))) =
      star (Complex.I * (↑((m:ℝ)*(ι p).arg + 2*t*log ‖ι p‖) : ℂ)) := by
    rw [show B2.N p = ‖ι p‖^2 from N_sq p, Real.log_pow]
    simp
    ring
  rw [ht,mul_assoc, Complex.star_def,Complex.exp_conj, map_mul]
  rfl

end Repel
end Aj05Aux
end
end

section
open Finset Real Filter GaussianChen GaussDisk As05
open scoped Classical ComplexConjugate
noncomputable section
namespace Aj05Aux
namespace Repel

lemma lift_twist {q : G} {χ : Fn} {m : ℤ} (h : Twist q χ m) {k : ℕ} (hk : 0 < k) :
    Twist q (fun z => χ z ^ k) (k*m) := by
  refine ⟨h.nz, fun a b hab => by rw [h.periodic _ _ hab],fun a b => by rw [h.mul,mul_pow],
    fun a ha => by simp [h.vanishes a ha, hk.ne'], fun u hu => ?_⟩
  rw [mul_comm (k:ℤ), zpow_mul, zpow_natCast, ← mul_pow,h.units u hu,one_pow]

lemma lift_wave (χ : Fn) (m : ℤ) (t : ℝ) (z : G) {k : ℕ} (hk : 0 < k) :
    wave (fun a => χ a ^ k) (k*m) (k*t) z = wave χ m t z ^ k := by
  by_cases hz : z = 0
  · simp [hz,hk.ne']
  simp only [wave,ite_eq_right hz,rot_eq,mul_pow,← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

lemma near (u : ℝ) : ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ 10^12 ∧
    ‖phase u ^ k - 1‖ ≤ 1 / 10^11 := by
  obtain ⟨k,hk,hb,hd⟩ := Real.exists_nat_abs_mul_sub_round_le (u / (2*π))
    (show 0 < (10:ℕ)^12 by norm_num)
  refine ⟨k,hk,by exact_mod_cast hb,?_⟩
  let n := round (↑k * (u / (2*π)))
  let a := (k : ℝ) * (u / (2*π)) - n
  have ha : |a| ≤ 1 / ((10:ℝ)^12 + 1) := by exact_mod_cast hd
  have ha' : a*(2*π) = (k:ℝ)*u - n*(2*π) := by
    dsimp only [a]
    field_simp
  have he : phase u ^ k = Complex.exp (Complex.I * (↑(a*(2*π)) : ℂ)) := by
    rw [phase, ←Complex.exp_nat_mul, ha']
    have hsub : Complex.I * (↑((k:ℝ)*u - n*(2*π)) : ℂ) =
        (k:ℂ)*(Complex.I * (u:ℂ)) - n*(2*(π:ℂ)*Complex.I) := by
      push_cast
      ring
    rw [hsub, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I,div_one]
  rw [he]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  refine (mul_le_mul ha (by linarith [Real.pi_le_four] : 2*π ≤ 8) (by positivity)
    (by positivity)).trans (by norm_num)

lemma pow_diff {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ 1) (k : ℕ) :
    ‖w^k - z^k‖ ≤ k * ‖w-z‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul,
      show w^k*w-z^k*z = (w^k-z^k)*w + z^k*(w-z) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, hz, one_pow, one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hw).trans ih) le_rfl

lemma loss_nn {w : ℂ} (u : ℝ) (hw : ‖w‖ ≤ 1) : 0 ≤ 1 - (phase u * star w).re := by
  refine sub_nonneg.mpr ((Complex.re_le_norm _).trans ?_)
  rwa [norm_mul,phase_abs,norm_star,one_mul]

lemma loss_lift {u : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1)
    {k : ℕ} (hk : (k:ℝ) ≤ 10^12) (hz : ‖phase u ^ k - 1‖ ≤ 1/10^11) :
    1 - (w^k).re ≤ 2/10^11 + 10^38 * (1 - (phase u * star w).re) := by
  have hd : ‖w - phase u‖ ^ 2 ≤ 2 * (1 - (phase u * star w).re) := by
    have h' := pow_le_pow_left₀ (norm_nonneg _) hw 2
    have h1 := congrArg (fun a : ℝ => a ^ 2) (phase_abs u)
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at h' h1 ⊢
    simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.star_def,Complex.conj_re,
      Complex.conj_im]
    linarith
  have he : 1 - (w^k).re ≤ 10^12 * ‖w-phase u‖ + 1 / 10^11 := by
    rw [← Complex.one_re,← Complex.sub_re]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_sub_rev]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (phase u ^ k) _).trans (add_le_add ?_ hz)
    exact (pow_diff (phase_abs u) hw k).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  linarith only [hd,he,sq_nonneg (10^12 * ‖w-phase u‖ - 1 / 10^11),sq_nonneg ‖w-phase u‖]

lemma lift_cost {X : ℝ} (hx : 0 ≤ X)
    (hs : (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, 1/N p) ≤ 2 * log (log X))
    {q : G} {χ : Fn} {m : ℤ} (h : Twist q χ m)
    {t u : ℝ} {k : ℕ} (hk : 0 < k) (hk' : (k:ℝ) ≤ 10^12)
    (hz : ‖phase u ^ k - 1‖ ≤ 1/10^11)
    (hcost : B2.twistLoss X (F u) 0 χ m t ≤ (1 / 10^50) * log (log X))
    (hl : 0 ≤ log (log X)) :
    (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, (1 - (wave (fun z => χ z ^ k) (k*m) (k*t) p).re)/N p) ≤
      (0.001/100:ℝ)^2 * log (log X) := by
  have hsub : gPrimaryPrimes ⌊X⌋₊ ⊆ gPrimeBall ⌊X⌋₊ := by
    intro p hp
    obtain ⟨hp, he⟩ := mem_gPrimaryPrimes.mp hp
    exact mem_gPrimeBall.mpr ⟨hp.2,he⟩
  calc
    _ ≤ 2/10^11 * (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, 1/N p) + 10^38 *
        (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, (1 - (phase u * star (wave χ m t p)).re)/N p) := by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      refine sum_le_sum ?_
      intro p _
      rw [lift_wave χ m t p hk, ←mul_div_assoc,←mul_div_assoc,mul_one,←add_div]
      exact div_le_div_of_nonneg_right (loss_lift (wave_bound h t p) hk' hz) (N_nn p)
    _ ≤ 2/10^11 * (2 * log (log X)) + 10^38 *
        (∑ p ∈ gPrimeBall ⌊X⌋₊, (1 - (phase u * star (wave χ m t p)).re)/N p) := by
      refine add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num))
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub ?_) (by positivity))
      intro p _ _
      exact div_nonneg (loss_nn u (wave_bound h t p)) (N_nn p)
    _ ≤ _ := by
      rw [phase_loss u χ m t X hx] at hcost
      linarith only [hcost,hl]

end Repel
end Aj05Aux
end
end

section
open Finset Real Filter GaussianChen GaussDisk As05
open scoped Classical ComplexConjugate
noncomputable section
namespace Aj05Aux
namespace Repel

lemma lifted_freq {X Y : ℝ} (m : ℤ) (t : ℝ) (hm : (|m|:ℝ) ≤ X) (ht : |t| ≤ X)
    (hx : 3*10^12 ≤ X) (hl : 1 ≤ log X) (he : 2 ≤ log X ^ (0.003995:ℝ))
    (hy : exp (log X ^ (1-0.001:ℝ)) ≤ Y) {k : ℕ} (hk : (k:ℝ) ≤ 10^12) :
    ‖freq (k*m) (k*t)‖ ≤ exp ((log Y)^(1.005:ℝ)) := by
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < log X := by linarith
  have hl' := log_le_log (exp_pos _) hy
  rw [log_exp] at hl'
  have h₁ : 2 * log X ≤ (log Y)^(1.005:ℝ) := by
    refine (mul_le_mul_of_nonneg_right he hl0.le).trans ?_
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hl' (by norm_num : (0:ℝ) ≤ 1.005))
    rw [← Real.rpow_mul hl0.le,show (1-0.001:ℝ)*1.005 = 0.003995+1 by norm_num,
      Real.rpow_add hl0,Real.rpow_one]
  refine le_trans ?_ (exp_le_exp.mpr h₁)
  rw [two_mul, exp_add, exp_log hx0]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_intCast, Complex.norm_I, mul_one,abs_mul,Int.cast_mul,Int.cast_natCast,
    abs_mul, Nat.abs_cast, Complex.norm_ofNat]
  have hm' : (k:ℝ)*(|m|:ℝ) ≤ 10^12 * X := mul_le_mul hk hm (abs_nonneg _) (by positivity)
  have ht' : (k:ℝ)*|t| ≤ 10^12 * X := mul_le_mul hk ht (abs_nonneg _) (by positivity)
  linarith only [hm',ht',mul_le_mul_of_nonneg_right hx hx0.le]

lemma skip_small {q : G} {χ : Fn} {m : ℤ} {t X Y : ℝ}
    (h : Twist q χ m) (hq : N q ≤ log X) (hm : (|m|:ℝ) ≤ X) (ht : |t| ≤ X)
    (ht' : ¬ (m = 0 ∧ |t| ≤ log X ^ 10))
    (hx : 3*10^12 ≤ X) (hl : 1 ≤ log X) (he : 2 ≤ log X ^ (0.003995:ℝ))
    (hy : exp (log X ^ (1-0.001:ℝ)) ≤ Y) (hy' : Y ≤ X)
    (hM : AsMiddleAt Y) (hH : AsHighAt Y) {k : ℕ} (hk : 0 < k) (hk' : (k:ℝ) ≤ 10^12) :
    ‖∑ z ∈ (disk Y).erase 0, wave (fun z => χ z ^ k) (k*m) (k*t) z‖ <
      Y / log X ^ 2 := by
  obtain ⟨ha,_,hc,hd⟩ := range_comp (by linarith : 6 ≤ X) hl he hy hy'
  refine lt_of_lt_of_le ?_ hd
  rcases le_total ‖freq (k*m) (k*t)‖ (Y^(1/4:ℝ)) with hm'|hm'
  · refine hM q _ _ _ (lift_twist h hk) (hq.trans ha) hm' ?_
    by_cases h0 : m = 0
    · right
      have hg : log X^10 < |t| := lt_of_not_ge (fun hle => ht' ⟨h0,hle⟩)
      rw [abs_mul,Nat.abs_cast]
      exact (hc.trans hg.le).trans (le_mul_of_one_le_left (abs_nonneg t)
        (by exact_mod_cast (show 1 ≤ k by omega)))
    · exact Or.inl (mul_ne_zero (by exact_mod_cast hk.ne') h0)
  · exact hH q _ _ _ (lift_twist h hk) (hq.trans ha) hm' (lifted_freq m t hm ht hx hl he hy hk')

theorem big :
    ∀ᶠ X : ℝ in atTop, ∀ (q : G) (χ : Fn) (m : ℤ) (t u : ℝ),
      Twist q χ m → N q ≤ log X → (|m|:ℝ) ≤ X → |t| ≤ X →
      ¬ (m = 0 ∧ |t| ≤ log X ^ 10) →
      (1/10^50) * log (log X) ≤ B2.twistLoss X (F u) 0 χ m t := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (As05.medium.and As05.high)
  have hh := asLarge (by norm_num : (0:ℝ) < 0.001) (by norm_num)
  have ht := tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1-0.001)).comp tendsto_log_atTop)
  have he := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.003995)).comp tendsto_log_atTop
  filter_upwards [p_mass,hh,ht.eventually (eventually_ge_atTop T),
    he.eventually (eventually_ge_atTop 2),eventually_ge_atTop (3*10^12:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hs hh' hT' he' hx hl
  intro q χ m t u h hq hm ht' hu
  obtain ⟨k,hk,hk',hz⟩ := near u
  by_contra! hbad
  have hc := lift_cost (by linarith : 0 ≤ X) hs h hk hk' hz hbad.le (log_nonneg hl)
  have hw := lift_twist h hk
  obtain ⟨Y,hy,hy',hY⟩ := hh' _ (wave_bound hw (k*t)) (wave_mul hw (k*t))
    (fun _ hu => wave_units hw (k*t) hu) hc
  obtain ⟨hM,hH⟩ := hT Y (le_trans hT' hy)
  exact hY.not_gt (skip_small h hq hm ht' hu hx hl he' hy hy' hM hH hk hk')

end Repel
end Aj05Aux
end
end

section
open Finset Real Filter GaussianChen GaussDisk As05 As05.Radial
open scoped Classical ComplexConjugate
noncomputable section
namespace Aj05Aux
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
end Aj05Aux
end
end

section
open Finset Real Filter GaussianChen GaussDisk As05
open scoped Classical
noncomputable section
namespace Aj05Aux
namespace Repel

lemma chord_lower {u : ℝ} (hu : |u| ≤ π) :
    |u|/2 ≤ ‖phase u - 1‖ := by
  rw [phase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]
  have hv : |u/2| ≤ π/2 := by rw [abs_div,Nat.abs_ofNat]; gcongr
  have he : (1:ℝ)/2 ≤ 2/π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]
  have hi := (mul_le_mul_of_nonneg_right he (abs_nonneg (u/2))).trans (Real.mul_abs_le_abs_sin hv)
  rw [abs_div,Nat.abs_ofNat] at hi
  linarith

lemma gap_lower {L u : ℝ} (hl : 1 ≤ log L) (hl' : 4 * log L ≤ L)
    (hu : |u| ≤ π) (hs : (log L)^(-3/8:ℝ) ≤ |u|) :
    1/L ≤ gap u ∧ (log L)^(1/4:ℝ) ≤ 4*gap u * log L := by
  have hL : 0 < L := by linarith
  have hV : 0 < log L := by linarith
  have hv : (log L)^(1/4:ℝ) ≤ 4*gap u * log L := by
    have h := pow_le_pow_left₀ (by positivity) ((div_le_div_of_nonneg_right hs
      (by norm_num : (0:ℝ) ≤ 2)).trans (chord_lower hu)) 2
    rw [div_pow,← Real.rpow_mul_natCast hV.le] at h
    have ht := mul_le_mul_of_nonneg_right h hV.le
    rw [div_mul_eq_mul_div,← Real.rpow_add_one hV.ne',
      show (-3/8:ℝ) * ↑(2:ℕ) + 1 = 1/4 by norm_num] at ht
    unfold gap
    linarith
  refine ⟨(div_le_iff₀ hL).mpr ?_,hv⟩
  have hq := (Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/4)).trans hv
  linarith only [hq,mul_le_mul_of_nonneg_left hl' (show 0 ≤ gap u by unfold gap;positivity)]

lemma eventually_gap : ∀ᶠ X : ℝ in atTop, 4 * log (log X) ≤ log X := by
  have h := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<1/4)
  filter_upwards [tendsto_log_atTop.eventually h,tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with X hb hl
  simp only [Real.rpow_one,Real.norm_of_nonneg (log_nonneg hl),
    Real.norm_of_nonneg (zero_le_one.trans hl)] at hb
  linarith

end Repel
open Repel

theorem distance :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ u : ℝ, |u| ≤ π →
      (V X)^(-3/8:ℝ) ≤ |u| →
      c * V X ^ (1/4:ℝ) ≤ D X (log X) X X (F u) 0 := by
  refine ⟨1/10^50,by positivity,?_⟩
  have ht : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually Repel.big,ht.eventually Repel.low,
    ht.eventually eventually_gap, (tendsto_log_atTop.comp (tendsto_log_atTop.comp ht)).eventually
      (eventually_ge_atTop 1)] with X hbig hlow hl' hl u hu hs
  have hx0 : 0 ≤ (X:ℝ) := by positivity
  change 1 ≤ log (log X) at hl
  obtain ⟨hg,hg'⟩ := gap_lower hl hl' hu hs
  unfold V
  apply le_csInf
  · refine ⟨_,1,(fun _ => 1),0,0,by simp,by simpa using (show 1 ≤ log X by linarith),by simp [hx0],by simp [hx0],
      fun _ _ _ => rfl,fun _ _ => by simp,fun z hz => ?_,fun u _ => by simp,rfl⟩
    exact (hz isCoprime_one_right).elim
  rintro _ ⟨q,χ,m,t,hq₁,hq₂,hm,ht',hper,hmul,hvan,hunit,rfl⟩
  have h : Twist q χ m := ⟨fun h => by norm_num [h] at hq₁,hper,hmul,hvan,hunit⟩
  by_cases hf : m = 0 ∧ |t| ≤ log X ^ 10
  · obtain ⟨rfl,hf⟩ := hf
    have hn := Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/4)
    linarith only [hlow q χ t u hg h hq₂ hf,hg',hn]
  · exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hl
      (by norm_num : (1:ℝ)/4 ≤ 1)) (by positivity)) (hbig q χ m t u h hq₂ hm ht' hf)

end Aj05Aux
end
end

section
open Finset Real Filter GaussianChen GaussDisk Aj05Aux
open scoped Classical
noncomputable section
namespace Aj05
namespace Large

open As05 Aj05Aux.Repel

lemma joint_gap {L u : ℝ} (hl : 1 ≤ log L) (hl' : 4 * log L ≤ L)
    (hu : |u| ≤ π) (hs : (log L)^(-7/16:ℝ) ≤ |u|) :
    1/L ≤ gap u ∧ (log L)^(1/8:ℝ) ≤ 4*gap u * log L := by
  have hL : 0 < L := by linarith
  have hV : 0 < log L := by linarith
  have hv : (log L)^(1/8:ℝ) ≤ 4*gap u * log L := by
    have h := pow_le_pow_left₀ (by positivity) ((div_le_div_of_nonneg_right hs
      (by norm_num : (0:ℝ) ≤ 2)).trans (chord_lower hu)) 2
    rw [div_pow,← Real.rpow_mul_natCast hV.le] at h
    have ht := mul_le_mul_of_nonneg_right h hV.le
    rw [div_mul_eq_mul_div,← Real.rpow_add_one hV.ne',
      show (-7/16:ℝ) * ↑(2:ℕ) + 1 = 1/8 by norm_num] at ht
    unfold gap
    linarith
  refine ⟨(div_le_iff₀ hL).mpr ?_,hv⟩
  have hq := (Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/8)).trans hv
  linarith only [hq,mul_le_mul_of_nonneg_left hl' (show 0 ≤ gap u by unfold gap;positivity)]

theorem lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ u : ℝ, |u| ≤ π →
      (V X)^(-7/16:ℝ) ≤ |u| →
      c * V X ^ (1/8:ℝ) ≤ D X (log X) X X (F u) 0 := by
  refine ⟨1/10^50,by positivity,?_⟩
  have ht : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually Repel.big,ht.eventually Repel.low,
    ht.eventually eventually_gap, (tendsto_log_atTop.comp (tendsto_log_atTop.comp ht)).eventually
      (eventually_ge_atTop 1)] with X hbig hlow hl' hl u hu hs
  have hx0 : 0 ≤ (X:ℝ) := by positivity
  change 1 ≤ log (log X) at hl
  obtain ⟨hg,hg'⟩ := joint_gap hl hl' hu hs
  unfold V
  apply le_csInf
  · refine ⟨_,1,(fun _ => 1),0,0,by simp,by simpa using (show 1 ≤ log X by linarith),by simp [hx0],by simp [hx0],
      fun _ _ _ => rfl,fun _ _ => by simp,fun z hz => ?_,fun u _ => by simp,rfl⟩
    exact (hz isCoprime_one_right).elim
  rintro _ ⟨q,χ,m,t,hq₁,hq₂,hm,ht',hper,hmul,hvan,hunit,rfl⟩
  have h : Twist q χ m := ⟨fun h => by norm_num [h] at hq₁,hper,hmul,hvan,hunit⟩
  by_cases hf : m = 0 ∧ |t| ≤ log X ^ 10
  · obtain ⟨rfl,hf⟩ := hf
    have hn := Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/8)
    linarith only [hlow q χ t u hg h hq₂ hf,hg',hn]
  · exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hl
      (by norm_num : (1:ℝ)/8 ≤ 1)) (by positivity)) (hbig q χ m t u h hq₂ hm ht' hf)

lemma large_scales {c v l d : ℝ} (_hc : 0 < c) (hv : 1 ≤ v) (hl : 1 ≤ l)
    (he : log l = v) (hd : c*v^(1/8:ℝ) ≤ d)
    (hlog : log v ≤ (min (1/200000:ℝ) (c/40)*b/2)*v^(1/8:ℝ)) :
    v ^ (2/b) ≤ min (l^(1/200000:ℝ)) (exp (d/40)) := by
  have hv0 : 0 < v := by linarith
  have hl0 : 0 < l := by linarith
  have hb := b_pos
  have hu : log v * (2/b) ≤ min (1/200000:ℝ) (c/40)*v^(1/8:ℝ) := by
    rw [←mul_div_assoc,div_le_iff₀ hb]
    linarith only [hlog]
  have hlow := hu.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hhigh := hu.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  rw [Real.rpow_def_of_pos hv0,Real.rpow_def_of_pos hl0,he]
  refine le_min (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
  · linarith only [hlow,Real.rpow_le_self_of_one_le hv (by norm_num : (1/8:ℝ)≤1)]
  · linarith only [hhigh,hd]

lemma large_log (c : ℝ) (hc : 0<c) :
    ∀ᶠ X : ℕ in atTop, log (V X) ≤ min (1/200000:ℝ) (c/40)*b/2*(V X)^(1/8:ℝ) := by
  have hV : Tendsto V atTop atTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hb := b_pos
  have hpos : 0 < min (1/200000:ℝ) (c/40)*b/2 := by positivity
  filter_upwards [hV.eventually (eventually_ge_atTop 1),
    hV.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/8)).bound hpos)]
    with X hX h
  have hv : 0 < V X := by linarith
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (V X)^(1/8:ℝ))] at h
  exact (le_norm_self _).trans h

end Large
end Aj05
end
end
