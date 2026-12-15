import Mathlib
import Conjectures.Goldbach.Ms01RamareMarkedReplacementAndShiftedBijection
import Conjectures.Goldbach.Ogp12DiagonalWeighted.Progressions

-- Conditional reduction for L-goldbach-ogp01-maass, adapted from worker 9834.
-- The MaassMode proofs adapt workers 3235 and 6185.
-- Ramare through Reduction adapt worker 6961.
-- The square estimate, error splitting, threshold, and final bridge are by worker 9834.

-- MaassSecondMoment
section
-- Mode and normalization adapted from astra_gb_ogp01_maass_6185.

noncomputable section
namespace MaassMode

def e (x : ℝ) : ℂ := Complex.exp (-(x : ℂ) * (2 * Real.pi * Complex.I))
lemma e_cont : Continuous e := by
  exact Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.mul continuous_const)
lemma e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simp only [e, Complex.ofReal_add, neg_add, add_mul, Complex.exp_add]
lemma e_nat (j : ℕ) : e j = 1 := by
  simp [e, neg_mul, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I]
lemma e_root (k : ℕ) (hk : 1 < k) : e (1/(k:ℝ)) ≠ 1 := by
  have h := (Complex.isPrimitiveRoot_exp k (by omega)).ne_one hk
  rw [e, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    neg_mul, one_div, inv_mul_eq_div, Complex.exp_neg]
  exact fun he => h (inv_eq_one.mp he)

def mode (F : ℝ → ℂ) (n : ℕ) := ∫ x in (0:ℝ)..1, e (n*x) * F x
def row (F : ℝ → ℂ) (d : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range d, F ((x+j)/d)

lemma row_periodic (F : ℝ → ℂ) (h : Function.Periodic F 1) (d : ℕ) (hd : 0 < d) :
    Function.Periodic (row F d) 1 := by
  intro x
  let T := fun j : ℕ => F ((x+j)/d)
  have ha : row F d (x+1) = ∑ j ∈ Finset.range d, T (j+1) := by
    apply Finset.sum_congr rfl
    intro j _
    simp [T, add_comm, add_left_comm]
  have hb : T d = T 0 := by
    simp [T, add_div, div_self (show (d:ℝ) ≠ 0 by positivity), h (x/d)]
  have he := Finset.sum_range_succ' T d
  rw [Finset.sum_range_succ, hb] at he
  rw [ha]
  exact (add_right_cancel he).symm

lemma mode_vanish (F : ℝ → ℂ) (h : Function.Periodic F 1) (k : ℕ) (hk : 1 < k) :
    mode (fun x => F (k*x)) 1 = 0 := by
  let G := fun x : ℝ => e x * F (k*x)
  let t := 1/(k:ℝ)
  have ht : (k:ℝ)*t = 1 := by unfold t; field_simp
  have hp : Function.Periodic G 1 := by
    intro x
    have he : e 1 = 1 := by simpa using e_nat 1
    simp only [G, e_add, he, mul_one, mul_add]
    rw [show F (k*x+k) = F (k*x) by simpa using h.nat_mul k (k*x)]
  have hs : (fun x => G (x+t)) = fun x => e t * G x := by
    funext x
    simp only [G, e_add, mul_add, ht, h (k*x)]
    ring
  have hi : e t * (∫ x in (0:ℝ)..1, G x) = 1 * (∫ x in (0:ℝ)..1, G x) := by
    rw [← intervalIntegral.integral_const_mul, ← hs, intervalIntegral.integral_comp_add_right,
      zero_add, add_comm 1 t, hp.intervalIntegral_add_eq t 0, zero_add, one_mul]
  have hv := (mul_eq_mul_right_iff.mp hi).resolve_left (e_root k hk)
  simpa [mode, G] using hv

lemma mode_row (F : ℝ → ℂ) (h : Continuous F) (d : ℕ) (hd : 0 < d) :
    mode (row F d) 1 = (d:ℂ) * mode F d := by
  let G := fun x : ℝ => e (d*x) * F x
  have hc : Continuous G := (e_cont.comp (continuous_const.mul continuous_id')).mul h
  have hd' : (d:ℝ) ≠ 0 := by positivity
  have he (x : ℝ) : e ((↑(1:ℕ):ℝ)*x) * row F d x =
      ∑ j ∈ Finset.range d, G (j/(d:ℝ)+x/d) := by
    rw [row, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [G, Nat.cast_one, one_mul]
    rw [show (j:ℝ)/d+x/d = (x+j)/d by ring, mul_div_cancel₀ _ hd', e_add, e_nat, mul_one]
  unfold mode
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (f := fun j : ℕ => fun x : ℝ => G (j/(d:ℝ)+x/d)) (fun j _ =>
    (hc.comp (continuous_const.add (continuous_id'.div_const _))).intervalIntegrable _ _)]
  have hu (j : ℕ) : (∫ x in (0:ℝ)..1, G (j/(d:ℝ)+x/d)) =
      (d:ℝ) • ∫ x in (j/(d:ℝ))..(↑(j+1:ℕ)/(d:ℝ)), G x := by
    rw [intervalIntegral.integral_comp_add_div G hd', zero_div, add_zero, Nat.cast_add,
      Nat.cast_one, add_div]
  simp_rw [hu]
  rw [← Finset.smul_sum, intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j : ℕ => j/(d:ℝ)) (fun j _ => hc.intervalIntegrable _ _)]
  simp [G, div_self hd', Complex.real_smul]

end MaassMode
end

noncomputable section
namespace MaassMode

lemma mode_sum (s : Finset ℕ) (c : ℕ → ℂ) (F : ℕ → ℝ → ℂ)
    (h : ∀ d ∈ s, Continuous (F d)) :
    mode (fun x => ∑ d ∈ s, c d * F d x) 1 = ∑ d ∈ s, c d * mode (F d) 1 := by
  unfold mode
  simp_rw [Nat.cast_one, one_mul, Finset.mul_sum, mul_left_comm (e _) (c _) _]
  rw [intervalIntegral.integral_finsetSum (f := fun d x => c d * (e x * F d x))
    (fun d hd => (continuous_const.mul (e_cont.mul (h d hd))).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul]

lemma mode_mul (c : ℂ) (F : ℝ → ℂ) : mode (fun x => c * F x) 1 = c * mode F 1 := by
  unfold mode
  simp_rw [mul_left_comm (e _) c _, intervalIntegral.integral_const_mul]

lemma row_cont {F : ℝ → ℂ} (h : Continuous F) (d k : ℕ) :
    Continuous (fun x : ℝ => row F d (k*x)) := by
  unfold row
  apply continuous_finsetSum
  intro j _
  exact h.comp (((continuous_const.mul continuous_id').add continuous_const).div_const _)

def horizontal (f : ℂ → ℂ) (z : ℂ) (x : ℝ) := f (z+x)

set_option maxHeartbeats 800000 in
theorem normalization (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℂ → ℂ) (a : ℕ → ℂ)
    (hf : ContinuousOn f {z : ℂ | 0 < z.im})
    (hmod : ∀ u v w d : ℤ, u*d-v*w=1 →
      ((N : ℤ) ∣ w → ∀ z : ℂ, 0 < z.im → f ((u*z+v)/(w*z+d)) = χ (d : ZMod N)*f z) ∧
      ∀ s : ℕ, ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im → z.im^s * ‖f ((u*z+v)/(w*z+d))‖ ≤ C)
    (hH : ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, 0 < z.im →
      Real.sqrt n * a n * f z = ∑ d ∈ n.divisors, χ (n/d : ℕ) * ∑ j ∈ Finset.range d, f (((n/d : ℕ) : ℂ)*z/d+(j : ℂ)/d))
    (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : 0 < z.im) :
    Real.sqrt n * a n * mode (horizontal f z) 1 = n * mode (horizontal f (z/n)) n := by
  have hp (w : ℂ) (hw : 0 < w.im) : Function.Periodic (horizontal f w) 1 := by
    intro x
    have ht := (hmod 1 1 0 1 (by norm_num)).1 (dvd_zero _) (w+x) (by simpa using hw)
    simpa [horizontal, add_assoc] using ht
  have hc (w : ℂ) (hw : 0 < w.im) : Continuous (horizontal f w) := by
    exact hf.comp_continuous (continuous_const.add Complex.continuous_ofReal)
      (fun x => by simpa using hw)
  let k := fun d => n / d
  let w := fun d : ℕ => (k d : ℂ) * z / d
  let F := fun d => horizontal f (w d)
  let G := fun d => fun x : ℝ => row (F d) d (k d*x)
  have hw (d : ℕ) (hd : d ∈ n.divisors) : 0 < (w d).im := by
    have hd' := Nat.pos_of_mem_divisors hd
    have hk : 0 < k d := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)) hd'
    rw [show w d = (k d : ℂ) * z / ((d:ℝ):ℂ) by simp [w], Complex.div_ofReal_im]
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    positivity
  have hi : (fun x => (Real.sqrt n : ℂ) * a n * horizontal f z x) =
      (fun x => ∑ d ∈ n.divisors, χ (n/d : ℕ) * G d x) := by
    funext x
    rw [horizontal, hH n hn _ (by simpa using hz)]
    apply Finset.sum_congr rfl
    intro d _
    apply congrArg (_ * ·)
    apply Finset.sum_congr rfl
    intro j _
    unfold F horizontal w k
    apply congrArg f
    push_cast
    ring
  rw [← mode_mul, hi, mode_sum n.divisors (fun d => χ (n/d : ℕ)) G
    (fun d hd => row_cont (hc _ (hw d hd)) d (k d))]
  rw [Finset.sum_eq_single_of_mem n (Nat.mem_divisors_self n hn.ne')]
  · have hw' : w n = z / n := by simp [w, k, Nat.div_self hn]
    have hc' := hc (w n) (hw n (Nat.mem_divisors_self n hn.ne'))
    rw [hw'] at hc'
    simpa [G, F, hw', k, Nat.div_self hn] using mode_row _ hc' n hn
  · intro d hd hne
    have hd' := Nat.pos_of_mem_divisors hd
    have hk : 1 < k d := by
      have hmul : k d * d = n := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
      by_contra! h
      interval_cases k d <;> simp_all
    rw [show mode (G d) 1 = 0 from mode_vanish _ (row_periodic _ (hp _ (hw d hd)) d hd') _ hk,
      mul_zero]

end MaassMode
end

noncomputable section
namespace MaassMode
open scoped Modular MatrixGroups Topology
open UpperHalfPlane ModularGroup Filter Asymptotics
variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}
def ModLaw (χ : DirichletCharacter ℂ N) (f : ℂ → ℂ) : Prop :=
    ∀ u v w d : ℤ, u*d-v*w=1 →
      ((N : ℤ) ∣ w → ∀ z : ℂ, 0 < z.im → f ((u*z+v)/(w*z+d)) = χ (d : ZMod N)*f z) ∧
      ∀ s : ℕ, ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im → z.im^s * ‖f ((u*z+v)/(w*z+d))‖ ≤ C
def Eigen (χ : DirichletCharacter ℂ N) (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
    ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, 0 < z.im →
      Real.sqrt n * a n * f z = ∑ d ∈ n.divisors, χ (n/d : ℕ) * ∑ j ∈ Finset.range d, f (((n/d : ℕ) : ℂ)*z/d+(j : ℂ)/d)

lemma globalBound (hN : 0 < N) (hc : ContinuousOn f {z : ℂ | 0 < z.im})
    (hm : ModLaw χ f) : ∃ M : ℝ, ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ M := by
  let : NeZero N := ⟨hN.ne'⟩
  let F : ℍ → ℂ := fun z => f z
  have hF : Continuous F := hc.comp_continuous continuous_coe fun z => z.im_pos
  have act (g : SL(2,ℤ)) (z : ℍ) : F (g • z) =
      f ((g 0 0 * (z : ℂ) + g 0 1) / (g 1 0 * (z : ℂ) + g 1 1)) := by
    unfold F
    rw [sl_moeb, coe_smul_of_det_pos (by simp)]
    simp [num, denom]
  have det (g : SL(2,ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  have hinf (g : SL(2,ℤ)) : (fun z : ℍ => F (g • z)) =O[atImInfty] fun z => z.im ^ (0:ℝ) := by
    obtain ⟨C,hC⟩ := (hm _ _ _ _ (det g)).2 0
    refine ⟨C, ?_⟩
    rw [isBigOWith_iff, atImInfty, eventually_comap, eventually_atTop]
    refine ⟨1, fun y hy z hz => ?_⟩
    rw [act, Real.rpow_zero, norm_one, mul_one]
    simpa using hC z (hz.symm ▸ hy : 1 ≤ z.im)
  have inv (g : SL(2,ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma N) (z : ℍ) :
      F (g • z) = F z := by
    obtain ⟨_,_,hw,hd⟩ := CongruenceSubgroup.Gamma_mem.mp hg
    rw [act, (hm _ _ _ _ (det g)).1 (by rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd]) _ z.im_pos,
      hd, map_one, one_mul]
  obtain ⟨M,hM⟩ := exists_bound_of_subgroup_invariant_of_isBigO hF le_rfl hinf inv
  exact ⟨M, fun z hz => by simpa [F] using hM ⟨z,hz⟩⟩
end MaassMode
end

noncomputable section
namespace MaassMode
variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ}
lemma nonconstant (hN : 0 < N) (hm : ModLaw χ f) (hn : ∃ z, 0 < z.im ∧ f z ≠ 0)
    (hc : ∀ z : ℂ, 0 < z.im → ∀ x : ℝ, f (z+x) = f z) : False := by
  obtain ⟨z,hz,hf⟩ := hn
  have hnz := norm_pos_iff.mpr hf
  obtain ⟨C,hC⟩ := (hm 0 (-1) 1 0 (by norm_num)).2 1
  obtain ⟨B,hB⟩ := exists_gt (max (max 1 z.im) (C * z.im / ‖f z‖))
  have hb := (max_lt_iff.mp hB).1
  have hb1 := (max_lt_iff.mp hb).1
  have hb2 := (max_lt_iff.mp hb).2
  have hb3 := (div_lt_iff₀ hnz).mp (max_lt_iff.mp hB).2
  let t := z + (((B-1)/N - z.re : ℝ) : ℂ)
  have htim : t.im = z.im := by simp [t]
  let d := (N:ℂ)*t+1
  have hd : d.re = B := by
    have hne : (N:ℝ) ≠ 0 := by positivity
    simp [d,t,mul_div_cancel₀ _ hne]
  have hdi : d.im = N*z.im := by simp [d,htim]
  have hdq : B ≤ Complex.normSq d := by
    rw [Complex.normSq_apply, hd]
    nlinarith [sq_nonneg d.im]
  have hdp : 0 < Complex.normSq d := by linarith
  let w := t/d
  have hw : w.im = z.im / Complex.normSq d := by
    have htr : d.re = N*t.re+1 := by simp [d]
    rw [show w = t/d from rfl, Complex.div_im, htim,htr,hdi]
    ring
  have hwp : 0 < w.im := hw.symm ▸ div_pos hz hdp
  have hw1 : 1 ≤ 1 / w.im := by
    rw [one_le_div hwp, hw, div_le_iff₀ hdp]
    linarith
  have he : f w = f z := by
    have h := (hm 1 0 N 1 (by ring)).1 (dvd_refl _) t (by rwa [htim])
    have hx : f t = f z := hc z hz _
    simpa [w,d,hx] using h
  let u := Complex.I * ((1/w.im : ℝ) : ℂ)
  have hu : u.im = 1/w.im := by simp [u]
  have huu : -1 / u = w + ((-w.re : ℝ) : ℂ) := by
    rw [neg_div,one_div,show u = Complex.I * ((1/w.im : ℝ) : ℂ) from rfl,mul_inv]
    apply Complex.ext <;> simp
  have h := hC u (by rwa [hu])
  simp only [Int.cast_zero,zero_mul,Int.cast_neg,Int.cast_one,zero_add,one_mul, add_zero,pow_one,hu,huu,hc w hwp,he] at h
  rw [hw, div_div_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_iff₀ hz] at h
  exact (not_lt_of_ge h) (hb3.trans_le (mul_le_mul_of_nonneg_right hdq hnz.le))
end MaassMode
end

noncomputable section
namespace MaassMode
open scoped ComplexConjugate
open MeasureTheory
lemma natMode (F : ℝ → ℂ) (n : ℕ) :
    fourierCoeffOn (show (0:ℝ) < 1 by norm_num) F n = mode F n := by
  rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [fourier_coe_apply, smul_eq_mul, e]
  push_cast
  congr 2
  ring

lemma bessel {F : ℝ → ℂ} (hc : Continuous F) {M : ℝ} (hb : ∀ x, ‖F x‖ ≤ M)
    (s : Finset ℕ) : ∑ n ∈ s, ‖mode F n‖^2 ≤ M^2 := by
  have hp : MemLp F 2 (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    MemLp.of_bound hc.aestronglyMeasurable M (Filter.Eventually.of_forall hb)
  have hs := hasSum_sq_fourierCoeffOn (by norm_num) hp
  have hl := hs.summable.sum_le_tsum (s.image (Nat.cast : ℕ → ℤ)) (by intros; exact sq_nonneg _)
  rw [hs.tsum_eq, Finset.sum_image (by exact Nat.cast_injective.injOn)] at hl
  simp only [natMode, sub_zero, inv_one, one_smul] at hl
  refine hl.trans ?_
  have hi := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0:ℝ) ≤ 1)
    ((hc.norm.pow 2).intervalIntegrable _ _) (intervalIntegrable_const (c := M^2))
    (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)
  simpa using hi

lemma constant_of_vanish {F : ℝ → ℂ} (hc : Continuous F) (hp : Function.Periodic F 1)
    (hpos : ∀ n : ℕ, 0 < n → mode F n = 0)
    (hneg : ∀ n : ℕ, 0 < n → mode (fun x => conj (F x)) n = 0)
    (x : ℝ) : F x = F 0 := by
  let G : C(AddCircle (1:ℝ), ℂ) := ⟨hp.lift, by
    exact (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hc⟩
  have ge (t : ℝ) : G t = F t := hp.lift_coe t
  have eq (i : ℤ) : fourierCoeff G i =
      ∫ t in (0:ℝ)..1, fourier (-i) (t : AddCircle (1:ℝ)) * F t := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0]
    simp only [div_one, one_smul, zero_add, ge, smul_eq_mul]
  have hv (i : ℤ) (hi : i ≠ 0) : fourierCoeff G i = 0 := by
    rcases lt_or_gt_of_ne hi with hl | hl
    · obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hl.le)
      have en : i = -(n : ℤ) := by omega
      rw [en, eq, neg_neg]
      have h := congrArg (conj : ℂ → ℂ) (hneg n (by omega))
      rw [← natMode, fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul,
        intervalIntegral.integral_of_le zero_le_one, ← integral_conj] at h
      simp only [smul_eq_mul, fourier_neg, map_mul, starRingEnd_self_apply, map_zero] at h
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact h
    · obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le hl.le
      rw [hn,eq]
      have h := hpos n (by omega)
      rw [← natMode, fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul] at h
      exact h
  have aux (t : ℝ) : F t = fourierCoeff G 0 := by
    have h := has_pointwise_sum_fourier_series_of_summable (f := G) (hasSum_single 0 hv).summable t
    rw [ge] at h
    simpa only [fourier_zero, smul_eq_mul, mul_one] using h.unique
      (hasSum_single 0 (fun j hj => by rw [hv j hj, zero_smul]))
  exact (aux x).trans (aux 0).symm
end MaassMode
end

noncomputable section
namespace MaassMode
open scoped ComplexConjugate
variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}
lemma conjugate (hm : ModLaw χ f) (he : Eigen χ f a) :
    ModLaw (star χ) (fun z => conj (f z)) ∧
    Eigen (star χ) (fun z => conj (f z)) (fun n => conj (a n)) := by
  have hmc : ModLaw (star χ) (fun z => conj (f z)) := by
    intro u v w d h
    constructor
    · intro hN' z hp
      dsimp only
      rw [(hm u v w d h).1 hN' z hp,map_mul,MulChar.star_apply]
      rfl
    · intro s
      simpa only [Complex.norm_conj] using (hm u v w d h).2 s
  have hec : Eigen (star χ) (fun z => conj (f z)) (fun n => conj (a n)) := by
    intro n hn' z hp
    simpa only [map_mul, map_sum, Complex.conj_ofReal, MulChar.star_apply, Complex.star_def]
      using congrArg (conj : ℂ → ℂ) (he n hn' z hp)
  exact ⟨hmc, hec⟩
lemma first (hN : 0 < N) (hm : ModLaw χ f) (hn : ∃ z, 0 < z.im ∧ f z ≠ 0)
    (hc : ContinuousOn f {z : ℂ | 0 < z.im}) (he : Eigen χ f a)
    (hz : ∀ z : ℂ, 0 < z.im → mode (horizontal f z) 1 = 0)
    (hw : ∀ z : ℂ, 0 < z.im → mode (horizontal (fun u => conj (f u)) z) 1 = 0) : False := by
  have vanish {ψ : DirichletCharacter ℂ N} {F : ℂ → ℂ} {A : ℕ → ℂ}
      (hM : ModLaw ψ F) (hC : ContinuousOn F {z : ℂ | 0 < z.im}) (hE : Eigen ψ F A)
      (hZ : ∀ z : ℂ, 0 < z.im → mode (horizontal F z) 1 = 0)
      (z : ℂ) (hp : 0 < z.im) (n : ℕ) (h : 0 < n) : mode (horizontal F z) n = 0 := by
    have hnp : (n:ℂ) ≠ 0 := by exact_mod_cast h.ne'
    have hq : 0 < ((n:ℂ)*z).im := by simp; positivity
    have hh := normalization N ψ F A hC hM hE n h _ hq
    rw [hZ _ hq, mul_zero, mul_div_cancel_left₀ _ hnp] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hnp
  obtain ⟨hmc,hec⟩ := conjugate hm he
  apply nonconstant hN hm hn
  intro z hp x
  have hper : Function.Periodic (horizontal f z) 1 := by
    intro y
    have ht := (hm 1 1 0 1 (by norm_num)).1 (dvd_zero _) (z+y) (by simpa using hp)
    simpa [horizontal, add_assoc] using ht
  have cont : Continuous (horizontal f z) :=
    hc.comp_continuous (continuous_const.add Complex.continuous_ofReal) (fun y => by simpa using hp)
  simpa [horizontal] using constant_of_vanish cont hper (vanish hm hc he hz z hp)
    (vanish hmc (Complex.continuous_conj.comp_continuousOn hc) hec hw z hp) x
end MaassMode
end

noncomputable section
namespace MaassMode
open scoped Topology
open Filter
variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}
lemma window (hc : ContinuousOn f {z : ℂ | 0 < z.im}) {z : ℂ} (hz : 0 < z.im)
    (hne : mode (horizontal f z) 1 ≠ 0) :
    ∃ r c : ℝ, 0 < r ∧ r < 1 ∧ 0 < c ∧
      ∀ t : ℝ, r ≤ t → t ≤ 1 → c ≤ ‖mode (horizontal f (t*z)) 1‖ := by
  let F := fun t : ℝ => mode (horizontal f ((max (1/2:ℝ) t : ℝ) * z)) 1
  have hF : Continuous F := by
    unfold F mode horizontal
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_const
    apply Continuous.mul
    · apply e_cont.comp
      fun_prop
    · apply hc.comp_continuous
      · fun_prop
      · intro x
        simp only [Set.mem_ofPred, Complex.add_im, Complex.ofReal_im, add_zero,
          Complex.mul_im, Complex.ofReal_re, zero_mul]
        exact mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)) hz
  have h1 : 0 < ‖F 1‖ := by simpa only [F, max_eq_right (by norm_num : (1:ℝ)/2 ≤ 1), Complex.ofReal_one, one_mul] using norm_pos_iff.mpr hne
  obtain ⟨c,hcp,hc1⟩ := exists_between h1
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (hF.norm.continuousAt.eventually (lt_mem_nhds hc1))
  refine ⟨max (1/2) (1-δ/2), c, by positivity, max_lt (by norm_num) (by linarith), hcp, ?_⟩
  intro t ht ht1
  obtain ⟨hl,hr⟩ := max_le_iff.mp ht
  have hdist : dist t 1 < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have h : c < ‖F t‖ := hd hdist
  simpa only [F, max_eq_right hl] using h.le

lemma block (hc : ContinuousOn f {z : ℂ | 0 < z.im}) (hm : ModLaw χ f) (he : Eigen χ f a)
    {z : ℂ} (hz : 0 < z.im) {M : ℝ} (hb : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ M)
    {r c : ℝ} (hwin : ∀ t : ℝ, r ≤ t → t ≤ 1 → c ≤ ‖mode (horizontal f (t*z)) 1‖)
    (hcp : 0 < c) {X : ℝ} (hX : 0 < X) (s : Finset ℕ)
    (hs : ∀ n ∈ s, 0 < n ∧ r*X ≤ n ∧ (n:ℝ) ≤ X) :
    (∑ n ∈ s, ‖a n‖^2) * c^2 ≤ X * M^2 := by
  let w := z / (X:ℂ)
  have hw : 0 < w.im := by rw [show w = _ from rfl, Complex.div_ofReal_im]; exact div_pos hz hX
  have hh : Continuous (horizontal f w) :=
    hc.comp_continuous (continuous_const.add Complex.continuous_ofReal) (fun y => by simpa using hw)
  have hbes := bessel hh (fun x => hb (w+x) (by simpa using hw)) s
  apply le_trans _ (mul_le_mul_of_nonneg_left hbes hX.le)
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum (fun n hn => ?_)
  obtain ⟨hnp,hl,hu⟩ := hs n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hnp
  have hn'' : (n:ℂ) ≠ 0 := by exact_mod_cast hnp.ne'
  have hq : 0 < ((n:ℂ)*w).im := by simp; positivity
  have hm1 := hwin (n/X) ((le_div_iff₀ hX).mpr hl) ((div_le_one hX).mpr hu)
  rw [show (((n:ℝ)/X : ℝ):ℂ)*z = (n:ℂ)*w by unfold w; push_cast; ring] at hm1
  have h := normalization N χ f a hc hm he n hnp _ hq
  rw [mul_div_cancel_left₀ _ hn''] at h
  have ht := congrArg (fun u : ℂ => ‖u‖^2) h
  simp only [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hn'.le] at ht
  calc
    _ ≤ ‖a n‖^2 * ‖mode (horizontal f (n*w)) 1‖^2 := by gcongr
    _ = n * ‖mode (horizontal f w) n‖^2 := by
      apply mul_left_cancel₀ hn'.ne'
      linear_combination ht
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (sq_nonneg _)
end MaassMode
end

noncomputable section
namespace MaassMode
open scoped ComplexConjugate
open Finset
variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}
def LinearSecond (a : ℕ → ℂ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 0 ≤ X → ∀ s : Finset ℕ,
    (∀ n ∈ s, 1 ≤ n ∧ (n:ℝ) ≤ X) → ∑ n ∈ s, ‖a n‖^2 ≤ K * X

lemma secondOfFirst (hN : 0 < N) (hm : ModLaw χ f)
    (hc : ContinuousOn f {z : ℂ | 0 < z.im}) (he : Eigen χ f a)
    {z : ℂ} (hz : 0 < z.im) (hne : mode (horizontal f z) 1 ≠ 0) : LinearSecond a := by
  obtain ⟨M,hb⟩ := globalBound hN hc hm
  obtain ⟨r,c,hr,hr',hc',hwin⟩ := window hc hz hne
  let D := M^2/c^2
  let K := (D+1)/(1-r)
  have hD : 0 ≤ D := by unfold D; positivity
  have hK : 0 < K := div_pos (by positivity) (by linarith)
  have hlin : K*r + D ≤ K := by
    have h : K*(1-r) = D+1 := div_mul_cancel₀ _ (by linarith)
    linarith
  have aux (m : ℕ) : ∀ s : Finset ℕ, (∀ n ∈ s, 1 ≤ n ∧ n ≤ m) →
      ∑ n ∈ s, ‖a n‖^2 ≤ K * m := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro s hs
      by_cases hm0 : m = 0
      · have hse : s = ∅ := eq_empty_of_forall_notMem fun n hn => by
          have := hs n hn
          omega
        simp [hse,hm0]
      have hmp : (0:ℝ) < m := by positivity
      let j := ⌊r*m⌋₊
      have hj : (j:ℝ) ≤ r*m := Nat.floor_le (by positivity)
      have hjm : j < m := by
        exact_mod_cast hj.trans_lt (mul_lt_of_lt_one_left hmp hr')
      rw [← sum_filter_add_sum_filter_not s (fun n => n ≤ j)]
      have hl := ih j hjm (s.filter (fun n => n ≤ j)) (fun n hn =>
        ⟨(hs n (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩)
      have hu := block hc hm he hz hb hwin hc' hmp (s.filter (fun n => ¬ n ≤ j))
        (fun n hn => by
          obtain ⟨hns,hnj⟩ := mem_filter.mp hn
          exact ⟨(hs n hns).1, (Nat.lt_of_floor_lt (lt_of_not_ge hnj)).le,
            by exact_mod_cast (hs n hns).2⟩)
      apply le_trans (add_le_add (hl.trans (mul_le_mul_of_nonneg_left hj hK.le))
        ((le_div_iff₀ (sq_pos_of_pos hc')).mpr hu))
      calc
        _ = (K*r + D)*m := by unfold D; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hlin hmp.le
  refine ⟨K, hK, fun X hX s hs => ?_⟩
  exact (aux ⌊X⌋₊ s (fun n hn => ⟨(hs n hn).1, Nat.le_floor (hs n hn).2⟩)).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hX) hK.le)

theorem second (hN : 0 < N) (hn : ∃ z, 0 < z.im ∧ f z ≠ 0)
    (hc : ContinuousOn f {z : ℂ | 0 < z.im}) (hm : ModLaw χ f) (he : Eigen χ f a) :
    LinearSecond a := by
  by_cases h : ∃ z : ℂ, 0 < z.im ∧ mode (horizontal f z) 1 ≠ 0
  · obtain ⟨z,hz,hs⟩ := h
    exact secondOfFirst hN hm hc he hz hs
  push Not at h
  obtain ⟨hmc,hec⟩ := conjugate hm he
  have h' : ∃ z : ℂ, 0 < z.im ∧ mode (horizontal (fun u => conj (f u)) z) 1 ≠ 0 := by
    by_contra! hw
    exact first hN hm hn hc he h hw
  obtain ⟨z,hz,hs⟩ := h'
  simpa only [LinearSecond, Complex.norm_conj] using secondOfFirst hN hmc
    (Complex.continuous_conj.comp_continuousOn hc) hec hz hs

end MaassMode
end
end

-- Moments
section
noncomputable section
namespace MaassMode
open Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
def weight (C : ℝ) (n : ℕ) := ∏ p ∈ n.primeFactors,
  ∏ j ∈ range (n.factorization p), (C+j)/(j+1 : ℝ)

lemma weight_le {C : ℝ} (hC : 1 ≤ C) {k : ℕ} (hk : C ≤ k + (1:ℝ)) {n : ℕ} (hn : 0 < n) :
    weight C n ≤ tau n ^ k := by
  have hc : 0 ≤ C := by linarith
  have localBound (m : ℕ) : (∏ j ∈ range m, (C+j)/(j+1 : ℝ)) ≤ ((m:ℝ)+1)^k := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hpos : (0:ℝ) < m+1 := by positivity
      have hfrac : (C+m)/(m+1:ℝ) ≤ (1+1/(m+1:ℝ))^k := by
        refine le_trans ?_ (one_add_mul_le_pow (a := 1/(m+1:ℝ))
          ((by norm_num : (-2:ℝ) ≤ 0).trans (by positivity)) k)
        rw [mul_one_div, div_le_iff₀ hpos]
        field_simp
        linarith
      rw [prod_range_succ]
      refine (mul_le_mul ih hfrac (by positivity) (by positivity)).trans_eq ?_
      rw [← mul_pow, mul_add, mul_one, mul_one_div_cancel hpos.ne', Nat.cast_succ]
  rw [tau, Nat.card_divisors hn.ne', Nat.cast_prod, ← prod_pow]
  apply prod_le_prod₀ (fun i _ => prod_nonneg (fun j _ => by positivity))
  intro p _
  simpa only [Nat.cast_add,Nat.cast_one] using localBound (n.factorization p)

def loss (C X : ℝ) : ℝ := (1 + Real.log (2*X)) ^ (2 ^ (⌈C-1⌉₊ * 4) : ℕ)
def shift (h : ℤ) (n : ℕ) := ((n : ℤ) + h).toNat

theorem weightFourth {C X : ℝ} (hC : 1 ≤ C) (hX : 1 ≤ X) {h : ℤ} (hh : |(h:ℝ)| ≤ X)
    {S : Finset ℕ} (hs : ∀ n ∈ S, (n:ℝ) ≤ X ∧ 0 < (n:ℤ)+h)
    {g : ℕ → ℂ} (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ weight C n) :
    ∑ n ∈ S, ‖g (shift h n)‖^4 ≤ 2*X * loss C X := by
  let k := ⌈C-1⌉₊
  have hk : C ≤ k + (1:ℝ) := by linarith [show C-1 ≤ k by exact Nat.le_ceil _]
  have hinj : Set.InjOn (shift h) S := by
    intro n hn m hm hnm
    have := (hs n hn).2
    have := (hs m hm).2
    unfold shift at hnm
    omega
  have him : S.image (shift h) ⊆ Icc 1 ⌊2*X⌋₊ := by
    intro m hmem
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hmem
    obtain ⟨hl,hr⟩ := hs n hn
    refine mem_Icc.mpr ⟨by unfold shift; omega, Nat.le_floor ?_⟩
    unfold shift
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hr.le, Int.cast_add, Int.cast_natCast]
    linarith [le_abs_self (h:ℝ)]
  calc
    _ = ∑ m ∈ S.image (shift h), ‖g m‖^4 := by rw [sum_image hinj]
    _ ≤ ∑ m ∈ Icc 1 ⌊2*X⌋₊, ‖g m‖^4 :=
      sum_le_sum_of_subset_of_nonneg him (by intros; positivity)
    _ ≤ ∑ m ∈ Icc 1 ⌊2*X⌋₊, tau m ^ (k*4) := by
      refine sum_le_sum fun m hm => ?_
      have hmp := (mem_Icc.mp hm).1
      rw [pow_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hg m hmp).trans (weight_le hC hk hmp)) 4
    _ ≤ _ := tau_moment (by linarith : 1 ≤ 2*X) (k*4)
end MaassMode
end
end

-- Ramare
section
open Finset
noncomputable section
namespace MaassReduction

def tau (C : ℝ) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, ∏ j ∈ range (n.factorization p), (C+j)/(j+1 : ℝ)

theorem tau_dvd {C : ℝ} (hC : 1 ≤ C) (d t : ℕ) (ht : 1 ≤ t) (hd : d ∣ t) :
    tau C (t/d) ≤ tau C t := by
  have h : t / d ∣ t := Nat.div_dvd_of_dvd hd
  have ht' : t ≠ 0 := by omega
  have h' := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero ht' h) ht').mpr h
  have hj (j : ℕ) : 1 ≤ (C+j)/(j+1 : ℝ) :=
    (one_le_div (by positivity : (0:ℝ) < j+1)).mpr (by linarith)
  have hk (k : ℕ) : 1 ≤ ∏ j ∈ range k, (C+j)/(j+1 : ℝ) :=
    one_le_prod₀ fun j _ => hj j
  unfold tau
  refine le_trans (b := ∏ p ∈ (t/d).primeFactors,
      ∏ j ∈ range (t.factorization p), (C+j)/(j+1 : ℝ)) ?_ ?_
  · refine prod_le_prod₀ (fun _ _ => zero_le_one.trans (hk _)) fun p _ => ?_
    exact prod_le_prod_of_subset_of_one_le₀ (range_mono (h' p))
      (fun j _ => zero_le_one.trans (hj j)) (fun j _ _ => hj j)
  · exact prod_le_prod_of_subset_of_one_le₀ (Nat.primeFactors_mono h ht')
      (fun _ _ => zero_le_one.trans (hk _)) (fun _ _ _ => hk _)

theorem tau_prime {p : ℕ} (hp : p.Prime) (C : ℝ) : tau C p = C := by
  simp [tau, hp.primeFactors, hp.factorization_self]

def tags (Q : Finset ℕ) (t : ℕ) := (Q.filter (· ∣ t)).card
def weight (Q : Finset ℕ) (g : ℕ → ℂ) (m : ℕ) := g m / ((1 + tags Q m : ℕ) : ℂ)
def mark (Q : Finset ℕ) (g : ℕ → ℂ) (t : ℕ) :=
  ∑ p ∈ Q.filter (· ∣ t), g p * weight Q g (t/p)
def clean (Q : Finset ℕ) (t : ℕ) := 1 ≤ tags Q t ∧ (∀ p ∈ Q, ¬ p^2 ∣ t)

theorem replacement {Q : Finset ℕ} {g : ℕ → ℂ} {C : ℝ}
    (hQ : ∀ p ∈ Q, Nat.Prime p) (hC : 1 ≤ C)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → g (m*n) = g m*g n)
    (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ tau C n) :
    (∀ t, 1 ≤ t → clean Q t → mark Q g t = g t) ∧
    (∀ t, 1 ≤ t → ‖mark Q g t‖ ≤ C * tau C t) := by
  have hp (p) (h : p ∈ Q) : ‖g p‖ ≤ C :=
    (hg p (hQ p h).pos).trans_eq (tau_prime (hQ p h) C)
  obtain ⟨ha,hb⟩ := Conjectures.Goldbach.Ms01RamareMarkedReplacementAndShiftedBijection.1
    Q g (tau C) C hQ hC hm (fun t ht => ⟨(norm_nonneg _).trans (hg t ht),hg t ht⟩)
      (tau_dvd hC) hp
  have he (x : ℕ) : @Finset.filter ℕ (fun p => p ∣ x)
      (fun p => Classical.propDecidable (p ∣ x)) Q = Q.filter (· ∣ x) :=
    Finset.filter_congr_decidable _ _ _
  simp only [he] at ha hb
  constructor
  · intro t ht h
    simpa only [mark, weight, tags, ← mul_div_assoc] using ha t ht h.1 h.2
  · intro t ht
    simpa only [mark, weight, tags, ← mul_div_assoc] using hb t ht

def row (S : Finset ℕ) (F : ℕ → ℂ) (p m : ℕ) : ℂ :=
  if p*m ∈ S then F (p*m) else 0

theorem rearrange (S Q : Finset ℕ) (M : ℕ) (F g : ℕ → ℂ)
    (hQ : ∀ p ∈ Q, Nat.Prime p) (hS : S ⊆ Icc 1 M) :
    ∑ t ∈ S, F t * mark Q g t =
      ∑ m ∈ Icc 1 M, weight Q g m * ∑ p ∈ Q, g p * row S F p m := by
  simp only [mark, mul_sum, sum_filter, mul_ite, mul_zero]
  rw [sum_comm, sum_comm (s := Icc 1 M)]
  refine sum_congr rfl fun p hp => ?_
  have hp0 := (hQ p hp).pos
  simp only [row, mul_ite, mul_zero, ← sum_filter]
  refine sum_bij' (fun t _ => t / p) (fun m _ => p * m) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht,hpt⟩ := mem_filter.mp ht
    obtain ⟨ht1,ht2⟩ := mem_Icc.mp (hS ht)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ht1 hpt) hp0,
      (Nat.div_le_self _ _).trans ht2⟩, by rwa [Nat.mul_div_cancel' hpt]⟩
  · intro m hm
    exact mem_filter.mpr ⟨(mem_filter.mp hm).2,dvd_mul_right _ _⟩
  · exact fun t ht => Nat.mul_div_cancel' (mem_filter.mp ht).2
  · exact fun m _ => Nat.mul_div_cancel_left _ hp0
  · intro t ht
    rw [Nat.mul_div_cancel' (mem_filter.mp ht).2]
    ring
end MaassReduction
end
end

-- Correlation
section
open Finset ComplexConjugate
noncomputable section
namespace MaassReduction

def corr (M : ℕ) (R : ℕ → ℕ → ℂ) (p r : ℕ) : ℂ :=
  ∑ m ∈ Icc 1 M, (m : ℂ) * R p m * conj (R r m)

def gram (Q : Finset ℕ) (M : ℕ) (R : ℕ → ℕ → ℂ) : ℝ :=
  ∑ p ∈ Q, ∑ r ∈ Q, ‖corr M R p r‖

theorem gram_bound (Q : Finset ℕ) (M : ℕ) (R : ℕ → ℕ → ℂ) (g : ℕ → ℂ)
    (C : ℝ) (hp : ∀ p ∈ Q, ‖g p‖ ≤ C) :
    ∑ m ∈ Icc 1 M, (m:ℝ) * ‖∑ p ∈ Q, g p * R p m‖^2 ≤ C^2 * gram Q M R := by
  let X (m : ℕ) := ∑ p ∈ Q, g p * R p m
  have he : ((∑ m ∈ Icc 1 M, (m:ℝ) * ‖X m‖^2 : ℝ) : ℂ) =
      ∑ p ∈ Q, ∑ r ∈ Q, g p * conj (g r) * corr M R p r := by
    rw [Complex.ofReal_sum, sum_comm (s := Q) (t := Q)]
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.sq_norm, ← Complex.mul_conj,
      X, map_sum, map_mul, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    unfold corr
    rw [mul_sum]
    exact sum_congr rfl (fun m _ => by ring)
  change ∑ m ∈ Icc 1 M, (m:ℝ) * ‖X m‖^2 ≤ _
  have hnn : 0 ≤ ∑ m ∈ Icc 1 M, (m:ℝ) * ‖X m‖^2 := sum_nonneg (fun _ _ => by positivity)
  rw [← Real.norm_of_nonneg hnn, ← Complex.norm_real, he]
  unfold gram
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p ip => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r ir => ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hp p ip) (hp r ir) (norm_nonneg _) ((norm_nonneg _).trans (hp p ip)))
    (norm_nonneg _)


def ap (q : ℕ) (h b : ℤ) (F : ℕ → ℂ) (t : ℕ) : ℂ :=
  if (t:ℤ)-h ≡ b [ZMOD (q:ℤ)] then F t else 0

theorem gram_ap (S Q : Finset ℕ) (M : ℕ) (F g : ℕ → ℂ)
    (C : ℝ) (hp : ∀ p ∈ Q, ‖g p‖ ≤ C) (hC : 1 ≤ C)
    (q : ℕ) (hq : 1 ≤ q) (h b : ℤ) :
    ∑ m ∈ Icc 1 M, (m:ℝ) * ‖∑ p ∈ Q, g p * row S (ap q h b F) p m‖^2 ≤
      q * (C^2 * gram Q M (row S F)) := by
  have hm : ∀ m ∈ Icc 1 M, Nat.mod m q ∈ range q :=
    fun m _ => mem_range.mpr (Nat.mod_lt m hq)
  rw [← sum_fiberwise_of_maps_to hm]
  have e (x : ℝ) : (q:ℝ)*x = ∑ _i ∈ range q, x := by simp
  rw [e]
  refine sum_le_sum fun i _ => ?_
  let w (p : ℕ) := if (p:ℤ)*i-h ≡ b [ZMOD (q:ℤ)] then g p else 0
  have hw : ∀ p ∈ Q, ‖w p‖ ≤ C := by
    intro p h
    unfold w
    split
    · exact hp p h
    · simp only [norm_zero]
      exact zero_le_one.trans hC
  refine le_trans ?_ (gram_bound Q M (row S F) w C hw)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun m => Nat.mod m q = i) (Icc 1 M)) (fun _ _ _ => by positivity))
  refine le_of_eq (sum_congr rfl fun m him => ?_)
  have hie : i ≡ m [MOD q] := by
    rw [← (mem_filter.mp him).2]
    exact Nat.mod_modEq m q
  have he (p : ℕ) : (p:ℤ)*i-h ≡ b [ZMOD (q:ℤ)] ↔
      (p:ℤ)*m-h ≡ b [ZMOD (q:ℤ)] := by
    have ht := ((Int.natCast_modEq_iff.mpr hie).mul_left (p:ℤ)).sub_right h
    exact ⟨fun u => ht.symm.trans u, fun u => ht.trans u⟩
  have heq : (∑ p ∈ Q, g p * row S (ap q h b F) p m) =
      ∑ p ∈ Q, w p * row S F p m := by
    refine sum_congr rfl fun p _ => ?_
    simp only [row, ap, w, Nat.cast_mul, he]
    split_ifs <;> simp
  rw [heq]

def harmonic (M : ℕ) (C : ℝ) := ∑ m ∈ Icc 1 M, tau C m ^ 2 / (m:ℝ)

theorem marked_bound (q : ℕ) (hq : 1 ≤ q) (h b : ℤ) {Q S : Finset ℕ} {M : ℕ} {C : ℝ} (F g : ℕ → ℂ) (hC : 1 ≤ C)
    (hQ : ∀ p ∈ Q, Nat.Prime p) (hS : S ⊆ Icc 1 M)
    (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ tau C n) :
    ‖∑ t ∈ S, ap q h b F t * mark Q g t‖ ≤
      Real.sqrt (harmonic M C * (q * (C^2 * gram Q M (row S F)))) := by
  rw [rearrange S Q M (ap q h b F) g hQ hS]
  let X (m : ℕ) := ∑ p ∈ Q, g p * row S (ap q h b F) p m
  have hp (p) (h : p ∈ Q) : ‖g p‖ ≤ C :=
    (hg p (hQ p h).pos).trans_eq (tau_prime (hQ p h) C)
  have he : ∑ m ∈ Icc 1 M, (m:ℝ) * ‖X m‖^2 ≤ q * (C^2 * gram Q M (row S F)) :=
    gram_ap S Q M F g C hp hC q hq h b
  refine (norm_sum_le _ _).trans (Real.le_sqrt_of_sq_le ?_)
  refine le_trans (b := harmonic M C * ∑ m ∈ Icc 1 M, (m:ℝ) * ‖X m‖^2) ?_
    (mul_le_mul_of_nonneg_left he (sum_nonneg (fun _ _ => by positivity)))
  unfold harmonic
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity)
    (fun _ _ => by positivity) (fun m hm => ?_)
  have hm0 : 0 < m := (mem_Icc.mp hm).1
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have hw : ‖weight Q g m‖ ≤ tau C m := by
    rw [weight, norm_div, Complex.norm_natCast]
    exact (div_le_self (norm_nonneg _) (by push_cast; simp)).trans (hg m hm0)
  change ‖weight Q g m * X m‖ ^ 2 ≤ _
  rw [norm_mul, mul_pow, ← mul_assoc, div_mul_cancel₀ _ hm']
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw 2) (sq_nonneg _)

end MaassReduction
end
end

-- Estimate
section
open Finset
noncomputable section
namespace MaassReduction

open Classical in
def exceptional (S Q : Finset ℕ) : Finset ℕ := S.filter fun t => ¬ clean Q t

def cost (q : ℕ) (S Q : Finset ℕ) (F : ℕ → ℂ) (M : ℕ) (C : ℝ) : ℝ :=
  Real.sqrt (harmonic M C * (q * (C^2 * gram Q M (row S F)))) +
    ∑ t ∈ exceptional S Q, ‖F t‖ * ((1+C) * tau C t)

theorem bound (q : ℕ) (hq : 1 ≤ q) (h b : ℤ) {Q S : Finset ℕ} {M : ℕ} {C : ℝ} (F g : ℕ → ℂ)
    (hQ : ∀ p ∈ Q, Nat.Prime p) (hS : S ⊆ Icc 1 M) (hC : 1 ≤ C)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → g (m*n) = g m*g n)
    (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ tau C n) :
    ‖∑ t ∈ S, ap q h b F t * g t‖ ≤ cost q S Q F M C := by
  classical
  obtain ⟨he,hb⟩ := replacement hQ hC hm hg
  have hs : ∑ t ∈ S, ap q h b F t * g t = (∑ t ∈ S, ap q h b F t * mark Q g t) +
      ∑ t ∈ exceptional S Q, ap q h b F t * (g t - mark Q g t) := by
    rw [exceptional, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    by_cases h : clean Q t
    · rw [ite_eq_right (not_not.mpr h), he t (mem_Icc.mp (hS ht)).1 h, add_zero]
    · rw [ite_eq_left h]
      ring
  rw [hs]
  refine (norm_add_le _ _).trans (add_le_add (marked_bound q hq h b F g hC hQ hS hg)
    ((norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)))
  have ht1 := (mem_Icc.mp (hS (mem_filter.mp ht).1)).1
  rw [norm_mul, add_mul, one_mul]
  have he : ‖ap q h b F t‖ ≤ ‖F t‖ := by
    unfold ap
    split
    · exact le_rfl
    · simp
  exact mul_le_mul he ((norm_sub_le _ _).trans (add_le_add (hg t ht1) (hb t ht1)))
    (norm_nonneg _) (norm_nonneg _)

def supp (I : Finset ℕ) (h : ℤ) :=
  I.image fun n : ℕ => ((n : ℤ)+h).toNat
def shifted (a : ℕ → ℂ) (h : ℤ) (t : ℕ) := a ((t : ℤ)-h).toNat

theorem shift_bound (q : ℕ) (hq : 1 ≤ q) (b : ℤ) {I Q : Finset ℕ} {h : ℤ} {X C : ℝ} (a g : ℕ → ℂ)
    (hQ : ∀ p ∈ Q, Nat.Prime p) (hC : 1 ≤ C)
    (hh : |(h:ℝ)| ≤ X) (hI : ∀ n ∈ I, (n:ℝ) ≤ X ∧ 0 < (n:ℤ)+h)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → g (m*n) = g m*g n)
    (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ tau C n) :
    ‖∑ n ∈ I.filter (fun n : ℕ => (n:ℤ) ≡ b [ZMOD (q:ℤ)]), a n * g ((n:ℤ)+h).toNat‖ ≤
      cost q (supp I h) Q (shifted a h) ⌊2*X⌋₊ C := by
  have hs : supp I h ⊆ Icc 1 ⌊2*X⌋₊ := by
    intro t ht
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hz⟩ := hI n hn
    refine mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hz.le, Int.cast_add, Int.cast_natCast]
    linarith [le_abs_self (h:ℝ)]
  have hp := bound q hq h b (shifted a h) g hQ hs hC hm hg
  have hinj : Set.InjOn (fun n : ℕ => ((n:ℤ)+h).toNat) (I : Set ℕ) := by
    intro x hx y hy he
    have := (hI x hx).2
    have := (hI y hy).2
    dsimp at he
    omega
  refine le_trans (le_of_eq ?_) hp
  unfold supp
  rw [sum_image hinj, sum_filter]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  simp [ap, shifted, Int.toNat_of_nonneg (hI n hn).2.le, ite_mul]

end MaassReduction
end
end

-- Diagonal
section
open Finset
noncomputable section
namespace MaassReduction

theorem tags_bound {S Q : Finset ℕ} {M t : ℕ}
    (hQ : ∀ p ∈ Q, Nat.Prime p) (hS : S ⊆ Icc 1 M) (ht : t ∈ S) :
    tags Q t ≤ Nat.log 2 M := by
  obtain ⟨ht1,ht2⟩ := mem_Icc.mp (hS ht)
  have hs : Q.filter (· ∣ t) ⊆ t.primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hQ p hp,hd,by omega⟩
  refine (card_le_card hs).trans (Nat.le_log_of_pow_le (by decide : 1 < 2) ?_)
  exact (pow_card_le_prod t.primeFactors id 2 (fun p hp =>
    (Nat.mem_primeFactors.mp hp).1.two_le)).trans
      ((Nat.le_of_dvd ht1 (Nat.prod_primeFactors_dvd t)).trans ht2)

theorem diagonal {S Q : Finset ℕ} {M w : ℕ} (F : ℕ → ℂ)
    (hQ : ∀ p ∈ Q, Nat.Prime p) (hS : S ⊆ Icc 1 M) (hw : ∀ p ∈ Q, w ≤ p) :
    (w:ℝ) * (∑ p ∈ Q, ‖corr M (row S F) p p‖) ≤
      (Nat.log 2 M : ℝ) * M * ∑ t ∈ S, ‖F t‖^2 := by
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ Q, ∑ t ∈ S.filter (p ∣ ·), (M:ℝ)*‖F t‖^2 := by
      refine sum_le_sum fun p hp => ?_
      have hp0 := (hQ p hp).pos
      unfold corr
      refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg w)) ?_
      rw [mul_sum]
      have e : ∀ m : ℕ, (w:ℝ) * ‖(m:ℂ) * row S F p m * (starRingEnd ℂ) (row S F p m)‖ =
          if p*m ∈ S then (w:ℝ) * m * ‖F (p*m)‖^2 else 0 := by
        intro m
        simp only [row, norm_mul, Complex.norm_natCast, Complex.norm_conj]
        split
        · ring
        · simp
      simp_rw [e]
      rw [← sum_filter]
      refine le_trans (b := ∑ m ∈ (Icc 1 M).filter (fun m => p*m ∈ S),
          (M:ℝ)*‖F (p*m)‖^2) ?_ ?_
      · refine sum_le_sum fun m hm => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast (Nat.mul_le_mul_right m (hw p hp)).trans
          (mem_Icc.mp (hS (mem_filter.mp hm).2)).2
      · apply le_of_eq
        symm
        refine (sum_bij' (fun t _ => t / p) (fun m _ => p * m) ?_ ?_ ?_ ?_ ?_)
        · intro t ht
          obtain ⟨ht,hpt⟩ := mem_filter.mp ht
          obtain ⟨ht1,ht2⟩ := mem_Icc.mp (hS ht)
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ht1 hpt) hp0,
            (Nat.div_le_self _ _).trans ht2⟩, by rwa [Nat.mul_div_cancel' hpt]⟩
        · exact fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).2,dvd_mul_right _ _⟩
        · exact fun t ht => Nat.mul_div_cancel' (mem_filter.mp ht).2
        · exact fun m _ => Nat.mul_div_cancel_left _ hp0
        · intro t ht
          rw [Nat.mul_div_cancel' (mem_filter.mp ht).2]
    _ ≤ _ := by
      simp only [sum_filter]
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun t ht => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (tags_bound hQ hS ht)) (by positivity)
end MaassReduction
end
end

-- Reduction
section
namespace MaassReduction

-- The remaining analytic assertion contains no multiplicative test function.
def AnalyticEstimate : Prop := by
  classical
  exact
    ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℂ → ℂ) (a : ℕ → ℂ), 0 < N →
    (∃ z, 0 < z.im ∧ f z ≠ 0) →
    ContDiffOn ℝ 2 f {z : ℂ | 0 < z.im} →
    (∃ t : ℝ, ∀ z : ℂ, 0 < z.im →
     -(z.im^2 : ℂ) * (iteratedDeriv 2 (fun x : ℝ => f (z+x)) 0 + iteratedDeriv 2 (fun y : ℝ => f (z+Complex.I*y)) 0) = t*f z) →
    (∀ u v w d : ℤ, u*d-v*w=1 →
      ((N : ℤ) ∣ w → ∀ z : ℂ, 0 < z.im → f ((u*z+v)/(w*z+d)) = χ (d : ZMod N)*f z) ∧
      ∀ s : ℕ, ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im → z.im^s * ‖f ((u*z+v)/(w*z+d))‖ ≤ C) →
    (∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, 0 < z.im →
      Real.sqrt n * a n * f z = ∑ d ∈ n.divisors, χ (n/d : ℕ) * ∑ j ∈ Finset.range d, f (((n/d : ℕ) : ℂ)*z/d+(j : ℂ)/d)) →
    a 1 = 1 → χ (-1) = 1 →
    ∀ B C ε : ℝ, 0 ≤ B → 1 ≤ C → 0 < ε → ∃ K X₀ : ℝ, 0 < K ∧
    ∀ (X : ℝ) (h : ℤ) (q : ℕ) (I : Finset ℕ), X₀ ≤ X → 0 < |h| → (|h| : ℝ) ≤ X →
    1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → (∀ n ∈ I, 1 ≤ n ∧ (n : ℝ) ≤ X) → Set.OrdConnected (I : Set ℕ) →
    ∃ Q : Finset ℕ, (∀ p ∈ Q, Nat.Prime p) ∧
      cost q (supp (I.filter (fun n : ℕ => 0 < (n : ℤ)+h)) h)
        Q (shifted a h) ⌊2*X⌋₊ C ≤ K*X*Real.log X ^ (-1+ε)

theorem reduction (input : AnalyticEstimate) : (by
  classical
  exact
    ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℂ → ℂ) (a : ℕ → ℂ), 0 < N →
    (∃ z, 0 < z.im ∧ f z ≠ 0) →
    ContDiffOn ℝ 2 f {z : ℂ | 0 < z.im} →
    (∃ t : ℝ, ∀ z : ℂ, 0 < z.im →
     -(z.im^2 : ℂ) * (iteratedDeriv 2 (fun x : ℝ => f (z+x)) 0 + iteratedDeriv 2 (fun y : ℝ => f (z+Complex.I*y)) 0) = t*f z) →
    (∀ u v w d : ℤ, u*d-v*w=1 →
      ((N : ℤ) ∣ w → ∀ z : ℂ, 0 < z.im → f ((u*z+v)/(w*z+d)) = χ (d : ZMod N)*f z) ∧
      ∀ s : ℕ, ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im → z.im^s * ‖f ((u*z+v)/(w*z+d))‖ ≤ C) →
    (∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, 0 < z.im →
      Real.sqrt n * a n * f z = ∑ d ∈ n.divisors, χ (n/d : ℕ) * ∑ j ∈ Finset.range d, f (((n/d : ℕ) : ℂ)*z/d+(j : ℂ)/d)) →
    let τ := fun (C : ℝ) (n : ℕ) => ∏ p ∈ n.primeFactors, ∏ j ∈ Finset.range (n.factorization p), (C+j)/(j+1 : ℝ)
    let mult := fun g : ℕ → ℂ => ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → g (m*n) = g m*g n
    ∀ B C ε : ℝ, 0 ≤ B → 1 ≤ C → 0 < ε → ∃ K X₀ : ℝ, 0 < K ∧
    ∀ (X : ℝ) (h b : ℤ) (q : ℕ) (I : Finset ℕ) (g : ℕ → ℂ), X₀ ≤ X → 0 < |h| → (|h| : ℝ) ≤ X →
    1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → (∀ n ∈ I, 1 ≤ n ∧ (n : ℝ) ≤ X) → Set.OrdConnected (I : Set ℕ) →
    mult g → (∀ n : ℕ, 0 < n → ‖g n‖ ≤ τ C n) →
    ‖∑ n ∈ I.filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)] ∧ 0 < (n : ℤ)+h),
      a n * g ((n : ℤ)+h).toNat‖ ≤ K*X*Real.log X ^ (-1+ε)) := by
  classical
  intro N χ f a hN hf hd ht hmod hhecke τ mult B C ε hB hC hε
  obtain ⟨z,hz,hfz⟩ := hf
  have ha : a 1 = 1 := by
    have e := hhecke 1 le_rfl z hz
    apply mul_right_cancel₀ hfz
    simpa using e
  have hχ : χ (-1) = 1 := by
    have e := (hmod (-1) 0 0 (-1) (by norm_num)).1 (dvd_zero _) z hz
    apply mul_right_cancel₀ hfz
    simpa using e.symm
  obtain ⟨K,X₀,hK,est⟩ :=
    input N χ f a hN ⟨z,hz,hfz⟩ hd ht hmod hhecke ha hχ B C ε hB hC hε
  refine ⟨K,X₀,hK,?_⟩
  intro X h b q I g hX hh hhX hq hqX hI hconn hmul hg
  obtain ⟨Q,hQ,hcost⟩ := est X h q I hX hh hhX hq hqX hI hconn
  have e : I.filter (fun n : ℕ => (n:ℤ) ≡ b [ZMOD (q:ℤ)] ∧ 0 < (n:ℤ)+h) =
      (I.filter (fun n : ℕ => 0 < (n:ℤ)+h)).filter (fun n : ℕ => (n:ℤ) ≡ b [ZMOD (q:ℤ)]) := by
    ext n
    simp only [Finset.mem_filter]
    tauto
  rw [e]
  refine le_trans (shift_bound q hq b a g hQ hC hhX ?_ hmul hg) hcost
  intro n hn
  obtain ⟨hn,hz⟩ := Finset.mem_filter.mp hn
  exact ⟨(hI n hn).2,hz⟩

end MaassReduction
end

-- Squares
section
open Finset
noncomputable section
namespace MaassReduction

def repeated (Q : Finset ℕ) (M : ℕ) : Finset ℕ :=
  Q.biUnion fun p => (range M.succ).filter fun t => t ≠ 0 ∧ p^2 ∣ t

lemma squareTail (Q : Finset ℕ) {w : ℕ} (hw : 0 < w) (hl : ∀ p ∈ Q, w < p) :
    ∑ p ∈ Q, 1 / (p:ℝ)^2 ≤ 1 / (w:ℝ) := by
  let f (j : ℕ) := 1 / ((w:ℝ)+j)
  let k := Q.sup id
  let I := (range k).image (fun j => w+j+1)
  have hsub : Q ⊆ I := by
    intro p hp
    have hm : p ≤ k := le_sup (f := id) hp
    have := hl p hp
    exact mem_image.mpr ⟨p-w-1,mem_range.mpr (by omega),by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans ?_
  unfold I
  rw [sum_image (by intro i hi j hj e; dsimp at e; omega)]
  calc
    _ ≤ ∑ j ∈ range k, (f j - f (j+1)) := by
      refine sum_le_sum fun j _ => ?_
      simp only [f, Nat.cast_add, Nat.cast_one, ← add_assoc]
      have ha : 0 < (w:ℝ)+j := by positivity
      generalize (w:ℝ)+j = a at *
      field_simp
      linarith
    _ = f 0 - f k := by
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ, ih]; ring
    _ ≤ _ := by simp [f]; positivity

lemma repeated_card (Q : Finset ℕ) (M : ℕ) {w : ℕ} (hw : 0 < w) (hl : ∀ p ∈ Q, w < p) :
    ((repeated Q M).card : ℝ) ≤ M / (w:ℝ) := by
  calc
    _ ≤ ((∑ p ∈ Q, M / p^2 : ℕ) : ℝ) := by
      apply Nat.cast_le.mpr
      exact card_biUnion_le.trans (sum_le_sum fun p _ => (Nat.card_multiples' M (p^2)).le)
    _ ≤ ∑ p ∈ Q, (M:ℝ) * (1/(p:ℝ)^2) := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun p hp => ?_
      have hp0 : 0 < p := lt_trans hw (hl p hp)
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self M (p^2)
    _ ≤ _ := by
      rw [← mul_sum, ← mul_one_div (M:ℝ)]
      exact mul_le_mul_of_nonneg_left (squareTail Q hw hl) (by positivity)

end MaassReduction
end
end

-- Split
section
open Finset
noncomputable section
namespace MaassReduction

def unmarked (S Q : Finset ℕ) := S.filter (fun t => tags Q t = 0)
def offdiag (Q : Finset ℕ) (M : ℕ) (R : ℕ → ℕ → ℂ) : ℝ :=
  ∑ p ∈ Q, ∑ r ∈ Q.erase p, ‖corr M R p r‖

lemma tau_nonneg {C : ℝ} (hC : 1 ≤ C) (n : ℕ) : 0 ≤ tau C n := by
  have : 0 ≤ C := by linarith
  unfold tau
  exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity

lemma unmarked_bound (S Q : Finset ℕ) (F : ℕ → ℂ) {C T : ℝ}
    (hT : 0 ≤ T)
    (hs : (∑ t ∈ unmarked S Q, ‖F t‖^2) * (∑ t ∈ unmarked S Q, tau C t ^ 2) ≤ T^2) :
    ∑ t ∈ unmarked S Q, ‖F t‖ * tau C t ≤ T :=
  le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq _ (fun t => ‖F t‖) (tau C)).trans hs) hT

lemma repeated_bound (S Q : Finset ℕ) (M : ℕ) (F : ℕ → ℂ)
    {A C X R : ℝ} {w : ℕ} (hA : 0 < A) (_hC : 1 ≤ C) (hX : 1 ≤ X) (hR : 0 ≤ R)
    (hw : 0 < w) (hl : ∀ p ∈ Q, w < p)
    (hm : (M:ℝ) * MaassMode.loss C X ≤ w * (X * R^4))
    (ha : ∑ t ∈ S, ‖F t‖^2 ≤ A*X)
    (h4 : ∑ t ∈ S, tau C t ^ 4 ≤ 2*X * MaassMode.loss C X) :
    ∑ t ∈ S ∩ repeated Q M, ‖F t‖ * tau C t ≤ (A+1)*X*R := by
  let U := S ∩ repeated Q M
  have hX' : 0 < X := by linarith
  have hlo : 0 ≤ MaassMode.loss C X := by
    unfold MaassMode.loss
    have := Real.log_nonneg (show 1 ≤ 2*X by linarith)
    positivity
  have hsize : (U.card:ℝ) * MaassMode.loss C X ≤ X * R^4 := by
    have hcard : (U.card:ℝ) ≤ M / (w:ℝ) :=
      (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (repeated_card Q M hw hl)
    refine (mul_le_mul_of_nonneg_right hcard hlo).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (w:ℝ)]
    exact hm
  have h4' : ∑ t ∈ U, tau C t ^ 4 ≤ 2*X * MaassMode.loss C X :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_left (by intros; positivity)).trans h4
  have h2 : (∑ t ∈ U, tau C t^2) ≤ 2*X*R^2 := by
    have cs := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) (fun t => tau C t^2)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,← pow_mul] at cs
    apply le_of_sq_le_sq _ (by positivity)
    refine (cs.trans (mul_le_mul_of_nonneg_left h4' (Nat.cast_nonneg _))).trans ?_
    calc
      _ = 2*X*(U.card * MaassMode.loss C X) := by ring
      _ ≤ 2*X*(X*R^4) := by gcongr
      _ ≤ _ := by nlinarith [show 0 ≤ X^2*R^4 by positivity]
  have ha' : ∑ t ∈ U, ‖F t‖^2 ≤ A*X :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_left (by intros; positivity)).trans ha
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq U (fun t => ‖F t‖) (tau C)).trans ?_
  refine (mul_le_mul ha' h2 (by positivity) (by positivity)).trans ?_
  calc
    _ = 2*A * (X*R)^2 := by ring
    _ ≤ (A+1)^2 * (X*R)^2 := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg A]) (sq_nonneg _)
    _ = _ := by ring

end MaassReduction
end
end

-- Cost
section
open Finset
noncomputable section
namespace MaassReduction

lemma marked_bound_split (S Q : Finset ℕ) (M q : ℕ) (F : ℕ → ℂ)
    {A C X R K : ℝ} {w : ℕ} (hA : 0 < A) (hX : 0 < X) (hR : 0 ≤ R) (hK : 0 < K)
    (hQ : ∀ p ∈ Q, Nat.Prime p) (hS : S ⊆ Icc 1 M) (hw : 0 < w) (hl : ∀ p ∈ Q, w < p)
    (ha : ∑ t ∈ S, ‖F t‖^2 ≤ A*X)
    (hd : harmonic M C * q * C^2 * ((Nat.log 2 M:ℝ) * M) ≤ w * (X * R^2))
    (ho : harmonic M C * q * C^2 * offdiag Q M (row S F) ≤ (K*X*R)^2) :
    Real.sqrt (harmonic M C * (q * (C^2 * gram Q M (row S F)))) ≤ (A+1+K)*X*R := by
  let D := ∑ p ∈ Q, ‖corr M (row S F) p p‖
  have hg : gram Q M (row S F) = D + offdiag Q M (row S F) := by
    unfold gram D offdiag
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p hp => (add_sum_erase _ _ hp).symm
  let H := harmonic M C * q * C^2
  have hH : 0 ≤ H := by
    have : 0 ≤ harmonic M C := sum_nonneg fun _ _ => by positivity
    unfold H
    positivity
  have hD : H * D ≤ A * (X * R)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (w:ℝ) by positivity)
    calc
      _ = H * (w * D) := by ring
      _ ≤ H * ((Nat.log 2 M:ℝ) * M * (A*X)) := by
        refine mul_le_mul_of_nonneg_left ((diagonal (w := w) F hQ hS
          (fun p hp => (hl p hp).le)).trans ?_) hH
        exact mul_le_mul_of_nonneg_left ha (by positivity)
      _ = H * ((Nat.log 2 M:ℝ) * M) * (A*X) := by ring
      _ ≤ w * (X * R^2) * (A*X) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = _ := by ring
  refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
  rw [hg]
  calc
    _ = H * D + H * offdiag Q M (row S F) := by unfold H; ring
    _ ≤ A * (X * R)^2 + (K*X*R)^2 := add_le_add hD ho
    _ = (A + K^2) * (X*R)^2 := by ring
    _ ≤ (A+1+K)^2 * (X*R)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [mul_pos hA hK]
    _ = _ := by ring

lemma split_error (S Q : Finset ℕ) (M : ℕ) (F : ℕ → ℂ)
    {C : ℝ} (hC : 1 ≤ C) (hS : S ⊆ Icc 1 M) :
    ∑ t ∈ exceptional S Q, ‖F t‖ * ((1+C) * tau C t) ≤
      (1+C) * ((∑ t ∈ unmarked S Q, ‖F t‖ * tau C t) +
        ∑ t ∈ S ∩ repeated Q M, ‖F t‖ * tau C t) := by
  classical
  have hsub : exceptional S Q ⊆ unmarked S Q ∪ (S ∩ repeated Q M) := by
    intro t ht
    obtain ⟨ht,hn⟩ := mem_filter.mp ht
    by_cases hm : tags Q t = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,hm⟩)
    refine mem_union_right _ (mem_inter.mpr ⟨ht,?_⟩)
    have hh : ¬ (∀ p ∈ Q, ¬ p^2 ∣ t) := fun h => hn ⟨by omega,h⟩
    push Not at hh
    obtain ⟨p,hp,hd⟩ := hh
    obtain ⟨ht1,htM⟩ := mem_Icc.mp (hS ht)
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hd⟩⟩
  have hp (t : ℕ) : 0 ≤ ‖F t‖ * tau C t := mul_nonneg (norm_nonneg _) (tau_nonneg hC t)
  simp_rw [mul_left_comm ‖F _‖ (1+C)]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hp t)).trans ?_
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun t _ => hp t)

end MaassReduction
end
end

-- Assemble
section
open Finset
noncomputable section
namespace MaassReduction

def threshold (q M : ℕ) (C X R : ℝ) : ℕ :=
  1 + ⌈2 * MaassMode.loss C X / R^4 +
    2 * (harmonic M C * q * C^2) * Nat.log 2 M / R^2⌉₊

lemma threshold_ok {q M : ℕ} {C X R : ℝ} (hX : 1 ≤ X) (hR : 0 < R) (hM : (M:ℝ) ≤ 2*X) :
    (M:ℝ) * MaassMode.loss C X ≤ threshold q M C X R * (X * R^4) ∧
    harmonic M C * q * C^2 * ((Nat.log 2 M:ℝ) * M) ≤ threshold q M C X R * (X * R^2) := by
  have hx : 0 < X := by linarith
  have hl : 0 ≤ MaassMode.loss C X := by
    unfold MaassMode.loss
    have := Real.log_nonneg (show 1 ≤ 2*X by linarith)
    positivity
  have hh : 0 ≤ harmonic M C := sum_nonneg fun _ _ => by positivity
  let u := 2 * MaassMode.loss C X / R^4
  let v := 2 * (harmonic M C * q * C^2) * Nat.log 2 M / R^2
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hb : u+v ≤ (threshold q M C X R:ℝ) :=
    (Nat.le_ceil (u+v)).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  constructor
  · have ht := (div_le_iff₀ (by positivity : 0 < R^4)).mp ((le_add_of_nonneg_right hv).trans hb)
    calc
      _ ≤ (2*X) * MaassMode.loss C X := mul_le_mul_of_nonneg_right hM hl
      _ = 2 * MaassMode.loss C X * X := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right ht hx.le).trans_eq (by ring)
  · have ht := (div_le_iff₀ (by positivity : 0 < R^2)).mp ((le_add_of_nonneg_left hu).trans hb)
    calc
      _ ≤ harmonic M C * q * C^2 * ((Nat.log 2 M:ℝ) * (2*X)) := by gcongr
      _ = 2 * (harmonic M C * q * C^2) * Nat.log 2 M * X := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right ht hx.le).trans_eq (by ring)

def remaining (q : ℕ) (S Q : Finset ℕ) (F : ℕ → ℂ) (M : ℕ) (C X R K : ℝ) : Prop :=
  (∀ p ∈ Q, Nat.Prime p ∧ threshold q M C X R < p) ∧
  harmonic M C * q * C^2 * offdiag Q M (row S F) ≤ (K*X*R)^2 ∧
  (∑ t ∈ unmarked S Q, ‖F t‖^2) * (∑ t ∈ unmarked S Q, tau C t ^ 2) ≤ (K*X*R)^2

lemma cost_of_remaining (q : ℕ) (S Q : Finset ℕ) (F : ℕ → ℂ) (M : ℕ)
    {A C X R K : ℝ} (hA : 0 < A) (hC : 1 ≤ C) (hX : 1 ≤ X) (hR : 0 < R) (hK : 0 < K)
    (hS : S ⊆ Icc 1 M) (hM : (M:ℝ) ≤ 2*X)
    (ha : ∑ t ∈ S, ‖F t‖^2 ≤ A*X)
    (h4 : ∑ t ∈ S, tau C t ^ 4 ≤ 2*X * MaassMode.loss C X)
    (h : remaining q S Q F M C X R K) :
    cost q S Q F M C ≤ ((A+1+K)*(2+C))*X*R := by
  have hx : 0 < X := by linarith
  obtain ⟨hQ,ho,hs⟩ := h
  have hw : 0 < threshold q M C X R := by unfold threshold; omega
  have hl := fun p hp => (hQ p hp).2
  obtain ⟨hm,hd⟩ := threshold_ok (q := q) (C := C) hX hR hM
  have hu := unmarked_bound S Q F (by positivity : 0 ≤ K*X*R) hs
  have hr := repeated_bound S Q M F hA hC hX hR.le hw hl hm ha h4
  have hb := marked_bound_split S Q M q F hA hx hR.le hK (fun p hp => (hQ p hp).1) hS hw hl ha hd ho
  exact (add_le_add hb ((split_error S Q M F hC hS).trans
    (mul_le_mul_of_nonneg_left (add_le_add hu hr) (by linarith)))).trans_eq (by ring)

end MaassReduction
end
end

-- Harmonic
section
open Finset
namespace MaassReduction

lemma harmonic_upper {M : ℕ} (hM : 1 ≤ M) {C : ℝ} (hC : 1 ≤ C) :
    harmonic M C ≤ (1 + Real.log M) ^ (2 ^ (⌈C-1⌉₊ * 2) : ℕ) := by
  let k := ⌈C-1⌉₊
  have hk : C ≤ k + (1:ℝ) := by linarith [show C-1 ≤ k by exact Nat.le_ceil _]
  apply le_trans _ (Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.harmonic_majorant hM (k*2))
  refine sum_le_sum fun m hm => ?_
  rw [pow_mul]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (tau_nonneg hC m) (MaassMode.weight_le hC hk (mem_Icc.mp hm).1) 2)
    (by positivity)

lemma threshold_upper {q M : ℕ} {C X R : ℝ} (hm : 1 ≤ M) (hC : 1 ≤ C)
    (_hX : 1 ≤ X) (hR : 1 / Real.log X ≤ R) (hx : 1 < X) :
    (threshold q M C X R:ℝ) ≤ 2 +
      (2 * MaassMode.loss C X * Real.log X ^ 4 +
        2 * ((1 + Real.log M) ^ (2 ^ (⌈C-1⌉₊ * 2) : ℕ) * q * C^2) *
          Nat.log 2 M * Real.log X ^ 2) := by
  have hlo : 0 ≤ MaassMode.loss C X := by
    unfold MaassMode.loss
    have := Real.log_nonneg (show 1 ≤ 2*X by linarith)
    positivity
  have hlog := Real.log_pos hx
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hi : R⁻¹ ≤ Real.log X := by
    rw [← one_div,div_le_iff₀ hr,mul_comm]
    exact (div_le_iff₀ hlog).mp hR
  have hH : 0 ≤ harmonic M C := sum_nonneg fun _ _ => by positivity
  unfold threshold
  rw [Nat.cast_add, Nat.cast_one]
  refine le_trans (add_le_add_right (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 2 * MaassMode.loss C X / R^4 +
      2 * (harmonic M C * q * C^2) * Nat.log 2 M / R^2)).le 1) ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow]
  have h1 : 2 * MaassMode.loss C X * (R⁻¹)^4 ≤
      2 * MaassMode.loss C X * Real.log X ^ 4 := by gcongr
  have h2 : 2 * (harmonic M C * q * C^2) * Nat.log 2 M * (R⁻¹)^2 ≤
      2 * ((1 + Real.log M) ^ (2 ^ (⌈C-1⌉₊ * 2) : ℕ) * q * C^2) *
        Nat.log 2 M * Real.log X ^ 2 := by
    have := harmonic_upper hm hC
    have := Real.log_nonneg (show 1 ≤ (M:ℝ) by exact_mod_cast hm)
    gcongr
  linarith

end MaassReduction
end

-- Bridge
section
open Finset
namespace MaassReduction

def TwoEstimates : Prop := by
  classical
  exact
    ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℂ → ℂ) (a : ℕ → ℂ), 0 < N →
    (∃ z, 0 < z.im ∧ f z ≠ 0) →
    ContDiffOn ℝ 2 f {z : ℂ | 0 < z.im} →
    (∃ t : ℝ, ∀ z : ℂ, 0 < z.im →
     -(z.im^2 : ℂ) * (iteratedDeriv 2 (fun x : ℝ => f (z+x)) 0 + iteratedDeriv 2 (fun y : ℝ => f (z+Complex.I*y)) 0) = t*f z) →
    (∀ u v w d : ℤ, u*d-v*w=1 →
      ((N : ℤ) ∣ w → ∀ z : ℂ, 0 < z.im → f ((u*z+v)/(w*z+d)) = χ (d : ZMod N)*f z) ∧
      ∀ s : ℕ, ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im → z.im^s * ‖f ((u*z+v)/(w*z+d))‖ ≤ C) →
    (∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, 0 < z.im →
      Real.sqrt n * a n * f z = ∑ d ∈ n.divisors, χ (n/d : ℕ) * ∑ j ∈ Finset.range d, f (((n/d : ℕ) : ℂ)*z/d+(j : ℂ)/d)) →
    a 1 = 1 → χ (-1) = 1 →
    ∀ B C ε : ℝ, 0 ≤ B → 1 ≤ C → 0 < ε → ∃ K X₀ : ℝ, 0 < K ∧
    ∀ (X : ℝ) (h : ℤ) (q : ℕ) (I : Finset ℕ), X₀ ≤ X → 0 < |h| → (|h| : ℝ) ≤ X →
    1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → (∀ n ∈ I, 1 ≤ n ∧ (n : ℝ) ≤ X) → Set.OrdConnected (I : Set ℕ) →
    ∃ Q : Finset ℕ, remaining q (supp (I.filter (fun n : ℕ => 0 < (n : ℤ)+h)) h)
      Q (shifted a h) ⌊2*X⌋₊ C X (Real.log X ^ (-1+ε)) K

theorem estimates_suffice (input : TwoEstimates) : AnalyticEstimate := by
  classical
  intro N χ f a hN hf hd ht hmod hhecke ha hχ B C ε hB hC hε
  obtain ⟨A,hA,hsecond⟩ := MaassMode.second hN hf hd.continuousOn
    (show MaassMode.ModLaw χ f from hmod) (show MaassMode.Eigen χ f a from hhecke)
  obtain ⟨K,X₀,hK,est⟩ := input N χ f a hN hf hd ht hmod hhecke ha hχ B C ε hB hC hε
  have hC' : 0 < C := by linarith
  refine ⟨(A+1+K)*(2+C), max X₀ 2, by positivity, ?_⟩
  intro X h q I hX hh hhX hq hqX hI hconn
  obtain ⟨hX₀,hX₂⟩ := max_le_iff.mp hX
  have hx : 1 ≤ X := by linarith
  have hx' : 0 < X := by linarith
  have hr : 0 < Real.log X ^ (-1+ε) := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  obtain ⟨Q,hQ⟩ := est X h q I hX₀ hh hhX hq hqX hI hconn
  refine ⟨Q,fun p hp => (hQ.1 p hp).1,?_⟩
  let J := I.filter fun n : ℕ => 0 < (n:ℤ)+h
  have hJ (n) (hn : n ∈ J) : 1 ≤ n ∧ (n:ℝ) ≤ X ∧ 0 < (n:ℤ)+h := by
    obtain ⟨hni,hp⟩ := mem_filter.mp hn
    exact ⟨(hI n hni).1,(hI n hni).2,hp⟩
  have hi : Set.InjOn (fun n : ℕ => ((n:ℤ)+h).toNat) (J : Set ℕ) := by
    intro n hn m hm he
    have := (hJ n hn).2.2
    have := (hJ m hm).2.2
    dsimp at he
    omega
  refine cost_of_remaining q (supp J h) Q (shifted a h) ⌊2*X⌋₊ hA hC hx hr hK ?_
    (Nat.floor_le (by positivity)) ?_ ?_ hQ
  · intro t ht
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
    obtain ⟨_,hne,hp⟩ := hJ n hn
    refine mem_Icc.mpr ⟨by omega,Nat.le_floor ?_⟩
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hp.le, Int.cast_add, Int.cast_natCast]
    linarith [le_abs_self (h:ℝ)]
  · unfold supp
    rw [sum_image hi]
    refine le_trans (le_of_eq ?_) (hsecond X hx'.le J (fun n hn =>
      ⟨(hJ n hn).1,(hJ n hn).2.1⟩))
    refine sum_congr rfl fun n hn => ?_
    simp [shifted,Int.toNat_of_nonneg (hJ n hn).2.2.le]
  · let g := fun t => (tau C t : ℂ)
    have hg (t : ℕ) (_ : 0 < t) : ‖g t‖ ≤ MaassMode.weight C t := by
      change ‖(tau C t : ℂ)‖ ≤ tau C t
      rw [Complex.norm_real,Real.norm_of_nonneg (tau_nonneg hC t)]
    have h4 := MaassMode.weightFourth hC hx hhX (fun n hn => (hJ n hn).2) hg
    unfold supp
    rw [sum_image hi]
    simpa only [g,MaassMode.shift,Complex.norm_real,Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using h4

theorem conditional (input : TwoEstimates) : (by
  classical
  exact
    ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℂ → ℂ) (a : ℕ → ℂ), 0 < N →
    (∃ z, 0 < z.im ∧ f z ≠ 0) →
    ContDiffOn ℝ 2 f {z : ℂ | 0 < z.im} →
    (∃ t : ℝ, ∀ z : ℂ, 0 < z.im →
     -(z.im^2 : ℂ) * (iteratedDeriv 2 (fun x : ℝ => f (z+x)) 0 + iteratedDeriv 2 (fun y : ℝ => f (z+Complex.I*y)) 0) = t*f z) →
    (∀ u v w d : ℤ, u*d-v*w=1 →
      ((N : ℤ) ∣ w → ∀ z : ℂ, 0 < z.im → f ((u*z+v)/(w*z+d)) = χ (d : ZMod N)*f z) ∧
      ∀ s : ℕ, ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im → z.im^s * ‖f ((u*z+v)/(w*z+d))‖ ≤ C) →
    (∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, 0 < z.im →
      Real.sqrt n * a n * f z = ∑ d ∈ n.divisors, χ (n/d : ℕ) * ∑ j ∈ Finset.range d, f (((n/d : ℕ) : ℂ)*z/d+(j : ℂ)/d)) →
    let τ := fun (C : ℝ) (n : ℕ) => ∏ p ∈ n.primeFactors, ∏ j ∈ Finset.range (n.factorization p), (C+j)/(j+1 : ℝ)
    let mult := fun g : ℕ → ℂ => ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → g (m*n) = g m*g n
    ∀ B C ε : ℝ, 0 ≤ B → 1 ≤ C → 0 < ε → ∃ K X₀ : ℝ, 0 < K ∧
    ∀ (X : ℝ) (h b : ℤ) (q : ℕ) (I : Finset ℕ) (g : ℕ → ℂ), X₀ ≤ X → 0 < |h| → (|h| : ℝ) ≤ X →
    1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → (∀ n ∈ I, 1 ≤ n ∧ (n : ℝ) ≤ X) → Set.OrdConnected (I : Set ℕ) →
    mult g → (∀ n : ℕ, 0 < n → ‖g n‖ ≤ τ C n) →
    ‖∑ n ∈ I.filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)] ∧ 0 < (n : ℤ)+h),
      a n * g ((n : ℤ)+h).toNat‖ ≤ K*X*Real.log X ^ (-1+ε)) :=
  reduction (estimates_suffice input)

end MaassReduction
end

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace MaassReduction

structure Form {N : ℕ} (χ : DirichletCharacter ℂ N) (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop where
  level : 0 < N
  nonzero : ∃ z, 0 < z.im ∧ f z ≠ 0
  smooth : ContDiffOn ℝ 2 f {z : ℂ | 0 < z.im}
  laplace : ∃ t : ℝ, ∀ z : ℂ, 0 < z.im →
    -(z.im^2 : ℂ) * (iteratedDeriv 2 (fun x : ℝ => f (z+x)) 0 +
      iteratedDeriv 2 (fun y : ℝ => f (z+Complex.I*y)) 0) = t*f z
  modular : MaassMode.ModLaw χ f
  eigen : MaassMode.Eigen χ f a

structure LocalBounds (a : ℕ → ℂ) : Prop where
  one : a 1 = 1
  mult : ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → a (m*n) = a m * a n
  bound : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ (n.divisors.card:ℝ) * (n:ℝ)^(7/64:ℝ)

def ceilingZ (X : ℝ) : ℝ := Real.exp (Real.log X / Real.log (Real.log X) ^ 2)

def floorW (X : ℝ) : ℝ := Real.exp (Real.log (Real.log X) ^ 2)

def pool (X : ℝ) := (Icc 1 ⌊ceilingZ X⌋₊).filter fun p : ℕ => p.Prime ∧ floorW X < (p:ℝ)

def Sharp (X : ℝ) (Q : Finset ℕ) (R : ℕ → ℕ → ℂ) : Prop :=
  ∀ p ∈ Q, ∀ r ∈ Q.erase p, ∀ k : ℕ, k ≤ ⌊2*X⌋₊ →
    ‖∑ m ∈ Icc 1 k, R p m * conj (R r m)‖ ≤ X / (2 * (ceilingZ X)^4)

lemma pool_mem {X : ℝ} {p : ℕ} (hp : p ∈ pool X) :
    p.Prime ∧ floorW X < (p:ℝ) ∧ (p:ℝ) ≤ ceilingZ X := by
  obtain ⟨hi,hp,hw⟩ := mem_filter.mp hp
  exact ⟨hp,hw,(Nat.cast_le.mpr (mem_Icc.mp hi).2).trans (Nat.floor_le (Real.exp_pos _).le)⟩

def support (Xset : Finset ℕ) (h : ℤ) :=
  supp (Xset.filter (fun n => 0 < (n:ℤ)+h)) h

end MaassReduction
end
