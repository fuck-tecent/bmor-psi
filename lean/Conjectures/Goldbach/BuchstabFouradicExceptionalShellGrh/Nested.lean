import Conjectures.Goldbach.BuchstabFouradicExceptionalShellGrh.Spectrum

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

lemma two_profiles (f v : ℂ) :
    ‖f+v‖^2 ≤ 2*(‖f‖^2+‖v‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le f v) 2
  linarith only [h,sq_nonneg (‖f‖-‖v‖)]

lemma core_penalty (f u : ℂ) {t : ℝ} (h : ‖f-u‖ ≤ 2/100*t) :
    ‖u‖^2 ≤ 9/8*‖f‖^2 + 9*(2/100*t)^2 := by
  have ht : ‖u‖ ≤ ‖f‖+2/100*t := by linarith [norm_sub_norm_le u f,norm_sub_rev u f]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2,sq_nonneg (‖f‖-8*(2/100*t))]

/-- Absorb the contribution of the narrow arcs directly in the fourth moment.
    The wide-arc and narrow-arc errors are measured on the same scale t. -/
theorem nested_inequality (f v u : ℂ) (t m : ℝ)
    (hout : (v = 0 ∧ u = 0 ∧ ‖f‖ ≤ 78/100*t) ∨ ‖f-v‖ ≤ 65/1000*t)
    (hin : u = 0 ∨ (m = 1 ∧ ‖f-u‖ ≤ 2/100*t)) :
    ‖f^2-v^2‖^2 + (53/100*t^2)*‖u‖^2 ≤
      6084/10000*t^2*‖f‖^2 + 845/100000*t^2*‖v‖^2 + 1908/1000000*t^4*m^2 := by
  rcases hout with ⟨rfl,rfl,hf⟩|h
  · simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,norm_pow,mul_zero,add_zero]
    have hk := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hf 2)
      (sq_nonneg ‖f‖)
    linarith only [hk,show 0 ≤ t^4*m^2 by positivity]
  have hv : ‖f^2-v^2‖^2 ≤ 845/100000*t^2*(‖f‖^2+‖v‖^2) := by
    rw [sq_sub_sq,norm_mul,mul_pow,mul_comm (‖f+v‖^2)]
    apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h 2)
      (two_profiles f v) (sq_nonneg _) (sq_nonneg _)).trans_eq
    ring
  rcases hin with hu|⟨rfl,hf⟩
  · rw [hu,norm_zero]
    linarith only [hv,show 0 ≤ t^2*‖f‖^2 by positivity,show 0 ≤ t^4*m^2 by positivity]
  have hpen := mul_le_mul_of_nonneg_left (core_penalty f u hf) (sq_nonneg t)
  linarith only [hv,hpen,show 0 ≤ t^2*‖f‖^2 by positivity]

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open MeasureTheory AddCircle GoldbachDensityCircle Real
open scoped Topology
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def T (Z : ℝ) := √(Z*√Z)*log Z

def onArc (Z R : ℝ) (Q : ℕ) (x : AddCircle (1:ℝ)) :=
  ∃ i ∈ majorArcIndices Q, |arcCoordinate i x| ≤ arcWidth Z R i.1

def power (f : AddCircle (1:ℝ) → ℂ) := ∫ x, ‖f x‖^2 ∂haarAddCircle

structure Nested (Z R : ℝ) (Q P : ℕ) : Prop where
  pos : 1 ≤ Z
  count : 3 ≤ Q
  ordered : P ≤ Q
  radius : (P:ℝ) ≤ R
  sep : 2*R*Q < Z

structure UniformBounds (Z R : ℝ) (Q P : ℕ) : Prop where
  minor : ∀ x, ¬onArc Z R Q x → ‖F Z x‖ ≤ 78/100*T Z
  major : ∀ x, onArc Z R Q x → ‖F Z x - V Z R Q x‖ ≤ 65/1000*T Z
  core : ∀ x, onArc Z P P x → ‖F Z x - V Z P P x‖ ≤ 2/100*T Z

lemma inner_sep {Z R : ℝ} {Q P : ℕ} (g : Nested Z R Q P) :
    2*(P:ℝ)*P < Z :=
  lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left g.radius (by norm_num))
    (Nat.cast_le.mpr g.ordered) (by positivity)
    (mul_nonneg (by norm_num) ((Nat.cast_nonneg P).trans g.radius))) g.sep

lemma inner_outer {Z R : ℝ} {Q P : ℕ} (g : Nested Z R Q P) {x : AddCircle (1:ℝ)}
    (h : onArc Z P P x) : onArc Z R Q x := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨hp,hq,ha,hc⟩ := mem_majorArcIndices.mp hi
  have hz : 0 < Z := zero_lt_one.trans_le g.pos
  exact ⟨i,mem_majorArcIndices.mpr ⟨hp,hq.trans g.ordered,ha,hc⟩,
    he.trans (div_le_div_of_nonneg_right g.radius (by positivity))⟩

lemma V_off {Z R : ℝ} {Q : ℕ} {x : AddCircle (1:ℝ)} (h : ¬onArc Z R Q x) : V Z R Q x = 0 :=
  arcModel_eq_zero_of_not_mem (majorProfile Z) x
    (fun i hi => lt_of_not_ge fun ha => h ⟨i,hi,ha⟩)

lemma V_sq {Z R : ℝ} {Q : ℕ} (hz : 0 < Z) (hr : 0 ≤ R) (hd : 2*R*Q < Z)
    (x : AddCircle (1:ℝ)) : model Z Q (fun _ => R) x = V Z R Q x ^ 2 := by
  rw [model,Finset.sum_apply,V,arcModel_square _ _ _ _ hz hr hd x]

theorem point_cost {Z R : ℝ} {Q P : ℕ} (g : Nested Z R Q P) (a : UniformBounds Z R Q P)
    (x : AddCircle (1:ℝ)) :
    ‖errorWave Z Q (fun _ => R) x‖^2 + (53/100*T Z^2)*‖V Z P P x‖^2 ≤
      6084/10000*T Z^2*‖F Z x‖^2 + 845/100000*T Z^2*‖V Z R Q x‖^2 +
      1908/1000000*T Z^4*‖mask Z P x‖^2 := by
  have hz := zero_lt_one.trans_le g.pos
  rw [errorWave,V_sq hz ((Nat.cast_nonneg P).trans g.radius) g.sep]
  apply nested_inequality
  · by_cases h : onArc Z R Q x
    · exact Or.inr (a.major x h)
    exact Or.inl ⟨V_off h,V_off (fun hx => h (inner_outer g hx)),a.minor x h⟩
  by_cases h : onArc Z P P x
  · refine Or.inr ⟨?_,a.core x h⟩
    obtain ⟨i,hi,he⟩ := h
    rw [mask,arcModel_eq_of_mem _ hz (Nat.cast_nonneg _) (inner_sep g) x hi he,norm_one]
  exact Or.inl (V_off h)

lemma V_mem {Z : ℝ} (hz : 0 < Z) (R : ℝ) (Q : ℕ) :
    MemLp (V Z R Q) 2 haarAddCircle :=
  arcModel_memLp _ _ _ _ (majorProfile_continuous hz) _

lemma mask_mem (Z : ℝ) (P : ℕ) : MemLp (mask Z P) 2 haarAddCircle :=
  arcModel_memLp _ _ _ _ (fun _ => continuous_const) _

lemma wave_mem {Z : ℝ} (hz : 1 ≤ Z) : MemLp (F Z) 2 haarAddCircle :=
  (series_continuous (mangoldtWeight_summable hz)).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem nested_integral {Z R : ℝ} {Q P : ℕ} (g : Nested Z R Q P) (a : UniformBounds Z R Q P) :
    energy Z Q (fun _ => R) + 53/100*T Z^2 * power (V Z P P) ≤
      6084/10000*T Z^2 * power (F Z) + 845/100000*T Z^2 * power (V Z R Q) +
      1908/1000000*T Z^4 * power (mask Z P) := by
  have hz := zero_lt_one.trans_le g.pos
  have e := (error_mem g.pos Q (fun _ => R)).norm.integrable_sq
  have u := (V_mem hz P P).norm.integrable_sq.const_mul (53/100*T Z^2)
  have f := (wave_mem g.pos).norm.integrable_sq.const_mul (6084/10000*T Z^2)
  have v := (V_mem hz R Q).norm.integrable_sq.const_mul (845/100000*T Z^2)
  have m := (mask_mem Z P).norm.integrable_sq.const_mul (1908/1000000*T Z^4)
  have hh := integral_mono (e.add u) ((f.add v).add m) (point_cost g a)
  rw [integral_add' e u,integral_add' (f.add v) m,integral_add' f v] at hh
  simp only [integral_const_mul] at hh
  exact hh

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real GoldbachDensityCircle

def outer (Z : ℝ) := ⌊√(√Z)⌋₊
def inner (Z : ℝ) := ⌊exp (log Z/5)⌋₊
def width (Z : ℝ) := 8*(log (outer Z) + 1)*outer Z

def Large (Z : ℝ) := 216*10^16 ≤ Z

lemma scale_large {Y : ℝ} (hy : ((4*10^18:ℕ):ℝ) ≤ Y) : Large (scale Y) := by
  unfold Large scale
  norm_num at hy
  linarith

lemma large_one {Z : ℝ} (hz : Large Z) : 1 ≤ Z := by unfold Large at hz; linarith

lemma base_log {Z : ℝ} (hz : Large Z) : 42 ≤ log Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  rw [← exp_le_exp,exp_log hp, show (42:ℝ) = (42:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 42).trans
    ((by norm_num : (2.7182818286:ℝ)^42 ≤ 216*10^16).trans hz)

lemma outer_min {Z : ℝ} (hz : Large Z) : 38000 ≤ outer Z := by
  apply Nat.le_floor
  push_cast
  rw [Real.le_sqrt (by norm_num) (by positivity),
    Real.le_sqrt (by positivity) (zero_le_one.trans (large_one hz))]
  apply le_trans _ hz
  norm_num

lemma outer_max (Z : ℝ) : (outer Z:ℝ) ≤ √(√Z) := Nat.floor_le (by positivity)

lemma log_upper {Z : ℝ} (hz : Large Z) :
    log (outer Z) + 1 ≤ 28/100*log Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  have h := outer_min hz
  have hu := log_le_log (by exact_mod_cast (by omega : 0 < outer Z) : (0:ℝ) < outer Z)
    (outer_max Z)
  rw [Real.log_sqrt (by positivity),Real.log_sqrt hp.le] at hu
  linarith [base_log hz]

lemma inner_lower (Z : ℝ) : log Z/5 ≤ log ((inner Z:ℝ)+1) := by
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  simpa only [inner,Nat.cast_succ] using (Nat.lt_succ_floor (exp (log Z/5))).le

lemma inner_le {Z : ℝ} (hz : Large Z) : inner Z ≤ outer Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  apply Nat.floor_mono
  rw [← Real.le_log_iff_exp_le (by positivity),Real.log_sqrt (by positivity),Real.log_sqrt hp.le]
  linarith [base_log hz]

lemma wide_sep {Z : ℝ} (hz : Large Z) : 2*width Z*outer Z < Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  have hl := base_log hz
  have hn := log_square_small hp hl
  have hs : 16*(log (outer Z)+1)*√Z < Z := by
    apply lt_of_lt_of_le _ (show 4*√Z*log Z^2*100000 ≤ Z by linarith)
    have h : 16*(log (outer Z)+1) < 4*log Z^2*100000 := by nlinarith [log_upper hz]
    linarith only [mul_lt_mul_of_pos_right h (sqrt_pos.mpr hp)]
  apply lt_of_le_of_lt _ hs
  unfold width
  have h0 : 0 ≤ log (outer Z) := log_natCast_nonneg _
  have hh : (outer Z:ℝ)^2 ≤ √Z := (pow_le_pow_left₀
    (Nat.cast_nonneg _) (outer_max Z) 2).trans_eq (sq_sqrt (sqrt_nonneg Z))
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ log (outer Z)+1)]

lemma width_large (Z : ℝ) : (outer Z:ℝ) ≤ width Z := by
  unfold width
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [log_natCast_nonneg (outer Z)])

theorem chosen_nest {Z : ℝ} (hz : Large Z) : Nested Z (width Z) (outer Z) (inner Z) :=
  ⟨large_one hz,le_trans (by decide) (outer_min hz),inner_le hz,
    (Nat.cast_le.mpr (inner_le hz)).trans (width_large Z),wide_sep hz⟩

theorem chosen_arcs {Y : ℝ} (hy : ((4*10^18:ℕ):ℝ) ≤ Y) :
    GoodArcs Y (outer (scale Y)) (fun _ => width (scale Y)) := by
  let Z := scale Y
  have hz := scale_large hy
  have hp : 0 < Z := zero_lt_one.trans_le (large_one hz)
  have hv := outer_min hz
  have hR : 0 ≤ width Z := (Nat.cast_nonneg _).trans (width_large Z)
  refine ⟨hv,?_,?_⟩
  · intro q hq hu
    have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
    change 8*(log (outer Z)+1)/Z ≤ width Z/((q:ℝ)*Z)
    rw [div_le_div_iff₀ hp (by positivity)]
    have hl := log_natCast_nonneg (outer Z)
    have hm := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu : (q:ℝ) ≤ outer Z)
      (by positivity : 0 ≤ 8*(log (outer Z)+1)*Z)
    unfold width
    linarith only [hm]
  intro q hq hu
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq'' : 0 < (q:ℝ) := by linarith
  change width Z / ((q:ℝ)*Z) < 1/2
  rw [div_lt_iff₀ (by positivity)]
  have h1 : 1 ≤ (outer Z:ℝ) := by exact_mod_cast (by have := outer_min (Z:=Z) hz; omega : 1 ≤ outer Z)
  have hs : 2*width Z*outer Z < Z := wide_sep hz
  linarith only [hs,mul_le_mul_of_nonneg_left h1 hR,mul_le_mul_of_nonneg_right hq' hp.le]

lemma decay {L : ℝ} (h : 42 ≤ L) : 2*L ≤ 13/10 * exp (L/10) := by
  have he : 65 ≤ exp (42/10) := by
    rw [show (42:ℝ)/10 = (4:ℕ)*(1:ℝ) + 1/5 by norm_num,exp_add,exp_nat_mul]
    have hc : 2718/1000 ≤ exp 1 := by linarith [exp_one_gt_d9]
    have hd := add_one_le_exp (1/5)
    exact (by norm_num : (65:ℝ) ≤ (2718/1000)^4*(1/5+1)).trans
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) hc 4) hd (by norm_num) (by positivity))
  rw [show L/10 = 42/10 + (L-42)/10 by ring,exp_add]
  have ht := mul_le_mul he (add_one_le_exp ((L-42)/10)) (by linarith) (by positivity)
  linarith

theorem inner_budget {Z : ℝ} (hz : Large Z) :
    2*(inner Z:ℝ)^2*log Z ≤ 13/10 * √Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  have h0 := log_nonneg (large_one hz)
  have hh : (inner Z:ℝ)^2 ≤ exp (log Z/5)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.floor_le (exp_pos _).le) _
  have he : exp (log Z/5)^2 * exp (log Z/10) = √Z := by
    rw [sq,← exp_add,← exp_add,show log Z/5 + log Z/5 + log Z/10 = log Z/2 by ring,
      sqrt_eq_rpow,rpow_def_of_pos hp]
    ring_nf
  linarith only [mul_le_mul_of_nonneg_left (decay (base_log hz)) (sq_nonneg (exp (log Z/5))),
    mul_le_mul_of_nonneg_right hh h0,he]

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real GoldbachDensityCircle AddCircle MeasureTheory
open scoped Topology
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def L2unit (Z : ℝ) := Z*log Z

theorem scale_identity {Z : ℝ} (hz : Large Z) :
    T Z ^ 2 * L2unit Z = volumeScale Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  unfold T L2unit volumeScale
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  ring

lemma inner_gain {Z : ℝ} (hz : Large Z) :
    88/1000 * L2unit Z ≤ power (V Z (inner Z) (inner Z)) := by
  have hp := zero_lt_one.trans_le (large_one hz)
  apply le_trans _ (V_lower hp (inner_sep (chosen_nest hz)))
  unfold L2unit
  linarith only [mul_le_mul_of_nonneg_left (inner_lower Z) hp.le]

lemma outer_cost {Z : ℝ} (hz : Large Z) :
    power (V Z (width Z) (outer Z)) ≤ 28/100 * L2unit Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  have g := chosen_nest hz
  apply (V_upper hp ((Nat.cast_nonneg _).trans g.radius) g.sep g.count).trans
  unfold L2unit
  linarith only [mul_le_mul_of_nonneg_left (log_upper hz) hp.le]

lemma inner_cost {Z : ℝ} (hz : Large Z) :
    T Z ^ 2 * power (mask Z (inner Z)) ≤ 13/10 * L2unit Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  apply (mul_le_mul_of_nonneg_left (mask_upper hp (inner_sep (chosen_nest hz)))
    (sq_nonneg (T Z))).trans
  have hl := log_nonneg (large_one hz)
  have hh := mul_le_mul_of_nonneg_left (inner_budget hz) (mul_nonneg (sqrt_nonneg Z) hl)
  unfold T L2unit
  rw [mul_pow,sq_sqrt (by positivity)]
  have he : √Z * log Z * (13 / 10 * √Z) = 13 / 10 * (Z*log Z) := by
    linear_combination 13/10*log Z * sq_sqrt hp.le
  apply le_trans _ (hh.trans_eq he)
  exact le_of_eq (by field_simp)

def Pointwise (Z : ℝ) := UniformBounds Z (width Z) (outer Z) (inner Z)

theorem energy_bound {Z : ℝ} (hz : Large Z) (ha : Pointwise Z)
    (hm : power (F Z) ≤ 505/1000*L2unit Z) :
    energy Z (outer Z) (fun _ => width Z) ≤ 27/100 * volumeScale Z := by
  have hh := nested_integral (chosen_nest hz) ha
  have hu := mul_le_mul_of_nonneg_left (inner_gain hz) (sq_nonneg (T Z))
  have hv := mul_le_mul_of_nonneg_left (outer_cost hz) (sq_nonneg (T Z))
  have hc := mul_le_mul_of_nonneg_left (inner_cost hz) (sq_nonneg (T Z))
  have hf := mul_le_mul_of_nonneg_left hm (sq_nonneg (T Z))
  have hp := zero_lt_one.trans_le (large_one hz)
  have hl := log_nonneg (large_one hz)
  have hs : 0 ≤ L2unit Z := mul_nonneg hp.le hl
  rw [← scale_identity hz]
  linarith only [hh,hu,hv,hc,hf,mul_nonneg (sq_nonneg (T Z)) hs]

theorem fouradic_from_pointwise {Y : ℝ} (hy : ((4*10^18:ℕ):ℝ) ≤ Y)
    (ha : Pointwise (scale Y)) (hm : power (F (scale Y)) ≤ 505/1000*L2unit (scale Y)) :
    E Y - E (Y/4) ≤ 145/100*√Y*log Y^3 :=
  shell_from_energy hy (chosen_arcs hy) (energy_bound (scale_large hy) ha hm)

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open MeasureTheory Complex Real Set Filter
open scoped FourierTransform Topology

def cauchy (a b : ℝ) : ℝ := 2*a / (a^2 + (2*π*b)^2)

lemma cauchy_nonneg {a : ℝ} (ha : 0 < a) (b : ℝ) : 0 ≤ cauchy a b := by
  unfold cauchy
  positivity

lemma cauchy_int {a : ℝ} (ha : 0 < a) : Integrable (cauchy a) := by
  let m := min (a^2) 1
  have hm : 0 < m := lt_min (sq_pos_of_pos ha) zero_lt_one
  have hc : 1 ≤ (2*π)^2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  apply ((integrable_inv_one_add_sq.const_mul m⁻¹).const_mul (2*a)).mono'
  · exact (by unfold cauchy; fun_prop : Measurable (cauchy a)).aestronglyMeasurable
  filter_upwards with b
  rw [Real.norm_eq_abs,abs_of_nonneg (cauchy_nonneg ha b),cauchy,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_inv_rev]
  apply inv_anti₀ (by positivity)
  have h₁ := min_le_left (a^2) 1
  have h₂ := (min_le_right (a^2) 1).trans hc
  dsimp [m] at *
  nlinarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sq_nonneg b)]

def wave (a t : ℝ) : ℂ := Complex.exp ((-a:ℂ) * ↑|t|)

lemma wave_int {a : ℝ} (ha : 0 < a) : Integrable (wave a) := by
  let g := (Ioi (0:ℝ)).indicator (fun t : ℝ => Complex.exp ((-a:ℂ)*t))
  have hg : Integrable g := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioi
    exact integrableOn_exp_mul_complex_Ioi (by simpa using (neg_neg_of_pos ha)) 0
  refine (hg.add hg.comp_neg).congr ?_
  have hne : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  filter_upwards [hne] with t ht
  rcases lt_or_gt_of_ne ht with hn|hp
  · simp [g,wave,hn,hn.not_gt,abs_of_neg hn]
  · simp [g,wave,hp,hp.not_gt,abs_of_pos hp]

theorem cauchy_fourier {a : ℝ} (ha : 0 < a) (b : ℝ) :
    𝓕 (wave a) b = (cauchy a b:ℂ) := by
  let g (t : ℝ) := Complex.exp ((↑(-2*π*t*b):ℂ)*I) * wave a t
  have hg : Integrable g := by
    apply (wave_int ha).norm.mono'
    · exact (by unfold g wave; fun_prop : Continuous g).aestronglyMeasurable
    filter_upwards with t
    simp [g,Complex.norm_exp]
  let u : ℂ := -(a:ℂ) - 2*π*b*I
  let v : ℂ := -(a:ℂ) + 2*π*b*I
  have hu : u.re < 0 := by simp [u,ha]
  have hv : v.re < 0 := by simp [v,ha]
  have h₁ : (∫ t in Ioi (0:ℝ), g t) = -1/u := by
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi
      (g:=fun t : ℝ => Complex.exp (u*t)) ?_) ?_
    · intro t ht
      have h : 0 < t := ht
      unfold g wave
      rw [← Complex.exp_add,abs_of_pos h]
      congr 1
      unfold u
      push_cast
      ring
    rw [integral_exp_mul_complex_Ioi hu]
    simp
  have h₂ : (∫ t in Iic (0:ℝ), g t) = -1/v := by
    rw [← neg_zero (G:=ℝ),← integral_comp_neg_Ioi]
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi
      (g:=fun t : ℝ => Complex.exp (v*t)) ?_) ?_
    · intro t ht
      have h : 0 < t := ht
      dsimp only [g,wave]
      rw [← Complex.exp_add,abs_neg,abs_of_pos h]
      congr 1
      unfold v
      push_cast
      ring
    rw [integral_exp_mul_complex_Ioi hv]
    simp
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ t, g t) = _
  rw [← integral_add_compl measurableSet_Ioi hg,compl_Ioi,h₁,h₂]
  have hnu : u ≠ 0 := by intro h; rw [h] at hu; exact lt_irrefl _ hu
  have hnv : v ≠ 0 := by intro h; rw [h] at hv; exact lt_irrefl _ hv
  have he : u*v = ((a:ℂ)^2+(2*π*b)^2) := by
    unfold u v
    ring_nf
    simp [Complex.I_sq]
  rw [cauchy]
  push_cast
  rw [← he]
  field_simp
  unfold u v
  ring

open AddCircle in
theorem cauchy_mode {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ b : ℝ, (cauchy a b:ℂ)*fourier (n:ℤ) (b:AddCircle (1:ℝ))) = (Real.exp (-a*n):ℂ) := by
  have hh : Integrable (𝓕 (wave a)) := by
    rw [show 𝓕 (wave a) = fun b => (cauchy a b:ℂ) from funext (cauchy_fourier ha)]
    exact (cauchy_int ha).ofReal
  have hc : Continuous (wave a) := by unfold wave; fun_prop
  have hi := (wave_int ha).fourierInv_fourier_eq hh (hc.continuousAt (x:=(n:ℝ)))
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul,wave,
    abs_of_nonneg (Nat.cast_nonneg _)] at hi
  apply Eq.trans _ (hi.trans (by push_cast; rfl))
  apply integral_congr_ae
  filter_upwards with b
  rw [cauchy_fourier ha,smul_eq_mul,fourier_coe_apply,mul_comm]
  push_cast
  congr 2
  ring

theorem cauchy_one {a : ℝ} (ha : 0 < a) : (∫ b, cauchy a b) = 1 := by
  have hh := cauchy_mode ha 0
  simpa [integral_complex_ofReal] using hh

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open ArithmeticFunction MeasureTheory GoldbachDensityCircle Real AddCircle
open scoped Topology
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def mass0 (Z : ℝ) := ∑' n, ‖mangoldtWeight Z n‖

lemma weight_norm (Z : ℝ) (n : ℕ) :
    ‖mangoldtWeight Z n‖ = vonMangoldt n * Real.exp (-(n:ℝ)/Z) := by
  rw [mangoldtWeight,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact mul_nonneg vonMangoldt_nonneg (exp_pos _).le

lemma F_zero (Z : ℝ) : F Z 0 = (mass0 Z:ℂ) := by
  simp only [mass0,weight_norm]
  simp [F,positiveFrequencySeries,Complex.ofReal_tsum,mangoldtWeight]

lemma F_le {Z : ℝ} (hz : 1 ≤ Z) (t : AddCircle (1:ℝ)) : ‖F Z t‖ ≤ mass0 Z := by
  have h : Summable (fun n : ℕ => ‖mangoldtWeight Z n * fourier (n:ℤ) t‖) := by
    simpa using mangoldtWeight_summable hz
  apply (norm_tsum_le_tsum_norm h).trans_eq
  simp [mass0]

lemma weight_comparison {Z : ℝ} (hz : 0 < Z) (n : ℕ) :
    ‖mangoldtWeight Z n‖^2 ≤ (Real.log Z - 1) * ‖mangoldtWeight (Z/2) n‖ +
      (1/2) * ‖mangoldtWeight Z n‖ := by
  rw [weight_norm,weight_norm]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  have hv : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hu := Real.log_le_sub_one_of_pos (div_pos hn' hz)
  rw [Real.log_div hn'.ne' hz.ne'] at hu
  have hw : vonMangoldt n ≤ Real.log Z - 1 + n/Z := by linarith [vonMangoldt_le_log (n:=n)]
  have he : n/Z * Real.exp (-(n:ℝ)/Z) ≤ 1/2 := by
    rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have ht := Real.add_one_le_exp ((n:ℝ)/Z-1)
    have hx : Real.exp ((n:ℝ)/Z) = Real.exp ((n:ℝ)/Z-1)*Real.exp 1 := by
      rw [← Real.exp_add,sub_add_cancel]
    linarith [mul_le_mul_of_nonneg_left
      (by linarith [exp_one_gt_d9] : (2:ℝ) ≤ Real.exp 1) (Real.exp_pos ((n:ℝ)/Z-1)).le]
  have hh : Real.exp (-(n:ℝ)/(Z/2)) = Real.exp (-(n:ℝ)/Z)^2 := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  rw [hh]
  have ha := mul_le_mul_of_nonneg_right hw (Real.exp_pos (-(n:ℝ)/Z)).le
  have hb : vonMangoldt n * Real.exp (-(n:ℝ)/Z) ≤
      (Real.log Z - 1)*Real.exp (-(n:ℝ)/Z) + 1/2 := by linarith
  linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg hv (Real.exp_pos (-(n:ℝ)/Z)).le)]

theorem power_from_mass {Z : ℝ} (hz : Large Z)
    (h1 : mass0 Z ≤ 1001/1000*Z) (h2 : mass0 (Z/2) ≤ 502/1000*Z) :
    power (F Z) ≤ 505/1000*L2unit Z := by
  have hz1 := large_one hz
  have hp := zero_lt_one.trans_le hz1
  have hz2 : 1 ≤ Z/2 := by unfold Large at hz; linarith
  have hl := base_log hz
  have hs := ((mangoldtWeight_summable hz2).mul_left (Real.log Z-1)).add
    ((mangoldtWeight_summable hz1).mul_left (1/2:ℝ))
  have hh := hs.of_nonneg_of_le (fun n => sq_nonneg ‖mangoldtWeight Z n‖) (weight_comparison hp)
  rw [power,F,series_energy (mangoldtWeight_summable hz1)]
  apply (hh.tsum_le_tsum (weight_comparison hp) hs).trans
  rw [Summable.tsum_add ((mangoldtWeight_summable hz2).mul_left (Real.log Z-1))
    ((mangoldtWeight_summable hz1).mul_left (1/2:ℝ)),tsum_mul_left,tsum_mul_left]
  change (Real.log Z-1)*mass0 (Z/2) + (1/2)*mass0 Z ≤ _
  unfold L2unit
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ Real.log Z-1),
    mul_le_mul_of_nonneg_left hl hp.le,hp]

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open MeasureTheory GoldbachDensityCircle AddCircle
open scoped Topology
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def smooth (Z b : ℝ) := (cauchy Z⁻¹ b:ℂ)*F Z (b:AddCircle (1:ℝ))

lemma smooth_cont {Z : ℝ} (hz : 1 ≤ Z) : Continuous (smooth Z) := by
  have hc := series_continuous (mangoldtWeight_summable hz)
  have hu : Continuous (cauchy Z⁻¹) := by
    unfold cauchy
    exact continuous_const.div (show Continuous (fun b : ℝ => (Z⁻¹)^2 + (2*Real.pi*b)^2) by fun_prop) (fun b => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (inv_pos.mpr (zero_lt_one.trans_le hz))) (sq_nonneg _)))
  exact (Complex.continuous_ofReal.comp hu).mul (hc.comp (by fun_prop))

lemma smooth_int {Z : ℝ} (hz : 1 ≤ Z) : Integrable (smooth Z) := by
  have hp := inv_pos.mpr (zero_lt_one.trans_le hz)
  apply ((cauchy_int hp).mul_const (mass0 Z)).mono'
  · exact (smooth_cont hz).aestronglyMeasurable
  filter_upwards with b
  rw [smooth,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cauchy_nonneg hp _)]
  exact mul_le_mul_of_nonneg_left (F_le hz _) (cauchy_nonneg hp _)

theorem smooth_integral {Z : ℝ} (hz : 1 ≤ Z) :
    (∫ b, smooth Z b) = (mass0 (Z/2):ℂ) := by
  have hp := inv_pos.mpr (zero_lt_one.trans_le hz)
  let g (n : ℕ) (b : ℝ) := (cauchy Z⁻¹ b:ℂ) * (mangoldtWeight Z n *
    fourier (n:ℤ) (b:AddCircle (1:ℝ)))
  have he (b : ℝ) : smooth Z b = ∑' n, g n b := by
    unfold smooth F positiveFrequencySeries g
    rw [tsum_mul_left]
  have hnorm (n : ℕ) (b : ℝ) : ‖g n b‖ = cauchy Z⁻¹ b * ‖mangoldtWeight Z n‖ := by
    simp only [g,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cauchy_nonneg hp b)]
    simp
  have hi (n : ℕ) : Integrable (g n) := by
    apply ((cauchy_int hp).mul_const ‖mangoldtWeight Z n‖).mono'
    · have hk : Continuous (cauchy Z⁻¹) := by
        unfold cauchy
        exact continuous_const.div (show Continuous (fun b : ℝ => (Z⁻¹)^2 + (2*Real.pi*b)^2) by fun_prop) (fun b => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (inv_pos.mpr (zero_lt_one.trans_le hz))) (sq_nonneg _)))
      have hc : Continuous (g n) := (Complex.continuous_ofReal.comp hk).mul
        (continuous_const.mul ((fourier (n:ℤ)).continuous.comp (by fun_prop)))
      exact hc.aestronglyMeasurable
    filter_upwards with b
    exact (hnorm n b).le
  have hs : Summable (fun n => ∫ b, ‖g n b‖) := by
    simp_rw [hnorm,integral_mul_const,cauchy_one hp,one_mul]
    exact mangoldtWeight_summable hz
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hi hs,mass0,Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  have hfun : g n = fun b => mangoldtWeight Z n * ((cauchy Z⁻¹ b:ℂ) *
      fourier (n:ℤ) (b:AddCircle (1:ℝ))) := by
    funext b
    unfold g
    ring
  rw [hfun,integral_const_mul,cauchy_mode hp,weight_norm,mangoldtWeight,← Complex.ofReal_mul,
    mul_assoc,← Real.exp_add]
  congr 3
  ring

theorem smooth_real {Z : ℝ} (hz : 1 ≤ Z) :
    (∫ b : ℝ, cauchy Z⁻¹ b * (F Z (b:AddCircle (1:ℝ))).re) = mass0 (Z/2) := by
  have h := integral_re (smooth_int hz)
  rw [smooth_integral hz] at h
  change (∫ b, (smooth Z b).re) = _ at h
  simpa [smooth] using h

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real

/-- Upper tangent using the difference of two normalized Cauchy kernels. -/
lemma cauchy_tangent {a : ℝ} (ha : 0 < a) (b : ℝ) :
    cauchy a b * (cauchy a b/2) ≤ (501*a⁻¹) *
      (cauchy (999/1000*a) b - 999/1000 * cauchy a b) := by
  let x := (2*π*b)^2
  have hx : 0 ≤ x := sq_nonneg _
  change 2*a/(a^2+x)*(2*a/(a^2+x)/2) ≤
    501*a⁻¹*(2*(999/1000*a)/((999/1000*a)^2+x)-999/1000*(2*a/(a^2+x)))
  field_simp
  nlinarith [sq_nonneg a]

lemma cauchy_far {a b : ℝ} (ha : 0 < a) (hb : 4000*a ≤ |b|) :
    1001/1000*cauchy a b ≤ 1/1500*cauchy (4000*a) b := by
  have hs : (4000*a)^2 ≤ (2*π*b)^2 := by
    have h : |b| ≤ 2*π*|b| := le_mul_of_one_le_left (abs_nonneg _) (by linarith [pi_gt_three])
    have hh := pow_le_pow_left₀ (by positivity) (hb.trans h) 2
    simpa only [mul_pow,sq_abs] using hh
  unfold cauchy
  have h1 := sq_nonneg a
  field_simp
  nlinarith

def majorant (a b : ℝ) :=
  501*a⁻¹*(cauchy (999/1000*a) b - 999/1000*cauchy a b) +
    a⁻¹/10000*cauchy a b + a⁻¹/1500*cauchy (4000*a) b

lemma cauchy_compare {a b x : ℝ} (ha : 0 < a)
    (hn : |b| ≤ 4000*a → x ≤ cauchy a b/2 + a⁻¹/10000)
    (hg : x ≤ 1001/1000*a⁻¹) : cauchy a b * x ≤ majorant a b := by
  have hh := cauchy_tangent ha b
  have hk := cauchy_nonneg ha b
  have h0 : 0 ≤ cauchy a b * (cauchy a b / 2) := by positivity
  have ht := cauchy_nonneg (by positivity : 0 < 4000*a) b
  unfold majorant
  rcases le_total |b| (4000*a) with h|h
  · linarith only [hh,mul_le_mul_of_nonneg_left (hn h) hk,
      show 0 ≤ a⁻¹/1500*cauchy (4000*a) b by positivity]
  linarith only [hh,h0,mul_le_mul_of_nonneg_left hg hk,
    mul_le_mul_of_nonneg_left (cauchy_far ha h) (inv_pos.mpr ha).le,
    show 0 ≤ a⁻¹/10000*cauchy a b by positivity]

open MeasureTheory

theorem cauchy_average {a : ℝ} (ha : 0 < a) :
    Integrable (majorant a) ∧ (∫ b, majorant a b) ≤ 502/1000*a⁻¹ := by
  have hi := cauchy_int ha
  have hj := cauchy_int (by positivity : 0 < 999/1000*a)
  have hk := cauchy_int (by positivity : 0 < 4000*a)
  have h1 := (hj.sub (hi.const_mul (999/1000))).const_mul (501*a⁻¹)
  have h2 := hi.const_mul (a⁻¹/10000)
  have h3 := hk.const_mul (a⁻¹/1500)
  have hu := (h1.add h2).add h3
  refine ⟨hu,?_⟩
  have hr := integral_add' (h1.add h2) h3
  apply hr.trans_le
  rw [integral_add' h1 h2,
    integral_const_mul,integral_const_mul,integral_const_mul,
    integral_sub' hj (hi.const_mul (999/1000)),integral_const_mul,
    cauchy_one ha,cauchy_one (by positivity : 0 < 999/1000*a),cauchy_one (by positivity : 0 < 4000*a)]
  linarith only [inv_pos.mpr ha]

end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real MeasureTheory AddCircle GoldbachDensityCircle
open scoped Topology
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

lemma inner_min {Z : ℝ} (hz : Large Z) : 4000 ≤ inner Z := by
  apply Nat.le_floor
  have h := base_log hz
  apply le_trans _ (exp_le_exp.mpr (show (8:ℕ)*(1:ℝ)+2/5 ≤ log Z/5 by norm_num; linarith))
  rw [exp_add,exp_nat_mul]
  apply le_trans _ (mul_le_mul
    (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9] : 2718/1000 ≤ exp 1) 8)
    (add_one_le_exp (2/5)) (by norm_num) (by positivity))
  norm_num

lemma unit_loss {Z : ℝ} (hz : Large Z) : 2/100*T Z ≤ Z/10000 := by
  have hp := zero_lt_one.trans_le (large_one hz)
  have hh := log_square_small hp (base_log hz)
  have hh' := mul_le_mul_of_nonneg_left hh hp.le
  have h2 : (2/100*T Z)^2 ≤ (Z/10000)^2 := by
    rw [mul_pow,T,mul_pow,sq_sqrt (by positivity)]
    linarith only [hh',sq_nonneg Z]
  exact le_of_sq_le_sq h2 (by positivity)

lemma profile_one (Z b : ℝ) : (majorProfile Z 1 b).re = cauchy Z⁻¹ b / 2 := by
  simp [majorProfile,cauchy,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

lemma core_pole {Z : ℝ} (hz : Large Z) (ha : Pointwise Z)
    (b : ℝ) (hb : |b| ≤ 4000*Z⁻¹) :
    (F Z (b:AddCircle (1:ℝ))).re ≤ cauchy Z⁻¹ b/2 + Z/10000 := by
  have hp := zero_lt_one.trans_le (large_one hz)
  have hh : 4000 ≤ (inner Z:ℝ) := by exact_mod_cast inner_min hz
  have hq : 1 ≤ inner Z := le_trans (by decide) (inner_min hz)
  have hi : (1,0) ∈ majorArcIndices (inner Z) := mem_majorArcIndices.mpr
    ⟨by decide,hq,by decide,by decide⟩
  have hw : |b| ≤ arcWidth Z (inner Z) 1 := by
    rw [arcWidth,Nat.cast_one,one_mul,div_eq_mul_inv]
    exact hb.trans (mul_le_mul_of_nonneg_right hh (by positivity))
  have hs := inner_sep (chosen_nest hz)
  have ht := hw.trans_lt (arcWidth_lt_half hp (Nat.cast_nonneg _) hs (by decide) hq)
  have he : arcCoordinate (1,0) (b:AddCircle (1:ℝ)) = b :=
    arcCoordinate_of_lift ht (by simp [arcCenter])
  have hx : |arcCoordinate (1,0) (b:AddCircle (1:ℝ))| ≤ arcWidth Z (inner Z) 1 := he.symm ▸ hw
  have hu := (ha.core _ ⟨(1,0),hi,hx⟩).trans (unit_loss hz)
  rw [V,arcModel_eq_of_mem _ hp (Nat.cast_nonneg _) hs _ hi hx,he] at hu
  have hr := (Complex.re_le_norm _).trans hu
  rw [Complex.sub_re,profile_one] at hr
  linarith

theorem undamped_bound {Z : ℝ} (hz : Large Z) (ha : Pointwise Z) :
    mass0 Z ≤ 1001/1000*Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  have hh := core_pole hz ha 0 (by rw [abs_zero]; positivity)
  have ht : cauchy Z⁻¹ 0 / 2 = Z := by unfold cauchy; field_simp; ring
  rw [ht,AddCircle.coe_zero,F_zero,Complex.ofReal_re] at hh
  linarith

theorem doubled_damping {Z : ℝ} (hz : Large Z) (ha : Pointwise Z) :
    mass0 (Z/2) ≤ 502/1000*Z := by
  have hp := zero_lt_one.trans_le (large_one hz)
  have hi := smooth_int (large_one hz)
  have hint : Integrable (fun b : ℝ => cauchy Z⁻¹ b*(F Z (b:AddCircle (1:ℝ))).re) := by
    simpa [smooth] using hi.re
  have hc := cauchy_average (inv_pos.mpr hp)
  rw [inv_inv] at hc
  rw [← smooth_real (large_one hz)]
  apply le_trans _ hc.2
  apply integral_mono hint hc.1
  intro b
  apply cauchy_compare (inv_pos.mpr hp)
  · rw [inv_inv]
    exact core_pole hz ha b
  rw [inv_inv]
  exact (Complex.re_le_norm _).trans
    ((F_le (large_one hz) _).trans (undamped_bound hz ha))

theorem parseval_budget {Z : ℝ} (hz : Large Z) (ha : Pointwise Z) :
    power (F Z) ≤ 505/1000*L2unit Z :=
  power_from_mass hz (undamped_bound hz ha) (doubled_damping hz ha)

theorem shell_of_three_bounds {Y : ℝ} (hy : ((4*10^18:ℕ):ℝ) ≤ Y)
    (ha : Pointwise (scale Y)) :
    E Y - E (Y/4) ≤ 145/100*√Y*log Y^3 :=
  fouradic_from_pointwise hy ha (parseval_budget (scale_large hy) ha)

end
end PrimePairSieve.Shell
