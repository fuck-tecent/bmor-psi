import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSepCube

/-!
A separated majorant for the change of levels. The fourth-power spline admits
an elementary dyadic expansion, avoiding any differentiability assumptions
on the auxiliary tests.
-/

noncomputable section
open MeasureTheory ComplexConjugate
namespace Dwork.Tau.Mean.Geom
namespace Separation

private def radius (t : Plane) := min 8 (max 0 t.1)
private def height (t : Plane) := min 1000 (max (-1000) t.2)
private def scale (z : ℝ) := min 2 (max 1 z)

private lemma radius_range (t : Plane) : 0 ≤ radius t ∧ radius t ≤ 8 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

private lemma height_range (t : Plane) : -1000 ≤ height t ∧ height t ≤ 1000 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

private lemma scale_range (z : ℝ) : 1 ≤ scale z ∧ scale z ≤ 2 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

private lemma radius_meas : Measurable radius :=
  measurable_const.min (measurable_const.max measurable_fst)

private lemma height_meas : Measurable height :=
  measurable_const.min (measurable_const.max measurable_snd)

private def phase (κ : ℝ) : Kernel :=
  fun t u z => κ * (radius t * radius u * (height t - height u)) / scale z

private def cap (a b : ℝ) := 256000 * |a| + 4 * |b| + 1

private lemma cap_pos (a b : ℝ) : 0 < cap a b := by unfold cap; positivity

private def dot (a b κ : ℝ) (hk : 0 ≤ κ) (hk' : κ ≤ 1) : Dot (cap a b) where
  x t := radius t * (height t + 1000) / 32000
  y t := radius t / 16
  z z := scale z / 4
  p u := a * κ * 32000 * radius u
  q u := -(a * κ * 16 * radius u * (height u + 1000))
  r _ := 4*b
  mx := (radius_meas.mul (height_meas.add_const _)).div_const _
  my := radius_meas.div_const _
  mp := radius_meas.const_mul _
  mq := ((radius_meas.const_mul _).mul (height_meas.add_const _)).neg
  mr := measurable_const
  bx t := by
    have h := radius_range t
    have h' := height_range t
    constructor
    · exact div_nonneg (mul_nonneg h.1 (by linarith)) (by norm_num)
    · have : radius t * (height t + 1000) ≤ 8 * 2000 :=
        mul_le_mul h.2 (by linarith) (by linarith) (by norm_num)
      linarith
  by' t := by
    have h := radius_range t
    constructor <;> linarith
  bz z := by
    have h := scale_range z
    constructor <;> linarith
  bp u := by
    obtain ⟨hr,huR⟩ := radius_range u
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hk,
      abs_of_pos (by norm_num : (0:ℝ)<32000)]
    calc
      _ ≤ |a| * 1 * 32000 * 8 := by gcongr
      _ ≤ cap a b := by unfold cap; linarith [abs_nonneg b]
  bq u := by
    obtain ⟨hr,huR⟩ := radius_range u
    have ht : 0 ≤ height u + 1000 := by linarith [(height_range u).1]
    have hu : height u + 1000 ≤ 2000 := by linarith [(height_range u).2]
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hk,
      abs_of_pos (by norm_num : (0:ℝ)<16), abs_of_nonneg ht]
    calc
      _ ≤ |a| * 1 * 16 * 8 * 2000 := by gcongr
      _ ≤ cap a b := by unfold cap; linarith [abs_nonneg b]
  br _ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]
    unfold cap
    linarith [abs_nonneg a]

private lemma dot_eval (a b κ : ℝ) (hk : 0 ≤ κ) (hk' : κ ≤ 1) (t u : Plane) (z : ℝ) :
    (dot a b κ hk hk').eval t u z * (scale z)⁻¹ = a * phase κ t u z + b := by
  have hz : 0 < scale z := lt_of_lt_of_le zero_lt_one (scale_range z).1
  simp only [Dot.eval, dot, phase]
  field_simp
  ring

private lemma inv_cost : Cost 1 (fun _ _ z => (scale z)⁻¹) := by
  refine (Cost.atom (p := fun _ => 1) (q := fun _ => 1) (w := fun z => (scale z)⁻¹)
    zero_lt_one measurable_const measurable_const (by simp) (by simp) ?_).congr ?_
  · intro z
    have hz := (scale_range z).1
    rw [abs_inv, abs_of_nonneg (zero_le_one.trans hz)]
    exact inv_le_one_of_one_le₀ hz
  · intros; ring

private def Uniform (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 → Cost C (fun t u z => f (phase κ t u z))

private lemma Uniform.congr {f g : ℝ → ℝ} (hf : Uniform f)
    (h : ∀ x, f x = g x) : Uniform g := by
  rwa [← funext h]

private lemma Uniform.const (a : ℝ) : Uniform (fun _ => a) :=
  ⟨|a|+1, fun _ _ _ => Cost.const a⟩

private lemma Uniform.add {f g : ℝ → ℝ} (hf : Uniform f) (hg : Uniform g) :
    Uniform (fun t => f t + g t) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  exact ⟨C+D, fun κ h h' => (hC κ h h').add (hD κ h h')⟩

private lemma Uniform.mul {f g : ℝ → ℝ} (hf : Uniform f) (hg : Uniform g) :
    Uniform (fun t => f t * g t) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  exact ⟨C*D, fun κ h h' => (hC κ h h').mul (hD κ h h')⟩

private lemma Uniform.sub {f g : ℝ → ℝ} (hf : Uniform f) (hg : Uniform g) :
    Uniform (fun t => f t - g t) :=
  (hf.add ((Uniform.const (-1)).mul hg)).congr fun _ => by ring

private lemma Uniform.pow {f : ℝ → ℝ} (hf : Uniform f) (n : ℕ) :
    Uniform (fun t => (f t)^n) := by
  obtain ⟨C,hC⟩ := hf
  exact ⟨C^n, fun κ h h' => (hC κ h h').pow n⟩

private lemma Uniform.linear (a b : ℝ) : Uniform (fun t => a*t+b) := by
  refine ⟨(cap a b + cap a b + cap a b) * 1, fun κ hk hk' => ?_⟩
  exact (((dot a b κ hk hk').eval_cost (cap_pos a b)).mul inv_cost).congr
    (dot_eval a b κ hk hk')

private lemma Uniform.truncated (a b : ℝ) : Uniform (fun t => (max (a*t+b) 0)^4) := by
  refine ⟨Dot.total (cap a b) * 1^4, fun κ hk hk' => ?_⟩
  refine (((dot a b κ hk hk').positive_cost (cap_pos a b)).mul (inv_cost.pow 4)).congr ?_
  intro t u z
  have hz : 0 ≤ (scale z)⁻¹ := inv_nonneg.mpr (zero_le_one.trans (scale_range z).1)
  dsimp only
  rw [← dot_eval a b κ hk hk' t u z, ← mul_pow, max_mul_of_nonneg _ _ hz, zero_mul]

private def poly (t : ℝ) := 1 + 4*t + 10*t^2 + 20*t^3

private lemma Uniform.poly {f : ℝ → ℝ} (hf : Uniform f) :
    Uniform (fun t => poly (f t)) :=
  (((Uniform.const 1).add ((Uniform.const 4).mul hf)).add
    ((Uniform.const 10).mul (hf.pow 2))).add ((Uniform.const 20).mul (hf.pow 3))

private lemma poly_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ poly t := by
  unfold poly
  positivity

private lemma poly_identity (t : ℝ) :
    t^4 * poly (1-t) + (t-1)^4 * poly t = 1 := by
  unfold poly
  ring

private def ramp (t : ℝ) :=
  (max t 0)^4 * poly (1-t) + (max (t-1) 0)^4 * poly t

private lemma ramp_uniform (a b : ℝ) : Uniform (fun t => ramp (a*t+b)) := by
  have h := Uniform.linear a b
  have h' : Uniform (fun t => (max (a*t+b-1) 0)^4) :=
    (Uniform.truncated a (b-1)).congr fun _ => by rw [← add_sub_assoc]
  exact ((Uniform.truncated a b).mul ((Uniform.const 1).sub h).poly).add (h'.mul h.poly)

private lemma ramp_zero {t : ℝ} (h : t ≤ 0) : ramp t = 0 := by
  simp [ramp, max_eq_right h, max_eq_right (show t - 1 ≤ 0 by linarith)]

private lemma ramp_one {t : ℝ} (h : 1 ≤ t) : ramp t = 1 := by
  rw [ramp, max_eq_left (by linarith : 0 ≤ t), max_eq_left (sub_nonneg.mpr h)]
  exact poly_identity t

private lemma ramp_bound (t : ℝ) : 0 ≤ ramp t ∧ ramp t ≤ 1 := by
  rcases le_total t 0 with ht | ht
  · rw [ramp_zero ht]; norm_num
  rcases le_total 1 t with ht' | ht'
  · rw [ramp_one ht']; norm_num
  rw [ramp, max_eq_left ht, max_eq_right (sub_nonpos.mpr ht')]
  norm_num
  exact ⟨mul_nonneg (by positivity) (poly_nonneg _ (sub_nonneg.mpr ht')),
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (poly_nonneg t ht))).trans
      (poly_identity t).le⟩

private def cut (x : ℝ) := ramp (2*x-1) - ramp (x-2)

private lemma cut_zero {x : ℝ} (hx : x ≤ 1/2) : cut x = 0 := by
  rw [cut, ramp_zero (by linarith : 2*x-1 ≤ 0), ramp_zero (by linarith : x-2 ≤ 0), sub_zero]

private lemma cut_end {x : ℝ} (hx : 3 ≤ x) : cut x = 0 := by
  rw [cut, ramp_one (by linarith : 1 ≤ 2*x-1), ramp_one (by linarith : 1 ≤ x-2), sub_self]

private lemma cut_good : LevelCut cut := by
  refine ⟨fun x => ?_, fun x hx hx' => ?_, fun x hx => ?_⟩
  · by_cases h : x ≤ 2
    · rw [cut, ramp_zero (by linarith : x-2 ≤ 0), sub_zero]
      exact ramp_bound _
    · rw [cut, ramp_one (by linarith : 1 ≤ 2*x-1)]
      have := ramp_bound (x-2)
      constructor <;> linarith
  · rw [cut, ramp_one (by linarith : 1 ≤ 2*x-1), ramp_zero (by linarith : x-2 ≤ 0), sub_zero]
  · exact ⟨le_of_not_gt (fun h => hx (cut_zero h.le)), le_of_not_gt (fun h => hx (cut_end h.le))⟩

private lemma cut_uniform : Uniform (fun t => cut |t|) := by
  have h (a : ℝ) : Uniform (fun t => cut (a*t)) := by
    refine ((ramp_uniform (2*a) (-1)).sub (ramp_uniform a (-2))).congr ?_
    intro t
    unfold cut
    ring_nf
  refine ((h 1).add (h (-1))).congr ?_
  intro t
  rw [one_mul, neg_one_mul]
  rcases le_total t 0 with ht | ht
  · rw [abs_of_nonpos ht, cut_zero (by linarith : t ≤ 1/2), zero_add]
  · rw [abs_of_nonneg ht, cut_zero (by linarith : -t ≤ 1/2), add_zero]

private lemma abs_phase {κ x y x' y' z : ℝ} (hk : 0 ≤ κ)
    (hx : 1/8 ≤ x) (hx' : x ≤ 8) (hy : |y| ≤ 1000)
    (hu : 1/8 ≤ x') (hu' : x' ≤ 8) (hv : |y'| ≤ 1000) (hz : 1 ≤ z) (hz' : z ≤ 2) :
    |phase κ (x,y) (x',y') z| = κ * |x*x'*(y-y')| / z := by
  simp only [phase, radius, height, scale,
    max_eq_right (show 0 ≤ x by linarith), min_eq_right hx',
    max_eq_right (show 0 ≤ x' by linarith), min_eq_right hu',
    max_eq_right (abs_le.mp hy).1, min_eq_right (abs_le.mp hy).2,
    max_eq_right (abs_le.mp hv).1, min_eq_right (abs_le.mp hv).2, max_eq_right hz,
    min_eq_right hz', abs_div, abs_of_nonneg (zero_le_one.trans hz)]
  rw [abs_mul κ, abs_of_nonneg hk]

end Separation
open Separation

theorem level_split : ∃ (ω : ℝ → ℝ) (C : ℝ), 0 < C ∧ LevelCut ω ∧ LevelSplit ω C := by
  obtain ⟨C,hC⟩ := cut_uniform
  refine ⟨cut, |C|+1, by positivity, cut_good, fun κ hk hk' => ?_⟩
  obtain ⟨I, hI, c, p, q, w, hc, hs, hm, hb, hw, he⟩ := hC κ hk hk'
  have ha : HasSum (fun i => ‖(c i:ℂ)‖) C := by
    refine hs.congr_fun fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc i)]
  refine ⟨I,hI,fun i => (c i:ℂ),fun i t => (p i t:ℂ),fun i t => (q i t:ℂ),
    fun i z => (w i z:ℂ), ha.summable, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha.tsum_eq]; linarith [le_abs_self C]
  · intro i
    exact ⟨Complex.continuous_ofReal.measurable.comp (hm i).1,
      Complex.continuous_ofReal.measurable.comp (hm i).2⟩
  · intro i t
    simpa using hb i t
  · intro i z _ _
    simpa using hw i z
  · intro x y x' y' z hx hx' hy hu hu' hv hz hz'
    have h := (he (x,y) (x',y') z).map Complex.ofRealCLM Complex.ofRealCLM.continuous
    rw [← abs_phase hk hx hx' hy hu hu' hv hz hz']
    simpa [Function.comp_def] using h

end Dwork.Tau.Mean.Geom
