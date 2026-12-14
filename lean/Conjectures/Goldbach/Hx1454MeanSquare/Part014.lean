import Conjectures.Goldbach.Hx1454MeanSquare.Part000
import Mathlib

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.ArcCoefficient -/
section
namespace HXMS19.Collision

open AddCircle MeasureTheory Metric Finset

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

lemma fourier_chord (m : ℕ) (t : AddCircle (1 : ℝ)) :
    ‖fourier (m : ℤ) t - 1‖ ≤ 2 * Real.pi * m * ‖t‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  let y := x - round x
  have hz : ((round x : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨round x, by simp [zsmul_eq_mul]⟩
  have hy : (y : AddCircle (1 : ℝ)) = ↑x := by
    rw [show y = x - round x from rfl, AddCircle.coe_sub, hz, sub_zero]
  have hnorm : ‖(x : AddCircle (1 : ℝ))‖ = |y| := UnitAddCircle.norm_eq
  rw [hnorm, ← hy, fourier_coe_apply]
  have he : 2 * (Real.pi : ℂ) * Complex.I * (m : ℤ) * y / (1 : ℝ) =
      Complex.I * ((2 * Real.pi * m * y : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * m)]

theorem arc_lower {R : ℝ} {m : ℕ} (hr : 0 < R) (hr' : 2*R ≤ 1)
    (hm : (m:ℝ)*R ≤ 1/16) :
    R ≤ ‖fourierCoeff ((Metric.closedBall (0 : AddCircle (1:ℝ)) R).indicator (fun _ => (1:ℂ))) (-(m:ℤ))‖ := by
  let s := Metric.closedBall (0 : AddCircle (1 : ℝ)) R
  have hvol : volume.real s = 2 * R := by
    rw [Measure.real, AddCircle.volume_closedBall, min_eq_right hr', ENNReal.toReal_ofReal]
    positivity
  have hi : IntegrableOn (fourier (m : ℤ)) s volume :=
    (fourier _).continuous.continuousOn.integrableOn_compact isClosed_closedBall.isCompact
  have herr : ‖∫ t in s, fourier (m : ℤ) t - 1‖ ≤ 1 / 2 * volume.real s := by
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun t ht => ?_
    have ht' : ‖t‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right, s] using ht
    calc
      _ ≤ 2 * Real.pi * m * ‖t‖ := fourier_chord m t
      _ ≤ 2 * 4 * m * R := by gcongr; exact Real.pi_lt_four.le
      _ ≤ 1 / 2 := by linarith
  rw [integral_sub hi (integrable_const _), norm_sub_rev, hvol] at herr
  have hlower := (norm_sub_norm_le _ _).trans herr
  rw [setIntegral_const, hvol, norm_smul, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
    at hlower
  rw [fourierCoeff, neg_neg, integral_haarAddCircle, inv_one, one_smul,
    ← Set.indicator_smul, integral_indicator measurableSet_closedBall]
  simp only [smul_eq_mul, mul_one]
  change R ≤ ‖∫ t in s, fourier (m : ℤ) t‖
  linarith

end HXMS19.Collision
end

/- Goldbach19.ArcOverlap -/
section
namespace HXMS19.Collision

open AddCircle MeasureTheory Metric Finset

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem arc_overlap {ι : Type} (s : Finset ι) (x : ι → AddCircle (1:ℝ)) (w : ι → ℂ)
    {R B : ℝ} (hr : 0 < R) (hr' : 2*R ≤ 1) (hw : ∀ i ∈ s, ‖w i‖ ≤ B) :
    (∫ t : AddCircle (1:ℝ), ‖∑ i ∈ s,
      (Metric.closedBall (x i) R).indicator (fun _ => w i) t‖^2 ∂haarAddCircle) ≤
      2*R * B^2 * ∑ i ∈ s, ((s.filter (fun j => ‖x i - x j‖ ≤ 2*R)).card : ℝ) := by
  classical
  rw [integral_haarAddCircle, inv_one, one_smul]
  let near (i : ι) := s.filter (fun j => ‖x i - x j‖ ≤ 2 * R)
  let f (i : ι) := (closedBall (x i) R).indicator (fun _ => B ^ 2 * ((near i).card : ℝ))
  have hf : ∀ i ∈ s, Integrable (f i) volume := fun i _ =>
    (integrable_const _).indicator measurableSet_closedBall
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (integrable_finsetSum s hf) ?_) ?_
  · refine Filter.Eventually.of_forall fun t => ?_
    
    let A := s.filter (fun i => t ∈ closedBall (x i) R)
    have hnear (i : ι) (hi : i ∈ A) : A ⊆ near i := by
      intro j hj
      refine mem_filter.mpr ⟨(mem_filter.mp hj).1, ?_⟩
      rw [← dist_eq_norm, two_mul]
      apply (dist_triangle (x i) t (x j)).trans
      rw [dist_comm (x i) t]
      exact add_le_add (mem_closedBall.mp (mem_filter.mp hi).2)
        (mem_closedBall.mp (mem_filter.mp hj).2)
    have hnorm : ‖∑ i ∈ A, w i‖ ≤ (A.card : ℝ) * B := by
      refine (norm_sum_le A w).trans ?_
      simpa only [sum_const, nsmul_eq_mul] using
        (sum_le_sum fun i hi => hw i (mem_filter.mp hi).1 :
          ∑ i ∈ A, ‖w i‖ ≤ ∑ _i ∈ A, B)
    calc
      _ = ‖∑ i ∈ A, w i‖ ^ 2 := by simp [A, sum_filter, Set.indicator]
      _ ≤ ((A.card : ℝ) * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = ∑ _i ∈ A, B ^ 2 * (A.card : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ A, B ^ 2 * ((near i).card : ℝ) := by
        apply sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (hnear i hi)))
          (sq_nonneg B)
      _ = ∑ i ∈ s, f i t := by simp [A, f, sum_filter, Set.indicator]
  · rw [integral_finsetSum s hf, Finset.mul_sum]
    apply le_of_eq
    refine sum_congr rfl fun i _ => ?_
    dsimp only [f]
    rw [integral_indicator_const _ measurableSet_closedBall, Measure.real_def,
      AddCircle.volume_closedBall, min_eq_right hr', ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul, ← mul_assoc]

end HXMS19.Collision
end

/- Goldbach19.ArcBessel -/
section
namespace HXMS19.Collision

open GoldbachDensityCircle MeasureTheory Metric AddCircle Finset

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem bessel_neg (E : Finset ℕ) (F : AddCircle (1:ℝ) → ℂ)
    (h : MemLp F 2 haarAddCircle) :
    ∑ m ∈ E, ‖fourierCoeff F (-(m:ℤ))‖^2 ≤ ∫ t, ‖F t‖^2 ∂haarAddCircle := by
  let u : ℕ ↪ ℤ := ⟨fun n => -(n:ℤ),fun i j h => by simpa using h⟩
  have hp := hasSum_sq_fourierCoeff h.toLp
  rw [fourierCoeff_congr_ae h.coeFn_toLp] at hp
  have bound := hp.summable.sum_le_tsum (E.map u) (fun _ _ => sq_nonneg _)
  rw [sum_map,hp.tsum_eq] at bound
  apply bound.trans_eq
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with t ht
  rw [ht]

variable {ι : Type} {R B : ℝ}

noncomputable def arc (a : AddCircle (1:ℝ)) (R : ℝ) (w : ℂ) : AddCircle (1:ℝ) → ℂ :=
  (closedBall a R).indicator (fun _ => w)

theorem arc_coeff (a : AddCircle (1:ℝ)) (R : ℝ) (w : ℂ) (m : ℕ) :
    fourierCoeff (arc a R w) (-(m:ℤ)) =
      w * fourier (m:ℤ) a * fourierCoeff (arc 0 R 1) (-(m:ℤ)) := by
  classical
  have h : arc a R w = fun t => w * arc 0 R 1 (t-a) := by
    funext t
    simp only [arc,Set.indicator_apply,mem_closedBall,dist_eq_norm,sub_zero]
    split <;> simp
  rw [h,fourierCoeff.const_mul, fourierCoeff_translate, neg_neg, mul_assoc]

theorem smooth_bessel (s : Finset ι) (x : ι → AddCircle (1:ℝ)) (w : ι → ℂ)
    (E : Finset ℕ) (hr : 0 < R) (hr' : 2*R ≤ 1)
    (hm : ∀ m ∈ E, (m:ℝ)*R ≤ 1/16) :
    R^2 * ∑ m ∈ E, ‖∑ i ∈ s, w i * fourier (m:ℤ) (x i)‖^2 ≤
      ∫ t, ‖∑ i ∈ s, arc (x i) R (w i) t‖^2 ∂haarAddCircle := by
  let g := fun i => arc (x i) R (w i)
  let F := ∑ i ∈ s, g i
  have hg (i : ι) : MemLp (g i) 2 haarAddCircle :=
    (memLp_const (w i)).indicator measurableSet_closedBall.nullMeasurableSet
  have hF : MemLp F 2 haarAddCircle := by
    unfold F
    rw [show ∑ i ∈ s, g i = fun t => ∑ i ∈ s, g i t from funext fun t => Finset.sum_apply t s g]
    exact memLp_finsetSum s (fun i _ => hg i)
  apply le_trans _ ((bessel_neg E F hF).trans ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro m hme
    unfold F
    rw [fourierCoeff.sum s g (fun i _ => (hg i).integrable (by norm_num)),Finset.sum_apply]
    have hsum : ∑ i ∈ s, fourierCoeff (g i) (-(m:ℤ)) =
        (∑ i ∈ s, w i * fourier (m:ℤ) (x i)) * fourierCoeff (arc 0 R 1) (-(m:ℤ)) := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => arc_coeff (x i) R (w i) m
    rw [hsum,norm_mul,mul_pow]
    rw [mul_comm (R^2)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le (arc_lower hr hr' (hm m hme)) 2) (sq_nonneg _)
  · unfold F
    simp only [Finset.sum_apply, g, le_refl]

theorem arc_bessel (s : Finset ι) (x : ι → AddCircle (1:ℝ)) (w : ι → ℂ)
    (E : Finset ℕ) (hr : 0 < R) (hr' : 2*R ≤ 1)
    (hw : ∀ i ∈ s, ‖w i‖ ≤ B) (hm : ∀ m ∈ E, (m:ℝ)*R ≤ 1/16) :
    R^2 * ∑ m ∈ E, ‖∑ i ∈ s, w i * fourier (m:ℤ) (x i)‖^2 ≤
      2*R * B^2 * ∑ i ∈ s, ((s.filter (fun j => ‖x i - x j‖ ≤ 2*R)).card : ℝ) := by
  exact (smooth_bessel s x w E hr hr' hm).trans (arc_overlap s x w hr hr' hw)

theorem large_sieve (s : Finset ι) (x : ι → AddCircle (1:ℝ)) (w : ι → ℂ)
    (E : Finset ℕ) {Z : ℝ} (hz : 1 ≤ Z)
    (hw : ∀ i ∈ s, ‖w i‖ ≤ B) (hm : ∀ m ∈ E, (m:ℝ) ≤ Z) :
    ∑ m ∈ E, ‖∑ i ∈ s, w i * fourier (m:ℤ) (x i)‖^2 ≤
      32*Z * B^2 * ∑ i ∈ s, ((s.filter (fun j => ‖x i - x j‖ ≤ 1/(8*Z))).card : ℝ) := by
  let R := 1/(16*Z)
  have hz' : 0 < Z := zero_lt_one.trans_le hz
  have hr : 0 < R := by unfold R; positivity
  have hu : 2*R = 1/(8*Z) := by unfold R; ring
  have ht : 2*R ≤ 1 := by rw [hu,div_le_iff₀ (by positivity)]; linarith
  have hp (m : ℕ) (h : m ∈ E) : (m:ℝ) * R ≤ 1/16 := by
    apply (mul_le_mul_of_nonneg_right (hm m h) hr.le).trans_eq
    unfold R
    field_simp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  have hc := arc_bessel s x w E hr ht hw hp
  rw [hu] at hc
  apply hc.trans_eq
  rw [← mul_assoc,← mul_assoc,show R^2 * (32*Z) = 1/(8*Z) by unfold R; field_simp; ring]

theorem signed_collision (s : Finset ι) (x : ι → AddCircle (1:ℝ)) (w : ι → ℂ)
    (E : Finset ℕ) (b : ℕ → ℂ) {Z : ℝ} (hz : 1 ≤ Z)
    (hw : ∀ i ∈ s, ‖w i‖ ≤ B) (hm : ∀ m ∈ E, (m:ℝ) ≤ Z) :
    ‖∑ m ∈ E, b m * ∑ i ∈ s, w i * fourier (m:ℤ) (x i)‖^2 ≤
      (∑ m ∈ E, ‖b m‖^2) * (32*Z * B^2 *
        ∑ i ∈ s, ((s.filter (fun j => ‖x i - x j‖ ≤ 1/(8*Z))).card : ℝ)) := by
  let F (m : ℕ) := ∑ i ∈ s, w i * fourier (m:ℤ) (x i)
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul]
  apply (sum_mul_sq_le_sq_mul_sq E (fun m => ‖b m‖) (fun m => ‖F m‖)).trans
  exact mul_le_mul_of_nonneg_left (large_sieve s x w E hz hw hm) (sum_nonneg fun _ _ => sq_nonneg _)

theorem bilinear (J : Finset ι) (θ : ι → AddCircle (1:ℝ)) (ρ : ι → ℂ)
    (S E : Finset ℕ) (a b : ℕ → ℂ) {Z : ℝ} (hz : 1 ≤ Z)
    (hρ : ∀ i ∈ J, ‖ρ i‖ ≤ 1) (ha : ∀ s ∈ S, ‖a s‖ ≤ B)
    (hm : ∀ m ∈ E, (m:ℝ) ≤ Z) :
    ‖∑ i ∈ J, ρ i * ∑ s ∈ S, ∑ m ∈ E,
      a s * b m * fourier ((s*m:ℕ):ℤ) (θ i)‖^2 ≤
      (∑ m ∈ E, ‖b m‖^2) * (32*Z * B^2 *
        ∑ p ∈ J ×ˢ S, (((J ×ˢ S).filter (fun q =>
          ‖p.2 • θ p.1 - q.2 • θ q.1‖ ≤ 1/(8*Z))).card : ℝ)) := by
  let x (p : ι × ℕ) := p.2 • θ p.1
  let w (p : ι × ℕ) := ρ p.1 * a p.2
  have hw : ∀ p ∈ J ×ˢ S, ‖w p‖ ≤ B := by
    intro p hp
    obtain ⟨hi,hs⟩ := mem_product.mp hp
    rw [show w p = ρ p.1 * a p.2 from rfl,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hρ _ hi)).trans (ha _ hs)
  apply le_trans _ (signed_collision _ x w E b hz hw hm)
  apply le_of_eq
  congr 2
  simp only [sum_product,mul_sum]
  rw [sum_comm (s := E)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := E)]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro m _
  have h : fourier ((s*m:ℕ):ℤ) (θ i) = fourier (m:ℤ) (s • θ i) := by
    rw [fourier_apply,fourier_apply,Nat.mul_comm s m,natCast_zsmul,natCast_zsmul,mul_smul]
  rw [h]
  change _ = b m * (ρ i * a s * fourier (m:ℤ) (s • θ i))
  ring

end HXMS19.Collision
end

/- Goldbach19.JointSieve -/
section
namespace HXMS19.Collision

open MeasureTheory Metric AddCircle Finset

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ι : Type} {D R : ℝ}

private theorem slice_bound (s : Finset ι) (x y : ι → AddCircle (1:ℝ))
    (E : Finset ℕ) (hd : 1 ≤ D) (he : ∀ a ∈ E, (a:ℝ) ≤ D)
    (t : AddCircle (1:ℝ)) :
    (∑ a ∈ E, ‖∑ i ∈ s, arc (y i) R (fourier (a:ℤ) (x i)) t‖^2) ≤
    32*D * ∑ i ∈ s, (closedBall (y i) R).indicator (fun _ =>
      ((s.filter (fun j => ‖x i - x j‖ ≤ 1/(8*D) ∧ ‖y i - y j‖ ≤ 2*R)).card:ℝ)) t := by
  classical
  let A := s.filter (fun i => t ∈ closedBall (y i) R)
  have hsub (i : ι) (hi : i ∈ A) :
      (A.filter (fun j => ‖x i - x j‖ ≤ 1/(8*D))) ⊆
      s.filter (fun j => ‖x i - x j‖ ≤ 1/(8*D) ∧ ‖y i - y j‖ ≤ 2*R) := by
    intro j hj
    obtain ⟨hj,hx⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨(mem_filter.mp hj).1,hx,?_⟩
    rw [← dist_eq_norm,two_mul]
    apply (dist_triangle (y i) t (y j)).trans
    rw [dist_comm (y i) t]
    exact add_le_add (mem_closedBall.mp (mem_filter.mp hi).2) (mem_closedBall.mp (mem_filter.mp hj).2)
  have hs := large_sieve A x (fun _ => 1) E hd
    (B := 1) (fun _ _ => norm_one.le) he
  simp only [one_mul,one_pow,mul_one] at hs
  have eq (a : ℕ) :
      ∑ i ∈ s, arc (y i) R (fourier (a:ℤ) (x i)) t =
        ∑ i ∈ A, fourier (a:ℤ) (x i) := by
    simp only [A, arc, sum_filter, Set.indicator_apply]
  simp_rw [eq]
  apply hs.trans
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  calc
    _ ≤ ∑ i ∈ A, ((s.filter (fun j =>
          ‖x i - x j‖ ≤ 1/(8*D) ∧ ‖y i - y j‖ ≤ 2*R)).card:ℝ) :=
      sum_le_sum fun i hi => Nat.cast_le.mpr (card_le_card (hsub i hi))
    _ = _ := by simp only [A,sum_filter,Set.indicator_apply]

private theorem slice_integrable (s : Finset ι) (y : ι → AddCircle (1:ℝ)) (w : ι → ℂ) :
    Integrable (fun t => ‖∑ i ∈ s, arc (y i) R (w i) t‖^2) haarAddCircle := by
  have h : MemLp (fun t => ∑ i ∈ s, arc (y i) R (w i) t) (↑(2:ℕ)) haarAddCircle := by
    apply memLp_finsetSum
    exact fun i _ => (memLp_const (w i)).indicator measurableSet_closedBall.nullMeasurableSet
  exact h.integrable_norm_pow (by decide)

theorem joint_sieve (s : Finset ι) (x y : ι → AddCircle (1:ℝ)) (E F : Finset ℕ)
    (hd : 1 ≤ D) (he : ∀ a ∈ E, (a:ℝ) ≤ D) (hf : ∀ b ∈ F, (b:ℝ) ≤ D) :
    (∑ a ∈ E, ∑ b ∈ F,
      ‖∑ i ∈ s, fourier (a:ℤ) (x i) * fourier (b:ℤ) (y i)‖^2) ≤
    (32*D)^2 * ∑ i ∈ s, ((s.filter (fun j =>
      ‖x i - x j‖ ≤ 1/(8*D) ∧ ‖y i - y j‖ ≤ 1/(8*D))).card:ℝ) := by
  classical
  let R := 1/(16*D)
  have hD := zero_lt_one.trans_le hd
  have hr : 0 < R := by unfold R; positivity
  have hu : 2*R = 1/(8*D) := by unfold R; ring
  have ht : 2*R ≤ 1 := by rw [hu,div_le_iff₀ (by positivity)]; linarith
  have hp (b : ℕ) (h : b ∈ F) : (b:ℝ) * R ≤ 1/16 := by
    apply (mul_le_mul_of_nonneg_right (hf b h) hr.le).trans_eq
    unfold R
    field_simp
  let K (i : ι) := ((s.filter (fun j =>
    ‖x i - x j‖ ≤ 1/(8*D) ∧ ‖y i - y j‖ ≤ 2*R)).card:ℝ)
  let g (i : ι) := (closedBall (y i) R).indicator (fun _ => K i)
  let f (a : ℕ) (t : AddCircle (1:ℝ)) :=
    ‖∑ i ∈ s, arc (y i) R (fourier (a:ℤ) (x i)) t‖^2
  have hi : ∀ a ∈ E, Integrable (f a) haarAddCircle :=
    fun a _ => slice_integrable s y (fun i => fourier (a:ℤ) (x i))
  have hg : ∀ i ∈ s, Integrable (g i) haarAddCircle :=
    fun i _ => (integrable_const _).indicator measurableSet_closedBall
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  rw [mul_sum]
  calc
    _ ≤ ∑ a ∈ E, ∫ t, f a t ∂haarAddCircle :=
      sum_le_sum fun a _ => smooth_bessel s y (fun i => fourier (a:ℤ) (x i)) F hr ht hp
    _ = ∫ t, ∑ a ∈ E, f a t ∂haarAddCircle := (integral_finsetSum E hi).symm
    _ ≤ ∫ t, 32*D * ∑ i ∈ s, g i t ∂haarAddCircle :=
      integral_mono (integrable_finsetSum E hi) ((integrable_finsetSum s hg).const_mul _)
        (fun t => slice_bound s x y E hd he t)
    _ = 32*D * (2*R * ∑ i ∈ s, K i) := by
      rw [integral_const_mul,integral_finsetSum s hg]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      dsimp only [g]
      rw [integral_haarAddCircle,inv_one,one_smul,integral_indicator_const _ measurableSet_closedBall,
        Measure.real_def,AddCircle.volume_closedBall,min_eq_right ht,
        ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
    _ = _ := by
      have hh : 32*D*(2*R) = R^2*(32*D)^2 := by unfold R; field_simp; ring
      rw [← mul_assoc,hh,mul_assoc]
      simp only [K,hu]

end HXMS19.Collision
end

/- Goldbach19.OrbitChord -/
section
namespace HXMS19.Collision

open AddCircle Finset

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem orbit_chord {a b u v l L M : ℕ} {θ φ : AddCircle (1:ℝ)} {Z : ℝ}
    (hz : 0 < Z) (hl : l < L)
    (hm : ∀ m ∈ range M, (m:ℝ)*L ≤ Z/2)
    (ha : ‖a • θ - b • φ‖ ≤ 1/(8*Z))
    (hu : ‖u • θ - v • φ‖ ≤ 1/(8*Z)) :
    (M:ℝ)/2 ≤ ‖∑ m ∈ range M,
      fourier ((a + l*u : ℕ):ℤ) (m • θ) *
      fourier ((b + l*v : ℕ):ℤ) (m • (-φ))‖ := by
  let t := (a + l*u) • θ + (b + l*v) • (-φ)
  have ht : t = (a • θ - b • φ) + l • (u • θ - v • φ) := by
    dsimp only [t]
    rw [smul_neg, add_smul, add_smul, mul_smul, mul_smul, smul_sub]
    abel
  have ht' : ‖t‖ ≤ (L:ℝ) / (8*Z) := by
    have hl' : (l:ℝ) + 1 ≤ L := by exact_mod_cast Nat.succ_le_of_lt hl
    rw [ht]
    calc
      _ ≤ ‖a • θ - b • φ‖ + ‖l • (u • θ - v • φ)‖ := norm_add_le _ _
      _ ≤ 1 / (8*Z) + l * (1 / (8*Z)) := add_le_add ha (norm_nsmul_le.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
      _ = ((l:ℝ) + 1) / (8*Z) := by ring
      _ ≤ (L:ℝ) / (8*Z) := by gcongr
  have hprod (m : ℕ) :
      fourier ((a + l*u : ℕ):ℤ) (m • θ) *
      fourier ((b + l*v : ℕ):ℤ) (m • (-φ)) = fourier (m:ℤ) t := by
    simp only [fourier_apply, natCast_zsmul, t, smul_add, toCircle_add, Circle.coe_mul]
    rw [smul_comm (a + l*u) m, smul_comm (b + l*v) m]
  simp_rw [hprod]
  have herr : ‖∑ m ∈ range M, (fourier (m:ℤ) t - 1)‖ ≤ ∑ _m ∈ range M, (1/2:ℝ) := by
    refine norm_sum_le_of_le _ fun m hmem => ?_
    calc
      _ ≤ 2 * Real.pi * m * ‖t‖ := fourier_chord m t
      _ ≤ 2 * 4 * m * ((L:ℝ) / (8*Z)) := by gcongr; exact Real.pi_lt_four.le
      _ = (m:ℝ) * L / Z := by ring
      _ ≤ 1 / 2 := (div_le_iff₀ hz).2 (by linarith [hm m hmem])
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at herr
  rw [norm_sub_rev] at herr
  have hlower := (norm_sub_norm_le _ _).trans herr
  rw [Complex.norm_natCast] at hlower
  linarith

end HXMS19.Collision
end
