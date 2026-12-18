import Conjectures.Erdos.P82.Part009

section SourceTransformShift
namespace Bounty.Regular82.Transform
open Finset
open scoped Classical symmDiff
noncomputable section
variable {I H J Y F Z : Type*} [Fintype H] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def spectrum (μ : I → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ) (i : I) (z : Z) : ℝ :=
  ∑ y, μ i y * χ z (p y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_bound (μ : I → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ) (ε : J → Y → ℝ)
    (hμ : ∀ i y, 0 ≤ μ i y) (hn : ∀ i, ∑ y, μ i y = 1)
    (hχ : ∀ z y, |χ z y| = 1) (he : ∀ j y, |ε j y| = 1)
    (i : I) (U : Finset J) (z : Z) : |coeff μ p χ ε i U z| ≤ 1 := by
  unfold coeff
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, Finset.abs_prod, he, hχ, prod_const_one, mul_one,
    abs_of_nonneg (hμ _ _), hn, le_refl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mcoeff_bound (ν : H → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ) (ε : J → Y → ℝ)
    (f : (H → Y) → ℝ) (hν : ∀ i y, 0 ≤ ν i y) (hn : ∀ i, ∑ y, ν i y = 1)
    (hχ : ∀ z y, |χ z y| = 1) (he : ∀ j y, |ε j y| = 1) (hf : ∀ x, |f x| ≤ 1)
    (A : H → Finset J) (z : Z) : |mcoeff ν p χ ε f A z| ≤ 1 := by
  unfold mcoeff
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (Spectrum.joint_sum ν hn).le)
  refine sum_le_sum fun x _ => ?_
  simp only [abs_mul, Finset.abs_prod, he, hχ, prod_const_one, mul_one,
    abs_of_nonneg (hν _ _)]
  exact mul_le_of_le_one_left (Spectrum.joint_nonneg ν hν x) (hf x)
omit [Fintype Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem signs_unit (p : Y → F) (χ : Z → F → ℝ) (ε : J → Y → ℝ) (r : J → Z)
    (σ : J → ℝ) (hε : ∀ j y, ε j y = σ j * χ (r j) (p y))
    (hσ : ∀ j, |σ j| = 1) (hχ : ∀ z y, |χ z y| = 1) (j : J) (y : Y) :
    |ε j y| = 1 := by rw [hε, abs_mul, hσ, hχ, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_square (x : ℝ) (hx : |x| = 1) : x * x = 1 := by
  rw [← sq, ← sq_abs, hx, one_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prod_delta (e : J → ℝ) (he : ∀ j, |e j| = 1) (U V : Finset J) :
    (∏ j ∈ U ∆ V, e j) = (∏ j ∈ U, e j) * ∏ j ∈ V, e j := by
  rw [Finset.symmDiff_def, prod_union disjoint_sdiff_sdiff,
    ← prod_inter_mul_prod_sdiff U V e, ← prod_inter_mul_prod_sdiff V U e, inter_comm V U,
    mul_mul_mul_comm (∏ j ∈ U ∩ V, e j), unit_square (∏ j ∈ U ∩ V, e j) (by simp [Finset.abs_prod, he]), one_mul]
variable [AddCommMonoid Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def shift (r : J → Z) (U : Finset J) := ∑ j ∈ U, r j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shift_delta (r : J → Z) (hbin : ∀ z : Z, z + z = 0) (U V : Finset J) :
    shift r (U ∆ V) = shift r U + shift r V := by
  unfold shift
  rw [Finset.symmDiff_def, sum_union disjoint_sdiff_sdiff,
    ← sum_inter_add_sum_sdiff U V r, ← sum_inter_add_sum_sdiff V U r, inter_comm V U,
    /- term -/ add_add_add_comm (∑ j ∈ U ∩ V, r j), hbin, zero_add]
omit [Fintype Y] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem support_sign (p : Y → F) (χ : Z → F → ℝ) (ε : J → Y → ℝ)
    (r : J → Z) (σ : J → ℝ) (hε : ∀ j y, ε j y = σ j * χ (r j) (p y))
    (hzero : ∀ y, χ 0 y = 1) (hadd : ∀ z w y, χ (z+w) y = χ z y * χ w y)
    (U : Finset J) (y : Y) :
    (∏ j ∈ U, ε j y) = (∏ j ∈ U, σ j) * χ (shift r U) (p y) := by
  rw [shift, char_sum (fun z => χ z (p y)) (hzero _) (fun z w => hadd z w _) U r]
  simp only [hε, prod_mul_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_shift (μ : I → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ) (ε : J → Y → ℝ)
    (r : J → Z) (σ : J → ℝ) (hε : ∀ j y, ε j y = σ j * χ (r j) (p y))
    (hσ : ∀ j, |σ j| = 1)
    (hzero : ∀ y, χ 0 y = 1) (hadd : ∀ z w y, χ (z+w) y = χ z y * χ w y)
    (i : I) (U : Finset J) (z : Z) :
    |coeff μ p χ ε i U z| = |spectrum μ p χ i (z + shift r U)| := by
  have h : coeff μ p χ ε i U z = (∏ j ∈ U, σ j) * spectrum μ p χ i (z + shift r U) := by
    rw [coeff, spectrum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [support_sign p χ ε r σ hε hzero hadd, hadd]
    ring
  rw [h, abs_mul]
  simp [Finset.abs_prod, hσ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mcoeff_shift (ν : H → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ) (ε : J → Y → ℝ)
    (f : (H → Y) → ℝ) (r : J → Z) (σ : J → ℝ)
    (hε : ∀ j y, ε j y = σ j * χ (r j) (p y)) (hσ : ∀ j, |σ j| = 1)
    (hχ : ∀ z y, |χ z y| = 1) (hzero : ∀ y, χ 0 y = 1)
    (hadd : ∀ z w y, χ (z+w) y = χ z y * χ w y)
    (B : H → Finset J) (U : Finset J) (z : Z) :
    |mcoeff ν p χ ε f (fun i => B i ∆ U) (z + shift r U)| = |mcoeff ν p χ ε f B z| := by
  let a := ∏ j ∈ U, σ j
  have he := signs_unit p χ ε r σ hε hσ hχ
  have key (i : H) (y : Y) :
      ν i y * χ (z + shift r U) (p y) * (∏ j ∈ B i ∆ U, ε j y) =
        a * (ν i y * χ z (p y) * ∏ j ∈ B i, ε j y) := by
    rw [hadd, prod_delta (fun j => ε j y) (fun j => he j y) (B i) U,
      support_sign p χ ε r σ hε hzero hadd U y]
    calc
      _ = a * (ν i y * χ z (p y) * ∏ j ∈ B i, ε j y) *
          (χ (shift r U) (p y) * χ (shift r U) (p y)) := by unfold a; ring
      _ = _ := by rw [unit_square _ (hχ _ _), mul_one]
  have h : mcoeff ν p χ ε f (fun i => B i ∆ U) (z + shift r U) =
      a ^ Fintype.card H * mcoeff ν p χ ε f B z := by
    rw [mcoeff, mcoeff, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [key]
    rw [prod_mul_distrib, prod_const, card_univ, mul_left_comm]
  rw [h, abs_mul, abs_pow]
  simp [a, Finset.abs_prod, hσ]
end
end Bounty.Regular82.Transform
end SourceTransformShift
section SourceAngleCounts
namespace Bounty.Regular82.Angle
noncomputable section
open scoped Classical
open Real Bounty.Regular82.Fourier
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tilt (p : ℝ) (t u : ℕ) : ℝ := (2*p)^u * (2*(1-p))^(t-u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilt_pos {p : ℝ} (hp : 0 < p) (hq : p < 1) (t u : ℕ) :
    0 < tilt p t u := by
  have := sub_pos.mpr hq
  unfold tilt
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilt_fair (p : ℝ) (t h : ℕ) (hh : h ≤ t) :
    2 * B p t h = (2 * B (1/2) t h) * tilt p t h := by
  rw [fairB t h hh, tilt, mul_pow, mul_pow]
  have he : (2:ℝ)^h * 2^(t-h) = 2^t := by rw [← pow_add, Nat.add_sub_of_le hh]
  rw [B, show 2^h*p^h*(2^(t-h)*(1-p)^(t-h)) =
        (2^h*2^(t-h))*(p^h*(1-p)^(t-h)) by ring, he]
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def obs (p : ℝ) (t h u : ℕ) (θ : ℝ) : ℂ :=
  ↑(tilt p t u) * (kernel h θ * wave θ^u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem obs_cont (p : ℝ) (t h u : ℕ) : Continuous (obs p t h u) :=
  continuous_const.mul ((kernel_cont h).mul (wave_cont.pow u))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem obs_half (p : ℝ) (t h u : ℕ) (hh : Even h) (hu : Even u) :
    half (obs p t h u) = if u = h then ↑(tilt p t h) else 0 := by
  unfold obs
  rw [half, arc_const_mul]
  change ↑(tilt p t u) * half (fun θ => kernel h θ * wave θ ^ u) = _
  rw [half_even u h hu hh]
  split
  · subst u
    simp
  · simp
variable {Ω J F Z : Type*} [Fintype Ω] [Fintype J] [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem obs_prod (p : J → ℝ) (t : ℕ) (h u : J → ℕ) (hh : ∀ j, Even (h j))
    (hu : ∀ j, Even (u j)) :
    (∏ j, half (obs (p j) t (h j) (u j))) =
      if u = h then ↑(∏ j, tilt (p j) t (h j)) else 0 := by
  by_cases he : u = h
  · subst u
    simp [obs_half, hh]
  rw [ite_eq_right he]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [obs_half _ _ _ _ (hh j) (hu j),
    ite_eq_right hj])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def transform (p : J → ℝ) (t : ℕ) (h : J → ℕ) (u : Ω → J → ℕ)
    (w f : Ω → ℝ) (S : Ω → F) (χ : Z → F → ℝ) (z : Z) (θ : J → ℝ) : ℂ :=
  ∑ x, ↑(w x * f x * χ z (S x)) * ∏ j, obs (p j) t (h j) (u x j) (θ j)
omit [Fintype Z] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transform_box (p : J → ℝ) (t : ℕ) (h : J → ℕ) (u : Ω → J → ℕ)
    (w f : Ω → ℝ) (S : Ω → F) (χ : Z → F → ℝ) (z : Z) :
    box (transform p t h u w f S χ z) =
      ∑ x, ↑(w x * f x * χ z (S x)) * ∏ j, half (obs (p j) t (h j) (u x j)) :=
  box_lin Finset.univ (fun x => ↑(w x * f x * χ z (S x)))
    (fun x j => obs (p j) t (h j) (u x j)) (fun _ _ _ => obs_cont _ _ _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inversion_sum (p : J → ℝ) (t : ℕ) (h : J → ℕ) (u : Ω → J → ℕ)
    (w f : Ω → ℝ) (S : Ω → F) (s : F) (χ : Z → F → ℝ) (q : ℝ)
    (horth : ∀ y, ∑ z, χ z s * χ z y = if y = s then q else 0)
    (hh : ∀ j, Even (h j)) (hu : ∀ x, S x = s → ∀ j, Even (u x j)) :
    (∑ z, ↑(χ z s) * box (transform p t h u w f S χ z)) =
      ↑(q * slice w S s (fun x => if u x = h then f x else 0) * ∏ j, tilt (p j) t (h j)) := by
  simp_rw [transform_box, Finset.mul_sum]
  rw [Finset.sum_comm, slice, Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  let a := ∏ j, half (obs (p j) t (h j) (u x j))
  calc
    _ = ↑(∑ z, χ z s * χ z (S x)) * (↑(w x * f x) * a) := by
      rw [Complex.ofReal_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun z _ => by unfold a; push_cast; ring)
    _ = _ := by
      rw [horth]
      by_cases hx : S x = s
      · unfold a
        rw [obs_prod p t h (u x) hh (hu x hx)]
        by_cases he : u x = h <;> simp [hx, he]
        ring
      · simp [hx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inversion (p : J → ℝ) (t : ℕ) (h : J → ℕ) (u : Ω → J → ℕ)
    (w f : Ω → ℝ) (S : Ω → F) (s : F) (χ : Z → F → ℝ) (q : ℝ) (hq : q ≠ 0)
    (horth : ∀ y, ∑ z, χ z s * χ z y = if y = s then q else 0)
    (hh : ∀ j, Even (h j)) (hu : ∀ x, S x = s → ∀ j, Even (u x j))
    (hp : ∀ j, 0 < p j ∧ p j < 1) (ht : ∀ j, h j ≤ t) :
    (∑ z, ↑(χ z s) * box (transform p t h u w f S χ z)) /
      ↑(q * mass w S s * ∏ j, 2 * B (p j) t (h j)) =
    ↑(cond w S s (fun x => if u x = h then f x else 0) /
      ∏ j, 2 * B (1/2) t (h j)) := by
  have hn : (∏ j, tilt (p j) t (h j)) ≠ 0 :=
    (Finset.prod_pos (fun j _ => tilt_pos (hp j).1 (hp j).2 _ _)).ne'
  rw [inversion_sum p t h u w f S s χ q horth hh hu, ← Complex.ofReal_div, Bounty.Regular82.Fourier.cond]
  congr 1
  simp_rw [fun j => tilt_fair (p j) t (h j) (ht j)]
  rw [Finset.prod_mul_distrib, ← mul_assoc (q * mass w S s), mul_div_mul_right _ _ hn,
    mul_assoc q (mass w S s), mul_div_mul_left _ _ hq, div_div]
omit [Fintype Z] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transform_integrable (p : J → ℝ) (t : ℕ) (h : J → ℕ) (u : Ω → J → ℕ)
    (w f : Ω → ℝ) (S : Ω → F) (χ : Z → F → ℝ) (z : Z) :
    MeasureTheory.Integrable (transform p t h u w f S χ z) (boxMeasure J) := by
  unfold transform
  apply MeasureTheory.integrable_finsetSum
  intro x _
  exact (prod_integrable (fun j => obs (p j) t (h j) (u x j))
    (fun j => obs_cont _ _ _ _)).const_mul _
end
end Bounty.Regular82.Angle
end SourceAngleCounts
section SourceTransformFactor
namespace Bounty.Regular82.Transform
open Finset Bounty.Regular82.Fourier
open scoped Classical
noncomputable section
variable {I H J Y F Z : Type*} [Fintype I] [Fintype H] [Fintype J] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_of_bits {R : Type*} [CommMonoid R] (e : I → ℝ)
    (he : ∀ i, |e i| = 1) (g : ℝ → R) :
    (∏ i, g (e i)) = g 1 ^ (univ.filter fun i => e i = 1).card *
      g (-1) ^ (Fintype.card I - (univ.filter fun i => e i = 1).card) := by
  let U := univ.filter fun i => e i = 1
  have hu (i : I) (hi : i ∈ U) : e i = 1 := (mem_filter.mp hi).2
  have hv (i : I) (hi : i ∈ Uᶜ) : e i = -1 := by
    have hn : e i ≠ 1 := fun h => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,h⟩)
    rcases le_total 0 (e i) with h|h
    · exact (hn ((abs_of_nonneg h).symm.trans (he i))).elim
    · linarith [abs_of_nonpos h, he i]
  rw [← prod_mul_prod_compl U,
    prod_congr rfl (g := fun _ => g 1) (fun i hi => congrArg g (hu i hi)),
    prod_congr rfl (g := fun _ => g (-1)) (fun i hi => congrArg g (hv i hi)),
    prod_const, prod_const, card_compl]
omit [Fintype Y] [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem obs_factors (ε : J → Y → ℝ) (he : ∀ j y, |ε j y| = 1)
    (x : I → Y) (j : J) (q : ℝ) (h : ℕ) (θ : ℝ) :
    Angle.obs q (Fintype.card I) h (count ε x j) θ = Angle.kernel h θ *
      ∏ i, (Angle.b q θ + Angle.c q θ * ↑(ε j (x i))) := by
  rw [product_of_bits (fun i => ε j (x i)) (fun i => he _ _) (fun e =>
    Angle.b q θ + Angle.c q θ * ↑e)]
  simp only [Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, ← sub_eq_add_neg,
    Angle.b_add_c, Angle.b_sub_c, Angle.obs, Angle.tilt, count, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_sub, mul_pow]
  push_cast
  ring
variable [AddCommMonoid F]
omit [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem combination_factor (μ : I → Y → ℝ) (ν : H → Y → ℝ)
    (p : Y → F) (χ : Z → F → ℝ) (ε : J → Y → ℝ) (f : (H → Y) → ℝ)
    (hzero : ∀ z, χ z 0 = 1) (hadd : ∀ z x y, χ z (x+y) = χ z x * χ z y)
    (A : Pattern I H J) (z : Z) :
    (∏ i, combination (coeff μ p χ ε) (mcoeff ν p χ ε f) A i z) =
      ∑ x : I ⊕ H → Y, Spectrum.joint (Sum.elim μ ν) x *
        (restrictTest f x * signProd (signs ε x) A) * χ z (total p x) := by
  let g (i : I ⊕ H) (y : Y) := Sum.elim μ ν i y * χ z (p y) * ∏ j ∈ A i, ε j y
  rw [Fintype.prod_option]
  refine (separate f g).symm.trans ?_
  refine sum_congr rfl fun x _ => ?_
  rw [total, char_sum (χ z) (hzero z) (hadd z)]
  simp only [g, prod_mul_distrib, Spectrum.joint, restrictTest, signProd, signs]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transform_factor (μ : I → Y → ℝ) (ν : H → Y → ℝ)
    (p : Y → F) (χ : Z → F → ℝ) (ε : J → Y → ℝ) (f : (H → Y) → ℝ)
    (hzero : ∀ z, χ z 0 = 1) (hadd : ∀ z x y, χ z (x+y) = χ z x * χ z y)
    (he : ∀ j y, |ε j y| = 1) (q : J → ℝ) (h : J → ℕ) (z : Z) (θ : J → ℝ) :
    Angle.transform q (Fintype.card (I ⊕ H)) h (count ε)
      (Spectrum.joint (Sum.elim μ ν)) (restrictTest f) (total p) χ z θ =
    (∏ j, Angle.kernel (h j) (θ j)) *
      (marked ν p χ ε f z (fun j => Angle.b (q j) (θ j)) (fun j => Angle.c (q j) (θ j)) *
       ∏ i, regular μ p χ ε i z (fun j => Angle.b (q j) (θ j)) (fun j => Angle.c (q j) (θ j))) := by
  let g (i : I ⊕ H) := factor (Sum.elim μ ν i) p χ ε z
    (fun j => Angle.b (q j) (θ j)) (fun j => Angle.c (q j) (θ j))
  have ht : marked ν p χ ε f z (fun j => Angle.b (q j) (θ j)) (fun j => Angle.c (q j) (θ j)) *
       (∏ i, regular μ p χ ε i z (fun j => Angle.b (q j) (θ j)) (fun j => Angle.c (q j) (θ j))) =
       ∑ x : I ⊕ H → Y, ↑(restrictTest f x) * ∏ i, g i (x i) :=
    (separate (fun y => (f y : ℂ)) g).symm
  rw [ht, mul_sum, Angle.transform]
  refine sum_congr rfl fun x _ => ?_
  rw [total, char_sum (χ z) (hzero z) (hadd z)]
  simp_rw [obs_factors ε he]
  rw [prod_mul_distrib, prod_comm (s := (univ : Finset J)) (t := (univ : Finset (I ⊕ H)))]
  simp only [g, factor, prod_mul_distrib, Spectrum.joint, Complex.ofReal_mul, Complex.ofReal_prod]
  ring
omit [Fintype Y] [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count_even (p : Y → F) (χ : Z → F → ℝ) (ε : J → Y → ℝ) (r : J → Z)
    (σ : J → ℝ) (hε : ∀ j y, ε j y = σ j * χ (r j) (p y))
    (hσ : ∀ j, |σ j| = 1) (he : ∀ j y, |ε j y| = 1)
    (hzero : ∀ z, χ z 0 = 1) (hadd : ∀ z x y, χ z (x+y) = χ z x * χ z y)
    (s : F) (hs : ∀ j, χ (r j) s = 1) (ht : Even (Fintype.card I))
    (x : I → Y) (hx : total p x = s) (j : J) : Even (count ε x j) := by
  have hprod : (∏ i, χ (r j) (p (x i))) = 1 := by
    rw [← char_sum (χ (r j)) (hzero _) (hadd _) univ (fun i => p (x i))]
    exact (congrArg (χ (r j)) hx).trans (hs j)
  have hσ' : (-σ j) ^ Fintype.card I = 1 := by
    obtain ⟨k,hk⟩ := ht
    rw [hk, ← two_mul, pow_mul, neg_sq, ← sq_abs, hσ, one_pow, one_pow]
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℝ) ≠ 1)).mp
  calc
    _ = ∏ i, -ε j (x i) := by
      rw [product_of_bits (fun i => ε j (x i)) (fun i => he _ _) (fun e => -e)]
      simp [count]
    _ = _ := by
      simp only [hε, ← neg_mul, prod_mul_distrib, prod_const, card_univ, hprod, hσ', one_mul]
end
end Bounty.Regular82.Transform
end SourceTransformFactor
section SourceFourierSender
namespace Bounty.Regular82.Fourier
open Finset
open scoped Classical symmDiff
noncomputable section
variable {I H J Y F Z : Type*} [Fintype I] [Fintype H] [Fintype J] [Fintype Y]
    [Fintype Z] [AddCommGroup Z]
omit [Fintype J] [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_moment (μ : I → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ)
    (e : J → Y → ℝ) (v : J → Z) (σ : J → ℝ)
    (he : ∀ j y, e j y = σ j * χ (v j) (p y)) (hσ : ∀ j, |σ j| = 1)
    (hzero : ∀ y, χ 0 y = 1) (hadd : ∀ z w y, χ (z+w) y = χ z y * χ w y)
    (g : ℕ) (M : ℝ) (hm : ∀ i, ∑ z, |Transform.spectrum μ p χ i z| ^ g ≤ M)
    (i : I) (U : Finset J) : ∑ z, |Transform.coeff μ p χ e i U z| ^ g ≤ M := by
  simp_rw [Transform.coeff_shift μ p χ e v σ he hσ hzero hadd]
  exact (Equiv.sum_comp (Equiv.addRight (Transform.shift v U))
    (fun z => |Transform.spectrum μ p χ i z| ^ g)).trans_le (hm i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_support (A : I → Finset J) (r : ℕ) (hA : A ∈ short I J r) :
    ∀ i, (A i).card ≤ r := by
  simp only [short, Fintype.mem_piFinset, mem_filter, mem_univ, true_and] at hA
  exact hA
variable [Nonempty I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retained_control (μ : I → Y → ℝ) (ν : H → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ)
    (e : J → Y → ℝ) (f : (H → Y) → ℝ) (v : J → Z) (σ : J → ℝ)
    (he : ∀ j y, e j y = σ j * χ (v j) (p y)) (hσ : ∀ j, |σ j| = 1)
    (hχ : ∀ z y, |χ z y| = 1)
    (hzero : ∀ y, χ 0 y = 1) (hadd : ∀ z w y, χ (z+w) y = χ z y * χ w y)
    (hbin : ∀ z : Z, z + z = 0)
    (δ : ℝ) (r : ℕ) (T : Finset J) (D E : Finset (Finset J))
    (hd : Relations (Transform.spectrum μ p χ) δ r (Transform.shift v) D)
    (hm : MarkedRelations (Transform.spectrum μ p χ) δ r (Transform.mcoeff ν p χ e f) T E)
    (A : Pattern I H J)
    (hA : A ∈ adm (short (I ⊕ H) J r)
      (combination (Transform.coeff μ p χ e) (Transform.mcoeff ν p χ e f)) δ) :
    controlled T D E A := by
  obtain ⟨hshort,z,hz⟩ := mem_filter.mp hA
  refine controlled_of_kept _ δ r (Transform.shift v) (Transform.shift_delta v hbin) hbin _
    (Transform.mcoeff_shift ν p χ e f v σ he hσ hχ hzero hadd) T D E hd hm A
    (short_support A r hshort) z ?_ (hz none)
  intro i
  rw [← Transform.coeff_shift μ p χ e v σ he hσ hzero hadd]
  exact hz (some i)
end
end Bounty.Regular82.Fourier
end SourceFourierSender
section SourceFourierInstance
namespace Bounty.Regular82.Fourier
open Finset
open scoped Classical
noncomputable section
variable {I H J Y F Z : Type*} [Fintype I] [Fintype H] [Fintype J] [Fintype Y] [Fintype Z]
  [AddCommMonoid F] [AddCommGroup Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem instance_numerator
    (μ : I → Y → ℝ) (ν : H → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ)
    (e : J → Y → ℝ) (f : (H → Y) → ℝ) (v : J → Z) (σ : J → ℝ)
    (q : J → ℝ) (h : J → ℕ) (s : F) (N : ℝ) (hN : 0 < N)
    (hs : 0 < mass (Spectrum.joint (Sum.elim μ ν)) (Transform.total p) s)
    (horth : ∀ y, ∑ z, χ z s * χ z y = if y = s then N else 0)
    (hμ : ∀ i y, 0 ≤ μ i y) (hn : ∀ i, ∑ y, μ i y = 1)
    (hν : ∀ i y, 0 ≤ ν i y) (hn' : ∀ i, ∑ y, ν i y = 1)
    (hχ : ∀ z y, |χ z y| = 1)
    (hz : ∀ z, χ z 0 = 1) (hadd : ∀ z x y, χ z (x+y) = χ z x * χ z y)
    (hz' : ∀ y, χ 0 y = 1) (hadd' : ∀ z w y, χ (z+w) y = χ z y * χ w y)
    (hbin : ∀ z : Z, z + z = 0)
    (he : ∀ j y, e j y = σ j * χ (v j) (p y)) (hσ : ∀ j, |σ j| = 1)
    (hf : ∀ x, |f x| ≤ 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (M₀ : ℝ) (hM₀ : 0 ≤ M₀)
    (g : ℕ) (hg : 0 < g) (hgi : g < Fintype.card I)
    (hsp : ∀ i, ∑ z, |Transform.spectrum μ p χ i z| ^ g ≤ M₀)
    (T : Finset J) (r : ℕ) (hT : T.card ≤ r)
    (D E : Finset (Finset J)) (hD : ∅ ∈ D) (hE : ∅ ∈ E)
    (hd : Relations (Transform.spectrum μ p χ) δ r (Transform.shift v) D)
    (hm : MarkedRelations (Transform.spectrum μ p χ) δ r (Transform.mcoeff ν p χ e f) T E)
    (l : ℕ) (hgd : ∀ V ∈ D, V ≠ ∅ → l ≤ V.card) (hge : ∀ V ∈ E, V ≠ ∅ → l ≤ V.card)
    (t : ℕ) (ht : 12 ≤ t) (htot : t = Fintype.card (I ⊕ H)) (hr : Fintype.card H ≤ 3)
    (hq : ∀ j, 1/4 ≤ q j) (hq' : ∀ j, q j ≤ 3/4) (hmean : ∀ j, q j*t = h j)
    (hsmall : ∀ j, 240 * (|2*q j-1| + 32/Real.sqrt t) ≤ 1/16)
    (ε : ℝ)
    (hclip : ‖↑(cond (Spectrum.joint (Sum.elim μ ν)) (Transform.total p) s
        (fun x => if Transform.count e x = h then Transform.restrictTest f x else 0) /
        ∏ j, 2 * Angle.B (1/2) t (h j)) -
      ∑ A ∈ short (I ⊕ H) J r,
        (partialMoment (combination (Transform.coeff μ p χ e) (Transform.mcoeff ν p χ e f) A)
          δ (fun z => χ z s) (N * mass (Spectrum.joint (Sum.elim μ ν)) (Transform.total p) s) : ℂ) *
        kernel (fun j => Angle.M (q j) t (h j)) A‖ ≤ ε) :
    |(∑ x, eventWeight (prior (Spectrum.joint (Sum.elim μ ν)) (Transform.total p) s)
        (fun x => Transform.count e x = h) x * Transform.restrictTest f x) / fairScale t h -
      ∑ x, prior (Spectrum.joint (Sum.elim μ ν)) (Transform.total p) s x *
        Transform.restrictTest f x * ratioProd t h T (Transform.signs e) x| ≤ ε +
      assignmentError δ M₀ (N * mass (Spectrum.joint (Sum.elim μ ν)) (Transform.total p) s)
        t (Fintype.card J) (Fintype.card I) (Fintype.card H) T.card D.card E.card l
        (smallSets J r).card := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (lt_trans hg hgi)
  have he' := Transform.signs_unit p χ e v σ he hσ hχ
  have hnonneg (i : I ⊕ H) (y : Y) : 0 ≤ Sum.elim μ ν i y := by
    cases i with
    | inl i => exact hμ i y
    | inr i => exact hν i y
  exact numerator _ (Spectrum.joint_nonneg _ hnonneg) (Transform.total p) s hs χ N hN
    horth (fun z => (hχ z s).le) (Transform.restrictTest f) (fun x => hf (fun i => x (.inr i)))
    (Transform.signs e) (fun x i j => he' j (x i))
    (Transform.coeff μ p χ e) (Transform.mcoeff ν p χ e f)
    (Transform.coeff_bound μ p χ e hμ hn hχ he')
    (Transform.mcoeff_bound ν p χ e f hν hn' hχ he' hf)
    (Transform.combination_factor μ ν p χ e f hz hadd)
    δ hδ M₀ hM₀ g hg hgi (shifted_moment μ p χ e v σ he hσ hz' hadd' g M₀ hsp)
    T r hT D E hD hE (retained_control μ ν p χ e f v σ he hσ hχ hz' hadd' hbin δ r T D E hd hm)
    l hgd hge q t h (Transform.count e) ht htot hr hq hq' hmean hsmall ε hclip
end
end Bounty.Regular82.Fourier
end SourceFourierInstance
section SourceFourierTelescope
namespace Bounty.Regular82.Fourier
open Finset
open scoped Classical
noncomputable section
variable {I Z : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_error (a b x y : ℂ) :
    ‖a * x - b * y‖ ≤ ‖a - b‖ * ‖x‖ + ‖b‖ * ‖x - y‖ := by
  rw [show a * x - b * y = (a - b) * x + b * (x - y) by ring]
  simpa only [norm_mul] using norm_add_le ((a - b) * x) (b * (x - y))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem telescoping (a b : I → ℂ) (w : I → ℝ) (s : Finset I) (δ : ℝ)
    (hδ : 0 ≤ δ) (hd : ∀ i, ‖a i - b i‖ ≤ δ)
    (ha : ∀ i, ‖a i‖ ≤ w i) (hb : ∀ i, ‖b i‖ ≤ w i) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, δ * ∏ j ∈ s.erase i, w j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi,erase_insert hi]
    refine (pair_error _ _ _ _).trans (add_le_add ?_ ?_)
    · apply mul_le_mul (hd i) _ (norm_nonneg _) hδ
      rw [norm_prod]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ha j)
    · have hn := (norm_nonneg (b i)).trans (hb i)
      refine (mul_le_mul (hb i) ih (norm_nonneg _) hn).trans ?_
      rw [mul_sum]
      refine sum_le_sum ?_
      intro j hj
      have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
      rw [erase_insert_of_ne hji.symm, prod_insert (notMem_mono (erase_subset _ _) hi),
        mul_left_comm]
variable [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem spare_bound (w : I → Z → ℝ) (hw : ∀ i z, 0 ≤ w i z) (s : Finset I)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ i z, w i z ≤ B)
    {g : ℕ} (hg : 0 < g) (hs : g ≤ s.card)
    {M : ℝ} (hm : ∀ i, ∑ z, w i z ^ g ≤ M) :
    ∑ z, ∏ i ∈ s, w i z ≤ B ^ (s.card - g) * M := by
  obtain ⟨u,hu,he⟩ := exists_subset_card_eq hs
  have hh := Spectrum.holder w u (by omega) (M := M) (by
    intro i _
    simp only [he, abs_of_nonneg (hw i _)]
    exact hm i)
  simp only [abs_of_nonneg (hw _ _)] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (pow_nonneg hB _))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro z _
  rw [← prod_sdiff hu]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => hw i z)
  refine (prod_le_prod₀ (fun i _ => hw i z) (fun i _ => hbound i z)).trans ?_
  rw [prod_const, card_sdiff_of_subset hu, he]
variable [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem telescope_characters
    (a b : I → Z → ℂ) (w : I → Z → ℝ)
    (ha : ∀ i z, ‖a i z‖ ≤ w i z) (hb : ∀ i z, ‖b i z‖ ≤ w i z)
    {δ B M : ℝ} (hδ : 0 ≤ δ) (hd : ∀ i z, ‖a i z - b i z‖ ≤ δ)
    (hB : 0 ≤ B) (hbound : ∀ i z, w i z ≤ B)
    {g : ℕ} (hg : 0 < g) (hs : g < Fintype.card I)
    (hm : ∀ i, ∑ z, w i z ^ g ≤ M) :
    ∑ z, ‖(∏ i, a i z) - ∏ i, b i z‖ ≤
      Fintype.card I * (δ * (B ^ (Fintype.card I - 1 - g) * M)) := by
  have hw (i : I) (z : Z) := (norm_nonneg _).trans (ha i z)
  refine (sum_le_sum (fun z _ => telescoping _ _ (fun i => w i z) univ δ hδ
    (fun i => hd i z) (fun i => ha i z) (fun i => hb i z))).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : I, δ * (B ^ (Fintype.card I - 1 - g) * M) := by
      refine sum_le_sum ?_
      intro i _
      rw [← mul_sum]
      have hc : (univ.erase i).card = Fintype.card I - 1 := by simp
      have h := spare_bound w hw (univ.erase i) hB hbound hg (by omega) hm
      rw [hc] at h
      exact mul_le_mul_of_nonneg_left h hδ
    _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem telescope_block
    (a b : I → Z → ℂ) (w : I → Z → ℝ)
    (ha : ∀ i z, ‖a i z‖ ≤ w i z) (hb : ∀ i z, ‖b i z‖ ≤ w i z)
    {δ B M : ℝ} (hδ : 0 ≤ δ) (hd : ∀ i z, ‖a i z - b i z‖ ≤ δ)
    (hB : 0 ≤ B) (hbound : ∀ i z, w i z ≤ B)
    {g : ℕ} (hg : 0 < g) (hs : g < Fintype.card I)
    (hm : ∀ i, ∑ z, w i z ^ g ≤ M)
    (x y : Z → ℂ) {K : ℝ} (hK : 0 ≤ K) (hy : ∀ z, ‖y z‖ ≤ K)
    (hdm : ∀ z, ‖x z - y z‖ ≤ δ) :
    ∑ z, ‖x z * (∏ i, a i z) - y z * ∏ i, b i z‖ ≤
      δ * (B ^ (Fintype.card I - g) * M) +
      K * (Fintype.card I * (δ * (B ^ (Fintype.card I - 1 - g) * M))) := by
  have hw (i : I) (z : Z) := (norm_nonneg _).trans (ha i z)
  have hfull := spare_bound w hw univ hB hbound hg (by simpa using hs.le) hm
  rw [card_univ] at hfull
  refine (sum_le_sum (fun z _ => pair_error _ _ _ _)).trans ?_
  rw [sum_add_distrib]
  refine add_le_add (le_trans ?_ (mul_le_mul_of_nonneg_left hfull hδ))
    (le_trans ?_ (mul_le_mul_of_nonneg_left
      (telescope_characters a b w ha hb hδ hd hB hbound hg hs hm) hK))
  · rw [mul_sum]
    refine sum_le_sum ?_
    intro z _
    rw [norm_prod]
    exact mul_le_mul (hdm z) (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ha i z))
      (prod_nonneg fun _ _ => norm_nonneg _) hδ
  · rw [mul_sum]
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hy z) (norm_nonneg _)
end
end Bounty.Regular82.Fourier
end SourceFourierTelescope
section SourceConvexTelescope
namespace Bounty.Regular82.Fourier
open Real Finset
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem radius_pointwise
    (p θ : J → ℝ) (hp : ∀ j, 1/4 ≤ p j) (hq : ∀ j, p j ≤ 3/4)
    (hθ : ∀ j, |θ j| ≤ π/2)
    (x y : Z → ℂ) (a b : I → Z → ℂ)
    {K δ M ε γ r₀ r₁ : ℝ} {g : ℕ}
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hr : r₀ ≤ r₁) (hg : 0 < g) (hs : g < Fintype.card I)
    (hx : ∀ z, ‖x z‖ ≤ K) (hy : ∀ z, ‖y z‖ ≤ K)
    (hb : ∀ i z, ‖b i z‖ + δ ≤ (∏ j, ‖Angle.b (p j) (θ j)‖) + ε)
    (hd : (∑ j, θ j ^ 2) ≤ r₁ → ∀ i z, ‖a i z - b i z‖ ≤ δ)
    (hdm : (∑ j, θ j ^ 2) ≤ r₀ → ∀ z, ‖x z - y z‖ ≤ δ)
    (hm : (∑ j, θ j ^ 2) ≤ r₀ → ∀ i, ∑ z, (max ‖a i z‖ ‖b i z‖)^g ≤ M)
    (hfar : r₁ ≤ (∑ j, θ j ^ 2) → ∀ i z, ‖a i z‖ ≤ γ) :
    ∑ z, ‖x z * (∏ i, a i z) - y z * ∏ i, b i z‖ ≤
      radiusX (Fintype.card I) K δ M ε r₀ *
        (∏ j, ‖Angle.b (p j) (θ j)‖)^(Fintype.card I - 1 - g) +
      radiusY (Fintype.card I) (Fintype.card Z) K ε γ r₀ := by
  let B := ∏ j, ‖Angle.b (p j) (θ j)‖
  have hB : 0 ≤ B := prod_nonneg fun _ _ => norm_nonneg _
  have hB' : B ≤ 1 := prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ =>
    Angle.norm_b_le_one _ _ (by linarith [hp j]) (by linarith [hq j]))
  have ha (he : (∑ j, θ j ^ 2) ≤ r₁) (i : I) (z : Z) : ‖a i z‖ ≤ B + ε := by
    refine (norm_le_norm_sub_add _ (b i z)).trans ?_
    rw [add_comm]
    exact (add_le_add le_rfl (hd he i z)).trans (hb i z)
  have hb' (i : I) (z : Z) : ‖b i z‖ ≤ B + ε :=
    (le_add_of_nonneg_right hδ).trans (hb i z)
  by_cases hn : (∑ j, θ j ^ 2) ≤ r₀
  · apply le_add_of_le_of_nonneg _ (by unfold radiusY; positivity)
    let C := 1 + ε * exp (r₀ / 4)
    have hc : 1 ≤ C := le_add_of_nonneg_right (by positivity)
    have hcb : B + ε ≤ C * B := Arc.inner p θ hp hq hθ hn hε
    let w (i : I) (z : Z) := max ‖a i z‖ ‖b i z‖
    have hw (i : I) (z : Z) : w i z ≤ C * B :=
      (max_le (ha (hn.trans hr) i z) (hb' i z)).trans hcb
    have ht := telescope_block a b w (fun _ _ => le_max_left _ _) (fun _ _ => le_max_right _ _)
      hδ (hd (hn.trans hr)) (mul_nonneg (zero_le_one.trans hc) hB)
      hw hg hs (hm hn) x y hK hy (hdm hn)
    exact ht.trans (radius_inner_scalar hs hK hδ hM hB hB' hc)
  · apply le_add_of_nonneg_of_le (by unfold radiusX; positivity)
    have ho : B ≤ exp (-(1/64) * r₀) := Arc.outer p θ hp hq hθ (le_of_not_ge hn)
    have ht : B + ε ≤ exp (-(1/64) * r₀) + ε + γ :=
      (add_le_add ho (le_refl ε)).trans (le_add_of_nonneg_right hγ)
    unfold radiusY
    apply radius_outer_scalar x y a b hK hx hy _ (fun i z => (hb' i z).trans ht)
    intro i z
    rcases le_total (∑ j, θ j ^ 2) r₁ with h | h
    · exact (ha h i z).trans ht
    · exact (hfar h i z).trans (le_add_of_nonneg_left (by positivity))
end
end Bounty.Regular82.Fourier
end SourceConvexTelescope
section SourceTransformClip
namespace Bounty.Regular82.Transform
open Finset Bounty.Regular82.Fourier
open scoped Classical
noncomputable section
variable {I H J Z : Type*} [Fintype I] [Fintype H] [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clip_as_product (a : I → Z → ℝ) (δ : ℝ) (z : Z) :
    clipped a δ z = ∏ i, (if δ < |a i z| then a i z else 0) := by
  unfold clipped kept
  split
  next h => exact prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_iff (r : ℕ) (A : I → Finset J) :
    A ∈ short I J r ↔ ∀ i, (A i).card ≤ r := by
  simp [short, Fintype.mem_piFinset]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clipped_expansion (b c : J → ℂ) (r : ℕ) (δ : ℝ)
    (a : I → Finset J → Z → ℝ) (m : (H → Finset J) → Z → ℝ) (z : Z) :
    markClip b c r δ (fun A => m A z) *
      (∏ i, regClip b c r δ (fun U => a i U z)) = clipSum b c r δ a m z := by
  unfold markClip regClip clipSum
  rw [prod_univ_sum, sum_mul]
  simp_rw [mul_sum]
  rw [← sum_product']
  refine sum_bij (fun q _ => Sum.elim q.2 q.1) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hx,hy⟩ := mem_product.mp hq
    refine (short_iff _ _).mpr ?_
    rintro (i|i)
    · exact (mem_filter.mp (Fintype.mem_piFinset.mp hy i)).2
    · exact (short_iff _ _).mp hx i
  · intro q _ q' _ he
    exact Prod.ext (funext fun i => congrFun he (.inr i)) (funext fun i => congrFun he (.inl i))
  · intro A hA
    have hu := (short_iff _ _).mp hA
    refine ⟨(fun i => A (.inr i), fun i => A (.inl i)), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (short_iff _ _).mpr fun i => hu _
    · exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _, hu _⟩
    · funext i
      cases i <;> rfl
  · rintro ⟨x,y⟩ _
    rw [clip_as_product, Fintype.prod_option, Complex.ofReal_mul, Complex.ofReal_prod,
      prod_mul_distrib]
    simp only [block, Fintype.prod_sum_type, combination_none, combination_some,
      Sum.elim_inl, Sum.elim_inr]
    rw [mul_mul_mul_comm, mul_comm (∏ i, monomial b c (x i))]
    rfl
end
end Bounty.Regular82.Transform
end SourceTransformClip
section SourceFourierBox
namespace Bounty.Regular82.Fourier
open Finset MeasureTheory
open scoped Classical
noncomputable section
variable {I H J Z : Type*} [Fintype I] [Fintype H] [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def clipTransform (p : J → ℝ) (h : J → ℕ) (r : ℕ) (δ : ℝ)
    (a : I → Finset J → Z → ℝ) (m : (H → Finset J) → Z → ℝ)
    (z : Z) (θ : J → ℝ) : ℂ :=
  (∏ j, Angle.kernel (h j) (θ j)) * clipSum (fun j => Angle.b (p j) (θ j))
    (fun j => Angle.c (p j) (θ j)) r δ a m z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono_ite (b c : J → ℂ) (U : Finset J) :
    monomial b c U = ∏ j, if j ∈ U then c j else b j := by
  rw [monomial, ← prod_mul_prod_compl U (fun j => if j ∈ U then c j else b j)]
  exact congrArg₂ (· * ·)
    (prod_congr rfl fun j hj => (ite_eq_left hj).symm)
    (prod_congr rfl fun j hj => (ite_eq_right (mem_compl.mp hj)).symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono_const (b c : ℂ) (U : Finset J) :
    monomial (fun _ => b) (fun _ => c) U = b ^ (Fintype.card J - U.card) * c ^ U.card := by
  rw [monomial, prod_const, prod_const, card_compl, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_rows (b c : J → ℂ) (A : Pattern I H J) :
    block b c A = ∏ j, b j ^ (Fintype.card (I ⊕ H) - mult A j) * c j ^ mult A j := by
  simp only [block, mono_ite]
  rw [prod_comm]
  refine prod_congr rfl ?_
  intro j _
  let U := univ.filter fun i => j ∈ A i
  have e : (∏ i, if j ∈ A i then c j else b j) =
      monomial (fun _ : I ⊕ H => b j) (fun _ => c j) U := by
    simp [mono_ite, U]
  exact e.trans (mono_const _ _ U)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rowIntegrand (p : J → ℝ) (h : J → ℕ) (A : Pattern I H J) (j : J) (x : ℝ) : ℂ :=
  Angle.kernel (h j) x * Angle.b (p j) x ^ (Fintype.card (I ⊕ H) - mult A j) *
    Angle.c (p j) x ^ mult A j
omit [Fintype J] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem row_cont (p : J → ℝ) (h : J → ℕ) (A : Pattern I H J) (j : J) :
    Continuous (rowIntegrand p h A j) :=
  ((Angle.kernel_cont _).mul ((Angle.b_cont _).pow _)).mul ((Angle.c_cont _).pow _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clip_eq (p : J → ℝ) (h : J → ℕ) (r : ℕ) (δ : ℝ)
    (a : I → Finset J → Z → ℝ) (m : (H → Finset J) → Z → ℝ) (z : Z) :
    clipTransform p h r δ a m z =
      fun θ => ∑ A ∈ short (I ⊕ H) J r, ↑(clipped (combination a m A) δ z) *
        ∏ j, rowIntegrand p h A j (θ j) := by
  funext θ
  rw [clipTransform, clipSum, mul_sum]
  refine sum_congr rfl ?_
  intro A _
  rw [mul_left_comm, block_rows, ← prod_mul_distrib]
  simp only [rowIntegrand, mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clip_integrable (p : J → ℝ) (h : J → ℕ) (r : ℕ) (δ : ℝ)
    (a : I → Finset J → Z → ℝ) (m : (H → Finset J) → Z → ℝ) (z : Z) :
    Integrable (clipTransform p h r δ a m z) (Angle.boxMeasure J) := by
  rw [clip_eq]
  exact integrable_finsetSum _ fun A _ =>
    (Angle.prod_integrable (rowIntegrand p h A) (row_cont p h A)).const_mul _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clip_box (p : J → ℝ) (h : J → ℕ) (r : ℕ) (δ : ℝ)
    (a : I → Finset J → Z → ℝ) (m : (H → Finset J) → Z → ℝ) (z : Z)
    (t : ℕ) (ht : t = Fintype.card (I ⊕ H)) :
    Angle.box (clipTransform p h r δ a m z) / ↑(∏ j, 2 * Angle.B (p j) t (h j)) =
      ∑ A ∈ short (I ⊕ H) J r, ↑(clipped (combination a m A) δ z) *
        kernel (fun j => Angle.M (p j) t (h j)) A := by
  subst t
  rw [clip_eq, Angle.box_lin _ _ (rowIntegrand p h) (fun A _ => row_cont p h A), sum_div]
  refine sum_congr rfl ?_
  intro A _
  simp only [kernel, Angle.M, prod_div_distrib, Complex.ofReal_prod,
    Complex.ofReal_mul, Complex.ofReal_ofNat, mul_div_assoc]
  rfl
variable [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clip_integral (p : J → ℝ) (h : J → ℕ) (r : ℕ) (δ : ℝ)
    (a : I → Finset J → Z → ℝ) (m : (H → Finset J) → Z → ℝ)
    (t : ℕ) (ht : t = Fintype.card (I ⊕ H)) (u : Z → ℝ) (D : ℝ) :
    (∑ z, ↑(u z) * Angle.box (clipTransform p h r δ a m z)) /
      ↑(D * ∏ j, 2 * Angle.B (p j) t (h j)) =
    ∑ A ∈ short (I ⊕ H) J r, (partialMoment (combination a m A) δ u D : ℂ) *
      kernel (fun j => Angle.M (p j) t (h j)) A := by
  rw [Complex.ofReal_mul, mul_comm (D : ℂ), ← div_div]
  rw [sum_div, sum_div]
  simp_rw [mul_div_assoc _ _ (↑(∏ j, 2 * Angle.B (p j) t (h j)) : ℂ),
    clip_box p h r δ a m _ t ht, mul_sum, sum_div]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro A _
  simp only [partialMoment, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul,
    sum_div, sum_mul]
  exact sum_congr rfl fun z _ => by ring
end
end Bounty.Regular82.Fourier
end SourceFourierBox
section SourceArcPointwise
namespace Bounty.Regular82.Arc
noncomputable section
open Real Bounty.Regular82.Fourier
open scoped Classical
variable {I H J Y F Z : Type*} [Fintype I] [Fintype H] [Fintype J] [Fintype Y] [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bf (q θ : J → ℝ) (j : J) := Angle.b (q j) (θ j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cf (q θ : J → ℝ) (j : J) := Angle.c (q j) (θ j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Estimates (q θ : J → ℝ) (x y : Z → ℂ) (a b : I → Z → ℂ)
    (K η M ε γ R S : ℝ) (g : ℕ) : Prop where
  marked : ∀ z, ‖x z‖ ≤ K
  clipped : ∀ z, ‖y z‖ ≤ K
  gap : ∀ i z, ‖b i z‖ + η ≤ (∏ j, ‖bf q θ j‖) + ε
  regularLoss : (∑ j, θ j ^ 2) ≤ S → ∀ i z, ‖a i z - b i z‖ ≤ η
  markedLoss : (∑ j, θ j ^ 2) ≤ R → ∀ z, ‖x z - y z‖ ≤ η
  moment : (∑ j, θ j ^ 2) ≤ R → ∀ i, ∑ z, (max ‖a i z‖ ‖b i z‖)^g ≤ M
  far : S ≤ (∑ j, θ j ^ 2) → ∀ i z, ‖a i z‖ ≤ γ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def SenderEstimates (μ : I → Y → ℝ) (ν : H → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ)
    (e : J → Y → ℝ) (f : (H → Y) → ℝ) (q θ : J → ℝ) (r : ℕ) (δ : ℝ)
    (K η M ε γ R S : ℝ) (g : ℕ) : Prop :=
  Estimates q θ
    (fun z => Transform.marked ν p χ e f z (bf q θ) (cf q θ))
    (fun z => markClip (bf q θ) (cf q θ) r δ (fun A => Transform.mcoeff ν p χ e f A z))
    (fun i z => Transform.regular μ p χ e i z (bf q θ) (cf q θ))
    (fun i z => regClip (bf q θ) (cf q θ) r δ (fun U => Transform.coeff μ p χ e i U z))
    K η M ε γ R S g
variable [AddCommMonoid F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_pointwise (μ : I → Y → ℝ) (ν : H → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ)
    (e : J → Y → ℝ) (f : (H → Y) → ℝ) (q θ : J → ℝ) (h : J → ℕ) (r : ℕ) (δ : ℝ)
    (hzero : ∀ z, χ z 0 = 1) (hadd : ∀ z x y, χ z (x+y) = χ z x * χ z y)
    (he : ∀ j y, |e j y| = 1) (hq : ∀ j, 1/4 ≤ q j) (hq' : ∀ j, q j ≤ 3/4)
    (hθ : ∀ j, |θ j| ≤ π/2)
    {K η M ε γ R S : ℝ} {g : ℕ}
    (hK : 0 ≤ K) (hη : 0 ≤ η) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hRS : R ≤ S) (hg : 0 < g) (hgi : g < Fintype.card I)
    (hc : SenderEstimates μ ν p χ e f q θ r δ K η M ε γ R S g) :
    ∑ z, ‖Angle.transform q (Fintype.card (I ⊕ H)) h (Transform.count e)
      (Spectrum.joint (Sum.elim μ ν)) (Transform.restrictTest f) (Transform.total p) χ z θ -
        clipTransform q h r δ (Transform.coeff μ p χ e) (Transform.mcoeff ν p χ e f) z θ‖ ≤
      radiusX (Fintype.card I) K η M ε R *
        (∏ j, ‖Angle.b (q j) (θ j)‖)^(Fintype.card (I ⊕ H) - (Fintype.card H + 1 + g)) +
      radiusY (Fintype.card I) (Fintype.card Z) K ε γ R := by
  unfold SenderEstimates at hc
  have hn : Fintype.card (I ⊕ H) - (Fintype.card H + 1 + g) = Fintype.card I - 1 - g := by
    rw [Fintype.card_sum]
    omega
  rw [hn]
  refine le_trans ?_ (radius_pointwise q θ hq hq' hθ _ _ _ _ hK hη hM hε hγ hRS hg hgi
    hc.marked hc.clipped hc.gap hc.regularLoss hc.markedLoss hc.moment hc.far)
  refine Finset.sum_le_sum ?_
  intro z _
  rw [Transform.transform_factor μ ν p χ e f hzero hadd he, clipTransform,
    ← Transform.clipped_expansion, ← mul_sub, norm_mul, norm_prod]
  simp only [Angle.kernel_norm, Finset.prod_const_one, one_mul]
  exact le_rfl
end
end Bounty.Regular82.Arc
end SourceArcPointwise
section SourceArcBridge
namespace Bounty.Regular82.Arc
noncomputable section
open Real Angle Bounty.Regular82.Fourier
open scoped Classical
variable {Ω J F Z I H : Type*} [Fintype Ω] [Fintype J] [Fintype Z] [Fintype I] [Fintype H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bridge (p : J → ℝ) (t : ℕ) (h : J → ℕ) (u : Ω → J → ℕ)
    (w f : Ω → ℝ) (S : Ω → F) (s : F) (χ : Z → F → ℝ) (q : ℝ)
    (r : ℕ) (δ : ℝ) (a : I → Finset J → Z → ℝ) (m : (H → Finset J) → Z → ℝ)
    (hq : 0 < q) (hs : 0 < mass w S s)
    (horth : ∀ y, ∑ z, χ z s * χ z y = if y = s then q else 0)
    (hχ : ∀ z, |χ z s| ≤ 1)
    (hh : ∀ j, Even (h j)) (hu : ∀ x, S x = s → ∀ j, Even (u x j))
    (ht : 0 < t) (htot : t = Fintype.card (I ⊕ H)) {d : ℕ} (hd : 2*d ≤ t)
    (hp : ∀ j, 1/4 ≤ p j) (hp' : ∀ j, p j ≤ 3/4) (he : ∀ j, p j*t = h j)
    {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hfg : ∀ θ : J → ℝ, (∀ j, |θ j| ≤ π/2) →
      ∑ z, ‖transform p t h u w f S χ z θ - clipTransform p h r δ a m z θ‖ ≤
        X * (∏ j, ‖b (p j) (θ j)‖)^(t-d) + Y) :
    ‖↑(Bounty.Regular82.Fourier.cond w S s (fun x => if u x = h then f x else 0) /
      ∏ j, 2 * B (1/2) t (h j)) -
      ∑ A ∈ short (I ⊕ H) J r, (partialMoment (combination a m A) δ (fun z => χ z s)
        (q * mass w S s) : ℂ) * Bounty.Regular82.Fourier.kernel (fun j => M (p j) t (h j)) A‖ ≤
        (X * exp ((Fintype.card J:ℝ) * loss t d) + Y * (5 * √(t:ℝ))^Fintype.card J) /
          (q * mass w S s) := by
  have hp0 (j : J) : 0 < p j ∧ p j < 1 := by constructor <;> linarith [hp j, hp' j]
  have hle (j : J) : h j ≤ t := by
    exact_mod_cast (show (h j:ℝ) ≤ t by nlinarith [he j, hp' j])
  have herr := integrated (transform p t h u w f S χ) (clipTransform p h r δ a m)
    (fun z => χ z s) hχ (transform_integrable p t h u w f S χ)
    (clip_integrable p h r δ a m) p h ht hd hp hp' he (mul_pos hq hs) hX hY hfg
  rw [inversion p t h u w f S s χ q hq.ne' horth hh hu hp0 hle,
    clip_integral p h r δ a m t htot] at herr
  exact herr
end
end Bounty.Regular82.Arc
end SourceArcBridge
section SourceArcSender
namespace Bounty.Regular82.Arc
noncomputable section
open Real Bounty.Regular82.Fourier
open scoped Classical
variable {I H J Y F Z : Type*} [Fintype I] [Fintype H] [Fintype J] [Fintype Y] [Fintype Z]
  [AddCommMonoid F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_bridge (μ : I → Y → ℝ) (ν : H → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ)
    (e : J → Y → ℝ) (f : (H → Y) → ℝ) (q : J → ℝ) (h : J → ℕ) (r : ℕ) (δ : ℝ)
    (s : F) (N : ℝ) (hN : 0 < N)
    (hs : 0 < mass (Spectrum.joint (Sum.elim μ ν)) (Transform.total p) s)
    (horth : ∀ y, ∑ z, χ z s * χ z y = if y = s then N else 0)
    (hχ : ∀ z, |χ z s| ≤ 1)
    (hzero : ∀ z, χ z 0 = 1) (hadd : ∀ z x y, χ z (x+y) = χ z x * χ z y)
    (he : ∀ j y, |e j y| = 1) (hq : ∀ j, 1/4 ≤ q j) (hq' : ∀ j, q j ≤ 3/4)
    (hh : ∀ j, Even (h j)) (hu : ∀ x : I ⊕ H → Y, Transform.total p x = s →
      ∀ j, Even (Transform.count e x j))
    (t : ℕ) (htot : t = Fintype.card (I ⊕ H)) (hmean : ∀ j, q j * t = h j)
    {K η M ε γ R S : ℝ} {g : ℕ}
    (hK : 0 ≤ K) (hη : 0 ≤ η) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hRS : R ≤ S) (hg : 0 < g) (hgi : g < Fintype.card I)
    (hd : 2 * (Fintype.card H + 1 + g) ≤ t)
    (hc : ∀ θ : J → ℝ, (∀ j, |θ j| ≤ π/2) →
      SenderEstimates μ ν p χ e f q θ r δ K η M ε γ R S g) :
    ‖↑(Bounty.Regular82.Fourier.cond (Spectrum.joint (Sum.elim μ ν)) (Transform.total p) s
        (fun x => if Transform.count e x = h then Transform.restrictTest f x else 0) /
        ∏ j, 2 * Angle.B (1/2) t (h j)) -
      ∑ A ∈ short (I ⊕ H) J r,
        (partialMoment (combination (Transform.coeff μ p χ e) (Transform.mcoeff ν p χ e f) A)
          δ (fun z => χ z s) (N * mass (Spectrum.joint (Sum.elim μ ν)) (Transform.total p) s) : ℂ) *
        kernel (fun j => Angle.M (q j) t (h j)) A‖ ≤
      (radiusX (Fintype.card I) K η M ε R *
        exp ((Fintype.card J:ℝ) * loss t (Fintype.card H + 1 + g)) +
        radiusY (Fintype.card I) (Fintype.card Z) K ε γ R * (5 * √(t:ℝ))^Fintype.card J) /
      (N * mass (Spectrum.joint (Sum.elim μ ν)) (Transform.total p) s) := by
  have ht : 0 < t := by omega
  have hx : 0 ≤ radiusX (Fintype.card I) K η M ε R := by unfold radiusX; positivity
  have hy : 0 ≤ radiusY (Fintype.card I) (Fintype.card Z) K ε γ R := by unfold radiusY; positivity
  refine bridge q t h (Transform.count e) (Spectrum.joint (Sum.elim μ ν))
    (Transform.restrictTest f) (Transform.total p) s χ N r δ
    (Transform.coeff μ p χ e) (Transform.mcoeff ν p χ e f)
    hN hs horth hχ hh hu ht htot hd hq hq' hmean hx hy ?_
  intro θ hθ
  rw [htot]
  exact sender_pointwise μ ν p χ e f q θ h r δ hzero hadd he hq hq' hθ
    hK hη hM hε hγ hRS hg hgi (hc θ hθ)
end
end Bounty.Regular82.Arc
end SourceArcSender
section SourceTransformBounds
namespace Bounty.Regular82.Transform
open Finset Bounty.Regular82.Fourier
open scoped Classical
noncomputable section
variable {I H J Y F Z : Type*} [Fintype H] [Fintype J] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem markClip_loss (b c : J → ℂ) (hb : ∀ j, ‖b j‖ ≤ 1) (hc : ∀ j, ‖c j‖ ≤ 1)
    (r : ℕ) (Q : ℝ) (hQ : 1 ≤ Q) (m : (H → Finset J) → ℝ)
    (hm : ∀ A, |m A| ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ) :
    ‖(∑ A, ↑(m A) * block b c A) - markClip b c r δ m‖ ≤
      (∏ j, (Q * ‖c j‖ + ‖b j‖)) ^ Fintype.card H / Q ^ (r + 1) +
      (short H J r).card * δ := by
  have he : markClip b c r δ m =
      ∑ A ∈ short H J r with δ < ‖(m A : ℂ)‖, ↑(m A) * block b c A := by
    rw [markClip, sum_filter]
    refine sum_congr rfl fun A _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    split <;> simp
  rw [he]
  exact block_truncation b c hb hc r Q hQ (fun A => (m A : ℂ))
    (fun A => by simpa using hm A) δ hδ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regClip_loss (b c : J → ℂ) (hb : ∀ j, ‖b j‖ ≤ 1) (hc : ∀ j, ‖c j‖ ≤ 1)
    (r : ℕ) (Q : ℝ) (hQ : 1 ≤ Q) (a : Finset J → ℝ)
    (ha : ∀ U, |a U| ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ) :
    ‖(∑ U, ↑(a U) * monomial b c U) - regClip b c r δ a‖ ≤
      (∏ j, (Q * ‖c j‖ + ‖b j‖)) / Q ^ (r + 1) +
      (univ.filter fun U : Finset J => U.card ≤ r).card * δ := by
  let _ : DecidableEq Unit := fun x y => Classical.propDecidable (x = y)
  let m := fun A : Unit → Finset J => a (A ())
  have he : (∑ A, ↑(m A) * block b c A) = ∑ U, ↑(a U) * monomial b c U := by
    simp only [m, block, Fintype.prod_unique]
    exact (Equiv.funUnique Unit (Finset J)).sum_comp (fun U => ↑(a U) * monomial b c U)
  have ht : markClip b c r δ m = regClip b c r δ a := by
    unfold markClip regClip
    refine sum_bij (fun A _ => A ()) ?_ ?_ ?_ ?_
    · exact fun A hA => Fintype.mem_piFinset.mp hA ()
    · exact fun _ _ _ _ h => funext fun i => by cases i; exact h
    · exact fun U hU => ⟨fun _ => U, Fintype.mem_piFinset.mpr (fun _ => hU), rfl⟩
    · intro A _
      simp only [m, block, Fintype.prod_unique]
  have h := markClip_loss b c hb hc r Q hQ m (fun A => ha (A ())) δ hδ
  rw [he, ht, short_card, Fintype.card_unit, pow_one, pow_one] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem markClip_bound (b c : J → ℂ) (hb : ∀ j, ‖b j‖ ≤ 1) (hc : ∀ j, ‖c j‖ ≤ 1)
    (r : ℕ) (δ : ℝ) (m : (H → Finset J) → ℝ) (hm : ∀ A, |m A| ≤ 1) :
    ‖markClip b c r δ m‖ ≤ (short H J r).card := by
  unfold markClip
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _A ∈ short H J r, (1 : ℝ) := by
      refine sum_le_sum fun A _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_of_le_one_right (abs_nonneg _) (block_le_one b c A hb hc)).trans ?_
      split
      · exact hm A
      · simp
    _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_characteristic {X : Type*} (μ : I → Y → ℝ)
    (p : Y → F) (χ : Z → F → ℝ) (U : X → Y → ℝ) (x : J → X)
    (i : I) (z : Z) (q θ : J → ℝ) :
    regular μ p χ (fun j => U (x j)) i z
      (fun j => Angle.b (q j) (θ j)) (fun j => Angle.c (q j) (θ j)) =
    Spectrum.characteristic (μ i) (fun y => χ z (p y)) (Spectrum.tilt U q θ) x := by
  simp only [regular, factor, Spectrum.characteristic, Spectrum.tilt, Spectrum.bit,
    Complex.ofReal_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_bound (ν : H → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ) (ε : J → Y → ℝ)
    (f : (H → Y) → ℝ) (hν : ∀ i y, 0 ≤ ν i y) (hn : ∀ i, ∑ y, ν i y = 1)
    (hχ : ∀ z y, |χ z y| = 1) (he : ∀ j y, |ε j y| = 1) (hf : ∀ x, |f x| ≤ 1)
    (z : Z) (q θ : J → ℝ) :
    ‖marked ν p χ ε f z (fun j => Angle.b (q j) (θ j)) (fun j => Angle.c (q j) (θ j))‖ ≤
      Spectrum.amplification q ^ Fintype.card H := by
  unfold marked
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x : H → Y, ∏ i, ν i (x i) * Spectrum.amplification q := by
      refine sum_le_sum fun x _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
      refine (mul_le_of_le_one_left (prod_nonneg fun _ _ => norm_nonneg _) (hf x)).trans ?_
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      rw [factor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (hν i _), hχ, mul_one, norm_prod]
      refine mul_le_mul_of_nonneg_left ?_ (hν _ _)
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun j _ => Spectrum.bit_bound _ _ _ (he j (x i)))
    _ = _ := by
      simp only [prod_mul_distrib, prod_const, card_univ, ← sum_mul]
      rw [← Fintype.prod_sum]
      simp [hn]
end
end Bounty.Regular82.Transform
end SourceTransformBounds
section SourceMomentFourier
namespace Bounty.Regular82
namespace Moment
open Finset Bounty.Regular82.Fourier
open scoped Classical
noncomputable section
variable {J Z U : Type*} [Fintype J] [Fintype Z] [Fintype U]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_moment (w : U → ℝ) (a : U → Z → ℝ)
    {g : ℕ} {M : ℝ} (hg : 0 < g) (hw : ∀ u, 0 ≤ w u)
    (ha : ∀ u, ∑ z, |a u z| ^ g ≤ M) :
    ∑ z, (∑ u, w u * |a u z|)^g ≤ M * (∑ u, w u)^g := by
  let t := ∑ u, w u
  have hn : 0 ≤ t := sum_nonneg fun u _ => hw u
  rcases hn.eq_or_lt with h|ht
  · have hz (u : U) : w u = 0 := by
      have h' : w u ≤ t := single_le_sum (fun i _ => hw i) (mem_univ u)
      exact le_antisymm (h'.trans_eq h.symm) (hw u)
    simp [hz, zero_pow hg.ne']
  let p := fun u => w u / t
  have hp (u : U) : 0 ≤ p u := div_nonneg (hw u) ht.le
  have hsum : ∑ u, p u = 1 := by
    unfold p
    rw [← sum_div, div_self ht.ne']
  have eq (z : Z) : (∑ u, w u * |a u z|) = (∑ u, p u * |a u z|) * t := by
    rw [sum_mul]
    apply sum_congr rfl
    intro u _
    rw [mul_right_comm, show p u * t = w u from div_mul_cancel₀ _ ht.ne']
  have hbound : (∑ z, (∑ u, p u * |a u z|)^g) ≤ M := by
    calc
      _ ≤ ∑ z, ∑ u, p u * |a u z|^g := by
        apply sum_le_sum
        intro z _
        exact Real.pow_arith_mean_le_arith_mean_pow univ p (fun u => |a u z|)
          (fun i _ => hp i) hsum (fun i _ => abs_nonneg _) g
      _ = ∑ u, p u * ∑ z, |a u z|^g := by rw [sum_comm]; simp only [mul_sum]
      _ ≤ ∑ u, p u * M := sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (ha u) (hp u)
      _ = M := by rw [← sum_mul, hsum, one_mul]
  simp_rw [eq, mul_pow]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hbound (pow_nonneg ht.le _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def kept (a : Finset J → ℝ) (r : ℕ) (δ : ℝ) : Finset (Finset J) :=
  (univ.filter fun U : Finset J => U.card ≤ r).filter fun U => δ < |a U|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clip_eq (a : Finset J → ℝ) (b c : J → ℂ) (r : ℕ) (δ : ℝ) :
    regClip b c r δ a = ∑ U ∈ kept a r δ, (a U : ℂ) * monomial b c U := by
  rw [regClip, kept]
  conv_rhs => rw [sum_filter]
  apply sum_congr rfl
  intro U _
  by_cases h : δ < |a U| <;> simp [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_subset_le (a : Finset J → ℝ) (b c : J → ℂ) (S : Finset (Finset J)) :
    ‖∑ U ∈ S, (a U : ℂ) * monomial b c U‖ ≤ ∑ U, ‖monomial b c U‖ * |a U| := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => mul_nonneg (norm_nonneg _) (abs_nonneg _)))
  apply sum_le_sum
  intro U _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_moment (a : Finset J → Z → ℝ) (b c : J → ℂ) (r : ℕ) (δ : ℝ)
    {g : ℕ} {M : ℝ} (hg : 0 < g) (ha : ∀ U, ∑ z, |a U z| ^ g ≤ M) :
    ∑ z, (max ‖∑ U, (a U z : ℂ) * monomial b c U‖
      ‖regClip b c r δ (fun U => a U z)‖) ^ g ≤ M * (∏ j, (‖c j‖ + ‖b j‖)) ^ g := by
  have hgen : ∑ U, ‖monomial b c U‖ = ∏ j, (‖c j‖ + ‖b j‖) := by
    simpa only [one_pow, one_mul] using generate b c 1
  rw [← hgen]
  refine le_trans ?_ (weighted_moment (fun U => ‖monomial b c U‖) a hg
    (fun _ => norm_nonneg _) ha)
  apply sum_le_sum
  intro z _
  rw [clip_eq]
  exact pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _))
    (max_le (regular_subset_le _ _ _ univ) (regular_subset_le _ _ _ _)) _
end
end Moment
end Bounty.Regular82
end SourceMomentFourier
section SourceMomentClip
namespace Bounty.Regular82
namespace Moment
open Finset Bounty.Regular82.Fourier
open scoped Classical symmDiff
noncomputable section
variable {J : Type*} [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem monomial_small (b c : J → ℂ) (s : ℕ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hk : κ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) (hc : ∀ j, ‖c j‖ ≤ κ)
    (U : Finset J) (hU : s ≤ U.card) :
    ‖monomial b c U‖ ≤ κ^s := by
  rw [monomial, norm_mul, norm_prod, norm_prod]
  refine (mul_le_of_le_one_right (prod_nonneg fun _ _ => norm_nonneg _)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hb j))).trans ?_
  refine (prod_le_prod₀ (s := U) (fun j _ => norm_nonneg (c j)) (fun j _ => hc j)).trans ?_
  rw [prod_const]
  exact pow_le_pow_of_le_one hκ hk hU
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_clip (a : Finset J → ℝ) (b c : J → ℂ) (r : ℕ) (δ : ℝ)
    (D : Finset (Finset J)) (s : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (hk : κ ≤ 1)
    (ha : ∀ U, |a U| ≤ 1) (hcb : ∀ j, ‖c j‖ ≤ ‖b j‖) (hb : ∀ j, ‖b j‖ ≤ 1)
    (hc : ∀ j, ‖c j‖ ≤ κ) (hgap : ∀ U ∈ D, U ≠ ∅ → 2*s ≤ U.card)
    (hd : ∀ U V : Finset J, U.card ≤ r → V.card ≤ r → δ < |a U| → δ < |a V| → U ∆ V ∈ D) :
    ‖regClip b c r δ a‖ ≤ (∏ j, ‖b j‖) + D.card * κ^s := by
  let K := kept a r δ
  have hr (U : Finset J) (hU : U ∈ K) : U.card ≤ r ∧ δ < |a U| :=
    ⟨(mem_filter.mp (mem_filter.mp hU).1).2, (mem_filter.mp hU).2⟩
  have hrel (U) (hU : U ∈ K) (V) (hV : V ∈ K) : U ∆ V ∈ D :=
    hd U V (hr U hU).1 (hr V hV).1 (hr U hU).2 (hr V hV).2
  have hmin : (K.filter fun U => U.card < s).card ≤ 1 := by
    apply card_le_one.mpr
    intro U hU V hV
    exact retained_unique K D hrel s hgap U V (mem_filter.mp hU).1 (mem_filter.mp hV).1
      (mem_filter.mp hU).2 (mem_filter.mp hV).2
  have hrest : (K.filter fun U => ¬ U.card < s).card ≤ D.card :=
    (card_filter_le _ _).trans (retained_card K D hrel)
  have hu (U : Finset J) : ‖(a U : ℂ) * monomial b c U‖ ≤ ‖monomial b c U‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha U)
  rw [clip_eq]
  apply (norm_sum_le _ _).trans
  rw [← sum_filter_add_sum_filter_not K (fun U => U.card < s)]
  apply add_le_add
  · refine (sum_le_sum (fun U _ => (hu U).trans (monomial_bound b c U hcb))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (prod_nonneg fun _ _ => norm_nonneg _) (by exact_mod_cast hmin)
  · refine (sum_le_sum (fun U hU => (hu U).trans
      (monomial_small b c s hκ hk hb hc U (le_of_not_gt (mem_filter.mp hU).2)))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrest) (pow_nonneg hκ s)
end
end Moment
end Bounty.Regular82
end SourceMomentClip
section SourceArcEstimates
namespace Bounty.Regular82.Arc
noncomputable section
open Real Finset Bounty.Regular82.Fourier
open scoped Classical symmDiff
variable {I H J Y F Z : Type*} [Fintype I] [Fintype H] [Fintype J] [Fintype Y] [Fintype Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem generation (q θ : J → ℝ) (hq : ∀ j, 1/4 ≤ q j) (hq' : ∀ j, q j ≤ 3/4)
    {Q R : ℝ} (hQ : 0 ≤ Q) (hR : ∑ j, θ j ^ 2 ≤ R) :
    (∏ j, (Q * ‖cf q θ j‖ + ‖bf q θ j‖)) ≤ exp (Q * width q R) :=
  generating_bound q θ hq hq' hQ hR
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_estimates (μ : I → Y → ℝ) (ν : H → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ)
    (e : J → Y → ℝ) (f : (H → Y) → ℝ) (q : J → ℝ) (r s : ℕ) (δ : ℝ)
    (hμ : ∀ i y, 0 ≤ μ i y) (hn : ∀ i, ∑ y, μ i y = 1)
    (hν : ∀ i y, 0 ≤ ν i y) (hn' : ∀ i, ∑ y, ν i y = 1)
    (hχ : ∀ z y, |χ z y| = 1) (he : ∀ j y, |e j y| = 1) (hf : ∀ x, |f x| ≤ 1)
    (hq : ∀ j, 1/4 ≤ q j) (hq' : ∀ j, q j ≤ 3/4)
    {Q K η M₀ M ε γ R S : ℝ} {g : ℕ}
    (hδ : 0 ≤ δ) (hM₀ : 0 ≤ M₀) (hRS : R ≤ S) (hg : 0 < g)
    (D : Finset (Finset J))
    (hgap : ∀ U ∈ D, U ≠ ∅ → 2*s ≤ U.card)
    (hd : ∀ i z, ∀ U V : Finset J, U.card ≤ r → V.card ≤ r →
      δ < |Transform.coeff μ p χ e i U z| → δ < |Transform.coeff μ p χ e i V z| → U ∆ V ∈ D)
    (hm : ∀ i U, ∑ z, |Transform.coeff μ p χ e i U z|^g ≤ M₀)
    (hpar : Parameters q r s g (Fintype.card H) D.card Q δ K η M₀ M ε R S)
    (hfar : ∀ θ : J → ℝ, (∀ j, |θ j| ≤ π/2) → S ≤ (∑ j, θ j ^ 2) →
      ∀ i z, ‖Transform.regular μ p χ e i z (bf q θ) (cf q θ)‖ ≤ γ)
    (θ : J → ℝ) (hθ : ∀ j, |θ j| ≤ π/2) :
    SenderEstimates μ ν p χ e f q θ r δ K η M ε γ R S g := by
  have ha := Transform.coeff_bound μ p χ e hμ hn hχ he
  have ha' := Transform.mcoeff_bound ν p χ e f hν hn' hχ he hf
  have hb (j : J) : ‖bf q θ j‖ ≤ 1 :=
    Angle.norm_b_le_one _ _ (by linarith [hq j]) (by linarith [hq' j])
  have hcb (j : J) : ‖cf q θ j‖ ≤ ‖bf q θ j‖ :=
    Angle.norm_c_le_b _ _ (by linarith [hq j]) (by linarith [hq' j]) (hθ j)
  have hc (j : J) : ‖cf q θ j‖ ≤ 1 := (hcb j).trans (hb j)
  have hc' (j : J) : ‖cf q θ j‖ ≤ 4/5 :=
    Angle.norm_c_le (q j) _ (abs_le.mpr (by constructor <;> linarith [hq j, hq' j])) (hθ j)
  have hcount : ((short H J r).card:ℝ) = (countShort J r:ℝ)^Fintype.card H := by
    rw [short_card, Nat.cast_pow, countShort]
  have hQ : 0 ≤ Q := zero_le_one.trans hpar.weight
  unfold SenderEstimates
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hfar θ hθ⟩
  · exact fun z => (Transform.marked_bound ν p χ e f hν hn' hχ he hf z q θ).trans hpar.amp
  · intro z
    refine (Transform.markClip_bound _ _ hb hc r δ _ (fun A => ha' A z)).trans ?_
    rw [hcount]
    exact hpar.volume
  · intro i z
    have h := Moment.regular_clip (fun U => Transform.coeff μ p χ e i U z)
      (bf q θ) (cf q θ) r δ D s (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)
      (fun U => ha i U z) hcb hb hc' hgap (hd i z)
    refine (add_le_add h (le_refl η)).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl hpar.gap
  · intro hS i z
    rw [Transform.regular_expand]
    refine (Transform.regClip_loss _ _ hb hc r Q hpar.weight _ (fun U => ha i U z)
      δ hδ).trans (le_trans ?_ hpar.regular)
    exact add_le_add (div_le_div_of_nonneg_right
      (generation q θ hq hq' hQ hS) (by positivity)) le_rfl
  · intro hR z
    rw [Transform.marked_expand]
    refine (Transform.markClip_loss _ _ hb hc r Q hpar.weight _ (fun A => ha' A z)
      δ hδ).trans (le_trans ?_ hpar.marked)
    rw [hcount]
    exact add_le_add (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (prod_nonneg (fun _ _ => by positivity))
        (generation q θ hq hq' hQ (hR.trans hRS)) _) (by positivity)) le_rfl
  · intro hR i
    simp_rw [Transform.regular_expand]
    have h : (∏ j, (‖cf q θ j‖ + ‖bf q θ j‖)) ≤ exp (width q R) := by
      simpa only [one_mul] using generation q θ hq hq' zero_le_one hR
    refine (Moment.regular_moment (Transform.coeff μ p χ e i) (bf q θ) (cf q θ)
      r δ hg (hm i)).trans (le_trans ?_ hpar.moment)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (prod_nonneg (fun _ _ => by positivity)) h g) hM₀
end
end Bounty.Regular82.Arc
end SourceArcEstimates
section SourceFourierFinal
namespace Bounty.Regular82.Fourier
open Finset Real
open scoped Classical symmDiff
noncomputable section
variable {I H J Y F Z : Type*} [Fintype I] [Fintype H] [Fintype J] [Fintype Y] [Fintype Z]
  [AddCommMonoid F] [AddCommGroup Z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem final_numerator
    (μ : I → Y → ℝ) (ν : H → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ)
    (e : J → Y → ℝ) (f : (H → Y) → ℝ) (v : J → Z) (σ : J → ℝ)
    (q : J → ℝ) (h : J → ℕ) (s : F) (N : ℝ) (hN : 0 < N)
    (hs : 0 < mass (Spectrum.joint (Sum.elim μ ν)) (Transform.total p) s)
    (horth : ∀ y, ∑ z, χ z s * χ z y = if y = s then N else 0)
    (hμ : ∀ i y, 0 ≤ μ i y) (hn : ∀ i, ∑ y, μ i y = 1)
    (hν : ∀ i y, 0 ≤ ν i y) (hn' : ∀ i, ∑ y, ν i y = 1)
    (hχ : ∀ z y, |χ z y| = 1)
    (hz : ∀ z, χ z 0 = 1) (hadd : ∀ z x y, χ z (x+y) = χ z x * χ z y)
    (hz' : ∀ y, χ 0 y = 1) (hadd' : ∀ z w y, χ (z+w) y = χ z y * χ w y)
    (hbin : ∀ z : Z, z + z = 0)
    (he : ∀ j y, e j y = σ j * χ (v j) (p y)) (hσ : ∀ j, |σ j| = 1)
    (hvs : ∀ j, χ (v j) s = 1) (hf : ∀ x, |f x| ≤ 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (M₀ : ℝ) (hM₀ : 0 ≤ M₀)
    (g : ℕ) (hg : 0 < g) (hgi : g < Fintype.card I)
    (hsp : ∀ i, ∑ z, |Transform.spectrum μ p χ i z| ^ g ≤ M₀)
    (T : Finset J) (r : ℕ) (hT : T.card ≤ r)
    (D E : Finset (Finset J)) (hD : ∅ ∈ D) (hE : ∅ ∈ E)
    (hd : Relations (Transform.spectrum μ p χ) δ r (Transform.shift v) D)
    (hm : MarkedRelations (Transform.spectrum μ p χ) δ r (Transform.mcoeff ν p χ e f) T E)
    (l : ℕ) (hgd : ∀ V ∈ D, V ≠ ∅ → l ≤ V.card) (hge : ∀ V ∈ E, V ≠ ∅ → l ≤ V.card)
    (t : ℕ) (ht : 12 ≤ t) (htot : t = Fintype.card (I ⊕ H)) (hr : Fintype.card H ≤ 3)
    (hq : ∀ j, 1/4 ≤ q j) (hq' : ∀ j, q j ≤ 3/4) (hmean : ∀ j, q j*t = h j)
    (hsmall : ∀ j, 240 * (|2*q j-1| + 32/Real.sqrt t) ≤ 1/16)
    (htEven : Even t) (hh : ∀ j, Even (h j))
    {Q K η M ε γ R S : ℝ}
    (hK : 0 ≤ K) (hη : 0 ≤ η) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hRS : R ≤ S) (hhalf : 2 * (Fintype.card H + 1 + g) ≤ t)
    (hpar : Arc.Parameters q r (l/2) g (Fintype.card H) D.card Q δ K η M₀ M ε R S)
    (hfar : ∀ θ : J → ℝ, (∀ j, |θ j| ≤ π/2) → S ≤ (∑ j, θ j ^ 2) →
      ∀ i z, ‖Transform.regular μ p χ e i z (Arc.bf q θ) (Arc.cf q θ)‖ ≤ γ) :
    |(∑ x, eventWeight (prior (Spectrum.joint (Sum.elim μ ν)) (Transform.total p) s)
        (fun x => Transform.count e x = h) x * Transform.restrictTest f x) / fairScale t h -
      ∑ x, prior (Spectrum.joint (Sum.elim μ ν)) (Transform.total p) s x *
        Transform.restrictTest f x * ratioProd t h T (Transform.signs e) x| ≤
      (radiusX (Fintype.card I) K η M ε R *
        exp ((Fintype.card J:ℝ) * Arc.loss t (Fintype.card H + 1 + g)) +
        radiusY (Fintype.card I) (Fintype.card Z) K ε γ R * (5 * √(t:ℝ))^Fintype.card J) /
      (N * mass (Spectrum.joint (Sum.elim μ ν)) (Transform.total p) s) +
      assignmentError δ M₀ (N * mass (Spectrum.joint (Sum.elim μ ν)) (Transform.total p) s)
        t (Fintype.card J) (Fintype.card I) (Fintype.card H) T.card D.card E.card l
        (smallSets J r).card := by
  have he' := Transform.signs_unit p χ e v σ he hσ hχ
  have hd' (i : I) (z : Z) (U V : Finset J) (hu : U.card ≤ r) (hv : V.card ≤ r)
      (hi : δ < |Transform.coeff μ p χ e i U z|)
      (hj : δ < |Transform.coeff μ p χ e i V z|) : U ∆ V ∈ D := by
    rw [Transform.coeff_shift μ p χ e v σ he hσ hz' hadd'] at hi hj
    exact related _ δ r _ (Transform.shift_delta v hbin) hbin D hd z U V hu hv i i hi hj
  have hfg := Arc.sender_estimates μ ν p χ e f q r (l/2) δ hμ hn hν hn' hχ he' hf hq hq'
    hδ hM₀ hRS hg D (fun U hu hne => (Nat.mul_div_le l 2).trans (hgd U hu hne))
    hd' (shifted_moment μ p χ e v σ he hσ hz' hadd' g M₀ hsp) hpar hfar
  have hclip := Arc.sender_bridge μ ν p χ e f q h r δ s N hN hs horth
    (fun z => (hχ z s).le) hz hadd he' hq hq' hh
    (Transform.count_even p χ e v σ he hσ he' hz hadd s hvs (htot ▸ htEven))
    t htot hmean hK hη hM hε hγ hRS hg hgi hhalf hfg
  exact instance_numerator μ ν p χ e f v σ q h s N hN hs horth hμ hn hν hn' hχ
    hz hadd hz' hadd' hbin he hσ hf δ hδ M₀ hM₀ g hg hgi hsp T r hT D E hD hE hd hm
    l hgd hge t ht htot hr hq hq' hmean hsmall _ hclip
end
end Bounty.Regular82.Fourier
end SourceFourierFinal
section SourceScaleCBFinal
namespace Bounty.Regular82.ScaleCB
open Finset Real Scale CBS Bounty.Regular82.Fourier
open scoped Classical
noncomputable section
variable {I H J Y F Z : Type} [Fintype I] [Fintype H] [Fintype J] [Fintype Y] [Fintype Z]
  [AddCommMonoid F] [AddCommGroup Z]
  {A δ α B W η₀ L ξ : ℝ} {g v N m u : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Ready.numerator
    (hw : Ready A δ α B W η₀ L g v N)
    (hb : Support82.Budget A ξ δ L m u ⌊α * L⌋₊)
    (μ : I → Y → ℝ) (ν : H → Y → ℝ) (p : Y → F) (χ : Z → F → ℝ)
    (e : J → Y → ℝ) (f : (H → Y) → ℝ) (a : J → Z) (σ : J → ℝ)
    (h : J → ℕ) (s : F) (Q : ℝ) (hQ : 0 < Q)
    (hP : exp (-√L) ≤ Q * mass (Spectrum.joint (Sum.elim μ ν)) (Transform.total p) s)
    (horth : ∀ y, ∑ z, χ z s * χ z y = if y = s then Q else 0)
    (hμ : ∀ i y, 0 ≤ μ i y) (hn : ∀ i, ∑ y, μ i y = 1)
    (hν : ∀ i y, 0 ≤ ν i y) (hn' : ∀ i, ∑ y, ν i y = 1)
    (hχ : ∀ z y, |χ z y| = 1)
    (hz : ∀ z, χ z 0 = 1) (hadd : ∀ z x y, χ z (x+y) = χ z x * χ z y)
    (hz' : ∀ y, χ 0 y = 1) (hadd' : ∀ z w y, χ (z+w) y = χ z y * χ w y)
    (hbin : ∀ z : Z, z + z = 0)
    (he : ∀ j y, e j y = σ j * χ (a j) (p y)) (hσ : ∀ j, |σ j| = 1)
    (hvs : ∀ j, χ (a j) s = 1) (hf : ∀ x, |f x| ≤ 1)
    (hsp : ∀ i, ∑ z, |Transform.spectrum μ p χ i z| ^ g ≤ exp (δ*L/100))
    (T : Finset J) (hT : T.card ≤ 2)
    (D E : Finset (Finset J)) (hD : ∅ ∈ D) (hE : ∅ ∈ E)
    (hd : Relations (Transform.spectrum μ p χ) (exp (-(δ*L))) ⌊α*L⌋₊ (Transform.shift a) D)
    (hm : MarkedRelations (Transform.spectrum μ p χ) (exp (-(δ*L))) ⌊α*L⌋₊
      (Transform.mcoeff ν p χ e f) T E)
    (hgd : ∀ V ∈ D, V ≠ ∅ → cutoff A L ≤ V.card)
    (hge : ∀ V ∈ E, V ≠ ∅ → cutoff A L ≤ V.card)
    (hd' : (D.card:ℝ) ≤ L^v) (he' : (E.card:ℝ) ≤ L^v)
    (hk : (Fintype.card J:ℝ) ≤ 2*A*L) (hzs : (Fintype.card Z:ℝ) ≤ exp (B*L))
    (htot : senders L = Fintype.card (I ⊕ H)) (hr : Fintype.card H ≤ 3)
    (hh : ∀ j, Even (h j)) (hwnd : ∀ j, |(h j:ℝ) - (senders L:ℝ)/2| ≤ 3 * tol A L)
    (hfar : ∀ θ : J → ℝ, (∀ j, |θ j| ≤ π/2) → η₀*L ≤ (∑ j, θ j ^ 2) →
      ∀ i z, ‖Transform.regular μ p χ e i z (Arc.bf (tilt L h) θ) (Arc.cf (tilt L h) θ)‖ ≤
        exp (-(log L)^27)) :
    |(∑ x, eventWeight (prior (Spectrum.joint (Sum.elim μ ν)) (Transform.total p) s)
        (fun x => Transform.count e x = h) x * Transform.restrictTest f x) /
        fairScale (senders L) h -
      ∑ x, prior (Spectrum.joint (Sum.elim μ ν)) (Transform.total p) s x *
        Transform.restrictTest f x * ratioProd (senders L) h T (Transform.signs e) x| ≤
      1 / L^N := by
  have hs : 0 < mass (Spectrum.joint (Sum.elim μ ν)) (Transform.total p) s :=
    pos_of_mul_pos_right ((exp_pos _).trans_le hP) hQ.le
  have hnadd : Fintype.card I + Fintype.card H = senders L := by
    rw [htot, Fintype.card_sum]
  have ht := hw.times
  obtain ⟨hgi, hhalf⟩ := hw.many _ _ hnadd hr
  have hq := fun j => hw.rows (h j) (hwnd j)
  obtain ⟨hRS, hpar⟩ := hw.params h hb hk hd' hr hwnd
  have hv : ((smallSets J ⌊α*L⌋₊).card : ℝ) ≤ exp (δ*L/1000) :=
    hb.short_count hk (by omega)
  refine le_trans (final_numerator μ ν p χ e f a σ (tilt L h) h s Q hQ hs horth hμ hn
    hν hn' hχ hz hadd hz' hadd' hbin he hσ hvs hf _ (exp_pos _).le _ (exp_pos _).le
    g hw.gpos hgi hsp T _ (hT.trans hb.cutoff) D E hD hE hd hm _ hgd hge _ ht htot hr
    (fun j => (hq j).1) (fun j => (hq j).2.1) (fun j => (hq j).2.2.1)
    (fun j => (hq j).2.2.2) (senders_even _) hh
    (exp_pos _).le (exp_pos _).le (exp_pos _).le (exp_pos _).le (exp_pos _).le
    hRS hhalf hpar hfar) ?_
  exact hw.total _ _ _ _ _ _ _ _ _ hk hnadd hr hT hzs hd' he' hv hP
end
end Bounty.Regular82.ScaleCB
end SourceScaleCBFinal
section SourceTiltRows
namespace Bounty.Regular82.Tilt
open Real Parity
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def seen (i : I) (x : V) : Event I V := fun n X => ∃ j : Pos n, j.1 = i ∧ X j = x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def internal (G : SimpleGraph V) (δ K : ℝ) : Event I V :=
  fun n X => ∃ j, misses G (X j) δ K n X
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def outsideEvent (G : SimpleGraph V) (p : V → ℝ) (δ K : ℝ) : Event I V :=
  fun n X => δ < ∑ x, if misses G x δ K n X then p x else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tiltLoss (δ K : ℝ) := 4 * exp (-(δ^2 * K * (1 / 32 - 1 / 80000)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rowError (m : ℕ) (d ε δ K : ℝ) := rowLoss m d ε δ + tiltLoss δ K
variable {w : ℕ → ℝ} {G : SimpleGraph V} {B : Finset (I → ℕ)}
  {μ base : I → V → ℝ} {p q : V → ℝ} {C d ε δ K : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_rows (hw : ∀ j, 0 ≤ w j) (hb : Law base)
    (ho : Optimizer base μ (fun ν => Z w ν G) K (δ / 10000) d)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hB : ∀ n ∈ B, (Fintype.card (Pos n) : ℝ) ≤ 2 * K)
    (exc : I → Prop) (hs : ∀ n ∈ B, (∑ j : Pos n, if exc j.1 then (1 : ℝ) else 0) ≤ δ * K / 2)
    (hn : ∀ x, 0 ≤ p x) (hp : ∀ x, p x ≤ exp d * q x) (hprob : ∑ x, p x ≤ 1)
    (hop : ∀ j, ¬ exc j → Op G q (base j) ε)
    (r A : V → ℝ) (hr : ∀ x, 0 ≤ r x) (ha : ∀ x, 0 ≤ A x)
    (hC : 0 ≤ C) (hc : ∀ x, r x * A x = C * p x)
    (E : V → Event I V) (hE : ∀ x ν, Law ν → (∀ i y, ν i y ≤ exp (δ / 8) * μ i y) →
      em w G B ν (E x) ≤ A x * Z w ν G) :
    (∑ x, r x * em w G B μ (fun n X => E x n X ∧ misses G x δ K n X)) ≤
      C * rowError (Fintype.card I) d ε δ K * Z w μ G := by
  have hz : 0 ≤ Z w μ G := (by norm_num : (0 : ℝ) ≤ 1 / 6).trans ho.lower
  have hl : 0 ≤ tiltLoss δ K := by unfold tiltLoss; positivity
  have hpoint (x : V) : em w G B μ (fun n X => E x n X ∧ misses G x δ K n X) ≤
      A x * ((if exception G μ exc δ x then 1 else 0) + tiltLoss δ K) * Z w μ G := by
    by_cases hx : exception G μ exc δ x
    · simp only [hx, ↓reduceIte]
      refine le_trans (em_mono hw ho.toLaw (F := E x) (fun _ _ _ h => h.1)) ?_
      refine (hE x μ ho.toLaw ?_).trans ?_
      · intro i y
        exact le_mul_of_one_le_left (ho.nonneg i y)
          (one_le_exp_iff.mpr (by positivity))
      · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (ha x)
          (by linarith)) hz
    · simp only [hx, ↓reduceIte, zero_add]
      refine le_trans (em_mono hw ho.toLaw
        (F := fun n X => E x n X ∧ atypical μ (adj G x) δ K n X) ?_) ?_
      · exact fun n h X hh => ⟨hh.1, Classical.byContradiction fun ht =>
          degree_control ho.toLaw hδ (hB n h) (hs n h) X x hx ht hh.2⟩
      · refine (concentration hw ho (adj_range G x) hδ hδ' hB (ha x) (hE x)).trans ?_
        unfold tiltLoss
        exact le_of_eq (by ring)
  calc
    _ ≤ ∑ x, C * ((if exception G μ exc δ x then p x else 0) + p x * tiltLoss δ K)
          * Z w μ G := by
      refine Finset.sum_le_sum fun x _ => le_trans
        (mul_le_mul_of_nonneg_left (hpoint x) (hr x)) ?_
      rw [← mul_assoc, ← mul_assoc, hc]
      split <;> exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (exception_bound hb ho.toFeasible hδ hn hp hop)
          (mul_le_of_le_one_left hl hprob)) hC) hz
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem internal_bound (hw : ∀ j, 0 ≤ w j) (hb : Law base)
    (ho : Optimizer base μ (fun ν => Z w ν G) K (δ / 10000) d)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hB : ∀ n ∈ B, (Fintype.card (Pos n) : ℝ) ≤ 2 * K)
    (hs : ∀ n ∈ B, ∀ i, (n i : ℝ) ≤ δ * K / 2)
    (hop : ∀ i j, i ≠ j → Op G (base i) (base j) ε)
    (hC : 0 ≤ C)
    (hmark : ∀ ν : I → V → ℝ, Law ν → ∀ i x,
      em w G B ν (seen i x) ≤ C * ν i x * Z w ν G) :
    em w G B μ (internal G δ K) ≤ Fintype.card I *
      (C * exp (δ / 8) * rowError (Fintype.card I) d ε δ K * Z w μ G) := by
  let E (i : I) (x : V) : Event I V := fun n X => seen i x n X ∧ misses G x δ K n X
  refine le_trans (em_mono hw ho.toLaw (F := fun n X => ∃ i x, E i x n X) ?_) ?_
  · rintro n hn X ⟨j,hj⟩
    exact ⟨j.1,X j,⟨j,rfl,rfl⟩,hj⟩
  refine (em_exists hw ho.toLaw (fun i n X => ∃ x, E i x n X)).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => (em_exists hw ho.toLaw (E i)).trans ?_
  have hcount (n : I → ℕ) (hn : n ∈ B) :
      (∑ j : Pos n, if i = j.1 then (1 : ℝ) else 0) ≤ δ * K / 2 := by
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ j : I, if i = j then (n j : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j <;> simp [hij]
      _ ≤ _ := by simpa using hs n hn i
  have ht := weighted_rows hw hb ho hδ hδ' hB (fun j => i = j) hcount
    (ho.nonneg i) (ho.dom i) (ho.total i).le (hop i)
    (fun _ => 1) (fun x => C * exp (δ / 8) * μ i x)
    (fun _ => zero_le_one) (fun x => mul_nonneg (by positivity) (ho.nonneg i x))
    (show 0 ≤ C * exp (δ / 8) by positivity) (fun x => one_mul _)
    (seen i) (by
      intro x ν hν ht
      refine (hmark ν hν i x).trans (mul_le_mul_of_nonneg_right ?_ ?_)
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (ht i x) hC
      · exact tsum_nonneg fun n => Finset.sum_nonneg fun X _ =>
          term_nonneg (G := G) hw hν n X)
  simpa only [one_mul, E, Finset.card_univ] using ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem outsideEvent_bound (hw : ∀ j, 0 ≤ w j) (hb : Law base)
    (ho : Optimizer base μ (fun ν => Z w ν G) K (δ / 10000) d)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hB : ∀ n ∈ B, (Fintype.card (Pos n) : ℝ) ≤ 2 * K)
    (hs : Summable (coeff (I := I) w)) (hn : ∀ x, 0 ≤ p x) (hprob : ∑ x, p x ≤ 1)
    (hop : ∀ j, Op G p (base j) ε) :
    em w G B μ (outsideEvent G p δ K) ≤
      rowError (Fintype.card I) d ε δ K * Z w μ G / δ := by
  rw [le_div_iff₀ hδ, mul_comm]
  refine (em_average hw ho.toLaw (fun x => misses G x δ K) p hn δ).trans ?_
  have hp : ∀ x, p x ≤ exp d * p x := fun x =>
    le_mul_of_one_le_left (hn x) (one_le_exp_iff.mpr ho.log_nonneg)
  have he : ∀ n ∈ B, (∑ _j : Pos n, @ite ℝ False (Classical.propDecidable False) 1 0) ≤ δ * K / 2 := by
    intro n h
    have hx : 0 ≤ K := by linarith [hB n h, Nat.cast_nonneg (α := ℝ) (Fintype.card (Pos n))]
    simp only [↓reduceIte, Finset.sum_const_zero]
    positivity
  have ht := weighted_rows hw hb ho hδ hδ' hB (fun _ => False) he hn hp hprob
    (fun j _ => hop j) p (fun _ => 1) hn (fun _ => zero_le_one)
    (show (0 : ℝ) ≤ 1 from zero_le_one) (fun x => by simp)
    (fun _ _ _ => True) (fun x ν hν _ => by rw [one_mul]; exact em_le_Z hw hν hs)
  simpa only [true_and, one_mul] using ht
end
end Bounty.Regular82.Tilt
end SourceTiltRows
section SourceTiltTests
namespace Bounty.Regular82.Tilt
open Real Parity
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [Fintype V] {h : ℕ}
  {w : ℕ → ℝ} {G : SimpleGraph V} {B : Finset (I → ℕ)}
  {μ base : I → V → ℝ} {C a d : ℝ}
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_change (_hb : Law base) (hf : Feasible base μ d)
    {T : Test I V h} (ht : small B base T a) : small B μ T (exp d ^ h * a) := by
  intro n hn j
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht n hn j) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  split
  · have hp := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => hf.nonneg (j i).1 (Y i)) (fun i _ => hf.dom (j i).1 (Y i))
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] using hp
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_one (hw : ∀ j, 0 ≤ w j) (hm : Marked w G B 1 C)
    (hμ : Law μ) (i : I) (x : V) :
    em w G B μ (seen i x) ≤ C * μ i x * Z w μ G := by
  let T : Test I V 1 := fun _ j Y => (j 0).1 = i ∧ Y 0 = x
  have hs : small B μ T (μ i x) := by
    intro n hn j
    rw [← (Equiv.funUnique (Fin 1) V).symm.sum_comp]
    by_cases hi : (j 0).1 = i
    · simp [T, hi, Equiv.funUnique, Equiv.piUnique]
    · simp [T, hi, hμ.nonneg]
  refine (em_mono hw hμ (F := stop T) ?_).trans (hm μ hμ T _ (hμ.nonneg i x) hs)
  rintro n hn X ⟨j,hj,hx⟩
  exact ⟨⟨fun _ => j, fun _ _ _ => Subsingleton.elim _ _⟩, hj, hx⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem collision (hw : ∀ j, 0 ≤ w j) (hm : Marked w G B 2 C)
    (hμ : Law μ) (ha : 0 ≤ a) (hmax : ∀ i x, μ i x ≤ a) :
    em w G B μ (fun _ X => ¬ Function.Injective X) ≤ C * a * Z w μ G := by
  let T : Test I V 2 := fun _ _ Y => Y 0 = Y 1
  have hs : small B μ T a := by
    intro n hn j
    rw [← (finTwoArrowEquiv V).symm.sum_comp, Fintype.sum_prod_type]
    calc
      _ = ∑ x, μ (j 0).1 x * μ (j 1).1 x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        change (∑ y, if x = y then ∏ i, μ (j i).1 (![x,y] i) else 0) = _
        simp [Fin.prod_univ_two]
      _ ≤ ∑ x, μ (j 0).1 x * a :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmax _ x) (hμ.nonneg _ _)
      _ = a := by rw [← Finset.sum_mul, hμ.total, one_mul]
  refine (em_mono hw hμ (F := stop T) ?_).trans (hm μ hμ T _ ha hs)
  intro n hn X hX
  unfold Function.Injective at hX
  push Not at hX
  obtain ⟨i,j,hij,hne⟩ := hX
  have he : Function.Injective ![i,j] := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hne, Ne.symm hne]
  exact ⟨⟨![i,j], he⟩, hij⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def localFail (H : Finset ℕ) (T : ∀ h, Test I V h) : Event I V :=
  fun n X => ∃ h ∈ H, stop (T h) n X
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_bound (hw : ∀ j, 0 ≤ w j) (hb : Law base) (hf : Feasible base μ d)
    (H : Finset ℕ) (T : ∀ h, Test I V h) (cost : ℕ → ℝ)
    (hm : ∀ h ∈ H, Marked w G B h (cost h)) (ha : 0 ≤ a)
    (hs : ∀ h ∈ H, small B base (T h) a) :
    em w G B μ (localFail H T) ≤ (∑ h ∈ H, cost h * (exp d ^ h * a)) * Z w μ G := by
  let E (h : H) := stop (T h)
  refine le_trans (em_mono hw hf.toLaw (F := fun n X => ∃ h : H, E h n X) ?_) ?_
  · rintro n hn X ⟨h,hh,hX⟩
    exact ⟨⟨h, hh⟩, hX⟩
  refine (em_exists hw hf.toLaw E).trans ?_
  rw [Finset.sum_mul, ← Finset.sum_attach H, Finset.univ_eq_attach]
  exact Finset.sum_le_sum fun h _ => hm h h.property μ hf.toLaw _ _ (by positivity)
    (small_change hb hf (hs h h.property))
end
end Bounty.Regular82.Tilt
end SourceTiltTests
section SourceSeriesScale
namespace Bounty.Regular82.Series
open Real Filter
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def markCost (M α : ℝ) (m h : ℕ) : ℝ :=
  2 * 9^m * (2 * m * (M+1) * exp (2*α))^h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Room (K M α δ W : ℝ) (m : ℕ) : Prop where
  Wlarge : 1000 ≤ W
  mpos : 1 ≤ (m : ℝ)
  mle : (m : ℝ) ≤ W
  δpos : 0 < δ
  δle : δ ≤ 1
  δstrong : 10^6 ≤ δ^2 * W
  αlarge : 10^6 ≤ α
  αle : α ≤ W
  MK : M * m = K
  Mle : M ≤ δ*K/4
  Kle : K ≤ exp W
  big : 10000 * W^3 ≤ K
namespace Room
variable {K M α δ W : ℝ} {m : ℕ} (H : Room K M α δ W m)
include H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Wpos : 0 < W := by linarith [H.Wlarge]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Klarge : 5 ≤ K := by
  have h : 1 ≤ W := by linarith [H.Wlarge]
  linarith [H.big, one_le_pow₀ h (n := 3)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Kpos : 0 < K := by linarith [H.Klarge]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem αpos : 0 < α := by linarith [H.αlarge]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Mscale : 2048 * α * (m : ℝ) ≤ M := by
  apply le_of_mul_le_mul_right _ (by linarith [H.mpos] : 0 < (m : ℝ))
  rw [H.MK]
  have h := H.αpos
  have hw := H.Wpos
  calc
    _ ≤ 2048 * W * W * W := by gcongr <;> first | exact H.mle | exact H.αle
    _ ≤ 10000 * W^3 := by nlinarith only [pow_pos H.Wpos 3]
    _ ≤ K := H.big
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale : 4 * α ≤ M := by
  linarith [H.Mscale, le_mul_of_one_le_right H.αpos.le H.mpos, H.αpos]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Mlarge : 4 ≤ M := by linarith [H.scale, H.αlarge]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Mpos : 0 < M := by linarith [H.Mlarge]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ratio : exp (2*α/M) ≤ 2 := by
  have h : 2*α/M ≤ 1/2 := (div_le_iff₀ H.Mpos).mpr (by linarith [H.scale])
  exact (exp_le_exp.mpr h).trans ((exp_bound_div_one_sub_of_interval
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).trans (by norm_num))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem near : 3/4 ≤ exp (-α * m / M) := by
  have h : (- (1/4) : ℝ) ≤ -α * m / M := (le_div_iff₀ H.Mpos).mpr
    (by linarith [H.Mscale, H.Mpos])
  linarith [Real.add_one_le_exp (-α * m / M)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nine : (9 : ℝ)^m ≤ exp (9*W) := by
  calc
    _ ≤ exp 9 ^ m := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp 9]) _
    _ ≤ _ := by rw [← exp_nat_mul, exp_le_exp]; linarith [H.mle]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small : exp (-(M / (128*α))) * 9^m ≤ 1/2 := by
  have h : 16 * (m : ℝ) ≤ M / (128 * α) :=
    (le_div_iff₀ (mul_pos (by norm_num) H.αpos)).mpr (by linarith [H.Mscale])
  calc
    _ ≤ exp (-(M / (128*α))) * exp 9 ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp 9]) _) (exp_pos _).le
    _ ≤ exp (-1) := by
      rw [← exp_nat_mul, ← exp_add, exp_le_exp]
      linarith [H.mpos]
    _ ≤ _ := by
      rw [exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean : exp (-3*K) ≤ 1/100 := by
  have h : 100 ≤ K := by
    linarith [H.big, one_le_pow₀ (by linarith [H.Wlarge] : 1 ≤ W) (n := 3)]
  rw [neg_mul, exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (3*K)])
end Room
end
end Bounty.Regular82.Series
end SourceSeriesScale
section SourceSeriesBounds
namespace Bounty.Regular82.Series
open Real
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rowRemainder (m : ℕ) (d R δ K : ℝ) : ℝ :=
  m * (exp d * (exp (-R)^2 * exp d)) / (δ/10)^2 +
    4 * exp (-(δ^2 * K * (1 / 32 - 1 / 80000)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Bounds (K M α δ W : ℝ) (m : ℕ) (R J c e : ℝ) : Prop extends Room K M α δ W m where
  collision : ∀ {d : ℝ}, d ≤ 2 / (δ/10000) →
    markCost M α m 2 * (exp d * exp (-(c*K))) ≤ 1/8
  tests : ∀ {d : ℝ}, d ≤ 2 / (δ/10000) →
    (∑ h ∈ Finset.Icc 1 ⌊K/J⌋₊, markCost M α m h * (exp d ^ h * exp (-(e*K)))) ≤ 1/8
  degree : ∀ {d : ℝ}, d ≤ 2 / (δ/10000) →
    (m * (markCost M α m 1 * exp (δ/8))) * rowRemainder m d R δ K +
      rowRemainder m d R δ K / δ ≤ 1/8
namespace Bounds
variable {K M α δ W R J c e : ℝ} {m : ℕ} (H : Bounds K M α δ W m R J c e)
include H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Klarge : 5 ≤ K := H.toRoom.Klarge
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Mlarge : 4 ≤ M := H.toRoom.Mlarge
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean : exp (-3*K) ≤ 1/100 := H.toRoom.clean
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale : 4 * α ≤ M := H.toRoom.scale
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem near : 3/4 ≤ exp (-α * m / M) := H.toRoom.near
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ratio : exp (2*α/M) ≤ 2 := H.toRoom.ratio
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small : exp (-(M / (128*α))) * 9^m ≤ 1/2 := H.toRoom.small
end Bounds
end
end Bounty.Regular82.Series
end SourceSeriesBounds
section SourceTiltSample
namespace Bounty.Regular82.Tilt
open Real Parity Series
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [Fintype V]
  {G : SimpleGraph V} {μ base : I → V → ℝ} {p : V → ℝ}
  {K M α δ W R J c e d : ℝ} {T : ∀ h, Test I V h} {F : Event I V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def usable (G : SimpleGraph V) (p : V → ℝ) (K δ J : ℝ)
    (T : ∀ h, Test I V h) (F : Event I V) : Event I V := fun n X =>
  ok G X ∧ Function.Injective X ∧
  (∀ j, |(deg G X j : ℝ) - (Fintype.card (Pos n) : ℝ) / 2| ≤ δ * K) ∧
  (∑ x, if misses G x δ K n X then p x else 0) ≤ δ ∧
  (∀ h ∈ Finset.Icc 1 ⌊K / J⌋₊, ∀ j : Fin h ↪ Pos n, ¬ T h n j (X ∘ j)) ∧
  ¬ F n X
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Sampled (base : I → V → ℝ) (G : SimpleGraph V) (p : V → ℝ) (K M δ J : ℝ)
    (T : ∀ h, Test I V h) (F : Event I V) : Prop :=
  ∃ (μ : I → V → ℝ) (n : I → ℕ), Feasible base μ (2 / (δ / 10000)) ∧
    distance M n ≤ δ * K ∧ exp (-2*K) ≤ prob μ n (usable G p K δ J T F n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Sampled.witness (hb : Law base) (s : Sampled base G p K M δ J T F) :
    ∃ (μ : I → V → ℝ) (n : I → ℕ) (X : Pos n → V), Feasible base μ (2 / (δ / 10000)) ∧
      distance M n ≤ δ * K ∧ (∀ j, 0 < base j.1 (X j)) ∧ usable G p K δ J T F n X := by
  obtain ⟨μ,n,hμ,hn,hprob⟩ := s
  unfold prob at hprob
  have hg : ∃ X : Pos n → V, 0 < (if usable G p K δ J T F n X then
      ∏ j, μ j.1 (X j) else 0) := by
    by_contra hh
    have hz (X : Pos n → V) : (if usable G p K δ J T F n X then ∏ j, μ j.1 (X j) else 0) ≤ 0 := le_of_not_gt (fun h => hh ⟨X,h⟩)
    exact (not_le.mpr (lt_of_lt_of_le (exp_pos _) hprob))
      (Finset.sum_nonpos (fun X _ => hz X))
  obtain ⟨X, hx⟩ := hg
  split at hx
  · next hu =>
      refine ⟨μ,n,X,hμ,hn,?_,hu⟩
      intro j
      by_contra! h
      have hz : base j.1 (X j) = 0 := le_antisymm h (hb.nonneg _ _)
      have hj := hμ.dom j.1 (X j)
      rw [hz, mul_zero] at hj
      exact hx.ne' (Finset.prod_eq_zero (Finset.mem_univ j)
        (le_antisymm hj (hμ.nonneg _ _)))
  · exact (lt_irrefl _ hx).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rejected (G : SimpleGraph V) (p : V → ℝ) (K δ J : ℝ)
    (T : ∀ h, Test I V h) : Event I V := fun n X =>
  (internal G δ K n X ∨ outsideEvent G p δ K n X) ∨
  (¬ Function.Injective X ∨ localFail (Finset.Icc 1 ⌊K / J⌋₊) T n X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem usable_iff {n : I → ℕ} {X : Pos n → V} :
    usable G p K δ J T F n X ↔
      ok G X ∧ ¬ (rejected G p K δ J T n X ∨ F n X) := by
  simp only [usable, rejected, internal, outsideEvent, localFail, stop, misses, deg_eq,
    not_or, not_exists, not_and, not_not, not_lt]
  tauto
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree_cost (b : Bounds K M α δ W (Fintype.card I) R J c e)
    (hb : Law base) (ho : Optimizer base μ (fun ν => Z (w M α) ν G) K (δ/10000) d)
    (hn : ∀ x, 0 ≤ p x) (hp : ∑ x, p x ≤ 1)
    (hop : ∀ i j, i ≠ j → Op G (base i) (base j) (exp (-R)))
    (hext : ∀ j, Op G p (base j) (exp (-R)))
    (hm : Marked (w M α) G (window (I := I) K M δ) 1 (markCost M α (Fintype.card I) 1)) :
    em (w M α) G (window (I := I) K M δ) μ
      (fun n X => internal G δ K n X ∨ outsideEvent G p δ K n X) ≤
      1/8 * Z (w M α) μ G := by
  have hw (j : ℕ) := (w_pos M α j).le
  have hs : Summable (coeff (I := I) (w M α)) :=
    summable_total _ (summable_w_mul_pow b.toRoom.Mpos b.toRoom.αpos _)
  have hc (n : I → ℕ) (h : n ∈ window (I := I) K M δ) :
      (Fintype.card (Pos n) : ℝ) ≤ 2 * K := count_le b.toRoom.Kpos b.δle b.MK h
  have hz : 0 ≤ Z (w M α) μ G := (by norm_num : (0 : ℝ) ≤ 1/6).trans ho.lower
  have hcost : 0 ≤ markCost M α (Fintype.card I) 1 := by
    have := b.toRoom.Mpos
    unfold markCost
    positivity
  have h₁ := internal_bound hw hb ho b.δpos b.δle hc
    (fun _ h => single_count b.toRoom.Kpos b.δpos b.Mle h)
    hop hcost (fun _ h => marked_one hw hm h)
  have h₂ := outsideEvent_bound hw hb ho b.δpos b.δle hc hs hn hp hext
  refine (em_or hw ho.toLaw).trans ((add_le_add h₁ h₂).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (b.degree ho.log_le) hz)
  change (Fintype.card I : ℝ) * (markCost M α (Fintype.card I) 1 * exp (δ / 8) *
    rowRemainder (Fintype.card I) d R δ K * Z (w M α) μ G) +
    rowRemainder (Fintype.card I) d R δ K * Z (w M α) μ G / δ ≤ _
  exact le_of_eq (by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tests_cost (b : Bounds K M α δ W (Fintype.card I) R J c e)
    (hb : Law base) (ho : Optimizer base μ (fun ν => Z (w M α) ν G) K (δ/10000) d)
    (ha : ∀ i x, base i x ≤ exp (-(c*K)))
    (ht : ∀ h ∈ Finset.Icc 1 ⌊K/J⌋₊, small (window (I := I) K M δ) base (T h) (exp (-(e*K))))
    (hm : ∀ h, Marked (w M α) G (window (I := I) K M δ) h (markCost M α (Fintype.card I) h)) :
    em (w M α) G (window (I := I) K M δ) μ
      (fun n X => ¬ Function.Injective X ∨ localFail (Finset.Icc 1 ⌊K / J⌋₊) T n X) ≤
      (1/8 + 1/8) * Z (w M α) μ G := by
  have hw (j : ℕ) := (w_pos M α j).le
  have hz : 0 ≤ Z (w M α) μ G := (by norm_num : (0 : ℝ) ≤ 1/6).trans ho.lower
  have h₁ := collision hw (hm 2) ho.toLaw (mul_nonneg (exp_pos d).le (exp_pos (-(c*K))).le)
    (fun i x => (ho.dom i x).trans (mul_le_mul_of_nonneg_left (ha i x) (exp_pos d).le))
  have h₂ := local_bound hw hb ho.toFeasible (Finset.Icc 1 ⌊K / J⌋₊) T (markCost M α (Fintype.card I))
    (fun h _ => hm h) (exp_pos (-(e*K))).le ht
  rw [add_mul]
  exact (em_or hw ho.toLaw).trans (add_le_add
    (h₁.trans (mul_le_mul_of_nonneg_right (b.collision ho.log_le) hz))
    (h₂.trans (mul_le_mul_of_nonneg_right (b.tests ho.log_le) hz)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sample (b : Bounds K M α δ W (Fintype.card I) R J c e) (hα : α = 10^6 / δ^2)
    (hb : Law base) (ha : ∀ i x, base i x ≤ exp (-(c*K)))
    (hn : ∀ x, 0 ≤ p x) (hp : ∑ x, p x ≤ 1)
    (hop : ∀ i j, i ≠ j → Op G (base i) (base j) (exp (-R)))
    (hext : ∀ j, Op G p (base j) (exp (-R)))
    (ht : ∀ h ∈ Finset.Icc 1 ⌊K/J⌋₊, small (window (I := I) K M δ) base (T h) (exp (-(e*K))))
    (hF : ∀ ν, Feasible base ν (2 / (δ / 10000)) →
      ∀ n, distance M n ≤ δ * K → prob ν n (F n) ≤ exp (-4*K))
    (hl : 1/3 ≤ Z (w M α) base G)
    (hm : ∀ h, Marked (w M α) G (window (I := I) K M δ) h (markCost M α (Fintype.card I) h)) :
    Sampled base G p K M δ J T F := by
  have hw (j : ℕ) := (w_pos M α j).le
  have hs : Summable (coeff (I := I) (w M α)) :=
    summable_total _ (summable_w_mul_pow b.toRoom.Mpos b.toRoom.αpos _)
  have hM : 100 ≤ M := by linarith [b.scale, b.αlarge]
  have hK : 100 ≤ K := by nlinarith [b.MK, b.mpos]
  have htot := total_le (I := I) hM (show 10 ≤ α by linarith [b.αlarge]) b.MK
  have hout := tail_weight (I := I) hM b.toRoom.Kpos b.δpos hα (by linarith [b.αlarge]) b.MK
  obtain ⟨μ,d,ho⟩ := exists_optimizer (Z := fun ν => Z (w M α) ν G)
    hb b.Klarge (div_pos b.δpos (show (0:ℝ) < 10000 by norm_num)) hl
    (fun _ h => (Z_upper hw h hs).trans htot)
  have hf : Feasible base μ (2 / (δ / 10000)) := by
    refine ⟨ho.toLaw, ho.log_nonneg.trans ho.log_le, ?_⟩
    exact fun i x => (ho.dom i x).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ho.log_le) (hb.nonneg i x))
  have hd : ∀ n : I → ℕ, n ∈ window (I := I) K M δ → distance M n ≤ δ * K := by
    intro n h
    linarith [mem_window.mp h, mul_pos b.δpos b.toRoom.Kpos]
  have hbad : em (w M α) G (window (I := I) K M δ) μ (rejected G p K δ J T) ≤
      3/8 * Z (w M α) μ G := by
    refine (em_or hw ho.toLaw).trans ((add_le_add
      (degree_cost b hb ho hn hp hop hext (hm 1)) (tests_cost b hb ho ha ht hm)).trans ?_)
    exact le_of_eq (by ring)
  obtain ⟨n,hmem,hprob⟩ := extract (F := F) hw ho.toLaw hs htot hout hK b.clean ho.lower hbad
    (fun n h => hF μ hf n (hd n h))
  refine ⟨μ,n,hf,hd n hmem,?_⟩
  have hu : usable G p K δ J T F n =
      fun X => ok G X ∧ ¬ (rejected G p K δ J T n X ∨ F n X) :=
    funext fun _ => propext usable_iff
  rw [hu]
  exact hprob
end
end Bounty.Regular82.Tilt
end SourceTiltSample
