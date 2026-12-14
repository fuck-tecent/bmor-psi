import Conjectures.Goldbach.Ogp12SmallPrimes.RayClasses
import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIMajorArc

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Complex Filter Topology Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardIdealAnalytic
open scoped Classical nonZeroDivisors
noncomputable section

private def formRay (p : ℕ) (v : ℂ) (k : ℕ) : ℂ :=
  (Real.sqrt ((p : ℝ) * k) : ℂ) * v

private lemma formRay_norm {p : ℕ} {v : ℂ} (hv : ‖v‖ = 1) (k : ℕ) :
    ‖formRay p v (k + 1) - formRay p v k‖ =
      Real.sqrt ((p : ℝ) * (k + 1 : ℕ)) - Real.sqrt ((p : ℝ) * k) := by
  have hm : Real.sqrt ((p : ℝ) * k) ≤ Real.sqrt ((p : ℝ) * (k + 1 : ℕ)) := by
    apply Real.sqrt_le_sqrt
    gcongr
    exact Nat.le_succ k
  rw [formRay, formRay, ← sub_mul, norm_mul, hv, mul_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm)]

private def formUnitDir (D : ℕ) [NeZero D] :
    𝓞 (ImagQuad D) → ℂ :=
  fun w => emb w (imagQuadPlace D) / (‖emb w (imagQuadPlace D)‖ : ℂ)

private lemma formUnitDir_norm (D : ℕ) [NeZero D] :
    ∀ {w : 𝓞 (ImagQuad D)}, w ≠ 0 → ‖formUnitDir D w‖ = 1 := by
  intro w hw
  have hne : emb w (imagQuadPlace D) ≠ 0 := emb_ne_zero hw (imagQuadPlace D)
  rw [formUnitDir, norm_div, Complex.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hne)]

private lemma formUnitDir_zpow (D : ℕ) [NeZero D] :
    ∀ (w : 𝓞 (ImagQuad D)) (m : ℤ),
      formUnitDir D w ^ m = imagQuadMode D m (emb w) := by
  intro w m
  rfl

private lemma formRay_distance (D : ℕ) [NeZero D] {J : Ideal (𝓞 (ImagQuad D))} (_hJ : J ≠ 0) :
    ∀ {w : 𝓞 (ImagQuad D)}, w ≠ 0 → w ∈ J → ∀ v : ℂ,
      ‖emb w (imagQuadPlace D) - formRay J.absNorm v (nrm w / J.absNorm)‖ =
        Real.sqrt ((J.absNorm : ℝ) * (nrm w / J.absNorm : ℕ)) * ‖formUnitDir D w - v‖ := by
  intro w hw hwJ v
  have hne : emb w (imagQuadPlace D) ≠ 0 := emb_ne_zero hw (imagQuadPlace D)
  have hnorm_pos : 0 < ‖emb w (imagQuadPlace D)‖ := norm_pos_iff.mpr hne
  have hJdvd : J.absNorm ∣ nrm w := by
    rw [← absNorm_spanI]
    exact Ideal.absNorm.map_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hwJ))
  have hnorm_eq : ‖emb w (imagQuadPlace D)‖ =
      Real.sqrt ((J.absNorm : ℝ) * (nrm w / J.absNorm : ℕ)) := by
    have hsq := imagQuad_norm_emb_sq D w
    have hmul : J.absNorm * (nrm w / J.absNorm) = nrm w := Nat.mul_div_cancel' hJdvd
    rw [← Nat.cast_mul, hmul, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hne_c : (‖emb w (imagQuadPlace D)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  rw [formRay, ← hnorm_eq, formUnitDir,
    show emb w (imagQuadPlace D) - (‖emb w (imagQuadPlace D)‖ : ℂ) * v =
      (‖emb w (imagQuadPlace D)‖ : ℂ) * (emb w (imagQuadPlace D) / (‖emb w (imagQuadPlace D)‖ : ℂ) - v) by
      rw [mul_sub, mul_div_cancel₀ _ hne_c],
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

private lemma radial_abel_ideal (D : ℕ) [NeZero D] (J : Ideal (𝓞 (ImagQuad D))) (hJ : J ≠ 0) :
    ∀ (a : 𝓞 (ImagQuad D) → ℂ) (F : ℕ → ℂ) (Y : ℕ),
      ∑ w ∈ idealElemBall D J Y, a w * F (nrm w / J.absNorm) =
        (∑ w ∈ idealElemBall D J Y, a w) * F Y -
        ∑ k ∈ range Y, (∑ w ∈ idealElemBall D J k, a w) * (F (k + 1) - F k) := by
  intro a F Y
  have hJp : 0 < J.absNorm := CMGold.absNorm_pos hJ
  have hsub (k : ℕ) (hk : k ∈ range Y) :
      idealElemBall D J k = (idealElemBall D J Y).filter (fun w => nrm w / J.absNorm ≤ k) := by
    ext w
    simp only [mem_filter, mem_idealElemBall D]
    constructor
    · rintro ⟨hw0, hwJ, hwn⟩
      have hdiv : nrm w / J.absNorm ≤ k := (Nat.div_le_iff_le_mul_add_pred hJp).mpr (by omega)
      exact ⟨⟨hw0, hwJ, hwn.trans (Nat.mul_le_mul_left _ (mem_range.mp hk).le)⟩, hdiv⟩
    · rintro ⟨⟨hw0, hwJ, _⟩, hdiv⟩
      have hJdvd : J.absNorm ∣ nrm w := by
        rw [← absNorm_spanI]
        exact Ideal.absNorm.map_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hwJ))
      have hwn : nrm w ≤ J.absNorm * k := by
        rw [← Nat.mul_div_cancel' hJdvd]; exact Nat.mul_le_mul_left _ hdiv
      exact ⟨hw0, hwJ, hwn⟩
  have he : (∑ k ∈ range Y, (∑ w ∈ idealElemBall D J k, a w) * (F (k + 1) - F k)) =
      ∑ k ∈ range Y, ∑ w ∈ idealElemBall D J Y,
        if nrm w / J.absNorm ≤ k then a w * (F (k + 1) - F k) else 0 := by
    refine sum_congr rfl fun k hk => ?_
    rw [hsub k hk, sum_mul, sum_filter]
  rw [he, sum_comm, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun w hw => ?_
  have hwb := (mem_idealElemBall D).mp hw
  have hJdvd : J.absNorm ∣ nrm w := by
    rw [← absNorm_spanI]
    exact Ideal.absNorm.map_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hwb.2.1))
  have hy : nrm w / J.absNorm ≤ Y := by
    have := hwb.2.2
    rw [← Nat.mul_div_cancel' hJdvd] at this
    exact Nat.le_of_mul_le_mul_left this hJp
  rw [← sum_filter, show (range Y).filter (fun k => nrm w / J.absNorm ≤ k) =
      Ico (nrm w / J.absNorm) Y by ext k; simp [and_comm],
    ← mul_sum, sum_Ico_eq_sub _ hy, sum_range_sub, sum_range_sub]
  ring

private lemma radial_bound_ideal (D : ℕ) [NeZero D] (J : Ideal (𝓞 (ImagQuad D))) (hJ : J ≠ 0) :
    ∀ {L B : ℝ} (_hb : 0 ≤ B) {F : ℂ → ℂ} (_hf : PolarTest F L)
      {v : ℂ} (_hv : ‖v‖ = 1) {a : 𝓞 (ImagQuad D) → ℂ} {Y : ℕ}
      (_h : ∀ k ≤ Y, ‖∑ w ∈ idealElemBall D J k, a w‖ ≤ B),
      ‖∑ w ∈ idealElemBall D J Y, a w * F (formRay J.absNorm v (nrm w / J.absNorm))‖ ≤
        B * (1 + L * Real.sqrt ((J.absNorm : ℝ) * Y)) := by
  intro L B hb F hf v hv a Y h
  rw [radial_abel_ideal D J hJ a (fun k => F (formRay J.absNorm v k))]
  refine (norm_sub_le _ _).trans ?_
  rw [mul_add, mul_one, norm_mul]
  refine add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (hf.1 _)).trans (h _ le_rfl)) ?_
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ range Y, B * (L * (Real.sqrt ((J.absNorm : ℝ) * (k + 1 : ℕ)) -
          Real.sqrt ((J.absNorm : ℝ) * k))) := by
      refine sum_le_sum fun k hk => ?_
      rw [norm_mul, ← formRay_norm hv]
      exact mul_le_mul (h k (mem_range.mp hk).le) (hf.2 _ _) (norm_nonneg _) hb
    _ = B * (L * Real.sqrt ((J.absNorm : ℝ) * Y)) := by
      rw [← mul_sum, ← mul_sum, sum_range_sub (fun k : ℕ => Real.sqrt ((J.absNorm : ℝ) * k))]
      simp

private def polarKernel (D : ℕ) [NeZero D] (n j : ℕ) :
    𝓞 (ImagQuad D) → ℂ :=
  fun w => ((LocalPolar.K n (formUnitDir D w) j / LocalPolar.mass n : ℝ) : ℂ)

private lemma polar_error_point (D : ℕ) [NeZero D] {J : Ideal (𝓞 (ImagQuad D))} (hJ : J ≠ 0) :
    ∀ {n : ℕ} (_hn : 0 < n) {L : ℝ} (_hL : 0 ≤ L) {F : ℂ → ℂ} (_hf : PolarTest F L)
      {w : 𝓞 (ImagQuad D)} (_hw : w ≠ 0) (_hwJ : w ∈ J),
      ‖F (emb w (imagQuadPlace D)) -
        ∑ j ∈ range (LocalPolar.dim n), polarKernel D n j w *
          F (formRay J.absNorm (LocalPolar.node n j) (nrm w / J.absNorm))‖ ≤
        3 * L * Real.sqrt ((J.absNorm : ℝ) * (nrm w / J.absNorm : ℕ)) / n := by
  intro n hn L hL F hf w hw hwJ
  have hu := formUnitDir_norm D hw
  have hm := LocalPolar.mass_pos hn
  have hs : ∑ j ∈ range (LocalPolar.dim n), polarKernel D n j w = 1 := by
    unfold polarKernel
    rw [← Complex.ofReal_sum, ← sum_div, LocalPolar.K_mass n hu, div_self hm.ne', Complex.ofReal_one]
  calc
    _ = ‖∑ j ∈ range (LocalPolar.dim n), polarKernel D n j w *
          (F (emb w (imagQuadPlace D)) -
            F (formRay J.absNorm (LocalPolar.node n j) (nrm w / J.absNorm)))‖ := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul]
    _ ≤ ∑ j ∈ range (LocalPolar.dim n),
          L * Real.sqrt ((J.absNorm : ℝ) * (nrm w / J.absNorm : ℕ)) / LocalPolar.mass n *
          (LocalPolar.K n (formUnitDir D w) j * ‖formUnitDir D w - LocalPolar.node n j‖) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      have hk := LocalPolar.K_nn n (formUnitDir D w) j
      rw [norm_mul, polarKernel, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hk hm.le)]
      refine (mul_le_mul_of_nonneg_left (hf.2 _ _)
        (by positivity : 0 ≤ LocalPolar.K n (formUnitDir D w) j / LocalPolar.mass n)).trans_eq ?_
      rw [formRay_distance D hJ hw hwJ]
      ring
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (LocalPolar.K_error hn hu)
        (by positivity : 0 ≤ L * Real.sqrt ((J.absNorm : ℝ) * (nrm w / J.absNorm : ℕ)) /
          LocalPolar.mass n)).trans_eq ?_
      field_simp

private lemma polar_kernel_bound (D : ℕ) [NeZero D] (J : Ideal (𝓞 (ImagQuad D))) :
    ∀ {n j : ℕ} (_hn : 0 < n) (_hj : j ∈ range (LocalPolar.dim n)) {Y : ℕ}
      {a : 𝓞 (ImagQuad D) → ℂ} {B : ℝ} (_hb : 0 ≤ B)
      (_h : ∀ m ∈ LocalPolar.modes n, ‖LocalPolar.trans (idealElemBall D J Y) a (formUnitDir D) m‖ ≤ B),
      ‖∑ w ∈ idealElemBall D J Y, a w * polarKernel D n j w‖ ≤ 9 * n * B := by
  intro n j hn hj Y a B hb h
  have hm := LocalPolar.mass_pos hn
  have hd : 1 ≤ (LocalPolar.dim n : ℝ) := Nat.one_le_cast.mpr (LocalPolar.dim_pos n)
  have hn' : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have henergy := LocalPolar.K_energy n (idealElemBall D J Y) a (formUnitDir D)
    fun w hw => formUnitDir_norm D ((mem_idealElemBall D).mp hw).1
  simp only [polarKernel, Complex.ofReal_div, ← mul_div_assoc, ← sum_div, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
  rw [div_le_iff₀ hm]
  apply le_of_sq_le_sq _ (by positivity)
  have hmc : ((LocalPolar.modes n).card : ℝ) ≤ 9 * n := by
    have : (LocalPolar.modes n).card ≤ 9 * n := by rw [LocalPolar.modes, Int.card_Icc]; omega
    exact_mod_cast this
  refine (single_le_sum
    (f := fun i => ‖∑ w ∈ idealElemBall D J Y, a w * (LocalPolar.K n (formUnitDir D w) i : ℂ)‖ ^ 2)
    (fun _ _ => sq_nonneg _) hj).trans (henergy.trans ?_)
  calc
    _ ≤ (LocalPolar.dim n : ℝ) * LocalPolar.E n ^ 2 * (9 * n * B ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (sum_le_card_nsmul _ _ (B ^ 2) fun m hm =>
        pow_le_pow_left₀ (norm_nonneg _) (h m hm) 2).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hmc (sq_nonneg _)
    _ = (LocalPolar.dim n : ℝ) * (9 * n) * (LocalPolar.E n ^ 2 * B ^ 2) := by ring
    _ ≤ ((LocalPolar.dim n : ℝ) * (9 * n)) ^ 2 * (LocalPolar.E n ^ 2 * B ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have : 1 ≤ (LocalPolar.dim n : ℝ) * (9 * n) := one_le_mul_of_one_le_of_one_le hd (by linarith)
      nlinarith
    _ = _ := by unfold LocalPolar.mass; ring

private lemma polar_bound_ideal (D : ℕ) [NeZero D] (J : Ideal (𝓞 (ImagQuad D))) (hJ : J ≠ 0) :
    ∀ {Ccard : ℝ} (_hcard : ∀ Y : ℕ, ((idealElemBall D J Y).card : ℝ) ≤ Ccard * Y)
      {n Y : ℕ} (_hn : 0 < n) {L B : ℝ} (_hL : 0 ≤ L) (_hb : 0 ≤ B)
      {F : ℂ → ℂ} (_hf : PolarTest F L) {a : 𝓞 (ImagQuad D) → ℂ} (_ha : ∀ w, ‖a w‖ ≤ 1)
      (_h : ∀ k ≤ Y, ∀ m ∈ LocalPolar.modes n,
        ‖LocalPolar.trans (idealElemBall D J k) a (formUnitDir D) m‖ ≤ B),
      ‖∑ w ∈ idealElemBall D J Y, a w * F (emb w (imagQuadPlace D))‖ ≤
        3 * Ccard * Y * (L * Real.sqrt ((J.absNorm : ℝ) * Y)) / n +
        45 * (n : ℝ) ^ 2 * B * (1 + L * Real.sqrt ((J.absNorm : ℝ) * Y)) := by
  intro Ccard hcard n Y hn L B hL hb F hf a ha h
  let term (j : ℕ) (w : 𝓞 (ImagQuad D)) :=
    a w * polarKernel D n j w * F (formRay J.absNorm (LocalPolar.node n j) (nrm w / J.absNorm))
  let approx := ∑ w ∈ idealElemBall D J Y, ∑ j ∈ range (LocalPolar.dim n), term j w
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  refine (norm_le_norm_sub_add _ approx).trans (add_le_add ?_ ?_)
  · unfold approx
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _w ∈ idealElemBall D J Y,
            3 * L * Real.sqrt ((J.absNorm : ℝ) * Y) / n := by
        refine sum_le_sum fun w hw => ?_
        obtain ⟨hw0, hwJ, hwn⟩ := (mem_idealElemBall D).mp hw
        unfold term
        simp_rw [mul_assoc, ← mul_sum, ← mul_sub, norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (ha w)).trans
          ((polar_error_point D hJ hn hL hf hw0 hwJ).trans ?_)
        have hJdvd : J.absNorm ∣ nrm w := by
          rw [← absNorm_spanI]
          exact Ideal.absNorm.map_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hwJ))
        have hdiv_le : nrm w / J.absNorm ≤ Y := by
          rw [← Nat.mul_div_cancel' hJdvd] at hwn
          exact Nat.le_of_mul_le_mul_left hwn (CMGold.absNorm_pos hJ)
        rw [← mul_assoc 3 L]
        gcongr
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (hcard Y)
          (by positivity : 0 ≤ 3 * L * Real.sqrt ((J.absNorm : ℝ) * Y) / n)).trans_eq (by ring)
  · unfold approx
    rw [sum_comm]
    refine (norm_sum_le _ _).trans ?_
    have hd' : (LocalPolar.dim n : ℝ) ≤ 5 * n := by unfold LocalPolar.dim; push_cast; linarith
    calc
      _ ≤ ∑ _j ∈ range (LocalPolar.dim n),
            9 * n * B * (1 + L * Real.sqrt ((J.absNorm : ℝ) * Y)) := by
        refine sum_le_sum fun j hj => ?_
        exact radial_bound_ideal D J hJ (by positivity : 0 ≤ 9 * n * B) hf
          (LocalPolar.node_unit n j) (a := fun w => a w * polarKernel D n j w)
          (fun k hk => polar_kernel_bound D J hn hj hb (h k hk))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, card_range]
        exact (mul_le_mul_of_nonneg_right hd'
          (by positivity : 0 ≤ 9 * n * B * (1 + L * Real.sqrt ((J.absNorm : ℝ) * Y)))).trans_eq
          (by ring)

private theorem smooth_angular (hs : AngularSaving) (E Jexp : ℕ) :
    ∃ B : ℕ, ∀ᶠ X : ℝ in atTop,
    ∀ (D : ℕ) [NeZero D], B ≤ D → (D : ℝ) ≤ Real.log X ^ E →
    ∀ J : Ideal (𝓞 (ImagQuad D)), J ≠ 0 → (J.absNorm : ℝ) ≤ Real.log X ^ E →
      ∀ Y : ℕ, (Y : ℝ) ≤ X →
      ∀ u : ℕ, 0 < u → (u : ℝ) ≤ Real.log X ^ E →
      ∀ g : 𝓞 (ImagQuad D) → ℂ, PeriodicIdealWeight D u g →
      ∀ L : ℝ, 0 ≤ L → L * Real.sqrt ((J.absNorm : ℝ) * X) ≤ Real.log X ^ E →
      ∀ F : ℂ → ℂ, PolarTest F L →
      ‖∑ w ∈ idealElemBall D J Y,
        ((ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) * g w) *
          F (emb w (imagQuadPlace D))‖ ≤ X / Real.log X ^ Jexp := by
  let t := 3 * E + 2
  let P := E + (Jexp + t) + 1
  let H := P * 2 + E + (Jexp + t)
  obtain ⟨B, hsave⟩ := hs ((P + 1) * 9) (2 * (P + 1) + 1 + (2 * (P + 1) + H))
  refine ⟨B, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 198), hsave] with X hX1 hlbig hsave
  intro D _ hb hD J hJ hJX
  let Ccard := 36 * (D : ℝ) ^ 2 * (J.absNorm : ℝ)
  have hcard : ∀ Y : ℕ, ((idealElemBall D J Y).card : ℝ) ≤ Ccard * Y := ellipse_count D J hJ
  have hCcard : 0 ≤ Ccard := by unfold Ccard; positivity
  have hl1 : 1 ≤ Real.log X := by linarith
  have hgrow := pow_le_pow_right₀ hl1 (by unfold P; omega : E ≤ P + 1)
  have hh := periodic_angular D J hJ (P + 1) H X hX1 (by linarith) (hD.trans hgrow)
    (hJX.trans hgrow) (hsave D hb (hD.trans (pow_le_pow_right₀ hl1 (by unfold P; omega))))
  have hlC : 3 * Ccard + 90 ≤ Real.log X ^ t := by
    calc
      _ ≤ 3 * (36 * (Real.log X ^ E) ^ 2 * Real.log X ^ E) + 90 := by unfold Ccard; gcongr
      _ ≤ 198 * Real.log X ^ (3 * E) := by
        rw [mul_comm 3 E, pow_mul]
        linarith only [one_le_pow₀ (one_le_pow₀ hl1 (n := E)) (n := 3)]
      _ ≤ Real.log X ^ 2 * Real.log X ^ (3 * E) := mul_le_mul_of_nonneg_right
        (hlbig.trans (le_self_pow₀ hl1 (by decide))) (by positivity)
      _ = Real.log X ^ t := by rw [← pow_add, add_comm]
  intro Y hYX u hu huX g hg L hL hLX F hF
  have hX0 : 0 < X := zero_lt_one.trans hX1
  have hl0 : 0 < Real.log X := Real.log_pos hX1
  let n := ⌈Real.log X ^ (E + (Jexp + t))⌉₊
  have hn : Real.log X ^ (E + (Jexp + t)) ≤ n := Nat.le_ceil _
  have hpos : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hn' : (n : ℝ) ≤ Real.log X ^ P := by
    unfold P; rw [pow_succ]
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log X ^ (E + (Jexp + t)))
    unfold n
    nlinarith only [hceil, one_le_pow₀ hl1 (n := E + (Jexp + t)),
      mul_le_mul_of_nonneg_left (by linarith : 2 ≤ Real.log X)
        (by positivity : 0 ≤ Real.log X ^ (E + (Jexp + t)))]
  have hu'' : (u : ℝ) ≤ Real.log X ^ (P + 1) :=
    huX.trans (pow_le_pow_right₀ hl1 (by unfold P; omega : E ≤ P + 1))
  have ha_le (w : 𝓞 (ImagQuad D)) :
      ‖(ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) * g w‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_intCast]
    exact (mul_le_of_le_one_right (by positivity) (hg.1 w)).trans
      (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
  have hpolar := polar_bound_ideal D J hJ hcard hpos hL (by positivity : 0 ≤ X / Real.log X ^ H)
    hF ha_le (fun k hk m hm => by
      have htrans : LocalPolar.trans (idealElemBall D J k)
            (fun w => (ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) * g w)
            (formUnitDir D) m =
          ∑ w ∈ idealElemBall D J k,
            (ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) *
              imagQuadMode D m (emb w) * g w := by
        unfold LocalPolar.trans
        refine sum_congr rfl fun w _ => ?_
        rw [formUnitDir_zpow D w m]; ring
      rw [htrans]
      have hm' : |(m : ℝ)| ≤ Real.log X ^ (P + 1) := by
        have h1 : |(m : ℝ)| ≤ 4 * n := by
          obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
          exact_mod_cast abs_le.mpr ⟨hm1, hm2⟩
        rw [pow_succ]
        exact h1.trans (by rw [mul_comm]; gcongr; linarith)
      exact hh k ((Nat.cast_le.mpr hk).trans hYX) u hu hu'' m hm' g hg)
  refine hpolar.trans ?_
  have hLY : L * Real.sqrt ((J.absNorm : ℝ) * Y) ≤ Real.log X ^ E :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hYX (Nat.cast_nonneg _))) hL).trans hLX
  have h1E : 1 ≤ Real.log X ^ E := one_le_pow₀ hl1
  have h1LY : 1 + L * Real.sqrt ((J.absNorm : ℝ) * Y) ≤ 2 * Real.log X ^ E := by linarith
  calc
    3 * Ccard * Y * (L * Real.sqrt ((J.absNorm : ℝ) * Y)) / n +
        45 * (n : ℝ) ^ 2 * (X / Real.log X ^ H) * (1 + L * Real.sqrt ((J.absNorm : ℝ) * Y))
        ≤ 3 * Ccard * X * Real.log X ^ E / Real.log X ^ (E + (Jexp + t)) +
          45 * (Real.log X ^ P) ^ 2 * (X / Real.log X ^ H) * (2 * Real.log X ^ E) := by gcongr
    _ = (3 * Ccard + 90) * (X / Real.log X ^ (Jexp + t)) := by
        unfold H
        rw [pow_add _ E, pow_add _ (P * 2 + E), pow_add _ (P * 2), pow_mul]
        field_simp; ring
    _ ≤ Real.log X ^ t * (X / Real.log X ^ (Jexp + t)) := by gcongr
    _ = X / Real.log X ^ Jexp := by rw [pow_add _ Jexp t]; field_simp

theorem annulus_angular (hs : AngularSaving) (E Jexp : ℕ) :
    ∃ B : ℕ, ∀ᶠ X : ℝ in atTop,
    ∀ (D : ℕ) [NeZero D], B ≤ D → (D : ℝ) ≤ Real.log X ^ E →
    ∀ J : Ideal (𝓞 (ImagQuad D)), J ≠ 0 → (J.absNorm : ℝ) ≤ Real.log X ^ E →
      ∀ Y Z : ℕ, (Y : ℝ) ≤ X →
      ∀ u : ℕ, 0 < u → (u : ℝ) ≤ Real.log X ^ E →
      ∀ g : 𝓞 (ImagQuad D) → ℂ, PeriodicIdealWeight D u g →
      ∀ L : ℝ, 0 ≤ L → L * Real.sqrt ((J.absNorm : ℝ) * X) ≤ Real.log X ^ E →
      ∀ F : ℂ → ℂ, PolarTest F L →
      ‖∑ w ∈ (idealElemBall D J Y).filter (fun w => Z < nrm w / J.absNorm),
        ((ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) * g w) *
          F (emb w (imagQuadPlace D))‖ ≤ X / Real.log X ^ Jexp := by
  obtain ⟨B, he⟩ := smooth_angular hs E (Jexp + 1)
  refine ⟨B, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 2), he] with X hX1 hl2 hmain
  intro D _ hb hD J hJ hJX
  have he := hmain D hb hD J hJ hJX
  intro Y Z hYX u hu huX g hg L hL hLX F hF
  have hl0 : 0 < Real.log X := Real.log_pos hX1
  have hX0 : 0 < X := zero_lt_one.trans hX1
  have hJp : 0 < J.absNorm := CMGold.absNorm_pos hJ
  have hsub : idealElemBall D J (min Y Z) ⊆ idealElemBall D J Y := by
    intro w hw
    have hwb := (mem_idealElemBall D).mp hw
    exact (mem_idealElemBall D).mpr ⟨hwb.1, hwb.2.1, hwb.2.2.trans (Nat.mul_le_mul_left _ (min_le_left Y Z))⟩
  have hs : (idealElemBall D J Y).filter (fun w => Z < nrm w / J.absNorm) =
      idealElemBall D J Y \ idealElemBall D J (min Y Z) := by
    ext w
    simp only [Finset.mem_sdiff, mem_filter, mem_idealElemBall D]
    constructor
    · rintro ⟨⟨hw0, hwJ, hwn⟩, hgt⟩
      refine ⟨⟨hw0, hwJ, hwn⟩, ?_⟩
      rintro ⟨_, _, hle⟩
      have hJdvd : J.absNorm ∣ nrm w := by
        rw [← absNorm_spanI]
        exact Ideal.absNorm.map_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hwJ))
      have hle' : J.absNorm * (nrm w / J.absNorm) ≤ J.absNorm * Z := by
        rw [Nat.mul_div_cancel' hJdvd]
        exact hle.trans (Nat.mul_le_mul_left _ (min_le_right Y Z))
      exact hgt.not_ge (Nat.le_of_mul_le_mul_left hle' hJp)
    · rintro ⟨⟨hw0, hwJ, hwn⟩, hnot⟩
      refine ⟨⟨hw0, hwJ, hwn⟩, ?_⟩
      by_contra hle
      push Not at hle
      have hJdvd : J.absNorm ∣ nrm w := by
        rw [← absNorm_spanI]
        exact Ideal.absNorm.map_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hwJ))
      have hle_Z : nrm w ≤ J.absNorm * Z := by
        rw [← Nat.mul_div_cancel' hJdvd]; exact Nat.mul_le_mul_left _ hle
      have hle_min : nrm w ≤ J.absNorm * min Y Z := by
        rcases le_total Y Z with h | h
        · rwa [min_eq_left h]
        · rwa [min_eq_right h]
      exact hnot ⟨hw0, hwJ, hle_min⟩
  rw [hs, sum_sdiff_eq_sub hsub]
  refine (norm_sub_le _ _).trans ((add_le_add
    (he Y hYX u hu huX g hg L hL hLX F hF)
    (he (min Y Z) ((Nat.cast_le.mpr (min_le_left Y Z)).trans hYX) u hu huX g hg L hL hLX F hF)).trans ?_)
  rw [pow_succ]; field_simp; linarith

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
