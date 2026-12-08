import Mathlib

/-! Helper module for region INPERT of DualsmaleTrimmedOuterCentroidAndHorocycle (part A). -/

namespace DualsmaleTOC

section inp_helpers_a

open MeasureTheory


open MeasureTheory

noncomputable def inp_esymm (n : ℕ) (δ : Fin n → ℂ) (k : ℕ) : ℂ :=
  Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard k)
    (fun S => Finset.prod S (fun j => δ j))

lemma inp_prod_one_add_mul (n : ℕ) (δ : Fin n → ℂ) (w : ℂ) :
    Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) + δ j * w) =
      Finset.sum (Finset.range (n + 1)) (fun m => inp_esymm n δ m * w ^ m) := by
  rw [Finset.prod_one_add, Finset.powerset_card_disjiUnion]
  erw [Finset.sum_disjiUnion]
  rw [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  unfold inp_esymm
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hcard : S.card = m := (Finset.mem_powersetCard.mp hS).2
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]

lemma inp_orth_two_pi (d : ℤ) :
    intervalIntegral (fun θ : ℝ => Complex.exp (((d : ℂ) * Complex.I) * (θ : ℂ)))
      0 (2 * Real.pi) volume =
      if d = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp
  · have hdc : (d : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hd) Complex.I_ne_zero
    rw [integral_exp_mul_complex hdc]
    have h2pi : Complex.exp (((d : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : ((d : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
          (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    push_cast at h2pi
    simp [hd, h2pi]

lemma inp_norm_one_add_le_exp (z : ℂ) :
    ‖(1 : ℂ) + z‖ ≤ Real.exp (z.re + ‖z‖ ^ 2 / 2) := by
  have hsq : ‖(1 : ℂ) + z‖ ^ 2 = 1 + (2 * z.re + ‖z‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      zero_add]
    ring
  have hexp : 1 + (2 * z.re + ‖z‖ ^ 2) ≤ Real.exp (2 * z.re + ‖z‖ ^ 2) := by
    linarith [Real.add_one_le_exp (2 * z.re + ‖z‖ ^ 2)]
  have hsq_exp : Real.exp (2 * z.re + ‖z‖ ^ 2) = (Real.exp (z.re + ‖z‖ ^ 2 / 2)) ^ 2 := by
    rw [pow_two (Real.exp _), ← Real.exp_add]
    congr 1
    ring
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le, hsq, ← hsq_exp]
  exact hexp

lemma inp_lens (n k : ℕ) (δ : Fin n → ℂ) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hsum : Finset.sum Finset.univ (fun j : Fin n => δ j) = 0) :
    ‖inp_esymm n δ k‖ ≤
      (Real.exp 1 * Finset.sum Finset.univ (fun j : Fin n => ‖δ j‖ ^ 2) / (k : ℝ)) ^ ((k : ℝ) / 2) := by
  set σ2 : ℝ := Finset.sum Finset.univ (fun j : Fin n => ‖δ j‖ ^ 2)
  have hσ2_nonneg : 0 ≤ σ2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  by_cases hσ2_zero : σ2 = 0
  · have hδ_zero : ∀ j : Fin n, δ j = 0 := by
      have hsq : ∀ j ∈ (Finset.univ : Finset (Fin n)), ‖δ j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hσ2_zero
      intro j
      have h1 : ‖δ j‖ ^ 2 = 0 := hsq j (Finset.mem_univ j)
      have h2 : ‖δ j‖ = 0 := sq_eq_zero_iff.mp h1
      exact norm_eq_zero.mp h2
    have hprod_zero : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        Finset.prod S (fun j => δ j) = 0 := by
      intro S hS
      have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨j, hj⟩
      exact Finset.prod_eq_zero hj (hδ_zero j)
    unfold inp_esymm
    rw [Finset.sum_eq_zero hprod_zero, norm_zero]
    rw [hσ2_zero, mul_zero, zero_div, Real.zero_rpow (by positivity)]
  · have hσ2_pos : 0 < σ2 := lt_of_le_of_ne hσ2_nonneg (Ne.symm hσ2_zero)
    set r : ℝ := Real.sqrt ((k : ℝ) / σ2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = (k : ℝ) / σ2 := Real.sq_sqrt (by positivity)
    let F : ℝ → ℂ := fun θ =>
      Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) + δ j * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    let G : ℝ → ℂ := fun θ => F θ * Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)
    have hG_eq : ∀ θ : ℝ, G θ = Finset.sum (Finset.range (n + 1)) (fun m =>
        (inp_esymm n δ m * (r : ℂ) ^ m) *
          Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ))) := by
      intro θ
      dsimp only [G, F]
      rw [inp_prod_one_add_mul n δ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)), Finset.sum_mul]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      have hpow : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m =
          (r : ℂ) ^ m * Complex.exp (((m : ℕ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [mul_pow, ← Complex.exp_nat_mul]
        congr 2
        ring
      rw [hpow]
      have hexp : Complex.exp (((m : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) =
          Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc inp_esymm n δ m * ((r : ℂ) ^ m * Complex.exp (((m : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) *
            Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)
          = (inp_esymm n δ m * (r : ℂ) ^ m) *
              (Complex.exp (((m : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
                Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)) := by ring
        _ = _ := by rw [hexp]
    have hG_int : intervalIntegral G 0 (2 * Real.pi) volume =
        (2 * Real.pi : ℂ) * (r : ℂ) ^ k * inp_esymm n δ k := by
      have hfun : G = fun θ : ℝ => Finset.sum (Finset.range (n + 1)) (fun m =>
          (inp_esymm n δ m * (r : ℂ) ^ m) *
            Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ))) :=
        funext hG_eq
      rw [hfun, intervalIntegral.integral_finsetSum]
      · have hterm : ∀ m ∈ Finset.range (n + 1),
            intervalIntegral (fun θ : ℝ => (inp_esymm n δ m * (r : ℂ) ^ m) *
              Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ)))
              0 (2 * Real.pi) volume =
            if m = k then (2 * Real.pi : ℂ) * (r : ℂ) ^ k * inp_esymm n δ k else 0 := by
          intro m _
          rw [intervalIntegral.integral_const_mul, inp_orth_two_pi ((m : ℤ) - (k : ℤ))]
          by_cases hmk : m = k
          · subst hmk
            simp [sub_self]
            ring
          · have hne : (m : ℤ) - (k : ℤ) ≠ 0 := by omega
            simp [hmk, hne]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)]
      · intro m _
        have hc : Continuous (fun θ : ℝ => (inp_esymm n δ m * (r : ℂ) ^ m) *
            Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ))) := by
          fun_prop
        exact hc.intervalIntegrable 0 (2 * Real.pi)
    have hG_pt : ∀ θ : ℝ, ‖G θ‖ ≤ Real.exp ((k : ℝ) / 2) := by
      intro θ
      let z : Fin n → ℂ := fun j => δ j * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      have hnorm_exp : ‖Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)‖ = 1 := by
        have harg : -(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I =
            (((-(k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
          push_cast
          ring
        rw [harg]
        exact Complex.norm_exp_ofReal_mul_I _
      have hGnorm : ‖G θ‖ = Finset.prod Finset.univ (fun j : Fin n => ‖(1 : ℂ) + z j‖) := by
        dsimp only [G, F]
        rw [norm_mul, hnorm_exp, mul_one, norm_prod]
      rw [hGnorm]
      have hle : Finset.prod Finset.univ (fun j : Fin n => ‖(1 : ℂ) + z j‖) ≤
          Finset.prod Finset.univ (fun j : Fin n => Real.exp ((z j).re + ‖z j‖ ^ 2 / 2)) := by
        gcongr with j
        exact inp_norm_one_add_le_exp (z j)
      refine hle.trans_eq ?_
      rw [← Real.exp_sum]
      congr 1
      have hre_sum : Finset.sum Finset.univ (fun j : Fin n => (z j).re) = 0 := by
        have h1 : Finset.sum Finset.univ (fun j : Fin n => (z j).re) =
            (Finset.sum Finset.univ z).re := (Complex.re_sum _ _).symm
        have h2 : Finset.sum Finset.univ z =
            (Finset.sum Finset.univ δ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
          dsimp only [z]
          rw [← Finset.sum_mul]
        rw [h1, h2, hsum, zero_mul, Complex.zero_re]
      have hsq_sum : Finset.sum Finset.univ (fun j : Fin n => ‖z j‖ ^ 2) = (k : ℝ) := by
        have h1 : ∀ j : Fin n, ‖z j‖ ^ 2 = ‖δ j‖ ^ 2 * r ^ 2 := by
          intro j
          dsimp only [z]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
            Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow]
        simp_rw [h1, ← Finset.sum_mul]
        change σ2 * r ^ 2 = (k : ℝ)
        rw [hr_sq]
        field_simp [hσ2_pos.ne']
      rw [Finset.sum_add_distrib, hre_sum, zero_add, ← Finset.sum_div, hsq_sum]
    have h2pi_nonneg : 0 ≤ 2 * Real.pi := by positivity
    have hint_bound : ‖intervalIntegral G 0 (2 * Real.pi) volume‖ ≤
        (2 * Real.pi) * Real.exp ((k : ℝ) / 2) := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (f := G) (μ := volume) h2pi_nonneg
      have hG_int_norm : IntervalIntegrable (fun θ => ‖G θ‖) volume 0 (2 * Real.pi) := by
        have hc : Continuous G := by
          dsimp only [G, F]
          fun_prop
        exact hc.norm.intervalIntegrable 0 (2 * Real.pi)
      have hconst_int : IntervalIntegrable (fun _ : ℝ => Real.exp ((k : ℝ) / 2)) volume 0 (2 * Real.pi) :=
        continuous_const.intervalIntegrable 0 (2 * Real.pi)
      have h2 := intervalIntegral.integral_mono_on h2pi_nonneg hG_int_norm hconst_int
        (fun θ _ => hG_pt θ)
      simpa using h1.trans h2
    have hnorm_lhs : ‖intervalIntegral G 0 (2 * Real.pi) volume‖ =
        (2 * Real.pi) * r ^ k * ‖inp_esymm n δ k‖ := by
      rw [hG_int, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg,
        Real.norm_of_nonneg hr_pos.le]
    rw [hnorm_lhs] at hint_bound
    have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
    have hdiv : ‖inp_esymm n δ k‖ ≤ Real.exp ((k : ℝ) / 2) / r ^ k := by
      have h1 : (2 * Real.pi * r ^ k) * ‖inp_esymm n δ k‖ ≤
          (2 * Real.pi * r ^ k) * (Real.exp ((k : ℝ) / 2) / r ^ k) := by
        have hcancel : (2 * Real.pi * r ^ k) * (Real.exp ((k : ℝ) / 2) / r ^ k) =
            2 * Real.pi * Real.exp ((k : ℝ) / 2) := by
          field_simp [hrk_pos.ne']
        linarith
      exact le_of_mul_le_mul_left h1 (by positivity)
    refine hdiv.trans_eq ?_
    have hexp_eq : Real.exp ((k : ℝ) / 2) = (Real.exp 1) ^ ((k : ℝ) / 2) := by
      rw [← Real.exp_one_rpow]
    have hrk_eq : r ^ k = ((k : ℝ) / σ2) ^ ((k : ℝ) / 2) := by
      calc r ^ k = r ^ (k : ℝ) := (Real.rpow_natCast r k).symm
        _ = r ^ ((2 : ℝ) * ((k : ℝ) / 2)) := by congr 1; ring
        _ = (r ^ (2 : ℝ)) ^ ((k : ℝ) / 2) := Real.rpow_mul hr_pos.le 2 ((k : ℝ) / 2)
        _ = (r ^ 2) ^ ((k : ℝ) / 2) := by rw [Real.rpow_two]
        _ = ((k : ℝ) / σ2) ^ ((k : ℝ) / 2) := by rw [hr_sq]
    rw [hexp_eq, hrk_eq, ← Real.div_rpow (Real.exp_pos 1).le (by positivity)]
    congr 1
    field_simp [hσ2_pos.ne']

lemma inp_lens_sq (n k : ℕ) (δ : Fin n → ℂ) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hsum : Finset.sum Finset.univ (fun j : Fin n => δ j) = 0) :
    ‖inp_esymm n δ k‖ ^ 2 ≤
      (Real.exp 1 * Finset.sum Finset.univ (fun j : Fin n => ‖δ j‖ ^ 2) / (k : ℝ)) ^ k := by
  have h := inp_lens n k δ hk2 hkn hsum
  set V := Finset.sum Finset.univ (fun j : Fin n => ‖δ j‖ ^ 2)
  have hV : 0 ≤ V := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hb : 0 ≤ Real.exp 1 * V / (k : ℝ) := by positivity
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  have he : ((Real.exp 1 * V / (k : ℝ)) ^ ((k : ℝ) / 2)) ^ (2 : ℕ) =
      (Real.exp 1 * V / (k : ℝ)) ^ k := by
    rw [← Real.rpow_natCast ((Real.exp 1 * V / (k : ℝ)) ^ ((k : ℝ) / 2)) 2,
      ← Real.rpow_mul hb]
    norm_num
  rw [he] at hh
  exact hh

lemma inp_esymm_zero (n : ℕ) (δ : Fin n → ℂ) : inp_esymm n δ 0 = 1 := by
  simp [inp_esymm, Finset.powersetCard_zero]

lemma inp_esymm_one (n : ℕ) (δ : Fin n → ℂ) :
    inp_esymm n δ 1 = Finset.sum Finset.univ δ := by
  simp [inp_esymm, Finset.powersetCard_one]

lemma inp_sum_sq_eq {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℂ) :
    (Finset.sum s f) ^ 2 =
      Finset.sum s (fun i => (f i) ^ 2) +
        2 * Finset.sum (s.powersetCard 2) (fun S => Finset.prod S f) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : Finset.powersetCard 2 (∅ : Finset ι) = ∅ := Finset.powersetCard_eq_empty.mpr (by simp)
    simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [Finset.powersetCard_succ_insert ha 1]
    have hdisj : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_powersetCard] at hS1
      rw [Finset.mem_image] at hS2
      rcases hS2 with ⟨T, hT, rfl⟩
      rw [Finset.mem_powersetCard] at hT
      exact ha (hS1.1 (Finset.mem_insert_self a T))
    rw [Finset.sum_union hdisj]
    have himg : Finset.sum ((s.powersetCard 1).image (insert a)) (fun S => Finset.prod S f) =
        f a * Finset.sum s f := by
      rw [Finset.sum_image]
      · have hterm : ∀ T ∈ s.powersetCard 1, Finset.prod (insert a T) f = f a * Finset.prod T f := by
          intro T hT
          have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
          exact Finset.prod_insert haT
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.powersetCard_one,
          Finset.sum_map]
        simp
      · intro T₁ hT₁ T₂ hT₂ heq
        have ha1 : a ∉ T₁ := fun h => ha ((Finset.mem_powersetCard.mp hT₁).1 h)
        have ha2 : a ∉ T₂ := fun h => ha ((Finset.mem_powersetCard.mp hT₂).1 h)
        ext x
        by_cases hx : x = a
        · subst hx; simp [ha1, ha2]
        · have hx1 : x ∈ insert a T₁ ↔ x ∈ T₁ := by simp [hx]
          have hx2 : x ∈ insert a T₂ ↔ x ∈ T₂ := by simp [hx]
          rw [← hx1, ← hx2, heq]
    rw [himg, add_sq, ih]
    ring

lemma inp_esymm_two_le (n : ℕ) (δ : Fin n → ℂ)
    (hsum : Finset.sum Finset.univ δ = 0) :
    ‖inp_esymm n δ 2‖ ≤ Finset.sum Finset.univ (fun j : Fin n => ‖δ j‖ ^ 2) / 2 := by
  have h := inp_sum_sq_eq Finset.univ δ
  rw [hsum, zero_pow two_ne_zero] at h
  change 0 = Finset.sum Finset.univ (fun i => δ i ^ 2) + 2 * inp_esymm n δ 2 at h
  have h2 : inp_esymm n δ 2 = -(Finset.sum Finset.univ (fun j => (δ j) ^ 2)) / 2 := by
    linear_combination (-1 / 2 : ℂ) * h
  rw [h2, norm_div, norm_neg, Complex.norm_ofNat]
  gcongr
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow]

lemma inp_prod_expand (n : ℕ) (δ : Fin n → ℂ) (A B : ℂ) :
    Finset.prod Finset.univ (fun j : Fin n => A + B * δ j) =
      Finset.sum (Finset.range (n + 1)) (fun k => inp_esymm n δ k * B ^ k * A ^ (n - k)) := by
  have hrw : Finset.prod Finset.univ (fun j : Fin n => A + B * δ j) =
      Finset.prod Finset.univ (fun j : Fin n => B * δ j + A) := by
    refine Finset.prod_congr rfl (fun j _ => by ring)
  rw [hrw, Finset.prod_add, Finset.powerset_card_disjiUnion]
  erw [Finset.sum_disjiUnion]
  rw [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold inp_esymm
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hsdiff : (Finset.univ \ S).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hcard]
  rw [Finset.prod_const, hsdiff, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  ring

lemma inp_closed (m : ℕ) (ζ : ℂ) :
    ((m + 1 : ℕ) : ℂ) * ζ ^ 2 * (((m + 2 : ℕ) : ℂ) *
      ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * (1 - (t : ℂ) * ζ) ^ m) =
      ((m + 2 : ℕ) : ℂ) * ζ - 1 + (1 - ζ) ^ (m + 2) := by
  set N : ℂ := ((m + 2 : ℕ) : ℂ)
  have hN1 : ((m + 1 : ℕ) : ℂ) = N - 1 := by simp [N]; ring
  let H : ℝ → ℂ := fun t => -(N * ζ) * (1 - (t : ℂ)) * (1 - (t : ℂ) * ζ) ^ (m + 1) +
    (1 - (t : ℂ) * ζ) ^ (m + 2)
  have hderiv : ∀ t : ℝ, HasDerivAt H (N * (N - 1) * ζ ^ 2 *
      ((1 - (t : ℂ)) * (1 - (t : ℂ) * ζ) ^ m)) t := by
    intro t
    have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have h1 : HasDerivAt (fun s : ℝ => 1 - (s : ℂ)) (-1) t := by
      simpa using hc.const_sub 1
    have h2 : HasDerivAt (fun s : ℝ => 1 - (s : ℂ) * ζ) (-ζ) t := by
      simpa using (hc.mul_const ζ).const_sub 1
    have h3 := h2.pow (m + 1)
    have h4 := h2.pow (m + 2)
    have h5 := ((h1.const_mul (-(N * ζ))).mul h3).add h4
    convert h5 using 1
    have hN : N = ((m : ℂ) + 2) := by simp [N]
    simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [hN, show m + 2 - 1 = m + 1 by omega]
    have e1 : (1 - (t : ℂ) * ζ) ^ (m + 1) = (1 - (t : ℂ) * ζ) ^ m * (1 - (t : ℂ) * ζ) := pow_succ _ _
    rw [e1]
    ring
  have hcont : Continuous (fun t : ℝ => N * (N - 1) * ζ ^ 2 *
      ((1 - (t : ℂ)) * (1 - (t : ℂ) * ζ) ^ m)) := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hint
  rw [hN1]
  have hH1 : H 1 = (1 - ζ) ^ (m + 2) := by simp [H]
  have hH0 : H 0 = -(N * ζ) + 1 := by simp [H]
  rw [hH1, hH0] at hint
  linear_combination hint

noncomputable def inp_tau (m : ℕ) (Z : ℂ) (k : ℕ) : ℂ :=
  ((m + 2 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1,
    (1 - (t : ℂ)) * ((-((t : ℂ) * Z)) ^ k * (1 - (t : ℂ) * Z) ^ (m - k))

lemma inp_gen (m : ℕ) (Z y : ℂ) :
    Finset.sum (Finset.range (m + 1)) (fun k => ((m.choose k : ℕ) : ℂ) * inp_tau m Z k * y ^ k) =
      ((m + 2 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * (1 - (t : ℂ) * (Z * (1 + y))) ^ m := by
  have hfun : (fun t : ℝ => (1 - (t : ℂ)) * (1 - (t : ℂ) * (Z * (1 + y))) ^ m) =
      fun t : ℝ => Finset.sum (Finset.range (m + 1)) (fun k =>
        (((m.choose k : ℕ) : ℂ) * y ^ k) *
          ((1 - (t : ℂ)) * ((-((t : ℂ) * Z)) ^ k * (1 - (t : ℂ) * Z) ^ (m - k)))) := by
    funext t
    have h : (1 - (t : ℂ) * (Z * (1 + y))) = (-((t : ℂ) * Z)) * y + (1 - (t : ℂ) * Z) := by ring
    rw [h, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_pow]
    ring
  rw [hfun, intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [intervalIntegral.integral_const_mul]
    unfold inp_tau
    ring
  · intro k _
    exact (by fun_prop : Continuous (fun t : ℝ => (((m.choose k : ℕ) : ℂ) * y ^ k) *
          ((1 - (t : ℂ)) * ((-((t : ℂ) * Z)) ^ k * (1 - (t : ℂ) * Z) ^ (m - k))))).intervalIntegrable 0 1

open Polynomial in
lemma inp_coeff_rec (m : ℕ) (Z : ℂ) :
    let g : ℕ → ℂ := fun j => if j ≤ m then ((m.choose j : ℕ) : ℂ) * inp_tau m Z j else 0
    let c : ℂ := ((m + 1 : ℕ) : ℂ) * Z ^ 2
    let Rc : ℕ → ℂ := fun j => (if j = 0 then ((m + 2 : ℕ) : ℂ) * Z - 1 else 0) +
      (if j = 1 then ((m + 2 : ℕ) : ℂ) * Z else 0) +
      (((m + 2).choose j : ℕ) : ℂ) * (-Z) ^ j * (1 - Z) ^ (m + 2 - j)
    c * g 0 = Rc 0 ∧ c * (g 1 + 2 * g 0) = Rc 1 ∧
      ∀ k : ℕ, c * (g (k + 2) + 2 * g (k + 1) + g k) = Rc (k + 2) := by
  intro g c Rc
  let Gp : ℂ[X] := Finset.sum (Finset.range (m + 1)) (fun k => C (((m.choose k : ℕ) : ℂ) * inp_tau m Z k) * X ^ k)
  have hGc : ∀ j, Gp.coeff j = g j := by
    intro j
    simp only [Gp, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range, g]
    by_cases hj : j ≤ m
    · simp [hj, Nat.lt_succ_of_le hj]
    · simp [hj, show ¬ j < m + 1 by omega]
  let P1 : ℂ[X] := C c * Gp + C (2 * c) * (X * Gp) + C c * (X ^ 2 * Gp)
  let P2 : ℂ[X] := C (((m + 2 : ℕ) : ℂ) * Z - 1) + C (((m + 2 : ℕ) : ℂ) * Z) * X +
    Finset.sum (Finset.range (m + 2 + 1)) (fun i =>
      C ((((m + 2).choose i : ℕ) : ℂ) * (-Z) ^ i * (1 - Z) ^ (m + 2 - i)) * X ^ i)
  have heval : ∀ y : ℂ, P1.eval y = P2.eval y := by
    intro y
    have hG : Gp.eval y = ((m + 2 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1,
        (1 - (t : ℂ)) * (1 - (t : ℂ) * (Z * (1 + y))) ^ m := by
      rw [← inp_gen m Z y]
      simp only [Gp, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    have hcl := inp_closed m (Z * (1 + y))
    have hP1 : P1.eval y = c * (1 + y) ^ 2 * Gp.eval y := by
      simp only [P1, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      ring
    have hP2 : P2.eval y = ((m + 2 : ℕ) : ℂ) * (Z * (1 + y)) - 1 + (1 - Z * (1 + y)) ^ (m + 2) := by
      simp only [P2, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum]
      have hb : (1 - Z * (1 + y)) ^ (m + 2) = ((-Z) * y + (1 - Z)) ^ (m + 2) := by ring_nf
      rw [hb, add_pow]
      have hs : Finset.sum (Finset.range (m + 2 + 1)) (fun i =>
          (((m + 2).choose i : ℕ) : ℂ) * (-Z) ^ i * (1 - Z) ^ (m + 2 - i) * y ^ i) =
          Finset.sum (Finset.range (m + 2 + 1)) (fun i =>
          ((-Z) * y) ^ i * (1 - Z) ^ (m + 2 - i) * (((m + 2).choose i : ℕ) : ℂ)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [mul_pow]; ring
      rw [hs]
      ring
    rw [hP1, hP2, hG]
    simp only [c]
    rw [← hcl]
    ring
  have hP : P1 = P2 := Polynomial.funext heval
  have hc1 : ∀ j, P1.coeff j = c * Gp.coeff j + 2 * c * (X * Gp).coeff j + c * (X ^ 2 * Gp).coeff j := by
    intro j
    simp only [P1, coeff_add, coeff_C_mul]
  have hc2 : ∀ j, P2.coeff j = Rc j := by
    intro j
    simp only [P2, coeff_add, coeff_C_mul, coeff_C, coeff_X, finsetSum_coeff, coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Rc, Finset.mem_range]
    by_cases hj : j < m + 2 + 1
    · rw [if_pos hj]
      rcases Nat.lt_or_ge j 2 with h | h
      · interval_cases j <;> simp
      · have h0 : j ≠ 0 := by omega
        have h1 : j ≠ 1 := by omega
        have h1' : (1 = j) = False := by simp; omega
        simp [h0, h1, h1']
    · rw [if_neg hj]
      have h0 : j ≠ 0 := by omega
      have h1 : j ≠ 1 := by omega
      have h1' : (1 = j) = False := by simp; omega
      have hch : (m + 2).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0, h1, h1', hch]
  have key : ∀ j, c * Gp.coeff j + 2 * c * (X * Gp).coeff j + c * (X ^ 2 * Gp).coeff j = Rc j := by
    intro j
    rw [← hc1, ← hc2, hP]
  refine ⟨?_, ?_, ?_⟩
  · have h := key 0
    simp only [coeff_X_mul_zero, mul_zero, add_zero] at h
    have hx2 : (X ^ 2 * Gp).coeff 0 = 0 := by
      rw [pow_two, mul_assoc, coeff_X_mul_zero]
    rw [hx2, mul_zero, add_zero, hGc] at h
    exact h
  · have h := key 1
    have hx1 : (X * Gp).coeff 1 = Gp.coeff 0 := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_X_mul]
    have hx2 : (X ^ 2 * Gp).coeff 1 = 0 := by
      rw [pow_two, mul_assoc, show (1 : ℕ) = 0 + 1 from rfl, coeff_X_mul, coeff_X_mul_zero]
    rw [hx1, hx2, hGc, hGc] at h
    linear_combination h
  · intro k
    have h := key (k + 2)
    have hx1 : (X * Gp).coeff (k + 2) = Gp.coeff (k + 1) := by
      rw [show k + 2 = (k + 1) + 1 from rfl, coeff_X_mul]
    have hx2 : (X ^ 2 * Gp).coeff (k + 2) = Gp.coeff k := by
      rw [coeff_X_pow_mul]
    rw [hx1, hx2, hGc, hGc, hGc] at h
    linear_combination h

lemma inp_rec_solve (c : ℂ) (g Rc : ℕ → ℂ) (h0 : c * g 0 = Rc 0) (h1 : c * (g 1 + 2 * g 0) = Rc 1)
    (h2 : ∀ k : ℕ, c * (g (k + 2) + 2 * g (k + 1) + g k) = Rc (k + 2)) :
    ∀ k : ℕ, c * g k = Finset.sum (Finset.range (k + 1))
      (fun i => (-1 : ℂ) ^ (k + i) * ((k : ℂ) - (i : ℂ) + 1) * Rc i) := by
  have hS : ∀ k : ℕ, Finset.sum (Finset.range (k + 2 + 1))
      (fun i => (-1 : ℂ) ^ (k + 2 + i) * (((k + 2 : ℕ) : ℂ) - (i : ℂ) + 1) * Rc i) =
      Rc (k + 2) - 2 * Finset.sum (Finset.range (k + 1 + 1))
        (fun i => (-1 : ℂ) ^ (k + 1 + i) * (((k + 1 : ℕ) : ℂ) - (i : ℂ) + 1) * Rc i) -
      Finset.sum (Finset.range (k + 1))
        (fun i => (-1 : ℂ) ^ (k + i) * ((k : ℂ) - (i : ℂ) + 1) * Rc i) := by
    intro k
    simp only [Finset.sum_range_succ]
    have hsum : Finset.sum (Finset.range k)
        (fun i => (-1 : ℂ) ^ (k + 2 + i) * (((k + 2 : ℕ) : ℂ) - (i : ℂ) + 1) * Rc i) =
        -2 * Finset.sum (Finset.range k)
          (fun i => (-1 : ℂ) ^ (k + 1 + i) * (((k + 1 : ℕ) : ℂ) - (i : ℂ) + 1) * Rc i) -
        Finset.sum (Finset.range k)
          (fun i => (-1 : ℂ) ^ (k + i) * ((k : ℂ) - (i : ℂ) + 1) * Rc i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have e1 : (-1 : ℂ) ^ (k + 2 + i) = (-1) ^ (k + i) := by
        rw [show k + 2 + i = (k + i) + 2 by omega, pow_add]; norm_num
      have e2 : (-1 : ℂ) ^ (k + 1 + i) = -(-1) ^ (k + i) := by
        rw [show k + 1 + i = (k + i) + 1 by omega, pow_succ]; ring
      rw [e1, e2]
      push_cast
      ring
    rw [hsum]
    have p1 : (-1 : ℂ) ^ (k + 2 + (k + 1)) = -1 := by
      rw [show k + 2 + (k + 1) = 2 * (k + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
    have p2 : (-1 : ℂ) ^ (k + 2 + (k + 2)) = 1 := by
      rw [show k + 2 + (k + 2) = 2 * (k + 2) by omega, pow_mul]; norm_num
    have p3 : (-1 : ℂ) ^ (k + 1 + (k + 1)) = 1 := by
      rw [show k + 1 + (k + 1) = 2 * (k + 1) by omega, pow_mul]; norm_num
    have p4 : (-1 : ℂ) ^ (k + 2 + k) = 1 := by
      rw [show k + 2 + k = 2 * (k + 1) by omega, pow_mul]; norm_num
    have p5 : (-1 : ℂ) ^ (k + 1 + k) = -1 := by
      rw [show k + 1 + k = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num
    have p6 : (-1 : ℂ) ^ (k + k) = 1 := by
      rw [show k + k = 2 * k by omega, pow_mul]; norm_num
    rw [p1, p2, p3, p4, p5, p6]
    push_cast
    ring
  have main : ∀ k : ℕ, c * g k = Finset.sum (Finset.range (k + 1))
        (fun i => (-1 : ℂ) ^ (k + i) * ((k : ℂ) - (i : ℂ) + 1) * Rc i) ∧
      c * g (k + 1) = Finset.sum (Finset.range (k + 1 + 1))
        (fun i => (-1 : ℂ) ^ (k + 1 + i) * (((k + 1 : ℕ) : ℂ) - (i : ℂ) + 1) * Rc i) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [h0]
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        norm_num
        linear_combination h1 - 2 * h0
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 1 = k + 2 from rfl, hS k]
      have h := h2 k
      rw [← ih.1, ← ih.2]
      push_cast at h ⊢
      linear_combination h
  intro k
  exact (main k).1

lemma inp_coeff_bound (N k : ℕ) (hk : 1 ≤ k) (Z : ℂ) :
    ‖Finset.sum (Finset.range (k + 1)) (fun i => (-1 : ℂ) ^ (k + i) * ((k : ℂ) - (i : ℂ) + 1) *
      ((if i = 0 then (N : ℂ) * Z - 1 else 0) + (if i = 1 then (N : ℂ) * Z else 0) +
        ((N.choose i : ℕ) : ℂ) * (-Z) ^ i * (1 - Z) ^ (N - i)))‖ ≤
      ((N : ℝ) * ‖Z‖ + k + 1) + Finset.sum (Finset.range (k + 1)) (fun i =>
        ((k : ℝ) - i + 1) * ((N.choose i : ℕ) : ℝ) * ‖Z‖ ^ i * ‖1 - Z‖ ^ (N - i)) := by
  have hsplit : Finset.sum (Finset.range (k + 1)) (fun i => (-1 : ℂ) ^ (k + i) * ((k : ℂ) - (i : ℂ) + 1) *
      ((if i = 0 then (N : ℂ) * Z - 1 else 0) + (if i = 1 then (N : ℂ) * Z else 0) +
        ((N.choose i : ℕ) : ℂ) * (-Z) ^ i * (1 - Z) ^ (N - i))) =
      ((-1 : ℂ) ^ k * (((N : ℂ) * Z) - ((k : ℂ) + 1))) +
      Finset.sum (Finset.range (k + 1)) (fun i => (-1 : ℂ) ^ (k + i) * ((k : ℂ) - (i : ℂ) + 1) *
        (((N.choose i : ℕ) : ℂ) * (-Z) ^ i * (1 - Z) ^ (N - i))) := by
    have e : ∀ i ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k + i) * ((k : ℂ) - (i : ℂ) + 1) *
        ((if i = 0 then (N : ℂ) * Z - 1 else 0) + (if i = 1 then (N : ℂ) * Z else 0) +
          ((N.choose i : ℕ) : ℂ) * (-Z) ^ i * (1 - Z) ^ (N - i)) =
        (if i = 0 then (-1 : ℂ) ^ k * ((k : ℂ) + 1) * ((N : ℂ) * Z - 1) else 0) +
        (if i = 1 then (-1 : ℂ) ^ (k + 1) * (k : ℂ) * ((N : ℂ) * Z) else 0) +
        (-1 : ℂ) ^ (k + i) * ((k : ℂ) - (i : ℂ) + 1) *
          (((N.choose i : ℕ) : ℂ) * (-Z) ^ i * (1 - Z) ^ (N - i)) := by
      intro i _
      by_cases h0 : i = 0
      · subst h0; simp; try ring
      · by_cases h1 : i = 1
        · subst h1; simp; try ring
        · simp [h0, h1]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    have hm0 : (0 : ℕ) ∈ Finset.range (k + 1) := by simp
    have hm1 : (1 : ℕ) ∈ Finset.range (k + 1) := by simp; omega
    rw [if_pos hm0, if_pos hm1, pow_succ]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_natCast]
    have : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
      have h : (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [h, Complex.norm_natCast]; push_cast; ring
    rw [this]; linarith
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i hi => ?_))
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpos : (0 : ℝ) ≤ (k : ℝ) - i + 1 := by
      have : (i : ℝ) ≤ k := by exact_mod_cast hik
      linarith
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, norm_mul,
      norm_pow, norm_pow, norm_neg, Complex.norm_natCast]
    have : ‖(k : ℂ) - (i : ℂ) + 1‖ = (k : ℝ) - i + 1 := by
      have h : (k : ℂ) - (i : ℂ) + 1 = (((k : ℝ) - i + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [h, Complex.norm_real, Real.norm_of_nonneg hpos]
    rw [this]
    ring_nf
    exact le_refl _

lemma inp_geom_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    Finset.sum (Finset.range n) (fun j => x ^ j) ≤ 1 / (1 - x) := by
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hx0 hx1
  rw [Finset.range_eq_Ico]
  calc Finset.sum (Finset.Ico 0 n) (fun j => x ^ j) ≤ x ^ 0 / (1 - x) := h
    _ = 1 / (1 - x) := by rw [pow_zero]

lemma inp_geom2_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    Finset.sum (Finset.range n) (fun j => ((j : ℝ) + 1) * x ^ j) ≤ 1 / (1 - x) ^ 2 := by
  have h1x : 0 < 1 - x := by linarith
  have key : ∀ n : ℕ, Finset.sum (Finset.range n) (fun j => ((j : ℝ) + 1) * x ^ j) * (1 - x) ^ 2 ≤ 1 := by
    intro n
    have hid : ∀ n : ℕ, Finset.sum (Finset.range n) (fun j => ((j : ℝ) + 1) * x ^ j) * (1 - x) ^ 2 =
        1 - ((n : ℝ) + 1) * x ^ n + (n : ℝ) * x ^ (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        push_cast
        ring
    rw [hid]
    have hxn : 0 ≤ x ^ n := pow_nonneg hx0 n
    have : (n : ℝ) * x ^ (n + 1) ≤ ((n : ℝ) + 1) * x ^ n := by
      rw [pow_succ]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [mul_nonneg hn hxn]
    linarith
  rw [le_div_iff₀ (by positivity)]
  exact key n

lemma inp_geom_j_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    Finset.sum (Finset.range n) (fun j => (j : ℝ) * x ^ j) ≤ x / (1 - x) ^ 2 := by
  have h1x : 0 < 1 - x := by linarith
  have hid : ∀ n : ℕ, Finset.sum (Finset.range n) (fun j => (j : ℝ) * x ^ j) * (1 - x) ^ 2 =
      x - (n : ℝ) * x ^ n + ((n : ℝ) - 1) * x ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  rw [le_div_iff₀ (by positivity), hid]
  have hxn : 0 ≤ x ^ n := pow_nonneg hx0 n
  have : ((n : ℝ) - 1) * x ^ (n + 1) ≤ (n : ℝ) * x ^ n := by
    rw [pow_succ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_nonneg hn hxn, mul_nonneg hxn hx0]
  linarith

lemma inp_geom_lin_le (x c : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (hc : 0 ≤ c) (n : ℕ) :
    Finset.sum (Finset.range n) (fun j => (c + j) * x ^ j) ≤ c / (1 - x) + x / (1 - x) ^ 2 := by
  have h1 := inp_geom_le x hx0 hx1 n
  have h2 := inp_geom_j_le x hx0 hx1 n
  have e : Finset.sum (Finset.range n) (fun j => (c + j) * x ^ j) =
      c * Finset.sum (Finset.range n) (fun j => x ^ j) +
        Finset.sum (Finset.range n) (fun j => (j : ℝ) * x ^ j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [e]
  have h3 : c * Finset.sum (Finset.range n) (fun j => x ^ j) ≤ c * (1 / (1 - x)) :=
    mul_le_mul_of_nonneg_left h1 hc
  have : c * (1 / (1 - x)) = c / (1 - x) := by ring
  linarith

lemma inp_chain (β : ℕ → ℝ) (θ : ℝ) (hθ : 0 ≤ θ) (i n : ℕ)
    (h : ∀ k, i ≤ k → k < i + n → β (k + 1) ≤ θ * β k) (hβ : ∀ k, 0 ≤ β k) :
    ∀ j, j ≤ n → β (i + j) ≤ θ ^ j * β i := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := h (i + j) (by omega) (by omega)
    calc β (i + (j + 1)) = β (i + j + 1) := by rw [Nat.add_succ]
      _ ≤ θ * β (i + j) := h1
      _ ≤ θ * (θ ^ j * β i) := mul_le_mul_of_nonneg_left (ih (by omega)) hθ
      _ = θ ^ (j + 1) * β i := by ring

lemma inp_wsum (β : ℕ → ℝ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (i K : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hβ : ∀ k, 0 ≤ β k) (h : ∀ k, i ≤ k → k < K → β (k + 1) ≤ θ * β k) :
    Finset.sum (Finset.Icc i K) (fun k => (c + ((k : ℝ) - i)) * β k) ≤
      β i * (c / (1 - θ) + θ / (1 - θ) ^ 2) := by
  by_cases hiK : i ≤ K
  · have hset : Finset.sum (Finset.Icc i K) (fun k => (c + ((k : ℝ) - i)) * β k) =
        Finset.sum (Finset.range (K - i + 1)) (fun j => (c + (j : ℝ)) * β (i + j)) := by
      rw [show Finset.Icc i K = Finset.Ico i (K + 1) by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega, Finset.sum_Ico_eq_sum_range]
      rw [show K + 1 - i = K - i + 1 by omega]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [Nat.cast_add]
      ring
    rw [hset]
    have hch := inp_chain β θ hθ0 i (K - i) (fun k hk1 hk2 => h k hk1 (by omega)) hβ
    have hle : Finset.sum (Finset.range (K - i + 1)) (fun j => (c + (j : ℝ)) * β (i + j)) ≤
        Finset.sum (Finset.range (K - i + 1)) (fun j => β i * ((c + (j : ℝ)) * θ ^ j)) := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hj' : j ≤ K - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcj : 0 ≤ c + (j : ℝ) := by positivity
      calc (c + (j : ℝ)) * β (i + j) ≤ (c + (j : ℝ)) * (θ ^ j * β i) :=
            mul_le_mul_of_nonneg_left (hch j hj') hcj
        _ = β i * ((c + (j : ℝ)) * θ ^ j) := by ring
    refine hle.trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (inp_geom_lin_le θ c hθ0 hθ1 hc _) (hβ i)
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have : 0 ≤ c / (1 - θ) + θ / (1 - θ) ^ 2 := by
      have : 0 < 1 - θ := by linarith
      positivity
    exact mul_nonneg (hβ i) this

lemma inp_sup (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j M : ℕ) (hj : 1 ≤ j) (hM : 1 ≤ M) :
    p ^ j * (1 - p) ^ M ≤ ((j : ℝ) / (Real.exp 1 * M)) ^ j := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 : (1 - p) ^ M ≤ Real.exp (-(M * p)) := by
    have h := Real.add_one_le_exp (-p)
    have h0 : 0 ≤ 1 - p := by linarith
    calc (1 - p) ^ M ≤ (Real.exp (-p)) ^ M := pow_le_pow_left₀ h0 (by linarith) M
      _ = Real.exp (-(M * p)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : (M * p / j) ≤ Real.exp (M * p / j - 1) := by
    have := Real.add_one_le_exp (M * p / j - 1)
    linarith
  have hy0 : 0 ≤ M * p / j := by positivity
  have h3 : (M * p / j) ^ j ≤ Real.exp (M * p - j) := by
    calc (M * p / j) ^ j ≤ (Real.exp (M * p / j - 1)) ^ j := pow_le_pow_left₀ hy0 h2 j
      _ = Real.exp (M * p - j) := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h4 : p ^ j = ((j : ℝ) / M) ^ j * (M * p / j) ^ j := by
    rw [← mul_pow]; congr 1; field_simp
  calc p ^ j * (1 - p) ^ M ≤ p ^ j * Real.exp (-(M * p)) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hp0 j)
    _ = ((j : ℝ) / M) ^ j * (M * p / j) ^ j * Real.exp (-(M * p)) := by rw [h4]
    _ ≤ ((j : ℝ) / M) ^ j * Real.exp (M * p - j) * Real.exp (-(M * p)) := by
        gcongr
    _ = ((j : ℝ) / M) ^ j * Real.exp (-(j : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ = ((j : ℝ) / (Real.exp 1 * M)) ^ j := by
        rw [div_mul_eq_div_div, div_pow, div_pow, div_pow, ← Real.exp_nat_mul]
        rw [Real.exp_neg]
        field_simp

lemma inp_Wlow (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k) (θ1 θ2 : ℝ) (h10 : 0 ≤ θ1) (h11 : θ1 < 1)
    (h20 : 0 ≤ θ2) (h21 : θ2 < 1) (i L K : ℕ) (hiL : i < L)
    (hr1 : ∀ k, i ≤ k → k < L → β (k + 1) ≤ θ1 * β k)
    (hr2 : ∀ k, L ≤ k → k < K → β (k + 1) ≤ θ2 * β k) :
    Finset.sum (Finset.Icc i K) (fun k => ((k : ℝ) - i + 1) * β k) ≤
      β i * (1 / (1 - θ1) ^ 2 + θ1 ^ (L - i) * (((L : ℝ) - i + 1) / (1 - θ2) + θ2 / (1 - θ2) ^ 2)) := by
  have hA : 0 < 1 - θ1 := by linarith
  have hB : 0 < 1 - θ2 := by linarith
  by_cases hK : K < L
  · have h1 := inp_wsum β θ1 h10 h11 i K 1 zero_le_one hβ (fun k hk1 hk2 => hr1 k hk1 (by omega))
    have e1 : 1 / (1 - θ1) + θ1 / (1 - θ1) ^ 2 = 1 / (1 - θ1) ^ 2 := by field_simp; ring
    rw [e1] at h1
    have hsame : Finset.sum (Finset.Icc i K) (fun k => ((k : ℝ) - i + 1) * β k) =
        Finset.sum (Finset.Icc i K) (fun k => (1 + ((k : ℝ) - i)) * β k) :=
      Finset.sum_congr rfl (fun k _ => by ring)
    rw [hsame]
    refine h1.trans ?_
    have : 0 ≤ β i * (θ1 ^ (L - i) * (((L : ℝ) - i + 1) / (1 - θ2) + θ2 / (1 - θ2) ^ 2)) := by
      apply mul_nonneg (hβ i)
      apply mul_nonneg (pow_nonneg h10 _)
      have : (0 : ℝ) ≤ (L : ℝ) - i + 1 := by
        have : (i : ℝ) ≤ L := by exact_mod_cast hiL.le
        linarith
      positivity
    nlinarith
  · rw [not_lt] at hK
    have hsplit : Finset.Icc i K = Finset.Icc i (L - 1) ∪ Finset.Icc L K := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc i (L - 1)) (Finset.Icc L K) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have h1 := inp_wsum β θ1 h10 h11 i (L - 1) 1 zero_le_one hβ (fun k hk1 hk2 => hr1 k hk1 (by omega))
    have e1 : 1 / (1 - θ1) + θ1 / (1 - θ1) ^ 2 = 1 / (1 - θ1) ^ 2 := by field_simp; ring
    rw [e1] at h1
    have hsame1 : Finset.sum (Finset.Icc i (L - 1)) (fun k => ((k : ℝ) - i + 1) * β k) =
        Finset.sum (Finset.Icc i (L - 1)) (fun k => (1 + ((k : ℝ) - i)) * β k) :=
      Finset.sum_congr rfl (fun k _ => by ring)
    have hc : (0 : ℝ) ≤ (L : ℝ) - i + 1 := by
      have : (i : ℝ) ≤ L := by exact_mod_cast hiL.le
      linarith
    have h2 := inp_wsum β θ2 h20 h21 L K ((L : ℝ) - i + 1) hc hβ hr2
    have hsame2 : Finset.sum (Finset.Icc L K) (fun k => ((k : ℝ) - i + 1) * β k) =
        Finset.sum (Finset.Icc L K) (fun k => (((L : ℝ) - i + 1) + ((k : ℝ) - L)) * β k) :=
      Finset.sum_congr rfl (fun k _ => by ring)
    have hch := inp_chain β θ1 h10 i (L - i) (fun k hk1 hk2 => hr1 k hk1 (by omega)) hβ (L - i) le_rfl
    rw [show i + (L - i) = L by omega] at hch
    rw [hsame1, hsame2]
    have hX : 0 ≤ ((L : ℝ) - i + 1) / (1 - θ2) + θ2 / (1 - θ2) ^ 2 := by positivity
    have h3 : β L * (((L : ℝ) - i + 1) / (1 - θ2) + θ2 / (1 - θ2) ^ 2) ≤
        θ1 ^ (L - i) * β i * (((L : ℝ) - i + 1) / (1 - θ2) + θ2 / (1 - θ2) ^ 2) :=
      mul_le_mul_of_nonneg_right hch hX
    nlinarith

noncomputable def inp_ee : ℝ := 27182818286 / 10000000000

noncomputable def inp_beta (q : ℝ) (m k : ℕ) : ℝ :=
  if k = 2 then q / ((m : ℝ) - 1) else
    Real.sqrt ((inp_ee * q * m / k) ^ k / ((m.choose k : ℕ) : ℝ) ^ 2)

lemma inp_beta_nonneg (q : ℝ) (hq : 0 ≤ q) (m k : ℕ) (hm : 2 ≤ m) : 0 ≤ inp_beta q m k := by
  unfold inp_beta
  split_ifs
  · have : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    exact div_nonneg hq (by linarith)
  · exact Real.sqrt_nonneg _

lemma inp_two_pow_le (k : ℕ) (hk : 1 ≤ k) : 2 * (k : ℝ) ^ k ≤ ((k : ℝ) + 1) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / k by
    have : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith) k
  have e1 : 1 + (k : ℝ) * (1 / k) = 2 := by field_simp; ring
  rw [e1] at h
  have e2 : ((k : ℝ) + 1) ^ k = (k : ℝ) ^ k * (1 + 1 / k) ^ k := by
    rw [← mul_pow]; congr 1; field_simp
  rw [e2]
  have hkk : 0 ≤ (k : ℝ) ^ k := by positivity
  nlinarith

lemma inp_beta_ratio (q : ℝ) (hq : 0 ≤ q) (m k : ℕ) (hk : 3 ≤ k) (hkm : k + 1 ≤ m) (θ : ℝ) (hθ : 0 ≤ θ)
    (hθ2 : inp_ee * q * m * ((k : ℝ) + 1) ≤ 2 * θ ^ 2 * ((m : ℝ) - k) ^ 2) :
    inp_beta q m (k + 1) ≤ θ * inp_beta q m k := by
  unfold inp_beta
  rw [if_neg (by omega), if_neg (by omega)]
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hmk : (0 : ℝ) < (m : ℝ) - k := by
    have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
    linarith
  have hee : 0 < inp_ee := by unfold inp_ee; norm_num
  have hCk : (0 : ℝ) < ((m.choose k : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hCk1 : (0 : ℝ) < ((m.choose (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hrel : ((m.choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) = ((m.choose k : ℕ) : ℝ) * ((m : ℝ) - k) := by
    have h := Nat.choose_succ_right_eq m k
    have h' : ((m.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((m.choose k * (m - k) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast [Nat.cast_sub (show k ≤ m by omega)] at h'
    linarith
  rw [← Real.sqrt_sq hθ, ← Real.sqrt_mul (sq_nonneg θ)]
  apply Real.sqrt_le_sqrt
  set X : ℝ := inp_ee * q * m with hX
  have hX0 : 0 ≤ X := by positivity
  rw [div_le_iff₀ (by positivity)]
  have hpk : 2 * (k : ℝ) ^ k ≤ ((k : ℝ) + 1) ^ k := inp_two_pow_le k (by omega)
  have hpow1 : (X / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) * ((k : ℝ) + 1) ^ (k + 1) = X ^ (k + 1) := by
    rw [← mul_pow]; congr 1; push_cast; field_simp
  have hpow2 : (X / (k : ℝ)) ^ k * (k : ℝ) ^ k = X ^ k := by
    rw [← mul_pow]; congr 1; field_simp
  have hC1 : ((m.choose (k + 1) : ℕ) : ℝ) = ((m.choose k : ℕ) : ℝ) * ((m : ℝ) - k) / ((k : ℝ) + 1) := by
    field_simp; linarith
  rw [hC1]
  have hA : (X / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) = X ^ (k + 1) / ((k : ℝ) + 1) ^ (k + 1) := by
    rw [div_pow]; push_cast; ring
  have hB : (X / (k : ℝ)) ^ k = X ^ k / (k : ℝ) ^ k := by rw [div_pow]
  rw [hA, hB]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  rw [div_le_iff₀ (by positivity)]
  have e : θ ^ 2 * (X ^ k / (k : ℝ) ^ k / ((m.choose k : ℕ) : ℝ) ^ 2) *
      (((m.choose k : ℕ) : ℝ) * ((m : ℝ) - k) / ((k : ℝ) + 1)) ^ 2 * ((k : ℝ) + 1) ^ (k + 1) =
      θ ^ 2 * X ^ k * ((m : ℝ) - k) ^ 2 * ((k : ℝ) + 1) ^ k / ((k : ℝ) + 1) / (k : ℝ) ^ k := by
    field_simp
    ring
  rw [e]
  rw [le_div_iff₀ (by positivity), le_div_iff₀ hk1]
  have hXk : 0 ≤ X ^ k := pow_nonneg hX0 k
  calc X ^ (k + 1) * (k : ℝ) ^ k * ((k : ℝ) + 1) = X ^ k * (X * ((k : ℝ) + 1)) * (k : ℝ) ^ k := by ring
    _ ≤ X ^ k * (2 * θ ^ 2 * ((m : ℝ) - k) ^ 2) * (k : ℝ) ^ k := by
        gcongr
    _ = θ ^ 2 * X ^ k * ((m : ℝ) - k) ^ 2 * (2 * (k : ℝ) ^ k) := by ring
    _ ≤ θ ^ 2 * X ^ k * ((m : ℝ) - k) ^ 2 * ((k : ℝ) + 1) ^ k := by gcongr

lemma inp_beta_ratio2 (q : ℝ) (hq : 0 ≤ q) (m : ℕ) (hm : 4 ≤ m) (θ : ℝ) (hθ : 0 ≤ θ)
    (hθ2 : 4 * inp_ee ^ 3 * q * m ≤ 3 * θ ^ 2 * ((m : ℝ) - 2) ^ 2) :
    inp_beta q m 3 ≤ θ * inp_beta q m 2 := by
  unfold inp_beta
  rw [if_neg (by omega), if_pos rfl]
  have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (4 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hC3 : ((m.choose 3 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    have h3 : (Nat.factorial 3 : ℕ) = 6 := by decide
    rw [Nat.cast_div (Nat.factorial_dvd_descFactorial m 3) (by positivity), h3]
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero]
    simp only [Nat.sub_zero]
    push_cast [Nat.cast_sub (show 2 ≤ m by omega), Nat.cast_sub (show 1 ≤ m by omega)]
    ring
  rw [hC3]
  have hval : (inp_ee * q * m / ((3 : ℕ) : ℝ)) ^ 3 / ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6) ^ 2 =
      (4 * inp_ee ^ 3 * q * m / (3 * ((m : ℝ) - 2) ^ 2)) * (q / ((m : ℝ) - 1)) ^ 2 := by
    field_simp
    ring
  rw [hval]
  have hb : 0 ≤ q / ((m : ℝ) - 1) := div_nonneg hq hm1.le
  have hee : 0 < inp_ee := by unfold inp_ee; norm_num
  have hfac : 0 ≤ 4 * inp_ee ^ 3 * q * m / (3 * ((m : ℝ) - 2) ^ 2) := by positivity
  rw [Real.sqrt_mul hfac, Real.sqrt_sq hb]
  apply mul_le_mul_of_nonneg_right _ hb
  rw [Real.sqrt_le_left hθ]
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma inp_ee_bounds : Real.exp 1 ≤ inp_ee ∧ inp_ee ≤ Real.exp 1 * (1000001 / 1000000) := by
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_one_gt_d9
  unfold inp_ee
  constructor <;> nlinarith

lemma inp_bterm_sq (N i : ℕ) (hi : 2 ≤ i) (hiN : i + 1 ≤ N) (r a X : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha0 : 0 ≤ a) (ha : a ^ 2 ≤ (1 - r ^ 2) * (1 - 1 / (N : ℝ))) (hX : 0 ≤ X) :
    (r ^ (i - 1) * a ^ (N - i)) ^ 2 * X ≤
      X * (((i : ℝ) - 1) / (Real.exp 1 * ((N : ℝ) - i))) ^ (i - 1) * (1 - 1 / (N : ℝ)) ^ (N - i) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hb : 0 ≤ 1 - 1 / (N : ℝ) := by
    have : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hN1
    linarith
  have hp1 : r ^ 2 ≤ 1 := by nlinarith
  have h1 : (r ^ (i - 1) * a ^ (N - i)) ^ 2 = (r ^ 2) ^ (i - 1) * (a ^ 2) ^ (N - i) := by ring
  have h2 : (a ^ 2) ^ (N - i) ≤ ((1 - r ^ 2) * (1 - 1 / (N : ℝ))) ^ (N - i) :=
    pow_le_pow_left₀ (sq_nonneg a) ha _
  have h3 := inp_sup (r ^ 2) (sq_nonneg r) hp1 (i - 1) (N - i) (by omega) (by omega)
  have hcast1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hcast2 : ((N - i : ℕ) : ℝ) = (N : ℝ) - i := by
    rw [Nat.cast_sub (by omega)]
  rw [hcast1, hcast2] at h3
  rw [h1]
  have h4 : (r ^ 2) ^ (i - 1) * (a ^ 2) ^ (N - i) ≤
      (((i : ℝ) - 1) / (Real.exp 1 * ((N : ℝ) - i))) ^ (i - 1) * (1 - 1 / (N : ℝ)) ^ (N - i) := by
    calc (r ^ 2) ^ (i - 1) * (a ^ 2) ^ (N - i) ≤
          (r ^ 2) ^ (i - 1) * ((1 - r ^ 2) * (1 - 1 / (N : ℝ))) ^ (N - i) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((r ^ 2) ^ (i - 1) * (1 - r ^ 2) ^ (N - i)) * (1 - 1 / (N : ℝ)) ^ (N - i) := by
          rw [mul_pow]; ring
      _ ≤ (((i : ℝ) - 1) / (Real.exp 1 * ((N : ℝ) - i))) ^ (i - 1) * (1 - 1 / (N : ℝ)) ^ (N - i) :=
          mul_le_mul_of_nonneg_right h3 (pow_nonneg hb _)
  nlinarith

lemma inp_swap (β b : ℕ → ℝ) (K : ℕ) :
    Finset.sum (Finset.Icc 2 K) (fun k => β k * Finset.sum (Finset.range (k + 1))
      (fun i => ((k : ℝ) - i + 1) * b i)) =
    Finset.sum (Finset.range (K + 1)) (fun i => b i * Finset.sum (Finset.Icc (max 2 i) K)
      (fun k => ((k : ℝ) - i + 1) * β k)) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1⟩) (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx ⊢
    constructor <;> omega
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx ⊢
    constructor <;> omega
  · intro x _; rfl
  · intro x _; rfl
  · intro x _; ring

lemma inp_W01 (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k) (K : ℕ) :
    Finset.sum (Finset.Icc (max 2 0) K) (fun k => ((k : ℝ) - (0 : ℕ) + 1) * β k) ≤
      3 * Finset.sum (Finset.Icc 2 K) (fun k => ((k : ℝ) - (2 : ℕ) + 1) * β k) ∧
    Finset.sum (Finset.Icc (max 2 1) K) (fun k => ((k : ℝ) - (1 : ℕ) + 1) * β k) ≤
      2 * Finset.sum (Finset.Icc 2 K) (fun k => ((k : ℝ) - (2 : ℕ) + 1) * β k) ∧
    Finset.sum (Finset.Icc 2 K) (fun k => β k) ≤
      Finset.sum (Finset.Icc 2 K) (fun k => ((k : ℝ) - (2 : ℕ) + 1) * β k) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show max 2 0 = 2 from rfl, Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    push_cast
    nlinarith [hβ k]
  · rw [show max 2 1 = 2 from rfl, Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    push_cast
    nlinarith [hβ k]
  · refine Finset.sum_le_sum (fun k hk => ?_)
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    push_cast
    nlinarith [hβ k]

lemma inp_choose_ratio (m i : ℕ) (hi : i ≤ m) :
    (((m + 2).choose i : ℕ) : ℝ) * (((m : ℝ) + 1 - i) * ((m : ℝ) + 2 - i)) =
      ((m.choose i : ℕ) : ℝ) * (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
  have h1 := Nat.choose_mul_succ_eq m i
  have h2 := Nat.choose_mul_succ_eq (m + 1) i
  have h1' : ((m.choose i * (m + 1) : ℕ) : ℝ) = (((m + 1).choose i * (m + 1 - i) : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h2' : (((m + 1).choose i * (m + 1 + 1) : ℕ) : ℝ) = (((m + 1 + 1).choose i * (m + 1 + 1 - i) : ℕ) : ℝ) := by
    exact_mod_cast h2
  push_cast [Nat.cast_sub (show i ≤ m + 1 by omega), Nat.cast_sub (show i ≤ m + 1 + 1 by omega)] at h1' h2'
  have e : m + 1 + 1 = m + 2 := rfl
  rw [e] at h2'
  push_cast at h2' ⊢
  nlinarith [h1', h2']

lemma inp_pow_le_eminus (N : ℝ) (hN : 1 ≤ N) (n : ℕ) (hn : (n : ℝ) = N) :
    (1 - 1 / N) ^ n ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (-(1 / N))
  have h0 : 0 ≤ 1 - 1 / N := by
    have : 1 / N ≤ 1 := by rw [div_le_one (by linarith)]; exact hN
    linarith
  calc (1 - 1 / N) ^ n ≤ (Real.exp (-(1 / N))) ^ n := pow_le_pow_left₀ h0 (by linarith) n
    _ = Real.exp (-1) := by
      rw [← Real.exp_nat_mul, hn]; congr 1; field_simp

lemma inp_exp_neg_one_le : Real.exp (-1) ≤ 36788 / 100000 := by
  rw [Real.exp_neg]
  have h := Real.exp_one_gt_d9
  rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
  linarith

lemma inp_onem_pow (m j : ℕ) (hm : 239 ≤ m) (hj : j ≤ 20) :
    (1 - 1 / (((m + 2 : ℕ) : ℝ))) ^ (m + 2 - j) ≤ 36788 / 100000 / (1 - (j : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
  set N : ℝ := ((m + 2 : ℕ) : ℝ) with hN
  have hN1 : (241 : ℝ) ≤ N := by simp [hN]; norm_cast; omega
  have hb0 : 0 ≤ 1 - 1 / N := by
    have : 1 / N ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hfull := inp_pow_le_eminus N (by linarith) (m + 2) (by simp [hN])
  have hfull' : (1 - 1 / N) ^ (m + 2) ≤ 36788 / 100000 := hfull.trans inp_exp_neg_one_le
  have hsplit : (1 - 1 / N) ^ (m + 2) = (1 - 1 / N) ^ (m + 2 - j) * (1 - 1 / N) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hbern : 1 - (j : ℝ) / N ≤ (1 - 1 / N) ^ j := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / N) by
      have : 1 / N ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith) j
    have e : 1 + (j : ℝ) * -(1 / N) = 1 - (j : ℝ) / N := by ring
    rw [e] at h
    simpa [sub_eq_add_neg] using h
  have hjN : (j : ℝ) / N ≤ 20 / 241 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have : (j : ℝ) ≤ 20 := by exact_mod_cast hj
    nlinarith
  have hpos : 0 < 1 - (j : ℝ) / N := by linarith
  rw [le_div_iff₀ hpos]
  have hx0 : 0 ≤ (1 - 1 / N) ^ (m + 2 - j) := pow_nonneg hb0 _
  nlinarith [mul_le_mul_of_nonneg_left hbern hx0]

lemma inp_gamma_le (m i : ℕ) (hm : 239 ≤ m) (hi : i ≤ 19) (c : ℝ)
    (hc : ((m : ℝ) + 1) * ((m : ℝ) + 2) ≤ c * (((m : ℝ) - 18) * ((m : ℝ) - 17))) (hc0 : 0 ≤ c) :
    (((m + 2).choose i : ℕ) : ℝ) ≤ c * ((m.choose i : ℕ) : ℝ) := by
  have hmR : (239 : ℝ) ≤ m := by exact_mod_cast hm
  have hiR : (i : ℝ) ≤ 19 := by exact_mod_cast hi
  have hrat := inp_choose_ratio m i (by omega)
  have hCm : (0 : ℝ) < ((m.choose i : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hCN : (0 : ℝ) ≤ (((m + 2).choose i : ℕ) : ℝ) := by positivity
  have h1 : ((m : ℝ) - 18) * ((m : ℝ) - 17) ≤ ((m : ℝ) + 1 - i) * ((m : ℝ) + 2 - i) := by
    have a1 : (m : ℝ) - 18 ≤ (m : ℝ) + 1 - i := by linarith
    have a2 : (m : ℝ) - 17 ≤ (m : ℝ) + 2 - i := by linarith
    have a3 : (0 : ℝ) ≤ (m : ℝ) - 18 := by linarith
    have a4 : (0 : ℝ) ≤ (m : ℝ) - 17 := by linarith
    exact mul_le_mul a1 a2 a4 (by linarith)
  have h2 : (((m + 2).choose i : ℕ) : ℝ) * (((m : ℝ) - 18) * ((m : ℝ) - 17)) ≤
      ((m.choose i : ℕ) : ℝ) * (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
    rw [← hrat]; exact mul_le_mul_of_nonneg_left h1 hCN
  have hpos : (0 : ℝ) < ((m : ℝ) - 18) * ((m : ℝ) - 17) := by nlinarith
  rw [← mul_le_mul_iff_of_pos_right hpos]
  calc (((m + 2).choose i : ℕ) : ℝ) * (((m : ℝ) - 18) * ((m : ℝ) - 17)) ≤
      ((m.choose i : ℕ) : ℝ) * (((m : ℝ) + 1) * ((m : ℝ) + 2)) := h2
    _ ≤ ((m.choose i : ℕ) : ℝ) * (c * (((m : ℝ) - 18) * ((m : ℝ) - 17))) :=
        mul_le_mul_of_nonneg_left hc hCm.le
    _ = c * ((m.choose i : ℕ) : ℝ) * (((m : ℝ) - 18) * ((m : ℝ) - 17)) := by ring

lemma inp_key_mid (m i : ℕ) (hm : 239 ≤ m) (hi3 : 3 ≤ i) (hi19 : i ≤ 19) (q : ℝ) (hq : 0 ≤ q)
    (hρ : inp_ee * q * m ≤ Real.exp 1 * (289 / 2500) * ((m : ℝ) + 2 - 19)) :
    (inp_ee * q * m / i) ^ i * (((i : ℝ) - 1) / (Real.exp 1 * (((m + 2 : ℕ) : ℝ) - i))) ^ (i - 1) ≤
      (inp_ee * q * m / 6) * (289 / 2500) ^ (i - 1) := by
  have hee : 0 < inp_ee := by unfold inp_ee; norm_num
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hmR : (239 : ℝ) ≤ m := by exact_mod_cast hm
  have hiR3 : (3 : ℝ) ≤ i := by exact_mod_cast hi3
  have hiR19 : (i : ℝ) ≤ 19 := by exact_mod_cast hi19
  have hNR : (((m + 2 : ℕ) : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  have hNi : (0 : ℝ) < (((m + 2 : ℕ) : ℝ)) - i := by rw [hNR]; linarith
  have hXs : (inp_ee * q * m / i) ^ i = (inp_ee * q * m / i) * (inp_ee * q * m / i) ^ (i - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hXs, mul_assoc, ← mul_pow]
  have hi0 : (0 : ℝ) < i := by linarith
  have hbase : (inp_ee * q * m / i) * (((i : ℝ) - 1) / (Real.exp 1 * ((((m + 2 : ℕ) : ℝ)) - i))) ≤
      (289 / 2500) * (((i : ℝ) - 1) / i) := by
    rw [show (inp_ee * q * m / i) * (((i : ℝ) - 1) / (Real.exp 1 * ((((m + 2 : ℕ) : ℝ)) - i))) =
        (inp_ee * q * m / (Real.exp 1 * ((((m + 2 : ℕ) : ℝ)) - i))) * (((i : ℝ) - 1) / i) by
          field_simp]
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (by linarith) hi0.le)
    rw [div_le_iff₀ (mul_pos he hNi)]
    rw [hNR]
    have h19 : (m : ℝ) + 2 - 19 ≤ (m : ℝ) + 2 - i := by linarith
    have : Real.exp 1 * (289 / 2500) * ((m : ℝ) + 2 - 19) ≤ Real.exp 1 * (289 / 2500) * ((m : ℝ) + 2 - i) :=
      mul_le_mul_of_nonneg_left h19 (by positivity)
    linarith
  have hb0 : 0 ≤ (inp_ee * q * m / i) * (((i : ℝ) - 1) / (Real.exp 1 * ((((m + 2 : ℕ) : ℝ)) - i))) := by
    apply mul_nonneg (by positivity)
    apply div_nonneg (by linarith) (mul_pos he hNi).le
  have hp0 := pow_le_pow_left₀ hb0 hbase (i - 1)
  have hp : ((inp_ee * q * m / i) * (((i : ℝ) - 1) / (Real.exp 1 * ((((m + 2 : ℕ) : ℝ)) - i)))) ^ (i - 1) ≤
      (289 / 2500) ^ (i - 1) * (((i : ℝ) - 1) / i) ^ (i - 1) := by
    rw [← mul_pow]; exact hp0
  have hhalf : (((i : ℝ) - 1) / i) ^ (i - 1) ≤ 1 / 2 := by
    have h2 := inp_two_pow_le (i - 1) (by omega)
    have hc : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hc, show (i : ℝ) - 1 + 1 = i by ring] at h2
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith
  have hA : (inp_ee * q * m / i) ≤ inp_ee * q * m / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hiR3
  have hA0 : 0 ≤ inp_ee * q * m / i := by positivity
  have hP0 : 0 ≤ (289 / 2500 : ℝ) ^ (i - 1) := by positivity
  have hq0 : 0 ≤ ((i : ℝ) - 1) / i := div_nonneg (by linarith) (by linarith)
  calc (inp_ee * q * m / i) * ((inp_ee * q * m / i) * (((i : ℝ) - 1) / (Real.exp 1 * ((((m + 2 : ℕ) : ℝ)) - i)))) ^ (i - 1)
      ≤ (inp_ee * q * m / i) * ((289 / 2500) ^ (i - 1) * (((i : ℝ) - 1) / i) ^ (i - 1)) :=
        mul_le_mul_of_nonneg_left hp hA0
    _ ≤ (inp_ee * q * m / 3) * ((289 / 2500) ^ (i - 1) * (1 / 2)) := by
        apply mul_le_mul hA _ (mul_nonneg hP0 (pow_nonneg hq0 _)) (by positivity)
        exact mul_le_mul_of_nonneg_left hhalf hP0
    _ = (inp_ee * q * m / 6) * (289 / 2500) ^ (i - 1) := by ring

lemma inp_comb (C1 C2 r B X γ K ρ : ℝ) (hC1 : 0 ≤ C1) (hC2 : 0 < C2) (hγ : C1 ≤ γ * C2) (hγ0 : 0 ≤ γ)
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hX : 0 ≤ X) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hin : B ^ 2 * X ≤ K * ρ ^ 2) :
    C1 * r * B * (Real.sqrt X / C2) ≤ r * Real.sqrt (γ ^ 2 * K) * ρ := by
  have hS : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX
  have hS2 : Real.sqrt (γ ^ 2 * K) ^ 2 = γ ^ 2 * K := Real.sq_sqrt (by positivity)
  have hL0 : 0 ≤ C1 * r * B * (Real.sqrt X / C2) := by positivity
  have hR0 : 0 ≤ r * Real.sqrt (γ ^ 2 * K) * ρ := by positivity
  rw [← sq_le_sq₀ hL0 hR0]
  have hq : C1 / C2 ≤ γ := by rw [div_le_iff₀ hC2]; linarith
  have hq0 : 0 ≤ C1 / C2 := div_nonneg hC1 hC2.le
  have e1 : (C1 * r * B * (Real.sqrt X / C2)) ^ 2 = (C1 / C2) ^ 2 * r ^ 2 * (B ^ 2 * Real.sqrt X ^ 2) := by
    field_simp
  have e2 : (r * Real.sqrt (γ ^ 2 * K) * ρ) ^ 2 = γ ^ 2 * r ^ 2 * (K * ρ ^ 2) := by
    rw [mul_pow, mul_pow, hS2]; ring
  rw [e1, e2, hS]
  have h1 : (C1 / C2) ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ hq0 hq 2
  have h2 : 0 ≤ B ^ 2 * X := by positivity
  calc (C1 / C2) ^ 2 * r ^ 2 * (B ^ 2 * X) ≤ γ ^ 2 * r ^ 2 * (B ^ 2 * X) := by
        apply mul_le_mul_of_nonneg_right _ h2
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg r)
    _ ≤ γ ^ 2 * r ^ 2 * (K * ρ ^ 2) := mul_le_mul_of_nonneg_left hin (by positivity)

lemma inp_mid (m i : ℕ) (hm : 239 ≤ m) (hi3 : 3 ≤ i) (hi19 : i ≤ 19) (q r a : ℝ) (hq : 0 ≤ q)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha0 : 0 ≤ a)
    (ha : a ^ 2 ≤ (1 - r ^ 2) * (1 - 1 / (((m + 2 : ℕ) : ℝ))))
    (hρ : inp_ee * q * m ≤ Real.exp 1 * (289 / 2500) * ((m : ℝ) + 2 - 19)) :
    (((m + 2).choose i : ℕ) : ℝ) * r ^ i * a ^ (m + 2 - i) * inp_beta q m i ≤
      r * Real.sqrt ((119 / 100) ^ 2 * ((41 / 100) * (inp_ee * q * m / 6))) * (34 / 100) ^ (i - 1) := by
  have hee : 0 < inp_ee := by unfold inp_ee; norm_num
  have hmR : (239 : ℝ) ≤ m := by exact_mod_cast hm
  have hCm : (0 : ℝ) < ((m.choose i : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hX0 : 0 ≤ (inp_ee * q * m / i) ^ i := by positivity
  have hbeta : inp_beta q m i = Real.sqrt ((inp_ee * q * m / i) ^ i) / ((m.choose i : ℕ) : ℝ) := by
    unfold inp_beta
    rw [if_neg (by omega), Real.sqrt_div' _ (by positivity), Real.sqrt_sq hCm.le]
  rw [hbeta]
  have hri : r ^ i = r * r ^ (i - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hL : (((m + 2).choose i : ℕ) : ℝ) * r ^ i * a ^ (m + 2 - i) *
      (Real.sqrt ((inp_ee * q * m / i) ^ i) / ((m.choose i : ℕ) : ℝ)) =
      (((m + 2).choose i : ℕ) : ℝ) * r * (r ^ (i - 1) * a ^ (m + 2 - i)) *
      (Real.sqrt ((inp_ee * q * m / i) ^ i) / ((m.choose i : ℕ) : ℝ)) := by
    rw [hri]; ring
  rw [hL]
  have hγ := inp_gamma_le m i hm hi19 (119 / 100) (by nlinarith) (by norm_num)
  have hsq := inp_bterm_sq (m + 2) i (by omega) (by omega) r a ((inp_ee * q * m / i) ^ i) hr0 hr1 ha0 ha hX0
  have hkey := inp_key_mid m i hm hi3 hi19 q hq hρ
  have hon := inp_onem_pow m i hm (by omega)
  have hon' : (1 - 1 / (((m + 2 : ℕ) : ℝ))) ^ (m + 2 - i) ≤ 41 / 100 := by
    refine hon.trans ?_
    have hiR : (i : ℝ) ≤ 19 := by exact_mod_cast hi19
    have hiN : (i : ℝ) / (((m + 2 : ℕ) : ℝ)) ≤ 19 / 241 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast; nlinarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hc0 : 0 ≤ (1 - 1 / (((m + 2 : ℕ) : ℝ))) ^ (m + 2 - i) := by
    apply pow_nonneg
    have : 1 / (((m + 2 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by push_cast; linarith)]; push_cast; linarith
    linarith
  have hin : (r ^ (i - 1) * a ^ (m + 2 - i)) ^ 2 * (inp_ee * q * m / i) ^ i ≤
      ((41 / 100) * (inp_ee * q * m / 6)) * ((34 / 100) ^ (i - 1)) ^ 2 := by
    refine hsq.trans ?_
    have h34 : ((34 / 100 : ℝ) ^ (i - 1)) ^ 2 = (289 / 2500) ^ (i - 1) := by
      rw [← pow_mul, mul_comm (i - 1) 2, pow_mul]; norm_num
    rw [h34]
    calc (inp_ee * q * m / i) ^ i * (((i : ℝ) - 1) / (Real.exp 1 * ((((m + 2 : ℕ) : ℝ)) - i))) ^ (i - 1) *
          (1 - 1 / (((m + 2 : ℕ) : ℝ))) ^ (m + 2 - i)
        ≤ ((inp_ee * q * m / 6) * (289 / 2500) ^ (i - 1)) * (41 / 100) :=
          mul_le_mul hkey hon' hc0 (by positivity)
      _ = 41 / 100 * (inp_ee * q * m / 6) * (289 / 2500) ^ (i - 1) := by ring
  exact inp_comb _ _ r _ _ _ _ _ (by positivity) hCm hγ (by norm_num) hr0 (by positivity) hX0
    (by positivity) (by positivity) hin

lemma inp_gamma_half (m i : ℕ) (hi : 2 * i ≤ m) :
    (((m + 2).choose i : ℕ) : ℝ) ≤ 4 * ((m.choose i : ℕ) : ℝ) := by
  have hrat := inp_choose_ratio m i (by omega)
  have hiR : 2 * (i : ℝ) ≤ m := by exact_mod_cast hi
  have hCm : (0 : ℝ) < ((m.choose i : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hCN : (0 : ℝ) ≤ (((m + 2).choose i : ℕ) : ℝ) := by positivity
  have h1 : ((m : ℝ) + 1) * ((m : ℝ) + 2) ≤ 4 * (((m : ℝ) + 1 - i) * ((m : ℝ) + 2 - i)) := by nlinarith
  have hpos : (0 : ℝ) < ((m : ℝ) + 1 - i) * ((m : ℝ) + 2 - i) := by
    have : (0 : ℝ) < (m : ℝ) + 1 - i := by linarith
    have : (0 : ℝ) < (m : ℝ) + 2 - i := by linarith
    positivity
  rw [← mul_le_mul_iff_of_pos_right hpos, hrat]
  nlinarith

lemma inp_high (m i : ℕ) (hm : 239 ≤ m) (hi20 : 20 ≤ i) (hi : 2 * i ≤ m) (q r a : ℝ) (hq : 0 ≤ q)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha0 : 0 ≤ a)
    (ha : a ^ 2 ≤ (1 - r ^ 2) * (1 - 1 / (((m + 2 : ℕ) : ℝ))))
    (hρ : 2 * inp_ee * q ≤ Real.exp 1 * (2209 / 10000)) :
    (((m + 2).choose i : ℕ) : ℝ) * r ^ i * a ^ (m + 2 - i) * inp_beta q m i ≤
      r * Real.sqrt (4 ^ 2 * (inp_ee * q * m / 20)) * (47 / 100) ^ (i - 1) := by
  have hee : 0 < inp_ee := by unfold inp_ee; norm_num
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hmR : (239 : ℝ) ≤ m := by exact_mod_cast hm
  have hiR : 2 * (i : ℝ) ≤ m := by exact_mod_cast hi
  have hiR20 : (20 : ℝ) ≤ i := by exact_mod_cast hi20
  have hCm : (0 : ℝ) < ((m.choose i : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hX0 : 0 ≤ (inp_ee * q * m / i) ^ i := by positivity
  have hbeta : inp_beta q m i = Real.sqrt ((inp_ee * q * m / i) ^ i) / ((m.choose i : ℕ) : ℝ) := by
    unfold inp_beta
    rw [if_neg (by omega), Real.sqrt_div' _ (by positivity), Real.sqrt_sq hCm.le]
  rw [hbeta]
  have hri : r ^ i = r * r ^ (i - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hL : (((m + 2).choose i : ℕ) : ℝ) * r ^ i * a ^ (m + 2 - i) *
      (Real.sqrt ((inp_ee * q * m / i) ^ i) / ((m.choose i : ℕ) : ℝ)) =
      (((m + 2).choose i : ℕ) : ℝ) * r * (r ^ (i - 1) * a ^ (m + 2 - i)) *
      (Real.sqrt ((inp_ee * q * m / i) ^ i) / ((m.choose i : ℕ) : ℝ)) := by
    rw [hri]; ring
  rw [hL]
  have hγ := inp_gamma_half m i hi
  have hsq := inp_bterm_sq (m + 2) i (by omega) (by omega) r a ((inp_ee * q * m / i) ^ i) hr0 hr1 ha0 ha hX0
  have hNR : (((m + 2 : ℕ) : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  have hNi : (0 : ℝ) < (((m + 2 : ℕ) : ℝ)) - i := by rw [hNR]; linarith
  have hc0 : 0 ≤ (1 - 1 / (((m + 2 : ℕ) : ℝ))) ^ (m + 2 - i) := by
    apply pow_nonneg
    have : 1 / (((m + 2 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by push_cast; linarith)]; push_cast; linarith
    linarith
  have hc1 : (1 - 1 / (((m + 2 : ℕ) : ℝ))) ^ (m + 2 - i) ≤ 1 := by
    apply pow_le_one₀
    · have : 1 / (((m + 2 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by push_cast; linarith)]; push_cast; linarith
      linarith
    · have : 0 ≤ 1 / (((m + 2 : ℕ) : ℝ)) := by positivity
      linarith
  have hi0 : (0 : ℝ) < i := by linarith
  have hbase : (inp_ee * q * m / i) * (((i : ℝ) - 1) / (Real.exp 1 * ((((m + 2 : ℕ) : ℝ)) - i))) ≤
      2209 / 10000 := by
    have h1 : (inp_ee * q * m / i) * (((i : ℝ) - 1) / (Real.exp 1 * ((((m + 2 : ℕ) : ℝ)) - i))) ≤
        inp_ee * q * m / (Real.exp 1 * ((((m + 2 : ℕ) : ℝ)) - i)) := by
      rw [show (inp_ee * q * m / i) * (((i : ℝ) - 1) / (Real.exp 1 * ((((m + 2 : ℕ) : ℝ)) - i))) =
          (inp_ee * q * m / (Real.exp 1 * ((((m + 2 : ℕ) : ℝ)) - i))) * (((i : ℝ) - 1) / i) by field_simp]
      have h01 : ((i : ℝ) - 1) / i ≤ 1 := by rw [div_le_one hi0]; linarith
      have : 0 ≤ inp_ee * q * m / (Real.exp 1 * ((((m + 2 : ℕ) : ℝ)) - i)) := by
        apply div_nonneg (by positivity) (mul_pos he hNi).le
      nlinarith
    refine h1.trans ?_
    rw [div_le_iff₀ (mul_pos he hNi), hNR]
    have hm2 : (m : ℝ) ≤ 2 * ((m : ℝ) + 2 - i) := by linarith
    have : inp_ee * q * m ≤ inp_ee * q * (2 * ((m : ℝ) + 2 - i)) :=
      mul_le_mul_of_nonneg_left hm2 (by positivity)
    nlinarith
  have hb0 : 0 ≤ (inp_ee * q * m / i) * (((i : ℝ) - 1) / (Real.exp 1 * ((((m + 2 : ℕ) : ℝ)) - i))) := by
    apply mul_nonneg (by positivity)
    apply div_nonneg (by linarith) (mul_pos he hNi).le
  have hp := pow_le_pow_left₀ hb0 hbase (i - 1)
  have hkey : (inp_ee * q * m / i) ^ i * (((i : ℝ) - 1) / (Real.exp 1 * ((((m + 2 : ℕ) : ℝ)) - i))) ^ (i - 1) ≤
      (inp_ee * q * m / 20) * (2209 / 10000) ^ (i - 1) := by
    have hXs : (inp_ee * q * m / i) ^ i = (inp_ee * q * m / i) * (inp_ee * q * m / i) ^ (i - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hXs, mul_assoc, ← mul_pow]
    have hA : (inp_ee * q * m / i) ≤ inp_ee * q * m / 20 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hiR20
    exact mul_le_mul hA hp (by positivity) (by positivity)
  have h47 : ((47 / 100 : ℝ) ^ (i - 1)) ^ 2 = (2209 / 10000) ^ (i - 1) := by
    rw [← pow_mul, mul_comm (i - 1) 2, pow_mul]; norm_num
  have hin : (r ^ (i - 1) * a ^ (m + 2 - i)) ^ 2 * (inp_ee * q * m / i) ^ i ≤
      (inp_ee * q * m / 20) * ((47 / 100) ^ (i - 1)) ^ 2 := by
    refine hsq.trans ?_
    rw [h47]
    have hk0 : 0 ≤ (inp_ee * q * m / i) ^ i * (((i : ℝ) - 1) / (Real.exp 1 * ((((m + 2 : ℕ) : ℝ)) - i))) ^ (i - 1) := by
      apply mul_nonneg hX0 (pow_nonneg (div_nonneg (by linarith) (mul_pos he hNi).le) _)
    calc (inp_ee * q * m / i) ^ i * (((i : ℝ) - 1) / (Real.exp 1 * ((((m + 2 : ℕ) : ℝ)) - i))) ^ (i - 1) *
          (1 - 1 / (((m + 2 : ℕ) : ℝ))) ^ (m + 2 - i)
        ≤ ((inp_ee * q * m / i) ^ i * (((i : ℝ) - 1) / (Real.exp 1 * ((((m + 2 : ℕ) : ℝ)) - i))) ^ (i - 1)) * 1 :=
          mul_le_mul_of_nonneg_left hc1 hk0
      _ ≤ (inp_ee * q * m / 20) * (2209 / 10000) ^ (i - 1) := by rw [mul_one]; exact hkey
  exact inp_comb _ _ r _ _ _ _ _ (by positivity) hCm hγ (by norm_num) hr0 (by positivity) hX0
    (by positivity) (by positivity) hin

lemma inp_two (m : ℕ) (hm : 239 ≤ m) (q r a : ℝ) (hq : 0 ≤ q)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha0 : 0 ≤ a)
    (ha : a ^ 2 ≤ (1 - r ^ 2) * (1 - 1 / (((m + 2 : ℕ) : ℝ)))) :
    (((m + 2).choose 2 : ℕ) : ℝ) * r ^ 2 * a ^ (m + 2 - 2) * inp_beta q m 2 ≤
      r * ((((m + 2).choose 2 : ℕ) : ℝ) * (q / ((m : ℝ) - 1))) *
        Real.sqrt (38 / 100 / (Real.exp 1 * m)) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hmR : (239 : ℝ) ≤ m := by exact_mod_cast hm
  have hbeta : inp_beta q m 2 = q / ((m : ℝ) - 1) := by unfold inp_beta; simp
  rw [hbeta]
  have hsq := inp_bterm_sq (m + 2) 2 le_rfl (by omega) r a 1 hr0 hr1 ha0 ha zero_le_one
  have hon := inp_onem_pow m 2 hm (by omega)
  have hNR : (((m + 2 : ℕ) : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  have hon' : (1 - 1 / (((m + 2 : ℕ) : ℝ))) ^ (m + 2 - 2) ≤ 38 / 100 := by
    refine hon.trans ?_
    have hiN : ((2 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ)) ≤ 2 / 241 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast; nlinarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hB : (r ^ (2 - 1) * a ^ (m + 2 - 2)) ^ 2 ≤ 38 / 100 / (Real.exp 1 * m) := by
    have h := hsq
    rw [mul_one, one_mul] at h
    refine h.trans ?_
    have e1 : (((2 : ℕ) : ℝ) - 1) / (Real.exp 1 * ((((m + 2 : ℕ) : ℝ)) - (2 : ℕ))) = 1 / (Real.exp 1 * m) := by
      push_cast; ring_nf
    rw [e1, pow_one]
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have hc0 : 0 ≤ (1 - 1 / (((m + 2 : ℕ) : ℝ))) ^ (m + 2 - 2) := by
      apply pow_nonneg
      have : 1 / (((m + 2 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by push_cast; linarith)]; push_cast; linarith
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hon' (mul_pos he (by linarith : (0 : ℝ) < m)).le]
  have hB0 : 0 ≤ r ^ (2 - 1) * a ^ (m + 2 - 2) := by positivity
  have hBs : r ^ (2 - 1) * a ^ (m + 2 - 2) ≤ Real.sqrt (38 / 100 / (Real.exp 1 * m)) :=
    Real.le_sqrt_of_sq_le hB
  have hC : 0 ≤ (((m + 2).choose 2 : ℕ) : ℝ) * (q / ((m : ℝ) - 1)) := by
    apply mul_nonneg (by positivity) (div_nonneg hq (by linarith))
  calc (((m + 2).choose 2 : ℕ) : ℝ) * r ^ 2 * a ^ (m + 2 - 2) * (q / ((m : ℝ) - 1))
      = r * ((((m + 2).choose 2 : ℕ) : ℝ) * (q / ((m : ℝ) - 1))) * (r ^ (2 - 1) * a ^ (m + 2 - 2)) := by ring
    _ ≤ r * ((((m + 2).choose 2 : ℕ) : ℝ) * (q / ((m : ℝ) - 1))) * Real.sqrt (38 / 100 / (Real.exp 1 * m)) :=
        mul_le_mul_of_nonneg_left hBs (mul_nonneg hr0 hC)

lemma inp_tail_const (n : ℕ) (hn : 120 ≤ n) :
    (2 * (n : ℝ)) * (2 * (n : ℝ) + 1) * (77 / 100 : ℝ) ^ n ≤ 1 / 100000000 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : ((77 : ℝ) / 100) ^ 120 = (((77 : ℝ) / 100) ^ 8) ^ 15 := by rw [← pow_mul]
    rw [h]
    have h8 : ((77 : ℝ) / 100) ^ 8 ≤ 125 / 1000 := by norm_num
    have h15 : (((77 : ℝ) / 100) ^ 8) ^ 15 ≤ (125 / 1000) ^ 15 :=
      pow_le_pow_left₀ (by positivity) h8 15
    push_cast
    nlinarith [h15]
  | succ n hn ih =>
    have hnR : (120 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at ih ⊢
    have hp : (0 : ℝ) ≤ (77 / 100 : ℝ) ^ n := by positivity
    have hstep : (2 * ((n : ℝ) + 1)) * (2 * ((n : ℝ) + 1) + 1) * (77 / 100) ≤
        (2 * (n : ℝ)) * (2 * (n : ℝ) + 1) := by nlinarith
    calc (2 * ((n : ℝ) + 1)) * (2 * ((n : ℝ) + 1) + 1) * (77 / 100) ^ (n + 1)
        = ((2 * ((n : ℝ) + 1)) * (2 * ((n : ℝ) + 1) + 1) * (77 / 100)) * (77 / 100) ^ n := by
          rw [pow_succ]; ring
      _ ≤ ((2 * (n : ℝ)) * (2 * (n : ℝ) + 1)) * (77 / 100) ^ n :=
          mul_le_mul_of_nonneg_right hstep hp
      _ ≤ 1 / 100000000 := ih

lemma inp_tail (m : ℕ) (hm : 239 ≤ m) (q r : ℝ) (hq : 0 ≤ q) (hq2 : 2 * inp_ee * q ≤ 59 / 100)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (E T : ℕ → ℝ) (hE0 : ∀ k, 0 ≤ E k) (hT0 : ∀ k, 0 ≤ T k)
    (hEk : ∀ k, 3 ≤ k → k ≤ m → E k ^ 2 ≤ (inp_ee * q * m / k) ^ k)
    (hTs : ∀ k, T k ≤ (((m + 2 : ℕ) : ℝ)) * r ^ k / (((k : ℝ) + 1) * ((k : ℝ) + 2))) :
    ((m : ℝ) + 1) * r ^ 2 * Finset.sum (Finset.Icc (m / 2 + 1) m) (fun k => E k * T k) ≤
      1 / 20000000 := by
  have hee : 0 < inp_ee := by unfold inp_ee; norm_num
  have hmR : (239 : ℝ) ≤ m := by exact_mod_cast hm
  have hterm : ∀ k ∈ Finset.Icc (m / 2 + 1) m, E k * T k ≤ ((m : ℝ) + 2) * (77 / 100) ^ k := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hk3 : 3 ≤ k := by omega
    have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hmk : (m : ℝ) ≤ 2 * k := by
      have : m ≤ 2 * k := by omega
      exact_mod_cast this
    have hT : T k ≤ ((m : ℝ) + 2) * r ^ k := by
      refine (hTs k).trans ?_
      push_cast
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) := by nlinarith
      have h2 : 0 ≤ ((m : ℝ) + 2) * r ^ k := by positivity
      nlinarith
    have hEr : (E k * r ^ k) ^ 2 ≤ ((77 / 100 : ℝ) ^ k) ^ 2 := by
      have h := hEk k hk3 hk2
      have hb : inp_ee * q * m / k * r ^ 2 ≤ 5929 / 10000 := by
        have h1 : inp_ee * q * m / k ≤ 2 * inp_ee * q := by
          rw [div_le_iff₀ hkR]
          have := mul_le_mul_of_nonneg_left hmk (by positivity : 0 ≤ inp_ee * q)
          linarith
        have h2 : r ^ 2 ≤ 1 := by nlinarith
        have h3 : 0 ≤ inp_ee * q * m / k := by positivity
        nlinarith
      have hb0 : 0 ≤ inp_ee * q * m / k * r ^ 2 := by positivity
      calc (E k * r ^ k) ^ 2 = E k ^ 2 * (r ^ 2) ^ k := by ring
        _ ≤ (inp_ee * q * m / k) ^ k * (r ^ 2) ^ k := mul_le_mul_of_nonneg_right h (by positivity)
        _ = (inp_ee * q * m / k * r ^ 2) ^ k := by rw [mul_pow]
        _ ≤ (5929 / 10000) ^ k := pow_le_pow_left₀ hb0 hb k
        _ = ((77 / 100 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hEr' : E k * r ^ k ≤ (77 / 100 : ℝ) ^ k :=
      (sq_le_sq₀ (mul_nonneg (hE0 k) (pow_nonneg hr0 k)) (by positivity)).mp hEr
    calc E k * T k ≤ E k * (((m : ℝ) + 2) * r ^ k) := mul_le_mul_of_nonneg_left hT (hE0 k)
      _ = ((m : ℝ) + 2) * (E k * r ^ k) := by ring
      _ ≤ ((m : ℝ) + 2) * (77 / 100) ^ k := mul_le_mul_of_nonneg_left hEr' (by positivity)
  have hsum : Finset.sum (Finset.Icc (m / 2 + 1) m) (fun k => E k * T k) ≤
      ((m : ℝ) + 2) * ((77 / 100 : ℝ) ^ (m / 2 + 1) / (1 - 77 / 100)) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hset : Finset.Icc (m / 2 + 1) m ⊆ Finset.Ico (m / 2 + 1) (m + 1) := by
      intro k hk; simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢; omega
    calc Finset.sum (Finset.Icc (m / 2 + 1) m) (fun k => (77 / 100 : ℝ) ^ k)
        ≤ Finset.sum (Finset.Ico (m / 2 + 1) (m + 1)) (fun k => (77 / 100 : ℝ) ^ k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hset (fun k _ _ => by positivity)
      _ ≤ (77 / 100 : ℝ) ^ (m / 2 + 1) / (1 - 77 / 100) :=
          geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
  have hc := inp_tail_const (m / 2 + 1) (by omega)
  have hm1 : (m : ℝ) + 1 ≤ 2 * (((m / 2 + 1 : ℕ) : ℝ)) := by
    have : m + 1 ≤ 2 * (m / 2 + 1) := by omega
    exact_mod_cast this
  have hm2 : (m : ℝ) + 2 ≤ 2 * (((m / 2 + 1 : ℕ) : ℝ)) + 1 := by
    have : m + 2 ≤ 2 * (m / 2 + 1) + 1 := by omega
    exact_mod_cast this
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hS0 : 0 ≤ Finset.sum (Finset.Icc (m / 2 + 1) m) (fun k => E k * T k) :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (hE0 k) (hT0 k))
  have hp0 : (0 : ℝ) ≤ (77 / 100 : ℝ) ^ (m / 2 + 1) := by positivity
  calc ((m : ℝ) + 1) * r ^ 2 * Finset.sum (Finset.Icc (m / 2 + 1) m) (fun k => E k * T k)
      ≤ ((m : ℝ) + 1) * 1 * (((m : ℝ) + 2) * ((77 / 100 : ℝ) ^ (m / 2 + 1) / (1 - 77 / 100))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hr2 (by positivity)) hsum hS0 (by positivity)
    _ = ((m : ℝ) + 1) * ((m : ℝ) + 2) * (77 / 100 : ℝ) ^ (m / 2 + 1) * (100 / 23) := by ring
    _ ≤ (2 * (((m / 2 + 1 : ℕ) : ℝ))) * (2 * (((m / 2 + 1 : ℕ) : ℝ)) + 1) * (77 / 100 : ℝ) ^ (m / 2 + 1) * (100 / 23) := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        apply mul_le_mul_of_nonneg_right _ hp0
        exact mul_le_mul hm1 hm2 (by positivity) (by positivity)
    _ ≤ (1 / 100000000) * (100 / 23) := mul_le_mul_of_nonneg_right hc (by norm_num)
    _ ≤ 1 / 20000000 := by norm_num


end inp_helpers_a

end DualsmaleTOC
