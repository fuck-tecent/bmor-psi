import Mathlib
import Mathlib.Analysis.Fourier.AddCircle
open Finset

lemma n03dTriangleSwap (N : ℕ) (h : ℕ → ℕ → ℂ) :
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), h a b) =
      ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), h b a := by
  have hs (a : ℕ) : Icc 1 (N-a) = (Icc 1 N).filter (fun b => a+b ≤ N) := by
    ext b
    simp only [mem_Icc, mem_filter]
    omega
  simp_rw [hs, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [Nat.add_comm]

lemma n03dExpand (N : ℕ) (f Λ d : ℕ → ℝ) :
    (((∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), (f a + Λ a*d a)*(f b+Λ b*d b)) -
      (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), f a*f b) : ℝ) : ℂ) =
    2 * (∑ a ∈ Icc 1 N, (Λ a : ℂ) * (d a : ℂ) *
      ∑ b ∈ Icc 1 (N-a), (f b : ℂ)) +
    ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a),
      (Λ a : ℂ)*(Λ b : ℂ)*(d a : ℂ)*(d b : ℂ) := by
  have hp (a b : ℕ) : ((f a : ℂ)+(Λ a : ℂ)*(d a : ℂ)) *
      ((f b : ℂ)+(Λ b : ℂ)*(d b : ℂ)) =
      (f a : ℂ)*(f b : ℂ) + (Λ a : ℂ)*(d a : ℂ)*(f b : ℂ) +
      (Λ b : ℂ)*(d b : ℂ)*(f a : ℂ) +
      (Λ a : ℂ)*(Λ b : ℂ)*(d a : ℂ)*(d b : ℂ) := by ring
  push_cast
  simp_rw [hp, sum_add_distrib]
  have hswap := n03dTriangleSwap N (fun a b => (Λ b : ℂ)*(d b : ℂ)*(f a : ℂ))
  rw [hswap]
  simp_rw [← mul_sum]
  ring


open MeasureTheory AddCircle Set
open scoped InnerProductSpace ComplexConjugate

-- 卷积引理复用官方已验收 N03c 的证明（origin/main: 1faa025e0）。
lemma n03dConvolution : (∀ (f g : ℝ → ℂ),
  Function.Periodic f 1 → Function.Periodic g 1 →
  MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc 0 1)) →
  MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Ioc 0 1)) →
  let fhat : (ℝ → ℂ) → ℤ → ℂ := fun h k =>
    ∫ x in (0 : ℝ)..1,
      h x * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))
  Summable (fun k : ℤ => ‖fhat f k * fhat g (2 - k)‖) ∧
  fhat (fun x => f x * g x) 2 = ∑' k : ℤ, fhat f k * fhat g (2 - k)) := by
  intro f g _ _ hf hg fhat
  have coeff (h : ℝ → ℂ) (k : ℤ) :
      fhat h k = fourierCoeff (liftIoc (1 : ℝ) 0 h) k := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, div_one, one_smul]
    dsimp only [fhat]
    rw [intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [liftIoc_coe_apply (by simpa using hx : x ∈ Ioc (0 : ℝ) (0 + 1)),
      smul_eq_mul, fourier_coe_apply, mul_comm (h x)]
    congr 2
    push_cast
    ring
  let F := liftIoc (1 : ℝ) 0 f
  let G := liftIoc (1 : ℝ) 0 g
  have hF : MemLp F 2 haarAddCircle := by
    apply MemLp.haarAddCircle
    apply MemLp.memLp_liftIoc
    simpa using hf
  have hG : MemLp G 2 haarAddCircle := by
    apply MemLp.haarAddCircle
    apply MemLp.memLp_liftIoc
    simpa using hg
  let W := fun z : AddCircle (1 : ℝ) => fourier (-2) z * G z
  have hW : MemLp W 2 haarAddCircle := by
    apply hG.of_le
    · exact (map_continuous (fourier (-2))).aestronglyMeasurable.mul hG.aestronglyMeasurable
    · refine ae_of_all _ fun z => ?_
      dsimp only [W]
      rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
  let X := hW.star.toLp
  let Y := hF.toLp
  have hx : ∀ᵐ z ∂haarAddCircle, conj (X z) = fourier (-2) z * G z := by
    filter_upwards [hW.star.coeFn_toLp] with z hz
    change X z = conj (W z) at hz
    rw [hz, starRingEnd_self_apply]
  have left (k : ℤ) : ⟪X, fourierBasis k⟫_ℂ = fhat g (2 - k) := by
    rw [coeff, L2.inner_def, coe_fourierBasis, fourierCoeff]
    apply integral_congr_ae
    filter_upwards [hx, coeFn_fourierLp 2 k] with z hz hzk
    rw [RCLike.inner_apply', hz, hzk, smul_eq_mul,
      show -(2 - k) = -2 + k by ring, fourier_add]
    change fourier (-2) z * G z * fourier k z = fourier (-2) z * fourier k z * G z
    ring
  have right (k : ℤ) : ⟪fourierBasis k, Y⟫_ℂ = fhat f k := by
    rw [← fourierBasis.repr_apply_apply, fourierBasis_repr, coeff]
    exact congrFun (fourierCoeff_congr_ae hF.coeFn_toLp) k
  have total : ⟪X, Y⟫_ℂ = fhat (fun x => f x * g x) 2 := by
    rw [coeff, L2.inner_def, fourierCoeff]
    apply integral_congr_ae
    filter_upwards [hx, hF.coeFn_toLp] with z hz hfz
    change Y z = F z at hfz
    rw [RCLike.inner_apply', hz, hfz, smul_eq_mul]
    change fourier (-2) z * G z * F z = fourier (-2) z * (F z * G z)
    ring
  have hs := fourierBasis.hasSum_inner_mul_inner X Y
  rw [total] at hs
  have result : HasSum (fun k : ℤ => fhat f k * fhat g (2 - k))
      (fhat (fun x => f x * g x) 2) := by
    apply hs.congr_fun
    intro k
    rw [left, right, mul_comm]
  exact ⟨result.summable.norm, result.tsum_eq.symm⟩

lemma n03dWeightedIntegrable (D : ℝ → ℂ)
    (hD : IntegrableOn D (Ioc 0 1) volume) :
    IntervalIntegrable (fun c => D c * Complex.exp (-4 * Real.pi * Complex.I * (c : ℂ))) volume 0 1 := by
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hD).mul_continuousOn (by fun_prop)

lemma n03dFiniteFourier (N : ℕ) (f lam : ℕ → ℂ) (D : ℕ → ℝ → ℂ)
    (hp : ∀ a, Function.Periodic (D a) 1)
    (hD : ∀ a, MemLp (D a) 2 (volume.restrict (Ioc 0 1))) :
    let H : ℕ → ℤ → ℂ := fun a k => ∫ c in (0 : ℝ)..1,
      D a c * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (c : ℂ))
    (∫ c in (0 : ℝ)..1,
      (2 * (∑ a ∈ Finset.Icc 1 N, lam a * (∑ b ∈ Finset.Icc 1 (N-a), f b) * D a c) +
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a), lam a*lam b*(D a c*D b c)) *
      Complex.exp (-4 * Real.pi * Complex.I * (c : ℂ))) =
    2 * (∑ a ∈ Finset.Icc 1 N, lam a * (∑ b ∈ Finset.Icc 1 (N-a), f b) * H a 2) +
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a), lam a*lam b* ∑' k : ℤ, H a k*H b (2-k) := by
  intro H
  let e : ℝ → ℂ := fun c => Complex.exp (-4 * Real.pi * Complex.I * (c : ℂ))
  have hphase (c : ℝ) : Complex.exp (-2 * Real.pi * Complex.I * (2 : ℂ) * (c : ℂ)) = e c := by
    dsimp only [e]
    congr 1
    ring
  have hcoef (a : ℕ) : (∫ c in (0 : ℝ)..1, D a c * e c) = H a 2 := by
    dsimp only [H]
    simp only [Int.cast_ofNat, hphase]
  have hprod (a b : ℕ) : (∫ c in (0 : ℝ)..1, (D a c * D b c) * e c) =
      ∑' k : ℤ, H a k*H b (2-k) := by
    have ht := (n03dConvolution (D a) (D b) (hp a) (hp b) (hD a) (hD b)).2
    change (∫ c in (0 : ℝ)..1, (D a c * D b c) *
      Complex.exp (-2 * Real.pi * Complex.I * (2 : ℂ) * (c : ℂ))) = _ at ht
    simpa only [hphase] using ht
  have hlin (a : ℕ) : IntervalIntegrable (fun c =>
      (lam a * (∑ b ∈ Finset.Icc 1 (N-a), f b)) * (D a c * e c)) volume 0 1 :=
    (n03dWeightedIntegrable (D a) ((hD a).integrable (by norm_num))).const_mul _
  have hquad (a b : ℕ) : IntervalIntegrable (fun c =>
      (lam a * lam b) * ((D a c * D b c) * e c)) volume 0 1 :=
    (n03dWeightedIntegrable (fun c => D a c * D b c) ((hD a).integrable_mul (hD b))).const_mul _
  have hlinSum : IntervalIntegrable (fun c => ∑ a ∈ Finset.Icc 1 N,
      (lam a * (∑ b ∈ Finset.Icc 1 (N-a), f b)) * (D a c * e c)) volume 0 1 := by
    convert IntervalIntegrable.sum (Finset.Icc 1 N) (fun a _ => hlin a) using 1
    ext c
    simp
  have hquadSum : IntervalIntegrable (fun c => ∑ a ∈ Finset.Icc 1 N,
      ∑ b ∈ Finset.Icc 1 (N-a), (lam a * lam b) * ((D a c * D b c) * e c)) volume 0 1 := by
    convert IntervalIntegrable.sum (Finset.Icc 1 N) (fun a _ =>
      IntervalIntegrable.sum (Finset.Icc 1 (N-a)) (fun b _ => hquad a b)) using 1
    ext c
    simp
  have hpoint (c : ℝ) :
      (2 * (∑ a ∈ Finset.Icc 1 N, lam a * (∑ b ∈ Finset.Icc 1 (N-a), f b) * D a c) +
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a), lam a*lam b*(D a c*D b c)) * e c =
      2 * (∑ a ∈ Finset.Icc 1 N, (lam a * (∑ b ∈ Finset.Icc 1 (N-a), f b)) * (D a c * e c)) +
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a), (lam a * lam b) * ((D a c * D b c) * e c) := by
    simp only [add_mul, Finset.sum_mul, mul_assoc]
  change (∫ c in (0 : ℝ)..1, _ * e c) = _
  simp_rw [hpoint]
  rw [intervalIntegral.integral_add (hlinSum.const_mul 2) hquadSum,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun a _ => hlin a),
    intervalIntegral.integral_finsetSum (fun a _ => by
      convert IntervalIntegrable.sum (Finset.Icc 1 (N-a)) (fun b _ => hquad a b) using 1
      ext c
      simp)]
  simp_rw [intervalIntegral.integral_finsetSum (fun b _ => hquad _ b),
    intervalIntegral.integral_const_mul, hcoef, hprod]

set_option maxHeartbeats 2000000 in
theorem Conjectures.TriangleLogSaving.N03d : (∀ (N : ℕ) (x0 : ℝ) (Λ : ℕ → ℝ) (δ : ℝ → ℕ → ℝ),
  0 < x0 →
  (∀ a : ℕ, Function.Periodic (fun c : ℝ => δ c a) 1) →
  (∀ a : ℕ, MeasureTheory.MemLp (fun c : ℝ => (δ c a : ℂ)) 2
    (MeasureTheory.volume.restrict (Set.Ioc 0 1))) →
  (∀ a : ℕ, (a : ℝ) < x0 → ∀ c : ℝ, δ c a = 0) →
  let f : ℕ → ℝ := fun a => Λ a - 1
  let E : ℕ → ℝ := fun n => ∑ b ∈ Finset.Icc 1 n, f b
  let Sbase : ℝ := ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), f a * f b
  let SW : ℝ → ℝ := fun c =>
    ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a),
      (f a + Λ a * δ c a) * (f b + Λ b * δ c b)
  let δhat : ℕ → ℤ → ℂ := fun a k =>
    ∫ c in (0 : ℝ)..1,
      (δ c a : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (c : ℂ))
  let F2 : ℂ :=
    ∫ c in (0 : ℝ)..1,
      ((SW c - Sbase : ℝ) : ℂ) *
        Complex.exp (-4 * Real.pi * Complex.I * (c : ℂ))
  F2 =
    2 * (∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => x0 ≤ (a : ℝ)),
          (Λ a : ℂ) * δhat a 2 * (E (N - a) : ℂ)) +
    ∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => x0 ≤ (a : ℝ)),
      ∑ b ∈ (Finset.Icc 1 (N - a)).filter (fun b : ℕ => x0 ≤ (b : ℝ)),
        (Λ a : ℂ) * (Λ b : ℂ) * ∑' k : ℤ, δhat a k * δhat b (2 - k)) := by
  intro N x0 Λ δ hx0 hper hLp hzero f E Sbase SW δhat F2
  have hpC (a : ℕ) : Function.Periodic (fun c => (δ c a : ℂ)) 1 := by
    intro c
    change (δ (c+1) a : ℂ) = (δ c a : ℂ)
    exact_mod_cast hper a c
  have he (c : ℝ) : ((SW c - Sbase : ℝ) : ℂ) =
      2 * (∑ a ∈ Finset.Icc 1 N, (Λ a : ℂ) * (E (N-a) : ℂ) * (δ c a : ℂ)) +
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a),
        (Λ a : ℂ)*(Λ b : ℂ)*((δ c a : ℂ)*(δ c b : ℂ)) := by
    dsimp only [SW, Sbase]
    rw [n03dExpand]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro a _
      dsimp only [E]
      push_cast
      ring
    · apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
  have hEc (a : ℕ) : (E (N-a) : ℂ) = ∑ b ∈ Finset.Icc 1 (N-a), (f b : ℂ) := by
    dsimp only [E]
    push_cast
    rfl
  have ht := n03dFiniteFourier N (fun a => (f a : ℂ)) (fun a => (Λ a : ℂ))
    (fun a c => (δ c a : ℂ)) hpC hLp
  change (∫ c in (0 : ℝ)..1,
    (2 * (∑ a ∈ Finset.Icc 1 N, (Λ a : ℂ) * (∑ b ∈ Finset.Icc 1 (N-a), (f b : ℂ)) * (δ c a : ℂ)) +
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a),
        (Λ a : ℂ)*(Λ b : ℂ)*((δ c a : ℂ)*(δ c b : ℂ))) *
    Complex.exp (-4 * Real.pi * Complex.I * (c : ℂ))) =
    2 * (∑ a ∈ Finset.Icc 1 N, (Λ a : ℂ) * (∑ b ∈ Finset.Icc 1 (N-a), (f b : ℂ)) * δhat a 2) +
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a),
        (Λ a : ℂ)*(Λ b : ℂ)*∑' k : ℤ, δhat a k*δhat b (2-k) at ht
  have htotal : F2 = 2 * (∑ a ∈ Finset.Icc 1 N, (Λ a : ℂ)*δhat a 2*(E (N-a) : ℂ)) +
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a),
        (Λ a : ℂ)*(Λ b : ℂ)*∑' k : ℤ, δhat a k*δhat b (2-k) := by
    calc
      _ = (∫ c in (0 : ℝ)..1,
        (2 * (∑ a ∈ Finset.Icc 1 N, (Λ a : ℂ) * (∑ b ∈ Finset.Icc 1 (N-a), (f b : ℂ)) * (δ c a : ℂ)) +
          ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a),
            (Λ a : ℂ)*(Λ b : ℂ)*((δ c a : ℂ)*(δ c b : ℂ))) *
        Complex.exp (-4 * Real.pi * Complex.I * (c : ℂ))) := by
        apply intervalIntegral.integral_congr
        intro c _
        dsimp only
        rw [he]
        simp only [hEc]
      _ = _ := ht
      _ = _ := by
        congr 1
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        rw [hEc]
        ring
  have hz (a : ℕ) (ha : (a : ℝ) < x0) (k : ℤ) : δhat a k = 0 := by
    dsimp only [δhat]
    simp only [hzero a ha, Complex.ofReal_zero, zero_mul, intervalIntegral.integral_zero]
  rw [htotal]
  congr 1
  · congr 1
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : x0 ≤ (a : ℝ)
    · simp only [ha, ite_true]
    · simp only [ha, ite_false, hz a (lt_of_not_ge ha), mul_zero, zero_mul]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : x0 ≤ (a : ℝ)
    · simp only [ha, ite_true]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : x0 ≤ (b : ℝ)
      · simp only [hb, ite_true]
      · simp only [hb, ite_false, hz b (lt_of_not_ge hb), mul_zero, tsum_zero]
    · simp only [ha, ite_false, hz a (lt_of_not_ge ha), zero_mul, tsum_zero, mul_zero, Finset.sum_const_zero]
