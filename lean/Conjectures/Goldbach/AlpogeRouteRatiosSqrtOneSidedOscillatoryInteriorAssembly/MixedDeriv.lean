import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtOneSidedOscillatoryInteriorAssembly.CoreBridge

namespace OneSidedOscBridge
noncomputable section

open scoped Classical Topology BigOperators
open Complex Real Set Filter Metric MeasureTheory Finset

/-! ### Section 3: Key Lemma A — Mixed derivative of directPiece equals PC -/

lemma exp_sub_one_sub_le (x : ℝ) (hx : 0 ≤ x) :
    Real.exp x - 1 - x ≤ x ^ 2 * Real.exp x := by
  let g : ℝ → ℝ := fun t => (t ^ 2 - 1) * Real.exp t + 1 + t
  let g' : ℝ → ℝ := fun t => (t ^ 2 + 2 * t - 1) * Real.exp t + 1
  let g'' : ℝ → ℝ := fun t => (t ^ 2 + 4 * t + 1) * Real.exp t
  have hg' : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2 - 1) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).sub_const (1 : ℝ)
    have h2 := h1.mul (Real.hasDerivAt_exp t)
    have h3 := (h2.add_const (1 : ℝ)).add (hasDerivAt_id t)
    exact h3.congr_deriv (by dsimp [g']; ring)
  have hg'' : ∀ t : ℝ, HasDerivAt g' (g'' t) t := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2 + 2 * u - 1) (2 * t + 2) t := by
      have ha := (hasDerivAt_pow 2 t).add ((hasDerivAt_id t).const_mul 2)
      exact (ha.sub_const (1 : ℝ)).congr_deriv (by ring)
    have h2 := (h1.mul (Real.hasDerivAt_exp t)).add_const (1 : ℝ)
    exact h2.congr_deriv (by dsimp [g'']; ring)
  have hg'_mono : MonotoneOn g' (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hg'' t).differentiableAt.continuousAt).continuousOn
    · exact fun t _ => (hg'' t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg'' t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      dsimp [g'']
      positivity
  have hg_mono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hg' t).differentiableAt.continuousAt).continuousOn
    · exact fun t _ => (hg' t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg' t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      have h0 : g' 0 = 0 := by simp [g']
      rw [← h0]
      exact hg'_mono (Set.mem_Ici.mpr le_rfl) ht0 ht0
  have hgx : 0 ≤ g x := by
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]
    exact hg_mono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp [g] at hgx
  linarith

lemma finset_prod_one_add_sub_one_le {ι : Type*} (S : Finset ι) (z : ι → ℂ) :
    ‖(∏ i ∈ S, (1 + z i)) - 1‖ ≤ Real.exp (∑ i ∈ S, ‖z i‖) - 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    set P : ℂ := ∏ i ∈ S, (1 + z i)
    set M : ℝ := ∑ i ∈ S, ‖z i‖
    have hident : (1 + z a) * P - 1 = z a * (P - 1) + z a + (P - 1) := by ring
    rw [hident]
    have h1 : ‖z a * (P - 1) + z a + (P - 1)‖ ≤ ‖z a‖ * ‖P - 1‖ + ‖z a‖ + ‖P - 1‖ := by
      have ha1 := norm_add_le (z a * (P - 1) + z a) (P - 1)
      have ha2 := norm_add_le (z a * (P - 1)) (z a)
      rw [norm_mul] at ha2
      linarith
    have h2 : ‖z a‖ * ‖P - 1‖ ≤ ‖z a‖ * (Real.exp M - 1) :=
      mul_le_mul_of_nonneg_left ih (norm_nonneg _)
    have h3 : (1 + ‖z a‖) * Real.exp M ≤ Real.exp ‖z a‖ * Real.exp M :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ‖z a‖]) (Real.exp_pos M).le
    rw [Real.exp_add]
    linarith

lemma finset_prod_one_add_sub_sum_le {ι : Type*} (S : Finset ι) (z : ι → ℂ) :
    ‖(∏ i ∈ S, (1 + z i)) - (1 + ∑ i ∈ S, z i)‖ ≤
      Real.exp (∑ i ∈ S, ‖z i‖) - 1 - ∑ i ∈ S, ‖z i‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    set P : ℂ := ∏ i ∈ S, (1 + z i)
    set Sz : ℂ := ∑ i ∈ S, z i
    set M : ℝ := ∑ i ∈ S, ‖z i‖
    have hident : (1 + z a) * P - (1 + (z a + Sz)) = z a * (P - 1) + (P - (1 + Sz)) := by ring
    rw [hident]
    have h1 : ‖z a * (P - 1) + (P - (1 + Sz))‖ ≤ ‖z a‖ * ‖P - 1‖ + ‖P - (1 + Sz)‖ := by
      have ha1 := norm_add_le (z a * (P - 1)) (P - (1 + Sz))
      rw [norm_mul] at ha1
      exact ha1
    have hP1 : ‖P - 1‖ ≤ Real.exp M - 1 := finset_prod_one_add_sub_one_le S z
    have h2 : ‖z a‖ * ‖P - 1‖ ≤ ‖z a‖ * (Real.exp M - 1) :=
      mul_le_mul_of_nonneg_left hP1 (norm_nonneg _)
    have h3 : (1 + ‖z a‖) * Real.exp M ≤ Real.exp ‖z a‖ * Real.exp M :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ‖z a‖]) (Real.exp_pos M).le
    rw [Real.exp_add]
    linarith

lemma norm_exp_sub_one_le_mul_exp (z : ℂ) : ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  let γ : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * z)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (Complex.exp ((t : ℂ) * z) * z) (Icc 0 1) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * z) z t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
    exact (Complex.hasDerivAt_exp ((t : ℂ) * z)).comp t h1 |>.hasDerivWithinAt
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖Complex.exp ((t : ℂ) * z) * z‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
    intro t ht
    rw [norm_mul, Complex.norm_exp, mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg z)
    have hre : ((t : ℂ) * z).re = t * z.re := by simp
    rw [hre]
    calc t * z.re ≤ t * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm z) ht.1
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbd (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
  simpa [γ] using hmvt

lemma norm_one_sub_cpow_neg_le {p : ℕ} (hp : 2 ≤ p) {w : ℂ} {r : ℝ} (hw : ‖w‖ ≤ r) :
    ‖1 - (p : ℂ) ^ (-w)‖ ≤ ‖w‖ * Real.log (p : ℝ) * (p : ℝ) ^ r := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  have hcpow : (p : ℂ) ^ (-w) = Complex.exp (Complex.log (p : ℂ) * (-w)) :=
    Complex.cpow_def_of_ne_zero hpC (-w)
  have hlogC : Complex.log (p : ℂ) = ((Real.log (p : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hp0.le]
  rw [hcpow, hlogC, norm_sub_rev]
  have hnorm_arg : ‖((Real.log (p : ℝ) : ℝ) : ℂ) * (-w)‖ = ‖w‖ * Real.log (p : ℝ) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nonneg, mul_comm]
  have h1 := norm_exp_sub_one_le_mul_exp (((Real.log (p : ℝ) : ℝ) : ℂ) * (-w))
  rw [hnorm_arg] at h1
  refine h1.trans ?_
  rw [mul_assoc]
  have hexp : Real.exp (‖w‖ * Real.log (p : ℝ)) ≤ (p : ℝ) ^ r := by
    rw [Real.rpow_def_of_pos hp0, mul_comm (Real.log (p : ℝ)) r]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw hlog_nonneg)
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hlog_nonneg) (norm_nonneg w)

lemma direct_factor_hasProd (q : ℕ) [NeZero q] {η : ℝ} (hη : 0 < η)
    {s t u v : ℂ} (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η)
    (hu : ‖u‖ ≤ η / 4) (hv : ‖v‖ ≤ η / 4) :
    let c := fun p : ℕ =>
      if p.Prime ∧ ¬ p ∣ q then
        (p : ℂ) ^ (-(s + t)) * (1 - (p : ℂ) ^ (-u)) * (1 - (p : ℂ) ^ (-v)) /
          (1 - (p : ℂ) ^ (-(s + t + u + v)))
      else 0
    HasProd (fun p : ℕ => 1 + c p) (GouDirectKernelBound.directPiece q (s + u) (t + v) s t) := by
  intro c
  have hq0 : q ≠ 0 := NeZero.ne q
  have huR := abs_le.mp ((Complex.abs_re_le_norm u).trans hu)
  have hvR := abs_le.mp ((Complex.abs_re_le_norm v).trans hv)
  have hre_st : 1 < (s + t).re := by simp [hs, ht]; linarith
  have hre_ab : 1 < (s + u + (t + v)).re := by simp [hs, ht]; linarith [huR.1, hvR.1]
  have hre_at : 1 < (s + u + t).re := by simp [hs, ht]; linarith [huR.1]
  have hre_bs : 1 < (t + v + s).re := by simp [hs, ht]; linarith [hvR.1]
  have hZne (z : ℂ) (hz : 1 < z.re) : GouMainAnalytic.Z q z ≠ 0 := by
    refine mul_ne_zero (riemannZeta_ne_zero_of_one_le_re hz.le) ?_
    exact Finset.prod_ne_zero_iff.mpr fun p hp =>
      GouEulerStrip.small_pow_ne_one p (Nat.prime_of_mem_primeFactors hp).two_le (-z) (by simp; linarith)
  have hp_ab := (GouEulerKernel.euler_product q hq0 hre_ab).inv₀ (inv_ne_zero (hZne _ hre_ab))
  rw [inv_inv] at hp_ab
  have hp_st := (GouEulerKernel.euler_product q hq0 hre_st).inv₀ (inv_ne_zero (hZne _ hre_st))
  rw [inv_inv] at hp_st
  have hp_at := GouEulerKernel.euler_product q hq0 hre_at
  have hp_bs := GouEulerKernel.euler_product q hq0 hre_bs
  have hAmult : Multipliable (fun p : ℕ => GouEulerStrip.factor q p (s + u) (t + v) s t) := by
    have hn : Summable (fun p : ℕ => ‖GouEulerStrip.factor q p (s + u) (t + v) s t - 1‖) :=
      ((Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1)).mul_left 64).of_nonneg_of_le
        (fun _ => norm_nonneg _)
        (fun p => GouEulerStrip.factor_bound q p (s + u) (t + v) s t
          (by linarith) (by linarith) (by linarith))
    simpa using multipliable_one_add_of_summable hn
  have hp_A : HasProd (fun p : ℕ => GouEulerStrip.factor q p (s + u) (t + v) s t)
      (GouEulerStrip.A q (s + u) (t + v) s t) := hAmult.hasProd
  have hprod := (((hp_ab.mul hp_st).mul hp_at).mul hp_bs).mul hp_A
  have htarget :
      GouMainAnalytic.Z q (s + u + (t + v)) * GouMainAnalytic.Z q (s + t) *
        (GouMainAnalytic.Z q (s + u + t))⁻¹ * (GouMainAnalytic.Z q (t + v + s))⁻¹ *
        GouEulerStrip.A q (s + u) (t + v) s t =
      GouDirectKernelBound.directPiece q (s + u) (t + v) s t := by
    have hat1 : s + u + t ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hbs1 : t + v + s ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    unfold GouDirectKernelBound.directPiece GouMainAnalytic.B
    rw [← invq_eq_invZetaQ, ← invq_eq_invZetaQ, ite_eq_right hat1, ite_eq_right hbs1]
    ring
  rw [htarget] at hprod
  refine hprod.congr_fun fun p => ?_
  dsimp only [Pi.mul_apply, Pi.inv_apply, c]
  by_cases hp : p.Prime ∧ ¬ p ∣ q
  · simp only [GouEulerKernel.eulerFactor, GouEulerStrip.factor, hp.1, hp.2, not_false_eq_true,
      and_self, ite_true]
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
    have hne_ab : 1 - (p : ℂ) ^ (-(s + u + (t + v))) ≠ 0 :=
      GouEulerStrip.small_pow_ne_one p hp.1.two_le _ (by rw [Complex.neg_re]; linarith)
    have hne_st : 1 - (p : ℂ) ^ (-(s + t)) ≠ 0 :=
      GouEulerStrip.small_pow_ne_one p hp.1.two_le _ (by rw [Complex.neg_re]; linarith)
    have hne_at : 1 - (p : ℂ) ^ (-(s + u) - t) ≠ 0 :=
      GouEulerStrip.small_pow_ne_one p hp.1.two_le _ (by simp [hs, ht]; linarith [huR.1])
    have hne_bs : 1 - (p : ℂ) ^ (-(t + v) - s) ≠ 0 :=
      GouEulerStrip.small_pow_ne_one p hp.1.two_le _ (by simp [hs, ht]; linarith [hvR.1])
    have e1 : -(s + u) - t = -(s + u + t) := by ring
    have e2 : -(t + v) - s = -(t + v + s) := by ring
    have e3 : -s - t = -(s + t) := by ring
    have e4 : -(s + u + (t + v)) = -(s + t + u + v) := by ring
    have hpow_u : (p : ℂ) ^ (-(s + t)) * (p : ℂ) ^ (-u) = (p : ℂ) ^ (-(s + u + t)) := by
      rw [← Complex.cpow_add _ _ hp0]; congr 1; ring
    have hpow_v : (p : ℂ) ^ (-(s + t)) * (p : ℂ) ^ (-v) = (p : ℂ) ^ (-(t + v + s)) := by
      rw [← Complex.cpow_add _ _ hp0]; congr 1; ring
    have hpow_uv : (p : ℂ) ^ (-(s + t)) * (p : ℂ) ^ (-u) * (p : ℂ) ^ (-v) =
        (p : ℂ) ^ (-(s + t + u + v)) := by
      rw [hpow_u, ← Complex.cpow_add _ _ hp0]; congr 1; ring
    rw [e1] at hne_at
    rw [e2] at hne_bs
    rw [e4] at hne_ab
    rw [e1, e2, e3, e4]
    field_simp [hne_ab, hne_st, hne_at, hne_bs]
    rw [← hpow_u, ← hpow_v, ← hpow_uv]
    ring
  · simp [GouEulerKernel.eulerFactor, GouEulerStrip.factor, hp]

lemma summable_log_sq_rpow {η : ℝ} (hη : 0 < η) :
    Summable (fun p : ℕ => 2 * (Real.log (p : ℝ)) ^ 2 * (p : ℝ) ^ (-1 - 3 * η / 2)) := by
  have hsum : Summable (fun p : ℕ => (16 / η ^ 2) * (p : ℝ) ^ (-1 - η)) :=
    (Real.summable_nat_rpow.mpr (by linarith : -1 - η < -1)).mul_left _
  refine hsum.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
  by_cases hp0 : p = 0
  · subst hp0
    simp only [Nat.cast_zero, Real.log_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_mul]
    positivity
  · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
    have hppos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlog : (Real.log (p : ℝ)) ^ 2 ≤ 8 * (p : ℝ) ^ (η / 2) / η ^ 2 := by
      have hb := Real.pow_div_factorial_le_exp ((η / 2) * Real.log (p : ℝ))
        (mul_nonneg (by positivity) (Real.log_nonneg hp1)) 2
      norm_num [Nat.factorial] at hb
      rw [Real.rpow_def_of_pos hppos, mul_comm (Real.log (p : ℝ)) (η / 2),
        le_div_iff₀ (by positivity)]
      nlinarith only [hb]
    calc
      2 * (Real.log (p : ℝ)) ^ 2 * (p : ℝ) ^ (-1 - 3 * η / 2)
          ≤ 2 * (8 * (p : ℝ) ^ (η / 2) / η ^ 2) * (p : ℝ) ^ (-1 - 3 * η / 2) := by gcongr
      _ = (16 / η ^ 2) * ((p : ℝ) ^ (η / 2) * (p : ℝ) ^ (-1 - 3 * η / 2)) := by ring
      _ = (16 / η ^ 2) * (p : ℝ) ^ (-1 - η) := by
          rw [← Real.rpow_add hppos]
          congr 2; ring

lemma prime_pow_sum_eq_PC (q : ℕ) {z : ℂ} (hz : 1 < z.re) :
    (∑' p : ℕ, if p.Prime ∧ ¬ p ∣ q then
      (p : ℂ) ^ (-z) * ((Real.log (p : ℝ) : ℝ) : ℂ) ^ 2 / (1 - (p : ℂ) ^ (-z)) else 0) =
    PC q z := by
  let g : ℕ × ℕ → ℂ := fun pk =>
    if pk.1.Prime ∧ ¬ pk.1 ∣ q then
      ((Real.log (pk.1 : ℝ) : ℝ) : ℂ) ^ 2 / ((pk.1 ^ (pk.2 + 1) : ℕ) : ℂ) ^ z
    else 0
  have hPC_norm : Summable (fun n : ℕ =>
      ‖if n.Coprime q then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 / (n : ℂ) ^ z else 0‖) := by
    have hη : 0 < (z.re - 1) / 2 := by linarith
    have hbase : Summable (fun n : ℕ => (2 / ((z.re - 1) / 2) ^ 2) * (n : ℝ) ^ (-1 - (z.re - 1) / 2)) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
    refine hbase.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    split_ifs
    · by_cases hn0 : n = 0
      · subst hn0; simp [ArithmeticFunction.map_zero]; positivity
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
        have hnrm : ‖(n : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
          simpa [Complex.ofReal_natCast] using Complex.norm_cpow_eq_rpow_re_of_pos hnpos z
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, hnrm]
        have hlog : (Real.log (n : ℝ)) ^ 2 ≤
            2 * (n : ℝ) ^ ((z.re - 1) / 2) / ((z.re - 1) / 2) ^ 2 := by
          have hb := Real.pow_div_factorial_le_exp (((z.re - 1) / 2) * Real.log (n : ℝ))
            (mul_nonneg hη.le (Real.log_nonneg hn1)) 2
          norm_num [Nat.factorial] at hb
          rw [Real.rpow_def_of_pos hnpos, mul_comm (Real.log (n : ℝ)) _,
            le_div_iff₀ (by positivity)]
          nlinarith only [hb]
        have hsq := (pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg
          ArithmeticFunction.vonMangoldt_le_log 2).trans hlog
        calc
          (ArithmeticFunction.vonMangoldt n) ^ 2 / (n : ℝ) ^ z.re
              ≤ (2 * (n : ℝ) ^ ((z.re - 1) / 2) / ((z.re - 1) / 2) ^ 2) / (n : ℝ) ^ z.re := by gcongr
          _ = (2 / ((z.re - 1) / 2) ^ 2) * ((n : ℝ) ^ ((z.re - 1) / 2) / (n : ℝ) ^ z.re) := by ring
          _ = _ := by rw [← Real.rpow_sub hnpos]; congr 2; ring
    · rw [norm_zero]; positivity
  let S : Set (ℕ × ℕ) := {pk | pk.1.Prime ∧ ¬ pk.1 ∣ q}
  let φ : S → ℕ := fun pk => pk.1.1 ^ (pk.1.2 + 1)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨p₁, k₁⟩, hp₁, _⟩ ⟨⟨p₂, k₂⟩, hp₂, _⟩ heq
    dsimp only [φ] at heq
    have hdvd : p₁ ∣ p₂ ^ (k₂ + 1) := by
      rw [← heq]
      exact dvd_pow_self p₁ (Nat.succ_ne_zero k₁)
    have hp_eq : p₁ = p₂ :=
      (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp (hp₁.dvd_of_dvd_pow hdvd)
    subst hp_eq
    have hk_eq : k₁ + 1 = k₂ + 1 := Nat.pow_right_injective hp₁.two_le heq
    have hk : k₁ = k₂ := Nat.succ.inj hk_eq
    subst hk
    rfl
  have hPC_term (x : S) :
      (if (φ x).Coprime q then
        ((ArithmeticFunction.vonMangoldt (φ x) : ℝ) : ℂ) ^ 2 / ((φ x : ℕ) : ℂ) ^ z else 0) =
      g x.1 := by
    rcases x with ⟨⟨p, k⟩, hp, hnd⟩
    have hcop : (p ^ (k + 1)).Coprime q :=
      (hp.coprime_iff_not_dvd.mpr hnd).pow_left (k + 1)
    have hΛ : ArithmeticFunction.vonMangoldt (p ^ (k + 1)) = Real.log (p : ℝ) := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    dsimp only [φ, g]
    rw [if_pos hcop, if_pos ⟨hp, hnd⟩, hΛ]
  have hPC_zero : ∀ n : ℕ, n ∉ Set.range φ →
      (if n.Coprime q then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 / (n : ℂ) ^ z else 0) = 0 := by
    intro n hn
    split_ifs with hcop
    · by_cases hpp : IsPrimePow n
      · exfalso
        rw [isPrimePow_nat_iff] at hpp
        obtain ⟨p, m, hp, hm, rfl⟩ := hpp
        have hnd : ¬ p ∣ q := by
          intro hpd
          have hdvd : p ∣ Nat.gcd (p ^ m) q := Nat.dvd_gcd (dvd_pow_self p (by omega)) hpd
          rw [hcop.gcd_eq_one] at hdvd
          exact hp.not_dvd_one hdvd
        exact hn ⟨⟨⟨p, m - 1⟩, hp, hnd⟩, by dsimp [φ]; rw [Nat.sub_add_cancel hm]⟩
      · simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
    · rfl
  have hg_sub_norm : Summable (fun x : S => ‖g x.1‖) := by
    have hcomp := hPC_norm.comp_injective hφ_inj
    refine hcomp.congr fun x => ?_
    simp only [Function.comp_apply, hPC_term x]
  have hg_norm : Summable (fun pk : ℕ × ℕ => ‖g pk‖) := by
    have hg_ind : Summable (S.indicator (fun pk : ℕ × ℕ => ‖g pk‖)) :=
      (summable_subtype_iff_indicator (f := fun pk : ℕ × ℕ => ‖g pk‖) (s := S)).mp hg_sub_norm
    refine hg_ind.congr fun pk => ?_
    by_cases hmem : pk ∈ S
    · simp [Set.indicator_of_mem hmem]
    · simp only [Set.indicator_of_notMem hmem, g, show ¬ (pk.1.Prime ∧ ¬ pk.1 ∣ q) from hmem,
        ite_false, norm_zero]
  have htsum_eq : (∑' pk : ℕ × ℕ, g pk) = PC q z := by
    unfold PC
    rw [← hφ_inj.tsum_eq (fun n hn => by by_contra h; exact hn (hPC_zero n h))]
    rw [← tsum_subtype_eq_of_support_subset (s := S) (f := g) (by
      intro pk hpk
      by_contra hmem
      exact hpk (by simp [g, show ¬ (pk.1.Prime ∧ ¬ pk.1 ∣ q) from hmem]))]
    exact tsum_congr fun x => (hPC_term x).symm
  rw [← htsum_eq, Summable.tsum_prod' hg_norm.of_norm (fun p => (hg_norm.of_norm.comp_injective
    (fun k₁ k₂ h => by simpa using h : Function.Injective (fun k : ℕ => (p, k)))))]
  refine tsum_congr fun p => ?_
  by_cases hp : p.Prime ∧ ¬ p ∣ q
  · rw [if_pos hp]
    simp_rw [g, if_pos hp]
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
    have hnorm_lt : ‖(p : ℂ) ^ (-z)‖ < 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re]
      calc
        (p : ℝ) ^ (-z.re) < (p : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
        _ = 1 := Real.rpow_zero _
    have hterm_k : ∀ k : ℕ,
        ((Real.log (p : ℝ) : ℝ) : ℂ) ^ 2 / ((p ^ (k + 1) : ℕ) : ℂ) ^ z =
          (((Real.log (p : ℝ) : ℝ) : ℂ) ^ 2 * (p : ℂ) ^ (-z)) * ((p : ℂ) ^ (-z)) ^ k := by
      intro k
      have hpow : ((p ^ (k + 1) : ℕ) : ℂ) ^ z = ((p : ℂ) ^ z) ^ (k + 1) := by
        have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
        rw [Nat.cast_pow, Complex.cpow_def_of_ne_zero (pow_ne_zero _ hpC),
          Complex.cpow_def_of_ne_zero hpC, ← Complex.exp_nat_mul]
        congr 1
        have hlog : Complex.log ((p : ℂ) ^ (k + 1)) = ((k + 1 : ℕ) : ℂ) * Complex.log (p : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow,
            ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hp0.le, Real.log_pow]
          push_cast; ring
        rw [hlog]; ring
      rw [div_eq_mul_inv, hpow, ← inv_pow, ← Complex.cpow_neg, pow_succ']
      ring
    simp_rw [hterm_k]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm_lt]
    ring
  · simp [g, hp]

set_option maxHeartbeats 1200000 in
lemma directPiece_mixed_hasDerivAt (q : ℕ) [NeZero q] {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (s t : ℂ) (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η) :
    HasDerivAt (fun v : ℂ => deriv (fun u : ℂ =>
      GouDirectKernelBound.directPiece q (s + u) (t + v) s t) 0) (PC q (s + t)) 0 := by
  let r : ℝ := η / 4
  have hr : 0 < r := by positivity
  let a : ℕ → ℝ := fun p => 2 * (Real.log (p : ℝ)) ^ 2 * (p : ℝ) ^ (-1 - 3 * η / 2)
  have ha_sum : Summable a := summable_log_sq_rpow hη
  have ha_nonneg : ∀ p, 0 ≤ a p := fun p => by dsimp [a]; positivity
  let A : ℝ := ∑' p : ℕ, a p
  have hA_nonneg : 0 ≤ A := tsum_nonneg ha_nonneg
  let c : ℂ → ℂ → ℕ → ℂ := fun u v p =>
    if p.Prime ∧ ¬ p ∣ q then
      (p : ℂ) ^ (-(s + t)) * (1 - (p : ℂ) ^ (-u)) * (1 - (p : ℂ) ^ (-v)) /
        (1 - (p : ℂ) ^ (-(s + t + u + v)))
    else 0
  have hc_bound : ∀ u v : ℂ, ‖u‖ ≤ r → ‖v‖ ≤ r → ∀ p : ℕ,
      ‖c u v p‖ ≤ ‖u‖ * ‖v‖ * a p := by
    intro u v hu hv p
    dsimp only [c, a]
    split_ifs with hp
    · have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.pos
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
      have huR := abs_le.mp ((Complex.abs_re_le_norm u).trans hu)
      have hvR := abs_le.mp ((Complex.abs_re_le_norm v).trans hv)
      dsimp only [r] at huR hvR
      have hden : (1 / 2 : ℝ) ≤ ‖1 - (p : ℂ) ^ (-(s + t + u + v))‖ := by
        have hle : ‖(p : ℂ) ^ (-(s + t + u + v))‖ ≤ 1 / 2 := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
          have hre : (-(s + t + u + v)).re ≤ -1 := by
            simp only [Complex.neg_re, Complex.add_re, hs, ht]; linarith [huR.1, hvR.1]
          calc
            (p : ℝ) ^ (-(s + t + u + v)).re ≤ (p : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hre
            _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
            _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
            _ = 1 / 2 := by norm_num
        have htr := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-(s + t + u + v)))
        rw [norm_one] at htr
        linarith
      have hst_norm : ‖(p : ℂ) ^ (-(s + t))‖ = (p : ℝ) ^ (-1 - 2 * η) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
        congr 1; simp [hs, ht]; ring
      have h1 := norm_one_sub_cpow_neg_le hp.1.two_le hu
      have h2 := norm_one_sub_cpow_neg_le hp.1.two_le hv
      rw [norm_div, norm_mul, norm_mul, hst_norm]
      calc
        (p : ℝ) ^ (-1 - 2 * η) * ‖1 - (p : ℂ) ^ (-u)‖ * ‖1 - (p : ℂ) ^ (-v)‖ /
            ‖1 - (p : ℂ) ^ (-(s + t + u + v))‖
            ≤ (p : ℝ) ^ (-1 - 2 * η) * (‖u‖ * Real.log (p : ℝ) * (p : ℝ) ^ r) *
                (‖v‖ * Real.log (p : ℝ) * (p : ℝ) ^ r) / (1 / 2) := by
              have hnum_le :
                  (p : ℝ) ^ (-1 - 2 * η) * ‖1 - (p : ℂ) ^ (-u)‖ * ‖1 - (p : ℂ) ^ (-v)‖ ≤
                    (p : ℝ) ^ (-1 - 2 * η) * (‖u‖ * Real.log (p : ℝ) * (p : ℝ) ^ r) *
                      (‖v‖ * Real.log (p : ℝ) * (p : ℝ) ^ r) := by
                have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
                gcongr
              exact div_le_div₀ (by positivity) hnum_le (by norm_num) hden
        _ = ‖u‖ * ‖v‖ * (2 * (Real.log (p : ℝ)) ^ 2 *
              ((p : ℝ) ^ (-1 - 2 * η) * (p : ℝ) ^ r * (p : ℝ) ^ r)) := by ring
        _ = ‖u‖ * ‖v‖ * (2 * (Real.log (p : ℝ)) ^ 2 * (p : ℝ) ^ (-1 - 3 * η / 2)) := by
              rw [← Real.rpow_add hp0, ← Real.rpow_add hp0]
              congr 3; dsimp [r]; ring
    · rw [norm_zero]; positivity
  have hprod_err : ∀ u v : ℂ, ‖u‖ ≤ r → ‖v‖ ≤ r →
      ‖GouDirectKernelBound.directPiece q (s + u) (t + v) s t - (1 + ∑' p : ℕ, c u v p)‖ ≤
        (‖u‖ * ‖v‖ * A) ^ 2 * Real.exp (‖u‖ * ‖v‖ * A) := by
    intro u v hu hv
    have hhp := direct_factor_hasProd q hη hs ht hu hv
    have hc_norm_sum : Summable (fun p : ℕ => ‖c u v p‖) :=
      (ha_sum.mul_left (‖u‖ * ‖v‖)).of_nonneg_of_le (fun _ => norm_nonneg _) (hc_bound u v hu hv)
    have hc_sum : Summable (c u v) := hc_norm_sum.of_norm
    have hM_le : (∑' p : ℕ, ‖c u v p‖) ≤ ‖u‖ * ‖v‖ * A := by
      calc
        (∑' p : ℕ, ‖c u v p‖) ≤ ∑' p : ℕ, ‖u‖ * ‖v‖ * a p :=
          hc_norm_sum.tsum_le_tsum (hc_bound u v hu hv) (ha_sum.mul_left _)
        _ = ‖u‖ * ‖v‖ * A := tsum_mul_left
    have htend : Tendsto (fun S : Finset ℕ =>
        ‖(∏ p ∈ S, (1 + c u v p)) - (1 + ∑ p ∈ S, c u v p)‖) atTop
        (𝓝 ‖GouDirectKernelBound.directPiece q (s + u) (t + v) s t - (1 + ∑' p : ℕ, c u v p)‖) :=
      (hhp.sub (tendsto_const_nhds.add hc_sum.hasSum)).norm
    refine le_of_tendsto htend (Eventually.of_forall fun S => ?_)
    have hS_le : (∑ p ∈ S, ‖c u v p‖) ≤ ‖u‖ * ‖v‖ * A :=
      (hc_norm_sum.sum_le_tsum S (fun _ _ => norm_nonneg _)).trans hM_le
    have hS0 : 0 ≤ ∑ p ∈ S, ‖c u v p‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc
      ‖(∏ p ∈ S, (1 + c u v p)) - (1 + ∑ p ∈ S, c u v p)‖
          ≤ Real.exp (∑ p ∈ S, ‖c u v p‖) - 1 - ∑ p ∈ S, ‖c u v p‖ :=
            finset_prod_one_add_sub_sum_le S (c u v)
      _ ≤ (∑ p ∈ S, ‖c u v p‖) ^ 2 * Real.exp (∑ p ∈ S, ‖c u v p‖) :=
            exp_sub_one_sub_le _ hS0
      _ ≤ (‖u‖ * ‖v‖ * A) ^ 2 * Real.exp (‖u‖ * ‖v‖ * A) :=
            mul_le_mul (pow_le_pow_left₀ hS0 hS_le 2) (Real.exp_le_exp.mpr hS_le)
              (Real.exp_pos _).le (sq_nonneg _)
  let d : ℂ → ℕ → ℂ := fun v p =>
    if p.Prime ∧ ¬ p ∣ q then
      (p : ℂ) ^ (-(s + t)) * ((Real.log (p : ℝ) : ℝ) : ℂ) * (1 - (p : ℂ) ^ (-v)) /
        (1 - (p : ℂ) ^ (-(s + t + v)))
    else 0
  have hderiv_u : ∀ v : ℂ, ‖v‖ ≤ r →
      HasDerivAt (fun u : ℂ => GouDirectKernelBound.directPiece q (s + u) (t + v) s t)
        (∑' p : ℕ, d v p) 0 := by
    intro v hv
    have hval0 : GouDirectKernelBound.directPiece q (s + 0) (t + v) s t = 1 := by
      have h0 := hprod_err 0 v (by simp; positivity) hv
      have hc0 : (∑' p : ℕ, c 0 v p) = 0 := by
        have hzero : ∀ p, c 0 v p = 0 := fun p => by simp [c]
        simp [hzero]
      have h0' : ‖GouDirectKernelBound.directPiece q (s + 0) (t + v) s t - 1‖ ≤ 0 := by
        simpa [hc0] using h0
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0')
    rw [hasDerivAt_iff_tendsto_slope_zero, hval0]
    have hterm_tendsto : ∀ p : ℕ, Tendsto (fun u : ℂ => u⁻¹ • c u v p) (𝓝[≠] 0) (𝓝 (d v p)) := by
      intro p
      dsimp only [c, d]
      by_cases hp : p.Prime ∧ ¬ p ∣ q
      · simp only [hp.1, hp.2, not_false_eq_true, and_self, ite_true, smul_eq_mul]
        have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.pos
        have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
        have hvR := abs_le.mp ((Complex.abs_re_le_norm v).trans hv)
        dsimp only [r] at hvR
        have hden0 : 1 - (p : ℂ) ^ (-(s + t + v)) ≠ 0 :=
          GouEulerStrip.small_pow_ne_one p hp.1.two_le _ (by simp [hs, ht]; linarith [hvR.1])
        have hder_u : HasDerivAt (fun u : ℂ => 1 - (p : ℂ) ^ (-u))
            ((Real.log (p : ℝ) : ℝ) : ℂ) 0 := by
          have h1 : HasDerivAt (fun u : ℂ => Complex.exp (Complex.log (p : ℂ) * (-u)))
              (Complex.exp (Complex.log (p : ℂ) * (-0)) * (Complex.log (p : ℂ) * (-1))) 0 := by
            have hl : HasDerivAt (fun u : ℂ => Complex.log (p : ℂ) * (-u))
                (Complex.log (p : ℂ) * (-1)) 0 :=
              ((hasDerivAt_id (0 : ℂ)).neg).const_mul (Complex.log (p : ℂ))
            exact hl.cexp
          have h2 : (fun u : ℂ => 1 - (p : ℂ) ^ (-u)) =
              fun u => 1 - Complex.exp (Complex.log (p : ℂ) * (-u)) := by
            funext u; rw [Complex.cpow_def_of_ne_zero hpC]
          rw [h2]
          have h3 := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub h1
          convert h3 using 1
          rw [neg_zero, mul_zero, Complex.exp_zero, one_mul,
            ← Complex.ofReal_natCast, Complex.ofReal_log hp0.le]
          ring
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hder_u
        simp only [neg_zero, Complex.cpow_zero, sub_self, sub_zero, smul_eq_mul] at hslope
        have hden_cont : Tendsto (fun u : ℂ => 1 - (p : ℂ) ^ (-(s + t + u + v)))
            (𝓝[≠] 0) (𝓝 (1 - (p : ℂ) ^ (-(s + t + v)))) := by
          have hc : Continuous (fun u : ℂ => 1 - (p : ℂ) ^ (-(s + t + u + v))) := by
            refine continuous_const.sub (Continuous.cpow continuous_const ?_ (fun _ => Or.inl hp0))
            fun_prop
          have heq : 1 - (p : ℂ) ^ (-(s + t + 0 + v)) = 1 - (p : ℂ) ^ (-(s + t + v)) := by
            congr 2; ring
          rw [← heq]
          exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hslope' : Tendsto (fun u : ℂ => u⁻¹ * (1 - (p : ℂ) ^ (-u))) (𝓝[≠] 0)
            (𝓝 ((Real.log (p : ℝ) : ℝ) : ℂ)) := by
          simpa [zero_add] using hslope
        have hcomb : Tendsto (fun u : ℂ =>
            ((p : ℂ) ^ (-(s + t)) * (u⁻¹ * (1 - (p : ℂ) ^ (-u))) * (1 - (p : ℂ) ^ (-v))) /
              (1 - (p : ℂ) ^ (-(s + t + u + v)))) (𝓝[≠] 0)
            (𝓝 (((p : ℂ) ^ (-(s + t)) * ((Real.log (p : ℝ) : ℝ) : ℂ) * (1 - (p : ℂ) ^ (-v))) /
              (1 - (p : ℂ) ^ (-(s + t + v))))) :=
          (((tendsto_const_nhds.mul hslope').mul tendsto_const_nhds).div hden_cont hden0)
        refine hcomb.congr fun u => ?_
        ring
      · simp only [hp, ite_false, smul_zero]
        exact tendsto_const_nhds
    have hsum_tendsto : Tendsto (fun u : ℂ => ∑' p : ℕ, u⁻¹ • c u v p) (𝓝[≠] 0)
        (𝓝 (∑' p : ℕ, d v p)) := by
      refine tendsto_tsum_of_dominated_convergence (ha_sum.mul_left ‖v‖) hterm_tendsto ?_
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)] with u hu p
      have hur : ‖u‖ ≤ r := (by simpa [mem_ball, dist_zero_right] using hu : ‖u‖ < r).le
      by_cases hu0 : u = 0
      · subst hu0; simp [c]; positivity
      · rw [smul_eq_mul, norm_mul, norm_inv]
        calc
          ‖u‖⁻¹ * ‖c u v p‖ ≤ ‖u‖⁻¹ * (‖u‖ * ‖v‖ * a p) :=
            mul_le_mul_of_nonneg_left (hc_bound u v hur hv p) (inv_nonneg.mpr (norm_nonneg u))
          _ = ‖v‖ * a p := by
            have hu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
            field_simp [hu_ne]
    have herr_tendsto : Tendsto (fun u : ℂ =>
        u⁻¹ • (GouDirectKernelBound.directPiece q (s + u) (t + v) s t - (1 + ∑' p : ℕ, c u v p)))
        (𝓝[≠] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hzero : Tendsto (fun u : ℂ => ‖u‖ * ((‖v‖ * A) ^ 2 * Real.exp (r * ‖v‖ * A)))
          (𝓝[≠] 0) (𝓝 0) := by
        simpa using (((continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds).mul_const
          ((‖v‖ * A) ^ 2 * Real.exp (r * ‖v‖ * A)))
      refine squeeze_zero_norm' ?_ hzero
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)] with u hu
      have hur : ‖u‖ ≤ r := (by simpa [mem_ball, dist_zero_right] using hu : ‖u‖ < r).le
      rw [norm_norm]
      by_cases hu0 : u = 0
      · subst hu0; simp
      · rw [smul_eq_mul, norm_mul, norm_inv]
        have h1 := hprod_err u v hur hv
        have hexp : Real.exp (‖u‖ * ‖v‖ * A) ≤ Real.exp (r * ‖v‖ * A) := by
          apply Real.exp_le_exp.mpr
          gcongr
        calc
          ‖u‖⁻¹ * ‖GouDirectKernelBound.directPiece q (s + u) (t + v) s t - (1 + ∑' p : ℕ, c u v p)‖
              ≤ ‖u‖⁻¹ * ((‖u‖ * ‖v‖ * A) ^ 2 * Real.exp (‖u‖ * ‖v‖ * A)) :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (norm_nonneg u))
          _ ≤ ‖u‖⁻¹ * ((‖u‖ * ‖v‖ * A) ^ 2 * Real.exp (r * ‖v‖ * A)) := by gcongr
          _ = ‖u‖ * ((‖v‖ * A) ^ 2 * Real.exp (r * ‖v‖ * A)) := by
                have hu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
                field_simp [hu_ne]
    have hcomb := hsum_tendsto.add herr_tendsto
    rw [add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)] with u hu
    simp only [smul_eq_mul, tsum_mul_left]
    ring
  have hev_eq : (fun v : ℂ => deriv (fun u : ℂ =>
      GouDirectKernelBound.directPiece q (s + u) (t + v) s t) 0) =ᶠ[𝓝 0]
      (fun v : ℂ => ∑' p : ℕ, d v p) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with v hv
    exact (hderiv_u v (by simpa [mem_ball, dist_zero_right] using hv : ‖v‖ < r).le).deriv
  have hdv_hasDeriv : HasDerivAt (fun v : ℂ => ∑' p : ℕ, d v p) (PC q (s + t)) 0 := by
    rw [← prime_pow_sum_eq_PC q (by simp [hs, ht]; linarith)]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hd0 : (∑' p : ℕ, d 0 p) = 0 := by
      have hzero : ∀ p, d 0 p = 0 := fun p => by simp [d]
      simp [hzero]
    simp_rw [zero_add, hd0, sub_zero]
    have hterm_v : ∀ p : ℕ, Tendsto (fun v : ℂ => v⁻¹ • d v p) (𝓝[≠] 0)
        (𝓝 (if p.Prime ∧ ¬ p ∣ q then
          (p : ℂ) ^ (-(s + t)) * ((Real.log (p : ℝ) : ℝ) : ℂ) ^ 2 / (1 - (p : ℂ) ^ (-(s + t)))
        else 0)) := by
      intro p
      dsimp only [d]
      by_cases hp : p.Prime ∧ ¬ p ∣ q
      · simp only [hp.1, hp.2, not_false_eq_true, and_self, ite_true, smul_eq_mul]
        have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.pos
        have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
        have hden0 : 1 - (p : ℂ) ^ (-(s + t)) ≠ 0 :=
          GouEulerStrip.small_pow_ne_one p hp.1.two_le _ (by simp [hs, ht]; linarith)
        have hder_v : HasDerivAt (fun v : ℂ => 1 - (p : ℂ) ^ (-v))
            ((Real.log (p : ℝ) : ℝ) : ℂ) 0 := by
          have h1 : HasDerivAt (fun v : ℂ => Complex.exp (Complex.log (p : ℂ) * (-v)))
              (Complex.exp (Complex.log (p : ℂ) * (-0)) * (Complex.log (p : ℂ) * (-1))) 0 := by
            have hl : HasDerivAt (fun v : ℂ => Complex.log (p : ℂ) * (-v))
                (Complex.log (p : ℂ) * (-1)) 0 :=
              ((hasDerivAt_id (0 : ℂ)).neg).const_mul (Complex.log (p : ℂ))
            exact hl.cexp
          have h2 : (fun v : ℂ => 1 - (p : ℂ) ^ (-v)) =
              fun v => 1 - Complex.exp (Complex.log (p : ℂ) * (-v)) := by
            funext v; rw [Complex.cpow_def_of_ne_zero hpC]
          rw [h2]
          have h3 := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub h1
          convert h3 using 1
          rw [neg_zero, mul_zero, Complex.exp_zero, one_mul,
            ← Complex.ofReal_natCast, Complex.ofReal_log hp0.le]
          ring
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hder_v
        simp only [neg_zero, Complex.cpow_zero, sub_self, sub_zero, smul_eq_mul] at hslope
        have hden_cont : Tendsto (fun v : ℂ => 1 - (p : ℂ) ^ (-(s + t + v)))
            (𝓝[≠] 0) (𝓝 (1 - (p : ℂ) ^ (-(s + t)))) := by
          have hc : Continuous (fun v : ℂ => 1 - (p : ℂ) ^ (-(s + t + v))) := by
            refine continuous_const.sub (Continuous.cpow continuous_const ?_ (fun _ => Or.inl hp0))
            fun_prop
          have heq : 1 - (p : ℂ) ^ (-(s + t + 0)) = 1 - (p : ℂ) ^ (-(s + t)) := by
            congr 2; ring
          rw [← heq]
          exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hslope' : Tendsto (fun v : ℂ => v⁻¹ * (1 - (p : ℂ) ^ (-v))) (𝓝[≠] 0)
            (𝓝 ((Real.log (p : ℝ) : ℝ) : ℂ)) := by
          simpa [zero_add] using hslope
        have hcomb : Tendsto (fun v : ℂ =>
            ((p : ℂ) ^ (-(s + t)) * ((Real.log (p : ℝ) : ℝ) : ℂ) * (v⁻¹ * (1 - (p : ℂ) ^ (-v)))) /
              (1 - (p : ℂ) ^ (-(s + t + v)))) (𝓝[≠] 0)
            (𝓝 (((p : ℂ) ^ (-(s + t)) * ((Real.log (p : ℝ) : ℝ) : ℂ) * ((Real.log (p : ℝ) : ℝ) : ℂ)) /
              (1 - (p : ℂ) ^ (-(s + t))))) :=
          (((tendsto_const_nhds.mul tendsto_const_nhds).mul hslope').div hden_cont hden0)
        have hcomb' : Tendsto (fun v : ℂ => v⁻¹ *
            ((p : ℂ) ^ (-(s + t)) * ((Real.log (p : ℝ) : ℝ) : ℂ) * (1 - (p : ℂ) ^ (-v)) /
              (1 - (p : ℂ) ^ (-(s + t + v))))) (𝓝[≠] 0)
            (𝓝 ((p : ℂ) ^ (-(s + t)) * ((Real.log (p : ℝ) : ℝ) : ℂ) ^ 2 /
              (1 - (p : ℂ) ^ (-(s + t))))) := by
          have h1 : Tendsto (fun v : ℂ => v⁻¹ *
              ((p : ℂ) ^ (-(s + t)) * ((Real.log (p : ℝ) : ℝ) : ℂ) * (1 - (p : ℂ) ^ (-v)) /
                (1 - (p : ℂ) ^ (-(s + t + v))))) (𝓝[≠] 0)
              (𝓝 (((p : ℂ) ^ (-(s + t)) * ((Real.log (p : ℝ) : ℝ) : ℂ) * ((Real.log (p : ℝ) : ℝ) : ℂ)) /
                (1 - (p : ℂ) ^ (-(s + t))))) :=
            hcomb.congr fun v => by ring
          convert h1 using 2
          ring
        exact hcomb'
      · simp only [hp, ite_false, smul_zero]
        exact tendsto_const_nhds
    have htsum_v : Tendsto (fun v : ℂ => ∑' p : ℕ, v⁻¹ • d v p) (𝓝[≠] 0)
        (𝓝 (∑' p : ℕ, if p.Prime ∧ ¬ p ∣ q then
          (p : ℂ) ^ (-(s + t)) * ((Real.log (p : ℝ) : ℝ) : ℂ) ^ 2 / (1 - (p : ℂ) ^ (-(s + t)))
        else 0)) := by
      refine tendsto_tsum_of_dominated_convergence ha_sum hterm_v ?_
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)] with v hv p
      have hvr : ‖v‖ ≤ r := (by simpa [mem_ball, dist_zero_right] using hv : ‖v‖ < r).le
      dsimp only [d, a]
      by_cases hv0 : v = 0
      · subst hv0; simp; positivity
      · split_ifs with hp
        · have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.pos
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
          have hvR := abs_le.mp ((Complex.abs_re_le_norm v).trans hvr)
          dsimp only [r] at hvR
          have hden : (1 / 2 : ℝ) ≤ ‖1 - (p : ℂ) ^ (-(s + t + v))‖ := by
            have hle : ‖(p : ℂ) ^ (-(s + t + v))‖ ≤ 1 / 2 := by
              rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
              have hre : (-(s + t + v)).re ≤ -1 := by
                simp only [Complex.neg_re, Complex.add_re, hs, ht]; linarith [hvR.1]
              calc
                (p : ℝ) ^ (-(s + t + v)).re ≤ (p : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) hre
                _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
                _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
                _ = 1 / 2 := by norm_num
            have htr := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-(s + t + v)))
            rw [norm_one] at htr
            linarith
          have hst_norm : ‖(p : ℂ) ^ (-(s + t))‖ = (p : ℝ) ^ (-1 - 2 * η) := by
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
            congr 1; simp [hs, ht]; ring
          have h1 := norm_one_sub_cpow_neg_le hp.1.two_le hvr
          have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
          rw [smul_eq_mul, norm_mul, norm_inv, norm_div, norm_mul, norm_mul, hst_norm,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nonneg]
          have hnum : (p : ℝ) ^ (-1 - 2 * η) * Real.log (p : ℝ) * ‖1 - (p : ℂ) ^ (-v)‖ ≤
              (p : ℝ) ^ (-1 - 2 * η) * Real.log (p : ℝ) * (‖v‖ * Real.log (p : ℝ) * (p : ℝ) ^ r) := by
            gcongr
          calc
            ‖v‖⁻¹ * ((p : ℝ) ^ (-1 - 2 * η) * Real.log (p : ℝ) * ‖1 - (p : ℂ) ^ (-v)‖ /
                ‖1 - (p : ℂ) ^ (-(s + t + v))‖)
                ≤ ‖v‖⁻¹ * ((p : ℝ) ^ (-1 - 2 * η) * Real.log (p : ℝ) *
                    (‖v‖ * Real.log (p : ℝ) * (p : ℝ) ^ r) / (1 / 2)) :=
                  mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum (by norm_num) hden)
                    (inv_nonneg.mpr (norm_nonneg v))
            _ = 2 * (Real.log (p : ℝ)) ^ 2 * ((p : ℝ) ^ (-1 - 2 * η) * (p : ℝ) ^ r) := by
                  have hvne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
                  field_simp [hvne]
            _ ≤ 2 * (Real.log (p : ℝ)) ^ 2 * (p : ℝ) ^ (-1 - 3 * η / 2) := by
                  rw [← Real.rpow_add hp0]
                  exact mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le (by linarith)
                      (show -1 - 2 * η + r ≤ -1 - 3 * η / 2 by dsimp only [r]; linarith))
                    (by positivity)
        · simp; positivity
    refine htsum_v.congr fun v => ?_
    simp only [smul_eq_mul, tsum_mul_left]
  exact hdv_hasDeriv.congr_of_eventuallyEq hev_eq

/-! ### Section 4: Bridge 2 — Mixed derivative of F -/

set_option maxHeartbeats 1200000 in
lemma mixed_F_eq (hGRH : GouRatioBounds.GRH) (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) (s t : ℂ) (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η) :
    let F_loc := fun u v : ℂ =>
      let a := s + u
      let b := t + v
      WC s t * (GouParityRecovery.parityRatio q a b s t -
        ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
          GouDirectKernelBound.directPiece q a b s t -
        GouResidualIdentification.reflectedPiece q a b s t)
    deriv (fun v : ℂ => deriv (fun u : ℂ => F_loc u v) 0) 0 =
      WC s t * (GouLogDerivative.logRatioSum q s t -
        ΔC q * PC q (s + t) -
        GouMainParity.signedH q s t * GouReflectedKernel.kernel q s t) := by
  intro F_loc
  have hq1 : 1 < q := by omega
  have h1 := GouLogDerivative.parity_mixed_hasDerivAt q hq1 s t
  have h2 := (directPiece_mixed_hasDerivAt q hη hη1 s t hs ht).const_mul
    ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ))
  have h3 := GouReflectedKernel.reflected_mixed_hasDerivAt q hη hη1 s t hs ht
  have hall := ((h1.sub h2).sub h3).const_mul (WC s t)
  have heq : (fun v : ℂ => deriv (fun u : ℂ => F_loc u v) 0) =ᶠ[𝓝 0]
      (fun v : ℂ => WC s t * (
        deriv (fun u : ℂ => GouParityRecovery.parityRatio q (s + u) (t + v) s t) 0 -
        ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
          deriv (fun u : ℂ => GouDirectKernelBound.directPiece q (s + u) (t + v) s t) 0 -
        deriv (fun u : ℂ => GouResidualIdentification.reflectedPiece q (s + u) (t + v) s t) 0)) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (show 0 < η / 4 by positivity)] with v hv
    have hvn : ‖v‖ ≤ η / 4 := (by simpa [mem_ball, dist_zero_right] using hv : ‖v‖ < η / 4).le
    have hp : DifferentiableAt ℂ (fun u : ℂ => GouParityRecovery.parityRatio q (s + u) (t + v) s t) 0 :=
      (GouLogDerivative.parity_curve_diff q hq1 (U := univ)
        ((differentiableOn_const s).add differentiableOn_id) (differentiableOn_const (t + v)) s t).differentiableAt (by simp)
    have hd : DifferentiableAt ℂ (fun u : ℂ => GouDirectKernelBound.directPiece q (s + u) (t + v) s t) 0 := by
      have hdiff : DifferentiableOn ℂ (fun u : ℂ =>
          GouDirectKernelBound.directPiece q (s + u) (t + v) s t) (ball 0 (η / 4)) := by
        have hZ : DifferentiableOn ℂ (fun u : ℂ => GouMainAnalytic.Z q ((s + u) + (t + v))) (ball 0 (η / 4)) := by
          intro u hu
          have hun : ‖u‖ ≤ η / 4 := (by simpa [mem_ball, dist_zero_right] using hu : ‖u‖ < η / 4).le
          have hsu := GouDiskBounds.shift_geometry hη hη1 hs hun
          have htv := GouDiskBounds.shift_geometry hη hη1 ht hvn
          have hne : (s + u) + (t + v) ≠ 1 := by
            intro he; have hh := congrArg Complex.re he
            rw [Complex.add_re, Complex.one_re] at hh
            linarith [hsu.2.1.1, htv.2.1.1]
          have hlin : DifferentiableWithinAt ℂ (fun u : ℂ => (s + u) + (t + v)) (ball 0 (η / 4)) u :=
            (((differentiableWithinAt_const s).add differentiableWithinAt_id).add (differentiableWithinAt_const (t + v)))
          have hdZ : DifferentiableAt ℂ (GouMainAnalytic.Z q) ((s + u) + (t + v)) :=
            (differentiableAt_riemannZeta hne).mul (GouReciprocalKernel.finiteEuler_diff q _)
          exact hdZ.comp_differentiableWithinAt u hlin
        have hB := GouMainAnalytic.B_curve_diff hGRH q (U := ball (0 : ℂ) (η / 4)) isOpen_ball
          ((differentiableOn_const s).add differentiableOn_id) (differentiableOn_const (t + v))
          (c := s) (d := t)
          (by intro u hu
              have hsu := GouDiskBounds.shift_geometry hη hη1 hs
                (by simpa [mem_ball, dist_zero_right] using hu : ‖u‖ < η / 4).le
              dsimp only [Pi.add_apply, id_eq]
              rw [Complex.add_re]; linarith [hsu.2.1.1, ht])
          (by intro u _
              have htv := GouDiskBounds.shift_geometry hη hη1 ht hvn
              rw [Complex.add_re]; linarith [htv.2.1.1, hs])
          (by rw [Complex.add_re, hs, ht]; linarith)
        exact hZ.mul hB
      exact hdiff.differentiableAt (ball_mem_nhds _ (by positivity))
    have hr : DifferentiableAt ℂ (fun u : ℂ => GouResidualIdentification.reflectedPiece q (s + u) (t + v) s t) 0 := by
      have hdiff : DifferentiableOn ℂ (fun u : ℂ =>
          GouResidualIdentification.reflectedPiece q (s + u) (t + v) s t) (ball 0 (η / 4)) := by
        apply GouResidualIdentification.reflected_curve_diff hGRH q hη hη1 isOpen_ball
          ((differentiableOn_const s).add differentiableOn_id) (differentiableOn_const (t + v))
        · intro u hu
          exact (GouDiskBounds.shift_geometry hη hη1 hs
            (by simpa [mem_ball, dist_zero_right] using hu : ‖u‖ < η / 4).le).2.1
        · intro _ _
          exact (GouDiskBounds.shift_geometry hη hη1 ht hvn).2.1
        · exact hs
        · exact ht
      exact hdiff.differentiableAt (ball_mem_nhds _ (by positivity))
    have hhd := (((hp.hasDerivAt.sub
      (hd.hasDerivAt.const_mul ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)))).sub
      hr.hasDerivAt).const_mul (WC s t))
    exact hhd.deriv
  have hg := hall.congr_of_eventuallyEq heq
  rw [hg.deriv, ← delta_eq_parity_sub q]


end
end OneSidedOscBridge
