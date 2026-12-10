import Mathlib

open Filter Set
open scoped Topology

namespace GouDiagonalLimit

noncomputable section

private def eFac (q : ℕ) (w : ℂ) : ℂ :=
  ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-w))

private def zq (q : ℕ) (w : ℂ) : ℂ := riemannZeta w * eFac q w

private def lFac (q p : ℕ) (a b c d : ℂ) : ℂ :=
  if Nat.Prime p ∧ ¬ p ∣ q then
    ((1 - (p : ℂ) ^ (-c - d)) *
      (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) /
      ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c)))
  else 1

private def prodA (q : ℕ) (a b c d : ℂ) : ℂ := ∏' p : ℕ, lFac q p a b c d

private def reg (q : ℕ) (a b c d : ℂ) : ℂ :=
  eFac q (a + b) * zq q (c + d) / (zq q (a + d) * zq q (b + c)) * prodA q a b c d

private def mainZ (q : ℕ) (a b c d : ℂ) : ℂ :=
  zq q (a + b) * zq q (c + d) / (zq q (a + d) * zq q (b + c)) * prodA q a b c d

private lemma mainZ_fact (q : ℕ) (a b c d : ℂ) :
    mainZ q a b c d = riemannZeta (a + b) * reg q a b c d := by
  unfold mainZ reg
  rw [show zq q (a + b) = riemannZeta (a + b) * eFac q (a + b) from rfl]
  ring

private lemma norm_prime_cpow {p : ℕ} (hp : Nat.Prime p) {s : ℂ} (hs : s.re ≤ -1) :
    ‖(p : ℂ) ^ s‖ ≤ (p : ℝ)⁻¹ := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp.pos),
    ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) hs

private lemma inv_prime_half {p : ℕ} (hp : Nat.Prime p) : (p : ℝ)⁻¹ ≤ 1 / 2 := by
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)

private lemma eFac_diff (q : ℕ) : Differentiable ℂ (eFac q) := by
  intro z
  unfold eFac
  apply DifferentiableAt.fun_finsetProd
  intro p hp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  exact (differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.neg.const_cpow (.inl hp0))

private lemma zq_diff (q : ℕ) {s : ℂ} (hs : 1 < s.re) : DifferentiableAt ℂ (zq q) s := by
  have hn : s ≠ 1 := by
    intro h
    simpa [h] using hs
  exact (differentiableAt_riemannZeta hn).mul (eFac_diff q s)

private lemma zq_ne (q : ℕ) {s : ℂ} (hs : 1 < s.re) : zq q s ≠ 0 := by
  apply mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hs)
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hn := norm_prime_cpow hp' (s := -s) (by simpa using (neg_le_neg hs.le))
  apply sub_ne_zero.mpr
  intro he
  rw [← he, norm_one] at hn
  linarith [inv_prime_half hp']



private lemma local_control (q p : ℕ) {A B : ℂ → ℂ} {c d z : ℂ}
    (hA : DifferentiableAt ℂ A z) (hB : DifferentiableAt ℂ B z)
    (hX : 1 < (A z + d).re) (hY : 1 < (B z + c).re) (hC : 1 < (c + d).re) :
    DifferentiableAt ℂ (fun v => lFac q p (A v) (B v) c d - 1) z ∧
    ‖lFac q p (A z) (B z) c d - 1‖ ≤ 16 * ((p : ℝ) ^ 2)⁻¹ := by
  by_cases hp : Nat.Prime p ∧ ¬ p ∣ q
  · let X (v : ℂ) := (p : ℂ) ^ (-A v - d)
    let Y (v : ℂ) := (p : ℂ) ^ (-B v - c)
    let C := (p : ℂ) ^ (-c - d)
    let r := (p : ℝ)⁻¹
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    have hr : r ≤ 1 / 2 := inv_prime_half hp.1
    have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
    have dx : DifferentiableAt ℂ X z := (hA.neg.sub_const d).const_cpow (.inl hn)
    have dy : DifferentiableAt ℂ Y z := (hB.neg.sub_const c).const_cpow (.inl hn)
    have hx : ‖X z‖ ≤ r := by
      apply norm_prime_cpow hp.1
      simp only [Complex.add_re] at hX
      simp only [Complex.sub_re, Complex.neg_re]
      linarith
    have hy : ‖Y z‖ ≤ r := by
      apply norm_prime_cpow hp.1
      simp only [Complex.add_re] at hY
      simp only [Complex.sub_re, Complex.neg_re]
      linarith
    have hc : ‖C‖ ≤ r := by
      apply norm_prime_cpow hp.1
      simp only [Complex.add_re] at hC
      simp only [Complex.sub_re, Complex.neg_re]
      linarith
    have lower (v : ℂ) (hv : ‖v‖ ≤ r) : (1 / 2 : ℝ) ≤ ‖1 - v‖ := by
      have h := norm_sub_norm_le (1 : ℂ) v
      rw [norm_one] at h
      linarith
    have hxden := lower (X z) hx
    have hyden := lower (Y z) hy
    have hx0 : 1 - X z ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le hxden)
    have hy0 : 1 - Y z ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le hyden)
    simp only [lFac, ite_eq_left hp]
    constructor
    · change DifferentiableAt ℂ (fun v => (1 - C) * (1 - X v - Y v + C) /
          ((1 - X v) * (1 - Y v)) - 1) z
      exact (((differentiableAt_const (1-C)).mul
        ((((differentiableAt_const (1 : ℂ)).sub dx).sub dy).add_const C)).div
          (((differentiableAt_const (1 : ℂ)).sub dx).mul ((differentiableAt_const (1 : ℂ)).sub dy))
          (mul_ne_zero hx0 hy0)).sub_const 1
    · change ‖(1 - C) * (1 - X z - Y z + C) / ((1 - X z) * (1 - Y z)) - 1‖ ≤ _
      have he : (1 - C) * (1 - X z - Y z + C) / ((1 - X z) * (1 - Y z)) - 1 =
          -((X z - C) * (Y z - C) / ((1 - X z) * (1 - Y z))) := by
        field_simp [hx0, hy0] <;> ring
      rw [he, norm_neg, norm_div, norm_mul, norm_mul]
      have hden : (1 / 2 : ℝ) * (1 / 2) ≤ ‖1-X z‖ * ‖1-Y z‖ :=
        mul_le_mul hxden hyden (by norm_num) (norm_nonneg _)
      apply (div_le_iff₀ (show 0 < ‖1-X z‖ * ‖1-Y z‖ by linarith)).mpr
      have hxc : ‖X z-C‖ ≤ 2*r := (norm_sub_le _ _).trans (by linarith)
      have hyc : ‖Y z-C‖ ≤ 2*r := (norm_sub_le _ _).trans (by linarith)
      calc
        _ ≤ (2*r)*(2*r) := mul_le_mul hxc hyc (norm_nonneg _) (by positivity)
        _ = (16 * r^2) * ((1/2)*(1/2)) := by ring
        _ ≤ (16 * r^2) * (‖1-X z‖ * ‖1-Y z‖) := mul_le_mul_of_nonneg_left hden (by positivity)
        _ = _ := by simp only [r, inv_pow]
  · simp only [lFac, ite_eq_right hp, sub_self, norm_zero]
    exact ⟨differentiableAt_const (0 : ℂ), by positivity⟩

private lemma prodA_diff (q : ℕ) {A B : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) {c d z : ℂ} (hX : 1 < (A z + d).re)
    (hY : 1 < (B z + c).re) (hC : 1 < (c + d).re) :
    DifferentiableAt ℂ (fun v => prodA q (A v) (B v) c d) z := by
  let U : Set ℂ := {v | 1 < (A v + d).re} ∩ {v | 1 < (B v + c).re}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp (hA.continuous.add continuous_const))).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp (hB.continuous.add continuous_const)))
  have hz : z ∈ U := ⟨hX,hY⟩
  let f (p : ℕ) (v : ℂ) := lFac q p (A v) (B v) c d - 1
  have hd (p : ℕ) : DifferentiableOn ℂ (f p) U :=
    fun v hv => (local_control q p (hA v) (hB v) hv.1 hv.2 hC).1.differentiableWithinAt
  have hu : Summable (fun p : ℕ => 16 * ((p : ℝ)^2)⁻¹) :=
    ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide)).mul_left 16
  have hprod : HasProdLocallyUniformlyOn (fun p v => 1 + f p v)
      (fun v => ∏' p : ℕ, (1 + f p v)) U :=
    hu.hasProdLocallyUniformlyOn_nat_one_add hU
      (.of_forall fun p v hv => (local_control q p (hA v) (hB v) hv.1 hv.2 hC).2)
      (fun p => (hd p).continuousOn)
  have hhol : DifferentiableOn ℂ (fun v => ∏' p : ℕ, (1 + f p v)) U :=
    (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hprod).differentiableOn
      (.of_forall fun S => DifferentiableOn.fun_finsetProd
        (fun p _ => (differentiableOn_const (1 : ℂ)).add (hd p))) hU
  have he : (fun v => ∏' p : ℕ, (1 + f p v)) = fun v => prodA q (A v) (B v) c d := by
    funext v
    apply tprod_congr
    intro p
    dsimp only [f]
    ring
  rw [← he]
  exact (hhol z hz).differentiableAt (hU.mem_nhds hz)

private lemma reg_diff (q : ℕ) {A B : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) {c d z : ℂ} (hX : 1 < (A z + d).re)
    (hY : 1 < (B z + c).re) (hC : 1 < (c + d).re) :
    DifferentiableAt ℂ (fun v => reg q (A v) (B v) c d) z := by
  have h1 := (eFac_diff q (A z + B z)).comp z ((hA z).add (hB z))
  have h2 := (zq_diff q hX).comp z ((hA z).add_const d)
  have h3 := (zq_diff q hY).comp z ((hB z).add_const c)
  exact ((h1.mul (differentiableAt_const (zq q (c + d)))).div (h2.mul h3)
    (mul_ne_zero (zq_ne q hX) (zq_ne q hY))).mul (prodA_diff q hA hB hX hY hC)



private def primSet (q : ℕ) [NeZero q] : Finset (DirichletCharacter ℂ q) := by
  classical
  exact Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ.IsPrimitive

private def cnt (q : ℕ) [NeZero q] (e : ℕ) : ℕ := by
  classical
  exact ((primSet q).filter fun χ => χ (-1 : ZMod q) = (-1 : ℂ)^e).card

private def xf (q e : ℕ) (z : ℂ) : ℂ :=
  ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - z) * Complex.Gamma ((1 - z + (e : ℂ)) / 2) /
    Complex.Gamma ((z + (e : ℂ)) / 2)

private def hwgt (q : ℕ) [NeZero q] (a b : ℂ) : ℂ :=
  (cnt q 0 : ℂ) * xf q 0 a * xf q 0 b + (cnt q 1 : ℂ) * xf q 1 a * xf q 1 b

private lemma parity_count (q : ℕ) [NeZero q] : cnt q 0 + cnt q 1 = (primSet q).card := by
  classical
  have hsign (χ : DirichletCharacter ℂ q) :
      χ (-1 : ZMod q) = (-1 : ℂ) ↔ χ (-1 : ZMod q) ≠ (1 : ℂ) := by
    constructor
    · intro hn hp
      have : (1 : ℂ) = -1 := hp.symm.trans hn
      norm_num at this
    · intro h
      exact χ.even_or_odd.resolve_left h
  unfold cnt
  simp only [pow_zero, pow_one]
  have he : ((primSet q).filter fun χ => χ (-1 : ZMod q) = (-1 : ℂ)) =
      ((primSet q).filter fun χ => ¬ χ (-1 : ZMod q) = (1 : ℂ)) := by
    ext χ
    simp only [Finset.mem_filter, hsign]
  rw [he]
  exact Finset.card_filter_add_card_filter_not (s := primSet q) _

private lemma qpi_ne {q : ℕ} (hq : 1 < q) : (q : ℂ) / (Real.pi : ℂ) ≠ 0 :=
  div_ne_zero (by exact_mod_cast (by omega : q ≠ 0)) (by exact_mod_cast Real.pi_ne_zero)

private lemma gamma_pos (e : ℕ) {z : ℂ} (hz : z.re = 1/2) :
    0 < ((z + (e : ℂ)) / 2).re := by
  have he : 0 ≤ (e : ℝ) := Nat.cast_nonneg e
  simp only [Complex.div_ofNat_re, Complex.add_re, Complex.natCast_re, hz]
  linarith

private lemma xf_diff {q : ℕ} (hq : 1 < q) (e : ℕ) {z : ℂ} (hz : z.re = 1/2) :
    DifferentiableAt ℂ (xf q e) z := by
  have hzr : (1-z).re = 1/2 := by rw [Complex.sub_re, Complex.one_re, hz]; norm_num
  let A (w : ℂ) := (1-w+(e:ℂ))/2
  let B (w : ℂ) := (w+(e:ℂ))/2
  have hA : DifferentiableAt ℂ A z := by dsimp [A]; fun_prop
  have hB : DifferentiableAt ℂ B z := by dsimp [B]; fun_prop
  have hpow : DifferentiableAt ℂ (fun w : ℂ => ((q:ℂ)/(Real.pi:ℂ)) ^ (1/2-w)) z :=
    ((differentiableAt_const (1 / 2 : ℂ)).sub differentiableAt_id).const_cpow (.inl (qpi_ne hq))
  have hdA := (Complex.hasDerivAt_Gamma_of_re_pos (gamma_pos e hzr)).differentiableAt.comp z hA
  have hdB := (Complex.hasDerivAt_Gamma_of_re_pos (gamma_pos e hz)).differentiableAt.comp z hB
  exact (hpow.mul hdA).div hdB (Complex.Gamma_ne_zero_of_re_pos (gamma_pos e hz))

private lemma xf_pair {q : ℕ} (hq : 1 < q) (e : ℕ) {a b : ℂ}
    (ha : a.re = 1/2) (hb : b.re = 1/2) (hab : a+b=1) : xf q e a * xf q e b = 1 := by
  have ha' : 1-b=a := by linear_combination -hab
  have hb' : 1-a=b := by linear_combination -hab
  have hga := Complex.Gamma_ne_zero_of_re_pos (gamma_pos e ha)
  have hgb := Complex.Gamma_ne_zero_of_re_pos (gamma_pos e hb)
  calc
    _ = ((q:ℂ)/(Real.pi:ℂ))^(1/2-a) * ((q:ℂ)/(Real.pi:ℂ))^(1/2-b) := by
      unfold xf
      rw [hb', ha']
      field_simp [hga, hgb]
    _ = 1 := by
      rw [← Complex.cpow_add _ _ (qpi_ne hq)]
      have he : (1/2-a)+(1/2-b) = 0 := by linear_combination -hab
      rw [he, Complex.cpow_zero]

private lemma hwgt_diff {q : ℕ} [NeZero q] (hq : 1 < q) {a : ℂ} (ha : a.re=1/2) (b : ℂ) :
    DifferentiableAt ℂ (fun z => hwgt q z b) a :=
  ((((differentiableAt_const (cnt q 0 : ℂ)).mul (xf_diff hq 0 ha)).mul (differentiableAt_const (xf q 0 b))).add
    (((differentiableAt_const (cnt q 1 : ℂ)).mul (xf_diff hq 1 ha)).mul (differentiableAt_const (xf q 1 b))))

private lemma hwgt_diag {q : ℕ} [NeZero q] (hq : 1 < q) {a b : ℂ}
    (ha : a.re=1/2) (hb : b.re=1/2) (hab : a+b=1) : hwgt q a b = ((primSet q).card : ℂ) := by
  unfold hwgt
  rw [mul_assoc, mul_assoc, xf_pair hq 0 ha hb hab, xf_pair hq 1 ha hb hab, mul_one, mul_one,
    ← Nat.cast_add, parity_count]



private lemma cancel_poles {a : ℂ} {F G : ℂ → ℂ} (hF : DifferentiableAt ℂ F a)
    (hG : DifferentiableAt ℂ G a) (he : F a = G a) :
    ∃ V : ℂ, Tendsto (fun z => F z * riemannZeta (1 + (z-a)) + G z * riemannZeta (1 - (z-a)))
      (𝓝[≠] a) (𝓝 V) := by
  have plus : Tendsto (fun z : ℂ => 1+(z-a)) (𝓝[≠] a) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : ContinuousAt (fun z : ℂ => 1+(z-a)) a := by fun_prop
      simpa using ht.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change z ≠ a at hz
      change 1 + (z-a) ≠ 1
      intro h
      apply hz
      linear_combination h
  have minus : Tendsto (fun z : ℂ => 1-(z-a)) (𝓝[≠] a) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : ContinuousAt (fun z : ℂ => 1-(z-a)) a := by fun_prop
      simpa using ht.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change z ≠ a at hz
      change 1 - (z-a) ≠ 1
      intro h
      apply hz
      linear_combination -h
  have fL : Tendsto F (𝓝[≠] a) (𝓝 (F a)) := hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have gL : Tendsto G (𝓝[≠] a) (𝓝 (G a)) := hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have lim := ((fL.mul (tendsto_riemannZeta_sub_one_div.comp plus)).add
    (gL.mul (tendsto_riemannZeta_sub_one_div.comp minus))).add (hF.sub hG).hasDerivAt.tendsto_slope
  refine ⟨_, lim.congr fun z => ?_⟩
  change F z * (riemannZeta (1+(z-a)) - 1/((1+(z-a))-1)) +
    G z * (riemannZeta (1-(z-a)) - 1/((1-(z-a))-1)) + slope (F-G) a z = _
  rw [slope_def_field, show 1 + (z-a) - 1 = z-a by ring,
    show 1 - (z-a) - 1 = -(z-a) by ring]
  simp only [Pi.sub_apply, he, sub_self, sub_zero, div_eq_mul_inv, inv_neg]
  ring

private lemma diagonal (q : ℕ) [NeZero q] (hq : 1 < q) (η : ℝ) (hη : 0 < η)
    (_ : η ≤ 1/16) (a b s t : ℂ)
    (hBox : a.re = 1/2 ∧ b.re = 1/2 ∧ s.re = 1/2+η ∧ t.re = 1/2+η ∧
      max (max |a.im| |b.im|) (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q:ℝ)))
    (hab : a+b=1) :
    ∃ V : ℂ, if a+b=1 then Tendsto (fun z : ℂ =>
        ((primSet q).card : ℂ) * mainZ q z b s t + hwgt q z b * mainZ q (1-b) (1-z) s t)
        (𝓝[≠] a) (𝓝 V)
      else V = ((primSet q).card : ℂ) * mainZ q a b s t + hwgt q a b * mainZ q (1-b) (1-a) s t := by
  rcases hBox with ⟨ha,hb,hs,ht,_⟩
  have ha' : 1-b=a := by linear_combination -hab
  have hb' : 1-a=b := by linear_combination -hab
  have hX : 1 < (a+t).re := by rw [Complex.add_re, ha, ht]; linarith
  have hY : 1 < (b+s).re := by rw [Complex.add_re, hb, hs]; linarith
  have hC : 1 < (s+t).re := by rw [Complex.add_re, hs, ht]; linarith
  let F (z : ℂ) := ((primSet q).card : ℂ) * reg q z b s t
  let G (z : ℂ) := hwgt q z b * reg q (1-b) (1-z) s t
  have dF : DifferentiableAt ℂ F a := by
    apply (differentiableAt_const ((primSet q).card : ℂ)).mul
    exact reg_diff q (A := id) (B := fun _ => b) differentiable_id (differentiable_const b) hX hY hC
  have dG : DifferentiableAt ℂ G a := by
    apply (hwgt_diff hq ha b).mul
    apply reg_diff q (A := fun _ => 1-b) (B := fun v => 1-v)
      (differentiable_const (1-b)) ((differentiable_const (1 : ℂ)).sub differentiable_id)
    · simpa only [ha'] using hX
    · simpa only [hb'] using hY
    · exact hC
  have hFG : F a = G a := by
    dsimp only [F, G]
    rw [hwgt_diag hq ha hb hab, ha', hb']
  obtain ⟨V,hV⟩ := cancel_poles dF dG hFG
  refine ⟨V, ?_⟩
  rw [ite_eq_left hab]
  refine hV.congr fun z => ?_
  have h1 : 1+(z-a) = z+b := by linear_combination -hab
  have h2 : 1-(z-a) = (1-b)+(1-z) := by linear_combination hab
  simp only [F, G, mainZ_fact, h1, h2]
  ring

end
end GouDiagonalLimit


theorem Conjectures.Goldbach.GouDirichletRemovableMainTerm : (by
  classical
  exact let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let SS := fun N : ℕ => 2 * C₀ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let raw := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * Zq q a b s t + Hq q a b * Zq q (1-b) (1-a) s t
    let box := fun (q : ℕ) (η : ℝ) (a b s t : ℂ) =>
      a.re = 1/2 ∧ b.re = 1/2 ∧ s.re = 1/2+η ∧ t.re = 1/2+η ∧
      max (max |a.im| |b.im|) (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ))
    let M := fun (q : ℕ) [NeZero q] (a b s t V : ℂ) =>
      if a+b=1 then Filter.Tendsto (fun z : ℂ => raw q z b s t)
        (nhdsWithin a {a}ᶜ) (nhds V) else V = raw q a b s t

    ∀ (q : ℕ) [NeZero q], 1 < q → ∀ η : ℝ, 0 < η → η ≤ 1/16 →
      ∀ a b s t : ℂ, box q η a b s t → a+b=1 →
        ∃ V : ℂ, M q a b s t V) := by
  classical
  exact GouDiagonalLimit.diagonal
