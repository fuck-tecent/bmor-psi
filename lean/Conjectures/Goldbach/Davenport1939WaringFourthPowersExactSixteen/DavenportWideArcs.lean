import Mathlib
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace DavenportWideArcs

/-- Closed major arc centred at a/q, with width parameter r/q. -/
def arc (r : ℝ) (q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ)/q - r/q) ((a : ℝ)/q + r/q)

def numerators (q : ℕ) : Finset ℕ :=
  (Finset.range (q+1)).filter fun a => a.Coprime q

def band (Q : ℕ) (r : ℝ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 Q, ⋃ a ∈ numerators q, arc r q a

theorem measurableSet_band (Q : ℕ) (r : ℝ) : MeasurableSet (band Q r) := by
  unfold band
  refine MeasurableSet.biUnion (Set.to_countable _) fun q _ => ?_
  exact MeasurableSet.biUnion (Set.to_countable _) fun a _ => measurableSet_Icc

private theorem cross_ne {a b q s : ℕ} (hq : 0 < q) (hs : 0 < s)
    (ha : a.Coprime q) (hb : b.Coprime s)
    (hd : (q,a) ≠ (s,b)) : a*s ≠ b*q := by
  intro he
  have hqs : q ∣ s := ha.symm.dvd_of_dvd_mul_left ⟨b, he.trans (Nat.mul_comm _ _)⟩
  have hsq : s ∣ q := hb.symm.dvd_of_dvd_mul_left ⟨a, he.symm.trans (Nat.mul_comm _ _)⟩
  have hqe := Nat.dvd_antisymm hqs hsq
  subst s
  exact hd (by rw [Nat.mul_right_cancel hq he])

/-- Distinct reduced arcs are disjoint provided twice the maximal scaled radius is less than one. -/
theorem disjoint_arc {Q q s a b : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (ht : 2*r*Q < 1) (hq : 0 < q) (hs : 0 < s)
    (hqQ : q ≤ Q) (hsQ : s ≤ Q)
    (ha : a.Coprime q) (hb : b.Coprime s)
    (hd : (q,a) ≠ (s,b)) : Disjoint (arc r q a) (arc r s b) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hne : (a : ℤ)*s - (b : ℤ)*q ≠ 0 := by
    intro he
    have h' := sub_eq_zero.mp he
    exact cross_ne hq hs ha hb hd (by exact_mod_cast h')
  have hcross : (1 : ℝ) ≤ |(a : ℝ)*s - (b : ℝ)*q| := by
    have h := Int.one_le_abs hne
    exact_mod_cast h
  have hx' : (a : ℝ)/q - r/q ≤ x ∧ x ≤ (a : ℝ)/q + r/q := hx
  have hy' : (b : ℝ)/s - r/s ≤ x ∧ x ≤ (b : ℝ)/s + r/s := hy
  have hdist : |(a : ℝ)/q - (b : ℝ)/s| ≤ r/q + r/s := by
    apply abs_sub_le_iff.mpr
    constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]
  rw [div_sub_div _ _ hq'.ne' hs'.ne', abs_div,
    abs_of_pos (mul_pos hq' hs'), div_le_iff₀ (mul_pos hq' hs')] at hdist
  have he : (r/(q:ℝ)+r/(s:ℝ))*((q:ℝ)*s) = r*((q:ℝ)+s) := by field_simp; ring
  rw [he, mul_comm (q:ℝ) (b:ℝ)] at hdist
  have hmax : (q : ℝ) + (s : ℝ) ≤ 2 * (Q : ℝ) := by
    have h₁ : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have h₂ : (s : ℝ) ≤ Q := by exact_mod_cast hsQ
    linarith
  have hm := mul_le_mul_of_nonneg_left hmax hr
  linarith

theorem arc_volume (r : ℝ) (q a : ℕ) :
    volume (arc r q a) = ENNReal.ofReal (2*r/q) := by
  rw [arc, Real.volume_Icc]
  congr 1
  ring

private theorem denom_band_volume_le (r : ℝ) (q : ℕ) (hr : 0 ≤ r) (hq : 0 < q) :
    volume (⋃ a ∈ numerators q, arc r q a) ≤ ENNReal.ofReal (4*r) := by
  calc
    _ ≤ ∑ a ∈ numerators q, volume (arc r q a) :=
      measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (↑(numerators q).card * (2*r/q)) := by
      simp_rw [arc_volume]
      rw [← ENNReal.ofReal_sum_of_nonneg (by intro _ _; positivity)]
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hc : (numerators q).card ≤ q+1 := by
        unfold numerators
        exact (Finset.card_filter_le _ _).trans (by simp)
      have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have hc' : (↑(numerators q).card : ℝ) ≤ (q : ℝ)+1 := by exact_mod_cast hc
      rw [← mul_div_assoc, div_le_iff₀ (by linarith : (0:ℝ) < q)]
      nlinarith [mul_le_mul_of_nonneg_right hc' (show 0 ≤ 2*r by positivity),
        mul_nonneg (show 0 ≤ (q : ℝ)-1 by linarith) hr]

theorem band_volume_le (Q : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    volume (band Q r) ≤ ENNReal.ofReal (4*r*Q) := by
  unfold band
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, volume (⋃ a ∈ numerators q, arc r q a) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, ENNReal.ofReal (4*r) := by
      apply Finset.sum_le_sum
      intro q hq
      exact denom_band_volume_le r q hr ((Finset.mem_Icc.mp hq).1)
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (by intro _ _; positivity)]
      simp [Nat.card_Icc, nsmul_eq_mul, mul_comm]

def cut (P : ℕ) : ℕ := ⌊(P:ℝ)^(3/4:ℝ)⌋₊
def span (P : ℕ) : ℝ := (P:ℝ)^(-13/4:ℝ)

private theorem span_cut_bound {P : ℕ} (hP : 0 < P) : span P * cut P ≤ (P:ℝ)^(-5/2:ℝ) := by
  have hP' : (0:ℝ) < P := by exact_mod_cast hP
  have hc : (cut P : ℝ) ≤ (P:ℝ)^(3/4:ℝ) := Nat.floor_le (by positivity)
  calc
    _ ≤ span P * (P:ℝ)^(3/4:ℝ) := mul_le_mul_of_nonneg_left hc (by unfold span; positivity)
    _ = _ := by rw [span, ← Real.rpow_add hP']; norm_num

theorem quartic_band_volume {P : ℕ} (hP : 0 < P) :
    volume (band (cut P) (span P)) ≤ ENNReal.ofReal (4*(P:ℝ)^(-5/2:ℝ)) := by
  refine (band_volume_le (cut P) (span P) (by unfold span; positivity)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (span_cut_bound hP) (by norm_num)

theorem quartic_span_cut_small {P : ℕ} (hP : 2 ≤ P) : 2*span P*cut P < 1 := by
  have hp : (2:ℝ) ≤ P := by exact_mod_cast hP
  have hep : (P:ℝ)^(-5/2:ℝ) ≤ (P:ℝ)^(-2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hs : (P:ℝ)^(-2:ℝ) ≤ (1/4:ℝ) := by
    rw [Real.rpow_neg (by linarith : 0 ≤ (P:ℝ)), ← one_div,
      show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      div_le_iff₀ (by positivity : 0 < (P:ℝ)^2)]
    nlinarith
  rw [mul_assoc]
  linarith [span_cut_bound (show 0<P by omega)]

/-- Dirichlet approximation for the widened complement, including the exact three-term
rational input to the shift kernel (Wooley, IMRN 2012, equation (2.13), with 2015 correction). -/
theorem quartic_minor_dirichlet {P : ℕ} (hP : 2 ≤ P) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hminor : α ∉ band (cut P) (span P)) :
    ∃ q a : ℕ, cut P < q ∧ (q:ℝ) ≤ (P:ℝ)^(13/4:ℝ) ∧ a.Coprime q ∧
      |α - (a:ℝ)/q| ≤ 1/(q:ℝ)^2 ∧ |(q:ℝ)*α-a| ≤ span P ∧
      (q:ℝ)⁻¹ + (P:ℝ)⁻¹ + (q:ℝ)*(P:ℝ)^(-4:ℝ) ≤ 3*(P:ℝ)^(-3/4:ℝ) := by
  have hPR : (2:ℝ) ≤ P := by exact_mod_cast hP
  have hP1 : (1:ℝ) ≤ P := by linarith
  have hPpos : (0:ℝ) < P := by linarith
  let T := ⌊(P:ℝ)^(13/4:ℝ)⌋₊
  have hT : 1 ≤ T := by
    apply Nat.le_floor
    simp only [Nat.cast_one]
    exact Real.one_le_rpow hP1 (by norm_num)
  obtain ⟨v, hv, hvT⟩ := Real.exists_rat_abs_sub_le_and_den_le α (show 0 < T by omega)
  let q := v.den
  have hq : 0 < q := v.den_pos
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hqT : q ≤ T := hvT
  have hqT' : (q:ℝ) ≤ T := by exact_mod_cast hqT
  have hspan : 1 / ((T:ℝ)+1) ≤ span P := by
    rw [span, show (-13/4:ℝ) = -(13/4) by ring, Real.rpow_neg hPpos.le, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact (Nat.lt_floor_add_one ((P:ℝ)^(13/4:ℝ))).le
  have hnumRat : (v:ℝ) = (v.num:ℝ)/(q:ℝ) := Rat.cast_def v
  have hv' : |α-(v.num:ℝ)/(q:ℝ)| ≤ (1 / ((T:ℝ)+1))/(q:ℝ) := by
    rw [← hnumRat, div_div]
    exact hv
  have hm : |(q:ℝ)*α-(v.num:ℝ)| ≤ 1/((T:ℝ)+1) := by
    have hprod := mul_le_mul_of_nonneg_right hv' hqR.le
    have he : (α-(v.num:ℝ)/(q:ℝ))*(q:ℝ) = (q:ℝ)*α-(v.num:ℝ) := by
      rw [sub_mul, div_mul_cancel₀ _ hqR.ne', mul_comm α]
    rw [← he, abs_mul, abs_of_pos hqR]
    simpa [hqR.ne'] using hprod
  have habs : |(q:ℝ)*α-(v.num:ℝ)| < 1 := hm.trans_lt (by
    have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
    rw [div_lt_iff₀ (by positivity)]
    linarith)
  have hv0 : 0 ≤ v.num := by
    by_contra! h
    have hn : (v.num:ℝ) ≤ -1 := by exact_mod_cast (show v.num ≤ -1 by omega)
    have hz := (abs_lt.mp habs).2
    have hp := mul_nonneg hqR.le hα.1
    linarith
  have hvq : v.num ≤ (q:ℤ) := by
    by_contra! h
    have hn : (q:ℝ)+1 ≤ (v.num:ℝ) := by
      exact_mod_cast (show (q:ℤ)+1 ≤ v.num by omega)
    have hz := (abs_lt.mp habs).1
    have hp := mul_le_mul_of_nonneg_left hα.2 hqR.le
    linarith
  let a := v.num.natAbs
  have haInt : (a:ℤ) = v.num := Int.natAbs_of_nonneg hv0
  have haR : (a:ℝ) = (v.num:ℝ) := by exact_mod_cast haInt
  have haq : a ≤ q := by exact_mod_cast (haInt.trans_le hvq)
  have hac : a.Coprime q := v.reduced
  have hcenter : |α-(a:ℝ)/(q:ℝ)| ≤ span P / (q:ℝ) := by
    rw [haR]
    exact hv'.trans (div_le_div_of_nonneg_right hspan hqR.le)
  have hqc : cut P < q := by
    by_contra! hle
    apply hminor
    unfold band
    refine Set.mem_iUnion₂.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq,hle⟩, ?_⟩
    refine Set.mem_iUnion₂.mpr ⟨a, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hac⟩
    · change (a:ℝ)/(q:ℝ)-span P/q ≤ α ∧ α ≤ (a:ℝ)/q+span P/q
      exact ⟨by linarith [(abs_le.mp hcenter).1], by linarith [(abs_le.mp hcenter).2]⟩
  have hqB : (q:ℝ) ≤ (P:ℝ)^(13/4:ℝ) := hqT'.trans (Nat.floor_le (by positivity))
  have hsq : |α-(a:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ)^2 := by
    rw [haR, pow_two, ← div_div]
    exact hv'.trans (div_le_div_of_nonneg_right
      (one_div_le_one_div_of_le hqR (by linarith)) hqR.le)
  have hr : |(q:ℝ)*α-(a:ℝ)| ≤ span P := by rw [haR]; exact hm.trans hspan
  refine ⟨q,a,hqc,hqB,hac,hsq,hr,?_⟩
  have hb : (P:ℝ)^(3/4:ℝ) ≤ (q:ℝ) := by
    apply (Nat.lt_floor_add_one ((P:ℝ)^(3/4:ℝ))).le.trans
    exact_mod_cast (show cut P + 1 ≤ q by omega)
  have hInv : (q:ℝ)⁻¹ ≤ (P:ℝ)^(-3/4:ℝ) := by
    rw [show (-3/4:ℝ) = -(3/4) by ring, Real.rpow_neg hPpos.le]
    exact (inv_le_inv₀ hqR (by positivity)).2 hb
  have hPinv : (P:ℝ)⁻¹ ≤ (P:ℝ)^(-3/4:ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have hMul : (q:ℝ)*(P:ℝ)^(-4:ℝ) ≤ (P:ℝ)^(-3/4:ℝ) := by
    calc
      _ ≤ (P:ℝ)^(13/4:ℝ)*(P:ℝ)^(-4:ℝ) :=
        mul_le_mul_of_nonneg_right hqB (by positivity)
      _ = _ := by rw [← Real.rpow_add hPpos]; norm_num
  linarith

/-- Widening the arcs preserves a pointwise error of order P^(3/4) even with
the elementary (rather than optimised) Waring major-arc approximation. -/
theorem quartic_major_error_scale {P q : ℕ} (hP : 2 ≤ P) (hq : 0 < q) (hqC : q ≤ cut P)
    {β : ℝ} (hβ : |β| ≤ span P/(q:ℝ)) :
    1 + 2*(q:ℝ)*(1+2*Real.pi*|β| *(P:ℝ)^4)
      ≤ (3+4*Real.pi)*(P:ℝ)^(3/4:ℝ) := by
  have hP2 : (2:ℝ) ≤ P := by exact_mod_cast hP
  have hPpos : (0:ℝ) < P := by linarith
  have hqpos : (0:ℝ) < q := by exact_mod_cast hq
  have hqB : (q:ℝ) ≤ (P:ℝ)^(3/4:ℝ) :=
    (by exact_mod_cast hqC : (q:ℝ) ≤ cut P).trans (Nat.floor_le (by positivity))
  have hβ' : |β| *(q:ℝ) ≤ span P := (le_div_iff₀ hqpos).mp hβ
  have hR : span P * (P:ℝ)^4 = (P:ℝ)^(3/4:ℝ) := by
    rw [span, ← Real.rpow_natCast, ← Real.rpow_add hPpos]
    norm_num
  have hscaled : |β| *(q:ℝ)*(P:ℝ)^4 ≤ (P:ℝ)^(3/4:ℝ) := by
    rw [← hR]
    exact mul_le_mul_of_nonneg_right hβ' (by positivity)
  have hOne : (1:ℝ) ≤ (P:ℝ)^(3/4:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  calc
    _ = 1+2*(q:ℝ)+4*Real.pi*(|β| *(q:ℝ)*(P:ℝ)^4) := by ring
    _ ≤ (3+4*Real.pi)*(P:ℝ)^(3/4:ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hscaled (by positivity : 0 ≤ 4*Real.pi)]

theorem quartic_major_error_moment {P : ℕ} (hP : 0 < P) {E : ℝ → ℂ} {C : ℝ}
    (hE : IntegrableOn (fun x => ‖E x‖^(16:ℕ)) (band (cut P) (span P)))
    (hpoint : ∀ x ∈ band (cut P) (span P), ‖E x‖ ≤ C*(P:ℝ)^(3/4:ℝ)) :
    (∫ x in band (cut P) (span P), ‖E x‖^(16:ℕ)) ≤ 4*C^16*(P:ℝ)^(19/2:ℝ) := by
  let S := band (cut P) (span P)
  have hP' : (0:ℝ) < P := by exact_mod_cast hP
  have hvol := quartic_band_volume hP
  have hfin : volume S ≠ ⊤ := (hvol.trans_lt ENNReal.ofReal_lt_top).ne
  have hm : (volume S).toReal ≤ 4*(P:ℝ)^(-5/2:ℝ) := by
    have H := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hvol
    rw [ENNReal.toReal_ofReal (by positivity)] at H
    exact H
  have hc : 0 ≤ (C*(P:ℝ)^(3/4:ℝ))^(16:ℕ) := by positivity
  calc
    _ ≤ ∫ _ in S, (C*(P:ℝ)^(3/4:ℝ))^(16:ℕ) := by
      apply setIntegral_mono_on hE (integrableOn_const hfin) (measurableSet_band _ _)
      intro x hx
      exact pow_le_pow_left₀ (norm_nonneg (E x)) (hpoint x hx) _
    _ = (volume S).toReal*(C*(P:ℝ)^(3/4:ℝ))^(16:ℕ) := by
      rw [setIntegral_const, measureReal_def, smul_eq_mul]
    _ ≤ (4*(P:ℝ)^(-5/2:ℝ))*(C*(P:ℝ)^(3/4:ℝ))^(16:ℕ) :=
      mul_le_mul_of_nonneg_right hm hc
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast ((P:ℝ)^(3/4:ℝ)), ← Real.rpow_mul hP'.le]
      rw [show (3/4:ℝ)*((16:ℕ):ℝ) = (12:ℝ) by norm_num]
      calc
        _ = 4*C^16*((P:ℝ)^(-5/2:ℝ)*(P:ℝ)^(12:ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hP']; norm_num

end DavenportWideArcs

