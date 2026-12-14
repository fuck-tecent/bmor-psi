import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.MinorArcProjection

namespace Goldbach.IsolatedLoggap.MinorArc

open Set Finset MeasureTheory

noncomputable section

def arcRadius (P X : ℕ) : ℝ := (P : ℝ) / X

def physicalArc (W P X q a : ℕ) : Set ℝ :=
  {α | |α - (a : ℝ) / (q * W : ℕ)| ≤ arcRadius P X}

private lemma scaled_thin {W P X : ℕ} (hX : 0 < X)
    (hthin : (2 : ℝ) * W * (P : ℝ) ^ 3 < X) :
    2 * (W : ℝ) * arcRadius P X * (P : ℝ) ^ 2 < 1 := by
  rw [show 2 * (W : ℝ) * arcRadius P X * (P : ℝ) ^ 2 =
      (2 * (W : ℝ) * (P : ℝ) ^ 3) / (X : ℝ) by unfold arcRadius; ring]
  exact (div_lt_one (Nat.cast_pos.mpr hX)).2 hthin

private lemma den_nat_div_eq {q a : ℕ} (hq : 0 < q) (ha : q.Coprime a) :
    ((a : ℚ) / (q : ℚ)).den = q := by
  simpa using Rat.den_div_eq_of_coprime (Nat.cast_pos.mpr hq : (0 : ℤ) < q)
    (show (a : ℤ).natAbs.Coprime (q : ℤ).natAbs by simpa using ha.symm)

private lemma scale_arc_iff {W P X q a : ℕ} (hW : 0 < W) (hq : 0 < q) {α : ℝ} :
    α ∈ physicalArc W P X q a ↔ |(W : ℝ) * α - (a : ℝ) / q| ≤ (W : ℝ) * P / X := by
  have hWr : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have heq : (W : ℝ) * α - (a : ℝ) / q =
      (W : ℝ) * (α - (a : ℝ) / (q * W : ℕ)) := by
    push_cast
    field_simp
  change |α - (a : ℝ) / (q * W : ℕ)| ≤ arcRadius P X ↔ _
  rw [heq, abs_mul, abs_of_pos hWr, mul_div_assoc]
  exact (mul_le_mul_iff_right₀ hWr).symm



theorem mem_majorArcs_iff_on_period {W P X : ℕ} (hW : 0 < W) (hP : 0 < P)
    (hX : 0 < X) (hthin : (2 : ℝ) * W * (P : ℝ) ^ 3 < X) {α : ℝ}
    (hα : α ∈ Set.Ico (-arcRadius P X) (1 - arcRadius P X)) :
    (W : ℝ) * α ∈ majorArcs W P X ↔
      ∃ q a : ℕ, 0 < q ∧ q ≤ P ∧ a < q * W ∧ q.Coprime a ∧ α ∈ physicalArc W P X q a := by
  have hWr : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hR : 0 ≤ arcRadius P X := by unfold arcRadius; positivity
  constructor
  · rintro ⟨r, hrP, hr⟩
    have hq : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
    have hrP' : (r.den : ℝ) ≤ (P : ℝ) ^ 2 := (Nat.cast_le.mpr hrP).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hP1 (show 1 ≤ 2 by decide))
    have hsmall : 2 * (W : ℝ) * arcRadius P X * r.den < 1 := by
      exact (mul_le_mul_of_nonneg_left hrP' (by positivity)).trans_lt (scaled_thin hX hthin)
    change |(W : ℝ) * α - (r : ℝ)| ≤ (W : ℝ) * P / X at hr
    rw [mul_div_assoc] at hr
    obtain ⟨hlo, hhi⟩ := abs_le.mp hr
    have hαlo := mul_le_mul_of_nonneg_left hα.1 hWr.le
    have hαhi := mul_lt_mul_of_pos_left hα.2 hWr
    have hlow : -(2 * (W : ℝ) * arcRadius P X) ≤ (r : ℝ) := by
      unfold arcRadius at hαlo ⊢
      nlinarith only [hαlo, hhi]
    have hhigh : (r : ℝ) < W := by
      unfold arcRadius at hαhi
      nlinarith only [hαhi, hlo]
    rw [Rat.cast_def, le_div_iff₀ hq] at hlow
    rw [Rat.cast_def, div_lt_iff₀ hq, mul_comm (W : ℝ)] at hhigh
    have hnum : 0 ≤ r.num := by
      have hminus : (-1 : ℤ) < r.num := by
        exact_mod_cast (show (-1 : ℝ) < (r.num : ℝ) by
          unfold arcRadius at hsmall hlow
          nlinarith only [hsmall, hlow])
      omega
    have hcast : (r.num.natAbs : ℤ) = r.num := by
      rw [Int.natCast_natAbs, abs_of_nonneg hnum]
    have hcastr : (r.num.natAbs : ℝ) = (r.num : ℝ) := by
      calc (r.num.natAbs : ℝ) = ((r.num.natAbs : ℤ) : ℝ) := by simp
           _ = (r.num : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) hcast
    refine ⟨r.den, r.num.natAbs, r.pos, hrP, ?_, r.reduced.symm, ?_⟩
    · exact_mod_cast (show (r.num.natAbs : ℝ) < (r.den : ℝ) * W by rwa [hcastr])
    · apply (scale_arc_iff hW r.pos).2
      rw [hcastr, ← Rat.cast_def, mul_div_assoc]
      exact hr
  · rintro ⟨q, a, hq, hqP, _, ha, hmem⟩
    refine ⟨(a : ℚ) / (q : ℚ), by rwa [den_nat_div_eq hq ha], ?_⟩
    push_cast
    exact (scale_arc_iff hW hq).1 hmem

private lemma den_separation {r s : ℚ} (hne : r ≠ s) :
    1 / ((r.den : ℝ) * (s.den : ℝ)) ≤ |(r : ℝ) - (s : ℝ)| := by
  let k : ℤ := r.num * s.den - s.num * r.den
  have hr : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have hs : (0 : ℝ) < s.den := Nat.cast_pos.mpr s.pos
  have heq : (r : ℝ) - (s : ℝ) = (k : ℝ) / ((r.den : ℝ) * (s.den : ℝ)) := by
    rw [Rat.cast_def, Rat.cast_def]
    dsimp [k]
    push_cast
    field_simp
  have hk : k ≠ 0 := by
    intro hk
    have hzero : (r : ℝ) - (s : ℝ) = 0 := by simp [heq, hk]
    exact hne (Rat.cast_injective (sub_eq_zero.mp hzero))
  have habs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  rw [heq, abs_div, abs_of_pos (mul_pos hr hs)]
  exact div_le_div_of_nonneg_right habs (by positivity)


theorem disjoint_physicalArc {W P X q t a b : ℕ} (hW : 0 < W) (hX : 0 < X)
    (hthin : (2 : ℝ) * W * (P : ℝ) ^ 3 < X) (hq : 0 < q) (ht : 0 < t)
    (hqP : q ≤ P) (htP : t ≤ P) (ha : q.Coprime a) (hb : t.Coprime b)
    (hne : q ≠ t ∨ a ≠ b) : Disjoint (physicalArc W P X q a) (physicalArc W P X t b) := by
  let r : ℚ := (a : ℚ) / (q : ℚ)
  let s : ℚ := (b : ℚ) / (t : ℚ)
  have hrd : r.den = q := den_nat_div_eq hq ha
  have hsd : s.den = t := den_nat_div_eq ht hb
  have hrs : r ≠ s := by
    intro he
    have hden : q = t := hrd.symm.trans ((congrArg Rat.den he).trans hsd)
    have hnumR : (a : ℚ) = (b : ℚ) := by
      unfold r s at he
      rw [← hden] at he
      exact (div_left_inj₀ (Nat.cast_ne_zero.mpr hq.ne')).mp he
    exact hne.elim (fun h => h hden) (fun h => h (by exact_mod_cast hnumR))
  have hsep := den_separation hrs
  rw [hrd, hsd] at hsep
  have hqt : (q : ℝ) * t ≤ (P : ℝ) ^ 2 := by
    rw [pow_two]
    gcongr
  have hqt_pos : 0 < (q : ℝ) * t := by positivity
  have hsmall : 2 * (W : ℝ) * arcRadius P X < 1 / ((q : ℝ) * t) := by
    rw [lt_div_iff₀ hqt_pos]
    exact (mul_le_mul_of_nonneg_left hqt (by unfold arcRadius; positivity)).trans_lt
      (scaled_thin hX hthin)
  refine Set.disjoint_left.2 fun α hα hβ => ?_
  have hclose₁ := (scale_arc_iff hW hq).1 hα
  have hclose₂ := (scale_arc_iff hW ht).1 hβ
  have hc : |(r : ℝ) - (s : ℝ)| ≤ 2 * (W : ℝ) * arcRadius P X := by
    dsimp [r, s]
    push_cast
    calc
      _ ≤ |(a : ℝ) / q - (W : ℝ) * α| + |(W : ℝ) * α - (b : ℝ) / t| := by
        rw [← show ((a : ℝ) / q - (W : ℝ) * α) + ((W : ℝ) * α - (b : ℝ) / t) =
          (a : ℝ) / q - (b : ℝ) / t by ring]
        exact abs_add_le _ _
      _ ≤ _ := by
        rw [abs_sub_comm ((a : ℝ) / q)]
        rw [mul_div_assoc] at hclose₁ hclose₂
        unfold arcRadius
        nlinarith only [hclose₁, hclose₂]
  exact (not_lt_of_ge (hsep.trans hc)) hsmall

theorem physicalArc_subset_period {W P X q a : ℕ} (hW : 0 < W) (hP : 0 < P) (hX : 0 < X)
    (hthin : (2 : ℝ) * W * (P : ℝ) ^ 3 < X) (hq : 0 < q) (hqP : q ≤ P) (ha : a < q * W) :
    physicalArc W P X q a ⊆ Set.Ico (-arcRadius P X) (1 - arcRadius P X) := by
  have hD : (0 : ℝ) < (q * W : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hq hW)
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hqP' : (q : ℝ) ≤ (P : ℝ) ^ 2 := (Nat.cast_le.mpr hqP).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hP1 (show 1 ≤ 2 by decide))
  have hgap : 2 * arcRadius P X * ((q * W : ℕ) : ℝ) < 1 := by
    rw [Nat.cast_mul, show 2 * arcRadius P X * ((q : ℝ) * W) =
      2 * (W : ℝ) * arcRadius P X * q by ring]
    exact (mul_le_mul_of_nonneg_left hqP' (by unfold arcRadius; positivity)).trans_lt
      (scaled_thin hX hthin)
  have haR : (a : ℝ) + 1 ≤ (q * W : ℕ) := by exact_mod_cast ha
  have hlast : (a : ℝ) / (q * W : ℕ) < 1 - 2 * arcRadius P X := by
    rw [div_lt_iff₀ hD, sub_mul, one_mul]
    linarith only [hgap, haR]
  intro α hα
  have hclose : |α - (a : ℝ) / (q * W : ℕ)| ≤ arcRadius P X := hα
  obtain ⟨hlo, hhi⟩ := abs_le.mp hclose
  have hcenter : 0 ≤ (a : ℝ) / (q * W : ℕ) := by positivity
  exact ⟨by linarith only [hlo, hcenter], by linarith only [hhi, hlast]⟩

def physicalArcIndices (W P : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 P).sigma fun q => (range (q * W)).filter fun a => q.Coprime a

theorem mem_physicalArcIndices {W P : ℕ} {i : Σ _ : ℕ, ℕ} :
    i ∈ physicalArcIndices W P ↔ 0 < i.1 ∧ i.1 ≤ P ∧ i.2 < i.1 * W ∧ i.1.Coprime i.2 := by
  simp only [physicalArcIndices, mem_sigma, Finset.mem_Icc, mem_filter, Finset.mem_range, and_assoc]
  rfl



theorem sum_physicalArcIndices_eq_lifts {M : Type*} [AddCommMonoid M]
    (W P : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ physicalArcIndices W P, f i.1 i.2) =
      ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ (range q).filter (fun a => q.Coprime a),
        ∑ j ∈ range W, f q (a + q * j) := by
  unfold physicalArcIndices
  rw [Finset.sum_sigma]
  refine sum_congr rfl fun q hq => ?_
  have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun ij _ => ij.1 + q * ij.2)
  · intro ij hij
    obtain ⟨ha, hj⟩ := Finset.mem_product.mp hij
    obtain ⟨ha, hcop⟩ := Finset.mem_filter.mp ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, (Nat.coprime_add_mul_left_right q ij.1 ij.2).mpr hcop⟩
    have hm := Nat.mul_le_mul_left q (Finset.mem_range.mp hj)
    rw [Nat.mul_succ] at hm
    have hat := Finset.mem_range.mp ha
    omega
  · intro ij hij kl hkl he
    have hilt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hij).1).1
    have hklt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hkl).1).1
    have hmod := congrArg (fun n : ℕ => n % q) he
    have hfst : ij.1 = kl.1 := by
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hilt, Nat.mod_eq_of_lt hklt] using hmod
    have hsnd : ij.2 = kl.2 := by
      apply Nat.eq_of_mul_eq_mul_left hq0
      exact Nat.add_left_cancel (hfst ▸ he)
    exact Prod.ext hfst hsnd
  · intro a ha
    have hdecomp : a % q + q * (a / q) = a := by simpa only [Nat.add_comm] using Nat.div_add_mod a q
    obtain ⟨halt, hacop⟩ := Finset.mem_filter.mp ha
    refine ⟨(a % q, a / q), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨
      Finset.mem_range.mpr (Nat.mod_lt a hq0), ?_⟩, Finset.mem_range.mpr ?_⟩, hdecomp⟩
    · exact (Nat.coprime_add_mul_left_right q (a % q) (a / q)).mp (hdecomp.symm ▸ hacop)
    · apply (Nat.div_lt_iff_lt_mul hq0).mpr
      simpa only [Nat.mul_comm] using Finset.mem_range.mp halt
  · intros
    rfl

theorem measurableSet_physicalArc (W P X q a : ℕ) : MeasurableSet (physicalArc W P X q a) :=
  measurableSet_le ((continuous_id.sub continuous_const).abs.measurable) measurable_const



theorem period_integral_eq_major_minor {W P X : ℕ} (hW : 0 < W) (hP : 0 < P) (hX : 0 < X)
    (hthin : (2 : ℝ) * W * (P : ℝ) ^ 3 < X) {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ α in -arcRadius P X..1 - arcRadius P X, f α) =
      (∑ i ∈ physicalArcIndices W P, ∫ α in physicalArc W P X i.1 i.2, f α) +
      (∫ α in Set.Ico (-arcRadius P X) (1 - arcRadius P X) \
        (fun x : ℝ => (W : ℝ) * x) ⁻¹' majorArcs W P X, f α) := by
  let I := Set.Ico (-arcRadius P X) (1 - arcRadius P X)
  let A (i : Σ _ : ℕ, ℕ) := physicalArc W P X i.1 i.2
  let F := physicalArcIndices W P
  let U := ⋃ i ∈ F, A i
  have hsub (i : Σ _ : ℕ, ℕ) (hi : i ∈ F) : A i ⊆ I := by
    obtain ⟨hq, hqP, ha, _⟩ := mem_physicalArcIndices.mp hi
    exact physicalArc_subset_period hW hP hX hthin hq hqP ha
  have hUI : U ⊆ I := by
    intro α hα
    obtain ⟨i, hi, hm⟩ := Set.mem_iUnion₂.mp hα
    exact hsub i hi hm
  have hm (i : Σ _ : ℕ, ℕ) (hi : i ∈ F) : MeasurableSet (A i) :=
    measurableSet_physicalArc W P X i.1 i.2
  have hdisj : Set.Pairwise (F : Set (Σ _ : ℕ, ℕ)) (fun i j => Disjoint (A i) (A j)) := by
    intro i hi j hj hij
    obtain ⟨hq, hqP, _, ha⟩ := mem_physicalArcIndices.mp (mem_coe.mp hi)
    obtain ⟨ht, htP, _, hb⟩ := mem_physicalArcIndices.mp (mem_coe.mp hj)
    apply disjoint_physicalArc hW hX hthin hq ht hqP htP ha hb
    by_contra! h
    exact hij (by rcases i with ⟨q, a⟩; rcases j with ⟨t, b⟩; simp_all)
  have hminor : I \ U = I \ (fun x : ℝ => (W : ℝ) * x) ⁻¹' majorArcs W P X := by
    ext α
    constructor <;> intro hα
    · refine ⟨hα.1, fun hc => hα.2 ?_⟩
      obtain ⟨q, a, hq, hqP, ha, hcop, hmem⟩ :=
        (mem_majorArcs_iff_on_period hW hP hX hthin hα.1).mp hc
      exact Set.mem_iUnion₂.mpr ⟨⟨q, a⟩, mem_physicalArcIndices.mpr ⟨hq, hqP, ha, hcop⟩, hmem⟩
    · refine ⟨hα.1, fun hc => hα.2 ?_⟩
      obtain ⟨i, hi, hh⟩ := Set.mem_iUnion₂.mp hc
      obtain ⟨hq, hqP, ha, hcop⟩ := mem_physicalArcIndices.mp hi
      exact (mem_majorArcs_iff_on_period hW hP hX hthin hα.1).mpr ⟨i.1, i.2, hq, hqP, ha, hcop, hh⟩
  have hfI : IntegrableOn f I := hf.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hsum : (∫ α in U, f α) = ∑ i ∈ F, ∫ α in A i, f α :=
    integral_biUnion_finset F hm hdisj (fun i hi => hfI.mono_set (hsub i hi))
  have hsplit := setIntegral_sdiff (Finset.measurableSet_biUnion F hm) hfI hUI
  rw [hminor, hsum] at hsplit
  rw [intervalIntegral.integral_of_le (by linarith : -arcRadius P X ≤ 1 - arcRadius P X),
    ← integral_Ico_eq_integral_Ioc]
  change (∫ α in I, f α) = (∑ i ∈ F, ∫ α in A i, f α) + _
  rw [hsplit]
  abel

end

end Goldbach.IsolatedLoggap.MinorArc
