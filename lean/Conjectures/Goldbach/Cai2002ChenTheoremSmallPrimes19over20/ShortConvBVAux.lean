import Mathlib
import Conjectures.Goldbach.SharpMultiplicativeLargeSieve
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.Core
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.ExceptionalModuli
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.SmallCore
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.GrhPrimeAP

open scoped BigOperators Classical
open Finset Filter CaiChenCore CaiSmallCore CaiGrhPrimeAP

namespace CaiShortConvBV

/-! ### 1. Rectangular Bilinear AP Error and Primitive Character Reduction -/

private lemma coprime_mod_one_mem_filter_sc {q : ℕ} (hq : q ≠ 0) :
    Nat.mod 1 q ∈ (Finset.range q).filter (fun c => Nat.Coprime c q) := by
  have hpos : 0 < q := Nat.pos_of_ne_zero hq
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.mod_lt 1 hpos, ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with rfl | h1
  · simp
  · have hm : Nat.mod 1 q = 1 := Nat.mod_eq_of_lt h1
    rw [hm]
    exact Nat.coprime_one_left q

/-- Maximal reduced-class AP error for primes `p ∈ J` convolved with weights `b` on `I`. -/
noncomputable def rectAPError (I J : Finset ℕ) (b : ℕ → ℝ) (q : ℕ) : ℝ :=
  if hq : q = 0 then 0 else
    ((Finset.range q).filter (fun c => Nat.Coprime c q)).sup'
      ⟨Nat.mod 1 q, coprime_mod_one_mem_filter_sc hq⟩
      (fun c =>
        |(∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I,
            if Nat.mod (p * u) q = c then b u else 0)
         - (1 / (q.totient : ℝ)) *
           (∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I,
            if Nat.Coprime (p * u) q then b u else 0)|)

theorem rectAPError_nonneg (I J : Finset ℕ) (b : ℕ → ℝ) (q : ℕ) :
    0 ≤ rectAPError I J b q := by
  unfold rectAPError
  split_ifs with hq
  · exact le_rfl
  · exact (abs_nonneg _).trans
      (Finset.le_sup'
        (f := fun c =>
          |(∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I,
              if Nat.mod (p * u) q = c then b u else 0)
           - (1 / (q.totient : ℝ)) *
             (∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I,
              if Nat.Coprime (p * u) q then b u else 0)|)
        (coprime_mod_one_mem_filter_sc hq))

theorem abs_rect_sub_main_le_rectAPError (I J : Finset ℕ) (b : ℕ → ℝ)
    {q c : ℕ} (hc : c < q) (hcop : Nat.Coprime c q) :
    |(∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I,
        if Nat.mod (p * u) q = c then b u else 0)
     - (1 / (q.totient : ℝ)) *
       (∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I,
        if Nat.Coprime (p * u) q then b u else 0)| ≤
      rectAPError I J b q := by
  have hq : q ≠ 0 := by omega
  unfold rectAPError
  rw [dite_eq_right hq]
  exact Finset.le_sup'
    (f := fun a =>
      |(∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I,
          if Nat.mod (p * u) q = a then b u else 0)
       - (1 / (q.totient : ℝ)) *
         (∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I,
          if Nat.Coprime (p * u) q then b u else 0)|)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hcop⟩)

noncomputable def charSumP (J : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ p ∈ J.filter Nat.Prime, χ (p : ZMod q)

noncomputable def charSumU (I : Finset ℕ) (b : ℕ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ u ∈ I, (b u : ℂ) * χ (u : ZMod q)

noncomputable def maskSumP (J : Finset ℕ) (t : ℕ) {r : ℕ} (ψ : DirichletCharacter ℂ r) : ℂ :=
  ∑ p ∈ J.filter (fun p => p.Prime ∧ Nat.Coprime p t), ψ (p : ZMod r)

noncomputable def maskSumU (I : Finset ℕ) (b : ℕ → ℝ) (t : ℕ) {r : ℕ}
    (ψ : DirichletCharacter ℂ r) : ℂ :=
  ∑ u ∈ I.filter (fun u => Nat.Coprime u t), (b u : ℂ) * ψ (u : ZMod r)

private lemma trivChar_apply_nat_sc {q : ℕ} [NeZero q] (k : ℕ) :
    (1 : DirichletCharacter ℂ q) (k : ZMod q) = if Nat.Coprime k q then 1 else 0 := by
  by_cases hcop : Nat.Coprime k q
  · rw [ite_eq_left hcop, MulChar.one_apply ((ZMod.isUnit_iff_coprime k q).mpr hcop)]
  · rw [ite_eq_right hcop, MulChar.map_nonunit _ fun hu => hcop ((ZMod.isUnit_iff_coprime k q).mp hu)]

private lemma rect_char_orthogonality (I J : Finset ℕ) (b : ℕ → ℝ)
    {q c : ℕ} (hq : 1 ≤ q) (hc : c < q) (hcop : Nat.Coprime c q) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
      χ (c : ZMod q)⁻¹ * (charSumP J χ * charSumU I b χ) =
    (q.totient : ℂ) *
      (((∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I,
          if Nat.mod (p * u) q = c then b u else 0)
        - (1 / (q.totient : ℝ)) *
          (∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I,
            if Nat.Coprime (p * u) q then b u else 0) : ℝ) : ℂ) := by
  have hu : IsUnit (c : ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hcop
  have huinv : IsUnit (c : ZMod q)⁻¹ := by
    obtain ⟨u, hu'⟩ := hu
    rw [← hu', ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  have hmod_iff : ∀ k : ℕ, (c : ZMod q) = (k : ZMod q) ↔ Nat.mod k q = c := by
    intro k
    have hcmod : Nat.mod c q = c := Nat.mod_eq_of_lt hc
    rw [ZMod.natCast_eq_natCast_iff']
    change Nat.mod c q = Nat.mod k q ↔ Nat.mod k q = c
    rw [hcmod]
    exact eq_comm
  have hprod_expand : ∀ χ : DirichletCharacter ℂ q,
      charSumP J χ * charSumU I b χ =
        ∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I,
          (b u : ℂ) * χ ((p * u : ℕ) : ZMod q) := by
    intro χ
    unfold charSumP charSumU
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Nat.cast_mul, map_mul]; ring
  have hall :
      ∑ χ : DirichletCharacter ℂ q, χ (c : ZMod q)⁻¹ * (charSumP J χ * charSumU I b χ) =
      (q.totient : ℂ) *
        ((∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I,
            if Nat.mod (p * u) q = c then b u else 0 : ℝ) : ℂ) := by
    simp_rw [hprod_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∀ p ∈ J.filter Nat.Prime,
        ∑ χ : DirichletCharacter ℂ q, ∑ u ∈ I,
          χ (c : ZMod q)⁻¹ * ((b u : ℂ) * χ ((p * u : ℕ) : ZMod q)) =
        (q.totient : ℂ) *
          ((∑ u ∈ I, if Nat.mod (p * u) q = c then b u else 0 : ℝ) : ℂ) := by
      intro p _
      rw [Finset.sum_comm]
      have hinner : ∀ u ∈ I,
          ∑ χ : DirichletCharacter ℂ q,
            χ (c : ZMod q)⁻¹ * ((b u : ℂ) * χ ((p * u : ℕ) : ZMod q)) =
          (q.totient : ℂ) * ((if Nat.mod (p * u) q = c then b u else 0 : ℝ) : ℂ) := by
        intro u _
        have : NeZero q := ⟨by omega⟩
        have hrearr :
            ∑ χ : DirichletCharacter ℂ q,
              χ (c : ZMod q)⁻¹ * ((b u : ℂ) * χ ((p * u : ℕ) : ZMod q)) =
            (b u : ℂ) * ∑ χ : DirichletCharacter ℂ q,
              χ (c : ZMod q)⁻¹ * χ ((p * u : ℕ) : ZMod q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ => by ring
        rw [hrearr]
        have horth := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu ((p * u : ℕ) : ZMod q)
        have hsum_eq : (∑ χ : DirichletCharacter ℂ q, χ (c : ZMod q)⁻¹ * χ ((p * u : ℕ) : ZMod q)) =
            if (c : ZMod q) = ((p * u : ℕ) : ZMod q) then (q.totient : ℂ) else 0 := by
          convert horth using 1
        rw [hsum_eq]
        by_cases h : (c : ZMod q) = ((p * u : ℕ) : ZMod q)
        · have h' := (hmod_iff (p * u)).mp h
          rw [ite_eq_left h, ite_eq_left h']; ring
        · have h' : ¬ Nat.mod (p * u) q = c := fun hh => h ((hmod_iff (p * u)).mpr hh)
          rw [ite_eq_right h, ite_eq_right h']; simp
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Complex.ofReal_sum]
    rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum, Complex.ofReal_sum]
  have htriv :
      (1 : DirichletCharacter ℂ q) (c : ZMod q)⁻¹ *
        (charSumP J (1 : DirichletCharacter ℂ q) * charSumU I b (1 : DirichletCharacter ℂ q)) =
      ((∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I,
          if Nat.Coprime (p * u) q then b u else 0 : ℝ) : ℂ) := by
    have : NeZero q := ⟨by omega⟩
    rw [MulChar.one_apply huinv, one_mul, hprod_expand]
    simp_rw [trivChar_apply_nat_sc]
    push_cast
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> simp
  have hsplit :
      (∑ χ : DirichletCharacter ℂ q, χ (c : ZMod q)⁻¹ * (charSumP J χ * charSumU I b χ)) =
      (1 : DirichletCharacter ℂ q) (c : ZMod q)⁻¹ *
        (charSumP J (1 : DirichletCharacter ℂ q) * charSumU I b (1 : DirichletCharacter ℂ q)) +
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        χ (c : ZMod q)⁻¹ * (charSumP J χ * charSumU I b χ) := by
    have hfilt : (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1) =
        Finset.univ.erase (1 : DirichletCharacter ℂ q) := by ext χ; simp
    rw [hfilt]
    exact (Finset.add_sum_erase Finset.univ
      (fun χ : DirichletCharacter ℂ q => χ (c : ZMod q)⁻¹ * (charSumP J χ * charSumU I b χ))
      (Finset.mem_univ 1)).symm
  have hphi_ne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hsub :
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        χ (c : ZMod q)⁻¹ * (charSumP J χ * charSumU I b χ) =
      (q.totient : ℂ) *
        ((∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I,
            if Nat.mod (p * u) q = c then b u else 0 : ℝ) : ℂ) -
      ((∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I,
          if Nat.Coprime (p * u) q then b u else 0 : ℝ) : ℂ) := by
    linear_combination hall - htriv - hsplit
  rw [hsub]; push_cast; field_simp [hphi_ne]

private lemma rectAPError_le_char_sum (I J : Finset ℕ) (b : ℕ → ℝ) {q : ℕ} (hq : 1 ≤ q) :
    rectAPError I J b q ≤
      (1 / (q.totient : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖charSumP J χ‖ * ‖charSumU I b χ‖ := by
  have hq0 : q ≠ 0 := by omega
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold rectAPError
  rw [dite_eq_right hq0]
  apply Finset.sup'_le
  intro c hc
  obtain ⟨hcr, hcop⟩ := Finset.mem_filter.mp hc
  have hclt : c < q := Finset.mem_range.mp hcr
  have horth := rect_char_orthogonality I J b hq hclt hcop
  have hrhs_div :
      (1 / (q.totient : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖charSumP J χ‖ * ‖charSumU I b χ‖ =
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖charSumP J χ‖ * ‖charSumU I b χ‖) / (q.totient : ℝ) := by ring
  rw [hrhs_div, le_div_iff₀ hphi_pos, mul_comm _ (q.totient : ℝ)]
  calc (q.totient : ℝ) *
        |(∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I,
            if Nat.mod (p * u) q = c then b u else 0)
         - (1 / (q.totient : ℝ)) *
           (∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I,
            if Nat.Coprime (p * u) q then b u else 0)|
      = ‖(q.totient : ℂ) *
          (((∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I,
              if Nat.mod (p * u) q = c then b u else 0)
            - (1 / (q.totient : ℝ)) *
              (∑ p ∈ J.filter Nat.Prime, ∑ u ∈ I,
                if Nat.Coprime (p * u) q then b u else 0) : ℝ) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          χ (c : ZMod q)⁻¹ * (charSumP J χ * charSumU I b χ)‖ := congrArg norm horth.symm
    _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖χ (c : ZMod q)⁻¹ * (charSumP J χ * charSumU I b χ)‖ := norm_sum_le _ _
    _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖charSumP J χ‖ * ‖charSumU I b χ‖ := by
        refine Finset.sum_le_sum fun χ _ => ?_
        rw [norm_mul, norm_mul]
        exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (χ.norm_le_one _)

private lemma char_apply_eq_primitive_mask_sc {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ (n : ZMod q) =
      if Nat.Coprime n (q / χ.conductor) then
        χ.primitiveCharacter (n : ZMod χ.conductor)
      else 0 := by
  have hdvd : χ.conductor ∣ q := χ.conductor_dvd_level
  have hmul : χ.conductor * (q / χ.conductor) = q := Nat.mul_div_cancel' hdvd
  by_cases hqcop : Nat.Coprime n q
  · have htcop : Nat.Coprime n (q / χ.conductor) := by
      rw [← hmul] at hqcop
      exact (Nat.coprime_mul_iff_right.mp hqcop).2
    rw [ite_eq_left htcop]
    simpa only [Int.cast_natCast] using (χ.primitiveCharacter_apply_of_isCoprime hqcop.isCoprime).symm
  · have hnu : ¬ IsUnit (n : ZMod q) := fun hu => hqcop ((ZMod.isUnit_iff_coprime n q).mp hu)
    rw [MulChar.map_nonunit χ hnu]
    split_ifs with htcop
    · have hrcop : ¬ Nat.Coprime n χ.conductor := fun hrc =>
        hqcop (by rw [← hmul]; exact Nat.coprime_mul_iff_right.mpr ⟨hrc, htcop⟩)
      exact (MulChar.map_nonunit χ.primitiveCharacter
        (fun hu => hrcop ((ZMod.isUnit_iff_coprime n χ.conductor).mp hu))).symm
    · rfl

private lemma charSumP_eq_maskSumP (J : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charSumP J χ = maskSumP J (q / χ.conductor) χ.primitiveCharacter := by
  unfold charSumP maskSumP
  have hfilt : J.filter (fun p => p.Prime ∧ Nat.Coprime p (q / χ.conductor)) =
      (J.filter Nat.Prime).filter (fun p => Nat.Coprime p (q / χ.conductor)) := by
    ext p; simp only [Finset.mem_filter]; tauto
  rw [hfilt]; symm; rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ => (char_apply_eq_primitive_mask_sc χ p).symm

private lemma charSumU_eq_maskSumU (I : Finset ℕ) (b : ℕ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charSumU I b χ = maskSumU I b (q / χ.conductor) χ.primitiveCharacter := by
  unfold charSumU maskSumU
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [char_apply_eq_primitive_mask_sc χ u]
  split_ifs <;> simp

/-- Reduction of `∑_{q ≤ Q} rectAPError I J b q` to primitive conductors `r ≤ Q` and masks `t ≤ Q`. -/
theorem rectAPError_sum_le_primitive (I J : Finset ℕ) (b : ℕ → ℝ) (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, rectAPError I J b q ≤
      ∑ t ∈ Finset.Icc 1 Q, (1 / (t.totient : ℝ)) *
        ∑ r ∈ Finset.Icc 1 Q, (1 / (r.totient : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
              (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
            ‖maskSumP J t ψ‖ * ‖maskSumU I b t ψ‖ := by
  let dom := (Finset.Icc 1 Q).sigma fun q =>
    (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)
  let cod := ((Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q)).sigma fun tr =>
    (Finset.univ : Finset (DirichletCharacter ℂ tr.2)).filter
      (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1)
  let e : (q : ℕ) × DirichletCharacter ℂ q → (tr : ℕ × ℕ) × DirichletCharacter ℂ tr.2 :=
    fun x => ⟨(x.1 / x.2.conductor, x.2.conductor), x.2.primitiveCharacter⟩
  have h1 :
      ∑ q ∈ Finset.Icc 1 Q, rectAPError I J b q ≤
      ∑ x ∈ dom, (1 / (x.1.totient : ℝ)) * (‖charSumP J x.2‖ * ‖charSumU I b x.2‖) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_le_sum fun q hq => ?_
    have hbound := rectAPError_le_char_sum I J b (Finset.mem_Icc.mp hq).1
    rw [Finset.mul_sum] at hbound
    exact hbound
  have h2 :
      ∑ x ∈ dom, (1 / (x.1.totient : ℝ)) * (‖charSumP J x.2‖ * ‖charSumU I b x.2‖) ≤
      ∑ x ∈ dom, (1 / ((e x).1.1.totient : ℝ)) * (1 / ((e x).1.2.totient : ℝ)) *
        (‖maskSumP J (e x).1.1 (e x).2‖ * ‖maskSumU I b (e x).1.1 (e x).2‖) := by
    refine Finset.sum_le_sum fun x hx => ?_
    rcases Finset.mem_sigma.mp hx with ⟨hq, _⟩
    have hq1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hq).1
    have hdvd : x.2.conductor ∣ x.1 := x.2.conductor_dvd_level
    have hr_pos : 0 < x.2.conductor := Nat.pos_of_dvd_of_pos hdvd hq1
    have ht_pos : 0 < x.1 / x.2.conductor := Nat.div_pos (Nat.le_of_dvd hq1 hdvd) hr_pos
    have hmul : (x.1 / x.2.conductor) * x.2.conductor = x.1 := Nat.div_mul_cancel hdvd
    have htot : ((x.1 / x.2.conductor).totient : ℝ) * ((x.2.conductor).totient : ℝ) ≤ (x.1.totient : ℝ) := by
      have h0 := CaiExceptionalModuli.totient_mul_ge (x.1 / x.2.conductor) x.2.conductor
      rw [hmul] at h0; exact_mod_cast h0
    have htot_pos : 0 < ((x.1 / x.2.conductor).totient : ℝ) * ((x.2.conductor).totient : ℝ) :=
      mul_pos (by exact_mod_cast Nat.totient_pos.mpr ht_pos)
        (by exact_mod_cast Nat.totient_pos.mpr hr_pos)
    have hfrac : (1 / (x.1.totient : ℝ)) ≤
        (1 / ((x.1 / x.2.conductor).totient : ℝ)) * (1 / ((x.2.conductor).totient : ℝ)) := by
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le htot_pos htot
    rw [charSumP_eq_maskSumP J x.2, charSumU_eq_maskSumU I b x.2]
    exact mul_le_mul_of_nonneg_right hfrac (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have he_maps : ∀ x ∈ dom, e x ∈ cod := by
    intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hq, hχ⟩
    have hq1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hq).1
    have hqQ : x.1 ≤ Q := (Finset.mem_Icc.mp hq).2
    have hχne : x.2 ≠ 1 := (Finset.mem_filter.mp hχ).2
    have hdvd : x.2.conductor ∣ x.1 := x.2.conductor_dvd_level
    have hr_pos : 0 < x.2.conductor := Nat.pos_of_dvd_of_pos hdvd hq1
    have hr_le : x.2.conductor ≤ Q := (Nat.le_of_dvd hq1 hdvd).trans hqQ
    have ht_pos : 0 < x.1 / x.2.conductor := Nat.div_pos (Nat.le_of_dvd hq1 hdvd) hr_pos
    have ht_le : x.1 / x.2.conductor ≤ Q := (Nat.div_le_self x.1 x.2.conductor).trans hqQ
    have hprim_ne1 : x.2.primitiveCharacter ≠ 1 := by
      intro h1'
      apply hχne
      have hfac := x.2.factorsThrough_conductor
      have hch : x.2 = DirichletCharacter.changeLevel hdvd x.2.primitiveCharacter := by
        exact (DirichletCharacter.changeLevel_primitiveCharacter x.2).symm
      rw [hch, h1', map_one]
    exact Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨ht_pos, ht_le⟩, Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.primitiveCharacter_isPrimitive, hprim_ne1⟩⟩
  have he_inj : Set.InjOn e (dom : Set _) := by
    intro x hx y hy heq
    have htr : (e x).1 = (e y).1 := congrArg Sigma.fst heq
    have ht_eq : x.1 / x.2.conductor = y.1 / y.2.conductor := congrArg Prod.fst htr
    have hr_eq : x.2.conductor = y.2.conductor := congrArg Prod.snd htr
    have hq_eq : x.1 = y.1 := by
      rw [← Nat.div_mul_cancel x.2.conductor_dvd_level,
          ← Nat.div_mul_cancel y.2.conductor_dvd_level, ht_eq, hr_eq]
    cases x with
    | mk qx χx =>
      cases y with
      | mk qy χy =>
        dsimp only at hq_eq
        subst hq_eq
        let hlift : (tr : ℕ × ℕ) × DirichletCharacter ℂ tr.2 → DirichletCharacter ℂ qx :=
          fun z => if h : z.1.2 ∣ qx then DirichletCharacter.changeLevel h z.2 else 1
        have hlx : hlift (e ⟨qx, χx⟩) = χx := by
          dsimp [hlift, e]
          rw [dite_eq_left χx.conductor_dvd_level, DirichletCharacter.changeLevel_primitiveCharacter]
        have hly : hlift (e ⟨qx, χy⟩) = χy := by
          dsimp [hlift, e]
          rw [dite_eq_left χy.conductor_dvd_level, DirichletCharacter.changeLevel_primitiveCharacter]
        have hχ_eq : χx = χy := by
          rw [← hlx, ← hly, heq]
        subst hχ_eq
        rfl
  let F : (tr : ℕ × ℕ) × DirichletCharacter ℂ tr.2 → ℝ := fun y =>
    (1 / (y.1.1.totient : ℝ)) * (1 / (y.1.2.totient : ℝ)) *
      (‖maskSumP J y.1.1 y.2‖ * ‖maskSumU I b y.1.1 y.2‖)
  have h3 : ∑ x ∈ dom, F (e x) ≤ ∑ y ∈ cod, F y := by
    rw [← Finset.sum_image he_inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_maps)
      fun y _ _ => by dsimp [F]; positivity
  have hcod_eq : ∑ y ∈ cod, F y =
      ∑ t ∈ Finset.Icc 1 Q, (1 / (t.totient : ℝ)) *
        ∑ r ∈ Finset.Icc 1 Q, (1 / (r.totient : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
              (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
            ‖maskSumP J t ψ‖ * ‖maskSumU I b t ψ‖ := by
    rw [Finset.sum_sigma, Finset.sum_product]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => by dsimp [F]; ring
  exact (h1.trans h2).trans (h3.trans_eq hcod_eq)

/-! ### 2. Dyadic Multiplicative Large Sieve Bound on Shifted Intervals `(M₁, M₂]` -/

lemma sharp_large_sieve_Ioc (M₁ M₂ Q' : ℕ) (hM : M₁ ≤ M₂) (a : ℕ → ℂ) :
    ∑ r ∈ Finset.Icc 1 Q', ((r : ℝ) / (r.totient : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
        ‖∑ n ∈ Finset.Ioc M₁ M₂, a n * ψ (n : ZMod r)‖ ^ 2 ≤
      (((M₂ - M₁ : ℕ) : ℝ) + (Q' : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M₁ M₂, ‖a n‖ ^ 2 := by
  have hIoc : Finset.Ioc M₁ M₂ = Finset.Ico (M₁ + 1) ((M₁ + 1) + (M₂ - M₁)) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  rw [hIoc]
  exact Conjectures.Goldbach.SharpMultiplicativeLargeSieve (M₁ + 1) (M₂ - M₁) Q' a

private lemma sqrt_add_le_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))]
  have h1 : (Real.sqrt x + Real.sqrt y) ^ 2 = x + y + 2 * Real.sqrt x * Real.sqrt y := by
    rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]; ring
  have h2 : 0 ≤ 2 * Real.sqrt x * Real.sqrt y := by positivity
  linarith

private lemma dyadic_large_sieve_block (U₁ U₂ P₁ P₂ t R : ℕ) (b : ℕ → ℝ) {C_b : ℝ}
    (hU : U₁ ≤ U₂) (hP : P₁ ≤ P₂) (hR : 1 ≤ R) (hCb : 0 ≤ C_b)
    (hb : ∀ u ∈ Finset.Ioc U₁ U₂, |b u| ≤ C_b) :
    let ΔU : ℝ := ((U₂ - U₁ : ℕ) : ℝ)
    let L : ℝ := ((P₂ - P₁ : ℕ) : ℝ)
    ∑ r ∈ Finset.Ioc R (2 * R), (1 / (r.totient : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
          (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
        ‖maskSumP (Finset.Ioc P₁ P₂) t ψ‖ * ‖maskSumU (Finset.Ioc U₁ U₂) b t ψ‖ ≤
      C_b * (L * ΔU / (R : ℝ) + 2 * L * Real.sqrt ΔU + 2 * ΔU * Real.sqrt L +
        4 * (R : ℝ) * Real.sqrt (L * ΔU)) := by
  intro ΔU L
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  let dom := (Finset.Ioc R (2 * R)).sigma fun r =>
    (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1)
  have hrew :
      ∑ r ∈ Finset.Ioc R (2 * R), (1 / (r.totient : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
            (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
          ‖maskSumP (Finset.Ioc P₁ P₂) t ψ‖ * ‖maskSumU (Finset.Ioc U₁ U₂) b t ψ‖ ≤
      (1 / (R : ℝ)) * ∑ x ∈ dom,
        (Real.sqrt ((x.1 : ℝ) / (x.1.totient : ℝ)) * ‖maskSumP (Finset.Ioc P₁ P₂) t x.2‖) *
        (Real.sqrt ((x.1 : ℝ) / (x.1.totient : ℝ)) * ‖maskSumU (Finset.Ioc U₁ U₂) b t x.2‖) := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hrR : (R : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr).1.le
    have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le hRpos hrR
    have hphi_pos : (0 : ℝ) < (r.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by have := (Finset.mem_Ioc.mp hr).1; omega)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ψ _ => ?_
    have hsq : Real.sqrt ((r : ℝ) / (r.totient : ℝ)) * Real.sqrt ((r : ℝ) / (r.totient : ℝ)) =
        (r : ℝ) / (r.totient : ℝ) := Real.mul_self_sqrt (by positivity)
    have hcoef : 1 / (r.totient : ℝ) ≤ (1 / (R : ℝ)) * ((r : ℝ) / (r.totient : ℝ)) := by
      rw [show (1 / (R : ℝ)) * ((r : ℝ) / (r.totient : ℝ)) = (r : ℝ) / ((R : ℝ) * (r.totient : ℝ)) by ring,
        div_le_div_iff₀ hphi_pos (mul_pos hRpos hphi_pos)]
      nlinarith
    calc (1 / (r.totient : ℝ)) * (‖maskSumP (Finset.Ioc P₁ P₂) t ψ‖ * ‖maskSumU (Finset.Ioc U₁ U₂) b t ψ‖)
        ≤ ((1 / (R : ℝ)) * ((r : ℝ) / (r.totient : ℝ))) *
            (‖maskSumP (Finset.Ioc P₁ P₂) t ψ‖ * ‖maskSumU (Finset.Ioc U₁ U₂) b t ψ‖) :=
          mul_le_mul_of_nonneg_right hcoef (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (1 / (R : ℝ)) * ((Real.sqrt ((r : ℝ) / (r.totient : ℝ)) * ‖maskSumP (Finset.Ioc P₁ P₂) t ψ‖) *
            (Real.sqrt ((r : ℝ) / (r.totient : ℝ)) * ‖maskSumU (Finset.Ioc U₁ U₂) b t ψ‖)) := by
          have : (Real.sqrt ((r : ℝ) / (r.totient : ℝ)) * ‖maskSumP (Finset.Ioc P₁ P₂) t ψ‖) *
              (Real.sqrt ((r : ℝ) / (r.totient : ℝ)) * ‖maskSumU (Finset.Ioc U₁ U₂) b t ψ‖) =
              (Real.sqrt ((r : ℝ) / (r.totient : ℝ)) * Real.sqrt ((r : ℝ) / (r.totient : ℝ))) *
              (‖maskSumP (Finset.Ioc P₁ P₂) t ψ‖ * ‖maskSumU (Finset.Ioc U₁ U₂) b t ψ‖) := by ring
          rw [this, hsq]; ring
  have hCS :
      ∑ x ∈ dom,
        (Real.sqrt ((x.1 : ℝ) / (x.1.totient : ℝ)) * ‖maskSumP (Finset.Ioc P₁ P₂) t x.2‖) *
        (Real.sqrt ((x.1 : ℝ) / (x.1.totient : ℝ)) * ‖maskSumU (Finset.Ioc U₁ U₂) b t x.2‖) ≤
      Real.sqrt (∑ x ∈ dom, ((x.1 : ℝ) / (x.1.totient : ℝ)) * ‖maskSumP (Finset.Ioc P₁ P₂) t x.2‖ ^ 2) *
      Real.sqrt (∑ x ∈ dom, ((x.1 : ℝ) / (x.1.totient : ℝ)) * ‖maskSumU (Finset.Ioc U₁ U₂) b t x.2‖ ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq dom
      (fun x => Real.sqrt ((x.1 : ℝ) / (x.1.totient : ℝ)) * ‖maskSumP (Finset.Ioc P₁ P₂) t x.2‖)
      (fun x => Real.sqrt ((x.1 : ℝ) / (x.1.totient : ℝ)) * ‖maskSumU (Finset.Ioc U₁ U₂) b t x.2‖)
    have hA_eq : ∑ x ∈ dom, (Real.sqrt ((x.1 : ℝ) / (x.1.totient : ℝ)) * ‖maskSumP (Finset.Ioc P₁ P₂) t x.2‖) ^ 2 =
        ∑ x ∈ dom, ((x.1 : ℝ) / (x.1.totient : ℝ)) * ‖maskSumP (Finset.Ioc P₁ P₂) t x.2‖ ^ 2 :=
      Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hB_eq : ∑ x ∈ dom, (Real.sqrt ((x.1 : ℝ) / (x.1.totient : ℝ)) * ‖maskSumU (Finset.Ioc U₁ U₂) b t x.2‖) ^ 2 =
        ∑ x ∈ dom, ((x.1 : ℝ) / (x.1.totient : ℝ)) * ‖maskSumU (Finset.Ioc U₁ U₂) b t x.2‖ ^ 2 :=
      Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hA_eq, hB_eq] at hsq
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => by positivity)]
    exact Real.le_sqrt_of_sq_le hsq
  have hLS_P :
      ∑ x ∈ dom, ((x.1 : ℝ) / (x.1.totient : ℝ)) * ‖maskSumP (Finset.Ioc P₁ P₂) t x.2‖ ^ 2 ≤
      (L + (2 * (R : ℝ)) ^ 2) * L := by
    let aP : ℕ → ℂ := fun p => if p.Prime ∧ Nat.Coprime p t then 1 else 0
    have hmask : ∀ {r : ℕ} (ψ : DirichletCharacter ℂ r),
        maskSumP (Finset.Ioc P₁ P₂) t ψ = ∑ p ∈ Finset.Ioc P₁ P₂, aP p * ψ (p : ZMod r) := by
      intro r ψ; unfold maskSumP; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => by dsimp [aP]; split_ifs <;> simp
    have hsub :
        ∑ x ∈ dom, ((x.1 : ℝ) / (x.1.totient : ℝ)) * ‖maskSumP (Finset.Ioc P₁ P₂) t x.2‖ ^ 2 ≤
        ∑ r ∈ Finset.Icc 1 (2 * R), ((r : ℝ) / (r.totient : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖∑ p ∈ Finset.Ioc P₁ P₂, aP p * ψ (p : ZMod r)‖ ^ 2 := by
      rw [Finset.sum_sigma]
      have hsub_r : Finset.Ioc R (2 * R) ⊆ Finset.Icc 1 (2 * R) := fun r hr => by
        have := Finset.mem_Ioc.mp hr; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
      refine (Finset.sum_le_sum fun r _ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun _ _ _ =>
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      dsimp only
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp_rw [hmask]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun ψ hψ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hψ).2.1⟩)
        (fun _ _ _ => sq_nonneg _)
    have hnorm : ∑ p ∈ Finset.Ioc P₁ P₂, ‖aP p‖ ^ 2 ≤ L := by
      calc ∑ p ∈ Finset.Ioc P₁ P₂, ‖aP p‖ ^ 2
          ≤ ∑ _p ∈ Finset.Ioc P₁ P₂, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
              dsimp [aP]; split_ifs <;> norm_num
        _ = L := by simp [L, Nat.card_Ioc]
    have hls := sharp_large_sieve_Ioc P₁ P₂ (2 * R) hP aP
    have hcast : ((2 * R : ℕ) : ℝ) = 2 * (R : ℝ) := by push_cast; ring
    rw [hcast] at hls
    exact hsub.trans (hls.trans (mul_le_mul_of_nonneg_left hnorm (by positivity)))
  have hLS_U :
      ∑ x ∈ dom, ((x.1 : ℝ) / (x.1.totient : ℝ)) * ‖maskSumU (Finset.Ioc U₁ U₂) b t x.2‖ ^ 2 ≤
      (ΔU + (2 * (R : ℝ)) ^ 2) * (C_b ^ 2 * ΔU) := by
    let aU : ℕ → ℂ := fun u => if Nat.Coprime u t then (b u : ℂ) else 0
    have hmask : ∀ {r : ℕ} (ψ : DirichletCharacter ℂ r),
        maskSumU (Finset.Ioc U₁ U₂) b t ψ = ∑ u ∈ Finset.Ioc U₁ U₂, aU u * ψ (u : ZMod r) := by
      intro r ψ; unfold maskSumU; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => by dsimp [aU]; split_ifs <;> simp
    have hsub :
        ∑ x ∈ dom, ((x.1 : ℝ) / (x.1.totient : ℝ)) * ‖maskSumU (Finset.Ioc U₁ U₂) b t x.2‖ ^ 2 ≤
        ∑ r ∈ Finset.Icc 1 (2 * R), ((r : ℝ) / (r.totient : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖∑ u ∈ Finset.Ioc U₁ U₂, aU u * ψ (u : ZMod r)‖ ^ 2 := by
      rw [Finset.sum_sigma]
      have hsub_r : Finset.Ioc R (2 * R) ⊆ Finset.Icc 1 (2 * R) := fun r hr => by
        have := Finset.mem_Ioc.mp hr; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
      refine (Finset.sum_le_sum fun r _ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun _ _ _ =>
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      dsimp only
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp_rw [hmask]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun ψ hψ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hψ).2.1⟩)
        (fun _ _ _ => sq_nonneg _)
    have hnorm : ∑ u ∈ Finset.Ioc U₁ U₂, ‖aU u‖ ^ 2 ≤ C_b ^ 2 * ΔU := by
      calc ∑ u ∈ Finset.Ioc U₁ U₂, ‖aU u‖ ^ 2
          ≤ ∑ _u ∈ Finset.Ioc U₁ U₂, C_b ^ 2 := Finset.sum_le_sum fun u hu => by
              dsimp [aU]
              split_ifs
              · rw [Complex.norm_real, Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hb u hu) 2
              · simp; positivity
        _ = C_b ^ 2 * ΔU := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; ring
    have hls := sharp_large_sieve_Ioc U₁ U₂ (2 * R) hU aU
    have hcast : ((2 * R : ℕ) : ℝ) = 2 * (R : ℝ) := by push_cast; ring
    rw [hcast] at hls
    exact hsub.trans (hls.trans (mul_le_mul_of_nonneg_left hnorm (by positivity)))
  have hsqP : Real.sqrt ((L + (2 * (R : ℝ)) ^ 2) * L) ≤ L + 2 * (R : ℝ) * Real.sqrt L := by
    rw [Real.sqrt_mul (by positivity)]
    have h1 := sqrt_add_le_add_sqrt (Nat.cast_nonneg (P₂ - P₁) : 0 ≤ L) (sq_nonneg (2 * (R : ℝ)))
    rw [Real.sqrt_sq (by positivity)] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg L)
    rw [add_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)] at hmul
    exact hmul
  have hsqU : Real.sqrt ((ΔU + (2 * (R : ℝ)) ^ 2) * (C_b ^ 2 * ΔU)) ≤
      C_b * (ΔU + 2 * (R : ℝ) * Real.sqrt ΔU) := by
    rw [show (ΔU + (2 * (R : ℝ)) ^ 2) * (C_b ^ 2 * ΔU) = C_b ^ 2 * ((ΔU + (2 * (R : ℝ)) ^ 2) * ΔU) by ring,
      Real.sqrt_mul (sq_nonneg C_b), Real.sqrt_sq hCb, Real.sqrt_mul (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ hCb
    have h1 := sqrt_add_le_add_sqrt (Nat.cast_nonneg (U₂ - U₁) : 0 ≤ ΔU) (sq_nonneg (2 * (R : ℝ)))
    rw [Real.sqrt_sq (by positivity)] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg ΔU)
    rw [add_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)] at hmul
    exact hmul
  have hprod :
      Real.sqrt (∑ x ∈ dom, ((x.1 : ℝ) / (x.1.totient : ℝ)) * ‖maskSumP (Finset.Ioc P₁ P₂) t x.2‖ ^ 2) *
      Real.sqrt (∑ x ∈ dom, ((x.1 : ℝ) / (x.1.totient : ℝ)) * ‖maskSumU (Finset.Ioc U₁ U₂) b t x.2‖ ^ 2) ≤
      (L + 2 * (R : ℝ) * Real.sqrt L) * (C_b * (ΔU + 2 * (R : ℝ) * Real.sqrt ΔU)) :=
    mul_le_mul ((Real.sqrt_le_sqrt hLS_P).trans hsqP) ((Real.sqrt_le_sqrt hLS_U).trans hsqU)
      (Real.sqrt_nonneg _) (by positivity)
  refine hrew.trans ((mul_le_mul_of_nonneg_left (hCS.trans hprod) (by positivity)).trans_eq ?_)
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  field_simp [hRpos.ne']
  ring

private lemma sum_inv_two_pow_le (m : ℕ) :
    ∑ k ∈ Finset.range m, (1 : ℝ) / ((2 : ℝ) ^ k) ≤ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hgeom : ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i = 2 - (1 / 2 : ℝ) ^ k := by
      clear ih
      induction k with
      | zero => simp; norm_num
      | succ j ihj =>
        rw [Finset.sum_range_succ, ihj, pow_succ]; ring
    have heq : ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / ((2 : ℝ) ^ i) =
        ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i :=
      Finset.sum_congr rfl fun i _ => by rw [one_div_pow]
    rw [heq, hgeom]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    linarith

private lemma sum_two_pow_le (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- Full large-conductor bound (`R₀ < r ≤ Q`) for one rectangle `(U₁, U₂] × (P₁, P₂]`. -/
theorem large_conductor_rect_bound (U₁ U₂ P₁ P₂ t R₀ Q : ℕ) (b : ℕ → ℝ) {C_b : ℝ}
    (hU : U₁ ≤ U₂) (hP : P₁ ≤ P₂) (hR₀ : 1 ≤ R₀) (hCb : 0 ≤ C_b)
    (hb : ∀ u ∈ Finset.Ioc U₁ U₂, |b u| ≤ C_b) :
    let ΔU : ℝ := ((U₂ - U₁ : ℕ) : ℝ)
    let L : ℝ := ((P₂ - P₁ : ℕ) : ℝ)
    ∑ r ∈ Finset.Ioc R₀ Q, (1 / (r.totient : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
          (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
        ‖maskSumP (Finset.Ioc P₁ P₂) t ψ‖ * ‖maskSumU (Finset.Ioc U₁ U₂) b t ψ‖ ≤
      C_b * (2 * L * ΔU / (R₀ : ℝ) +
        2 * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * (L * Real.sqrt ΔU + ΔU * Real.sqrt L) +
        8 * (Q : ℝ) * Real.sqrt (L * ΔU)) := by
  intro ΔU L
  by_cases hQ : Q ≤ R₀
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · push Not at hQ
    let S := (Finset.range (Nat.log 2 Q + 1)).filter (fun k => 2 ^ k * R₀ < Q)
    have hcov : Finset.Ioc R₀ Q ⊆ S.biUnion (fun k => Finset.Ioc (2 ^ k * R₀) (2 * (2 ^ k * R₀))) := by
      intro r hr
      rcases Finset.mem_Ioc.mp hr with ⟨hr1, hrQ⟩
      have hdiv_pos : 1 ≤ (r - 1) / R₀ := Nat.div_pos (by omega) (by omega)
      set k := Nat.log 2 ((r - 1) / R₀)
      have hpow_le : 2 ^ k ≤ (r - 1) / R₀ := Nat.pow_log_le_self 2 (by omega)
      have hpow_lt : (r - 1) / R₀ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) _
      have hlo : 2 ^ k * R₀ < r := by
        have h1 : 2 ^ k * R₀ ≤ ((r - 1) / R₀) * R₀ := Nat.mul_le_mul_right R₀ hpow_le
        have h2 : ((r - 1) / R₀) * R₀ ≤ r - 1 := Nat.div_mul_le_self (r - 1) R₀
        omega
      have hhi : r ≤ 2 * (2 ^ k * R₀) := by
        have h1 : r - 1 < 2 ^ (k + 1) * R₀ := by
          have := (Nat.div_lt_iff_lt_mul (by omega : 0 < R₀)).mp hpow_lt
          exact this
        have h2 : 2 ^ (k + 1) * R₀ = 2 * (2 ^ k * R₀) := by rw [pow_succ]; ring
        omega
      have hk_lt : k < Nat.log 2 Q + 1 := by
        have h1 : (r - 1) / R₀ ≤ Q := (Nat.div_le_self (r - 1) R₀).trans (by omega)
        have h2 : k ≤ Nat.log 2 Q := Nat.log_mono_right h1
        omega
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, by omega⟩,
        Finset.mem_Ioc.mpr ⟨hlo, hhi⟩⟩
    have hterm_nn : ∀ r : ℕ, 0 ≤ (1 / (r.totient : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
          ‖maskSumP (Finset.Ioc P₁ P₂) t ψ‖ * ‖maskSumU (Finset.Ioc U₁ U₂) b t ψ‖ := fun r =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hstep1 :
        ∑ r ∈ Finset.Ioc R₀ Q, (1 / (r.totient : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
            ‖maskSumP (Finset.Ioc P₁ P₂) t ψ‖ * ‖maskSumU (Finset.Ioc U₁ U₂) b t ψ‖ ≤
        ∑ k ∈ S, C_b * (L * ΔU / ((2 ^ k * R₀ : ℕ) : ℝ) +
          2 * L * Real.sqrt ΔU + 2 * ΔU * Real.sqrt L +
          4 * ((2 ^ k * R₀ : ℕ) : ℝ) * Real.sqrt (L * ΔU)) := by
      have hbi : ∑ r ∈ S.biUnion (fun k => Finset.Ioc (2 ^ k * R₀) (2 * (2 ^ k * R₀))),
            ((1 / (r.totient : ℝ)) *
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
                ‖maskSumP (Finset.Ioc P₁ P₂) t ψ‖ * ‖maskSumU (Finset.Ioc U₁ U₂) b t ψ‖) ≤
          ∑ k ∈ S, ∑ r ∈ Finset.Ioc (2 ^ k * R₀) (2 * (2 ^ k * R₀)),
            ((1 / (r.totient : ℝ)) *
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
                ‖maskSumP (Finset.Ioc P₁ P₂) t ψ‖ * ‖maskSumU (Finset.Ioc U₁ U₂) b t ψ‖) := by
        have haux : ∀ (T : Finset ℕ) (f : ℕ → Finset ℕ) (g : ℕ → ℝ),
            (∀ x, 0 ≤ g x) → ∑ x ∈ T.biUnion f, g x ≤ ∑ k ∈ T, ∑ x ∈ f k, g x := by
          intro T f g hg
          induction T using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have hu := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := g)
            have hint : 0 ≤ ∑ x ∈ f a ∩ s.biUnion f, g x := Finset.sum_nonneg fun x _ => hg x
            linarith
        exact haux S _ _ hterm_nn
      refine (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => hterm_nn _).trans (hbi.trans ?_)
      refine Finset.sum_le_sum fun k _ => ?_
      exact dyadic_large_sieve_block U₁ U₂ P₁ P₂ t (2 ^ k * R₀) b hU hP
        (Nat.mul_pos (pow_pos (by decide) k) hR₀) hCb hb
    have hsum_inv : ∑ k ∈ S, L * ΔU / ((2 ^ k * R₀ : ℕ) : ℝ) ≤ 2 * L * ΔU / (R₀ : ℝ) := by
      have hrew : ∑ k ∈ S, L * ΔU / ((2 ^ k * R₀ : ℕ) : ℝ) =
          (L * ΔU / (R₀ : ℝ)) * ∑ k ∈ S, (1 : ℝ) / ((2 : ℝ) ^ k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
      rw [hrew]
      have hsub : ∑ k ∈ S, (1 : ℝ) / ((2 : ℝ) ^ k) ≤ ∑ k ∈ Finset.range (Nat.log 2 Q + 1), (1 : ℝ) / ((2 : ℝ) ^ k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      calc (L * ΔU / (R₀ : ℝ)) * ∑ k ∈ S, (1 : ℝ) / ((2 : ℝ) ^ k)
          ≤ (L * ΔU / (R₀ : ℝ)) * 2 := mul_le_mul_of_nonneg_left (hsub.trans (sum_inv_two_pow_le _)) (by positivity)
        _ = 2 * L * ΔU / (R₀ : ℝ) := by ring
    have hsum_mid : ∑ _k ∈ S, (2 * L * Real.sqrt ΔU + 2 * ΔU * Real.sqrt L) ≤
        2 * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * (L * Real.sqrt ΔU + ΔU * Real.sqrt L) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (S.card : ℝ) ≤ ((Nat.log 2 Q + 1 : ℕ) : ℝ) := by
        have h1 : S.card ≤ (Finset.range (Nat.log 2 Q + 1)).card := Finset.card_filter_le _ _
        rw [Finset.card_range] at h1; exact_mod_cast h1
      calc (S.card : ℝ) * (2 * L * Real.sqrt ΔU + 2 * ΔU * Real.sqrt L)
          ≤ ((Nat.log 2 Q + 1 : ℕ) : ℝ) * (2 * L * Real.sqrt ΔU + 2 * ΔU * Real.sqrt L) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * (L * Real.sqrt ΔU + ΔU * Real.sqrt L) := by ring
    have hsum_pow : ∑ k ∈ S, ((2 ^ k * R₀ : ℕ) : ℝ) ≤ 2 * (Q : ℝ) := by
      by_cases hSne : S.Nonempty
      · set km := S.max' hSne
        have hkm_mem : km ∈ S := Finset.max'_mem S hSne
        have hkm_lt : 2 ^ km * R₀ < Q := (Finset.mem_filter.mp hkm_mem).2
        have hSsub : S ⊆ Finset.range (km + 1) := fun k hk =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S k hk))
        calc ∑ k ∈ S, ((2 ^ k * R₀ : ℕ) : ℝ)
            ≤ ∑ k ∈ Finset.range (km + 1), ((2 ^ k * R₀ : ℕ) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => by positivity
          _ = (R₀ : ℝ) * ∑ k ∈ Finset.range (km + 1), (2 : ℝ) ^ k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by push_cast; ring
          _ ≤ (R₀ : ℝ) * (2 * (2 : ℝ) ^ km) := mul_le_mul_of_nonneg_left (sum_two_pow_le km) (by positivity)
          _ = 2 * ((2 ^ km * R₀ : ℕ) : ℝ) := by push_cast; ring
          _ ≤ 2 * (Q : ℝ) := by
              have hleQ : ((2 ^ km * R₀ : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hkm_lt.le
              linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]; positivity
    have hsum_R : ∑ k ∈ S, 4 * ((2 ^ k * R₀ : ℕ) : ℝ) * Real.sqrt (L * ΔU) ≤
        8 * (Q : ℝ) * Real.sqrt (L * ΔU) := by
      have hrew : ∑ k ∈ S, 4 * ((2 ^ k * R₀ : ℕ) : ℝ) * Real.sqrt (L * ΔU) =
          (∑ k ∈ S, ((2 ^ k * R₀ : ℕ) : ℝ)) * (4 * Real.sqrt (L * ΔU)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hrew]
      calc (∑ k ∈ S, ((2 ^ k * R₀ : ℕ) : ℝ)) * (4 * Real.sqrt (L * ΔU))
          ≤ (2 * (Q : ℝ)) * (4 * Real.sqrt (L * ΔU)) := mul_le_mul_of_nonneg_right hsum_pow (by positivity)
        _ = 8 * (Q : ℝ) * Real.sqrt (L * ΔU) := by ring
    refine hstep1.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hCb
    have hsplit : ∑ k ∈ S, (L * ΔU / ((2 ^ k * R₀ : ℕ) : ℝ) +
          2 * L * Real.sqrt ΔU + 2 * ΔU * Real.sqrt L +
          4 * ((2 ^ k * R₀ : ℕ) : ℝ) * Real.sqrt (L * ΔU)) =
        (∑ k ∈ S, L * ΔU / ((2 ^ k * R₀ : ℕ) : ℝ)) +
        (∑ _k ∈ S, (2 * L * Real.sqrt ΔU + 2 * ΔU * Real.sqrt L)) +
        (∑ k ∈ S, 4 * ((2 ^ k * R₀ : ℕ) : ℝ) * Real.sqrt (L * ΔU)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit]
    linarith

/-! ### 3. Small Conductor Bound (`1 ≤ r ≤ R₀`) via GRH -/

private lemma norm_maskSumP_sub_unmasked_le (J : Finset ℕ) {t r : ℕ} (ht : 1 ≤ t)
    (ψ : DirichletCharacter ℂ r) :
    ‖maskSumP J t ψ - ∑ p ∈ J.filter Nat.Prime, ψ (p : ZMod r)‖ ≤ (t.primeFactors.card : ℝ) := by
  have hsplit : (∑ p ∈ J.filter Nat.Prime, ψ (p : ZMod r)) =
      maskSumP J t ψ + ∑ p ∈ J.filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t), ψ (p : ZMod r) := by
    unfold maskSumP
    have h1 := (Finset.sum_filter_add_sum_filter_not (J.filter Nat.Prime)
      (fun p => Nat.Coprime p t) (fun p => ψ (p : ZMod r))).symm
    have hf1 : (J.filter Nat.Prime).filter (fun p => Nat.Coprime p t) =
        J.filter (fun p => p.Prime ∧ Nat.Coprime p t) := by ext p; simp only [Finset.mem_filter]; tauto
    have hf2 : (J.filter Nat.Prime).filter (fun p => ¬ Nat.Coprime p t) =
        J.filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t) := by ext p; simp only [Finset.mem_filter]; tauto
    rwa [hf1, hf2] at h1
  have heq : maskSumP J t ψ - ∑ p ∈ J.filter Nat.Prime, ψ (p : ZMod r) =
      -(∑ p ∈ J.filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t), ψ (p : ZMod r)) := by
    linear_combination -hsplit
  rw [heq, norm_neg]
  have hsub : J.filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t) ⊆ t.primeFactors := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hpP, hncop⟩
    have hdvd : p ∣ t := by
      by_contra hndvd
      exact hncop (hpP.coprime_iff_not_dvd.mpr hndvd)
    exact Nat.mem_primeFactors.mpr ⟨hpP, hdvd, by omega⟩
  calc ‖∑ p ∈ J.filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t), ψ (p : ZMod r)‖
      ≤ ∑ p ∈ J.filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t), ‖ψ (p : ZMod r)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ J.filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t), (1 : ℝ) :=
        Finset.sum_le_sum fun p _ => ψ.norm_le_one _
    _ = ((J.filter (fun p => p.Prime ∧ ¬ Nat.Coprime p t)).card : ℝ) := by simp
    _ ≤ (t.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub

/-- Small-conductor bound (`1 ≤ r ≤ R₀`) for one rectangle `(U₁, U₂] × (P₁, P₂]` under GRH. -/
theorem small_conductor_rect_bound (hGRH : GrhPsiHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U₁ U₂ P₁ P₂ t R₀ : ℕ) (b : ℕ → ℝ) (C_b : ℝ),
      U₁ ≤ U₂ → 1 ≤ P₁ → P₁ ≤ P₂ → 1 ≤ t → 1 ≤ R₀ → 0 ≤ C_b →
      (∀ u ∈ Finset.Ioc U₁ U₂, |b u| ≤ C_b) →
      ∑ r ∈ Finset.Icc 1 R₀, (1 / (r.totient : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
            (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
          ‖maskSumP (Finset.Ioc P₁ P₂) t ψ‖ * ‖maskSumU (Finset.Ioc U₁ U₂) b t ψ‖ ≤
        C * C_b * ((U₂ - U₁ : ℕ) : ℝ) *
          ((R₀ : ℝ) ^ 2 * Real.sqrt (P₂ : ℝ) * (Real.log (2 * (R₀ : ℝ) * (P₂ : ℝ))) ^ 2 +
           (R₀ : ℝ) * (t.primeFactors.card : ℝ)) := by
  obtain ⟨C₀, hC₀, hChar⟩ := grh_char_sum_primes_Ioc hGRH
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine ⟨max (2 * C₀) 1, by positivity, fun U₁ U₂ P₁ P₂ t R₀ b C_b hU hP1 hP12 ht hR₀ hCb hb => ?_⟩
  by_cases hPeq : P₁ = P₂
  · subst hPeq
    have hzero : ∀ {r : ℕ} (ψ : DirichletCharacter ℂ r), maskSumP (Finset.Ioc P₁ P₁) t ψ = 0 := by
      intro r ψ; unfold maskSumP; simp
    simp only [hzero, norm_zero, zero_mul, Finset.sum_const_zero, mul_zero]
    positivity
  · have hPlt : P₁ < P₂ := lt_of_le_of_ne hP12 hPeq
    have hU_bd : ∀ {r : ℕ} (ψ : DirichletCharacter ℂ r),
        ‖maskSumU (Finset.Ioc U₁ U₂) b t ψ‖ ≤ C_b * ((U₂ - U₁ : ℕ) : ℝ) := by
      intro r ψ
      unfold maskSumU
      calc ‖∑ u ∈ (Finset.Ioc U₁ U₂).filter (fun u => Nat.Coprime u t), (b u : ℂ) * ψ (u : ZMod r)‖
          ≤ ∑ u ∈ (Finset.Ioc U₁ U₂).filter (fun u => Nat.Coprime u t), ‖(b u : ℂ) * ψ (u : ZMod r)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _u ∈ (Finset.Ioc U₁ U₂).filter (fun u => Nat.Coprime u t), C_b := by
            refine Finset.sum_le_sum fun u hu => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact (mul_le_of_le_one_right (abs_nonneg _) (ψ.norm_le_one _)).trans
              (hb u (Finset.mem_filter.mp hu).1)
        _ ≤ ∑ _u ∈ Finset.Ioc U₁ U₂, C_b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hCb
        _ = C_b * ((U₂ - U₁ : ℕ) : ℝ) := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; ring
    have hper_r : ∀ r ∈ Finset.Icc 1 R₀,
        (1 / (r.totient : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
              (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
            ‖maskSumP (Finset.Ioc P₁ P₂) t ψ‖ * ‖maskSumU (Finset.Ioc U₁ U₂) b t ψ‖ ≤
        max (2 * C₀) 1 * C_b * ((U₂ - U₁ : ℕ) : ℝ) *
          ((R₀ : ℝ) * Real.sqrt (P₂ : ℝ) * (Real.log (2 * (R₀ : ℝ) * (P₂ : ℝ))) ^ 2 +
            (t.primeFactors.card : ℝ)) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrR : r ≤ R₀ := (Finset.mem_Icc.mp hr).2
      have hphi_pos : (0 : ℝ) < (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
      have hphi_le : (r.totient : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast (Nat.totient_le r).trans hrR
      have hcard_char :
          (((Finset.univ : Finset (DirichletCharacter ℂ r)).filter
            (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1)).card : ℝ) ≤ (r.totient : ℝ) := by
        have hc1 := Finset.card_filter_le (Finset.univ : Finset (DirichletCharacter ℂ r))
          (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1)
        have : NeZero r := ⟨by omega⟩
        have hnc : Nat.card (DirichletCharacter ℂ r) = r.totient :=
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
        rw [Nat.card_eq_fintype_card] at hnc
        exact_mod_cast hc1.trans hnc.le
      have hP_bd : ∀ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
            (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
          ‖maskSumP (Finset.Ioc P₁ P₂) t ψ‖ ≤
            2 * C₀ * (R₀ : ℝ) * Real.sqrt (P₂ : ℝ) * (Real.log (2 * (R₀ : ℝ) * (P₂ : ℝ))) ^ 2 +
              (t.primeFactors.card : ℝ) := by
        intro ψ hψ
        have hψne : ψ ≠ 1 := (Finset.mem_filter.mp hψ).2.2
        have h1 := norm_maskSumP_sub_unmasked_le (Finset.Ioc P₁ P₂) ht ψ
        have h2 := hChar r P₁ P₂ ψ hr1 hψne hP1 hPlt
        have hlogA : Real.log 2 ≤ Real.log ((P₁ + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ P₁ + 1))
        have hlog_rP : Real.log (2 * (r : ℝ) * (P₂ : ℝ)) ≤ Real.log (2 * (R₀ : ℝ) * (P₂ : ℝ)) :=
          Real.log_le_log
            (mul_pos (mul_pos (by norm_num) (by exact_mod_cast (by omega : 0 < r)))
              (by exact_mod_cast (by omega : 0 < P₂))) (by
            have : (r : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hrR
            nlinarith)
        have hlog_rP_nn : 0 ≤ Real.log (2 * (r : ℝ) * (P₂ : ℝ)) :=
          Real.log_nonneg (by
            have hrR' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            have hP2' : (2 : ℝ) ≤ (P₂ : ℝ) := by exact_mod_cast (by omega : 2 ≤ P₂)
            nlinarith)
        have h2' : ‖∑ p ∈ (Finset.Ioc P₁ P₂).filter Nat.Prime, ψ (p : ZMod r)‖ ≤
            2 * C₀ * (R₀ : ℝ) * Real.sqrt (P₂ : ℝ) * (Real.log (2 * (R₀ : ℝ) * (P₂ : ℝ))) ^ 2 := by
          refine h2.trans ?_
          have hdiv2 : C₀ * (r.totient : ℝ) * Real.sqrt (P₂ : ℝ) * (Real.log (2 * (r : ℝ) * (P₂ : ℝ))) ^ 2 /
                Real.log ((P₁ + 1 : ℕ) : ℝ) ≤
              2 * C₀ * (r.totient : ℝ) * Real.sqrt (P₂ : ℝ) * (Real.log (2 * (r : ℝ) * (P₂ : ℝ))) ^ 2 := by
            rw [div_le_iff₀ (lt_of_lt_of_le hlog2 hlogA)]
            have hnn : 0 ≤ C₀ * (r.totient : ℝ) * Real.sqrt (P₂ : ℝ) * (Real.log (2 * (r : ℝ) * (P₂ : ℝ))) ^ 2 := by
              positivity
            nlinarith
          refine hdiv2.trans ?_
          have hsq := pow_le_pow_left₀ hlog_rP_nn hlog_rP 2
          have hm1 : 2 * C₀ * (r.totient : ℝ) ≤ 2 * C₀ * (R₀ : ℝ) := by nlinarith
          have hm2 := mul_le_mul hm1 (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg (P₂ : ℝ)))
            (by positivity) (by positivity)
          linarith
        have htri : ‖maskSumP (Finset.Ioc P₁ P₂) t ψ‖ ≤
            ‖∑ p ∈ (Finset.Ioc P₁ P₂).filter Nat.Prime, ψ (p : ZMod r)‖ +
            ‖maskSumP (Finset.Ioc P₁ P₂) t ψ - ∑ p ∈ (Finset.Ioc P₁ P₂).filter Nat.Prime, ψ (p : ZMod r)‖ := by
          simpa only [add_sub_cancel] using norm_add_le
            (∑ p ∈ (Finset.Ioc P₁ P₂).filter Nat.Prime, ψ (p : ZMod r))
            (maskSumP (Finset.Ioc P₁ P₂) t ψ - ∑ p ∈ (Finset.Ioc P₁ P₂).filter Nat.Prime, ψ (p : ZMod r))
        linarith
      set M : ℝ := 2 * C₀ * (R₀ : ℝ) * Real.sqrt (P₂ : ℝ) * (Real.log (2 * (R₀ : ℝ) * (P₂ : ℝ))) ^ 2 +
        (t.primeFactors.card : ℝ)
      have hM_nn : 0 ≤ M := by dsimp [M]; positivity
      have hM_le : M ≤ max (2 * C₀) 1 *
          ((R₀ : ℝ) * Real.sqrt (P₂ : ℝ) * (Real.log (2 * (R₀ : ℝ) * (P₂ : ℝ))) ^ 2 +
            (t.primeFactors.card : ℝ)) := by
        dsimp [M]
        have h1 : 2 * C₀ ≤ max (2 * C₀) 1 := le_max_left _ _
        have h2 : (1 : ℝ) ≤ max (2 * C₀) 1 := le_max_right _ _
        have ha : 0 ≤ (R₀ : ℝ) * Real.sqrt (P₂ : ℝ) * (Real.log (2 * (R₀ : ℝ) * (P₂ : ℝ))) ^ 2 := by positivity
        have hb' : (0 : ℝ) ≤ (t.primeFactors.card : ℝ) := Nat.cast_nonneg _
        nlinarith
      calc (1 / (r.totient : ℝ)) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
                (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
              ‖maskSumP (Finset.Ioc P₁ P₂) t ψ‖ * ‖maskSumU (Finset.Ioc U₁ U₂) b t ψ‖
          ≤ (1 / (r.totient : ℝ)) *
            ∑ _ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
                (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
              (M * (C_b * ((U₂ - U₁ : ℕ) : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ψ hψ => ?_) (by positivity)
            exact mul_le_mul (hP_bd ψ hψ) (hU_bd ψ) (norm_nonneg _) hM_nn
        _ = ((((Finset.univ : Finset (DirichletCharacter ℂ r)).filter
              (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1)).card : ℝ) / (r.totient : ℝ)) *
            (M * (C_b * ((U₂ - U₁ : ℕ) : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (M * (C_b * ((U₂ - U₁ : ℕ) : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hM_nn (by positivity))
            exact (div_le_one hphi_pos).mpr hcard_char
        _ = C_b * ((U₂ - U₁ : ℕ) : ℝ) * M := by ring
        _ ≤ C_b * ((U₂ - U₁ : ℕ) : ℝ) * (max (2 * C₀) 1 *
              ((R₀ : ℝ) * Real.sqrt (P₂ : ℝ) * (Real.log (2 * (R₀ : ℝ) * (P₂ : ℝ))) ^ 2 +
                (t.primeFactors.card : ℝ))) :=
            mul_le_mul_of_nonneg_left hM_le (by positivity)
        _ = max (2 * C₀) 1 * C_b * ((U₂ - U₁ : ℕ) : ℝ) *
              ((R₀ : ℝ) * Real.sqrt (P₂ : ℝ) * (Real.log (2 * (R₀ : ℝ) * (P₂ : ℝ))) ^ 2 +
                (t.primeFactors.card : ℝ)) := by ring
    calc ∑ r ∈ Finset.Icc 1 R₀, (1 / (r.totient : ℝ)) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
                (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
              ‖maskSumP (Finset.Ioc P₁ P₂) t ψ‖ * ‖maskSumU (Finset.Ioc U₁ U₂) b t ψ‖
        ≤ ∑ _r ∈ Finset.Icc 1 R₀,
            max (2 * C₀) 1 * C_b * ((U₂ - U₁ : ℕ) : ℝ) *
              ((R₀ : ℝ) * Real.sqrt (P₂ : ℝ) * (Real.log (2 * (R₀ : ℝ) * (P₂ : ℝ))) ^ 2 +
                (t.primeFactors.card : ℝ)) := Finset.sum_le_sum hper_r
      _ = (R₀ : ℝ) * (max (2 * C₀) 1 * C_b * ((U₂ - U₁ : ℕ) : ℝ) *
              ((R₀ : ℝ) * Real.sqrt (P₂ : ℝ) * (Real.log (2 * (R₀ : ℝ) * (P₂ : ℝ))) ^ 2 +
                (t.primeFactors.card : ℝ))) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ = max (2 * C₀) 1 * C_b * ((U₂ - U₁ : ℕ) : ℝ) *
            ((R₀ : ℝ) ^ 2 * Real.sqrt (P₂ : ℝ) * (Real.log (2 * (R₀ : ℝ) * (P₂ : ℝ))) ^ 2 +
             (R₀ : ℝ) * (t.primeFactors.card : ℝ)) := by ring


end CaiShortConvBV
