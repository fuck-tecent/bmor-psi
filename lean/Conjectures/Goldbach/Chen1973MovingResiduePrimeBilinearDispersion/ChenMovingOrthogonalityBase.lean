import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
 
open Finset Filter
open scoped BigOperators Classical

namespace ChenSourceConvBV
theorem primitiveCharacter_eq_one_iff {q : ℕ} (hq : 0<q) (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter=1 ↔ χ=1 := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  constructor
  · intro h
    rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one

lemma coprime_mod_one_mem_filter {q : ℕ} (hq : q ≠ 0) :
    Nat.mod 1 q ∈ (Finset.range q).filter (fun c => Nat.Coprime c q) := by
  have hpos : 0 < q := Nat.pos_of_ne_zero hq
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.mod_lt 1 hpos, ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with rfl | h1
  · simp
  · change (1 % q).Coprime q
    rw [Nat.mod_eq_of_lt h1]
    exact Nat.coprime_one_left q

noncomputable def convAPError (I : Finset ℕ) (K : ℕ) (b : ℕ → ℝ) (q : ℕ) : ℝ :=
  if hq : q = 0 then 0 else
    ((Finset.range q).filter (fun c => Nat.Coprime c q)).sup'
      ⟨Nat.mod 1 q, coprime_mod_one_mem_filter hq⟩
      (fun c =>
        |(∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
            if Nat.mod (m * n) q = c then b n else 0)
         - (1 / (q.totient : ℝ)) *
           (∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
            if Nat.Coprime (m * n) q then b n else 0)|)

theorem convAPError_nonneg (I : Finset ℕ) (K : ℕ) (b : ℕ → ℝ) (q : ℕ) :
    0 ≤ convAPError I K b q := by
  unfold convAPError
  split_ifs with hq
  · exact le_rfl
  · exact (abs_nonneg _).trans
      (Finset.le_sup'
        (f := fun c =>
          |(∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
              if Nat.mod (m * n) q = c then b n else 0)
           - (1 / (q.totient : ℝ)) *
             (∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
              if Nat.Coprime (m * n) q then b n else 0)|)
        (coprime_mod_one_mem_filter hq))

theorem abs_conv_sub_main_le_convAPError (I : Finset ℕ) (K : ℕ) (b : ℕ → ℝ)
    {q c : ℕ} (hc : c < q) (hcop : Nat.Coprime c q) :
    |(∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
        if Nat.mod (m * n) q = c then b n else 0)
     - (1 / (q.totient : ℝ)) *
       (∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
        if Nat.Coprime (m * n) q then b n else 0)| ≤
      convAPError I K b q := by
  have hq : q ≠ 0 := by omega
  unfold convAPError
  rw [dite_eq_right hq]
  exact Finset.le_sup'
    (f := fun a =>
      |(∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
          if Nat.mod (m * n) q = a then b n else 0)
       - (1 / (q.totient : ℝ)) *
         (∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
          if Nat.Coprime (m * n) q then b n else 0)|)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hcop⟩)

noncomputable def charSumA (I : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m ∈ I.filter Nat.Prime, χ (m : ZMod q)

noncomputable def charSumB (K : ℕ) (b : ℕ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 K, (b n : ℂ) * χ (n : ZMod q)

noncomputable def maskSumA (I : Finset ℕ) (t : ℕ) {r : ℕ}
    (ψ : DirichletCharacter ℂ r) : ℂ :=
  ∑ m ∈ I.filter (fun m => m.Prime ∧ Nat.Coprime m t), ψ (m : ZMod r)

noncomputable def maskSumB (K : ℕ) (b : ℕ → ℝ) (t : ℕ) {r : ℕ}
    (ψ : DirichletCharacter ℂ r) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n t), (b n : ℂ) * ψ (n : ZMod r)

private lemma trivChar_apply_nat {q : ℕ} [NeZero q] (k : ℕ) :
    (1 : DirichletCharacter ℂ q) (k : ZMod q) = if Nat.Coprime k q then 1 else 0 := by
  by_cases hcop : Nat.Coprime k q
  · have hu : IsUnit (k : ZMod q) := (ZMod.isUnit_iff_coprime k q).mpr hcop
    rw [ite_eq_left hcop, MulChar.one_apply hu]
  · have hnu : ¬ IsUnit (k : ZMod q) := fun hu => hcop ((ZMod.isUnit_iff_coprime k q).mp hu)
    rw [ite_eq_right hcop, MulChar.map_nonunit _ hnu]

private lemma conv_char_orthogonality (I : Finset ℕ) (K : ℕ) (b : ℕ → ℝ)
    {q c : ℕ} (hq : 1 ≤ q) (hc : c < q) (hcop : Nat.Coprime c q) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
      χ (c : ZMod q)⁻¹ * (charSumA I χ * charSumB K b χ) =
    (q.totient : ℂ) *
      (((∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
          if Nat.mod (m * n) q = c then b n else 0)
        - (1 / (q.totient : ℝ)) *
          (∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
            if Nat.Coprime (m * n) q then b n else 0) : ℝ) : ℂ) := by
  have hu : IsUnit (c : ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hcop
  have huinv : IsUnit (c : ZMod q)⁻¹ := by
    obtain ⟨u, hu'⟩ := hu
    rw [← hu', ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  have hmod_iff : ∀ k : ℕ, (c : ZMod q) = (k : ZMod q) ↔ Nat.mod k q = c := by
    intro k
    change (c : ZMod q) = (k : ZMod q) ↔ k % q = c
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hc]
    exact eq_comm
  have hprod_expand : ∀ χ : DirichletCharacter ℂ q,
      charSumA I χ * charSumB K b χ =
        ∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
          (b n : ℂ) * χ ((m * n : ℕ) : ZMod q) := by
    intro χ
    unfold charSumA charSumB
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Nat.cast_mul, map_mul]
    ring
  have hall :
      ∑ χ : DirichletCharacter ℂ q, χ (c : ZMod q)⁻¹ * (charSumA I χ * charSumB K b χ) =
      (q.totient : ℂ) *
        ((∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
            if Nat.mod (m * n) q = c then b n else 0 : ℝ) : ℂ) := by
    simp_rw [hprod_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∀ m ∈ I.filter Nat.Prime,
        ∑ χ : DirichletCharacter ℂ q, ∑ n ∈ Finset.Icc 1 K,
          χ (c : ZMod q)⁻¹ * ((b n : ℂ) * χ ((m * n : ℕ) : ZMod q)) =
        (q.totient : ℂ) *
          ((∑ n ∈ Finset.Icc 1 K, if Nat.mod (m * n) q = c then b n else 0 : ℝ) : ℂ) := by
      intro m _
      rw [Finset.sum_comm]
      have hinner : ∀ n ∈ Finset.Icc 1 K,
          ∑ χ : DirichletCharacter ℂ q,
            χ (c : ZMod q)⁻¹ * ((b n : ℂ) * χ ((m * n : ℕ) : ZMod q)) =
          (q.totient : ℂ) * ((if Nat.mod (m * n) q = c then b n else 0 : ℝ) : ℂ) := by
        intro n _
        have : NeZero q := ⟨by omega⟩
        have hrearr :
            ∑ χ : DirichletCharacter ℂ q,
              χ (c : ZMod q)⁻¹ * ((b n : ℂ) * χ ((m * n : ℕ) : ZMod q)) =
            (b n : ℂ) * ∑ χ : DirichletCharacter ℂ q,
              χ (c : ZMod q)⁻¹ * χ ((m * n : ℕ) : ZMod q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ => by ring
        rw [hrearr]
        have horth_mn := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu ((m * n : ℕ) : ZMod q)
        have hsum_eq : (∑ χ : DirichletCharacter ℂ q, χ (c : ZMod q)⁻¹ * χ ((m * n : ℕ) : ZMod q)) =
            if (c : ZMod q) = ((m * n : ℕ) : ZMod q) then (q.totient : ℂ) else 0 := by
          convert horth_mn using 1
        rw [hsum_eq]
        by_cases h : (c : ZMod q) = ((m * n : ℕ) : ZMod q)
        · have h' := (hmod_iff (m * n)).mp h
          rw [ite_eq_left h, ite_eq_left h']
          ring
        · have h' : ¬ Nat.mod (m * n) q = c := fun hh => h ((hmod_iff (m * n)).mpr hh)
          rw [ite_eq_right h, ite_eq_right h']
          simp
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Complex.ofReal_sum]
    rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum, Complex.ofReal_sum]
  have htriv :
      (1 : DirichletCharacter ℂ q) (c : ZMod q)⁻¹ *
        (charSumA I (1 : DirichletCharacter ℂ q) * charSumB K b (1 : DirichletCharacter ℂ q)) =
      ((∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
          if Nat.Coprime (m * n) q then b n else 0 : ℝ) : ℂ) := by
    have : NeZero q := ⟨by omega⟩
    rw [MulChar.one_apply huinv, one_mul, hprod_expand]
    simp_rw [trivChar_apply_nat]
    push_cast
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have hsplit :
      (∑ χ : DirichletCharacter ℂ q, χ (c : ZMod q)⁻¹ * (charSumA I χ * charSumB K b χ)) =
      (1 : DirichletCharacter ℂ q) (c : ZMod q)⁻¹ *
        (charSumA I (1 : DirichletCharacter ℂ q) * charSumB K b (1 : DirichletCharacter ℂ q)) +
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        χ (c : ZMod q)⁻¹ * (charSumA I χ * charSumB K b χ) := by
    have hfilt : (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1) =
        Finset.univ.erase (1 : DirichletCharacter ℂ q) := by
      ext χ; simp
    rw [hfilt]
    exact (Finset.add_sum_erase Finset.univ
      (fun χ : DirichletCharacter ℂ q => χ (c : ZMod q)⁻¹ * (charSumA I χ * charSumB K b χ))
      (Finset.mem_univ 1)).symm
  have hphi_ne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hsub :
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        χ (c : ZMod q)⁻¹ * (charSumA I χ * charSumB K b χ) =
      (q.totient : ℂ) *
        ((∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
            if Nat.mod (m * n) q = c then b n else 0 : ℝ) : ℂ) -
      ((∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
          if Nat.Coprime (m * n) q then b n else 0 : ℝ) : ℂ) := by
    linear_combination hall - htriv - hsplit
  rw [hsub]
  push_cast
  field_simp [hphi_ne]

private lemma convAPError_le_char_sum (I : Finset ℕ) (K : ℕ) (b : ℕ → ℝ) {q : ℕ} (hq : 1 ≤ q) :
    convAPError I K b q ≤
      (1 / (q.totient : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖charSumA I χ‖ * ‖charSumB K b χ‖ := by
  have hq0 : q ≠ 0 := by omega
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold convAPError
  rw [dite_eq_right hq0]
  apply Finset.sup'_le
  intro c hc
  obtain ⟨hcr, hcop⟩ := Finset.mem_filter.mp hc
  have hclt : c < q := Finset.mem_range.mp hcr
  have horth := conv_char_orthogonality I K b hq hclt hcop
  have hrhs_div :
      (1 / (q.totient : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖charSumA I χ‖ * ‖charSumB K b χ‖ =
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖charSumA I χ‖ * ‖charSumB K b χ‖) / (q.totient : ℝ) := by ring
  rw [hrhs_div, le_div_iff₀ hphi_pos, mul_comm _ (q.totient : ℝ)]
  calc (q.totient : ℝ) *
        |(∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
            if Nat.mod (m * n) q = c then b n else 0)
         - (1 / (q.totient : ℝ)) *
           (∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
            if Nat.Coprime (m * n) q then b n else 0)|
      = ‖(q.totient : ℂ) *
          (((∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
              if Nat.mod (m * n) q = c then b n else 0)
            - (1 / (q.totient : ℝ)) *
              (∑ m ∈ I.filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
                if Nat.Coprime (m * n) q then b n else 0) : ℝ) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          χ (c : ZMod q)⁻¹ * (charSumA I χ * charSumB K b χ)‖ := congrArg norm horth.symm
    _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖χ (c : ZMod q)⁻¹ * (charSumA I χ * charSumB K b χ)‖ := norm_sum_le _ _
    _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖charSumA I χ‖ * ‖charSumB K b χ‖ := by
        refine Finset.sum_le_sum fun χ _ => ?_
        rw [norm_mul, norm_mul]
        exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (χ.norm_le_one _)

private lemma char_apply_eq_primitive_mask {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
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
    · have hrcop : ¬ Nat.Coprime n χ.conductor := by
        intro hrc
        apply hqcop
        rw [← hmul]
        exact Nat.coprime_mul_iff_right.mpr ⟨hrc, htcop⟩
      have hnu' : ¬ IsUnit (n : ZMod χ.conductor) :=
        fun hu => hrcop ((ZMod.isUnit_iff_coprime n χ.conductor).mp hu)
      exact (MulChar.map_nonunit χ.primitiveCharacter hnu').symm
    · rfl

private lemma charSumA_eq_maskSumA (I : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charSumA I χ = maskSumA I (q / χ.conductor) χ.primitiveCharacter := by
  unfold charSumA maskSumA
  have hfilt : I.filter (fun m => m.Prime ∧ Nat.Coprime m (q / χ.conductor)) =
      (I.filter Nat.Prime).filter (fun m => Nat.Coprime m (q / χ.conductor)) := by
    ext m; simp only [Finset.mem_filter]; tauto
  rw [hfilt]
  symm
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => (char_apply_eq_primitive_mask χ m).symm

private lemma charSumB_eq_maskSumB (K : ℕ) (b : ℕ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    charSumB K b χ = maskSumB K b (q / χ.conductor) χ.primitiveCharacter := by
  unfold charSumB maskSumB
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [char_apply_eq_primitive_mask χ n]
  split_ifs <;> simp

theorem convAPError_sum_le_primitive (I : Finset ℕ) (K : ℕ) (b : ℕ → ℝ) (j Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ j) * convAPError I K b q ≤
      ∑ t ∈ Finset.Icc 1 Q,
        (((t.divisors.card : ℝ) ^ j) / (t.totient : ℝ)) *
        ∑ r ∈ Finset.Icc 1 Q,
          (((r.divisors.card : ℝ) ^ j) / (r.totient : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
              (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
            ‖maskSumA I t ψ‖ * ‖maskSumB K b t ψ‖ := by
  let dom := (Finset.Icc 1 Q).sigma fun q =>
    (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)
  let cod := ((Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q)).sigma fun tr =>
    (Finset.univ : Finset (DirichletCharacter ℂ tr.2)).filter
      (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1)
  let e : (q : ℕ) × DirichletCharacter ℂ q → (tr : ℕ × ℕ) × DirichletCharacter ℂ tr.2 :=
    fun x => ⟨(x.1 / x.2.conductor, x.2.conductor), x.2.primitiveCharacter⟩
  have h1 :
      ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ j) * convAPError I K b q ≤
      ∑ x ∈ dom,
        (((x.1.divisors.card : ℝ) ^ j) / (x.1.totient : ℝ)) *
          (‖charSumA I x.2‖ * ‖charSumB K b x.2‖) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hbound := convAPError_le_char_sum I K b hq1
    calc ((q.divisors.card : ℝ) ^ j) * convAPError I K b q
        ≤ ((q.divisors.card : ℝ) ^ j) *
            ((1 / (q.totient : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
                ‖charSumA I χ‖ * ‖charSumB K b χ‖) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (((q.divisors.card : ℝ) ^ j) / (q.totient : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
              ‖charSumA I χ‖ * ‖charSumB K b χ‖ := by ring
      _ = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
            (((q.divisors.card : ℝ) ^ j) / (q.totient : ℝ)) *
              (‖charSumA I χ‖ * ‖charSumB K b χ‖) := Finset.mul_sum _ _ _
  have h2 :
      ∑ x ∈ dom,
        (((x.1.divisors.card : ℝ) ^ j) / (x.1.totient : ℝ)) *
          (‖charSumA I x.2‖ * ‖charSumB K b x.2‖) ≤
      ∑ x ∈ dom,
        ((((e x).1.1.divisors.card : ℝ) ^ j) / ((e x).1.1.totient : ℝ)) *
        ((((e x).1.2.divisors.card : ℝ) ^ j) / ((e x).1.2.totient : ℝ)) *
        (‖maskSumA I (e x).1.1 (e x).2‖ * ‖maskSumB K b (e x).1.1 (e x).2‖) := by
    refine Finset.sum_le_sum fun x hx => ?_
    rcases Finset.mem_sigma.mp hx with ⟨hq, _⟩
    have hq1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hq).1
    have hdvd : x.2.conductor ∣ x.1 := x.2.conductor_dvd_level
    have hr_pos : 0 < x.2.conductor := Nat.pos_of_dvd_of_pos hdvd hq1
    have ht_pos : 0 < x.1 / x.2.conductor := Nat.div_pos (Nat.le_of_dvd hq1 hdvd) hr_pos
    have hmul : (x.1 / x.2.conductor) * x.2.conductor = x.1 := Nat.div_mul_cancel hdvd
    have htau : (x.1.divisors.card : ℝ) ^ j ≤
        ((x.1 / x.2.conductor).divisors.card : ℝ) ^ j *
          ((x.2.conductor).divisors.card : ℝ) ^ j := by
      have h0 : x.1.divisors.card ≤
          (x.1 / x.2.conductor).divisors.card * (x.2.conductor).divisors.card := by
        simpa only [hmul] using ExceptionalModuli.divisors_card_mul_le (x.1 / x.2.conductor) x.2.conductor
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h0) j
    have htot : ((x.1 / x.2.conductor).totient : ℝ) * ((x.2.conductor).totient : ℝ) ≤
        (x.1.totient : ℝ) := by
      have h0 := ExceptionalModuli.totient_mul_ge (x.1 / x.2.conductor) x.2.conductor
      rw [hmul] at h0
      exact_mod_cast h0
    have htot_pos : 0 < ((x.1 / x.2.conductor).totient : ℝ) * ((x.2.conductor).totient : ℝ) :=
      mul_pos (by exact_mod_cast Nat.totient_pos.mpr ht_pos)
        (by exact_mod_cast Nat.totient_pos.mpr hr_pos)
    have hfrac : (((x.1.divisors.card : ℝ) ^ j) / (x.1.totient : ℝ)) ≤
        ((((x.1 / x.2.conductor).divisors.card : ℝ) ^ j) / ((x.1 / x.2.conductor).totient : ℝ)) *
        ((((x.2.conductor).divisors.card : ℝ) ^ j) / ((x.2.conductor).totient : ℝ)) := by
      rw [div_mul_div_comm]
      exact div_le_div₀ (by positivity) htau htot_pos htot
    rw [charSumA_eq_maskSumA I x.2, charSumB_eq_maskSumB K b x.2]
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
    have ht_le : x.1 / x.2.conductor ≤ Q := (Nat.div_le_self _ _).trans hqQ
    have hprim_ne : x.2.primitiveCharacter ≠ 1 := by
      intro hEq
      exact hχne ((primitiveCharacter_eq_one_iff hq1 x.2).mp hEq)
    refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨ht_pos, ht_le⟩, Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.primitiveCharacter_isPrimitive, hprim_ne⟩⟩
  have he_inj : Set.InjOn e (dom : Set _) := by
    intro x hx y hy heq
    rcases Finset.mem_sigma.mp hx with ⟨hqx, _⟩
    rcases Finset.mem_sigma.mp hy with ⟨hqy, _⟩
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
  let F : ((tr : ℕ × ℕ) × DirichletCharacter ℂ tr.2) → ℝ := fun z =>
    (((z.1.1.divisors.card : ℝ) ^ j) / (z.1.1.totient : ℝ)) *
    (((z.1.2.divisors.card : ℝ) ^ j) / (z.1.2.totient : ℝ)) *
    (‖maskSumA I z.1.1 z.2‖ * ‖maskSumB K b z.1.1 z.2‖)
  have h3 : ∑ x ∈ dom, F (e x) ≤ ∑ z ∈ cod, F z := by
    rw [← Finset.sum_image he_inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_maps)
      (fun z _ _ => by dsimp [F]; positivity)
  have h4 : ∑ z ∈ cod, F z =
      ∑ t ∈ Finset.Icc 1 Q,
        (((t.divisors.card : ℝ) ^ j) / (t.totient : ℝ)) *
        ∑ r ∈ Finset.Icc 1 Q,
          (((r.divisors.card : ℝ) ^ j) / (r.totient : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
              (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
            ‖maskSumA I t ψ‖ * ‖maskSumB K b t ψ‖ := by
    dsimp only [cod, F]
    rw [Finset.sum_sigma, Finset.sum_product]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => by ring
  exact (h1.trans h2).trans (h3.trans h4.le)

end ChenSourceConvBV
