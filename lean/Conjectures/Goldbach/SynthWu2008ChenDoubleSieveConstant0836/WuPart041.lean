import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart039
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart040

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryProgressionWeil

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def reciprocalProgression (q : ℕ) [NeZero q] (d b : ℤ) (v : ℕ)
    (X Y : ℤ) : ℂ :=
  ∑ t ∈ Finset.Ioc X Y, reciprocalPhase q d ((b + (v : ℤ) * t : ℤ) : ZMod q)

theorem reciprocalPhase_unit_mul {q v : ℕ} [NeZero q] (hv : v.Coprime q)
    (d : ℤ) (z : ZMod q) :
    reciprocalPhase q d ((v : ZMod q) * z) =
      reciprocalPhase q (d * wPhaseInverse v q) z := by
  have hu : IsUnit (v : ZMod q) := (ZMod.isUnit_iff_coprime v q).mpr hv
  by_cases hz : IsUnit z
  · have hi : ((v : ZMod q) * z)⁻¹ = (v : ZMod q)⁻¹ * z⁻¹ := by
      apply ZMod.inv_eq_of_mul_eq_one
      calc
        (v : ZMod q) * z * ((v : ZMod q)⁻¹ * z⁻¹) =
            ((v : ZMod q) * (v : ZMod q)⁻¹) * (z * z⁻¹) := by ring
        _ = 1 := by rw [ZMod.mul_inv_of_unit _ hu, ZMod.mul_inv_of_unit _ hz, one_mul]
    simp only [reciprocalPhase, ite_eq_left (hu.mul hz), ite_eq_left hz, Int.cast_mul,
      iv3_wPhaseInverse_zmod hv, hi, mul_assoc]
  · have hn : ¬ IsUnit ((v : ZMod q) * z) := fun h ↦ hz (IsUnit.mul_iff.mp h).2
    simp only [reciprocalPhase, ite_eq_right hn, ite_eq_right hz]

theorem reciprocalProgression_eq_reciprocalInterval {q v : ℕ} [NeZero q]
    (hv : v.Coprime q) (d b X Y : ℤ) :
    reciprocalProgression q d b v X Y =
      reciprocalInterval q (d * wPhaseInverse v q)
        (X + b * wPhaseInverse v q : ℤ) (Y + b * wPhaseInverse v q : ℤ) := by
  have he (t : ℤ) :
      ((b + (v : ℤ) * t : ℤ) : ZMod q) =
        (v : ZMod q) * ((t + b * wPhaseInverse v q : ℤ) : ZMod q) := by
    push_cast
    rw [iv3_wPhaseInverse_zmod hv]
    calc
      (b : ZMod q) + v * t = v * t + b * ((v : ZMod q) * (v : ZMod q)⁻¹) := by
        rw [ZMod.coe_mul_inv_eq_one v hv]
        ring
      _ = _ := by ring
  unfold reciprocalProgression reciprocalInterval
  simp only [Int.floor_intCast]
  simp_rw [he, reciprocalPhase_unit_mul hv]
  apply Finset.sum_bij (fun (t : ℤ) _ ↦ t + b * wPhaseInverse v q)
  · intro t ht
    simpa only [Finset.mem_Ioc, add_lt_add_iff_right, add_le_add_iff_right] using ht
  · intro t _ u _ h
    exact add_right_cancel h
  · intro t ht
    refine ⟨t - b * wPhaseInverse v q, ?_, by ring⟩
    simp only [Finset.mem_Ioc] at ht ⊢
    omega
  · intro t _
    rfl

theorem reciprocalProgression_short_fouvry {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (_ : NeZero q) (d b : ℤ) (v : ℕ) (X Y : ℤ),
      v.Coprime q → X ≤ Y → Y - X ≤ q →
      ‖reciprocalProgression q d b v X Y‖ ≤
        C * Real.sqrt (q.gcd d.natAbs) * (q : ℝ) ^ (1 / 2 + ε : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := reciprocalInterval_fouvry hε
  refine ⟨C, hC, ?_⟩
  intro q hq d b v X Y hv hXY hlen
  rw [reciprocalProgression_eq_reciprocalInterval hv]
  have hb := hbound q hq (d * wPhaseInverse v q)
    (X + b * wPhaseInverse v q : ℤ) (Y + b * wPhaseInverse v q : ℤ)
    (by
      push_cast
      have hh : (X : ℝ) ≤ Y := by exact_mod_cast hXY
      linarith)
    (by
      push_cast
      have hh : (Y : ℝ) - X ≤ q := by exact_mod_cast hlen
      linarith)
  rw [iv3_gcd_inverse_twist hv] at hb
  exact hb

theorem reciprocalProgression_add (q : ℕ) [NeZero q] (d b : ℤ) (v : ℕ)
    {X M Y : ℤ} (hXM : X ≤ M) (hMY : M ≤ Y) :
    reciprocalProgression q d b v X M + reciprocalProgression q d b v M Y =
      reciprocalProgression q d b v X Y := by
  have he : Finset.Ioc X Y = Finset.Ioc X M ∪ Finset.Ioc M Y := by
    ext t
    simp only [Finset.mem_union, Finset.mem_Ioc]
    omega
  have hd : Disjoint (Finset.Ioc X M) (Finset.Ioc M Y) := by
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    simp only [Finset.mem_Ioc] at ht ht'
    omega
  unfold reciprocalProgression
  rw [he, Finset.sum_union hd]

theorem reciprocalProgression_fouvry {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (_ : NeZero q) (d b : ℤ) (v : ℕ) (X Y : ℤ),
      v.Coprime q → X ≤ Y →
      ‖reciprocalProgression q d b v X Y‖ ≤
        C * (1 + ((Y : ℝ) - X) / q) * Real.sqrt (q.gcd d.natAbs) *
          (q : ℝ) ^ (1 / 2 + ε : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := reciprocalProgression_short_fouvry hε
  refine ⟨C, hC, ?_⟩
  intro q hq d b v X Y hv hXY
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqr : (0 : ℝ) < q := by exact_mod_cast hqpos
  let B : ℝ := C * Real.sqrt (q.gcd d.natAbs) * (q : ℝ) ^ (1 / 2 + ε : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have H (n : ℕ) : ∀ (U V : ℤ), U ≤ V → (V - U).toNat = n →
      ‖reciprocalProgression q d b v U V‖ ≤ (1 + ((V : ℝ) - U) / q) * B := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U V hUV hn
      by_cases hlen : V - U ≤ (q : ℤ)
      · have hb := hbound q hq d b v U V hv hUV hlen
        have hnonneg : 0 ≤ ((V : ℝ) - U) / q :=
          div_nonneg (sub_nonneg.mpr (by exact_mod_cast hUV)) hqr.le
        change ‖reciprocalProgression q d b v U V‖ ≤ (1 + ((V : ℝ) - U) / q) * B
        change ‖reciprocalProgression q d b v U V‖ ≤ B at hb
        nlinarith
      · have hUM : U ≤ U + (q : ℤ) := by omega
        have hMV : U + (q : ℤ) ≤ V := by omega
        have hlt : (V - (U + (q : ℤ))).toNat < n := by omega
        have ht := ih _ hlt (U + q) V hMV rfl
        have hb := hbound q hq d b v U (U + q) hv hUM (by omega)
        rw [← reciprocalProgression_add q d b v hUM hMV]
        calc
          _ ≤ ‖reciprocalProgression q d b v U (U + q)‖ +
              ‖reciprocalProgression q d b v (U + q) V‖ := norm_add_le _ _
          _ ≤ B + (1 + ((V : ℝ) - ((U + (q : ℤ) : ℤ) : ℝ)) / q) * B := by
            exact add_le_add hb ht
          _ = (1 + ((V : ℝ) - U) / q) * B := by
            push_cast
            field_simp
            ring
  calc
    _ ≤ (1 + ((Y : ℝ) - X) / q) * B := H _ X Y hXY rfl
    _ = _ := by dsimp [B]; ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySievedReciprocalInterval

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def reciprocalResidueInterval (q : ℕ) [NeZero q] (d : ℤ) (b v L U : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc L U, if k % v = b % v then reciprocalPhase q d k else 0

theorem reciprocalProgression_nat_Icc (q : ℕ) [NeZero q] (d : ℤ) (b v N : ℕ) :
    (∑ t ∈ Finset.Icc 0 N, reciprocalPhase q d ((b + v * t : ℕ) : ZMod q)) =
      reciprocalProgression q d b v (-1) N := by
  unfold reciprocalProgression
  apply Finset.sum_bij (fun (t : ℕ) _ ↦ (t : ℤ))
  · intro t ht
    simp only [Finset.mem_Icc] at ht
    simp only [Finset.mem_Ioc]
    omega
  · intro t _ u _ he
    exact_mod_cast he
  · intro t ht
    simp only [Finset.mem_Ioc] at ht
    refine ⟨t.toNat, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      omega
    · omega
  · intro t _
    simp only [Nat.cast_add, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]

theorem reciprocalResidueInterval_eq_progression
    (q : ℕ) [NeZero q] (d : ℤ) (b v L U : ℕ) (hv : 0 < v)
    (hne : ((Finset.Icc L U).filter (fun k ↦ k % v = b % v)).Nonempty) :
    ∃ c N : ℕ, L ≤ c ∧ c ≤ U ∧ c % v = b % v ∧ N * v ≤ U - L ∧
      reciprocalResidueInterval q d b v L U =
        reciprocalProgression q d c v (-1) N := by
  let S := (Finset.Icc L U).filter (fun k ↦ k % v = b % v)
  let c := S.min' hne
  have hc : c ∈ S := Finset.min'_mem S hne
  have hc' := Finset.mem_filter.mp hc
  have hcLU := Finset.mem_Icc.mp hc'.1
  let N := (U - c) / v
  have hNv : N * v ≤ U - c := Nat.div_mul_le_self _ _
  refine ⟨c, N, hcLU.1, hcLU.2, hc'.2, hNv.trans (Nat.sub_le_sub_left hcLU.1 U), ?_⟩
  rw [← reciprocalProgression_nat_Icc]
  unfold reciprocalResidueInterval
  rw [← Finset.sum_filter]
  change (∑ k ∈ S, reciprocalPhase q d k) = _
  have hk (k : ℕ) (hkS : k ∈ S) : c + v * ((k - c) / v) = k := by
    have hck : c ≤ k := Finset.min'_le S k hkS
    have hmod : Nat.ModEq v c k := hc'.2.trans (Finset.mem_filter.mp hkS).2.symm
    have hdvd : v ∣ k - c := (Nat.modEq_iff_dvd' hck).mp hmod
    rw [Nat.mul_div_cancel' hdvd]
    omega
  apply Finset.sum_bij (fun k _ ↦ (k - c) / v)
  · intro k hkS
    have hkU := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkS).1).2
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (Nat.sub_le_sub_right hkU c)⟩
  · intro k hkS l hlS he
    have hk' := hk k hkS
    have hl' := hk l hlS
    rw [he] at hk'
    exact hk'.symm.trans hl'
  · intro t ht
    have htN := (Finset.mem_Icc.mp ht).2
    have htv : v * t ≤ U - c := by
      calc
        v * t ≤ v * N := Nat.mul_le_mul_left _ htN
        _ ≤ U - c := by simpa [Nat.mul_comm] using hNv
    refine ⟨c + v * t, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_Icc.mpr
        omega
      · simpa using hc'.2
    · simp [hv]
  · intro k hkS
    rw [hk k hkS]

theorem reciprocalResidueInterval_fouvry {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (_ : NeZero q) (d : ℤ) (b v L U : ℕ),
      0 < v → v.Coprime q →
      ‖reciprocalResidueInterval q d b v L U‖ ≤
        C * (1 + ((U - L + 1 : ℕ) : ℝ) / ((v : ℝ) * q)) *
          Real.sqrt (q.gcd d.natAbs) * (q : ℝ) ^ (1 / 2 + ε : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := reciprocalProgression_fouvry hε
  refine ⟨2 * C, by positivity, ?_⟩
  intro q hq d b v L U hv hvq
  have hqr : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  by_cases hne : ((Finset.Icc L U).filter (fun k ↦ k % v = b % v)).Nonempty
  · obtain ⟨c, N, _, _, _, hNv, he⟩ :=
      reciprocalResidueInterval_eq_progression q d b v L U hv hne
    rw [he]
    have hb := hbound q hq d c v (-1) N hvq (by omega)
    have hqone : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hNvR : (N : ℝ) * v ≤ (U - L + 1 : ℕ) := by
      exact_mod_cast (hNv.trans (Nat.le_succ _))
    have hfrac : (1 + ((N : ℝ) - (-1 : ℤ)) / q) ≤
        2 * (1 + ((U - L + 1 : ℕ) : ℝ) / ((v : ℝ) * q)) := by
      norm_num
      have hNq : (N : ℝ) / q ≤ ((U - L + 1 : ℕ) : ℝ) / ((v : ℝ) * q) := by
        apply (div_le_div_iff₀ hqr (mul_pos hvr hqr)).mpr
        nlinarith
      have hi : (1 : ℝ) / q ≤ 1 := (div_le_one hqr).mpr hqone
      rw [add_div]
      have hn : 0 ≤ ((U - L + 1 : ℕ) : ℝ) / ((v : ℝ) * q) := by positivity
      push_cast at hNq hn
      linarith
    calc
      _ ≤ C * (1 + ((N : ℝ) - (-1 : ℤ)) / q) *
          Real.sqrt (q.gcd d.natAbs) * (q : ℝ) ^ (1 / 2 + ε : ℝ) := hb
      _ ≤ _ := by
        have hs : 0 ≤ Real.sqrt (q.gcd d.natAbs) := Real.sqrt_nonneg _
        have hp : 0 ≤ (q : ℝ) ^ (1 / 2 + ε : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac hC.le) hs) hp]
  · have hz : reciprocalResidueInterval q d b v L U = 0 := by
      unfold reciprocalResidueInterval
      rw [← Finset.sum_filter, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    rw [hz, norm_zero]
    positivity

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySievedReciprocal

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def sievedReciprocalInterval (q : ℕ) [NeZero q] (d : ℤ) (b v A L U : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc L U,
    if k % v = b % v ∧ k.Coprime A then reciprocalPhase q d k else 0

def reciprocalDivisorInterval (q : ℕ) [NeZero q] (d : ℤ) (b v e L U : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc L U,
    if k % v = b % v ∧ e ∣ k then reciprocalPhase q d k else 0

theorem reciprocalDivisorInterval_eq_zero_of_not_coprime_modulus
    (q : ℕ) [NeZero q] (d : ℤ) (b v e L U : ℕ) (heq : ¬ e.Coprime q) :
    reciprocalDivisorInterval q d b v e L U = 0 := by
  unfold reciprocalDivisorInterval
  apply Finset.sum_eq_zero
  intro k _
  split_ifs with hk
  · have hku : ¬ IsUnit (k : ZMod q) := by
      intro hu
      exact heq (((ZMod.isUnit_iff_coprime k q).mp hu).of_dvd_left hk.2)
    simp only [reciprocalPhase, ite_eq_right hku]
  · rfl

theorem reciprocalDivisorInterval_eq_zero_of_not_coprime_step
    (q : ℕ) [NeZero q] (d : ℤ) (b v e L U : ℕ)
    (hbv : b.Coprime v) (hev : ¬ e.Coprime v) :
    reciprocalDivisorInterval q d b v e L U = 0 := by
  unfold reciprocalDivisorInterval
  apply Finset.sum_eq_zero
  intro k _
  split_ifs with hk
  · have hkv : k.Coprime v := by
      change k.gcd v = 1
      exact (Nat.ModEq.gcd_eq hk.1).trans hbv
    exact False.elim (hev (hkv.of_dvd_left hk.2))
  · rfl

theorem reciprocalDivisorInterval_eq_crt
    (q : ℕ) [NeZero q] (d : ℤ) (b v e L U : ℕ) (hev : e.Coprime v) :
    reciprocalDivisorInterval q d b v e L U =
      reciprocalResidueInterval q d (Nat.chineseRemainder hev 0 b) (e * v) L U := by
  unfold reciprocalDivisorInterval reciprocalResidueInterval
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  apply propext
  constructor
  · intro hk
    exact Nat.chineseRemainder_modEq_unique hev
      (Nat.modEq_zero_iff_dvd.mpr hk.2) hk.1
  · intro hk
    have he := (Nat.modEq_and_modEq_iff_modEq_mul hev).mpr hk
    constructor
    · exact he.2.trans (Nat.chineseRemainder hev 0 b).prop.2
    · exact Nat.modEq_zero_iff_dvd.mp
        (he.1.trans (Nat.chineseRemainder hev 0 b).prop.1)

theorem sievedReciprocalInterval_eq_moebius
    (q : ℕ) [NeZero q] (d : ℤ) (b v A L U : ℕ) (hA : A ≠ 0) :
    sievedReciprocalInterval q d b v A L U =
      ∑ e ∈ A.divisors, (ArithmeticFunction.moebius e : ℂ) *
        reciprocalDivisorInterval q d b v e L U := by
  have hind (k : ℕ) :
      (if k.Coprime A then (1 : ℂ) else 0) =
        ∑ e ∈ A.divisors, if e ∣ k then (ArithmeticFunction.moebius e : ℂ) else 0 := by
    have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (coprime_indicator_eq_moebius hA k)
    simpa only [Complex.ofReal_sum, apply_ite, Complex.ofReal_one, Complex.ofReal_zero,
      Complex.ofReal_intCast] using h
  unfold sievedReciprocalInterval reciprocalDivisorInterval
  calc
    _ = ∑ k ∈ Finset.Icc L U,
        (∑ e ∈ A.divisors, if e ∣ k then (ArithmeticFunction.moebius e : ℂ) else 0) *
          (if k % v = b % v then reciprocalPhase q d k else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← hind]
      split_ifs <;> simp_all
    _ = _ := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> simp_all

theorem reciprocalDivisorInterval_fouvry {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (_ : NeZero q) (d : ℤ) (b v e L U : ℕ),
      0 < v → v.Coprime q → 0 < e → e.Coprime q → e.Coprime v →
      ‖reciprocalDivisorInterval q d b v e L U‖ ≤
        C * (1 + ((U - L + 1 : ℕ) : ℝ) / ((e : ℝ) * v * q)) *
          Real.sqrt (q.gcd d.natAbs) * (q : ℝ) ^ (1 / 2 + ε : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := reciprocalResidueInterval_fouvry hε
  refine ⟨C, hC, ?_⟩
  intro q hq d b v e L U hv hvq he heq hev
  rw [reciprocalDivisorInterval_eq_crt q d b v e L U hev]
  simpa only [Nat.cast_mul] using hbound q hq d
    (Nat.chineseRemainder hev 0 b) (e * v) L U (Nat.mul_pos he hv) (heq.mul_left hvq)

theorem sievedReciprocalInterval_fouvry {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (_ : NeZero q) (d : ℤ) (b v A L U : ℕ),
      0 < v → v.Coprime q → b.Coprime v → 0 < A →
      ‖sievedReciprocalInterval q d b v A L U‖ ≤
        C * (A.divisors.card : ℝ) *
          (1 + ((U - L + 1 : ℕ) : ℝ) / ((v : ℝ) * q)) *
          Real.sqrt (q.gcd d.natAbs) * (q : ℝ) ^ (1 / 2 + ε : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := reciprocalDivisorInterval_fouvry hε
  refine ⟨C, hC, ?_⟩
  intro q hq d b v A L U hv hvq hbv hA
  let B : ℝ := C * (1 + ((U - L + 1 : ℕ) : ℝ) / ((v : ℝ) * q)) *
    Real.sqrt (q.gcd d.natAbs) * (q : ℝ) ^ (1 / 2 + ε : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hdiv (e : ℕ) (heA : e ∈ A.divisors) :
      ‖reciprocalDivisorInterval q d b v e L U‖ ≤ B := by
    by_cases heq : e.Coprime q
    · by_cases hev : e.Coprime v
      · have he : 0 < e := Nat.pos_of_mem_divisors heA
        have hb := hbound q hq d b v e L U hv hvq he heq hev
        have hqr : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
        have hvr : (0 : ℝ) < v := by exact_mod_cast hv
        have her : (1 : ℝ) ≤ e := by exact_mod_cast he
        have hden : (v : ℝ) * q ≤ (e : ℝ) * v * q := by
          simpa only [one_mul, mul_assoc] using
            mul_le_mul_of_nonneg_right her (mul_pos hvr hqr).le
        have hf := div_le_div_of_nonneg_left
          (show (0 : ℝ) ≤ (U - L + 1 : ℕ) by positivity) (mul_pos hvr hqr) hden
        apply hb.trans
        dsimp [B]
        gcongr
      · rw [reciprocalDivisorInterval_eq_zero_of_not_coprime_step q d b v e L U hbv hev,
          norm_zero]
        exact hB
    · rw [reciprocalDivisorInterval_eq_zero_of_not_coprime_modulus q d b v e L U heq,
        norm_zero]
      exact hB
  rw [sievedReciprocalInterval_eq_moebius q d b v A L U hA.ne']
  calc
    _ ≤ ∑ e ∈ A.divisors,
        ‖(ArithmeticFunction.moebius e : ℂ) * reciprocalDivisorInterval q d b v e L U‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _e ∈ A.divisors, B := by
      apply Finset.sum_le_sum
      intro e heA
      rw [norm_mul]
      have hmu : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := e))
      simpa only [one_mul] using mul_le_mul hmu (hdiv e heA) (norm_nonneg _) (by positivity)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; dsimp [B]; ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryResonanceCount

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem iv3_resonance_equation
    {d₁ n n₂ n₂' s s' : ℕ} {a h h' : ℤ} (ha : a ≠ 0)
    (hl : iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h' = 0) :
    (h * n₂' * s') * ((d₁ : ℤ) * n - n₂) =
      h' * n₂ * s * ((d₁ : ℤ) * n - n₂') := by
  exact sub_eq_zero.mp ((mul_eq_zero.mp hl).resolve_left ha)

theorem iv3_resonance_n₂_dvd
    {d₁ n n₂ n₂' s s' : ℕ} {a h h' : ℤ} (ha : a ≠ 0)
    (hc : (d₁ * n).Coprime n₂)
    (hl : iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h' = 0) :
    n₂ ∣ (h * n₂' * s').natAbs := by
  let P : ℤ := h * n₂' * s'
  have he := iv3_resonance_equation ha hl
  have hd : (n₂ : ℤ) ∣ P * ((d₁ : ℤ) * n - n₂) := by
    refine ⟨h' * s * ((d₁ : ℤ) * n - n₂'), ?_⟩
    dsimp only [P]
    rw [he]
    ring
  have hp : (n₂ : ℤ) ∣ P * (d₁ * n : ℕ) := by
    have heq : P * (d₁ * n : ℕ) =
        P * ((d₁ : ℤ) * n - n₂) + P * n₂ := by push_cast; ring
    rw [heq]
    exact hd.add (dvd_mul_left (n₂ : ℤ) P)
  have habs : n₂ ∣ P.natAbs * (d₁ * n) := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
      Int.natAbs_dvd_natAbs.mpr hp
  exact hc.symm.dvd_of_dvd_mul_right habs

theorem iv3_resonance_s_dvd
    {d₁ n n₂ n₂' s s' : ℕ} {a h h' : ℤ} (ha : a ≠ 0)
    (hl : iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h' = 0) :
    s ∣ ((h * n₂' * s') * ((d₁ : ℤ) * n - n₂)).natAbs := by
  have hd : (s : ℤ) ∣ (h * n₂' * s') * ((d₁ : ℤ) * n - n₂) := by
    refine ⟨h' * n₂ * ((d₁ : ℤ) * n - n₂'), ?_⟩
    rw [iv3_resonance_equation ha hl]
    ring
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd

theorem iv3_resonance_frequency_unique
    {d₁ n n₂ n₂' s s' : ℕ} {a h h₁ h₂ : ℤ} (ha : a ≠ 0)
    (hn₂ : 0 < n₂) (hs : 0 < s) (hδ : (d₁ : ℤ) * n - n₂' ≠ 0)
    (h₁l : iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h₁ = 0)
    (h₂l : iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h₂ = 0) :
    h₁ = h₂ := by
  have he := (iv3_resonance_equation ha h₁l).symm.trans
    (iv3_resonance_equation ha h₂l)
  have hn₂' : (n₂ : ℤ) ≠ 0 := by positivity
  have hs' : (s : ℤ) ≠ 0 := by positivity
  exact mul_right_cancel₀ hn₂' (mul_right_cancel₀ hs' (mul_right_cancel₀ hδ he))

def iv3ResonanceDivisorPairs (d₁ n : ℕ) (P : ℤ) : Finset (Σ _ : ℕ, ℕ) :=
  P.natAbs.divisors.sigma fun n₂ ↦
    (P * ((d₁ : ℤ) * n - n₂)).natAbs.divisors

theorem card_iv3ResonanceDivisorPairs (d₁ n : ℕ) (P : ℤ) :
    (iv3ResonanceDivisorPairs d₁ n P).card =
      ∑ n₂ ∈ P.natAbs.divisors,
        fouvryTau 2 (P * ((d₁ : ℤ) * n - n₂)).natAbs := by
  simp only [iv3ResonanceDivisorPairs, card_sigma, fouvryTau_two]

def iv3ResonanceEncode (t : ℕ × ℕ × ℤ) : Σ _ : ℕ, ℕ := ⟨t.1, t.2.1⟩

theorem iv3_resonance_encode_injOn
    {d₁ n n₂' s' : ℕ} {a h : ℤ} (ha : a ≠ 0)
    (hδ' : (d₁ : ℤ) * n - n₂' ≠ 0) {S : Finset (ℕ × ℕ × ℤ)}
    (hS : ∀ t ∈ S, 0 < t.1 ∧ 0 < t.2.1 ∧
      iv3CorrelationNumerator d₁ n t.1 n₂' t.2.1 s' a h t.2.2 = 0) :
    Set.InjOn iv3ResonanceEncode S := by
  rintro ⟨n₂, s, h₁⟩ ht ⟨m₂, u, h₂⟩ hu he
  have hn : n₂ = m₂ := congrArg Sigma.fst he
  have hs : s = u := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
  subst m₂
  subst u
  have hh := iv3_resonance_frequency_unique ha (hS _ ht).1
    (hS _ ht).2.1 hδ' (hS _ ht).2.2 (hS _ hu).2.2
  exact congrArg (fun j : ℤ => (n₂, s, j)) hh

theorem iv3_resonance_encode_mem
    {d₁ n n₂' s' : ℕ} {a h : ℤ} (ha : a ≠ 0)
    (hP : h * n₂' * s' ≠ 0) {t : ℕ × ℕ × ℤ}
    (hc : (d₁ * n).Coprime t.1) (hδ : (d₁ : ℤ) * n - t.1 ≠ 0)
    (hl : iv3CorrelationNumerator d₁ n t.1 n₂' t.2.1 s' a h t.2.2 = 0) :
    iv3ResonanceEncode t ∈ iv3ResonanceDivisorPairs d₁ n (h * n₂' * s') := by
  apply mem_sigma.mpr
  constructor
  · exact Nat.mem_divisors.mpr
      ⟨iv3_resonance_n₂_dvd ha hc hl, Int.natAbs_ne_zero.mpr hP⟩
  · exact Nat.mem_divisors.mpr
      ⟨iv3_resonance_s_dvd ha hl, Int.natAbs_ne_zero.mpr (mul_ne_zero hP hδ)⟩

theorem iv3_resonance_card_le_divisor_sum
    {d₁ n n₂' s' : ℕ} {a h : ℤ} (ha : a ≠ 0)
    (hP : h * n₂' * s' ≠ 0) (hδ' : (d₁ : ℤ) * n - n₂' ≠ 0)
    (S : Finset (ℕ × ℕ × ℤ))
    (hS : ∀ t ∈ S, 0 < t.1 ∧ 0 < t.2.1 ∧
      (d₁ * n).Coprime t.1 ∧ (d₁ : ℤ) * n - t.1 ≠ 0 ∧
      iv3CorrelationNumerator d₁ n t.1 n₂' t.2.1 s' a h t.2.2 = 0) :
    S.card ≤ ∑ n₂ ∈ (h * n₂' * s').natAbs.divisors,
      fouvryTau 2 ((h * n₂' * s') * ((d₁ : ℤ) * n - n₂)).natAbs := by
  rw [← card_iv3ResonanceDivisorPairs]
  apply card_le_card_of_injOn iv3ResonanceEncode
  · intro t ht
    exact iv3_resonance_encode_mem ha hP (hS t ht).2.2.1
      (hS t ht).2.2.2.1 (hS t ht).2.2.2.2
  · exact iv3_resonance_encode_injOn ha hδ'
      (fun t ht => ⟨(hS t ht).1, (hS t ht).2.1, (hS t ht).2.2.2.2⟩)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryResonanceBound

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem iv3_resonance_divisor_sum_le_local_scales
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d₁ n : ℕ) (P : ℤ) (A B : ℝ),
      0 ≤ A → 0 ≤ B → (P.natAbs : ℝ) ≤ A →
      ((d₁ * n + P.natAbs : ℕ) : ℝ) ≤ B →
      (∑ j ∈ P.natAbs.divisors,
        (fouvryTau 2 (P * ((d₁ : ℤ) * n - j)).natAbs : ℝ)) ≤
        C * A ^ (2 * ε) * B ^ ε := by
  obtain ⟨C, hC, hτ⟩ := fouvryTau_le_const_rpow (k := 2) (by omega) hε
  have hτall (m : ℕ) : (fouvryTau 2 m : ℝ) ≤ C * (m : ℝ) ^ ε := by
    obtain rfl | hm := eq_or_ne m 0
    · simp only [fouvryTau_zero, Nat.cast_zero]
      exact mul_nonneg hC.le (Real.rpow_nonneg (by rfl) _)
    · exact hτ m (Nat.pos_of_ne_zero hm)
  refine ⟨C ^ 2, by positivity, ?_⟩
  intro d₁ n P A B hA hB hPA hDB
  have hsmall (j : ℕ) (hj : j ∈ P.natAbs.divisors) :
      (fouvryTau 2 (P * ((d₁ : ℤ) * n - j)).natAbs : ℝ) ≤
        C * (A * B) ^ ε := by
    have hjle : j ≤ P.natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hj).2)
        (Nat.mem_divisors.mp hj).1
    have hd : ((d₁ : ℤ) * n - j).natAbs ≤ d₁ * n + P.natAbs := by
      calc
        _ ≤ d₁ * n + j := by
          simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
            Int.natAbs_sub_le ((d₁ : ℤ) * n) j
        _ ≤ _ := Nat.add_le_add_left hjle _
    have hprod : ((P * ((d₁ : ℤ) * n - j)).natAbs : ℝ) ≤ A * B := by
      rw [Int.natAbs_mul, Nat.cast_mul]
      exact mul_le_mul hPA
        ((show (((d₁ : ℤ) * n - j).natAbs : ℝ) ≤
          ((d₁ * n + P.natAbs : ℕ) : ℝ) by exact_mod_cast hd).trans hDB)
        (by positivity) hA
    exact (hτall _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hprod hε.le) hC.le)
  have hcount : (fouvryTau 2 P.natAbs : ℝ) ≤ C * A ^ ε :=
    (hτall _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hPA hε.le) hC.le)
  calc
    _ ≤ ∑ _j ∈ P.natAbs.divisors, C * (A * B) ^ ε := sum_le_sum hsmall
    _ = (fouvryTau 2 P.natAbs : ℝ) * (C * (A * B) ^ ε) := by
      simp [fouvryTau_two]
    _ ≤ (C * A ^ ε) * (C * (A * B) ^ ε) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = C ^ 2 * A ^ (2 * ε) * B ^ ε := by
      rw [Real.mul_rpow hA hB]
      have he : A ^ (2 * ε) = (A ^ ε) ^ 2 := by
        rw [mul_comm (2 : ℝ) ε, Real.rpow_mul hA, Real.rpow_two]
      rw [he]
      ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectLocalScaleFrequency

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem directLocalScale_lcm_eq
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {t : WExtractedTuple × ℤ}
    (ht : t ∈ wExtractedKeyFiber H N Q a P R S ξ b K) :
    (wExtractedOriginal t.1).1.1.lcm (wExtractedOriginal t.1).1.2 =
      K.D * (wGCDTuple (wExtractedOriginal t.1)).k₁ * t.1.1.2.1 * t.1.1.2.2 := by
  have hz := (mem_wExtractedFrequencies_iff.mp
    (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp ht).1).1).1
  have hv := (wExtractedOriginal_valid hN hQ hz).1
  rw [hv.lcm_eq, wExtracted_k₂_eq hN hQ hz, (wExtractedKeyFiber_moduli ht).1]
  exact Nat.mul_assoc _ _ _ |>.symm

theorem directLocalScale_lcm_le
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {j : Fin 5 → ℕ} {positive : Bool}
    {t : WExtractedTuple × ℤ}
    (ht : t ∈ wAnalyticDyadicBlock
      (wExtractedKeyFiber H N Q a P R S ξ b K) j positive) :
    ((wExtractedOriginal t.1).1.1.lcm (wExtractedOriginal t.1).1.2 : ℝ) ≤
      8 * ((K.D : ℝ) * 2 ^ j 1 * 2 ^ j 3 * 2 ^ j 4) := by
  rw [directLocalScale_lcm_eq hN hQ (mem_filter.mp ht).1]
  push_cast
  have hb := wAnalyticDyadicBlock_bounds hN hQ ht
  have hk : ((wGCDTuple (wExtractedOriginal t.1)).k₁ : ℝ) ≤ 2 * 2 ^ j 1 := (hb 1).2.le
  have hr : (t.1.1.2.1 : ℝ) ≤ 2 * 2 ^ j 3 := (hb 3).2.le
  have hs : (t.1.1.2.2 : ℝ) ≤ 2 * 2 ^ j 4 := (hb 4).2.le
  calc
    _ ≤ (K.D : ℝ) * (2 * 2 ^ j 1) * (2 * 2 ^ j 3) * (2 * 2 ^ j 4) := by
      gcongr
    _ = _ := by ring

theorem directLocalScale_floor_frequency_le
    {M Z : ℝ} (hM : 0 < M) (hZ : 0 ≤ Z) {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {j : Fin 5 → ℕ} {positive : Bool}
    {t : WExtractedTuple × ℤ}
    (ht : t ∈ wAnalyticDyadicBlock
      (wExtractedKeyFiber (wFloorCutoff M Z) N Q a P R S ξ b K) j positive) :
    (2 : ℝ) ^ j 0 ≤
      8 * ((K.D : ℝ) * 2 ^ j 1 * 2 ^ j 3 * 2 ^ j 4) / M * Z := by
  have hf := (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp (mem_filter.mp ht).1).1).1
  obtain ⟨_, hlo, hhi⟩ := mem_wExtractedFrequencies_iff.mp hf
  have habs : t.2.natAbs ≤ wFloorCutoff M Z
      (wExtractedOriginal t.1).1.1 (wExtractedOriginal t.1).1.2 := by
    have hi := abs_le.mpr ⟨hlo, hhi⟩
    rw [← Int.natCast_natAbs] at hi
    exact_mod_cast hi
  have hfloor : (t.2.natAbs : ℝ) ≤
      ((wExtractedOriginal t.1).1.1.lcm (wExtractedOriginal t.1).1.2 : ℝ) / M * Z :=
    (Nat.cast_le.mpr habs).trans (Nat.floor_le (by positivity))
  exact (wAnalyticDyadicBlock_bounds hN hQ ht 0).1.trans
    (hfloor.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (directLocalScale_lcm_le hN hQ ht) hM.le) hZ))

theorem directLocalScale_frequency_change_variables
    {M T x A Z : ℝ} (hM : M ≠ 0) (hT : T ≠ 0) (hx : x = 4 * M * T) :
    8 * A / M * Z = 32 * A * Z * T / x := by
  rw [hx]
  field_simp
  ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKFloorPhase

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wExtractedFloorKey_phase_budget_kscale
    {Cscale M T x Z y : ℝ} (hC : 1 ≤ Cscale) (hM : 0 < M) (hT : 0 < T) (hZ : 0 ≤ Z)
    (hx : x = 4 * M * T) (hy : y ∈ Set.Icc (1 / 2 : ℝ) 3)
    {N Q : Finset ℕ} (hN : ∀ n ∈ N, T ≤ (n : ℝ))
    (hQ : ∀ q ∈ Q, 0 < q) {a : ℤ} (ha : |(a : ℝ)| ≤ Cscale*x)
    {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ} {K : WExtractedKey}
    {t : WExtractedTuple × ℤ}
    (ht : t ∈ wExtractedKeyFiber (wFloorCutoff M Z) N Q a P R S ξ b K) :
    let v := wGCDTuple (wExtractedOriginal t.1)
    |(t.2 : ℝ)| *
        (|M * y| / ((K.D : ℝ) * v.k₁ * t.1.1.2.1 * t.1.1.2.2) +
          |(a : ℝ)| / ((v.n₁ : ℝ) * v.k₁ * t.1.1.2.1 * t.1.1.2.2 * K.D')) ≤
      (3+4*Cscale) * Z := by
  have hNpos : ∀ n ∈ N, 0 < n := fun n hn =>
    Nat.cast_pos.mp (hT.trans_le (hN n hn))
  have hf := (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp ht).1).1
  obtain ⟨hz, hlo, hhi⟩ := mem_wExtractedFrequencies_iff.mp hf
  have hm := mem_wFactorExtractionTuples_iff.mp hz
  obtain ⟨hv, _⟩ := wExtractedOriginal_valid hNpos hQ hz
  have hmem : (wExtractedOriginal t.1).2.1 ∈ N := hm.2.2.2.2.2.2.2.1
  have hu : |M * y| ≤ 3 * M := by
    rw [abs_of_nonneg (mul_nonneg hM.le (by linarith [hy.1]))]
    nlinarith [hy.2]
  have hb := wAnalytic_phase_budget_kscale hv hC hM.le hT (hN _ hmem) hx ha hu t.2
  have hl : 0 < (wExtractedOriginal t.1).1.1.lcm (wExtractedOriginal t.1).1.2 := by
    rw [hv.lcm_eq]
    exact Nat.mul_pos (Nat.mul_pos hv.D_pos hv.k₁_pos) hv.k₂_pos
  have hs := wFloorCutoff_mem_Icc_scale hM hZ hl (mem_Icc.mpr ⟨hlo, hhi⟩)
  have hp := hb.trans (show
      (3+4*Cscale) * M * |(t.2 : ℝ)| /
          ((wExtractedOriginal t.1).1.1.lcm (wExtractedOriginal t.1).1.2 : ℝ) ≤
        (3+4*Cscale) * Z from by
      calc
        _ = (3+4*Cscale) * (M * |(t.2 : ℝ)| /
          ((wExtractedOriginal t.1).1.1.lcm (wExtractedOriginal t.1).1.2 : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity))
  have hk := wExtracted_k₂_eq hNpos hQ hz
  have hmods := wExtractedKeyFiber_moduli ht
  simpa only [hk, Nat.cast_mul, mul_assoc, hmods.1, hmods.2] using hp

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKBlockPhase

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wAnalyticDyadicBlock_parameter_budget_kscale
    {Cscale M T x Z y : ℝ} (hC : 1 ≤ Cscale) (hM : 0 < M) (hT : 0 < T) (hZ : 0 ≤ Z)
    (hx : x = 4 * M * T) (hy : y ∈ Set.Icc (1 / 2 : ℝ) 3)
    {N Q : Finset ℕ} (hN : ∀ n ∈ N, T ≤ (n : ℝ))
    (hQ : ∀ q ∈ Q, 0 < q) {a : ℤ} (ha : |(a : ℝ)| ≤ Cscale*x)
    {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ} {K : WExtractedKey}
    {j : Fin 5 → ℕ} {positive : Bool} {t : WExtractedTuple × ℤ}
    (ht : t ∈ wAnalyticDyadicBlock
      (wExtractedKeyFiber (wFloorCutoff M Z) N Q a P R S ξ b K) j positive) :
    |wBlockPhaseA K j positive (M * y)| + |wBlockPhaseB K j positive a| ≤ 112 * (Cscale*Z) := by
  have hNpos : ∀ n ∈ N, 0 < n := fun n hn =>
    Nat.cast_pos.mp (hT.trans_le (hN n hn))
  have htf := (mem_filter.mp ht).1
  obtain ⟨hD, hD', _, _, hk, hn, hr, hs, _⟩ :=
    wExtractedKeyFiber_positive hNpos hQ htf
  have hb := wAnalyticDyadicBlock_bounds hNpos hQ ht
  have hb₀ : (2 : ℝ) ^ j 0 ≤ |(t.2 : ℝ)| := by
    simpa only [wAnalyticCoordinates, Matrix.cons_val_zero, Nat.cast_natAbs, Int.cast_abs]
      using (hb 0).1
  have hb₁ : ((wGCDTuple (wExtractedOriginal t.1)).k₁ : ℝ) ≤ 2 * (2 : ℝ) ^ j 1 :=
    (hb 1).2.le
  have hb₂ : ((wGCDTuple (wExtractedOriginal t.1)).n₁ : ℝ) ≤ 2 * (2 : ℝ) ^ j 2 :=
    (hb 2).2.le
  have hb₃ : (t.1.1.2.1 : ℝ) ≤ 2 * (2 : ℝ) ^ j 3 := (hb 3).2.le
  have hb₄ : (t.1.1.2.2 : ℝ) ≤ 2 * (2 : ℝ) ^ j 4 := (hb 4).2.le
  have href := wAnalytic_reference_budget
    (D := K.D) (D' := K.D') (h := t.2)
    (k := (wGCDTuple (wExtractedOriginal t.1)).k₁)
    (n := (wGCDTuple (wExtractedOriginal t.1)).n₁)
    (r := t.1.1.2.1) (s := t.1.1.2.2)
    (by exact_mod_cast hD) (by exact_mod_cast hD')
    (by exact_mod_cast hk) (by exact_mod_cast hn) (by exact_mod_cast hr) (by exact_mod_cast hs)
    (pow_pos (by norm_num) (j 1)) (pow_pos (by norm_num) (j 2))
    (pow_pos (by norm_num) (j 3)) (pow_pos (by norm_num) (j 4))
    (show (0 : ℝ) ≤ 2 ^ j 0 by positivity) hb₀ hb₁ hb₂ hb₃ hb₄ (M * y) a
  have hp := wExtractedFloorKey_phase_budget_kscale hC hM hT hZ hx hy hN hQ ha htf
  rw [wBlockPhase_abs K j positive hD hD']
  exact href.trans ((mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 16)).trans
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hC) hZ]))

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145ComparisonInternal

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

theorem claim145_natCeil_rpow_le
    {D : ℕ} {s : ℝ} (hD : 2 ≤ D) (hs : 2 ≤ s) :
    ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤ D := by
  have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hs0 : 0 < s := by linarith
  have hexp : 1 / s ≤ (1 : ℝ) := by
    have : 1 ≤ s := by linarith
    simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) this)
  have hrpow : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hDR hexp
  have hrpowD : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) := by
    simpa using hrpow
  exact Nat.ceil_le.mpr hrpowD

set_option maxHeartbeats 1200000 in

theorem suzukiSourceL_mono
    {x y K : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    suzukiSourceL x K ≤ suzukiSourceL y K := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hlogxy : Real.log x ≤ Real.log y :=
    Real.strictMonoOn_log.monotoneOn hx0 hy0 hxy
  have hquotxy : Real.log x / Real.log 2 ≤ Real.log y / Real.log 2 := by
    exact div_le_div_of_nonneg_right hlogxy hlog2.le
  have hquotx : 0 < Real.log x / Real.log 2 :=
    div_pos (Real.log_pos hx) hlog2
  have hquoty : 0 < Real.log y / Real.log 2 := hquotx.trans_le hquotxy
  unfold suzukiSourceL
  gcongr

set_option maxHeartbeats 1200000 in

theorem suzukiSourceL_natCeil_rpow_le
    {D : ℕ} {s K : ℝ} (hD : 2 ≤ D) (hs : 2 ≤ s) :
    suzukiSourceL (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) K ≤
      suzukiSourceL (D : ℝ) K := by
  have hpow : (1 : ℝ) < (D : ℝ) ^ (1 / s) := by
    have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
    exact Real.one_lt_rpow hD1 (one_div_pos.mpr (by linarith))
  have hz1 : (1 : ℝ) < (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℕ) := by
    have hpow' : ((1 : ℕ) : ℝ) < (D : ℝ) ^ (1 / s) := by simpa using hpow
    exact_mod_cast ((Nat.lt_ceil).mpr hpow' : 1 < ⌈(D : ℝ) ^ (1 / s)⌉₊)
  apply suzukiSourceL_mono hz1
  exact_mod_cast claim145_natCeil_rpow_le hD hs

set_option maxHeartbeats 1200000 in

theorem claim14_5Scale_lower_of_proposition131ii
    (S : BoundingSieve) (H : Section13HatLayers)
    {N : ℕ} {D d Δ σ K C M s : ℝ}
    (hD : 1 < D) (hσ : 0 < σ) (hs : 0 < s)
    (hM : M ≤ s)
    (hprop : ∀ (sign : ErrorSign) (t : ℝ), M ≤ t →
      proposition131iiLowerProfile C t ≤ H.T sign t) :
    claim14_5VProduct S D * (Real.exp (Real.sqrt K) / (Real.log D * σ)) *
          ((1 + s ^ d / Real.log D) ^ s * s *
            proposition131iiLowerProfile C s) *
          (Real.log D) ^ (-Δ) ≤
      claim14_5Scale S H N D d Δ σ K s := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hbase : 0 < 1 + s ^ d / Real.log D := by
    have hpow : 0 ≤ s ^ d := Real.rpow_nonneg hs.le _
    have : 0 ≤ s ^ d / Real.log D := div_nonneg hpow hlogD.le
    linarith
  have hV : 0 ≤ claim14_5VProduct S D := by
    unfold claim14_5VProduct
    apply Finset.prod_nonneg
    intro p hp
    have hpS : p ∈ S.prodPrimes.primeFactors := (Finset.mem_filter.mp hp).1
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hpS).2.1
    exact sub_nonneg.mpr (S.nu_lt_one_of_prime p hpprime hpdiv).le
  have hfront : 0 ≤
      claim14_5VProduct S D *
        (Real.exp (Real.sqrt K) / (Real.log D * σ)) := by
    positivity
  have htail : 0 ≤ (Real.log D) ^ (-Δ) := Real.rpow_nonneg hlogD.le _
  have hpowbase : 0 ≤ (1 + s ^ d / Real.log D) ^ s :=
    Real.rpow_nonneg hbase.le _
  have hT := hprop (ErrorSign.ofDepth N) s hM
  unfold claim14_5Scale errorEnvelope
  norm_num [Section13HatLayers.kappaHat, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hT (mul_nonneg hpowbase hs.le)) hfront)
    htail

set_option maxHeartbeats 1200000 in

theorem suzukiLemma14_3_le_claim145Scale_of_scalar_at
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D : ℕ} {d Δ σ K C M C145 s : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 2 ≤ D) (hσ : 0 < σ) (hs : 2 ≤ s) (hM : M ≤ s)
    (hKpos : 0 < K) (hC145 : 0 ≤ C145)
    (hprop : ∀ (sign : ErrorSign) (t : ℝ), M ≤ t →
      proposition131iiLowerProfile C t ≤ H.T sign t)
    (hsourceLarge : Real.exp 1 * suzukiSourceL (D : ℝ) K ≤ s - 2)
    (hscalar :
      Real.exp
          (suzukiSourceL (D : ℝ) K +
            (s - 2) *
              (1 + Real.log (suzukiSourceL (D : ℝ) K) - Real.log (s - 2))) ≤
        C145 *
          (claim14_5VProduct S (D : ℝ) *
            (Real.exp (Real.sqrt K) / (Real.log (D : ℝ) * σ)) *
            ((1 + s ^ d / Real.log (D : ℝ)) ^ s * s *
              proposition131iiLowerProfile C s) *
            (Real.log (D : ℝ)) ^ (-Δ))) :
    suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      C145 * claim14_5Scale S H N (D : ℝ) d Δ σ K s := by
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let LD : ℝ := suzukiSourceL (D : ℝ) K
  let Lz : ℝ := suzukiSourceL (z : ℝ) K
  have hD1 : 1 < D := by omega
  have hLzle : Lz ≤ LD := by
    simpa [z, Lz, LD] using
      suzukiSourceL_natCeil_rpow_le (D := D) (s := s) (K := K) hD hs
  have hLz0 : 0 < Lz := by
    have hz2 : 2 ≤ z := by
      have hp : (1 : ℝ) < (D : ℝ) ^ (1 / s) :=
        Real.one_lt_rpow (by exact_mod_cast hD1)
          (one_div_pos.mpr (by linarith))
      have hz1nat : 1 < z := by
        dsimp [z]
        apply (Nat.lt_ceil).mpr
        simpa using hp
      omega
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogz : Real.log 2 ≤ Real.log (z : ℝ) := by
      exact Real.strictMonoOn_log.monotoneOn (by norm_num)
        (show (0 : ℝ) < (z : ℝ) by positivity) (by exact_mod_cast hz2)
    have hfirst : 0 ≤ Real.log (Real.log (z : ℝ) / Real.log 2) := by
      apply Real.log_nonneg
      exact (le_div_iff₀ hlog2).2 (by simpa using hlogz)
    have hsecond : 0 < Real.log (1 + K / Real.log 2) := by
      apply Real.log_pos
      have : 0 < K / Real.log 2 := div_pos hKpos hlog2
      linarith
    dsimp [Lz, suzukiSourceL]
    linarith
  have hlargeZ : Real.exp 1 * Lz ≤ s - 2 :=
    (mul_le_mul_of_nonneg_left hLzle (Real.exp_pos 1).le).trans hsourceLarge
  have htail := suzukiLemma14_3_natCeil_uniform_explicit
    (S := S) (N := N) (D := D) (z := z) (s := s) (K := K)
    hlocal hD1 hs rfl
  have hlog := floorTail_le_claim145_logExponent hLz0 hlargeZ htail
  have hlogmono :
      Real.exp
          (Lz + (s - 2) * (1 + Real.log Lz - Real.log (s - 2))) ≤
        Real.exp
          (LD + (s - 2) * (1 + Real.log LD - Real.log (s - 2))) := by
    apply Real.exp_le_exp.mpr
    have hLD0 : 0 < LD := hLz0.trans_le hLzle
    have hlogs : Real.log Lz ≤ Real.log LD :=
      Real.strictMonoOn_log.monotoneOn hLz0 hLD0 hLzle
    have hsnonneg : 0 ≤ s - 2 := sub_nonneg.mpr hs
    nlinarith [mul_le_mul_of_nonneg_left hlogs hsnonneg]
  have hlower := claim14_5Scale_lower_of_proposition131ii
    S H (N := N) (D := (D : ℝ)) (d := d) (Δ := Δ) (σ := σ)
      (K := K) (C := C) (M := M) (s := s)
      (by exact_mod_cast hD1) hσ (by linarith) hM hprop
  change suzukiActualT S N D z ≤ _
  exact hlog.trans (hlogmono.trans (hscalar.trans
    (mul_le_mul_of_nonneg_left hlower hC145)))

set_option maxHeartbeats 1200000 in

theorem claim14_5VProduct_lower_of_localProduct
    {S : BoundingSieve} {D K : ℝ} (hD : 2 ≤ D)
    (hlocal : HasDimensionOneLocalProductBound S K) :
    1 ≤ claim14_5VProduct S D *
      ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) := by
  have hraw := hlocal 2 D (by norm_num) hD
  have hsets :
      S.prodPrimes.primeFactors.filter
          (fun p : ℕ => (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < D) =
        S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < D) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, _hp2, hpD⟩
      exact ⟨hp, hpD⟩
    · rintro ⟨hp, hpD⟩
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact ⟨hp, by exact_mod_cast hpprime.two_le, hpD⟩
  have hrewrite : suzukiLocalRatio S 2 D =
      (claim14_5VProduct S D)⁻¹ := by
    unfold suzukiLocalRatio claim14_5VProduct
    rw [hsets, Finset.prod_inv_distrib]
  have hraw' : (claim14_5VProduct S D)⁻¹ ≤
      (Real.log D / Real.log 2) * (1 + K / Real.log 2) := by
    rw [← hrewrite]
    exact hlocal 2 D (by norm_num) hD
  have hVpos : 0 < claim14_5VProduct S D := by
    unfold claim14_5VProduct
    apply Finset.prod_pos
    intro p hp
    have hpS : p ∈ S.prodPrimes.primeFactors := (Finset.mem_filter.mp hp).1
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hpS).2.1
    exact sub_pos.mpr (S.nu_lt_one_of_prime p hpprime hpdiv)
  have hmul := mul_le_mul_of_nonneg_left hraw' hVpos.le
  rw [mul_inv_cancel₀ (ne_of_gt hVpos)] at hmul
  simpa [mul_assoc] using hmul

set_option maxHeartbeats 1200000 in

theorem claim145_caseB_scalar_exponent_comparison
    {x q L s b C Q : ℝ}
    (hx : 0 < x) (hq : 0 < q) (hL : 1 ≤ L) (hs : 4 ≤ s)
    (hQ : 0 < Q) (hqlog : q = Real.log x)
    (habsorb : L + 2 * Real.log s + 3 * q + |Real.log Q| ≤ s)
    (hgap : Real.log L + Real.log (Real.log (3 * s)) + C + 2 + Real.log 2 ≤
      Real.log b) :
    Real.exp
        (L + (s - 2) * (1 + Real.log L - Real.log (s - 2))) ≤
      Q / x ^ 3 *
        Real.exp (s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s) := by
  have _ := hq
  have hs0 : 0 < s := by linarith
  have hsHalf : s / 2 ≤ s - 2 := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hlogHalf : Real.log s - Real.log 2 ≤ Real.log (s - 2) := by
    rw [← Real.log_div (ne_of_gt hs0) (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) hsHalf
  have hleft :
      L + (s - 2) * (1 + Real.log L - Real.log (s - 2)) ≤
        L + s * (1 + Real.log L - Real.log s + Real.log 2) +
          2 * Real.log s := by
    have hmul := mul_le_mul_of_nonneg_left
      (sub_le_sub_left hlogHalf (1 + Real.log L))
      (sub_nonneg.mpr (by linarith : 2 ≤ s))
    nlinarith
  have hmain :
      L + s * (1 + Real.log L - Real.log s + Real.log 2) +
          2 * Real.log s + 3 * q - Real.log Q ≤
        s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s := by
    have hgap' := mul_le_mul_of_nonneg_left hgap (show 0 ≤ s by linarith)
    have hlogQ : -Real.log Q ≤ |Real.log Q| := neg_le_abs _
    nlinarith
  have hexp :
      Real.exp
          (L + (s - 2) * (1 + Real.log L - Real.log (s - 2))) ≤
        Real.exp
          (s * Real.log b - s * Real.log s -
            s * Real.log (Real.log (3 * s)) - C * s - 3 * q + Real.log Q) := by
    apply Real.exp_le_exp.mpr
    linarith
  calc
    _ ≤ Real.exp (s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s - 3 * q + Real.log Q) := hexp
    _ = Q / x ^ 3 *
        Real.exp (s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s) := by
      rw [Real.exp_add, Real.exp_log hQ]
      rw [show s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s - 3 * q =
          -3 * q + (s * Real.log b - s * Real.log s -
            s * Real.log (Real.log (3 * s)) - C * s) by ring]
      rw [Real.exp_add, hqlog]
      rw [show -3 * Real.log x = -Real.log x + (-Real.log x + -Real.log x) by ring,
        Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hx]
      field_simp

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144ExplicitRemaindersSourceOrder

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1600000 in

noncomputable def caseISigmaZeroDirectRemainder
    (S : BoundingSieve) (H : Section13HatLayers)
    (N D : ℕ) (C145 K d Δ : ℝ) : ℝ :=
  C145 * claim14_5Scale S H N (D : ℝ) d Δ
    (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d)

set_option maxHeartbeats 1600000 in

theorem suzukiVProduct_mono_antitone
    (S : BoundingSieve) {x y : ℝ} (hxy : x ≤ y) :
    suzukiVProduct S y ≤ suzukiVProduct S x := by
  classical
  unfold suzukiVProduct
  simp only [Finset.prod_filter]
  apply Finset.prod_le_prod₀
  · intro p hp
    split_ifs
    · have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp).2.1
      exact sub_nonneg.mpr (S.nu_lt_one_of_prime p hpprime hpdiv).le
    · norm_num
  · intro p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp).2.1
    by_cases hpy : (p : ℝ) < y
    · by_cases hpx : (p : ℝ) < x
      · simp [hpy, hpx]
      · simp [hpy, hpx]
        exact (S.nu_pos_of_prime p hpprime hpdiv).le
    · have hnpx : ¬ (p : ℝ) < x := fun hpx => hpy (hpx.trans_le hxy)
      simp [hpy, hnpx]

set_option maxHeartbeats 1600000 in

theorem log_rpow_one_div_sourceSigma
    {D d : ℝ} (hD : 0 < D) :
    Real.log (D ^ (1 / sourceSigma D d)) =
      Real.log D / sourceSigma D d := by
  rw [Real.log_rpow hD]
  ring

set_option maxHeartbeats 1600000 in

theorem caseISigmaZeroDirectRemainder_le_sourceOrder
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D z : ℕ} {C C145 K d Δ : ℝ}
    (hD : 1 < (D : ℝ))
    (hll : 0 < Real.log (Real.log (D : ℝ)))
    (hlllog : Real.log (Real.log (D : ℝ)) ≤ Real.log (D : ℝ))
    (hzD : (z : ℝ) ≤ (D : ℝ))
    (hσ : 0 < sourceSigma (D : ℝ) d)
    (hC : 0 < C) (hC145 : 0 ≤ C145)
    (hE : 0 ≤ errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d)) :
    caseISigmaZeroDirectRemainder S H N D C145 K d Δ ≤
      caseISourceOrderCoefficient (C145 / C) (D : ℝ) d *
        sigma12InheritedBudget S H N D z C K d Δ
          (sourceSigma (D : ℝ) d) := by
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hD
  have hV := suzukiVProduct_mono_antitone S hzD
  have hexp : 0 ≤ Real.exp (Real.sqrt K) := (Real.exp_pos _).le
  have hL : 0 ≤ (Real.log (D : ℝ)) ^ (-Δ) := Real.rpow_nonneg hlog.le _
  have hVz : 0 ≤ suzukiVProduct S (z : ℝ) := (suzukiVProduct_pos S _).le
  unfold caseISigmaZeroDirectRemainder claim14_5Scale
    caseISourceOrderCoefficient sigma12InheritedBudget
  have hfront :
      C145 * suzukiVProduct S (D : ℝ) * Real.exp (Real.sqrt K) *
          errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
          (Real.log (D : ℝ)) ^ (-Δ) ≤
        C145 * suzukiVProduct S (z : ℝ) * Real.exp (Real.sqrt K) *
          errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
          (Real.log (D : ℝ)) ^ (-Δ) := by gcongr
  have hden :
      1 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d) ≤
        1 / (Real.log (Real.log (D : ℝ)) * sourceSigma (D : ℝ) d) := by
    apply one_div_le_one_div_of_le
    · positivity
    · exact mul_le_mul_of_nonneg_right hlllog hσ.le
  calc
    C145 * (suzukiVProduct S (D : ℝ) *
        (Real.exp (Real.sqrt K) /
          (Real.log (D : ℝ) * sourceSigma (D : ℝ) d)) *
        errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
        (Real.log (D : ℝ)) ^ (-Δ)) =
      (C145 * suzukiVProduct S (D : ℝ) * Real.exp (Real.sqrt K) *
        errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
        (Real.log (D : ℝ)) ^ (-Δ)) *
        (1 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d)) := by ring
    _ ≤ (C145 * suzukiVProduct S (z : ℝ) * Real.exp (Real.sqrt K) *
        errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
        (Real.log (D : ℝ)) ^ (-Δ)) *
        (1 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d)) := by
          gcongr
    _ ≤ (C145 * suzukiVProduct S (z : ℝ) * Real.exp (Real.sqrt K) *
        errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
        (Real.log (D : ℝ)) ^ (-Δ)) *
        (1 / (Real.log (Real.log (D : ℝ)) * sourceSigma (D : ℝ) d)) := by
          apply mul_le_mul_of_nonneg_left hden
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC145 hVz) hexp) hE) hL
    _ = (C145 / C /
          (Real.log (Real.log (D : ℝ)) * sourceSigma (D : ℝ) d)) *
        (C * Real.exp (Real.sqrt K) * suzukiVProduct S (z : ℝ) *
          (Real.log (D : ℝ)) ^ (-Δ) *
          errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d)) := by
          field_simp [ne_of_gt hC]

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145SmallDHighCoordinate

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set Filter Topology

open Asymptotics

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

def Claim145SmallDCaseAScalarComparison
    (S : BoundingSieve) (H : Section13HatLayers)
    (d Δ C145 K C1 ΘK : ℝ) : Prop :=
  ∀ (n q p : ℕ) (x : ℝ), 2 ≤ q →
    p = ⌈(q : ℝ) ^ (1 / x)⌉₊ → 2 ≤ x →
    Real.log (q : ℝ) ≤ C1 * K ^ ΘK →
    suzukiSourceL (p : ℝ) K ^ (⌊x - 2⌋₊ + 1) /
          ((⌊x - 2⌋₊ + 1).factorial : ℝ) *
        Real.exp (suzukiSourceL (p : ℝ) K) ≤
      C145 * claim14_5Scale S H n (q : ℝ) d Δ
        (sourceSigma (q : ℝ) d) K x

set_option maxHeartbeats 1200000 in

theorem sourceSigma_pos_of_nat_two_le
    {q : ℕ} {d : ℝ} (hq : 2 ≤ q) :
    0 < sourceSigma (q : ℝ) d := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have harg : 0 < 27 * (q : ℝ) := by positivity
  have hexp : Real.exp 1 < 27 * (q : ℝ) := by
    refine Real.exp_one_lt_d9.trans ?_
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have honeLog : 1 < Real.log (27 * (q : ℝ)) :=
    (Real.lt_log_iff_exp_lt harg).2 hexp
  unfold sourceSigma
  exact mul_pos (Real.rpow_pos_of_pos hlogq _) (Real.log_pos honeLog)

set_option maxHeartbeats 1200000 in

theorem claim145_caseA_highS_log_relation_eventually :
    ∀ᶠ K : ℝ in atTop, 1 < K ∧ ∀ s : ℝ,
      Real.sqrt K / Real.log K ≤ s → Real.log K ≤ 4 * Real.log s := by
  have hlo := Real.isLittleO_log_id_atTop.bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have hcomp : ∀ᶠ K : ℝ in atTop,
      |Real.log (Real.log K)| ≤ (1 / 4 : ℝ) * |Real.log K| :=
    Real.tendsto_log_atTop.eventually hlo
  filter_upwards [eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1, hcomp] with K hK hlogK1 hll
  refine ⟨hK, ?_⟩
  intro s hs
  have hlogK : 0 < Real.log K := Real.log_pos hK
  have hsqrt : 0 < Real.sqrt K := Real.sqrt_pos.2 (by linarith)
  have hs0 : 0 < s := (div_pos hsqrt hlogK).trans_le hs
  have hsqrtle : Real.sqrt K ≤ s * Real.log K :=
    (div_le_iff₀ hlogK).mp hs
  have hlogineq := Real.log_le_log hsqrt hsqrtle
  rw [Real.log_sqrt (by linarith),
    Real.log_mul (ne_of_gt hs0) (ne_of_gt hlogK)] at hlogineq
  rw [abs_of_nonneg (Real.log_nonneg hlogK1),
    abs_of_nonneg hlogK.le] at hll
  nlinarith

set_option maxHeartbeats 1200000 in

theorem claim145_caseA_highS_power_chain
    {D K s C1 Θ : ℝ}
    (hK : 1 < K) (hs : Real.sqrt K / Real.log K ≤ s)
    (hlogs : Real.log K ≤ 4 * Real.log s)
    (hC1 : 0 ≤ C1) (hΘ : 0 ≤ Θ)
    (hsmall : Real.log D ≤ C1 * K ^ Θ) :
    Real.log D ≤ C1 * (16 : ℝ) ^ Θ * s ^ (2 * Θ) * (Real.log s) ^ (2 * Θ) := by
  have hlogK : 0 < Real.log K := Real.log_pos hK
  have hsqrt : 0 < Real.sqrt K := Real.sqrt_pos.2 (by linarith)
  have hs0 : 0 < s := (div_pos hsqrt hlogK).trans_le hs
  have hlogs0 : 0 < Real.log s := by nlinarith [hlogs]
  have hsqrt_le : Real.sqrt K ≤ s * Real.log K := by
    exact (div_le_iff₀ hlogK).mp hs
  have hsqrt_le' : Real.sqrt K ≤ 4 * s * Real.log s := by
    calc
      Real.sqrt K ≤ s * Real.log K := hsqrt_le
      _ ≤ s * (4 * Real.log s) := mul_le_mul_of_nonneg_left hlogs hs0.le
      _ = 4 * s * Real.log s := by ring
  have hKnonneg : 0 ≤ K := by linarith
  have hKbound : K ≤ 16 * s ^ 2 * (Real.log s) ^ 2 := by
    have hrhs0 : 0 ≤ 4 * s * Real.log s := by positivity
    have hsquare : (Real.sqrt K) ^ 2 ≤ (4 * s * Real.log s) ^ 2 :=
      (sq_le_sq₀ hsqrt.le hrhs0).2 hsqrt_le'
    rw [Real.sq_sqrt hKnonneg] at hsquare
    nlinarith
  have hrpow := Real.rpow_le_rpow hKnonneg hKbound hΘ
  have hfactor : (16 * s ^ 2 * (Real.log s) ^ 2) ^ Θ =
      (16 : ℝ) ^ Θ * s ^ (2 * Θ) * (Real.log s) ^ (2 * Θ) := by
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 16 * s ^ 2) (sq_nonneg _),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg s)]
    have hs2 : s ^ (2 : ℕ) = s ^ (2 : ℝ) := by norm_num [Real.rpow_two]
    have hls2 : (Real.log s) ^ (2 : ℕ) = (Real.log s) ^ (2 : ℝ) := by
      norm_num [Real.rpow_two]
    rw [hs2, hls2, ← Real.rpow_mul hs0.le, ← Real.rpow_mul hlogs0.le]
  rw [hfactor] at hrpow
  calc
    Real.log D ≤ C1 * K ^ Θ := hsmall
    _ ≤ C1 * ((16 : ℝ) ^ Θ * s ^ (2 * Θ) * (Real.log s) ^ (2 * Θ)) :=
      mul_le_mul_of_nonneg_left hrpow hC1
    _ = _ := by ring

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145CaseALowS

open scoped Classical BigOperators

open Filter Topology Asymptotics

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

def Claim145CaseALowSBigOScalarTarget (C1 ΘK : ℝ) : Prop :=
  ∃ A K₀ : ℝ, 0 ≤ A ∧ 2 ≤ K₀ ∧
    ∀ (D z : ℕ) (K s : ℝ),
      K₀ ≤ K → 2 ≤ D →
      z = ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      2 ≤ s → s ≤ Real.sqrt K / Real.log K →
      Real.log (D : ℝ) ≤ C1 * K ^ ΘK →
      suzukiSourceL (z : ℝ) K ^ (⌊s - 2⌋₊ + 1) /
            ((⌊s - 2⌋₊ + 1).factorial : ℝ) *
          Real.exp (suzukiSourceL (z : ℝ) K) ≤
        Real.exp
          (-s * Real.log s + s * Real.log (Real.log (3 * K)) +
            A * (Real.log K + s))

set_option maxHeartbeats 1200000 in

private theorem wu343_pow_div_factorial_exp_le
    {L : ℝ} {m : ℕ} (hL : 0 < L) (hm : 0 < m) :
    L ^ m / (m.factorial : ℝ) * Real.exp L ≤
      Real.exp (L + (m : ℝ) * (1 + Real.log L - Real.log (m : ℝ))) := by
  exact pow_div_factorial_mul_exp_le_logExponent hL hm le_rfl

set_option maxHeartbeats 1200000 in

private theorem wu343_lowS_exponent_comparison
    {L m s q r B : ℝ}
    (hL : 1 ≤ L) (hm : 0 < m) (hs : 2 ≤ s)
    (hms : m ≤ s) (hsm : s - 2 < m)
    (hB : 1 ≤ B) (hq : 1 ≤ q) (hr : 0 ≤ r)
    (hLB : L ≤ B * q) (hqr : q ≤ r + 2) :
    L + m * (1 + Real.log L - Real.log m) ≤
      -s * Real.log s + s * Real.log q +
        (B + Real.log B + 10) * (r + s) := by
  have hs0 : 0 < s := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlogB0 : 0 ≤ Real.log B := Real.log_nonneg hB
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hq
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hBlogq : 0 < B * q := mul_pos hB0 hq0
  have hlogL : Real.log L ≤ Real.log B + Real.log q := by
    calc
      Real.log L ≤ Real.log (B * q) := Real.log_le_log (by linarith) hLB
      _ = Real.log B + Real.log q := Real.log_mul (ne_of_gt hB0) (ne_of_gt hq0)
  have hcoef : 0 ≤ 1 + Real.log L := by linarith
  have hpositivePart : m * (1 + Real.log L) ≤
      s * (1 + Real.log B + Real.log q) := by
    calc
      m * (1 + Real.log L) ≤ s * (1 + Real.log L) :=
        mul_le_mul_of_nonneg_right hms hcoef
      _ ≤ s * (1 + Real.log B + Real.log q) := by
        apply mul_le_mul_of_nonneg_left _ hs0.le
        linarith [hlogL]
  have hlogs0 : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have hgap0 : 0 ≤ s - m := sub_nonneg.mpr hms
  have hgap2 : s - m < 2 := by linarith
  have hlogdiff : Real.log s - Real.log m ≤ s / m - 1 := by
    rw [← Real.log_div (ne_of_gt hs0) (ne_of_gt hm)]
    exact Real.log_le_sub_one_of_pos (div_pos hs0 hm)
  have hloggap : m * (Real.log s - Real.log m) ≤ s - m := by
    have := mul_le_mul_of_nonneg_left hlogdiff hm.le
    calc
      m * (Real.log s - Real.log m) ≤ m * (s / m - 1) := this
      _ = s - m := by
        simp only [mul_sub, div_eq_mul_inv, mul_left_comm m s,
          mul_inv_cancel₀ hm.ne', mul_one]
  have hfirstGap : (s - m) * Real.log s ≤ 2 * s := by
    have hlogs : Real.log s ≤ s :=
      (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
    have hgaple : s - m ≤ 2 := le_of_lt hgap2
    calc
      (s - m) * Real.log s ≤ 2 * Real.log s :=
        mul_le_mul_of_nonneg_right hgaple hlogs0
      _ ≤ 2 * s := by linarith
  have hfactorialGap : s * Real.log s - m * Real.log m ≤ 3 * s := by
    have hdecomp : s * Real.log s - m * Real.log m =
        (s - m) * Real.log s + m * (Real.log s - Real.log m) := by ring
    rw [hdecomp]
    linarith
  have hLcoarse : L ≤ B * (r + s) :=
    hLB.trans (mul_le_mul_of_nonneg_left
      (hqr.trans (add_le_add le_rfl hs)) hB0.le)
  have hA : 0 ≤ B + Real.log B + 10 := by linarith
  have habsorb : L + s * (1 + Real.log B) + 3 * s ≤
      (B + Real.log B + 10) * (r + s) := by
    have hrest : s * (1 + Real.log B) + 3 * s ≤
        (Real.log B + 4) * (r + s) := by
      nlinarith
    have hBpart : B * (r + s) ≤ (B + Real.log B + 10) * (r + s) := by
      gcongr; linarith
    nlinarith
  calc
    L + m * (1 + Real.log L - Real.log m) =
        L + m * (1 + Real.log L) - m * Real.log m := by ring
    _ ≤ L + s * (1 + Real.log B + Real.log q) - m * Real.log m := by
      linarith
    _ ≤ -s * Real.log s + s * Real.log q +
        (L + s * (1 + Real.log B) + 3 * s) := by
      linarith
    _ ≤ _ := by linarith

set_option maxHeartbeats 1200000 in

theorem claim145_caseA_lowS_bigOScalarTarget (C1 ΘK : ℝ) :
    Claim145CaseALowSBigOScalarTarget C1 ΘK := by
  let K₀ : ℝ := Real.exp 2
  refine ⟨?_, K₀, ?_, ?_, ?_⟩
  · let C : ℝ := Real.log C1 - Real.log (Real.log 2) +
        Real.log (1 + 1 / Real.log 2)
    let B : ℝ := |ΘK + 1| + |C| + 1
    exact B + Real.log B + 10
  · dsimp only
    have hB : 1 ≤ |ΘK + 1| +
        |Real.log C1 - Real.log (Real.log 2) + Real.log (1 + 1 / Real.log 2)| + 1 := by
      nlinarith [abs_nonneg (ΘK + 1),
        abs_nonneg (Real.log C1 - Real.log (Real.log 2) + Real.log (1 + 1 / Real.log 2))]
    have hlogB := Real.log_nonneg hB
    linarith
  · dsimp [K₀]
    have : (2 : ℝ) ≤ Real.exp 2 := by
      calc
        (2 : ℝ) ≤ 1 + 2 := by norm_num
        _ ≤ Real.exp 2 := by simpa [add_comm] using Real.add_one_le_exp 2
    exact this
  · intro D z K s hK hD hz hs hsLow hsmall
    let C : ℝ := Real.log C1 - Real.log (Real.log 2) +
      Real.log (1 + 1 / Real.log 2)
    let B : ℝ := |ΘK + 1| + |C| + 1
    let L : ℝ := suzukiSourceL (z : ℝ) K
    let m : ℕ := ⌊s - 2⌋₊ + 1
    let q : ℝ := Real.log (3 * K)
    let r : ℝ := Real.log K
    have hKpos : 0 < K := (Real.exp_pos 2).trans_le hK
    have hKone : 1 ≤ K := by
      have : (1 : ℝ) ≤ Real.exp 2 := by
        calc
          (1 : ℝ) ≤ 2 + 1 := by norm_num
          _ ≤ Real.exp 2 := Real.add_one_le_exp 2
      exact this.trans hK
    have hr : 0 ≤ r := by exact Real.log_nonneg hKone
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have hlogD : 0 < Real.log (D : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < D by omega))
    have hC1 : 0 < C1 := by
      have hpowpos : 0 < K ^ ΘK := Real.rpow_pos_of_pos hKpos ΘK
      by_contra hn
      have : C1 ≤ 0 := le_of_not_gt hn
      have : C1 * K ^ ΘK ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this hpowpos.le
      linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hLleD : L ≤ suzukiSourceL (D : ℝ) K := by
      dsimp only [L]
      subst z
      exact suzukiSourceL_natCeil_rpow_le hD hs
    have hfirst : Real.log (Real.log (D : ℝ) / Real.log 2) ≤
        Real.log C1 + ΘK * Real.log K - Real.log (Real.log 2) := by
      have hquotpos : 0 < Real.log (D : ℝ) / Real.log 2 := div_pos hlogD hlog2
      have hboundpos : 0 < C1 * K ^ ΘK := mul_pos hC1 (Real.rpow_pos_of_pos hKpos ΘK)
      calc
        Real.log (Real.log (D : ℝ) / Real.log 2) =
            Real.log (Real.log (D : ℝ)) - Real.log (Real.log 2) := by
          rw [Real.log_div (ne_of_gt hlogD) (ne_of_gt hlog2)]
        _ ≤ Real.log (C1 * K ^ ΘK) - Real.log (Real.log 2) := by
          gcongr
        _ = Real.log C1 + ΘK * Real.log K - Real.log (Real.log 2) := by
          rw [Real.log_mul (ne_of_gt hC1) (ne_of_gt (Real.rpow_pos_of_pos hKpos ΘK)),
            Real.log_rpow hKpos ΘK]
    have hsecondArg : 1 + K / Real.log 2 ≤ K * (1 + 1 / Real.log 2) := by
      rw [mul_add, mul_one, mul_one_div]
      exact add_le_add hKone le_rfl
    have hconstpos : 0 < 1 + 1 / Real.log 2 := by positivity
    have hsecond : Real.log (1 + K / Real.log 2) ≤
        Real.log K + Real.log (1 + 1 / Real.log 2) := by
      calc
        Real.log (1 + K / Real.log 2) ≤ Real.log (K * (1 + 1 / Real.log 2)) :=
          Real.log_le_log (by positivity) hsecondArg
        _ = _ := Real.log_mul (ne_of_gt hKpos) (ne_of_gt hconstpos)
    have hLD : suzukiSourceL (D : ℝ) K ≤ (ΘK + 1) * r + C := by
      dsimp only [suzukiSourceL, r, C]
      linarith
    have hqform : q = Real.log 3 + r := by
      dsimp only [q, r]
      rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hKpos)]
    have hqgeR : r ≤ q := by
      rw [hqform]
      exact le_add_of_nonneg_left (Real.log_nonneg (by norm_num))
    have hq2 : 2 ≤ q := by
      have h3K : Real.exp 2 ≤ 3 * K := hK.trans (by nlinarith [hKpos])
      have := Real.log_le_log (Real.exp_pos 2) h3K
      simpa using this
    have hB : 1 ≤ B := by
      dsimp [B]
      nlinarith [abs_nonneg (ΘK + 1), abs_nonneg C]
    have hLB : L ≤ B * q := by
      have habsTheta : (ΘK + 1) * r ≤ |ΘK + 1| * q := by
        calc
          (ΘK + 1) * r ≤ |ΘK + 1| * r := by
            gcongr
            exact le_abs_self _
          _ ≤ |ΘK + 1| * q := by gcongr
      have habsC : C ≤ |C| * q := by
        calc
          C ≤ |C| := le_abs_self C
          _ ≤ |C| * q := by nlinarith [abs_nonneg C]
      calc
        L ≤ suzukiSourceL (D : ℝ) K := hLleD
        _ ≤ (ΘK + 1) * r + C := hLD
        _ ≤ (|ΘK + 1| + |C|) * q := by
          rw [add_mul]
          linarith
        _ ≤ B * q := by
          dsimp only [B]
          nlinarith
    have hz2 : 2 ≤ z := by
      subst z
      have hp : (1 : ℝ) < (D : ℝ) ^ (1 / s) :=
        Real.one_lt_rpow (by exact_mod_cast (show 1 < D by omega))
          (one_div_pos.mpr (by linarith))
      have : 1 < ⌈(D : ℝ) ^ (1 / s)⌉₊ := (Nat.lt_ceil).mpr (by simpa using hp)
      omega
    have hLone : 1 ≤ L := by
      have hfirstNonneg : 0 ≤ Real.log (Real.log (z : ℝ) / Real.log 2) := by
        apply Real.log_nonneg
        apply (le_div_iff₀ hlog2).2
        have hz2R : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
        simpa only [one_mul] using
          (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hz2R)
      have hExpK : Real.exp 1 < K / Real.log 2 := by
        have he12 : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
        have heK : Real.exp 1 < K := he12.trans_le hK
        have hlog2lt1 : Real.log 2 < 1 := by
          have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
          norm_num at this ⊢
          exact this
        exact (lt_div_iff₀ hlog2).2 (by nlinarith [Real.exp_pos 1])
      have hsecondOne : 1 ≤ Real.log (1 + K / Real.log 2) := by
        have harg : Real.exp 1 ≤ 1 + K / Real.log 2 := by linarith
        have := Real.log_le_log (Real.exp_pos 1) harg
        simpa using this
      dsimp only [L, suzukiSourceL]
      linarith
    have hmpos : 0 < m := by dsimp [m]; omega
    have hmle : (m : ℝ) ≤ s := by
      dsimp only [m]
      have hf := Nat.floor_le (show 0 ≤ s - 2 by linarith)
      push_cast
      linarith
    have hsmlt : s - 2 < (m : ℝ) := by
      dsimp only [m]
      have hf := Nat.lt_floor_add_one (s - 2)
      exact_mod_cast hf
    have hqUpper : q ≤ r + 2 := by
      rw [hqform]
      have hlog3 : Real.log 3 ≤ 2 :=
        (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)).trans (by norm_num)
      linarith
    have henv := wu343_pow_div_factorial_exp_le (L := L) (m := m) (by linarith) hmpos
    have hexponent := wu343_lowS_exponent_comparison hLone
      (by exact_mod_cast hmpos) hs hmle hsmlt hB (by linarith [hq2]) hr hLB hqUpper
    have hexp := Real.exp_le_exp.mpr hexponent
    exact henv.trans (by simpa [L, m, q, r, B, C] using hexp)

set_option maxHeartbeats 1200000 in

theorem claim145_caseA_lowS_lemma14_3_upper
    (S : BoundingSieve) {N D z : ℕ} {K s : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 2 ≤ D) (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) (hs : 2 ≤ s) :
    suzukiActualT S N D z ≤
      suzukiSourceL (z : ℝ) K ^ (⌊s - 2⌋₊ + 1) /
            ((⌊s - 2⌋₊ + 1).factorial : ℝ) *
          Real.exp (suzukiSourceL (z : ℝ) K) := by
  exact suzukiLemma14_3_natCeil_uniform_explicit
    S hlocal (by omega) hs hz

set_option maxHeartbeats 1200000 in

theorem claim145_caseA_lowS_exponent_comparison_eventually
    {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ s : ℝ, 2 ≤ s →
      s ≤ Real.sqrt K / Real.log K →
      Real.exp
          (-s * Real.log s + s * Real.log (Real.log (3 * K)) +
            A * (Real.log K + s)) ≤
        Real.exp
          (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
            Real.sqrt K / 2) := by
  have hll := Real.isLittleO_log_id_atTop.bound
    (show (0 : ℝ) < 1 / 32 by norm_num)
  have hsqrt := (isLittleO_log_rpow_rpow_atTop 1
      (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / (16 * (A + 1)) by positivity)
  filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (16 * A)),
      (Real.tendsto_log_atTop.comp
        (tendsto_id.const_mul_atTop (show (0 : ℝ) < 3 by norm_num))).eventually hll,
      hsqrt] with K hK hlogKlarge hllK hsqrtK
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hlogK1 : 1 ≤ Real.log K := (le_max_left _ _).trans hlogKlarge
  have hlogK : 0 < Real.log K := lt_of_lt_of_le zero_lt_one hlogK1
  have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hsqrtleK : Real.sqrt K ≤ K := by
    nlinarith [Real.sq_sqrt hK0.le]
  have hlog3K : Real.log (3 * K) ≤ 2 * Real.log K := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hK0)]
    have : Real.log 3 ≤ Real.log K :=
      Real.strictMonoOn_log.monotoneOn (by norm_num) hK0 hK
    linarith
  have hlog3Kpos : 0 < Real.log (3 * K) := Real.log_pos (by nlinarith)
  have hloglog3K_nonneg : 0 ≤ Real.log (Real.log (3 * K)) := by
    apply Real.log_nonneg
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hK0)]
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)]
  have hloglog3K : Real.log (Real.log (3 * K)) ≤ Real.log K / 16 := by
    change |Real.log (Real.log (3 * K))| ≤
      (1 / 32 : ℝ) * |Real.log (3 * K)| at hllK
    rw [abs_of_nonneg hloglog3K_nonneg,
      abs_of_nonneg hlog3Kpos.le] at hllK
    nlinarith
  have hAover : A / Real.log K ≤ 1 / 16 := by
    apply (div_le_iff₀ hlogK).2
    have hAlog : 16 * A ≤ Real.log K :=
      (le_max_right 1 (16 * A)).trans hlogKlarge
    nlinarith
  have hAlogSqrt : A * Real.log K ≤ Real.sqrt K / 16 := by
    change |Real.log K ^ (1 : ℝ)| ≤
      1 / (16 * (A + 1)) * |K ^ (1 / 2 : ℝ)| at hsqrtK
    rw [Real.rpow_one, abs_of_nonneg hlogK.le,
      abs_of_nonneg (Real.rpow_nonneg hK0.le _)] at hsqrtK
    have hfrac : A / (A + 1) ≤ 1 := by
      exact (div_le_one (by linarith : 0 < A + 1)).2 (by linarith)
    rw [← Real.sqrt_eq_rpow] at hsqrtK
    have hmul := mul_le_mul_of_nonneg_left hsqrtK hA
    calc
      A * Real.log K ≤ A * (1 / (16 * (A + 1)) * Real.sqrt K) := hmul
      _ = (A / (A + 1)) * (Real.sqrt K / 16) := by field_simp
      _ ≤ 1 * (Real.sqrt K / 16) := by
        exact mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = _ := one_mul _
  refine ⟨by linarith, ?_⟩
  intro s hs hsupper
  have hs0 : 0 < s := by linarith
  have hsleK : s ≤ K := by
    calc
      s ≤ Real.sqrt K / Real.log K := hsupper
      _ ≤ Real.sqrt K := (div_le_self hsqrt0 hlogK1)
      _ ≤ K := hsqrtleK
  have hlog3spos : 0 < Real.log (3 * s) := Real.log_pos (by nlinarith)
  have hlls : Real.log (Real.log (3 * s)) ≤
      Real.log (Real.log (3 * K)) := by
    apply Real.log_le_log hlog3spos
    exact Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 3) hs0)
      (mul_le_mul_of_nonneg_left hsleK (by norm_num : (0 : ℝ) ≤ 3))
  have hslog :
      s * (Real.log (Real.log (3 * K)) + Real.log (Real.log (3 * s))) ≤
        Real.sqrt K / 8 := by
    have hsum : Real.log (Real.log (3 * K)) + Real.log (Real.log (3 * s)) ≤
        Real.log K / 8 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hs0.le
    have hslogK : s * Real.log K ≤ Real.sqrt K :=
      (le_div_iff₀ hlogK).mp hsupper
    nlinarith
  have hAs : A * s ≤ Real.sqrt K / 16 := by
    have hmul := mul_le_mul_of_nonneg_left hsupper hA
    calc
      A * s ≤ A * (Real.sqrt K / Real.log K) := hmul
      _ = (A / Real.log K) * Real.sqrt K := by field_simp
      _ ≤ (1 / 16 : ℝ) * Real.sqrt K := by
        exact mul_le_mul_of_nonneg_right hAover hsqrt0
      _ = Real.sqrt K / 16 := by ring
  apply Real.exp_le_exp.mpr
  nlinarith

set_option maxHeartbeats 1200000 in

theorem claim145_caseA_lowS_146_prefactor_eventually
    {C1 Θ d Δ C : ℝ} (hC1 : 0 ≤ C1) (hΘ : 0 < Θ) (hd : 0 < d)
    (hsource : 2 / d < 1 / Θ)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hC : 0 ≤ C) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ D s : ℝ, 2 ≤ D → 2 ≤ s →
      s ≤ Real.sqrt K / Real.log K →
      Real.log D ≤ C1 * K ^ Θ →
      (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) * sourceSigma D d * Real.exp (C * s) ≤
        Real.exp (Real.sqrt K / 2) := by
  have hΘ0 : 0 ≤ Θ := hΘ.le
  have hΘd : Θ / d < 1 / 2 := by
    have hcross : 2 * Θ < d := by
      have := (div_lt_div_iff₀ hd hΘ).mp hsource
      nlinarith
    exact (div_lt_iff₀ hd).2 (by nlinarith)
  let R : ℝ := Real.log 27 / Real.log 2 + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog27 : 0 < Real.log 27 := Real.log_pos (by norm_num)
  have hR0 : 0 < R := by dsimp [R]; positivity
  let B : ℝ := 4 * Θ + 3
  let Q : ℝ := (4 + 1 / d) * |Real.log C1| + |Real.log R| +
    |Real.log (Real.log 2)|
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    have : 0 ≤ 4 + 1 / d := by positivity
    positivity
  have hsqrt := (isLittleO_log_rpow_rpow_atTop 1
      (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / (16 * (B + 1)) by positivity)
  filter_upwards [eventually_ge_atTop (max 3 (2 / Real.log 2)),
      Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (16 * C)),
      Real.tendsto_sqrt_atTop.eventually_ge_atTop (16 * Q), hsqrt]
      with K hK hlogKlarge hsqrtQ hsqrtK
  have hK0 : 0 < K := by
    exact lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hK)
  have hK3 : 3 ≤ K := (le_max_left _ _).trans hK
  have hK2 : 2 ≤ K := by linarith
  have hlogK1 : 1 ≤ Real.log K := (le_max_left _ _).trans hlogKlarge
  have hlogK : 0 < Real.log K := zero_lt_one.trans_le hlogK1
  have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hBlog : B * Real.log K ≤ Real.sqrt K / 16 := by
    change |Real.log K ^ (1 : ℝ)| ≤
      1 / (16 * (B + 1)) * |K ^ (1 / 2 : ℝ)| at hsqrtK
    rw [Real.rpow_one, abs_of_nonneg hlogK.le,
      abs_of_nonneg (Real.rpow_nonneg hK0.le _), ← Real.sqrt_eq_rpow] at hsqrtK
    have hfrac : B / (B + 1) ≤ 1 :=
      (div_le_one (by linarith : 0 < B + 1)).2 (by linarith)
    calc
      B * Real.log K ≤ B * (1 / (16 * (B + 1)) * Real.sqrt K) :=
        mul_le_mul_of_nonneg_left hsqrtK hB0
      _ = (B / (B + 1)) * (Real.sqrt K / 16) := by field_simp
      _ ≤ 1 * (Real.sqrt K / 16) :=
        mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = _ := one_mul _
  have hQsqrt : Q ≤ Real.sqrt K / 16 := by nlinarith
  have hbaseK : 1 + K / Real.log 2 ≤ K ^ 2 := by
    have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hpart : K / Real.log 2 ≤ 2 * K := by
      apply (div_le_iff₀ hlog2).2
      nlinarith
    nlinarith [sq_nonneg (K - 3)]
  refine ⟨hK2, ?_⟩
  intro D s hD hs hsupper hsmall
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hC1pos : 0 < C1 := by
    by_contra hn
    have : C1 = 0 := le_antisymm (le_of_not_gt hn) hC1
    rw [this, zero_mul] at hsmall
    linarith
  have hKpow : 0 < K ^ Θ := Real.rpow_pos_of_pos hK0 _
  have hloglogD : Real.log (Real.log D) ≤ Real.log C1 + Θ * Real.log K := by
    have hh := Real.log_le_log hlogD hsmall
    rw [Real.log_mul (ne_of_gt hC1pos) (ne_of_gt hKpow),
      Real.log_rpow hK0 Θ] at hh
    exact hh
  have hlogD2 : Real.log 2 ≤ Real.log D :=
    Real.strictMonoOn_log.monotoneOn (by norm_num) hD0 hD
  have hlog27D_eq : Real.log (27 * D) = Real.log 27 + Real.log D := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hD0)]
  have hlog27D_bound : Real.log (27 * D) ≤ R * Real.log D := by
    rw [hlog27D_eq]
    have hc : 0 ≤ Real.log 27 / Real.log 2 := by positivity
    have hh := mul_le_mul_of_nonneg_left hlogD2 hc
    dsimp [R]
    calc
      Real.log 27 + Real.log D =
          (Real.log 27 / Real.log 2) * Real.log 2 + Real.log D := by
            field_simp
      _ ≤ (Real.log 27 / Real.log 2) * Real.log D + Real.log D := by
        simpa [add_comm] using add_le_add_right hh (Real.log D)
      _ = (Real.log 27 / Real.log 2 + 1) * Real.log D := by ring
  have hlog27D_one : 1 < Real.log (27 * D) := by
    rw [Real.lt_log_iff_exp_lt (by positivity : 0 < 27 * D)]
    nlinarith [Real.exp_one_lt_three]
  have hlog27D : 0 < Real.log (27 * D) := zero_lt_one.trans hlog27D_one
  have hloglog27D : Real.log (Real.log (27 * D)) ≤
      Real.log R + Real.log (Real.log D) := by
    have hh := Real.log_le_log hlog27D hlog27D_bound
    rw [Real.log_mul (ne_of_gt hR0) (ne_of_gt hlogD)] at hh
    exact hh
  have hloglog27Dpos : 0 < Real.log (Real.log (27 * D)) :=
    Real.log_pos hlog27D_one
  have htriple : Real.log (Real.log (Real.log (27 * D))) ≤
      Real.log R + Real.log (Real.log D) :=
    (Real.log_le_self hloglog27Dpos.le).trans hloglog27D
  have hlogbase : Real.log (1 + K / Real.log 2) ≤ 2 * Real.log K := by
    have hbpos : 0 < 1 + K / Real.log 2 := by positivity
    have hh := Real.log_le_log hbpos hbaseK
    rw [Real.log_pow] at hh
    simpa using hh
  have hCs : C * s ≤ Real.sqrt K / 16 := by
    have hCover : C / Real.log K ≤ 1 / 16 := by
      apply (div_le_iff₀ hlogK).2
      have : 16 * C ≤ Real.log K := (le_max_right 1 (16 * C)).trans hlogKlarge
      nlinarith
    calc
      C * s ≤ C * (Real.sqrt K / Real.log K) :=
        mul_le_mul_of_nonneg_left hsupper hC
      _ = (C / Real.log K) * Real.sqrt K := by field_simp
      _ ≤ (1 / 16 : ℝ) * Real.sqrt K :=
        mul_le_mul_of_nonneg_right hCover hsqrt0
      _ = Real.sqrt K / 16 := by ring
  have hsigmaPos : 0 < sourceSigma D d := by
    rw [sourceSigma]
    positivity
  have hlogP :
      Real.log ((Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) * sourceSigma D d * Real.exp (C * s)) ≤
        Real.sqrt K / 2 := by
    have hbpos : 0 < 1 + K / Real.log 2 := by positivity
    rw [Real.log_mul (by positivity : (Real.log D / Real.log 2) *
          (1 + K / Real.log 2) * (Real.log D) ^ (1 + Δ) * sourceSigma D d ≠ 0)
        (Real.exp_ne_zero _),
      Real.log_mul (by positivity : (Real.log D / Real.log 2) *
          (1 + K / Real.log 2) * (Real.log D) ^ (1 + Δ) ≠ 0)
        (ne_of_gt hsigmaPos),
      Real.log_mul (by positivity : (Real.log D / Real.log 2) *
          (1 + K / Real.log 2) ≠ 0)
        (by positivity : (Real.log D) ^ (1 + Δ) ≠ 0),
      Real.log_mul (by positivity : Real.log D / Real.log 2 ≠ 0)
        (ne_of_gt hbpos), Real.log_div (ne_of_gt hlogD) (ne_of_gt hlog2),
      Real.log_rpow hlogD (1 + Δ), sourceSigma,
      Real.log_mul (by positivity : (Real.log D) ^ (1 / d) ≠ 0)
        (ne_of_gt hloglog27Dpos), Real.log_rpow hlogD (1 / d), Real.log_exp]
    have hcoef : 0 ≤ 2 + Δ + 1 / d := by positivity
    have hcoefMax : 2 + Δ + 1 / d ≤ 3 + 1 / d := by linarith
    have hmain := mul_le_mul_of_nonneg_left hloglogD hcoef
    have hlogC1 : Real.log C1 ≤ |Real.log C1| := le_abs_self _
    have hlogR : Real.log R ≤ |Real.log R| := le_abs_self _
    have hnegloglog2 : -Real.log (Real.log 2) ≤ |Real.log (Real.log 2)| := neg_le_abs _
    have hC1term : (3 + Δ + 1 / d) * Real.log C1 ≤
        (4 + 1 / d) * |Real.log C1| := by
      have hc0 : 0 ≤ 3 + Δ + 1 / d := by positivity
      have hc4 : 3 + Δ + 1 / d ≤ 4 + 1 / d := by linarith
      calc
        _ ≤ (3 + Δ + 1 / d) * |Real.log C1| :=
          mul_le_mul_of_nonneg_left hlogC1 hc0
        _ ≤ _ := mul_le_mul_of_nonneg_right hc4 (abs_nonneg _)
    have hΘterm : (3 + Δ + 1 / d) * (Θ * Real.log K) ≤
        (4 * Θ + 1 / 2) * Real.log K := by
      have hΔΘ : Δ * Θ ≤ Θ := by
        nlinarith [mul_le_mul_of_nonneg_right hΔ1 hΘ0]
      have hrat := mul_le_mul_of_nonneg_right hΘd.le hlogK.le
      calc
        _ = ((3 + Δ) * Θ + Θ / d) * Real.log K := by ring
        _ ≤ (4 * Θ + 1 / 2) * Real.log K := by nlinarith
    dsimp [B, Q] at hBlog hQsqrt ⊢
    nlinarith
  have hPpos : 0 < (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
      (Real.log D) ^ (1 + Δ) * sourceSigma D d * Real.exp (C * s) := by positivity
  calc
    _ = Real.exp (Real.log ((Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) * sourceSigma D d * Real.exp (C * s))) :=
      (Real.exp_log hPpos).symm
    _ ≤ Real.exp (Real.sqrt K / 2) := Real.exp_le_exp.mpr hlogP

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145CaseAFixedDRange

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set Filter Topology

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

lemma caseA_lowerProfile_eventually_one
    {q : ℕ} {d C : ℝ} (hq : 2 ≤ q) (hd : 2 < d) :
    ∀ᶠ x : ℝ in atTop,
      1 ≤ (1 + x ^ d / Real.log (q : ℝ)) ^ x * x *
        proposition131iiLowerProfile C x := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hd2 : 0 < d - 2 := by linarith
  let A : ℝ := (C + Real.log (Real.log (q : ℝ))) / (d - 2)
  filter_upwards [eventually_ge_atTop (12 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop A] with x hx hlogA
  have hx0 : 0 < x := by linarith
  have hxhalf : 0 < x / 2 := by positivity
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hlog3 : Real.log 3 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    norm_num at h ⊢
    exact h
  have hlogxhalf := Real.log_le_sub_one_of_pos hxhalf
  have hlogx : Real.log x ≤ x / 2 := by
    rw [show x = (x / 2) * 2 by ring, Real.log_mul (ne_of_gt hxhalf) (by norm_num : (2 : ℝ) ≠ 0)]
    linarith
  have hlog3x : Real.log (3 * x) ≤ x := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hx0)]
    linarith
  have hlogxpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog3xpos : 0 < Real.log (3 * x) := Real.log_pos (by nlinarith)
  have hloglog : Real.log (Real.log (3 * x)) ≤ Real.log x :=
    Real.log_le_log hlog3xpos hlog3x
  have hconst : C + Real.log (Real.log (q : ℝ)) ≤
      (d - 2) * Real.log x := by
    have hm := mul_le_mul_of_nonneg_left hlogA hd2.le
    dsimp [A] at hm
    field_simp [ne_of_gt hd2] at hm
    linarith
  have hexponent : 0 ≤
      x * (d * Real.log x - Real.log (Real.log (q : ℝ))) + Real.log x +
        (-x * Real.log x - x * Real.log (Real.log (3 * x)) - C * x) := by
    have hx1 : 1 ≤ x := by linarith
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hloglog hconst) hx0.le]
  have hbase : x ^ d / Real.log (q : ℝ) ≤
      1 + x ^ d / Real.log (q : ℝ) := by linarith
  have hquotpos : 0 < x ^ d / Real.log (q : ℝ) := by positivity
  have hbasepos : 0 < 1 + x ^ d / Real.log (q : ℝ) := by linarith
  have hpow : (x ^ d / Real.log (q : ℝ)) ^ x ≤
      (1 + x ^ d / Real.log (q : ℝ)) ^ x :=
    Real.rpow_le_rpow hquotpos.le hbase hx0.le
  have hform :
      (x ^ d / Real.log (q : ℝ)) ^ x * x *
          proposition131iiLowerProfile C x =
        Real.exp
          (x * (d * Real.log x - Real.log (Real.log (q : ℝ))) + Real.log x +
            (-x * Real.log x - x * Real.log (Real.log (3 * x)) - C * x)) := by
    unfold proposition131iiLowerProfile
    rw [Real.rpow_def_of_pos hquotpos, Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hx0 d))
      (ne_of_gt hlogq), Real.log_rpow hx0 d]
    calc
      Real.exp ((d * Real.log x - Real.log (Real.log (q : ℝ))) * x) * x *
          Real.exp (-x * Real.log x - x * Real.log (Real.log (3 * x)) - C * x) =
        Real.exp ((d * Real.log x - Real.log (Real.log (q : ℝ))) * x) *
          Real.exp (Real.log x) *
            Real.exp (-x * Real.log x - x * Real.log (Real.log (3 * x)) - C * x) := by
              rw [Real.exp_log hx0]
      _ = _ := by
        repeat' rw [← Real.exp_add]
        congr 1; ring
  calc
    1 = Real.exp 0 := Real.exp_zero.symm
    _ ≤ Real.exp _ := Real.exp_le_exp.mpr hexponent
    _ = (x ^ d / Real.log (q : ℝ)) ^ x * x *
        proposition131iiLowerProfile C x := hform.symm
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow hx0.le)
        (Real.exp_pos _).le

set_option maxHeartbeats 1200000 in

lemma section13Hat_uniform_pos_on_compact
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {M : ℝ} (hM : 2 ≤ M) :
    ∃ e : ℝ, 0 < e ∧ ∀ sign x, x ∈ Set.Icc (2 : ℝ) M → e ≤ H.T sign x := by
  have hcont (sign : ErrorSign) :
      ContinuousOn (H.T sign) (Set.Icc (2 : ℝ) M) :=
    (hH.continuous sign).mono fun _ hx =>
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hx.1
  have hne : (Set.Icc (2 : ℝ) M).Nonempty := Set.nonempty_Icc.mpr hM
  obtain ⟨xp, hxp, hp⟩ := isCompact_Icc.exists_isMinOn hne (hcont .plus)
  obtain ⟨xm, hxm, hm⟩ := isCompact_Icc.exists_isMinOn hne (hcont .minus)
  let e := min (H.T .plus xp) (H.T .minus xm)
  have hep : 0 < H.T .plus xp := hH.positive .plus xp (by linarith [hxp.1])
  have hem : 0 < H.T .minus xm := hH.positive .minus xm (by linarith [hxm.1])
  refine ⟨e, lt_min hep hem, ?_⟩
  intro sign x hx
  cases sign with
  | plus => exact (min_le_left _ _).trans (hp hx)
  | minus => exact (min_le_right _ _).trans (hm hx)

set_option maxHeartbeats 1200000 in

private lemma wu341_exists_caseA_errorEnvelope_lower_for_fixed_q
    (H : Section13HatLayers) (hH : Section13HatSourceContract H)
    {q : ℕ} (hq : 2 ≤ q) {d : ℝ} (hd : 2 < d) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ (depth : ℕ) (coord : ℝ),
      2 ≤ coord → e0 ≤ errorEnvelope H depth (q : ℝ) d coord := by
  rcases proposition131iiUniformQuantitativeLower_of_source hH with
    ⟨C, M0, hC, hM0, hprop⟩
  have hgrowth := caseA_lowerProfile_eventually_one (q := q) (C := C) hq hd
  rcases eventually_atTop.1 hgrowth with ⟨R, hR⟩
  let M : ℝ := max M0 (max R 2)
  have hM2 : 2 ≤ M := (le_max_right R 2).trans (le_max_right M0 (max R 2))
  obtain ⟨e, he, heLower⟩ := section13Hat_uniform_pos_on_compact hH.toSection13HatContract hM2
  let e0 : ℝ := min 1 (2 * e)
  have he0 : 0 < e0 := lt_min (by norm_num) (by positivity)
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  refine ⟨e0, he0, ?_⟩
  intro depth coord hcoord
  have hcoord0 : 0 < coord := by linarith
  have hbase : 1 ≤ 1 + coord ^ d / Real.log (q : ℝ) := by
    have : 0 ≤ coord ^ d / Real.log (q : ℝ) := by positivity
    linarith
  have hbasepow : 1 ≤ (1 + coord ^ d / Real.log (q : ℝ)) ^ coord :=
    Real.one_le_rpow hbase hcoord0.le
  by_cases hcoordM : M ≤ coord
  · have hprof : proposition131iiLowerProfile C coord ≤ H.T (ErrorSign.ofDepth depth) coord :=
      hprop _ _ ((le_max_left M0 (max R 2)).trans hcoordM)
    have hone : 1 ≤ (1 + coord ^ d / Real.log (q : ℝ)) ^ coord * coord *
        proposition131iiLowerProfile C coord :=
      hR coord ((le_max_left R 2).trans ((le_max_right M0 (max R 2)).trans hcoordM))
    have hEnvelope : 1 ≤ (1 + coord ^ d / Real.log (q : ℝ)) ^ coord * coord *
        H.T (ErrorSign.ofDepth depth) coord :=
      hone.trans (mul_le_mul_of_nonneg_left hprof
        (mul_nonneg (zero_le_one.trans hbasepow) hcoord0.le))
    unfold errorEnvelope Section13HatLayers.kappaHat
    norm_num [Real.rpow_one]
    exact (min_le_left _ _).trans hEnvelope
  · have hcompact : coord ∈ Set.Icc (2 : ℝ) M := ⟨hcoord, le_of_not_ge hcoordM⟩
    have hT := heLower (ErrorSign.ofDepth depth) coord hcompact
    have hTx : 2 * e ≤ (1 + coord ^ d / Real.log (q : ℝ)) ^ coord * coord *
        H.T (ErrorSign.ofDepth depth) coord := by
      have hpow0 : 0 ≤ (1 + coord ^ d / Real.log (q : ℝ)) ^ coord :=
        zero_le_one.trans hbasepow
      have hmul := mul_le_mul hbasepow hT he.le hpow0
      calc
        2 * e ≤ coord * e := mul_le_mul_of_nonneg_right hcoord he.le
        _ ≤ coord * ((1 + coord ^ d / Real.log (q : ℝ)) ^ coord *
            H.T (ErrorSign.ofDepth depth) coord) :=
          mul_le_mul_of_nonneg_left (by simpa using hmul) hcoord0.le
        _ = _ := by ring
    unfold errorEnvelope Section13HatLayers.kappaHat
    norm_num [Real.rpow_one]
    exact (min_le_right _ _).trans hTx

set_option maxHeartbeats 1200000 in

lemma exists_caseA_scalar_constant_for_fixed_q_uniform_in_S
    (H : Section13HatLayers) (hH : Section13HatSourceContract H)
    {q : ℕ} (hq : 2 ≤ q) {d Δ K : ℝ} (hd : 2 < d) (hK : 0 < K) :
    ∃ A : ℝ, 0 < A ∧ ∀ (S : BoundingSieve),
      HasDimensionOneLocalProductBound S K →
      ∀ (n p : ℕ) (x : ℝ),
      p = ⌈(q : ℝ) ^ (1 / x)⌉₊ → 2 ≤ x →
      suzukiSourceL (p : ℝ) K ^ (⌊x - 2⌋₊ + 1) /
            ((⌊x - 2⌋₊ + 1).factorial : ℝ) *
          Real.exp (suzukiSourceL (p : ℝ) K) ≤
        A * claim14_5Scale S H n (q : ℝ) d Δ
          (sourceSigma (q : ℝ) d) K x := by
  obtain ⟨e0, he0, hEnvelopeLower⟩ :=
    wu341_exists_caseA_errorEnvelope_lower_for_fixed_q H hH hq hd
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hsigma : 0 < sourceSigma (q : ℝ) d := sourceSigma_pos_of_nat_two_le hq
  let Rq : ℝ := (Real.log (q : ℝ) / Real.log 2) * (1 + K / Real.log 2)
  have hRq : 0 < Rq := by dsimp [Rq]; positivity
  let B0 : ℝ := (1 / Rq) *
      (Real.exp (Real.sqrt K) / (Real.log (q : ℝ) * sourceSigma (q : ℝ) d)) *
      e0 * (Real.log (q : ℝ)) ^ (-Δ)
  have hB0 : 0 < B0 := by dsimp [B0]; positivity
  let Lq : ℝ := suzukiSourceL (q : ℝ) K
  let A : ℝ := Real.exp (2 * Lq) / B0
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro S hlocal n p x hp hx
  have hx0 : 0 < x := by linarith
  have hpq : p ≤ q := by rw [hp]; exact claim145_natCeil_rpow_le hq hx
  have hp2 : 2 ≤ p := by
    rw [hp]
    have hpow : (1 : ℝ) < (q : ℝ) ^ (1 / x) :=
      Real.one_lt_rpow hq1 (one_div_pos.mpr hx0)
    have : 1 < ⌈(q : ℝ) ^ (1 / x)⌉₊ := (Nat.lt_ceil).mpr (by simpa using hpow)
    omega
  let Lp : ℝ := suzukiSourceL (p : ℝ) K
  have hLp : 0 < Lp := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogp : Real.log 2 ≤ Real.log (p : ℝ) :=
      Real.strictMonoOn_log.monotoneOn (by norm_num)
        (show (0 : ℝ) < (p : ℝ) by exact_mod_cast (show 0 < p by omega))
        (by exact_mod_cast hp2)
    have hfirst : 0 ≤ Real.log (Real.log (p : ℝ) / Real.log 2) :=
      Real.log_nonneg ((le_div_iff₀ hlog2).2 (by simpa using hlogp))
    have hsecond : 0 < Real.log (1 + K / Real.log 2) := by
      apply Real.log_pos
      have : 0 < K / Real.log 2 := div_pos hK hlog2
      linarith
    dsimp [Lp, suzukiSourceL]
    linarith
  have hLpq : Lp ≤ Lq := by
    dsimp [Lp, Lq]
    exact suzukiSourceL_mono (by exact_mod_cast (show 1 < p by omega))
      (by exact_mod_cast hpq)
  have hleft :
      Lp ^ (⌊x - 2⌋₊ + 1) / (((⌊x - 2⌋₊ + 1).factorial : ℕ) : ℝ) *
          Real.exp Lp ≤ Real.exp (2 * Lq) := by
    have hterm := Real.pow_div_factorial_le_exp Lp hLp.le (⌊x - 2⌋₊ + 1)
    calc
      _ ≤ Real.exp Lp * Real.exp Lp :=
        mul_le_mul_of_nonneg_right hterm (Real.exp_pos Lp).le
      _ = Real.exp (2 * Lp) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (2 * Lq) := Real.exp_le_exp.mpr (by linarith)
  have hEnvelope : e0 ≤ errorEnvelope H n (q : ℝ) d x :=
    hEnvelopeLower n x hx
  have hVlower : 1 / Rq ≤ claim14_5VProduct S (q : ℝ) := by
    apply (div_le_iff₀ hRq).2
    simpa [Rq, mul_comm, mul_left_comm, mul_assoc] using
      (claim14_5VProduct_lower_of_localProduct
        (S := S) (D := (q : ℝ)) (K := K) (by exact_mod_cast hq) hlocal)
  have hscale : B0 ≤ claim14_5Scale S H n (q : ℝ) d Δ
      (sourceSigma (q : ℝ) d) K x := by
    unfold claim14_5Scale
    dsimp [B0]
    have hrest : 0 ≤ Real.exp (Real.sqrt K) /
        (Real.log (q : ℝ) * sourceSigma (q : ℝ) d) := by positivity
    have htail : 0 ≤ (Real.log (q : ℝ)) ^ (-Δ) := Real.rpow_nonneg hlogq.le _
    have hV0 : 0 ≤ claim14_5VProduct S (q : ℝ) :=
      (show 0 ≤ 1 / Rq by positivity).trans hVlower
    calc
      (1 / Rq) * (Real.exp (Real.sqrt K) /
          (Real.log (q : ℝ) * sourceSigma (q : ℝ) d)) * e0 *
          (Real.log (q : ℝ)) ^ (-Δ) ≤
        claim14_5VProduct S (q : ℝ) *
          (Real.exp (Real.sqrt K) /
            (Real.log (q : ℝ) * sourceSigma (q : ℝ) d)) * e0 *
          (Real.log (q : ℝ)) ^ (-Δ) := by gcongr
      _ ≤ claim14_5VProduct S (q : ℝ) *
          (Real.exp (Real.sqrt K) /
            (Real.log (q : ℝ) * sourceSigma (q : ℝ) d)) *
          errorEnvelope H n (q : ℝ) d x *
          (Real.log (q : ℝ)) ^ (-Δ) := by gcongr
  calc
    _ ≤ Real.exp (2 * Lq) := by simpa [Lp] using hleft
    _ = A * B0 := by dsimp [A]; field_simp [ne_of_gt hB0]
    _ ≤ A * claim14_5Scale S H n (q : ℝ) d Δ
        (sourceSigma (q : ℝ) d) K x := mul_le_mul_of_nonneg_left hscale hA.le

set_option maxHeartbeats 1200000 in

theorem exists_claim145SmallDCaseAScalarComparison_of_fixedDmin_uniform_in_S
    (H : Section13HatLayers) (hH : Section13HatSourceContract H)
    (Dmin : ℕ) {d Δ K C1 ΘK : ℝ} (hd : 2 < d) (hK : 0 < K)
    (hCaseA_lt : ∀ q : ℕ, 2 ≤ q →
      Real.log (q : ℝ) ≤ C1 * K ^ ΘK → q < Dmin) :
    ∃ C145 : ℝ, 0 < C145 ∧ ∀ S : BoundingSieve,
      HasDimensionOneLocalProductBound S K →
      Claim145SmallDCaseAScalarComparison S H d Δ C145 K C1 ΘK := by
  classical
  let Aq : ℕ → ℝ := fun q => if hq : 2 ≤ q then
    Classical.choose
      (exists_caseA_scalar_constant_for_fixed_q_uniform_in_S H hH hq (Δ := Δ) hd hK)
    else 0
  have hAq_pos : ∀ q : ℕ, 2 ≤ q → 0 < Aq q := by
    intro q hq
    dsimp only [Aq]
    rw [dite_eq_left hq]
    exact (Classical.choose_spec
      (exists_caseA_scalar_constant_for_fixed_q_uniform_in_S H hH hq
        (Δ := Δ) hd hK)).1
  have hAq_bound : ∀ q : ℕ, 2 ≤ q → ∀ S : BoundingSieve,
      HasDimensionOneLocalProductBound S K → ∀ (n p : ℕ) (x : ℝ),
      p = ⌈(q : ℝ) ^ (1 / x)⌉₊ → 2 ≤ x →
      suzukiSourceL (p : ℝ) K ^ (⌊x - 2⌋₊ + 1) /
            ((⌊x - 2⌋₊ + 1).factorial : ℝ) *
          Real.exp (suzukiSourceL (p : ℝ) K) ≤
        Aq q * claim14_5Scale S H n (q : ℝ) d Δ
          (sourceSigma (q : ℝ) d) K x := by
    intro q hq
    dsimp only [Aq]
    rw [dite_eq_left hq]
    exact (Classical.choose_spec
      (exists_caseA_scalar_constant_for_fixed_q_uniform_in_S H hH hq
        (Δ := Δ) hd hK)).2
  let C145 : ℝ := 1 + ∑ q ∈ Finset.Ico 2 Dmin, Aq q
  have hsum0 : 0 ≤ ∑ q ∈ Finset.Ico 2 Dmin, Aq q := by
    apply Finset.sum_nonneg
    intro q hq
    exact (hAq_pos q (Finset.mem_Ico.mp hq).1).le
  have hC145 : 0 < C145 := by dsimp [C145]; linarith
  refine ⟨C145, hC145, ?_⟩
  intro S hlocal n q p x hq hp hx hsmall
  have hqD : q < Dmin := hCaseA_lt q hq hsmall
  have hterm : Aq q ≤ ∑ a ∈ Finset.Ico 2 Dmin, Aq a := by
    apply Finset.single_le_sum
    · intro a ha
      exact (hAq_pos a (Finset.mem_Ico.mp ha).1).le
    · simp [hq, hqD]
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hscale0 : 0 ≤ claim14_5Scale S H n (q : ℝ) d Δ
      (sourceSigma (q : ℝ) d) K x := by
    have hx0 : 0 < x := by linarith
    have hsigma : 0 < sourceSigma (q : ℝ) d := sourceSigma_pos_of_nat_two_le hq
    have hE : 0 ≤ errorEnvelope H n (q : ℝ) d x :=
      errorEnvelope_nonneg H n hq1 hx0.le
        (hH.toSection13HatContract.positive _ x hx0).le
    unfold claim14_5Scale
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (suzukiVProduct_pos S (q : ℝ)).le
          (div_nonneg (Real.exp_pos _).le (mul_pos hlogq hsigma).le)) hE)
      (Real.rpow_nonneg hlogq.le _)
  exact (hAq_bound q hq S hlocal n p x hp hx).trans
    (mul_le_mul_of_nonneg_right (by dsimp [C145]; linarith) hscale0)

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145SourceBranchInterface

open scoped Classical BigOperators

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

def ActualClaim145BoundAt
    (S : BoundingSieve) (H : Section13HatLayers)
    (N D : ℕ) (d Δ K s C145 : ℝ) : Prop :=
  suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
    C145 * claim14_5Scale S H N (D : ℝ) d Δ
      (sourceSigma (D : ℝ) d) K s

set_option maxHeartbeats 1200000 in

theorem claim14_5Scale_nonneg_on_source_domain
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D : ℕ} {d Δ K s : ℝ}
    (hH : Section13HatSourceContract H) (hD : 2 ≤ D) (hs : 2 ≤ s) :
    0 ≤ claim14_5Scale S H N (D : ℝ) d Δ
      (sourceSigma (D : ℝ) d) K s := by
  have hD1 : (1 : ℝ) < (D : ℝ) := by
    exact_mod_cast (show 1 < D by omega)
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos hD1
  have hσ : 0 < sourceSigma (D : ℝ) d := sourceSigma_pos_of_nat_two_le hD
  have hs0 : 0 < s := by linarith
  have hV : 0 ≤ claim14_5VProduct S (D : ℝ) := by
    simpa only [claim14_5VProduct, suzukiVProduct] using
      (suzukiVProduct_pos S (D : ℝ)).le
  have hE : 0 ≤ errorEnvelope H N (D : ℝ) d s :=
    errorEnvelope_nonneg H N hD1 hs0.le
      (hH.toSection13HatContract.positive _ s hs0).le
  unfold claim14_5Scale
  positivity

set_option maxHeartbeats 1200000 in

theorem ActualClaim145BoundAt.mono_constant
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D : ℕ} {d Δ K s C C' : ℝ}
    (hH : Section13HatSourceContract H) (hD : 2 ≤ D) (hs : 2 ≤ s)
    (hCC' : C ≤ C')
    (h : ActualClaim145BoundAt S H N D d Δ K s C) :
    ActualClaim145BoundAt S H N D d Δ K s C' := by
  exact h.trans (mul_le_mul_of_nonneg_right hCC'
    (claim14_5Scale_nonneg_on_source_domain S H hH hD hs))

set_option maxHeartbeats 1200000 in

def Claim145CaseABoundedKClosed
    (S : BoundingSieve) (H : Section13HatLayers)
    (d Δ C1 Θ K0 CA : ℝ) : Prop :=
  ∀ (K : ℝ) (N D : ℕ) (s : ℝ),
    2 ≤ K → K ≤ K0 → HasDimensionOneLocalProductBound S K →
    2 ≤ D → 2 ≤ s → Real.log (D : ℝ) ≤ C1 * K ^ Θ →
    ActualClaim145BoundAt S H N D d Δ K s CA

set_option maxHeartbeats 1200000 in

def Claim145CaseALargeKLowSClosed
    (S : BoundingSieve) (H : Section13HatLayers)
    (d Δ C1 Θ K0 CA : ℝ) : Prop :=
  ∀ (K : ℝ) (N D : ℕ) (s : ℝ),
    K0 ≤ K → HasDimensionOneLocalProductBound S K →
    2 ≤ D → 2 ≤ s → s ≤ Real.sqrt K / Real.log K →
    Real.log (D : ℝ) ≤ C1 * K ^ Θ →
    ActualClaim145BoundAt S H N D d Δ K s CA

set_option maxHeartbeats 1200000 in

def Claim145CaseALargeKHighSClosed
    (S : BoundingSieve) (H : Section13HatLayers)
    (d Δ C1 Θ K0 CA : ℝ) : Prop :=
  ∀ (K : ℝ) (N D : ℕ) (s : ℝ),
    K0 ≤ K → HasDimensionOneLocalProductBound S K →
    2 ≤ D → 2 ≤ s → Real.sqrt K / Real.log K ≤ s →
    Real.log (D : ℝ) ≤ C1 * K ^ Θ →
    ActualClaim145BoundAt S H N D d Δ K s CA

set_option maxHeartbeats 1200000 in

theorem claim145_caseA_closed_of_boundedK_lowS_highS
    (S : BoundingSieve) (H : Section13HatLayers)
    {d Δ C1 Θ K0 CA : ℝ}
    (hbounded : Claim145CaseABoundedKClosed S H d Δ C1 Θ K0 CA)
    (hlow : Claim145CaseALargeKLowSClosed S H d Δ C1 Θ K0 CA)
    (hhigh : Claim145CaseALargeKHighSClosed S H d Δ C1 Θ K0 CA) :
    ∀ (K : ℝ) (N D : ℕ) (s : ℝ),
      2 ≤ K → HasDimensionOneLocalProductBound S K →
      2 ≤ D → 2 ≤ s → Real.log (D : ℝ) ≤ C1 * K ^ Θ →
      ActualClaim145BoundAt S H N D d Δ K s CA := by
  intro K N D s hK hlocal hD hs hsmall
  by_cases hKK0 : K ≤ K0
  · exact hbounded K N D s hK hKK0 hlocal hD hs hsmall
  · have hK0K : K0 ≤ K := (lt_of_not_ge hKK0).le
    rcases le_total s (Real.sqrt K / Real.log K) with hlowS | hhighS
    · exact hlow K N D s hK0K hlocal hD hs hlowS hsmall
    · exact hhigh K N D s hK0K hlocal hD hs hhighS hsmall

set_option maxHeartbeats 1200000 in

def Claim145CaseBClosed
    (S : BoundingSieve) (H : Section13HatLayers)
    (d Δ Θ C1min CB : ℝ) : Prop :=
  ∀ (C1 K : ℝ) (N D : ℕ) (s : ℝ),
    C1min ≤ C1 → 2 ≤ K → HasDimensionOneLocalProductBound S K →
    2 ≤ D → 2 ≤ s → C1 * K ^ Θ < Real.log (D : ℝ) →
    sourceSigma (D : ℝ) d ≤ s →
    ActualClaim145BoundAt S H N D d Δ K s CB

set_option maxHeartbeats 1200000 in

theorem claim145_actual_of_source_disjunction
    (S : BoundingSieve) (H : Section13HatLayers)
    {d Δ C1 Θ C1min CA CB K s : ℝ} {N D : ℕ}
    (hH : Section13HatSourceContract H)
    (hC1 : C1min ≤ C1) (hK : 2 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 2 ≤ D) (hs : 2 ≤ s)
    (hA : ∀ (K : ℝ) (N D : ℕ) (s : ℝ),
      2 ≤ K → HasDimensionOneLocalProductBound S K →
      2 ≤ D → 2 ≤ s → Real.log (D : ℝ) ≤ C1 * K ^ Θ →
      ActualClaim145BoundAt S H N D d Δ K s CA)
    (hB : Claim145CaseBClosed S H d Δ Θ C1min CB)
    (hregime : Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨
      sourceSigma (D : ℝ) d ≤ s) :
    ActualClaim145BoundAt S H N D d Δ K s (max CA CB) := by
  rcases hregime with hsmall | hlargeS
  · exact (hA K N D s hK hlocal hD hs hsmall).mono_constant
      S H hH hD hs (le_max_left _ _)
  · by_cases hsmall : Real.log (D : ℝ) ≤ C1 * K ^ Θ
    · exact (hA K N D s hK hlocal hD hs hsmall).mono_constant
        S H hH hD hs (le_max_left _ _)
    · have hlargeD : C1 * K ^ Θ < Real.log (D : ℝ) := lt_of_not_ge hsmall
      exact (hB C1 K N D s hC1 hK hlocal hD hs hlargeD hlargeS).mono_constant
        S H hH hD hs (le_max_right _ _)

set_option maxHeartbeats 1200000 in

theorem claim145_actual_of_closed_source_branches
    (S : BoundingSieve) (H : Section13HatLayers)
    {d Δ C1 Θ K0 C1min CA CB K s : ℝ} {N D : ℕ}
    (hH : Section13HatSourceContract H)
    (hC1 : C1min ≤ C1) (hK : 2 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 2 ≤ D) (hs : 2 ≤ s)
    (hbounded : Claim145CaseABoundedKClosed S H d Δ C1 Θ K0 CA)
    (hlow : Claim145CaseALargeKLowSClosed S H d Δ C1 Θ K0 CA)
    (hhigh : Claim145CaseALargeKHighSClosed S H d Δ C1 Θ K0 CA)
    (hB : Claim145CaseBClosed S H d Δ Θ C1min CB)
    (hregime : Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨
      sourceSigma (D : ℝ) d ≤ s) :
    ActualClaim145BoundAt S H N D d Δ K s (max CA CB) := by
  apply claim145_actual_of_source_disjunction S H hH hC1 hK hlocal hD hs
    (claim145_caseA_closed_of_boundedK_lowS_highS S H hbounded hlow hhigh)
    hB hregime

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145CaseABoundedK

open scoped Classical BigOperators

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

lemma hasDimensionOneLocalProductBound_mono_K
    {S : BoundingSieve} {K K' : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K) (hKK' : K ≤ K') :
    HasDimensionOneLocalProductBound S K' := by
  intro w z hw hwz
  have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogz : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  have hratio : 0 ≤ Real.log z / Real.log w := div_nonneg hlogz hlogw.le
  have hinside : 1 + K / Real.log w ≤ 1 + K' / Real.log w := by
    exact add_le_add_right (div_le_div_of_nonneg_right hKK' hlogw.le) 1
  exact (hlocal w z hw hwz).trans
    (mul_le_mul_of_nonneg_left hinside hratio)

set_option maxHeartbeats 1200000 in

lemma claim14_5Scale_upperK_le
    (S : BoundingSieve) (H : Section13HatLayers) (N : ℕ)
    {D d Δ σ K Kmax s : ℝ}
    (hD : 1 < D) (hσ : 0 < σ) (hs : 0 < s)
    (hT : 0 ≤ H.T (ErrorSign.ofDepth N) s) :
    claim14_5Scale S H N D d Δ σ Kmax s ≤
      Real.exp (Real.sqrt Kmax) * claim14_5Scale S H N D d Δ σ K s := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hV : 0 ≤ claim14_5VProduct S D := by
    unfold claim14_5VProduct
    apply Finset.prod_nonneg
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    exact sub_nonneg.mpr (S.nu_lt_one_of_prime p
      (Nat.prime_of_mem_primeFactors hpS) (Nat.mem_primeFactors.mp hpS).2.1).le
  have hE : 0 ≤ errorEnvelope H N D d s :=
    errorEnvelope_nonneg H N hD hs.le hT
  have hpow : 0 ≤ (Real.log D) ^ (-Δ) := Real.rpow_nonneg hlogD.le _
  have hexpK : 1 ≤ Real.exp (Real.sqrt K) := by
    simp
  unfold claim14_5Scale
  have hcommon : 0 ≤ claim14_5VProduct S D /
      (Real.log D * σ) * errorEnvelope H N D d s *
        (Real.log D) ^ (-Δ) := by positivity
  have he : Real.exp (Real.sqrt Kmax) ≤
      Real.exp (Real.sqrt Kmax) * Real.exp (Real.sqrt K) := by
    nlinarith [Real.exp_pos (Real.sqrt Kmax)]
  calc
    claim14_5VProduct S D *
          (Real.exp (Real.sqrt Kmax) / (Real.log D * σ)) *
          errorEnvelope H N D d s * (Real.log D) ^ (-Δ) =
        Real.exp (Real.sqrt Kmax) *
          (claim14_5VProduct S D / (Real.log D * σ) *
            errorEnvelope H N D d s * (Real.log D) ^ (-Δ)) := by ring
    _ ≤ (Real.exp (Real.sqrt Kmax) * Real.exp (Real.sqrt K)) *
          (claim14_5VProduct S D / (Real.log D * σ) *
            errorEnvelope H N D d s * (Real.log D) ^ (-Δ)) :=
      mul_le_mul_of_nonneg_right he hcommon
    _ = Real.exp (Real.sqrt Kmax) *
        (claim14_5VProduct S D *
          (Real.exp (Real.sqrt K) / (Real.log D * σ)) *
          errorEnvelope H N D d s * (Real.log D) ^ (-Δ)) := by ring

set_option maxHeartbeats 1200000 in

theorem exists_claim14_5Bound_caseA_boundedK_uniform_in_S
    (H : Section13HatLayers)
    (hH : Section13HatSourceContract H)
    {d Δ C1 Θ Kmax : ℝ}
    (hd : 2 < d) (hC1 : 0 ≤ C1) (hΘ : 0 ≤ Θ) (hKmax : 1 ≤ Kmax) :
    ∃ C145 : ℝ, 0 < C145 ∧
      ∀ (S : BoundingSieve) (N D z : ℕ) (K s : ℝ),
        1 ≤ K → K ≤ Kmax → HasDimensionOneLocalProductBound S K →
        2 ≤ D → z = ⌈(D : ℝ) ^ (1 / s)⌉₊ → 2 ≤ s →
        Real.log (D : ℝ) ≤ C1 * K ^ Θ →
        Claim14_5Bound
          (fun m D' z' => suzukiActualT S m ⌈D'⌉₊ ⌈z'⌉₊)
          S H N (D : ℝ) (z : ℝ) d Δ
            (sourceSigma (D : ℝ) d) K s C145 := by
  let A : ℝ := C1 * Kmax ^ Θ
  let Dmin : ℕ := ⌈Real.exp A⌉₊ + 1
  have hKmax0 : 0 < Kmax := lt_of_lt_of_le zero_lt_one hKmax
  have hrange : ∀ q : ℕ, 2 ≤ q →
      Real.log (q : ℝ) ≤ C1 * Kmax ^ Θ → q < Dmin := by
    intro q hq hlog
    have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
    have hqexp : (q : ℝ) ≤ Real.exp A := by
      rw [← Real.exp_log hq0]
      exact Real.exp_le_exp.mpr (by simpa [A] using hlog)
    have hqceil : q ≤ ⌈Real.exp A⌉₊ := by
      exact_mod_cast hqexp.trans (Nat.le_ceil (Real.exp A))
    simpa [Dmin] using Nat.lt_succ_iff.mpr hqceil
  obtain ⟨C0, hC0, hscalar⟩ :=
    exists_claim145SmallDCaseAScalarComparison_of_fixedDmin_uniform_in_S
      H hH Dmin hd hKmax0 hrange
  let C145 : ℝ := C0 * Real.exp (Real.sqrt Kmax)
  have hC145 : 0 < C145 := by dsimp [C145]; positivity
  refine ⟨C145, hC145, ?_⟩
  intro S N D z K s hK hKK hlocal hD hz hs hsmall
  have hlocal' := hasDimensionOneLocalProductBound_mono_K hlocal hKK
  have hpow : K ^ Θ ≤ Kmax ^ Θ :=
    Real.rpow_le_rpow (by linarith) hKK hΘ
  have hsmall' : Real.log (D : ℝ) ≤ C1 * Kmax ^ Θ :=
    hsmall.trans (mul_le_mul_of_nonneg_left hpow hC1)
  have htail := suzukiLemma14_3_natCeil_uniform_explicit
    (S := S) (N := N) (D := D) (z := z) (s := s) (K := Kmax)
    hlocal' (by omega) hs hz
  have hscalar' := hscalar S hlocal' N D z s hD hz hs hsmall'
  have hupper : suzukiActualT S N D z ≤
      C0 * claim14_5Scale S H N (D : ℝ) d Δ
        (sourceSigma (D : ℝ) d) Kmax s := htail.trans hscalar'
  have hscale := claim14_5Scale_upperK_le S H N
    (D := (D : ℝ)) (d := d) (Δ := Δ)
    (σ := sourceSigma (D : ℝ) d) (K := K) (Kmax := Kmax) (s := s)
    (by exact_mod_cast (show 1 < D by omega))
    (sourceSigma_pos_of_nat_two_le hD) (by linarith)
    (hH.toSection13HatContract.positive _ s (by linarith)).le
  have hfinal : suzukiActualT S N D z ≤
      C145 * claim14_5Scale S H N (D : ℝ) d Δ
        (sourceSigma (D : ℝ) d) K s := hupper.trans (by
    dsimp [C145]
    nlinarith [mul_le_mul_of_nonneg_left hscale hC0.le])
  simpa [Claim14_5Bound] using hfinal

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144FiniteInductionBoundary

open scoped Classical BigOperators Interval

open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

open SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

theorem lemma14_4_base_one_natCeil
    {S : BoundingSieve} {D z : ℕ} {s K : ℝ}
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hD : 1 < (D : ℝ))
    (hdom : s ∈ suzukiParityDomainOne 2 1)
    (hs3 : s ≤ 3)
    (hroot2 : 2 ≤ (D : ℝ) ^ (1 / s))
    (hK : 0 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiSourceV S 1 D z ≤ suzukiVProduct S (z : ℝ) *
        (finiteSourceLayer 1 2 1 s + 9 * K / (s * Real.log (D : ℝ))) := by
  have hs : 0 < s := by
    simp [suzukiParityDomainOne, KappaOneModel.parityDomain] at hdom
    linarith
  exact suzukiSourceV_one_le_V_natCeil_mul_fOne_add_localError
    hz hD hs hs3 hroot2 hK hlocal

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIFinalBoundary

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

def Lemma144CaseIISameCAt
    (S : BoundingSieve) (H : Section13HatLayers)
    (N D : ℕ) (d Δ C K s : ℝ) : Prop :=
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 2 = N % 2),
      suzukiSourceV S n D z) ≤
    suzukiVProduct S (z : ℝ) *
      (finiteSourceLayer 1 2 N s +
        C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
          (Real.log (D : ℝ)) ^ (-Δ))

end MathlibNt.SieveTheory

end
