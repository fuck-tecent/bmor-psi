import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Main
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Lem41
import Conjectures.Goldbach.KcShiftLem114FewCharacterFrequency
import Conjectures.Goldbach.KcShiftLem115LargeSieveCharacterPairs
import Conjectures.Goldbach.KcShiftCor127BilinearPrefixSupremum.Defs

/-!
# Major-arc bound for Corollary 12.7 (`KcShiftCor127.prop33_127`)

Zero-`|N|`-loss major-arc bound for `0 < |N| ≤ x^(3/5)`, arbitrary `δ ∈ (0, 1/2]`,
`ε₁ ∈ (0, δ]`, `M₂ ≥ max (x^δ) (|N| * x^ε₁)`, and optional roughness `ζβ ∈ {0, ζ}` on `β`.
-/

noncomputable section

open Finset MeasureTheory

namespace KcShiftCor127

open KcShiftTII KcShiftTII.HB KcShiftReg

section MajorHelpers

open Classical

private abbrev DChar (Q : ℕ) := DirichletCharacter ℂ Q

/-! ## Section 1: Splitting `q = qN * qC` and zero-`|N|`-loss character expansion -/

private def qPartN (N : ℤ) (q : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors.filter (fun p => p ∣ N.natAbs), p ^ (q.factorization p)

private def qPartC (N : ℤ) (q : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors.filter (fun p => ¬ (p ∣ N.natAbs)), p ^ (q.factorization p)

private lemma qPartN_mul_qPartC (N : ℤ) {q : ℕ} (hq : 0 < q) :
    qPartN N q * qPartC N q = q := by
  unfold qPartN qPartC
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hq.ne').symm

private lemma qPartN_pos (N : ℤ) {q : ℕ} (hq : 0 < q) : 0 < qPartN N q := by
  have h := qPartN_mul_qPartC N hq
  exact Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at h; omega

private lemma qPartC_pos (N : ℤ) {q : ℕ} (hq : 0 < q) : 0 < qPartC N q := by
  have h := qPartN_mul_qPartC N hq
  exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h; omega

private lemma qPartN_le (N : ℤ) {q : ℕ} (hq : 0 < q) : qPartN N q ≤ q := by
  have h := qPartN_mul_qPartC N hq
  calc qPartN N q ≤ qPartN N q * qPartC N q := Nat.le_mul_of_pos_right _ (qPartC_pos N hq)
    _ = q := h

private lemma prime_dvd_qPartN {N : ℤ} {q p : ℕ} (hp : p.Prime) (hd : p ∣ qPartN N q) :
    p ∣ N.natAbs := by
  unfold qPartN at hd
  obtain ⟨r, hr, hpr⟩ := hp.prime.exists_mem_finset_dvd hd
  rw [Finset.mem_filter] at hr
  have hpeq : p = r := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hr.1)).mp
    (hp.prime.dvd_of_dvd_pow hpr)
  exact hpeq ▸ hr.2

private lemma prime_dvd_qPartC {N : ℤ} {q p : ℕ} (hp : p.Prime) (hd : p ∣ qPartC N q) :
    ¬ (p ∣ N.natAbs) := by
  unfold qPartC at hd
  obtain ⟨r, hr, hpr⟩ := hp.prime.exists_mem_finset_dvd hd
  rw [Finset.mem_filter] at hr
  have hpeq : p = r := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hr.1)).mp
    (hp.prime.dvd_of_dvd_pow hpr)
  exact hpeq ▸ hr.2

private lemma coprime_Q1_qPartC (N : ℤ) (q : ℕ) :
    Nat.Coprime (N.natAbs * qPartN N q) (qPartC N q) := by
  apply Nat.coprime_of_dvd; intro p hp h1 h2
  have hnot := prime_dvd_qPartC hp h2
  rcases hp.dvd_mul.mp h1 with hN | hqN
  · exact hnot hN
  · exact hnot (prime_dvd_qPartN hp hqN)

private lemma coprime_Q1_of_coprime_N {N : ℤ} {q n : ℕ} (hn : Nat.Coprime n N.natAbs) :
    Nat.Coprime n (N.natAbs * qPartN N q) := by
  apply Nat.coprime_of_dvd; intro p hp hpn hpQ
  have hpN : p ∣ N.natAbs := (hp.dvd_mul.mp hpQ).elim id (prime_dvd_qPartN hp)
  exact hp.not_dvd_one (hn.gcd_eq_one ▸ Nat.dvd_gcd hpn hpN)

private def mulCharProd {Q₁ Q₂ : ℕ} [NeZero Q₁] [NeZero Q₂]
    (χ : DChar Q₁) (ω : DChar Q₂) : DChar (Q₁ * Q₂) where
  toFun x := χ (ZMod.castHom (dvd_mul_right Q₁ Q₂) (ZMod Q₁) x) *
    ω (ZMod.castHom (dvd_mul_left Q₂ Q₁) (ZMod Q₂) x)
  map_one' := by simp
  map_mul' x y := by simp only [map_mul]; ring
  map_nonunit' x hx := by
    have : NeZero (Q₁ * Q₂) := ⟨Nat.mul_ne_zero (NeZero.ne Q₁) (NeZero.ne Q₂)⟩
    have hnotcop : ¬ Nat.Coprime x.val (Q₁ * Q₂) := fun h => by
      have hu : IsUnit ((x.val : ℕ) : ZMod (Q₁ * Q₂)) := (ZMod.isUnit_iff_coprime x.val _).mpr h
      rw [ZMod.natCast_zmod_val] at hu; exact hx hu
    have hor : ¬ Nat.Coprime x.val Q₁ ∨ ¬ Nat.Coprime x.val Q₂ := by
      by_contra h; push Not at h; exact hnotcop (h.1.mul_right h.2)
    rcases hor with h1 | h2
    · have hnu : ¬ IsUnit (ZMod.castHom (dvd_mul_right Q₁ Q₂) (ZMod Q₁) x) := fun hu => by
        have hc : ZMod.castHom (dvd_mul_right Q₁ Q₂) (ZMod Q₁) x = (x.val : ZMod Q₁) := by
          rw [← map_natCast (ZMod.castHom (dvd_mul_right Q₁ Q₂) (ZMod Q₁)), ZMod.natCast_zmod_val]
        rw [hc] at hu; exact h1 ((ZMod.isUnit_iff_coprime x.val Q₁).mp hu)
      rw [MulChar.map_nonunit χ hnu, zero_mul]
    · have hnu : ¬ IsUnit (ZMod.castHom (dvd_mul_left Q₂ Q₁) (ZMod Q₂) x) := fun hu => by
        have hc : ZMod.castHom (dvd_mul_left Q₂ Q₁) (ZMod Q₂) x = (x.val : ZMod Q₂) := by
          rw [← map_natCast (ZMod.castHom (dvd_mul_left Q₂ Q₁) (ZMod Q₂)), ZMod.natCast_zmod_val]
        rw [hc] at hu; exact h2 ((ZMod.isUnit_iff_coprime x.val Q₂).mp hu)
      rw [MulChar.map_nonunit ω hnu, mul_zero]

private lemma mulCharProd_natCast {Q₁ Q₂ : ℕ} [NeZero Q₁] [NeZero Q₂]
    (χ : DChar Q₁) (ω : DChar Q₂) (m : ℕ) :
    mulCharProd χ ω (m : ZMod (Q₁ * Q₂)) = χ (m : ZMod Q₁) * ω (m : ZMod Q₂) := by
  simp [mulCharProd]

private def addCoeff (qC : ℕ) [NeZero qC] (c : ℤ) (n : ℕ) (ω : DChar qC) : ℂ :=
  ((qC.totient : ℂ)⁻¹) * ∑ u : (ZMod qC)ˣ, ω ((u : ZMod qC)⁻¹) *
    ee ((c : ℝ) * ((((u : ZMod qC) * (n : ZMod qC)).val : ℕ) : ℝ) / (qC : ℝ))

private lemma norm_addCoeff_le (qC : ℕ) [NeZero qC] (c : ℤ) (n : ℕ) (ω : DChar qC) :
    ‖addCoeff qC c n ω‖ ≤ 1 := by
  have hφ : (0 : ℝ) < (qC.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos qC))
  unfold addCoeff; rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ u : (ZMod qC)ˣ, ω ((u : ZMod qC)⁻¹) *
      ee ((c : ℝ) * ((((u : ZMod qC) * (n : ZMod qC)).val : ℕ) : ℝ) / (qC : ℝ))‖ ≤
      (qC.totient : ℝ) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (1 : ℝ)) fun u _ => ?_).trans_eq ?_)
    · rw [norm_mul, norm_ee, mul_one]; exact DirichletCharacter.norm_le_one ω _
    · rw [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (inv_mul_cancel₀ hφ.ne')

private lemma ee_mul_expand (qC : ℕ) [NeZero qC] (c : ℤ) {u : ℕ} (hu : Nat.Coprime u qC) (n : ℕ) :
    ee ((c : ℝ) * ((u * n : ℕ) : ℝ) / (qC : ℝ)) =
      ∑ ω : DChar qC, ω (u : ZMod qC) * addCoeff qC c n ω := by
  have hqCpos : 0 < qC := NeZero.pos qC
  have hqCR : (qC : ℝ) ≠ 0 := by exact_mod_cast hqCpos.ne'
  have hφC : (qC.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hqCpos).ne'
  have huU : IsUnit (u : ZMod qC) := (ZMod.isUnit_iff_coprime u qC).mpr hu
  have hrhs : (∑ ω : DChar qC, ω (u : ZMod qC) * addCoeff qC c n ω) =
      ((qC.totient : ℂ)⁻¹) * ∑ v : (ZMod qC)ˣ,
        ee ((c : ℝ) * ((((v : ZMod qC) * (n : ZMod qC)).val : ℕ) : ℝ) / (qC : ℝ)) *
          (∑ ω : DChar qC, ω ((v : ZMod qC)⁻¹) * ω (u : ZMod qC)) := by
    unfold addCoeff; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine sum_congr rfl fun v _ => sum_congr rfl fun ω _ => by ring
  rw [hrhs]
  simp_rw [fun v : (ZMod qC)ˣ => DirichletCharacter.sum_char_inv_mul_char_eq (n := qC) ℂ v.isUnit (u : ZMod qC)]
  rw [Finset.sum_eq_single huU.unit]
  · simp only [IsUnit.unit_spec, ↓reduceIte]
    rw [show (qC.totient : ℂ)⁻¹ * (ee ((c : ℝ) * ((((u : ZMod qC) * (n : ZMod qC)).val : ℕ) : ℝ) / (qC : ℝ)) *
        (qC.totient : ℂ)) = ee ((c : ℝ) * ((((u : ZMod qC) * (n : ZMod qC)).val : ℕ) : ℝ) / (qC : ℝ)) by
      field_simp [hφC]]
    have hmod : ((u * n : ℕ) : ℤ) ≡ ((((u : ZMod qC) * (n : ZMod qC)).val : ℕ) : ℤ) [ZMOD (qC : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simp
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmod.symm
    have heq : (c : ℝ) * ((u * n : ℕ) : ℝ) / (qC : ℝ) =
        (c : ℝ) * ((((u : ZMod qC) * (n : ZMod qC)).val : ℕ) : ℝ) / (qC : ℝ) + ((c * m : ℤ) : ℝ) := by
      have hmR : ((u * n : ℕ) : ℝ) = ((((u : ZMod qC) * (n : ZMod qC)).val : ℕ) : ℝ) + (qC : ℝ) * (m : ℝ) := by
        have : ((u * n : ℕ) : ℝ) - ((((u : ZMod qC) * (n : ZMod qC)).val : ℕ) : ℝ) = (qC : ℝ) * (m : ℝ) := by
          exact_mod_cast hm
        linarith
      rw [hmR]; push_cast; field_simp
    rw [heq, ee_add, ee_int, mul_one]
  · intro v _ hv
    have hne : (v : ZMod qC) ≠ (u : ZMod qC) := fun h => hv (Units.ext (h.trans huU.unit_spec.symm))
    simp [hne]
  · intro h; exact absurd (mem_univ _) h

private lemma star_ee (r : ℝ) : star (ee r) = ee (-r) := by
  unfold ee; rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring

private def cMod (N : ℤ) (q Q : ℕ) (r : (ZMod q)ˣ) (h : ZMod q) : ZMod Q :=
  1 + (N : ZMod Q) * (h.val : ZMod Q) * (((r⁻¹ : (ZMod q)ˣ) : ZMod q).val : ZMod Q)

private def liftChar {q Q : ℕ} (hqQ : q ∣ Q) (ω : DChar q) : DChar Q :=
  DirichletCharacter.changeLevel hqQ ω

private abbrev chi2 {qN Q₁ : ℕ} (hqQ : qN ∣ Q₁) (ω : DChar qN) (χ : DChar Q₁) : DChar Q₁ :=
  χ⁻¹ * liftChar hqQ ω

private lemma liftChar_apply_nat {q Q : ℕ} (hqQ : q ∣ Q) (ω : DChar q)
    {v : ℕ} (hv : IsUnit (v : ZMod Q)) : liftChar hqQ ω (v : ZMod Q) = ω (v : ZMod q) := by
  unfold liftChar; rw [DirichletCharacter.changeLevel_def]
  obtain ⟨u, hu⟩ := hv; rw [← hu, MulChar.ofUnitHom_coe]
  simp only [MonoidHom.comp_apply, MulChar.coe_toUnitHom]
  have hmap : ((ZMod.unitsMap hqQ u : (ZMod q)ˣ) : ZMod q) = (v : ZMod q) := by
    change ZMod.castHom hqQ (ZMod q) (u : ZMod Q) = (v : ZMod q); rw [hu, map_natCast]
  rw [hmap]

private lemma mul_cMod_eq_add {N : ℤ} {q Q : ℕ} [NeZero q] (hQ : Q = N.natAbs * q)
    (r : (ZMod q)ˣ) (h : ZMod q) {v : ℕ} (hvr : (v : ZMod q) = (r : ZMod q)) :
    (v : ZMod Q) * cMod N q Q r h = (v : ZMod Q) + (N : ZMod Q) * (h.val : ZMod Q) := by
  set k : ℕ := (((r⁻¹ : (ZMod q)ˣ) : ZMod q).val) with hk_def
  have hvk : ((v * k : ℕ) : ZMod q) = (1 : ZMod q) := by
    rw [Nat.cast_mul, hvr, ZMod.natCast_zmod_val]; exact_mod_cast Units.mul_inv r
  have hq_dvd : (q : ℤ) ∣ ((v * k : ℕ) : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [← Nat.cast_mul, hvk, sub_self]
  have hQ_dvd : (Q : ℤ) ∣ N * (((v * k : ℕ) : ℤ) - 1) := by
    rw [hQ, Nat.cast_mul]; exact mul_dvd_mul (Int.natAbs_dvd.mpr dvd_rfl) hq_dvd
  have hzero : (N : ZMod Q) * ((v : ZMod Q) * (k : ZMod Q) - 1) = 0 := by
    have h0 : ((N * (((v * k : ℕ) : ℤ) - 1) : ℤ) : ZMod Q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mpr hQ_dvd
    simpa [Int.cast_mul, Int.cast_sub, Int.cast_one, Nat.cast_mul] using h0
  unfold cMod; rw [← hk_def]; linear_combination (h.val : ZMod Q) * hzero

private lemma Phi_eq_unit_sum {N : ℤ} (hN : N ≠ 0) {q Q : ℕ} (hq : 0 < q) [NeZero q] [NeZero Q]
    (hQ : Q = N.natAbs * q) (hqQ : q ∣ Q) (j : ℤ) {u v : ℕ}
    (hu : IsUnit (u : ZMod Q)) (hv : IsUnit (v : ZMod Q)) :
    Phi N q j ((u : ℤ) - (v : ℤ)) =
      ((q.totient : ℂ) * (Q.totient : ℂ))⁻¹ *
        ∑ r : (ZMod q)ˣ, ∑ h : ZMod q,
          if IsUnit (cMod N q Q r h) then
            ee ((j : ℝ) * (h.val : ℝ) / (q : ℝ)) *
              ∑ ω : DChar q, ω ((r : ZMod q)⁻¹) *
                ∑ χ : DChar Q, χ ((cMod N q Q r h)⁻¹) *
                  χ (u : ZMod Q) * chi2 hqQ ω χ (v : ZMod Q)
          else 0 := by
  have hφq_ne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hφQ_ne : (Q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))).ne'
  have hinner : ∀ (r : (ZMod q)ˣ) (h : ZMod q),
      (if IsUnit (cMod N q Q r h) then
        ee ((j : ℝ) * (h.val : ℝ) / (q : ℝ)) *
          ∑ ω : DChar q, ω ((r : ZMod q)⁻¹) *
            ∑ χ : DChar Q, χ ((cMod N q Q r h)⁻¹) * χ (u : ZMod Q) * chi2 hqQ ω χ (v : ZMod Q)
       else 0) =
      ((q.totient : ℂ) * (Q.totient : ℂ)) *
        if (r : ZMod q) = (v : ZMod q) ∧ IsUnit (cMod N q Q r h) ∧
            (v : ZMod Q) * cMod N q Q r h = (u : ZMod Q)
        then ee ((j : ℝ) * (h.val : ℝ) / (q : ℝ)) else 0 := by
    intro r h
    by_cases huc : IsUnit (cMod N q Q r h)
    · simp only [huc, ite_true]
      have hχsum : ∀ ω : DChar q,
          (∑ χ : DChar Q, χ ((cMod N q Q r h)⁻¹) * χ (u : ZMod Q) * chi2 hqQ ω χ (v : ZMod Q)) =
            ω (v : ZMod q) *
              if (v : ZMod Q) * cMod N q Q r h = (u : ZMod Q) then (Q.totient : ℂ) else 0 := by
        intro ω
        have hstep : ∀ χ : DChar Q,
            χ ((cMod N q Q r h)⁻¹) * χ (u : ZMod Q) * chi2 hqQ ω χ (v : ZMod Q) =
              ω (v : ZMod q) * (χ ((cMod N q Q r h)⁻¹) *
                χ (Ring.inverse (v : ZMod Q) * (u : ZMod Q))) := by
          intro χ
          have hci : χ (u : ZMod Q) * χ⁻¹ (v : ZMod Q) = χ (Ring.inverse (v : ZMod Q) * (u : ZMod Q)) := by
            rw [MulChar.inv_apply, mul_comm, ← map_mul]
          rw [MulChar.mul_apply, liftChar_apply_nat hqQ ω hv]
          linear_combination ω (v : ZMod q) * χ ((cMod N q Q r h)⁻¹) * hci
        simp_rw [hstep, ← Finset.mul_sum]
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ huc]
        congr 1; refine if_congr ?_ rfl rfl
        obtain ⟨vu, hvu⟩ := hv; rw [← hvu, Ring.inverse_unit]
        constructor
        · intro heq; rw [heq, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
        · intro heq
          have h2 := congrArg (fun z : ZMod Q => ((vu⁻¹ : (ZMod Q)ˣ) : ZMod Q) * z) heq
          simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using h2
      simp_rw [hχsum]
      have hωsum : (∑ ω : DChar q, ω ((r : ZMod q)⁻¹) *
            (ω (v : ZMod q) *
              if (v : ZMod Q) * cMod N q Q r h = (u : ZMod Q) then (Q.totient : ℂ) else 0)) =
          (if (r : ZMod q) = (v : ZMod q) then (q.totient : ℂ) else 0) *
            (if (v : ZMod Q) * cMod N q Q r h = (u : ZMod Q) then (Q.totient : ℂ) else 0) := by
        simp_rw [← mul_assoc, ← Finset.sum_mul]
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ r.isUnit]
      rw [hωsum]
      by_cases h1 : (r : ZMod q) = (v : ZMod q)
      · by_cases h2 : (v : ZMod Q) * cMod N q Q r h = (u : ZMod Q)
        · simp only [h1, h2, and_self, ite_true]; ring
        · simp only [h1, h2, and_false, ite_false, mul_zero]
      · simp only [h1, false_and, ite_false, zero_mul, mul_zero]
    · simp only [huc, false_and, and_false, ite_false, mul_zero]
  simp_rw [hinner, ← Finset.mul_sum]
  rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hφq_ne hφQ_ne), one_mul]
  have hvq : IsUnit (v : ZMod q) := by
    simpa [map_natCast] using hv.map (ZMod.castHom hqQ (ZMod q)).toMonoidHom
  set r₀ : (ZMod q)ˣ := hvq.unit
  have hr₀_eq : (r₀ : ZMod q) = (v : ZMod q) := hvq.unit_spec
  rw [Finset.sum_eq_single r₀]
  · simp only [hr₀_eq, true_and]
    have hsimp : ∀ h : ZMod q,
        (IsUnit (cMod N q Q r₀ h) ∧ (v : ZMod Q) * cMod N q Q r₀ h = (u : ZMod Q)) ↔
          (v : ZMod Q) + (N : ZMod Q) * (h.val : ZMod Q) = (u : ZMod Q) := by
      intro h; rw [mul_cMod_eq_add hQ r₀ h hr₀_eq.symm]
      refine ⟨And.right, fun heq => ⟨?_, heq⟩⟩
      exact isUnit_of_mul_isUnit_right (((mul_cMod_eq_add hQ r₀ h hr₀_eq.symm).trans heq).symm ▸ hu)
    simp_rw [hsimp]; unfold Phi
    by_cases hdiv : N ∣ (u : ℤ) - (v : ℤ)
    · simp only [hdiv, ite_true]
      set k : ℤ := ((u : ℤ) - (v : ℤ)) / N
      have huvk : (u : ℤ) - (v : ℤ) = N * k := (Int.mul_ediv_cancel' hdiv).symm
      set h₀ : ZMod q := (k : ZMod q)
      have huniq : ∀ h : ZMod q,
          ((v : ZMod Q) + (N : ZMod Q) * (h.val : ZMod Q) = (u : ZMod Q)) ↔ h = h₀ := by
        intro h
        have hiff1 : (v : ZMod Q) + (N : ZMod Q) * (h.val : ZMod Q) = (u : ZMod Q) ↔
            (((u : ℤ) - (v : ℤ) - N * (h.val : ℤ) : ℤ) : ZMod Q) = 0 := by
          push_cast; exact ⟨fun heq => by linear_combination -heq, fun heq => by linear_combination -heq⟩
        rw [hiff1, ZMod.intCast_zmod_eq_zero_iff_dvd, huvk, ← mul_sub]
        have hiff2 : (Q : ℤ) ∣ N * (k - (h.val : ℤ)) ↔ (q : ℤ) ∣ k - (h.val : ℤ) := by
          rw [hQ, Nat.cast_mul]
          refine ⟨?_, fun hqd => mul_dvd_mul (Int.natAbs_dvd.mpr dvd_rfl) hqd⟩
          rintro ⟨w, hw⟩
          have h1 : N * (k - (h.val : ℤ)) = (N.natAbs : ℤ) * ((q : ℤ) * w) := by linear_combination hw
          rw [Int.natCast_natAbs] at h1
          rcases abs_choice N with hA | hA
          · exact ⟨w, mul_left_cancel₀ hN (by rw [h1, hA])⟩
          · exact ⟨-w, mul_left_cancel₀ hN (by rw [h1, hA]; ring)⟩
        rw [hiff2, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [ZMod.natCast_zmod_val h, sub_eq_zero, eq_comm]
      simp_rw [huniq]; rw [Finset.sum_ite_eq' Finset.univ h₀]; simp only [Finset.mem_univ, ite_true]
      obtain ⟨w, hw⟩ : (q : ℤ) ∣ k - (h₀.val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val h₀, sub_self]
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hsplit : (j : ℝ) * (k : ℝ) / (q : ℝ) =
          (j : ℝ) * (h₀.val : ℝ) / (q : ℝ) + ((j * w : ℤ) : ℝ) := by
        have hkR : (k : ℝ) = (h₀.val : ℝ) + (q : ℝ) * (w : ℝ) := by
          have hcast := congrArg (Int.cast (R := ℝ)) hw; push_cast at hcast; linarith
        rw [hkR]; push_cast; field_simp
      rw [hsplit, ee_add, ee_int, mul_one]
    · simp only [hdiv, ite_false]; symm
      refine Finset.sum_eq_zero fun h _ => ?_
      simp only [ite_eq_right_iff]; intro heq; exfalso; apply hdiv
      have hQd : (Q : ℤ) ∣ (u : ℤ) - (v : ℤ) - N * (h.val : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mp (by push_cast; linear_combination -heq)
      have hNQ : N ∣ (Q : ℤ) := by
        rw [hQ, Nat.cast_mul]; exact dvd_mul_of_dvd_left (Int.dvd_natAbs.mpr dvd_rfl) _
      simpa using dvd_add (hNQ.trans hQd) (dvd_mul_right N (h.val : ℤ))
  · intro r _ hr
    refine Finset.sum_eq_zero fun h _ => ?_
    simp only [ite_eq_right_iff]; intro hc; exact absurd (Units.ext (hc.1.trans hr₀_eq.symm)) hr
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma Phi_split_factor {N : ℤ} (hN : N ≠ 0) {q : ℕ} (hq : 0 < q) (j : ℤ) :
    ∃ j₁ c₂ : ℤ, ∀ u₁ u₂ n s : ℕ,
      Phi N q j (((u₁ * n : ℕ) : ℤ) - ((u₂ * s : ℕ) : ℤ)) =
        Phi N (qPartN N q) j₁ (((u₁ * n : ℕ) : ℤ) - ((u₂ * s : ℕ) : ℤ)) *
          ee ((c₂ : ℝ) * ((u₁ * n : ℕ) : ℝ) / (qPartC N q : ℝ)) *
          star (ee ((c₂ : ℝ) * ((u₂ * s : ℕ) : ℝ) / (qPartC N q : ℝ))) := by
  have hqN : 0 < qPartN N q := qPartN_pos N hq
  have hqC : 0 < qPartC N q := qPartC_pos N hq
  have hcopNC : Nat.Coprime (qPartN N q) (qPartC N q) :=
    (coprime_Q1_qPartC N q).coprime_dvd_left (dvd_mul_left _ _)
  have hbez : (qPartN N q : ℤ) * Nat.gcdA (qPartN N q) (qPartC N q) +
      (qPartC N q : ℤ) * Nat.gcdB (qPartN N q) (qPartC N q) = 1 := by
    have := Nat.gcd_eq_gcd_ab (qPartN N q) (qPartC N q)
    rw [hcopNC.gcd_eq_one, Nat.cast_one] at this; linarith
  let j₁ : ℤ := j * Nat.gcdB (qPartN N q) (qPartC N q)
  let j₂ : ℤ := j * Nat.gcdA (qPartN N q) (qPartC N q)
  have hcopN : IsCoprime N (qPartC N q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    change Nat.gcd N.natAbs (qPartC N q) = 1
    exact ((coprime_Q1_qPartC N q).coprime_dvd_left (dvd_mul_right _ _)).gcd_eq_one
  obtain ⟨Ninv, kC, hNinv⟩ := hcopN
  let c₂ : ℤ := j₂ * Ninv
  refine ⟨j₁, c₂, fun u₁ u₂ n s => ?_⟩
  set t : ℤ := ((u₁ * n : ℕ) : ℤ) - ((u₂ * s : ℕ) : ℤ)
  unfold Phi
  by_cases ht : N ∣ t
  · simp only [ht, ↓reduceIte]
    obtain ⟨w, hw⟩ := ht
    have hdiv : t / N = w := by rw [hw, Int.mul_ediv_cancel_left _ hN]
    rw [hdiv, star_ee, ← ee_add, ← ee_add]
    have hqR : (q : ℝ) = (qPartN N q : ℝ) * (qPartC N q : ℝ) := by
      exact_mod_cast (qPartN_mul_qPartC N hq).symm
    have hqNR : (qPartN N q : ℝ) ≠ 0 := by exact_mod_cast hqN.ne'
    have hqCR : (qPartC N q : ℝ) ≠ 0 := by exact_mod_cast hqC.ne'
    have hbezR : (qPartN N q : ℝ) * (Nat.gcdA (qPartN N q) (qPartC N q) : ℝ) +
        (qPartC N q : ℝ) * (Nat.gcdB (qPartN N q) (qPartC N q) : ℝ) = 1 := by exact_mod_cast hbez
    have hNinvR : (Ninv : ℝ) * (N : ℝ) + (kC : ℝ) * (qPartC N q : ℝ) = 1 := by exact_mod_cast hNinv
    have htR : ((u₁ * n : ℕ) : ℝ) - ((u₂ * s : ℕ) : ℝ) = (N : ℝ) * (w : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hw; simpa [t] using this
    have hdiff : (j : ℝ) * (w : ℝ) / (q : ℝ) =
        (j₁ : ℝ) * (w : ℝ) / (qPartN N q : ℝ) +
          ((c₂ : ℝ) * ((u₁ * n : ℕ) : ℝ) / (qPartC N q : ℝ) +
            -((c₂ : ℝ) * ((u₂ * s : ℕ) : ℝ) / (qPartC N q : ℝ))) +
          ((j₂ * kC * w : ℤ) : ℝ) := by
      have hstep1 : (j : ℝ) * (w : ℝ) / (q : ℝ) =
          (j₁ : ℝ) * (w : ℝ) / (qPartN N q : ℝ) + (j₂ : ℝ) * (w : ℝ) / (qPartC N q : ℝ) := by
        rw [hqR]; dsimp [j₁, j₂]; push_cast; field_simp [hqNR, hqCR]
        linear_combination (j : ℝ) * (w : ℝ) * hbezR.symm
      have hstep2 : (c₂ : ℝ) * ((u₁ * n : ℕ) : ℝ) / (qPartC N q : ℝ) +
          -((c₂ : ℝ) * ((u₂ * s : ℕ) : ℝ) / (qPartC N q : ℝ)) =
          (j₂ : ℝ) * (w : ℝ) / (qPartC N q : ℝ) - ((j₂ * kC * w : ℤ) : ℝ) := by
        rw [show (c₂ : ℝ) * ((u₁ * n : ℕ) : ℝ) / (qPartC N q : ℝ) +
            -((c₂ : ℝ) * ((u₂ * s : ℕ) : ℝ) / (qPartC N q : ℝ)) =
            (c₂ : ℝ) * (((u₁ * n : ℕ) : ℝ) - ((u₂ * s : ℕ) : ℝ)) / (qPartC N q : ℝ) by ring, htR]
        dsimp [c₂]; push_cast; field_simp [hqCR]; linear_combination (j₂ : ℝ) * (w : ℝ) * hNinvR
      linarith
    rw [hdiff, ee_add, ee_int, mul_one]; congr 1; ring
  · simp only [ht, ↓reduceIte, zero_mul]

/-! ## Section 2: `GθR` and split Fourier + character decomposition -/

private def GθR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (h : ℕ → ℂ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) (θ : ℝ) : ℂ :=
  ∑ a ∈ AYR x N k lam Y, ∑ b ∈ AYR x N k lam Y, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
    ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * star (h b) *
      α m * star (α r) * β n * star (β s) *
      kerθ N ψ Y θ ((b : ℤ) * m * n - (a : ℤ) * r * s) a b

private lemma QmajYR_eq_int (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) :
    QmajYR x N k lam η ψ A₀ h I₁ I₂ α β Y =
      ∫ θ in majorArcs (Real.log x) A₀ Y, GθR x N k lam η ψ h I₁ I₂ α β Y θ := by
  have hM : majorArcs (Real.log x) A₀ Y ⊆ Set.Icc 0 1 := fun θ hθ => ⟨hθ.1, hθ.2.1⟩
  have hc := continuous_kerθ N ψ Y
  have h1 : ∀ (a b m r n s : ℕ), Continuous (fun θ =>
      ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * star (h b) *
        α m * star (α r) * β n * star (β s) *
        kerθ N ψ Y θ ((b : ℤ) * m * n - (a : ℤ) * r * s) a b) := fun a b m r n s =>
    continuous_const.mul (hc _ a b)
  symm; unfold GθR QmajYR
  rw [integral_finsetSum _ (fun a _ => integrable_of_cont hM (continuous_finsetSum _ fun b _ =>
    continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun r _ =>
    continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun s _ => h1 a b m r n s))]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => integrable_of_cont hM (continuous_finsetSum _ fun m _ =>
    continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun n _ =>
    continuous_finsetSum _ fun s _ => h1 a b m r n s))]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, integral_finsetSum _ (fun m _ => integrable_of_cont hM (continuous_finsetSum _ fun r _ =>
    continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun s _ => h1 a b m r n s))]
  refine sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, integral_finsetSum _ (fun r _ => integrable_of_cont hM (continuous_finsetSum _ fun n _ =>
    continuous_finsetSum _ fun s _ => h1 a b m r n s))]
  refine sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, integral_finsetSum _ (fun n _ => integrable_of_cont hM
    (continuous_finsetSum _ fun s _ => h1 a b m r n s))]
  refine sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum, integral_finsetSum _ (fun s _ => integrable_of_cont hM (h1 a b m r n s))]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_const_mul, Hmaj_eq]; ring

private def wB1 (η : ℝ → ℝ) (h : ℕ → ℂ) (Y : ℕ) (θ : ℝ) (b : ℕ) : ℂ :=
  ((η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * star (h b) * ee (-(θ * b))

private def wB2 (η : ℝ → ℝ) (h : ℕ → ℂ) (Y : ℕ) (θ : ℝ) (a : ℕ) : ℂ :=
  ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * ee (θ * a)

private def Pside (S I₁ I₂ : Finset ℕ) (wB f g : ℕ → ℂ) (Yr Xr : ℝ) {Q : ℕ}
    (χ : DChar Q) (τ : ℝ) : ℂ :=
  P3 S I₁ I₂ (fun b => wB b * χ (b : ZMod Q)) (fun m => f m * χ (m : ZMod Q))
    (fun n => g n * χ (n : ZMod Q)) Yr Xr τ

private def P1_127 (S I₁ I₂ : Finset ℕ) (η : ℝ → ℝ) (h α β : ℕ → ℂ) (Y : ℕ) (Xr θ : ℝ)
    {qC Q₁ : ℕ} [NeZero qC] (c₂ : ℤ) (ω₁ : DChar qC) (χ : DChar Q₁) (τ : ℝ) : ℂ :=
  Pside S I₁ I₂ (fun b => wB1 η h Y θ b * ω₁ (b : ZMod qC))
    (fun m => α m * ω₁ (m : ZMod qC)) (fun n => β n * addCoeff qC c₂ n ω₁) Y Xr χ τ

private def P2_127 (S I₁ I₂ : Finset ℕ) (η : ℝ → ℝ) (h α β : ℕ → ℂ) (Y : ℕ) (Xr θ : ℝ)
    {qC Q₁ : ℕ} [NeZero qC] (c₂ : ℤ) (ω₂ : DChar qC) (χ : DChar Q₁) (τ : ℝ) : ℂ :=
  Pside S I₁ I₂ (fun a => wB2 η h Y θ a * ω₂⁻¹ (a : ZMod qC))
    (fun r => star (α r) * ω₂⁻¹ (r : ZMod qC))
    (fun s => star (β s) * star (addCoeff qC c₂ s ω₂)) Y Xr χ τ

private abbrev Idx127 (qN qC Q₁ : ℕ) :=
  (DChar qC × DChar qC) × ((ZMod qN)ˣ × ZMod qN × DChar qN × DChar Q₁)

private def wtIdx127 (N : ℤ) (qN Q₁ : ℕ) (j₁ : ℤ)
    (idx : (ZMod qN)ˣ × ZMod qN × DChar qN × DChar Q₁) : ℂ :=
  if IsUnit (cMod N qN Q₁ idx.1 idx.2.1) then
    ee ((j₁ : ℝ) * (idx.2.1.val : ℝ) / (qN : ℝ)) * idx.2.2.1 ((idx.1 : ZMod qN)⁻¹) *
      idx.2.2.2 ((cMod N qN Q₁ idx.1 idx.2.1)⁻¹)
  else 0

private lemma norm_wtIdx127_le (N : ℤ) (qN Q₁ : ℕ) (j₁ : ℤ)
    (idx : (ZMod qN)ˣ × ZMod qN × DChar qN × DChar Q₁) : ‖wtIdx127 N qN Q₁ j₁ idx‖ ≤ 1 := by
  unfold wtIdx127
  split_ifs
  · rw [norm_mul, norm_mul, norm_ee, one_mul]
    exact (mul_le_mul (DirichletCharacter.norm_le_one _ _) (DirichletCharacter.norm_le_one _ _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · simp

private lemma Gθ127_decomp (x : ℝ) {N : ℤ} (hN : N ≠ 0) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ)
    (h : ℕ → ℂ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) {Y : ℕ} (hY : 0 < Y) (θ : ℝ)
    {q : ℕ} (hq : 0 < q) (j : ℤ)
    (hbCop : ∀ b ∈ AYR x N k lam Y, Nat.Coprime b (N.natAbs * q))
    (hmCop : ∀ m ∈ I₁, α m ≠ 0 → Nat.Coprime m (N.natAbs * q))
    (hnCop : ∀ n ∈ I₂, β n ≠ 0 → Nat.Coprime n N.natAbs)
    {Xr : ℝ} (hX : 0 < Xr) (F : ℝ × ℝ → ℂ) (hF : Integrable F)
    (hK : ∀ b ∈ AYR x N k lam Y, ∀ m ∈ I₁, ∀ n ∈ I₂, ∀ a ∈ AYR x N k lam Y, ∀ r ∈ I₁, ∀ s ∈ I₂,
      Kf ψ (Xr / N) ((θ - (j : ℝ) / q) * Y) (wfun Y Xr b m n) (wfun Y Xr a r s) =
        ∫ p : ℝ × ℝ, F p * ((wfun Y Xr b m n : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) *
          ((wfun Y Xr a r s : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ)))
    (hpos : (∀ b ∈ AYR x N k lam Y, 0 < b) ∧ (∀ m ∈ I₁, 0 < m) ∧ (∀ n ∈ I₂, 0 < n)) :
    let qN := qPartN N q
    let qC := qPartC N q
    let Q₁ := N.natAbs * qN
    ∃ (j₁ c₂ : ℤ) (_ : NeZero qN) (_ : NeZero qC) (_ : NeZero Q₁),
      GθR x N k lam η ψ h I₁ I₂ α β Y θ =
        ((qN.totient : ℂ) * (Q₁.totient : ℂ))⁻¹ *
          ∑ p_idx : Idx127 qN qC Q₁,
            wtIdx127 N qN Q₁ j₁ p_idx.2 *
            ∫ p : ℝ × ℝ, F p *
              P1_127 (AYR x N k lam Y) I₁ I₂ η h α β Y Xr θ c₂ p_idx.1.1 p_idx.2.2.2.2 p.1 *
              P2_127 (AYR x N k lam Y) I₁ I₂ η h α β Y Xr θ c₂ p_idx.1.2
                (chi2 (dvd_mul_left qN N.natAbs) p_idx.2.2.2.1 p_idx.2.2.2.2) p.2 := by
  intro qN qC Q₁
  have hqN : 0 < qN := qPartN_pos N hq
  have hqC : 0 < qC := qPartC_pos N hq
  have hQ₁pos : 0 < Q₁ := Nat.mul_pos (Int.natAbs_pos.mpr hN) hqN
  have : NeZero qN := ⟨hqN.ne'⟩; have : NeZero qC := ⟨hqC.ne'⟩; have : NeZero Q₁ := ⟨hQ₁pos.ne'⟩
  obtain ⟨j₁, c₂, hPhi_fac⟩ := Phi_split_factor hN hq j
  refine ⟨j₁, c₂, inferInstance, inferInstance, inferInstance, ?_⟩
  set S := AYR x N k lam Y
  have hYr : (Y : ℝ) ≠ 0 := by exact_mod_cast hY.ne'
  set lamv := (θ - (j : ℝ) / q) * Y
  have hQmul : Q₁ * qC = N.natAbs * q := by
    dsimp only [Q₁, qN, qC]; rw [mul_assoc, qPartN_mul_qPartC N hq]
  have hqNQ₁ : qN ∣ Q₁ := dvd_mul_left qN N.natAbs
  let term : Idx127 qN qC Q₁ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun p_idx a b m r n s =>
    wtIdx127 N qN Q₁ j₁ p_idx.2 *
      (((wB1 η h Y θ b * p_idx.1.1 (b : ZMod qC) * p_idx.2.2.2.2 (b : ZMod Q₁)) *
          (α m * p_idx.1.1 (m : ZMod qC) * p_idx.2.2.2.2 (m : ZMod Q₁)) *
          (β n * addCoeff qC c₂ n p_idx.1.1 * p_idx.2.2.2.2 (n : ZMod Q₁))) *
        ((wB2 η h Y θ a * p_idx.1.2⁻¹ (a : ZMod qC) * chi2 hqNQ₁ p_idx.2.2.2.1 p_idx.2.2.2.2 (a : ZMod Q₁)) *
          (star (α r) * p_idx.1.2⁻¹ (r : ZMod qC) * chi2 hqNQ₁ p_idx.2.2.2.1 p_idx.2.2.2.2 (r : ZMod Q₁)) *
          (star (β s) * star (addCoeff qC c₂ s p_idx.1.2) *
            chi2 hqNQ₁ p_idx.2.2.2.1 p_idx.2.2.2.2 (s : ZMod Q₁))) *
        Kf ψ (Xr / N) lamv (wfun Y Xr b m n) (wfun Y Xr a r s))
  have step1 : ∀ a ∈ S, ∀ b ∈ S, ∀ m ∈ I₁, ∀ r ∈ I₁, ∀ n ∈ I₂, ∀ s ∈ I₂,
      ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * star (h b) *
        α m * star (α r) * β n * star (β s) *
        kerθ N ψ Y θ ((b : ℤ) * m * n - (a : ℤ) * r * s) a b =
      ((qN.totient : ℂ) * (Q₁.totient : ℂ))⁻¹ * ∑ p_idx : Idx127 qN qC Q₁, term p_idx a b m r n s := by
    intro a ha b hb m hm r hr n hn s hs
    by_cases hαm : α m = 0; · simp [term, hαm]
    by_cases hαr : α r = 0; · simp [term, hαr]
    by_cases hβn : β n = 0; · simp [term, hβn]
    by_cases hβs : β s = 0; · simp [term, hβs]
    have hw : (Xr / N) * (wfun Y Xr b m n - wfun Y Xr a r s) =
        (((b : ℤ) * m * n - (a : ℤ) * r * s : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ)) := by
      unfold wfun; push_cast; field_simp
    rw [ker_split hN ψ θ (q := q) j (Xr / N) _ _ _ a b hw hYr]
    rw [show (b : ℤ) * m * n - (a : ℤ) * r * s =
        (((b * m) * n : ℕ) : ℤ) - (((a * r) * s : ℕ) : ℤ) by push_cast; ring, hPhi_fac (b * m) (a * r) n s]
    have hbm_cop : Nat.Coprime (b * m) (Q₁ * qC) := hQmul ▸ (hbCop b hb).mul_left (hmCop m hm hαm)
    have har_cop : Nat.Coprime (a * r) (Q₁ * qC) := hQmul ▸ (hbCop a ha).mul_left (hmCop r hr hαr)
    have huU : IsUnit (((b * m) * n : ℕ) : ZMod Q₁) := (ZMod.isUnit_iff_coprime _ Q₁).mpr
      ((hbm_cop.coprime_dvd_right (dvd_mul_right Q₁ qC)).mul_left (coprime_Q1_of_coprime_N (hnCop n hn hβn)))
    have hvU : IsUnit (((a * r) * s : ℕ) : ZMod Q₁) := (ZMod.isUnit_iff_coprime _ Q₁).mpr
      ((har_cop.coprime_dvd_right (dvd_mul_right Q₁ qC)).mul_left (coprime_Q1_of_coprime_N (hnCop s hs hβs)))
    rw [Phi_eq_unit_sum hN hqN rfl hqNQ₁ j₁ huU hvU,
      ee_mul_expand qC c₂ (hbm_cop.coprime_dvd_right (dvd_mul_left qC Q₁)) n,
      ee_mul_expand qC c₂ (har_cop.coprime_dvd_right (dvd_mul_left qC Q₁)) s, star_sum]
    set C0 : ℂ := wB1 η h Y θ b * α m * β n * wB2 η h Y θ a * star (α r) * star (β s) *
      Kf ψ (Xr / N) lamv (wfun Y Xr b m n) (wfun Y Xr a r s)
    have hrearr : ∀ z₁ z₂ z₃ : ℂ,
        ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * star (h b) *
          α m * star (α r) * β n * star (β s) *
          (((qN.totient : ℂ) * (Q₁.totient : ℂ))⁻¹ * z₁ * z₂ * z₃ *
            Kf ψ (Xr / N) lamv (wfun Y Xr b m n) (wfun Y Xr a r s) * ee (-(θ * b)) * ee (θ * a)) =
        ((qN.totient : ℂ) * (Q₁.totient : ℂ))⁻¹ * (z₂ * (z₃ * (z₁ * C0))) := fun z₁ z₂ z₃ => by
      dsimp only [C0]; unfold wB1 wB2; push_cast; ring
    rw [hrearr]; congr 1
    simp only [Fintype.sum_prod_type, term]
    rw [Finset.sum_mul]
    refine sum_congr rfl fun ω₁ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun ω₂ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun r_q _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun h_q _ => ?_
    by_cases huc : IsUnit (cMod N qN (N.natAbs * qN) r_q h_q)
    · have huc' : IsUnit (cMod N qN Q₁ r_q h_q) := huc
      simp only [wtIdx127, huc, huc', ite_true, Finset.mul_sum, Finset.sum_mul]
      refine sum_congr rfl fun ω _ => sum_congr rfl fun χ _ => ?_
      have hχu : χ ((b * m * n : ℕ) : ZMod Q₁) = χ (b : ZMod Q₁) * χ (m : ZMod Q₁) * χ (n : ZMod Q₁) := by
        push_cast; rw [map_mul, map_mul]
      have hψv : chi2 hqNQ₁ ω χ ((a * r * s : ℕ) : ZMod Q₁) =
          chi2 hqNQ₁ ω χ (a : ZMod Q₁) * chi2 hqNQ₁ ω χ (r : ZMod Q₁) * chi2 hqNQ₁ ω χ (s : ZMod Q₁) := by
        push_cast; rw [map_mul, map_mul]
      have hω1 : ω₁ ((b * m : ℕ) : ZMod qC) = ω₁ (b : ZMod qC) * ω₁ (m : ZMod qC) := by
        push_cast; rw [map_mul]
      have hω2 : star (ω₂ ((a * r : ℕ) : ZMod qC) * addCoeff qC c₂ s ω₂) =
          ω₂⁻¹ (a : ZMod qC) * ω₂⁻¹ (r : ZMod qC) * star (addCoeff qC c₂ s ω₂) := by
        rw [star_mul, MulChar.star_apply']; push_cast; rw [map_mul]; ring
      rw [hχu, hψv, hω1, hω2]; dsimp only [C0]; ring
    · have huc' : ¬ IsUnit (cMod N qN Q₁ r_q h_q) := huc
      simp only [wtIdx127, huc, huc', ite_false, mul_zero, zero_mul, Finset.sum_const_zero]
  have step2 : GθR x N k lam η ψ h I₁ I₂ α β Y θ =
      ((qN.totient : ℂ) * (Q₁.totient : ℂ))⁻¹ *
        ∑ p_idx : Idx127 qN qC Q₁, ∑ a ∈ S, ∑ b ∈ S, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          term p_idx a b m r n s := by
    unfold GθR
    calc _ = ∑ a ∈ S, ∑ b ∈ S, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
            ((qN.totient : ℂ) * (Q₁.totient : ℂ))⁻¹ * ∑ p_idx : Idx127 qN qC Q₁, term p_idx a b m r n s :=
          sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun m hm =>
            sum_congr rfl fun r hr => sum_congr rfl fun n hn => sum_congr rfl fun s hs =>
              step1 a ha b hb m hm r hr n hn s hs
      _ = ((qN.totient : ℂ) * (Q₁.totient : ℂ))⁻¹ *
            ∑ a ∈ S, ∑ b ∈ S, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
              ∑ p_idx : Idx127 qN qC Q₁, term p_idx a b m r n s := by simp only [← Finset.mul_sum]
      _ = _ := by rw [sum6_pull]
  rw [step2]; congr 1
  refine sum_congr rfl fun p_idx _ => ?_
  dsimp only [term]; rw [reorder6]; simp only [← Finset.mul_sum]; congr 1
  unfold P1_127 P2_127 Pside; simp only [P3_eq_prod]
  have hwpos : ∀ p ∈ S ×ˢ (I₁ ×ˢ I₂), 0 < wfun Y Xr p.1 p.2.1 p.2.2 := fun p hp => by
    simp only [mem_product] at hp
    have h1 := hpos.1 _ hp.1; have h2 := hpos.2.1 _ hp.2.1; have h3 := hpos.2.2 _ hp.2.2
    unfold wfun
    have : (0 : ℝ) < ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by positivity)
    have : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
    positivity
  rw [← bilinear_integral (S ×ˢ (I₁ ×ˢ I₂)) (S ×ˢ (I₁ ×ˢ I₂)) _ _
    (fun p => wfun Y Xr p.1 p.2.1 p.2.2) (fun p => wfun Y Xr p.1 p.2.1 p.2.2) hwpos hwpos F hF]
  refine sum_congr rfl fun p hp => sum_congr rfl fun p' hp' => ?_
  simp only [mem_product] at hp hp'
  rw [hK p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2 p'.1 hp'.1 p'.2.1 hp'.2.1 p'.2.2 hp'.2.2]

/-! ## Section 3: Summed Fourier bound and hybrid side bound -/

private lemma lintegral_sum_eq {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {f : ι → α → ENNReal} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (mem_insert_self a s)), ih (fun i hi => hf i (mem_insert_of_mem hi))]

private lemma half_bound_sum {ι : Type*} [Fintype ι] {Λ T₂ x Ks Kb : ℝ} (hΛ : 0 < Λ) (hT₂ : 0 < T₂)
    (hx : Λ ≤ x) (hKs : 0 ≤ Ks) (hKb : 0 ≤ Kb) (P : ι → ℝ → ℂ) (hP : ∀ i, Continuous (P i))
    (CP : ℝ) (hPb : ∀ i τ, ‖P i τ‖ ≤ CP)
    (hIb : ∀ s, ∑ i : ι, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2 ≤ Kb)
    (hIs : ∀ s, |s| ≤ x → ∑ i : ι, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2 ≤ Ks) :
    ∑ i : ι, ∫⁻ s, ∫⁻ τ, ENNReal.ofReal (wt Λ 0 s * wt T₂ 0 (2 * τ - s) * ‖P i τ‖ ^ 2) ≤
      ENNReal.ofReal ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)) := by
  have hT : 0 < T₂ / 2 := by positivity
  have inner : ∀ i s, ∫⁻ τ, ENNReal.ofReal (wt Λ 0 s * wt T₂ 0 (2 * τ - s) * ‖P i τ‖ ^ 2) =
      ENNReal.ofReal (wt Λ 0 s) * ENNReal.ofReal (∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2) := fun i s => by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_wt_mul hT (s / 2) (P i) (hP i) CP (hPb i))
      (Filter.Eventually.of_forall fun τ => mul_nonneg (wt_nonneg hT _ _) (by positivity)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun τ => by rw [← ENNReal.ofReal_mul (wt_nonneg hΛ _ _), wt_two_mul hT₂, mul_assoc]
  have hmeas : ∀ i ∈ (Finset.univ : Finset ι), Measurable fun s : ℝ =>
      ∫⁻ τ, ENNReal.ofReal (wt Λ 0 s * wt T₂ 0 (2 * τ - s) * ‖P i τ‖ ^ 2) := fun i _ => by
    have hc : Continuous fun p : ℝ × ℝ => wt Λ 0 p.1 * wt T₂ 0 (2 * p.2 - p.1) * ‖P i p.2‖ ^ 2 := by
      have := continuous_wt hΛ 0; have := continuous_wt hT₂ 0; have := hP i; fun_prop
    exact hc.measurable.ennreal_ofReal.lintegral_prod_right'
  have hswap : (∑ i : ι, ∫⁻ s, ∫⁻ τ, ENNReal.ofReal (wt Λ 0 s * wt T₂ 0 (2 * τ - s) * ‖P i τ‖ ^ 2)) =
      ∫⁻ s, ENNReal.ofReal (wt Λ 0 s) *
        ENNReal.ofReal (∑ i : ι, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2) := by
    rw [← lintegral_sum_eq hmeas]
    refine lintegral_congr fun s => ?_
    simp_rw [inner, ← Finset.mul_sum]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg fun τ => mul_nonneg (wt_nonneg hT _ _) (by positivity))]
  have hpt : ∀ s, ENNReal.ofReal (wt Λ 0 s) *
      ENNReal.ofReal (∑ i : ι, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2) ≤
      ENNReal.ofReal ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹) := fun s => by
    rw [← ENNReal.ofReal_mul (wt_nonneg hΛ _ _)]; apply ENNReal.ofReal_le_ofReal
    have hw0 := wt_nonneg hΛ 0 s; have hinv : 0 ≤ (1 + (s / Λ) ^ 2)⁻¹ := by positivity
    by_cases hs : |s| ≤ x
    · calc wt Λ 0 s * ∑ i : ι, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2
          ≤ wt Λ 0 s * Ks := mul_le_mul_of_nonneg_left (hIs s hs) hw0
        _ ≤ (1 + (s / Λ) ^ 2)⁻¹ * Ks := mul_le_mul_of_nonneg_right (wt_le_inv_sq hΛ s) hKs
        _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (Λ / x)]) hinv
    · push Not at hs
      calc wt Λ 0 s * ∑ i : ι, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2
          ≤ wt Λ 0 s * Kb := mul_le_mul_of_nonneg_left (hIb s) hw0
        _ ≤ (2 * (Λ / x) ^ 2 * (1 + (s / Λ) ^ 2)⁻¹) * Kb := mul_le_mul_of_nonneg_right (wt_tail hΛ hx s hs) hKb
        _ ≤ _ := by
            rw [show (2 * (Λ / x) ^ 2 * (1 + (s / Λ) ^ 2)⁻¹) * Kb = (2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹ by ring]
            exact mul_le_mul_of_nonneg_right (by linarith) hinv
  rw [hswap]
  calc _ ≤ ∫⁻ s, ENNReal.ofReal ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹) := lintegral_mono hpt
    _ = ENNReal.ofReal (∫ s, (Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal ((integrable_inv_one_add_sq_div hΛ).const_mul _)
          (Filter.Eventually.of_forall fun s => by positivity)]
    _ = ENNReal.ofReal ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)) := by
        rw [integral_const_mul, integral_inv_one_add_sq_div hΛ]

private theorem fourier_bound_sum {ι : Type*} [Fintype ι] (F : ℝ × ℝ → ℂ)
    {K₀ Λ T₂ x Ks Kb : ℝ} (hK₀ : 0 ≤ K₀) (hΛ : 0 < Λ) (hT₂ : 0 < T₂) (hx : Λ ≤ x)
    (hKs : 0 ≤ Ks) (hKb : 0 ≤ Kb)
    (hF : ∀ τ₁ τ₂ : ℝ, ‖F (τ₁, τ₂)‖ ≤ K₀ * wt Λ 0 (τ₁ + τ₂) * wt T₂ 0 (τ₁ - τ₂))
    (P₁ P₂ : ι → ℝ → ℂ) (σ : ι ≃ ι) (hP₁ : ∀ i, Continuous (P₁ i)) (hP₂ : ∀ i, Continuous (P₂ i))
    (CP : ℝ) (hb₁ : ∀ i τ, ‖P₁ i τ‖ ≤ CP) (hb₂ : ∀ i τ, ‖P₂ i τ‖ ≤ CP)
    (hI₁b : ∀ s, ∑ i : ι, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P₁ i τ‖ ^ 2 ≤ Kb)
    (hI₁s : ∀ s, |s| ≤ x → ∑ i : ι, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P₁ i τ‖ ^ 2 ≤ Ks)
    (hI₂b : ∀ s, ∑ i : ι, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P₂ i τ‖ ^ 2 ≤ Kb)
    (hI₂s : ∀ s, |s| ≤ x → ∑ i : ι, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P₂ i τ‖ ^ 2 ≤ Ks) :
    ∑ i : ι, ‖∫ p : ℝ × ℝ, F p * P₁ i p.1 * P₂ (σ i) p.2‖ ≤
      K₀ * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)) := by
  set R := (Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)
  have hR0 : 0 ≤ R := by positivity
  set A : ℝ → ℝ := wt Λ 0; set B : ℝ → ℝ := wt T₂ 0
  have hAc : Continuous A := continuous_wt hΛ 0; have hBc : Continuous B := continuous_wt hT₂ 0
  have hA0 : ∀ s, 0 ≤ A s := wt_nonneg hΛ 0; have hB0 : ∀ s, 0 ≤ B s := wt_nonneg hT₂ 0
  set g₁ : ι → ℝ × ℝ → ℝ := fun i p => A (p.1 + p.2) * B (p.1 - p.2) * ‖P₁ i p.1‖ ^ 2
  set g₂ : ι → ℝ × ℝ → ℝ := fun j p => A (p.1 + p.2) * B (p.1 - p.2) * ‖P₂ j p.2‖ ^ 2
  have hg₁c : ∀ i, Continuous (g₁ i) := fun i => by have := hP₁ i; fun_prop
  have hg₂c : ∀ j, Continuous (g₂ j) := fun j => by have := hP₂ j; fun_prop
  have hpt : ∀ i (p : ℝ × ℝ), ENNReal.ofReal ‖F p * P₁ i p.1 * P₂ (σ i) p.2‖ ≤
      ENNReal.ofReal (K₀ / 2) * (ENNReal.ofReal (g₁ i p) + ENNReal.ofReal (g₂ (σ i) p)) := by
    rintro i ⟨τ₁, τ₂⟩
    have hg10 : 0 ≤ g₁ i (τ₁, τ₂) := by have := hA0 (τ₁ + τ₂); have := hB0 (τ₁ - τ₂); positivity
    have hg20 : 0 ≤ g₂ (σ i) (τ₁, τ₂) := by have := hA0 (τ₁ + τ₂); have := hB0 (τ₁ - τ₂); positivity
    rw [← ENNReal.ofReal_add hg10 hg20, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal; rw [norm_mul, norm_mul]
    have hamgm : ‖P₁ i τ₁‖ * ‖P₂ (σ i) τ₂‖ ≤ (‖P₁ i τ₁‖ ^ 2 + ‖P₂ (σ i) τ₂‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖P₁ i τ₁‖ - ‖P₂ (σ i) τ₂‖)]
    calc ‖F (τ₁, τ₂)‖ * ‖P₁ i τ₁‖ * ‖P₂ (σ i) τ₂‖ = ‖F (τ₁, τ₂)‖ * (‖P₁ i τ₁‖ * ‖P₂ (σ i) τ₂‖) := by ring
      _ ≤ (K₀ * A (τ₁ + τ₂) * B (τ₁ - τ₂)) * ((‖P₁ i τ₁‖ ^ 2 + ‖P₂ (σ i) τ₂‖ ^ 2) / 2) :=
          mul_le_mul (hF τ₁ τ₂) hamgm (by positivity)
            (by have := hA0 (τ₁ + τ₂); have := hB0 (τ₁ - τ₂); positivity)
      _ = K₀ / 2 * (g₁ i (τ₁, τ₂) + g₂ (σ i) (τ₁, τ₂)) := by dsimp only [g₁, g₂]; ring
  have hI1_eq : ∀ i, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₁ i p) =
      ∫⁻ s, ∫⁻ τ, ENNReal.ofReal (A s * B (2 * τ - s) * ‖P₁ i τ‖ ^ 2) := fun i => by
    rw [Measure.volume_eq_prod, lintegral_prod _ ((hg₁c i).measurable.ennreal_ofReal.aemeasurable)]
    have hsub : ∀ τ₁, ∫⁻ τ₂, ENNReal.ofReal (g₁ i (τ₁, τ₂)) =
        ∫⁻ s, ENNReal.ofReal (A s * B (2 * τ₁ - s) * ‖P₁ i τ₁‖ ^ 2) := fun τ₁ => by
      rw [← lintegral_add_left_eq_self (fun s => ENNReal.ofReal (A s * B (2 * τ₁ - s) * ‖P₁ i τ₁‖ ^ 2)) τ₁]
      exact lintegral_congr fun τ₂ => by dsimp only [g₁]; rw [show 2 * τ₁ - (τ₁ + τ₂) = τ₁ - τ₂ by ring]
    simp_rw [hsub]
    exact lintegral_lintegral_swap (by have := hP₁ i; exact (Continuous.measurable (by fun_prop)).ennreal_ofReal.aemeasurable)
  have hI2_eq : ∀ j, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₂ j p) =
      ∫⁻ s, ∫⁻ τ, ENNReal.ofReal (A s * B (2 * τ - s) * ‖P₂ j τ‖ ^ 2) := fun j => by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ ((hg₂c j).measurable.ennreal_ofReal.aemeasurable)]
    have hsub : ∀ τ₂, ∫⁻ τ₁, ENNReal.ofReal (g₂ j (τ₁, τ₂)) =
        ∫⁻ s, ENNReal.ofReal (A s * B (2 * τ₂ - s) * ‖P₂ j τ₂‖ ^ 2) := fun τ₂ => by
      rw [← lintegral_add_left_eq_self (fun s => ENNReal.ofReal (A s * B (2 * τ₂ - s) * ‖P₂ j τ₂‖ ^ 2)) τ₂]
      exact lintegral_congr fun τ₁ => by
        dsimp only [g₂, B, wt]; congr 4; · ring
        · rw [show τ₁ - τ₂ - 0 = -(2 * τ₂ - (τ₂ + τ₁) - 0) by ring, abs_neg]
    simp_rw [hsub]
    exact lintegral_lintegral_swap (by have := hP₂ j; exact (Continuous.measurable (by fun_prop)).ennreal_ofReal.aemeasurable)
  have hI1 : ∑ i : ι, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₁ i p) ≤ ENNReal.ofReal R := by
    simp_rw [hI1_eq]; exact half_bound_sum hΛ hT₂ hx hKs hKb P₁ hP₁ CP hb₁ hI₁b hI₁s
  have hI2 : ∑ i : ι, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₂ (σ i) p) ≤ ENNReal.ofReal R := by
    rw [Equiv.sum_comp σ (fun j => ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₂ j p))]
    simp_rw [hI2_eq]; exact half_bound_sum hΛ hT₂ hx hKs hKb P₂ hP₂ CP hb₂ hI₂b hI₂s
  have htot : ∑ i : ι, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ i p.1 * P₂ (σ i) p.2‖ ≤
      ENNReal.ofReal (K₀ * R) := by
    calc _ ≤ ∑ i : ι, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (K₀ / 2) *
            (ENNReal.ofReal (g₁ i p) + ENNReal.ofReal (g₂ (σ i) p)) :=
          Finset.sum_le_sum fun i _ => lintegral_mono (hpt i)
      _ = ∑ i : ι, ENNReal.ofReal (K₀ / 2) * ((∫⁻ p, ENNReal.ofReal (g₁ i p)) + ∫⁻ p, ENNReal.ofReal (g₂ (σ i) p)) :=
          sum_congr rfl fun i _ => by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left ((hg₁c i).measurable.ennreal_ofReal)]
      _ = ENNReal.ofReal (K₀ / 2) * ((∑ i : ι, ∫⁻ p, ENNReal.ofReal (g₁ i p)) +
            ∑ i : ι, ∫⁻ p, ENNReal.ofReal (g₂ (σ i) p)) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ ENNReal.ofReal (K₀ / 2) * (ENNReal.ofReal R + ENNReal.ofReal R) := by gcongr
      _ = ENNReal.ofReal (K₀ * R) := by
          rw [← ENNReal.ofReal_add hR0 hR0, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hne : ∀ i ∈ (Finset.univ : Finset ι), ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ i p.1 * P₂ (σ i) p.2‖ ≠ ⊤ :=
    fun i hi => ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Finset.single_le_sum (fun _ _ => bot_le) hi).trans htot)
  calc ∑ i : ι, ‖∫ p : ℝ × ℝ, F p * P₁ i p.1 * P₂ (σ i) p.2‖
      ≤ ∑ i : ι, ENNReal.toReal (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ i p.1 * P₂ (σ i) p.2‖) :=
        Finset.sum_le_sum fun i _ => norm_integral_le_lintegral_norm _
    _ = ENNReal.toReal (∑ i : ι, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ i p.1 * P₂ (σ i) p.2‖) :=
        (ENNReal.toReal_sum hne).symm
    _ ≤ K₀ * R := ENNReal.toReal_le_of_le_ofReal (by positivity) htot

private lemma side_big_single {T CB : ℝ} (hT : 0 < T) (s : ℝ)
    (Bs Ms Ns P : ℝ → ℂ) (hMc : Continuous Ms) (hNc : Continuous Ns)
    (hP : ∀ τ, ‖P τ‖ = ‖Bs τ‖ * ‖Ms τ * Ns τ‖)
    (hB : ∀ τ, ‖Bs τ‖ ≤ CB) (CMN : ℝ) (hMNb : ∀ τ, ‖Ms τ * Ns τ‖ ≤ CMN) :
    ∫ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2 ≤ CB ^ 2 * ∫ τ, wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2 := by
  have hint := integrable_wt_mul hT (s / 2) (fun τ => Ms τ * Ns τ) (by fun_prop) CMN hMNb
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun τ =>
    mul_nonneg (wt_nonneg hT _ _) (by positivity)) (hint.const_mul _) (Filter.Eventually.of_forall fun τ => ?_)
  simp only; rw [hP τ, mul_pow]
  have h1 : ‖Bs τ‖ ^ 2 ≤ CB ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB τ) 2
  nlinarith [mul_nonneg (wt_nonneg hT (s / 2) τ) (sq_nonneg ‖Ms τ * Ns τ‖)]

private lemma side_split_single {T CB KM ρ x : ℝ} (hT : 0 < T) (_hCB : 0 ≤ CB) (_hKM : 0 ≤ KM)
    (_hρ : 0 ≤ ρ) (hx : 2 ≤ x) (s : ℝ) (hs : |s| ≤ x)
    (Bs Ms Ns P : ℝ → ℂ) (hBc : Continuous Bs) (hMc : Continuous Ms) (hNc : Continuous Ns)
    (hP : ∀ τ, ‖P τ‖ = ‖Bs τ‖ * ‖Ms τ * Ns τ‖)
    (hB : ∀ τ, ‖Bs τ‖ ≤ CB) (CMN : ℝ) (hMNb : ∀ τ, ‖Ms τ * Ns τ‖ ≤ CMN)
    (hM : ∀ τ, |τ| ≤ x ^ 3 → ‖Ms τ‖ ≤ KM) :
    ∫ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2 ≤
      CB ^ 2 * (∫ τ in {τ | x ^ 2 < |τ - s / 2|}, wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2) +
      ρ ^ 2 * (∫ τ, wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2) +
      CB ^ 2 * KM ^ 2 * (∫ τ in excSet x s ρ Bs, ‖Ns τ‖ ^ 2) := by
  set Jc : Set ℝ := {τ | x ^ 2 < |τ - s / 2|}; set E := excSet x s ρ Bs
  have hJcm : MeasurableSet Jc := measurableSet_lt measurable_const ((measurable_id.sub_const _).abs)
  have hEm : MeasurableSet E := measurableSet_excSet x s ρ Bs hBc
  have hint := integrable_wt_mul hT (s / 2) (fun τ => Ms τ * Ns τ) (by fun_prop) CMN hMNb
  set g : ℝ → ℝ := fun τ => wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2
  set f₁ : ℝ → ℝ := Jc.indicator (fun τ => CB ^ 2 * g τ)
  set f₂ : ℝ → ℝ := fun τ => ρ ^ 2 * g τ
  set f₃ : ℝ → ℝ := E.indicator (fun τ => CB ^ 2 * KM ^ 2 * ‖Ns τ‖ ^ 2)
  have hi₁ : Integrable f₁ := (hint.const_mul _).indicator hJcm
  have hi₂ : Integrable f₂ := hint.const_mul _
  have hi₃ : Integrable f₃ := by
    rw [integrable_indicator_iff hEm]; exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.inter_subset_left
  have hg0 : ∀ τ, 0 ≤ g τ := fun τ => mul_nonneg (wt_nonneg hT _ _) (by positivity)
  have hpt : ∀ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2 ≤ f₁ τ + f₂ τ + f₃ τ := fun τ => by
    have hw0 := wt_nonneg hT (s / 2) τ; have hw1 := wt_le_one hT (s / 2) τ
    have hf₁0 : 0 ≤ f₁ τ := Set.indicator_nonneg (fun τ _ => mul_nonneg (by positivity) (hg0 τ)) τ
    have hf₂0 : 0 ≤ f₂ τ := mul_nonneg (by positivity) (hg0 τ)
    have hf₃0 : 0 ≤ f₃ τ := Set.indicator_nonneg (fun τ _ => by positivity) τ
    rw [hP τ, mul_pow]
    have hB2 : ‖Bs τ‖ ^ 2 ≤ CB ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB τ) 2
    by_cases h1 : τ ∈ Jc
    · have : f₁ τ = CB ^ 2 * g τ := Set.indicator_of_mem h1 _
      have : wt T (s / 2) τ * (‖Bs τ‖ ^ 2 * ‖Ms τ * Ns τ‖ ^ 2) ≤ f₁ τ := by
        rw [this]; dsimp only [g]; nlinarith [mul_nonneg hw0 (sq_nonneg ‖Ms τ * Ns τ‖)]
      linarith
    · have hJ : τ ∈ Set.Icc (s / 2 - x ^ 2) (s / 2 + x ^ 2) := by
        have h1' : |τ - s / 2| ≤ x ^ 2 := not_lt.mp h1
        rw [Set.mem_Icc]; constructor <;> linarith [abs_le.mp h1']
      by_cases h2 : ‖Bs τ‖ ≤ ρ
      · have hρ2 : ‖Bs τ‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        have : wt T (s / 2) τ * (‖Bs τ‖ ^ 2 * ‖Ms τ * Ns τ‖ ^ 2) ≤ f₂ τ := by
          dsimp only [f₂, g]; nlinarith [mul_nonneg hw0 (sq_nonneg ‖Ms τ * Ns τ‖)]
        linarith
      · push Not at h2
        have hτE : τ ∈ E := ⟨hJ, h2⟩
        have : f₃ τ = CB ^ 2 * KM ^ 2 * ‖Ns τ‖ ^ 2 := Set.indicator_of_mem hτE _
        have hτ : |τ| ≤ x ^ 3 := by
          rw [Set.mem_Icc] at hJ; have hs' := abs_le.mp hs
          have : x / 2 + x ^ 2 ≤ x ^ 3 := by nlinarith
          rw [abs_le]; constructor <;> nlinarith
        have hM2 : ‖Ms τ‖ ^ 2 ≤ KM ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM τ hτ) 2
        have : wt T (s / 2) τ * (‖Bs τ‖ ^ 2 * ‖Ms τ * Ns τ‖ ^ 2) ≤ f₃ τ := by
          rw [this, norm_mul, mul_pow]
          have e1 : ‖Bs τ‖ ^ 2 * (‖Ms τ‖ ^ 2 * ‖Ns τ‖ ^ 2) ≤ CB ^ 2 * (KM ^ 2 * ‖Ns τ‖ ^ 2) :=
            mul_le_mul hB2 (mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)) (by positivity) (by positivity)
          nlinarith [mul_le_mul_of_nonneg_right hw1 (by positivity : 0 ≤ ‖Bs τ‖ ^ 2 * (‖Ms τ‖ ^ 2 * ‖Ns τ‖ ^ 2))]
        linarith
  have hlhs : Integrable (fun τ => wt T (s / 2) τ * ‖P τ‖ ^ 2) := by
    refine Integrable.mono' ((hi₁.add hi₂).add hi₃) ?_ (Filter.Eventually.of_forall fun τ => ?_)
    · have hPm : AEStronglyMeasurable (fun τ => ‖P τ‖ ^ 2) volume := by
        rw [show (fun τ => ‖P τ‖ ^ 2) = fun τ => (‖Bs τ‖ * ‖Ms τ * Ns τ‖) ^ 2 by funext τ; rw [hP τ]]
        exact (Continuous.aestronglyMeasurable (by fun_prop))
      exact (continuous_wt hT (s / 2)).aestronglyMeasurable.mul hPm
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wt_nonneg hT _ _) (by positivity))]; exact hpt τ
  have e1 : Integrable (fun τ => f₁ τ + f₂ τ) := hi₁.add hi₂
  calc ∫ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2 ≤ ∫ τ, (f₁ τ + f₂ τ + f₃ τ) := integral_mono hlhs (e1.add hi₃) hpt
    _ = (∫ τ, f₁ τ) + (∫ τ, f₂ τ) + ∫ τ, f₃ τ := by rw [integral_add e1 hi₃, integral_add hi₁ hi₂]
    _ = _ := by
        dsimp only [f₁, f₂, f₃, g]
        rw [integral_indicator hJcm, integral_const_mul, integral_const_mul, integral_indicator hEm, integral_const_mul]

private lemma conv_char_eq (I₁ I₂ : Finset ℕ) (f g : ℕ → ℂ) (U : ℕ)
    (hI : ∀ m ∈ I₁, ∀ n ∈ I₂, 1 ≤ m * n ∧ m * n ≤ U) {Q : ℕ} (χ : DChar Q) (τ : ℝ) :
    (∑ m ∈ I₁, (f m * χ (m : ZMod Q)) * (m : ℂ) ^ (Complex.I * (τ : ℂ))) *
        (∑ n ∈ I₂, (g n * χ (n : ZMod Q)) * (n : ℂ) ^ (Complex.I * (τ : ℂ))) =
      ∑ u ∈ Icc 1 U, conv I₁ I₂ f g u * χ (u : ZMod Q) * (u : ℂ) ^ (Complex.I * (τ : ℂ)) := by
  rw [conv_eq I₁ I₂ (fun m => f m * χ (m : ZMod Q)) (fun n => g n * χ (n : ZMod Q)) U hI τ]
  refine sum_congr rfl fun u _ => ?_
  congr 1; unfold conv; rw [Finset.sum_mul]
  refine sum_congr rfl fun m _ => ?_; rw [Finset.sum_mul]
  refine sum_congr rfl fun n _ => ?_
  split_ifs with h; · rw [← h, Nat.cast_mul, map_mul]; ring
  · simp

private theorem side_hybrid_sum {x K CB KM ρ KN T : ℝ} {M₁ M₂ a b c₂ d₂ Q : ℕ} [NeZero Q]
    (hx : 2 ≤ x) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (_ha : M₁ ≤ a) (hb : b ≤ 2 * M₁)
    (_hc : M₂ ≤ c₂) (hd : d₂ ≤ 2 * M₂)
    (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hKM : 0 ≤ KM) (hρ : 0 ≤ ρ) (hT : 0 < T) (hTx : T ≤ x ^ 2)
    (C31 : ℝ) (_hC31 : 0 < C31)
    (hdiv : ∀ y : ℝ, 3 ≤ y → ∑ u ∈ Icc 1 ⌊y⌋₊, ((u.divisors.card : ℝ) ^ 2) ≤ C31 * y * Real.log y ^ 3)
    (Sset : Finset ℕ) (hSpos : ∀ b' ∈ Sset, 0 < b') {Yr Xr : ℝ} (hYr : 0 < Yr) (hXr : 0 < Xr)
    (wB f g : ℕ → ℂ) (hf : ∀ m, ‖f m‖ ≤ K) (hg : ∀ n, ‖g n‖ ≤ K)
    (hB : ∀ (χ : DChar Q) (τ : ℝ),
      ‖∑ b' ∈ Sset, (wB b' * χ (b' : ZMod Q)) * (b' : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤ CB)
    (hM : ∀ (χ : DChar Q) (τ : ℝ), |τ| ≤ x ^ 3 →
      ‖∑ m ∈ Ioc a b, (f m * χ (m : ZMod Q)) * (m : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤ KM)
    (hLS : ∀ s : ℝ, |s| ≤ x →
      ∑ χ : DChar Q, ∫ τ in excSet x s ρ (fun τ =>
          ∑ b' ∈ Sset, (wB b' * χ (b' : ZMod Q)) * (b' : ℂ) ^ (Complex.I * (τ : ℂ))),
          ‖∑ n ∈ Ioc c₂ d₂, (g n * χ (n : ZMod Q)) * (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 ≤ KN) :
    let U : ℝ := ((4 * M₁ * M₂ : ℕ) : ℝ)
    let S₂ : ℝ := K ^ 4 * (C31 * U * Real.log U ^ 3)
    (∀ s, ∑ χ : DChar Q, ∫ τ, wt T (s / 2) τ * ‖Pside Sset (Ioc a b) (Ioc c₂ d₂) wB f g Yr Xr χ τ‖ ^ 2 ≤
      CB ^ 2 * (80 * (Q.totient : ℝ) * (T + U / (Q : ℝ)) * S₂)) ∧
    (∀ s, |s| ≤ x → ∑ χ : DChar Q, ∫ τ, wt T (s / 2) τ * ‖Pside Sset (Ioc a b) (Ioc c₂ d₂) wB f g Yr Xr χ τ‖ ^ 2 ≤
      CB ^ 2 * (304 * (T / x ^ 2) ^ 3 * (Q.totient : ℝ) * (T + U / (Q : ℝ)) * S₂) +
      ρ ^ 2 * (80 * (Q.totient : ℝ) * (T + U / (Q : ℝ)) * S₂) + CB ^ 2 * KM ^ 2 * KN) := by
  set U_nat : ℕ := 4 * M₁ * M₂ with hU_nat; set U : ℝ := (U_nat : ℝ) with hU
  set S₂ : ℝ := K ^ 4 * (C31 * U * Real.log U ^ 3)
  have hI1 : ∀ m ∈ Ioc a b, 0 < m := fun m hm => by have := (mem_Ioc.mp hm).1; omega
  have hI2 : ∀ n ∈ Ioc c₂ d₂, 0 < n := fun n hn => by have := (mem_Ioc.mp hn).1; omega
  have hUI : ∀ m ∈ Ioc a b, ∀ n ∈ Ioc c₂ d₂, 1 ≤ m * n ∧ m * n ≤ U_nat := fun m hm n hn => by
    obtain ⟨hm1, hm2⟩ := mem_Ioc.mp hm; obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul (by omega) (by omega)
      _ = U_nat := by rw [hU_nat]; ring
  have hU1 : (1 : ℝ) ≤ U := by rw [hU]; exact_mod_cast (by rw [hU_nat]; nlinarith : 1 ≤ U_nat)
  have hU3 : (3 : ℝ) ≤ U := by
    have : (4 : ℝ) ≤ U := by rw [hU]; exact_mod_cast (by rw [hU_nat]; nlinarith : 4 ≤ U_nat)
    linarith
  have hS_bound : ∑ u ∈ Icc 1 ⌊U⌋₊, ‖conv (Ioc a b) (Ioc c₂ d₂) f g u‖ ^ 2 ≤ S₂ := by
    calc _ ≤ ∑ u ∈ Icc 1 ⌊U⌋₊, K ^ 4 * ((u.divisors.card : ℝ) ^ 2) :=
          sum_le_sum fun u hu => (pow_le_pow_left₀ (norm_nonneg _)
            (norm_conv_le (Ioc a b) (Ioc c₂ d₂) f g K hK hf hg u (mem_Icc.mp hu).1) 2).trans_eq (by ring)
      _ = K ^ 4 * ∑ u ∈ Icc 1 ⌊U⌋₊, ((u.divisors.card : ℝ) ^ 2) := by rw [Finset.mul_sum]
      _ ≤ S₂ := mul_le_mul_of_nonneg_left (hdiv U hU3) (by positivity)
  set Bs : DChar Q → ℝ → ℂ := fun χ τ => ∑ b' ∈ Sset, (wB b' * χ (b' : ZMod Q)) * (b' : ℂ) ^ (Complex.I * (τ : ℂ))
  set Ms : DChar Q → ℝ → ℂ := fun χ τ => ∑ m ∈ Ioc a b, (f m * χ (m : ZMod Q)) * (m : ℂ) ^ (Complex.I * (τ : ℂ))
  set Ns : DChar Q → ℝ → ℂ := fun χ τ => ∑ n ∈ Ioc c₂ d₂, (g n * χ (n : ZMod Q)) * (n : ℂ) ^ (Complex.I * (τ : ℂ))
  have hconv : ∀ χ τ, Ms χ τ * Ns χ τ = ∑ u ∈ Icc 1 ⌊U⌋₊, conv (Ioc a b) (Ioc c₂ d₂) f g u * χ (u : ZMod Q) *
        (u : ℂ) ^ (Complex.I * (τ : ℂ)) := fun χ τ => by
    dsimp only [U]; rw [Nat.floor_natCast]; exact conv_char_eq (Ioc a b) (Ioc c₂ d₂) f g U_nat hUI χ τ
  have hMV : ∀ s, ∑ χ : DChar Q, ∫ τ, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2 ≤
      80 * (Q.totient : ℝ) * (T + U / (Q : ℝ)) * S₂ := fun s => by
    have h113 := ((Conjectures.Goldbach.KcShiftLem113HybridMeanValue Q 0 0 U le_rfl hU1
      (conv (Ioc a b) (Ioc c₂ d₂) f g)).2 T (s / 2) hT).1
    simp_rw [hconv]; exact h113.trans (mul_le_mul_of_nonneg_left hS_bound (by positivity))
  have hTail : ∀ s, ∑ χ : DChar Q, ∫ τ in {τ | x ^ 2 < |τ - s / 2|}, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2 ≤
      304 * (T / x ^ 2) ^ 3 * (Q.totient : ℝ) * (T + U / (Q : ℝ)) * S₂ := fun s => by
    have h113 := ((Conjectures.Goldbach.KcShiftLem113HybridMeanValue Q 0 0 U le_rfl hU1
      (conv (Ioc a b) (Ioc c₂ d₂) f g)).2 T (s / 2) hT).2 (x ^ 2) hTx
    simp_rw [hconv]; exact h113.trans (mul_le_mul_of_nonneg_left hS_bound (by positivity))
  have hMNb : ∀ χ τ, ‖Ms χ τ * Ns χ τ‖ ≤
      (∑ m ∈ Ioc a b, ‖f m * χ (m : ZMod Q)‖) * ∑ n ∈ Ioc c₂ d₂, ‖g n * χ (n : ZMod Q)‖ := fun χ τ => by
    rw [norm_mul]
    exact mul_le_mul (norm_dpoly_le _ hI1 _ τ) (norm_dpoly_le _ hI2 _ τ) (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)
  have hPfac : ∀ χ τ, ‖Pside Sset (Ioc a b) (Ioc c₂ d₂) wB f g Yr Xr χ τ‖ = ‖Bs χ τ‖ * ‖Ms χ τ * Ns χ τ‖ :=
    fun χ τ => norm_P3 Sset (Ioc a b) (Ioc c₂ d₂) hSpos hI1 hI2 _ _ _ hYr hXr τ
  refine ⟨fun s => ?_, fun s hs => ?_⟩
  · calc _ ≤ ∑ χ : DChar Q, CB ^ 2 * ∫ τ, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2 :=
          sum_le_sum fun χ _ => side_big_single hT s (Bs χ) (Ms χ) (Ns χ) _
            (continuous_dpoly _ hI1 _) (continuous_dpoly _ hI2 _) (hPfac χ) (hB χ) _ (hMNb χ)
      _ = CB ^ 2 * ∑ χ : DChar Q, ∫ τ, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hMV s) (by positivity)
  · calc _ ≤ ∑ χ : DChar Q, (CB ^ 2 * (∫ τ in {τ | x ^ 2 < |τ - s / 2|}, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2) +
            ρ ^ 2 * (∫ τ, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2) +
            CB ^ 2 * KM ^ 2 * (∫ τ in excSet x s ρ (Bs χ), ‖Ns χ τ‖ ^ 2)) :=
          sum_le_sum fun χ _ => side_split_single hT hCB hKM hρ hx s hs (Bs χ) (Ms χ) (Ns χ) _
            (continuous_dpoly _ hSpos _) (continuous_dpoly _ hI1 _) (continuous_dpoly _ hI2 _)
            (hPfac χ) (hB χ) _ (hMNb χ) (hM χ)
      _ = CB ^ 2 * (∑ χ : DChar Q, ∫ τ in {τ | x ^ 2 < |τ - s / 2|}, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2) +
          ρ ^ 2 * (∑ χ : DChar Q, ∫ τ, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2) +
          CB ^ 2 * KM ^ 2 * (∑ χ : DChar Q, ∫ τ in excSet x s ρ (Bs χ), ‖Ns χ τ‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := by
          have h1 := mul_le_mul_of_nonneg_left (hTail s) (sq_nonneg CB)
          have h2 := mul_le_mul_of_nonneg_left (hMV s) (sq_nonneg ρ)
          have h3 := mul_le_mul_of_nonneg_left (hLS s hs) (by positivity : (0 : ℝ) ≤ CB ^ 2 * KM ^ 2)
          linarith

/-! ## Section 4: `AYR` mark helpers and bridge to `KcShiftLem114FewCharacterFrequency` -/

private lemma AYR_mem {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {Y b : ℕ} :
    b ∈ AYR x N k lam Y ↔ (Y ≤ b ∧ b ≤ 4 * Y) ∧ InAR x N k lam b := by
  simp only [AYR, Finset.mem_filter, Finset.mem_Icc]

private lemma AYR_range {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {Y b : ℕ}
    (hb : b ∈ AYR x N k lam Y) : Y ≤ b ∧ b ≤ 4 * Y ∧ 0 < b := by
  have hb' := AYR_mem.mp hb; exact ⟨hb'.1.1, hb'.1.2, Nat.pos_of_ne_zero hb'.2.1.ne_zero⟩

private lemma AYR_subset_AY {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {Y : ℕ}
    (hpos : 0 < lam 1) (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    AYR x N k lam Y ⊆ AY x N k lam Y := fun b hb => by
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet x N k lam i) (markSet x N k lam j) :=
    fun i j hij => Finset.disjoint_left.mpr (markSet_disj hpos hsep i j hij)
  have hb' := AYR_mem.mp hb
  exact (AY_mem Y b).mpr ⟨hb'.1, ((inAR_iff_inA_coprime hdisj (Nat.pos_of_ne_zero hb'.2.1.ne_zero)).mp hb'.2).1⟩

private lemma card_AYR_le {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB0 : 0 < B₀) (hL1 : 1 < Real.log x) (Y : ℕ) :
    ((AYR x N k lam Y).card : ℝ) ≤ 4 * (Y : ℝ) * VmassR x N k lam := by
  have h1 : ∑ b ∈ AYR x N k lam Y, (1 : ℝ) / (b : ℝ) ≤ VmassR x N k lam :=
    KcFew.sum_inv_le (fun _ _ hij => markSetR_disjoint hF hB0 hL1 hij) (AYR x N k lam Y)
      (fun b hb => (AYR_mem.mp hb).2)
  have h2 : ((AYR x N k lam Y).card : ℝ) ≤ ∑ b ∈ AYR x N k lam Y, 4 * (Y : ℝ) / (b : ℝ) := by
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_le_sum fun b hb => ?_
    obtain ⟨_, hb2, hb0⟩ := AYR_range hb
    rw [le_div_iff₀ (by exact_mod_cast hb0), one_mul]; exact_mod_cast hb2
  calc ((AYR x N k lam Y).card : ℝ) ≤ ∑ b ∈ AYR x N k lam Y, 4 * (Y : ℝ) / (b : ℝ) := h2
    _ = 4 * (Y : ℝ) * ∑ b ∈ AYR x N k lam Y, (1 : ℝ) / (b : ℝ) := by
        rw [Finset.mul_sum]; exact sum_congr rfl fun b _ => by ring
    _ ≤ 4 * (Y : ℝ) * VmassR x N k lam := mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma VmassR_pos {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {Y : ℕ}
    (hne : (AYR x N k lam Y).Nonempty) : 0 < VmassR x N k lam := by
  obtain ⟨b, hb⟩ := hne
  have hAdm : KcFew.Adm (markSetR x N k lam) b := (AYR_mem.mp hb).2
  unfold VmassR
  exact Finset.prod_pos fun i _ =>
    Finset.sum_pos (fun ℓ hℓ => by have := (Finset.mem_filter.mp hℓ).2.1.pos; positivity)
      ⟨KcFew.sel (markSetR x N k lam) b i, (KcFew.sel_mem hAdm i).1⟩

private lemma norm_BsR_le {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB0 : 0 < B₀) (hL1 : 1 < Real.log x) (Y : ℕ)
    {Q : ℕ} (wB : ℕ → ℂ) (hw : ∀ b, ‖wB b‖ ≤ 1) (χ : DChar Q) (τ : ℝ) :
    ‖∑ b ∈ AYR x N k lam Y, (wB b * χ (b : ZMod Q)) * (b : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤
      4 * (Y : ℝ) * VmassR x N k lam := by
  refine le_trans (norm_sum_le _ _) (le_trans ?_ (card_AYR_le hF hB0 hL1 Y))
  rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine sum_le_sum fun b hb => ?_
  rw [norm_mul, norm_mul, norm_natCpowI (AYR_range hb).2.2, mul_one]
  exact (mul_le_mul (hw b) (DirichletCharacter.norm_le_one χ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem exc_bound_114 (θ₂ B D₁ : ℝ) (hθ : 0 < θ₂) (hθ1 : θ₂ < 1 / 2) (hB : 2 ≤ B)
    (k : ℕ) (hk : 1 ≤ k) (hD₁ : 0 < D₁) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ (N : ℤ), N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
      ∀ (lam : ℕ → ℝ) (Y : ℕ), Family x k lam B θ₂ → (AYR x N k lam Y).Nonempty →
      ∀ (Q : ℕ) [NeZero Q], 1 ≤ Q → (Q : ℝ) ≤ x →
      ∀ wB : ℕ → ℂ, (∀ b, ‖wB b‖ ≤ 1) → (∀ b, ¬ (Y ≤ b ∧ b ≤ 4 * Y) → wB b = 0) →
      ∀ s : ℝ, ∑ χ : DChar Q, volume.real (excSet x s (VmassR x N k lam * (Y : ℝ) * Real.log x ^ (-D₁))
        (fun τ => ∑ b ∈ AYR x N k lam Y, (wB b * χ (b : ZMod Q)) * (b : ℂ) ^ (Complex.I * (τ : ℂ)))) ≤
        x ^ ((6 * D₁ + 3 * (k : ℝ) + 4) / B) := by
  set θ' := (θ₂ + 1 / 2) / 2 with hθ'
  have hθ'0 : 0 < θ' := by rw [hθ']; linarith
  have hθ'1 : θ' < 1 / 2 := by rw [hθ']; linarith
  have hθθ' : θ₂ < θ' := by rw [hθ']; linarith
  obtain ⟨x₁, hx₁, hmeas⟩ := (Conjectures.Goldbach.KcShiftLem114FewCharacterFrequency θ' B hθ'0 hθ'1 hB k hk).2 D₁ hD₁
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set L₀ : ℝ := max (max ((k : ℝ) ^ (1 / (θ' - θ₂))) ((2 : ℝ) ^ (1 / (1 - θ₂)))) 3
  refine ⟨max x₁ (Real.exp L₀), le_trans hx₁ (le_max_left _ _), ?_⟩
  intro x hx N hN hNx lam Y hF hne Q _ hQ1 hQx wB hw hw0 s
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := by linarith [le_trans hx₁ hx1]
  set L := Real.log x with hLdef
  have hLL₀ : L₀ ≤ L := by rw [hLdef, Real.le_log_iff_exp_le hxpos]; exact le_trans (le_max_right _ _) hx
  have hL3 : 3 ≤ L := le_trans (le_max_right _ _) hLL₀
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hc2 : (k : ℝ) * L ^ θ₂ ≤ L ^ θ' :=
    rpow_gap' hθθ' hk0 hL1 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLL₀)
  have hc3 : 2 * L ^ θ₂ ≤ L := by
    have := rpow_gap' (a := θ₂) (b := 1) (K := 2) (by linarith) (by norm_num) hL1
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLL₀)
    rwa [Real.rpow_one] at this
  have hθle : L ^ θ₂ ≤ L ^ θ' := Real.rpow_le_rpow_of_exponent_le hL1 hθθ'.le
  have hlog : 0 < Real.log L := Real.log_pos (by linarith)
  have hpos : 0 < lam 1 := lt_of_lt_of_le (by positivity) hF.1
  have hsep := hF.2.2
  have hP : ∀ i : Fin k, KcFew.P k θ' x lam N i = markSetR x N k lam i := fun i => by
    ext ℓ; simp only [KcFew.P, markSetR, mem_filter, mem_Icc]
    constructor
    · rintro ⟨_, hp, h1, h2, hnd⟩
      refine ⟨⟨hp.one_lt.le, ?_⟩, hp, h1, h2, hnd⟩
      have h3 : (ℓ : ℝ) ≤ 5 * x := le_trans h2 (by
        rw [← Real.exp_log (by linarith : (0 : ℝ) < 5 * x)]
        have := lam_le_top hpos hsep i; have := Real.log_le_log hxpos (by linarith : x ≤ 5 * x)
        exact Real.exp_le_exp.mpr (by linarith [hF.2.1]))
      have := Nat.le_floor h3; omega
    · rintro ⟨_, hp, h1, h2, hnd⟩
      refine ⟨⟨hp.one_lt.le, Nat.le_floor (le_trans h2 (Real.exp_le_exp.mpr ?_))⟩, hp, h1, h2, hnd⟩
      linarith [lam_le_top hpos hsep i, hF.2.1]
  have hInA : ∀ a, KcFew.inA k θ' x lam N a ↔ InAR x N k lam a := fun a => by simp only [KcFew.inA, InAR, hP]
  have hV : KcFew.V k θ' x lam N = VmassR x N k lam := by simp only [KcFew.V, VmassR, hP]
  have hsubAY : AYR x N k lam Y ⊆ AY x N k lam Y := AYR_subset_AY hpos hsep
  have hbig : ∀ b ∈ AYR x N k lam Y, (b : ℝ) ≤ Real.exp (2 * L ^ θ') := fun b hb =>
    le_trans (AY_upper hpos hsep (hsubAY hb)) (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith [hF.2.1]))
  have hsub : AYR x N k lam Y ⊆ KcFew.Aset k θ' x lam N := fun b hb => by
    have hb' := AYR_mem.mp hb; simp only [KcFew.Aset, mem_filter, mem_Icc]
    exact ⟨⟨Nat.pos_of_ne_zero hb'.2.1.ne_zero, Nat.le_floor (hbig b hb)⟩, (hInA b).mpr hb'.2⟩
  obtain ⟨b₀, hb₀⟩ := hne; have hb₀' := AYR_mem.mp hb₀
  have hY0 : 0 < Y := by
    have : 1 < b₀ := by exact_mod_cast lt_of_le_of_lt (Real.one_le_exp hpos.le) (AY_lower hpos hsep hk (hsubAY hb₀))
    omega
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY0
  have hVpos := VmassR_pos ⟨b₀, hb₀⟩
  set g : ℕ → ℂ := fun b => ((b : ℂ) / (Y : ℂ)) * wB b with hg
  have hfam : KcFew.fam k B θ' x lam (Y : ℝ) g := by
    refine ⟨hF.1, le_trans hF.2.1 hθle, hsep, ?_, ?_, ?_, ?_⟩
    · have h1 := AY_lower hpos hsep hk (hsubAY hb₀)
      have h3 : L ^ B ≤ Real.exp (lam 1) := by rw [Real.rpow_def_of_pos hLpos, mul_comm]; exact Real.exp_le_exp.mpr hF.1
      have h4 : (b₀ : ℝ) ≤ 4 * Y := by exact_mod_cast hb₀'.1.2
      linarith
    · exact le_trans (by exact_mod_cast hb₀'.1.1)
        (le_trans (hbig b₀ hb₀) (Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg hLpos.le θ'])))
    · intro b; simp only [hg]
      by_cases hb : Y ≤ b ∧ b ≤ 4 * Y
      · rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
        have h1 : (b : ℝ) / Y ≤ 4 := (div_le_iff₀ hYR).mpr (by exact_mod_cast hb.2)
        nlinarith [hw b, norm_nonneg (wB b), show (0 : ℝ) ≤ (b : ℝ) / Y by positivity]
      · rw [hw0 b hb, mul_zero, norm_zero]; norm_num
    · intro b hb; simp only [hg]
      rw [hw0 b (fun h => hb ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩), mul_zero]
  have h4Y : (1 : ℝ) < 4 * Y := by
    have : (1 : ℝ) ≤ Y := by exact_mod_cast hY0
    linarith
  have hQx2 : (1 : ℝ) ≤ (Q : ℝ) * x ^ 2 := by
    have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
    nlinarith [le_trans hx₁ hx1]
  obtain ⟨n₁, hn₁, hn₂⟩ := exists_nat_pow_near hQx2 h4Y
  have hm := hmeas x hx1 N hN hNx lam (Y : ℝ) g hfam Q hQ1 hQx 1 n₁ hn₁ hn₂
    (s / 2 - x ^ 2) (2 * x ^ 2) (by positivity) (by nlinarith)
  refine le_trans (le_of_eq ?_) hm
  refine sum_congr rfl fun χ _ => ?_
  rw [mul_one]
  change volume.real (excSet _ _ _ _) =
    KcFew.meas k θ' x lam N g Q χ (Real.log x ^ (-D₁)) (s / 2 - x ^ 2) (2 * x ^ 2)
  unfold KcFew.meas excSet
  congr 1; rw [show s / 2 - x ^ 2 + 2 * x ^ 2 = s / 2 + x ^ 2 by ring]
  congr 1; ext τ; simp only [Set.mem_ofPred_eq]
  have hBg : KcFew.Bg k θ' x lam N g Q χ τ =
      (1 / ((VmassR x N k lam * (Y : ℝ) : ℝ) : ℂ)) *
        ∑ b ∈ AYR x N k lam Y, (wB b * χ (b : ZMod Q)) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) := by
    unfold KcFew.Bg; rw [hV]
    have hsum : ∑ b ∈ KcFew.Aset k θ' x lam N, g b * χ (b : ZMod Q) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) / (b : ℂ) =
        (1 / (Y : ℂ)) * ∑ b ∈ AYR x N k lam Y, (wB b * χ (b : ZMod Q)) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) := by
      rw [Finset.mul_sum]
      calc _ = ∑ b ∈ AYR x N k lam Y, g b * χ (b : ZMod Q) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) / (b : ℂ) := by
            symm; refine Finset.sum_subset hsub fun b hb hbn => ?_
            have hb' : b ∈ Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ'))) ∧
                KcFew.inA k θ' x lam N b := by simpa only [KcFew.Aset, mem_filter] using hb
            have : ¬ (Y ≤ b ∧ b ≤ 4 * Y) := fun h => hbn (AYR_mem.mpr ⟨h, (hInA b).mp hb'.2⟩)
            dsimp only [g]; rw [hw0 b this]; simp
        _ = _ := sum_congr rfl fun b hb => by
            have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast (AYR_range hb).2.2.ne'
            have hYC : (Y : ℂ) ≠ 0 := by exact_mod_cast hY0.ne'
            simp only [hg]; field_simp
    rw [hsum]; push_cast; field_simp
  rw [hBg, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

/-! ## Section 5: Pointwise arithmetic bookkeeping -/

private lemma mul4_le {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ}
    (ha0 : 0 ≤ a₁) (ha : a₁ ≤ a₂) (hb0 : 0 ≤ b₁) (hb : b₁ ≤ b₂)
    (hc0 : 0 ≤ c₁) (hc : c₁ ≤ c₂) (hd0 : 0 ≤ d₁) (hd : d₁ ≤ d₂) :
    a₁ * b₁ * c₁ * d₁ ≤ a₂ * b₂ * c₂ * d₂ := by
  have h1 := mul_le_mul ha hb hb0 (ha0.trans ha)
  have h2 := mul_le_mul h1 hc hc0 (mul_nonneg (ha0.trans ha) (hb0.trans hb))
  exact mul_le_mul h2 hd hd0 (mul_nonneg (mul_nonneg (ha0.trans ha) (hb0.trans hb)) (hc0.trans hc))

private lemma arith_terms_14 {L x V Y Xr Na q φQ Λ C A₀ E C31 U S : ℝ}
    (hL : 1 ≤ L) (hx : 1 ≤ x) (hXr0 : 0 < Xr) (hXx : Xr ≤ x)
    (hNa : 1 ≤ Na) (hq : 1 ≤ q) (hφQ : 0 < φQ)
    (hΛ1 : 1 ≤ Λ) (hΛ : Λ ≤ 3 * L ^ A₀) (hA0 : 1 < A₀) (hC31 : 0 ≤ C31)
    (hbig : L ^ (E + 10 * A₀ + 4 * C + 4) ≤ x)
    (hU : U = 4 * Xr) (hS0 : 0 ≤ S) (hSb : S ≤ 32 * C31 * (L ^ C) ^ 4 * L ^ 3 * Xr) :
    let T := Λ * (Xr / Na) / 2; let Q := Na * q; let CB := 4 * Y * V
    let W := V ^ 2 * Y ^ 2 * Xr; let ltgt := L ^ (-E - 5 * A₀)
    φQ⁻¹ * (Na / Xr) * (CB ^ 2 * (304 * (T / x ^ 2) ^ 3 * φQ * (T + U / Q) * S)) * Λ ≤
      56033280 * C31 * W * ltgt ∧
    φQ⁻¹ * (Na / Xr) * (2 * (Λ / x) ^ 2 * (CB ^ 2 * (80 * φQ * (T + U / Q) * S))) * Λ ≤
      33177600 * C31 * W * ltgt := by
  intro T Q CB W ltgt
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hNa0 : 0 < Na := by linarith
  have hq0 : 0 < q := by linarith
  set lA := L ^ A₀; set lC := L ^ C
  have hlA1 : 1 ≤ lA := Real.one_le_rpow hL (by linarith)
  have hltgt0 : 0 < ltgt := Real.rpow_pos_of_pos hL0 _
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  have hT0 : 0 ≤ T := by dsimp only [T]; positivity
  have hrat : (T + U / Q) / (Xr / Na) ≤ 15 * lA := by
    rw [show (T + U / Q) / (Xr / Na) = Λ / 2 + 4 / q by dsimp only [T, Q]; rw [hU]; field_simp]
    have : 4 / q ≤ 4 := (div_le_iff₀ hq0).mpr (by linarith)
    linarith [hΛ, hlA1]
  have hrat0 : 0 ≤ (T + U / Q) / (Xr / Na) :=
    div_nonneg (add_nonneg hT0 (div_nonneg hU0 (by dsimp only [Q]; positivity))) (div_nonneg hXr0.le hNa0.le)
  have hTx : T / x ^ 2 ≤ 2 * lA / x := by
    have h1 : Λ * (Xr / Na) ≤ (3 * lA) * x := mul_le_mul hΛ (le_trans (div_le_self hXr0.le hNa) hXx) (by positivity) (by positivity)
    have hTle : T ≤ 2 * lA * x := by dsimp only [T]; linarith only [h1, show (0 : ℝ) ≤ lA * x by positivity]
    rw [div_le_div_iff₀ (by positivity) hx0]; nlinarith only [hTle, hx0]
  have hTx3 : (T / x ^ 2) ^ 3 ≤ 8 * lA ^ 3 / x ^ 3 :=
    (pow_le_pow_left₀ (by dsimp only [T]; positivity) hTx 3).trans_eq (by ring)
  have hpoly_x : lA ^ 5 * lC ^ 4 * L ^ 3 ≤ x * ltgt := by
    have h1 : lA ^ 5 * lC ^ 4 * L ^ 3 = L ^ (E + 10 * A₀ + 4 * C + 3) * ltgt := by
      dsimp only [lA, lC, ltgt]; rw [rp_pow hL0, rp_pow hL0, rp_nat, rp_mul hL0, rp_mul hL0, rp_mul hL0]
      congr 1; push_cast; ring
    rw [h1]; exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hL (by linarith)).trans hbig) hltgt0.le
  have hx_div2 : lA ^ 4 * lC ^ 4 * L ^ 3 / x ^ 2 ≤ ltgt := by
    have h45 : lA ^ 4 ≤ lA ^ 5 := pow_le_pow_right₀ hlA1 (by norm_num)
    have hnum : lA ^ 4 * lC ^ 4 * L ^ 3 ≤ x * ltgt := le_trans (by gcongr) hpoly_x
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hnum, mul_le_mul_of_nonneg_right (le_self_pow₀ hx (by norm_num) : x ≤ x ^ 2) hltgt0.le]
  have hx_div3 : lA ^ 5 * lC ^ 4 * L ^ 3 / x ^ 3 ≤ ltgt := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hpoly_x, mul_le_mul_of_nonneg_right (le_self_pow₀ hx (by norm_num) : x ≤ x ^ 3) hltgt0.le]
  have hcancel : ∀ a b z : ℝ, φQ⁻¹ * (Na / Xr) * (a * (b * φQ * z * S)) * Λ = a * b * (z / (Xr / Na)) * S * Λ :=
    fun a b z => by field_simp [hφQ.ne', hXr0.ne', hNa0.ne']
  constructor
  · rw [hcancel (CB ^ 2) (304 * (T / x ^ 2) ^ 3) (T + U / Q)]
    have hstep := mul4_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 304) (pow_nonneg (div_nonneg hT0 (sq_nonneg x)) 3))
      (mul_le_mul_of_nonneg_left hTx3 (by norm_num : (0 : ℝ) ≤ 304)) hrat0 hrat hS0 hSb (by linarith) hΛ
    calc CB ^ 2 * (304 * (T / x ^ 2) ^ 3) * ((T + U / Q) / (Xr / Na)) * S * Λ
        = CB ^ 2 * ((304 * (T / x ^ 2) ^ 3) * ((T + U / Q) / (Xr / Na)) * S * Λ) := by ring
      _ ≤ CB ^ 2 * ((304 * (8 * lA ^ 3 / x ^ 3)) * (15 * lA) * (32 * C31 * lC ^ 4 * L ^ 3 * Xr) * (3 * lA)) :=
          mul_le_mul_of_nonneg_left hstep (sq_nonneg CB)
      _ = 56033280 * C31 * W * (lA ^ 5 * lC ^ 4 * L ^ 3 / x ^ 3) := by dsimp only [CB, W]; ring
      _ ≤ 56033280 * C31 * W * ltgt := mul_le_mul_of_nonneg_left hx_div3 (by positivity)
  · have hΛx2 : (Λ / x) ^ 2 ≤ 9 * lA ^ 2 / x ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ (by linarith) hΛ 2).trans_eq (by ring)) (sq_nonneg x)
    have hstep := mul4_le (sq_nonneg _) hΛx2 hrat0 hrat hS0 hSb (by linarith) hΛ
    have he : φQ⁻¹ * (Na / Xr) * (2 * (Λ / x) ^ 2 * (CB ^ 2 * (80 * φQ * (T + U / Q) * S))) * Λ =
        (160 * CB ^ 2) * ((Λ / x) ^ 2 * ((T + U / Q) / (Xr / Na)) * S * Λ) := by
      have h1 := hcancel (2 * (Λ / x) ^ 2 * CB ^ 2) 80 (T + U / Q)
      calc _ = φQ⁻¹ * (Na / Xr) * ((2 * (Λ / x) ^ 2 * CB ^ 2) * (80 * φQ * (T + U / Q) * S)) * Λ := by ring
        _ = 2 * (Λ / x) ^ 2 * CB ^ 2 * 80 * ((T + U / Q) / (Xr / Na)) * S * Λ := h1
        _ = _ := by ring
    rw [he]
    calc _ ≤ (160 * CB ^ 2) * ((9 * lA ^ 2 / x ^ 2) * (15 * lA) * (32 * C31 * lC ^ 4 * L ^ 3 * Xr) * (3 * lA)) :=
          mul_le_mul_of_nonneg_left hstep (mul_nonneg (by norm_num) (sq_nonneg CB))
      _ = 33177600 * C31 * W * (lA ^ 4 * lC ^ 4 * L ^ 3 / x ^ 2) := by dsimp only [CB, W]; ring
      _ ≤ 33177600 * C31 * W * ltgt := mul_le_mul_of_nonneg_left hx_div2 (by positivity)

private lemma arith_terms_23 {L V Y Xr M₁ M₂ Na q φQ Λ C A₀ A₁ D₁ E C31 C8 U S : ℝ}
    (hL : 1 ≤ L) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hXr : Xr = M₁ * M₂)
    (hNa : 1 ≤ Na) (hq : 1 ≤ q) (hφQ : 0 < φQ) (hNφ : Na / φQ ≤ 3 * L)
    (hΛ1 : 1 ≤ Λ) (hΛ : Λ ≤ 3 * L ^ A₀) (hA0 : 1 < A₀) (hC : 0 < C) (hE : 0 < E)
    (hC31 : 0 ≤ C31) (hC8 : 0 ≤ C8)
    (h2D1 : 2 * D₁ = E + 11 * A₀ + 4 * C + 4) (hA1 : A₁ = E + 19 * A₀ + 4 * C + 11)
    (hU : U = 4 * Xr) (hS0 : 0 ≤ S) (hSb : S ≤ 32 * C31 * (L ^ C) ^ 4 * L ^ 3 * Xr) :
    let T := Λ * (Xr / Na) / 2; let Q := Na * q; let CB := 4 * Y * V
    let ρ := V * Y * L ^ (-D₁); let KM := M₁ * L ^ (-A₁); let KN := C8 * M₂ * L * (M₂ * (L ^ C) ^ 2)
    let W := V ^ 2 * Y ^ 2 * Xr; let ltgt := L ^ (-E - 5 * A₀)
    φQ⁻¹ * (Na / Xr) * (ρ ^ 2 * (80 * φQ * (T + U / Q) * S)) * Λ ≤ 115200 * C31 * W * ltgt ∧
    φQ⁻¹ * (Na / Xr) * (CB ^ 2 * KM ^ 2 * KN) * Λ ≤ 144 * C8 * W * ltgt := by
  intro T Q CB ρ KM KN W ltgt
  have hL0 : 0 < L := by linarith
  have hXr0 : 0 < Xr := by rw [hXr]; positivity
  have hNa0 : 0 < Na := by linarith
  have hq0 : 0 < q := by linarith
  set lA := L ^ A₀; set lC := L ^ C
  have hlA1 : 1 ≤ lA := Real.one_le_rpow hL (by linarith)
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  have hT0 : 0 ≤ T := by dsimp only [T]; positivity
  have hW0 : 0 ≤ W := by dsimp only [W]; positivity
  have hrat : (T + U / Q) / (Xr / Na) ≤ 15 * lA := by
    rw [show (T + U / Q) / (Xr / Na) = Λ / 2 + 4 / q by dsimp only [T, Q]; rw [hU]; field_simp]
    have : 4 / q ≤ 4 := (div_le_iff₀ hq0).mpr (by linarith)
    linarith [hΛ, hlA1]
  have hrat0 : 0 ≤ (T + U / Q) / (Xr / Na) :=
    div_nonneg (add_nonneg hT0 (div_nonneg hU0 (by dsimp only [Q]; positivity))) (div_nonneg hXr0.le hNa0.le)
  constructor
  · have hexp2 : (L ^ (-D₁)) ^ 2 * lA ^ 2 * lC ^ 4 * L ^ 3 ≤ ltgt := by
      dsimp only [lA, lC, ltgt]; rw [rp_pow hL0, rp_pow hL0, rp_pow hL0, rp_nat, rp_mul hL0, rp_mul hL0, rp_mul hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL (by push_cast; linarith)
    rw [show φQ⁻¹ * (Na / Xr) * (ρ ^ 2 * (80 * φQ * (T + U / Q) * S)) * Λ =
        ρ ^ 2 * (80 * ((T + U / Q) / (Xr / Na)) * S * Λ) by field_simp [hφQ.ne', hXr0.ne', hNa0.ne']]
    have hstep := mul4_le (by norm_num) (le_rfl : (80 : ℝ) ≤ 80) hrat0 hrat hS0 hSb (by linarith) hΛ
    calc _ ≤ ρ ^ 2 * (80 * (15 * lA) * (32 * C31 * lC ^ 4 * L ^ 3 * Xr) * (3 * lA)) :=
          mul_le_mul_of_nonneg_left hstep (sq_nonneg ρ)
      _ = 115200 * C31 * W * ((L ^ (-D₁)) ^ 2 * lA ^ 2 * lC ^ 4 * L ^ 3) := by dsimp only [ρ, W]; ring
      _ ≤ 115200 * C31 * W * ltgt := mul_le_mul_of_nonneg_left hexp2 (by positivity)
  · have hexp3 : (L ^ (-A₁)) ^ 2 * lC ^ 2 * L ^ 2 * lA ≤ ltgt := by
      dsimp only [lA, lC, ltgt]; rw [rp_pow hL0, rp_pow hL0, rp_nat, rp_mul hL0, rp_mul hL0, rp_mul hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL (by push_cast; linarith)
    have he : φQ⁻¹ * (Na / Xr) * (CB ^ 2 * KM ^ 2 * KN) * Λ =
        16 * C8 * W * ((L ^ (-A₁)) ^ 2 * lC ^ 2 * L) * ((Na / φQ) * Λ) := by
      dsimp only [CB, KM, KN, W, lC]; rw [hXr]
      have hM10 : M₁ ≠ 0 := by linarith
      have hM20 : M₂ ≠ 0 := by linarith
      field_simp [hφQ.ne', hM10, hM20]; ring
    rw [he]
    have hpre : 0 ≤ 16 * C8 * W * ((L ^ (-A₁)) ^ 2 * lC ^ 2 * L) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC8) hW0)
        (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hL0.le)
    calc _ ≤ 16 * C8 * W * ((L ^ (-A₁)) ^ 2 * lC ^ 2 * L) * ((3 * L) * (3 * lA)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hNφ hΛ (by linarith) (by linarith)) hpre
      _ = 144 * C8 * W * ((L ^ (-A₁)) ^ 2 * lC ^ 2 * L ^ 2 * lA) := by ring
      _ ≤ 144 * C8 * W * ltgt := mul_le_mul_of_nonneg_left hexp3 (by positivity)

private lemma arith_point_127 {L x V Y Xr M₁ M₂ Na q φQ Λ C A₀ A₁ D₁ E C31 C8 Cρ U S : ℝ}
    (hL : 1 ≤ L) (hx : 1 ≤ x) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hXr : Xr = M₁ * M₂) (hXx : Xr ≤ x) (hNa : 1 ≤ Na) (hq : 1 ≤ q) (hφQ : 0 < φQ)
    (hNφ : Na / φQ ≤ 3 * L) (hΛ1 : 1 ≤ Λ) (hΛ : Λ ≤ 3 * L ^ A₀)
    (hA0 : 1 < A₀) (hC : 0 < C) (hE : 0 < E) (hC31 : 0 ≤ C31) (hC8 : 0 ≤ C8) (hCρ : 0 ≤ Cρ)
    (h2D1 : 2 * D₁ = E + 11 * A₀ + 4 * C + 4) (hA1 : A₁ = E + 19 * A₀ + 4 * C + 11)
    (hbig : L ^ (E + 10 * A₀ + 4 * C + 4) ≤ x) (hU : U = 4 * Xr) (hlogU : Real.log U ≤ 2 * L)
    (hS : S = (L ^ C) ^ 4 * (C31 * U * Real.log U ^ 3)) :
    (φQ)⁻¹ * (Cρ / (Xr / Na) *
      (((4 * Y * V) ^ 2 * (304 * ((Λ * (Xr / Na) / 2) / x ^ 2) ^ 3 * φQ * (Λ * (Xr / Na) / 2 + U / (Na * q)) * S) +
        (V * Y * L ^ (-D₁)) ^ 2 * (80 * φQ * (Λ * (Xr / Na) / 2 + U / (Na * q)) * S) +
        (4 * Y * V) ^ 2 * (M₁ * L ^ (-A₁)) ^ 2 * (C8 * M₂ * L * (M₂ * (L ^ C) ^ 2)) +
        2 * (Λ / x) ^ 2 * ((4 * Y * V) ^ 2 * (80 * φQ * (Λ * (Xr / Na) / 2 + U / (Na * q)) * S))) *
        (Λ * Real.pi))) ≤
      ((89326080 * C31 + 144 * C8) * Cρ * Real.pi) * V ^ 2 * Y ^ 2 * Xr * L ^ (-E - 5 * A₀) := by
  have hL0 : 0 < L := by linarith
  have hXr0 : 0 < Xr := by rw [hXr]; positivity
  have hNa0 : 0 < Na := by linarith
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg (by rw [hU, hXr]; nlinarith only [hM₁, hM₂])
  have hS0 : 0 ≤ S := by
    rw [hS]; exact mul_nonneg (pow_nonneg (Real.rpow_nonneg hL0.le _) 4)
      (mul_nonneg (mul_nonneg hC31 hU0) (pow_nonneg hlogU0 3))
  have hSb : S ≤ 32 * C31 * (L ^ C) ^ 4 * L ^ 3 * Xr := by
    rw [hS]
    have hlog3 : Real.log U ^ 3 ≤ 8 * L ^ 3 := (pow_le_pow_left₀ hlogU0 hlogU 3).trans_eq (by ring)
    calc (L ^ C) ^ 4 * (C31 * U * Real.log U ^ 3)
        ≤ (L ^ C) ^ 4 * (C31 * U * (8 * L ^ 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog3 (mul_nonneg hC31 hU0))
            (pow_nonneg (Real.rpow_nonneg hL0.le _) 4)
      _ = 32 * C31 * (L ^ C) ^ 4 * L ^ 3 * Xr := by rw [hU]; ring
  rw [show ∀ a1 a2 a3 a4 : ℝ, φQ⁻¹ * (Cρ / (Xr / Na) * ((a1 + a2 + a3 + a4) * (Λ * Real.pi))) =
      Cρ * Real.pi * (φQ⁻¹ * (Na / Xr) * a1 * Λ + φQ⁻¹ * (Na / Xr) * a2 * Λ +
        φQ⁻¹ * (Na / Xr) * a3 * Λ + φQ⁻¹ * (Na / Xr) * a4 * Λ) from
    fun a1 a2 a3 a4 => by field_simp [hφQ.ne', hXr0.ne', hNa0.ne']]
  obtain ⟨ht1, ht4⟩ := arith_terms_14 (V := V) (Y := Y) hL hx hXr0 hXx hNa hq hφQ hΛ1 hΛ hA0 hC31 hbig hU hS0 hSb
  obtain ⟨ht2, ht3⟩ := arith_terms_23 (V := V) (Y := Y) hL hM₁ hM₂ hXr hNa hq hφQ hNφ hΛ1 hΛ hA0 hC hE hC31 hC8 h2D1 hA1 hU hS0 hSb
  calc Cρ * Real.pi * _ ≤ Cρ * Real.pi * ((89326080 * C31 + 144 * C8) * (V ^ 2 * Y ^ 2 * Xr) * L ^ (-E - 5 * A₀)) :=
        mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2, ht3, ht4]) (by positivity)
    _ = _ := by ring

/-! ## Section 6: Support helpers, pointwise major-arc bound, and `prop33_127` -/

private lemma coprime_of_rough {m N_abs q : ℕ} {B : ℝ} (hq : 0 < q) (hqB : (q : ℝ) < B)
    (hcopN : Nat.Coprime m N_abs) (hrough : m = 1 ∨ B < (m.minFac : ℝ)) :
    Nat.Coprime m (N_abs * q) := by
  refine hcopN.mul_right ?_
  rcases hrough with rfl | h1; · exact Nat.coprime_one_left _
  · refine Nat.coprime_of_dvd fun p hp hpm hpq => ?_
    have : ((m.minFac : ℕ) : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Nat.minFac_le_of_dvd hp.two_le hpm).trans (Nat.le_of_dvd hq hpq)
    linarith

private lemma norm_Pside_le (S I₁ I₂ : Finset ℕ) (wB f g : ℕ → ℂ) {Yr Xr : ℝ}
    (hYr : 0 < Yr) (hXr : 0 < Xr)
    (hS : ∀ b' ∈ S, 0 < b') (h₁ : ∀ m ∈ I₁, 0 < m) (h₂ : ∀ n ∈ I₂, 0 < n)
    {Q : ℕ} (χ : DChar Q) (τ : ℝ) :
    ‖Pside S I₁ I₂ wB f g Yr Xr χ τ‖ ≤ ∑ b' ∈ S, ∑ m ∈ I₁, ∑ n ∈ I₂, ‖wB b'‖ * ‖f m‖ * ‖g n‖ := by
  refine (norm_P3_le S I₁ I₂ _ _ _ hYr hXr hS h₁ h₂ τ).trans ?_
  refine sum_le_sum fun b' _ => sum_le_sum fun m _ => sum_le_sum fun n _ => ?_
  simp only [norm_mul]
  exact mul_le_mul (mul_le_mul
    (mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _))
    (mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)) (by positivity) (norm_nonneg _))
    (mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)) (by positivity) (by positivity)

private lemma dpoly_prod_eq (I : Finset ℕ) (α : ℕ → ℂ) {Q₁ qC : ℕ} [NeZero Q₁] [NeZero qC]
    (χ : DChar Q₁) (ω : DChar qC) (τ : ℝ) :
    (∑ m ∈ I, (α m * ω (m : ZMod qC)) * χ (m : ZMod Q₁) * (m : ℂ) ^ (Complex.I * (τ : ℂ))) =
      ∑ m ∈ I, α m * (mulCharProd χ ω) (m : ZMod (Q₁ * qC)) * (m : ℂ) ^ (Complex.I * (τ : ℂ)) :=
  sum_congr rfl fun m _ => by rw [mulCharProd_natCast]; ring

private lemma star_dpoly_prod (I : Finset ℕ) (hI : ∀ n ∈ I, 0 < n) (α : ℕ → ℂ)
    {Q₁ qC : ℕ} [NeZero Q₁] [NeZero qC] (χ : DChar Q₁) (ω : DChar qC) (τ : ℝ) :
    ‖∑ m ∈ I, (star (α m) * ω⁻¹ (m : ZMod qC)) * χ (m : ZMod Q₁) * (m : ℂ) ^ (Complex.I * (τ : ℂ))‖ =
      ‖∑ m ∈ I, α m * (mulCharProd χ⁻¹ ω) (m : ZMod (Q₁ * qC)) * (m : ℂ) ^ (Complex.I * ((-τ : ℝ) : ℂ))‖ := by
  rw [← norm_star, star_sum]
  refine congr_arg norm (sum_congr rfl fun m hm => ?_)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hI m hm
  rw [star_mul, star_mul, star_mul, star_star, MulChar.star_apply', MulChar.star_apply', inv_inv,
    mulCharProd_natCast]
  have := star_cpowI hm0 τ; simp only [Complex.ofReal_natCast] at this; rw [this]; ring

private lemma prop33_127_pointwise
    {θ₂ ζ C E A₀ A₁ D₁ B₀ ε Cρ C31 C8 x : ℝ} {k M₁ M₂ a b c₂ d₂ Y : ℕ} {N : ℤ}
    {η ψ : ℝ → ℝ} {lam : ℕ → ℝ} {α βc h : ℕ → ℂ}
    (hA0gt1 : 1 < A₀) (hC0 : 0 < C) (hE0 : 0 < E) (hB0pos : 0 < B₀) (he0 : 0 < ε)
    (h2D1 : 2 * D₁ = E + 11 * A₀ + 4 * C + 4) (hA1_eq : A₁ = E + 19 * A₀ + 4 * C + 11)
    (hexpo : (6 * D₁ + 3 * (k : ℝ) + 4) / B₀ ≤ ε ^ 3 / 600)
    (hCρ : 0 < Cρ) (hC31 : 0 < C31) (hC8 : 0 < C8)
    (h41 : ∀ Ξ : ℝ, 10 ≤ |Ξ| → ∀ lamv : ℝ, ∃ F : ℝ × ℝ → ℂ,
      Continuous F ∧ Integrable F volume ∧
      (∀ w w' : ℝ, 0 < w → 0 < w' →
        ((ψ (Ξ * (w - w')) * rhoF w * rhoF w' : ℝ) : ℂ) * ee (lamv * Ξ * (w - w')) =
          ∫ p : ℝ × ℝ, F p * ((w : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) *
            ((w' : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ))) ∧
      (∀ τ₁ τ₂ : ℝ, ‖F (τ₁, τ₂)‖ ≤
        Cρ / |Ξ| * ((1 + |τ₁ + τ₂| / (1 + |lamv|)) ^ 4)⁻¹ *
          ((1 + |τ₁ - τ₂| / ((1 + |lamv|) * |Ξ|)) ^ 4)⁻¹))
    (hdiv : ∀ y : ℝ, 3 ≤ y → ∑ u ∈ Icc 1 ⌊y⌋₊, ((u.divisors.card : ℝ) ^ 2) ≤ C31 * y * Real.log y ^ 3)
    (hη : IsBump η) (hx10000 : 10000 ≤ x) (hL3 : 3 ≤ Real.log x) (hN : N ≠ 0)
    (hFam : Family x k lam B₀ θ₂) (hM₁1 : 1 ≤ M₁) (hM₂1 : 1 ≤ M₂) (hM₂x_le : (M₂ : ℝ) ≤ x)
    (hXx : (M₁ : ℝ) * (M₂ : ℝ) ≤ x) (haM : M₁ ≤ a) (hbM : b ≤ 2 * M₁)
    (hcM : M₂ ≤ c₂) (hcd : c₂ ≤ d₂) (hdM : d₂ ≤ 2 * M₂)
    (hαK : ∀ m, ‖α m‖ ≤ Real.log x ^ C) (hβK : ∀ n, ‖βc n‖ ≤ Real.log x ^ C)
    (hαsupp : ∀ m, ¬ (M₁ < m ∧ m ≤ 2 * M₁ ∧ (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧
      Nat.Coprime m N.natAbs) → α m = 0)
    (hβcop : ∀ n, βc n ≠ 0 → Nat.Coprime n N.natAbs)
    (hMs : CondMStarR x N A₀ A₁ M₁ α) (hh : ∀ a', ‖h a'‖ ≤ 1)
    (hY : 1 ≤ Y) (hne : (AYR x N k lam Y).Nonempty)
    (hLA_exp1 : Real.log x ^ A₀ < Real.exp (lam 1))
    (hlamζ : Real.exp (lam 1) ≤ Real.exp (Real.log x ^ ζ))
    (hΞ10 : 10 ≤ ((M₁ * M₂ : ℕ) : ℝ) / (N.natAbs : ℝ))
    (hbig_x : Real.log x ^ (E + 10 * A₀ + 4 * C + 4) ≤ x) (h3LA : 3 * Real.log x ^ A₀ ≤ x)
    (hQε_bd : (N.natAbs : ℝ) * Real.log x ^ A₀ * x ^ ε ≤ (M₂ : ℝ))
    (hexc : ∀ (Q₁ : ℕ) [NeZero Q₁], 1 ≤ Q₁ → (Q₁ : ℝ) ≤ x →
      ∀ wB : ℕ → ℂ, (∀ b', ‖wB b'‖ ≤ 1) → (∀ b', ¬ (Y ≤ b' ∧ b' ≤ 4 * Y) → wB b' = 0) →
      ∀ s : ℝ, ∑ χ : DChar Q₁, volume.real (excSet x s (VmassR x N k lam * (Y : ℝ) * Real.log x ^ (-D₁))
          (fun τ => ∑ b' ∈ AYR x N k lam Y, (wB b' * χ (b' : ZMod Q₁)) * (b' : ℂ) ^ (Complex.I * (τ : ℂ)))) ≤
        x ^ ((6 * D₁ + 3 * (k : ℝ) + 4) / B₀))
    (h115 : ∀ (Q₁ : ℕ) [NeZero Q₁], 1 ≤ Q₁ → (Q₁ : ℝ) * x ^ ε ≤ (M₂ : ℝ) →
      ∀ T₀ : ℝ, ∀ T : DChar Q₁ → Set ℝ, (∀ χ, MeasurableSet (T χ)) →
        (∀ χ, T χ ⊆ Set.Icc T₀ (T₀ + 5 * x ^ 2)) →
        (∑ χ : DChar Q₁, volume.real (T χ)) ≤ x ^ (ε ^ 3 / 600) →
      ∀ g : ℕ → ℂ, ∑ χ : DChar Q₁, ∫ τ in T χ,
        ‖∑ n ∈ Ioc c₂ d₂, g n * χ (n : ZMod Q₁) * (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 ≤
        C8 * (M₂ : ℝ) * Real.log x * ∑ n ∈ Ioc c₂ d₂, ‖g n‖ ^ 2) :
    ∀ ϑ ∈ majorArcs (Real.log x) A₀ Y,
      ‖GθR x N k lam η ψ h (Ioc a b) (Ioc c₂ d₂) α βc Y ϑ‖ ≤
        ((89326080 * C31 + 144 * C8) * Cρ * Real.pi) *
          VmassR x N k lam ^ 2 * (Y : ℝ) ^ 2 * ((M₁ * M₂ : ℕ) : ℝ) * Real.log x ^ (-E - 3 * A₀) := by
  intro ϑ hϑ
  set L := Real.log x with hL
  have hx0 : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL1lt : 1 < L := by linarith
  have hL0 : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hpos : 0 < lam 1 := lt_of_lt_of_le (by positivity) hFam.1
  have hsep := hFam.2.2
  set Na : ℝ := (N.natAbs : ℝ) with hNa
  have hNa1 : 1 ≤ Na := by rw [hNa]; exact_mod_cast Int.natAbs_pos.mpr hN
  have hM₁r : (1 : ℝ) ≤ M₁ := by exact_mod_cast hM₁1
  have hM₂r : (1 : ℝ) ≤ M₂ := by exact_mod_cast hM₂1
  set Xr : ℝ := ((M₁ * M₂ : ℕ) : ℝ) with hXr
  have hXr' : Xr = (M₁ : ℝ) * (M₂ : ℝ) := by rw [hXr]; push_cast; ring
  have hXr0 : 0 < Xr := by rw [hXr']; positivity
  have hXrx : Xr ≤ x := by rw [hXr']; exact hXx
  have hYr0 : (0 : ℝ) < Y := by exact_mod_cast hY
  set V := VmassR x N k lam
  have hV0 : 0 ≤ V := le_of_lt (VmassR_pos hne)
  have hΞa : Xr / Na = |Xr / (N : ℝ)| := by
    rw [abs_div, abs_of_pos hXr0, hNa, Nat.cast_natAbs, Int.cast_abs]
  have hlogU : Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ 2 * L := by
    have hUpos : (0 : ℝ) < ((4 * M₁ * M₂ : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by positivity)
    have hUx : ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ x ^ 2 := by
      rw [show ((4 * M₁ * M₂ : ℕ) : ℝ) = 4 * Xr by rw [hXr]; push_cast; ring]
      nlinarith only [hXrx, hx10000]
    exact (Real.log_le_log hUpos hUx).trans_eq (by rw [Real.log_pow]; push_cast; ring)
  have hηb : ∀ u, ‖((η u : ℝ) : ℂ)‖ ≤ 1 := fun u => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hη.2.2 u).1]; exact (hη.2.2 u).2
  have hη0 : ∀ b' : ℕ, ¬ (Y ≤ b' ∧ b' ≤ 4 * Y) → η ((b' : ℝ) / (Y : ℝ)) = 0 := fun b' hb' =>
    hη.2.1 _ (by
      by_contra hcon; push Not at hcon; apply hb'
      exact ⟨by exact_mod_cast (by linarith [(lt_div_iff₀ hYr0).mp hcon.1] : (Y : ℝ) ≤ b'),
        by exact_mod_cast (by push_cast; linarith [(div_lt_iff₀ hYr0).mp hcon.2] : (b' : ℝ) ≤ ((4 * Y : ℕ) : ℝ))⟩)
  have hposS : ∀ b' ∈ AYR x N k lam Y, 0 < b' := fun _ hb' => (AYR_range hb').2.2
  have hpos₁ : ∀ m ∈ Ioc a b, 0 < m := fun _ hm => by have := (mem_Ioc.mp hm).1; omega
  have hpos₂ : ∀ n ∈ Ioc c₂ d₂, 0 < n := fun _ hn => by have := (mem_Ioc.mp hn).1; omega
  have hwr : ∀ b' ∈ AYR x N k lam Y, ∀ m ∈ Ioc a b, ∀ n ∈ Ioc c₂ d₂,
      1 ≤ wfun Y Xr b' m n ∧ wfun Y Xr b' m n ≤ 16 := fun b' hb' m hm n hn => by
    obtain ⟨h1, h2, _⟩ := AYR_range hb'
    obtain ⟨hm1, hm2⟩ := mem_Ioc.mp hm; obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
    unfold wfun; rw [hXr, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor
    · have : ((Y * (M₁ * M₂) : ℕ) : ℝ) ≤ ((b' * m * n : ℕ) : ℝ) := by
        exact_mod_cast (show Y * (M₁ * M₂) ≤ b' * m * n by
          rw [show Y * (M₁ * M₂) = Y * M₁ * M₂ by ring]
          exact Nat.mul_le_mul (Nat.mul_le_mul h1 (by omega)) (by omega))
      push_cast at this ⊢; linarith
    · have : ((b' * m * n : ℕ) : ℝ) ≤ ((16 * (Y * (M₁ * M₂)) : ℕ) : ℝ) := by
        exact_mod_cast (show b' * m * n ≤ 16 * (Y * (M₁ * M₂)) by
          calc b' * m * n ≤ (4 * Y) * (2 * M₁) * (2 * M₂) := Nat.mul_le_mul (Nat.mul_le_mul h2 (by omega)) (by omega)
            _ = 16 * (Y * (M₁ * M₂)) := by ring)
      push_cast at this ⊢; linarith
  obtain ⟨_, _, q, hqI, j, _, _, hϑj⟩ := hϑ
  obtain ⟨hq1, hqL⟩ := mem_Icc.mp hqI
  have hq : 0 < q := hq1
  have hqLr : (q : ℝ) ≤ L ^ A₀ := le_trans (by exact_mod_cast hqL) (Nat.floor_le (by positivity))
  set qN := qPartN N q with hqN_def; set qC := qPartC N q with hqC_def; set Q₁ := N.natAbs * qN with hQ₁_def
  have hqNpos : 0 < qN := qPartN_pos N hq; have hqCpos : 0 < qC := qPartC_pos N hq
  have hQ₁pos : 0 < Q₁ := Nat.mul_pos (Int.natAbs_pos.mpr hN) hqNpos
  have hqNle : (qN : ℝ) ≤ (q : ℝ) := by exact_mod_cast qPartN_le N hq
  have hQ₁_eq : (Q₁ : ℝ) = Na * (qN : ℝ) := by rw [hQ₁_def, hNa]; push_cast; ring
  have hQ₁qC : Q₁ * qC = N.natAbs * q := by rw [hQ₁_def, mul_assoc, hqN_def, hqC_def, qPartN_mul_qPartC N hq]
  have hQ₁xε : (Q₁ : ℝ) * x ^ ε ≤ (M₂ : ℝ) := by
    calc (Q₁ : ℝ) * x ^ ε = Na * (qN : ℝ) * x ^ ε := by rw [hQ₁_eq]
      _ ≤ Na * L ^ A₀ * x ^ ε := by gcongr; exact hqNle.trans hqLr
      _ ≤ (M₂ : ℝ) := hQε_bd
  have hQ₁x : (Q₁ : ℝ) ≤ x :=
    (le_trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 he0.le)) hQ₁xε).trans hM₂x_le
  have hφQ₁pos : (0 : ℝ) < (Q₁.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ₁pos
  have hφqNpos : (0 : ℝ) < (qN.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqNpos
  have hNφ : Na / (Q₁.totient : ℝ) ≤ 3 * L := by
    have hNaQ₁ : Na ≤ (Q₁ : ℝ) := by rw [hQ₁_eq]; exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hqNpos)
    have hlogQ₁ : Real.log (Q₁ : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast hQ₁pos) hQ₁x
    exact (div_le_div_of_nonneg_right hNaQ₁ hφQ₁pos.le).trans ((totient_ratio_le hQ₁pos).trans (by linarith))
  have hq_exp1 : (q : ℝ) < Real.exp (lam 1) := lt_of_le_of_lt hqLr hLA_exp1
  have hbCop : ∀ b' ∈ AYR x N k lam Y, Nat.Coprime b' (N.natAbs * q) := fun b' hb' =>
    (coprime_of_inAR (fun _ _ hij => markSetR_disjoint hFam hB0pos hL1lt hij)
      (AYR_mem.mp hb').2 (AYR_range hb').2.2).mul_right
      (AY_coprime hpos hsep (AYR_subset_AY hpos hsep hb') q hq hq_exp1)
  have hmCop : ∀ m ∈ Ioc a b, α m ≠ 0 → Nat.Coprime m (N.natAbs * q) := fun m _ hm => by
    have hs : M₁ < m ∧ m ≤ 2 * M₁ ∧ (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) ∧
        Nat.Coprime m N.natAbs := by by_contra hc; exact hm (hαsupp m hc)
    exact coprime_of_rough hq (lt_of_lt_of_le hq_exp1 hlamζ) hs.2.2.2 hs.2.2.1
  set lamv := (ϑ - (j : ℝ) / q) * Y with hlamv
  have hlamv : |lamv| ≤ 2 * L ^ A₀ := by
    rw [hlamv, abs_mul, abs_of_pos hYr0]; exact (mul_le_mul_of_nonneg_right hϑj hYr0.le).trans_eq (by field_simp)
  set Λ := 1 + |lamv| with hΛ
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; linarith [abs_nonneg lamv]
  have hΛ0 : 0 < Λ := by linarith
  have hLA1 : 1 ≤ L ^ A₀ := Real.one_le_rpow hL1 (by linarith)
  have hΛ3 : Λ ≤ 3 * L ^ A₀ := by rw [hΛ]; linarith
  have hΛx : Λ ≤ x := hΛ3.trans h3LA
  obtain ⟨F, _hFc, hFi, hrep41, hFb41⟩ := h41 (Xr / (N : ℝ)) (by rw [← hΞa]; exact hΞ10) lamv
  have hK : ∀ b' ∈ AYR x N k lam Y, ∀ m ∈ Ioc a b, ∀ n ∈ Ioc c₂ d₂,
      ∀ a' ∈ AYR x N k lam Y, ∀ r ∈ Ioc a b, ∀ s ∈ Ioc c₂ d₂,
      Kf ψ (Xr / N) lamv (wfun Y Xr b' m n) (wfun Y Xr a' r s) =
        ∫ p : ℝ × ℝ, F p * ((wfun Y Xr b' m n : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) *
          ((wfun Y Xr a' r s : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ)) := fun b' hb' m hm n hn a' ha' r hr s hs => by
    obtain ⟨w1, w2⟩ := hwr b' hb' m hm n hn; obtain ⟨w1', w2'⟩ := hwr a' ha' r hr s hs
    have h1 := hrep41 (wfun Y Xr b' m n) (wfun Y Xr a' r s) (by linarith) (by linarith)
    rw [rhoF_one w1 w2, rhoF_one w1' w2', mul_one, mul_one] at h1; exact h1
  have hFb : ∀ τ₁ τ₂ : ℝ, ‖F (τ₁, τ₂)‖ ≤ Cρ / (Xr / Na) * wt Λ 0 (τ₁ + τ₂) * wt (Λ * (Xr / Na)) 0 (τ₁ - τ₂) :=
    fun τ₁ τ₂ => by rw [wt_zero_eq hΛ0, wt_zero_eq (by positivity), hΞa, hΛ]; exact hFb41 τ₁ τ₂
  have hTx : Λ * (Xr / Na) / 2 ≤ x ^ 2 := by
    have h2 := mul_le_mul hΛx (le_trans (div_le_self hXr0.le hNa1) hXrx)
      (div_nonneg hXr0.le (by linarith only [hNa1])) (by linarith only [hΛx, hΛ0])
    nlinarith only [h2]
  obtain ⟨j₁, c₂p, hqNnz, hqCnz, hQ₁nz, hdecomp⟩ := Gθ127_decomp x hN k lam η ψ h (Ioc a b) (Ioc c₂ d₂)
    α βc hY ϑ hq j hbCop hmCop (fun n _ hn => hβcop n hn) hXr0 F hFi hK ⟨hposS, hpos₁, hpos₂⟩
  rw [hdecomp]
  set T := Λ * (Xr / Na) / 2; set U : ℝ := ((4 * M₁ * M₂ : ℕ) : ℝ); set S₂ : ℝ := (L ^ C) ^ 4 * (C31 * U * Real.log U ^ 3)
  set CB := 4 * (Y : ℝ) * V; set ρ := V * (Y : ℝ) * L ^ (-D₁); set KM := (M₁ : ℝ) * L ^ (-A₁)
  set KN := C8 * (M₂ : ℝ) * L * ((M₂ : ℝ) * (L ^ C) ^ 2)
  set Ks := CB ^ 2 * (304 * (T / x ^ 2) ^ 3 * (Q₁.totient : ℝ) * (T + U / (Q₁ : ℝ)) * S₂) +
            ρ ^ 2 * (80 * (Q₁.totient : ℝ) * (T + U / (Q₁ : ℝ)) * S₂) + CB ^ 2 * KM ^ 2 * KN
  set Kb := CB ^ 2 * (80 * (Q₁.totient : ℝ) * (T + U / (Q₁ : ℝ)) * S₂)
  have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg (by dsimp only [U]; exact_mod_cast (by nlinarith only [hM₁1, hM₂1] : 1 ≤ 4 * M₁ * M₂))
  have hT0 : 0 ≤ T := div_nonneg (mul_nonneg hΛ0.le (div_nonneg hXr0.le (by linarith))) (by norm_num)
  have hU0 : 0 ≤ U := Nat.cast_nonneg _
  have hS20 : 0 ≤ S₂ := mul_nonneg (pow_nonneg (Real.rpow_nonneg hL0.le _) 4) (mul_nonneg (mul_nonneg hC31.le hU0) (pow_nonneg hlogU0 3))
  have hTUQ0 : 0 ≤ T + U / (Q₁ : ℝ) := add_nonneg hT0 (div_nonneg hU0 (Nat.cast_nonneg _))
  have hKN0 : 0 ≤ KN := mul_nonneg (mul_nonneg (mul_nonneg hC8.le (Nat.cast_nonneg _)) hL0.le) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hKb0 : 0 ≤ Kb := mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hφQ₁pos.le) hTUQ0) hS20)
  have hKs0 : 0 ≤ Ks := add_nonneg (add_nonneg
    (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (div_nonneg hT0 (sq_nonneg x)) 3)) hφQ₁pos.le) hTUQ0) hS20))
    (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hφQ₁pos.le) hTUQ0) hS20)))
    (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hKN0)
  have hw1 : ∀ b', ‖wB1 η h Y ϑ b'‖ ≤ 1 := fun b' => by
    unfold wB1; rw [norm_mul, norm_mul, norm_star, norm_ee, mul_one]
    exact (mul_le_mul (hηb _) (hh _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hw2 : ∀ a', ‖wB2 η h Y ϑ a'‖ ≤ 1 := fun a' => by
    unfold wB2; rw [norm_mul, norm_mul, norm_ee, mul_one]
    exact (mul_le_mul (hηb _) (hh _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hLS_gen : ∀ (wB g : ℕ → ℂ), (∀ b', ‖wB b'‖ ≤ 1) →
      (∀ b', ¬ (Y ≤ b' ∧ b' ≤ 4 * Y) → wB b' = 0) → (∀ n, ‖g n‖ ≤ L ^ C) →
      ∀ s : ℝ, |s| ≤ x → ∑ χ : DChar Q₁, ∫ τ in excSet x s ρ (fun τ =>
          ∑ b' ∈ AYR x N k lam Y, (wB b' * χ (b' : ZMod Q₁)) * (b' : ℂ) ^ (Complex.I * (τ : ℂ))),
          ‖∑ n ∈ Ioc c₂ d₂, (g n * χ (n : ZMod Q₁)) * (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 ≤ KN := fun wB g hwB hwB0 hgK s _hs => by
    have hvol := (hexc Q₁ hQ₁pos hQ₁x wB hwB hwB0 s).trans (Real.rpow_le_rpow_of_exponent_le hx1 hexpo)
    refine (h115 Q₁ hQ₁pos hQ₁xε (s / 2 - x ^ 2)
      (fun χ => excSet x s ρ (fun τ => ∑ b' ∈ AYR x N k lam Y, (wB b' * χ (b' : ZMod Q₁)) * (b' : ℂ) ^ (Complex.I * (τ : ℂ))))
      (fun χ => measurableSet_excSet x s ρ _ (continuous_dpoly _ hposS _))
      (fun χ => Set.inter_subset_left.trans (Set.Icc_subset_Icc le_rfl (by nlinarith only [sq_nonneg x])))
      hvol g).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∑ n ∈ Ioc c₂ d₂, ‖g n‖ ^ 2 ≤ ∑ _n ∈ Ioc c₂ d₂, (L ^ C) ^ 2 :=
          sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hgK n) 2
      _ = ((d₂ - c₂ : ℕ) : ℝ) * (L ^ C) ^ 2 := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ (M₂ : ℝ) * (L ^ C) ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : d₂ - c₂ ≤ M₂)) (by positivity)
  have hQ₁qC_nz : NeZero (Q₁ * qC) := ⟨Nat.mul_ne_zero hQ₁pos.ne' hqCpos.ne'⟩
  have hχ_one : ∀ (ω₁ ω₂ : DChar qC) (ω : DChar qN),
      ∑ χ : DChar Q₁, ‖∫ p : ℝ × ℝ, F p *
          P1_127 (AYR x N k lam Y) (Ioc a b) (Ioc c₂ d₂) η h α βc Y Xr ϑ c₂p ω₁ χ p.1 *
          P2_127 (AYR x N k lam Y) (Ioc a b) (Ioc c₂ d₂) η h α βc Y Xr ϑ c₂p ω₂
            (chi2 (dvd_mul_left qN N.natAbs) ω χ) p.2‖ ≤
        Cρ / (Xr / Na) * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)) := fun ω₁ ω₂ ω => by
    have hw1' : ∀ b', ‖wB1 η h Y ϑ b' * ω₁ (b' : ZMod qC)‖ ≤ 1 := fun b' => by
      rw [norm_mul]; exact (mul_le_mul (hw1 b') (DirichletCharacter.norm_le_one ω₁ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hw2' : ∀ a', ‖wB2 η h Y ϑ a' * ω₂⁻¹ (a' : ZMod qC)‖ ≤ 1 := fun a' => by
      rw [norm_mul]; exact (mul_le_mul (hw2 a') (DirichletCharacter.norm_le_one ω₂⁻¹ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hf1 : ∀ m, ‖α m * ω₁ (m : ZMod qC)‖ ≤ L ^ C := fun m => by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one ω₁ _)).trans (hαK m)
    have hg1 : ∀ n, ‖βc n * addCoeff qC c₂p n ω₁‖ ≤ L ^ C := fun n => by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (norm_addCoeff_le qC c₂p n ω₁)).trans (hβK n)
    have hf2 : ∀ r, ‖star (α r) * ω₂⁻¹ (r : ZMod qC)‖ ≤ L ^ C := fun r => by
      rw [norm_mul, norm_star]; exact (mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one ω₂⁻¹ _)).trans (hαK r)
    have hg2 : ∀ s, ‖star (βc s) * star (addCoeff qC c₂p s ω₂)‖ ≤ L ^ C := fun s => by
      rw [norm_mul, norm_star, norm_star]; exact (mul_le_of_le_one_right (norm_nonneg _) (norm_addCoeff_le qC c₂p s ω₂)).trans (hβK s)
    have hside1 := side_hybrid_sum (Q := Q₁) (by linarith) hM₁1 hM₂1 haM hbM hcM hdM
      (K := L ^ C) (by positivity) (CB := CB) (by positivity) (KM := KM) (by positivity)
      (ρ := ρ) (by positivity) (T := T) (by dsimp only [T]; positivity) hTx C31 hC31 hdiv
      (AYR x N k lam Y) hposS hYr0 hXr0
      (fun b' => wB1 η h Y ϑ b' * ω₁ (b' : ZMod qC)) (fun m => α m * ω₁ (m : ZMod qC))
      (fun n => βc n * addCoeff qC c₂p n ω₁) hf1 hg1
      (fun χ τ => norm_BsR_le hFam hB0pos hL1lt Y _ hw1' χ τ)
      (fun χ τ hτ => by rw [dpoly_prod_eq]; exact hMs (Q₁ * qC) (mulCharProd χ ω₁) ⟨q, hq1, hqLr, hQ₁qC⟩ a b haM hbM τ hτ)
      (hLS_gen _ _ hw1' (fun b' hb' => by unfold wB1; rw [hη0 b' hb']; simp) hg1)
    have hside2 := side_hybrid_sum (Q := Q₁) (by linarith) hM₁1 hM₂1 haM hbM hcM hdM
      (K := L ^ C) (by positivity) (CB := CB) (by positivity) (KM := KM) (by positivity)
      (ρ := ρ) (by positivity) (T := T) (by dsimp only [T]; positivity) hTx C31 hC31 hdiv
      (AYR x N k lam Y) hposS hYr0 hXr0
      (fun a' => wB2 η h Y ϑ a' * ω₂⁻¹ (a' : ZMod qC)) (fun r => star (α r) * ω₂⁻¹ (r : ZMod qC))
      (fun s => star (βc s) * star (addCoeff qC c₂p s ω₂)) hf2 hg2
      (fun χ τ => norm_BsR_le hFam hB0pos hL1lt Y _ hw2' χ τ)
      (fun χ τ hτ => by
        rw [star_dpoly_prod (Ioc a b) hpos₁ α χ ω₂ τ]
        exact hMs (Q₁ * qC) (mulCharProd χ⁻¹ ω₂) ⟨q, hq1, hqLr, hQ₁qC⟩ a b haM hbM (-τ) (by rw [abs_neg]; exact hτ))
      (hLS_gen _ _ hw2' (fun a' ha' => by unfold wB2; rw [hη0 a' ha']; simp) hg2)
    set σ : DChar Q₁ ≃ DChar Q₁ := Equiv.ofBijective (chi2 (dvd_mul_left qN N.natAbs) ω)
      (Function.Involutive.bijective fun χ => by unfold chi2; rw [mul_inv, inv_inv, mul_assoc, inv_mul_cancel, mul_one])
    set CP := (∑ b' ∈ AYR x N k lam Y, ∑ m ∈ Ioc a b, ∑ n ∈ Ioc c₂ d₂,
          ‖wB1 η h Y ϑ b' * ω₁ (b' : ZMod qC)‖ * ‖α m * ω₁ (m : ZMod qC)‖ * ‖βc n * addCoeff qC c₂p n ω₁‖) +
        (∑ a' ∈ AYR x N k lam Y, ∑ r ∈ Ioc a b, ∑ s ∈ Ioc c₂ d₂,
          ‖wB2 η h Y ϑ a' * ω₂⁻¹ (a' : ZMod qC)‖ * ‖star (α r) * ω₂⁻¹ (r : ZMod qC)‖ *
            ‖star (βc s) * star (addCoeff qC c₂p s ω₂)‖)
    refine fourier_bound_sum F (by positivity) hΛ0 (by positivity) hΛx hKs0 hKb0 hFb _ _ σ
      (fun _ => continuous_P3 _ _ _ hposS hpos₁ hpos₂ _ _ _ hYr0 hXr0)
      (fun _ => continuous_P3 _ _ _ hposS hpos₁ hpos₂ _ _ _ hYr0 hXr0) CP
      (fun χ τ => (norm_Pside_le _ _ _ _ _ _ hYr0 hXr0 hposS hpos₁ hpos₂ χ τ).trans
        (le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)))
      (fun χ τ => (norm_Pside_le _ _ _ _ _ _ hYr0 hXr0 hposS hpos₁ hpos₂ χ τ).trans
        (le_add_of_nonneg_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)))
      hside1.1 hside1.2 hside2.1 hside2.2
  have harith := arith_point_127 (V := V) (Y := (Y : ℝ)) (q := (qN : ℝ)) hL1 hx1 hM₁r hM₂r hXr' hXrx hNa1
    (by exact_mod_cast Nat.succ_le_of_lt hqNpos) hφQ₁pos hNφ hΛ1 hΛ3 hA0gt1 hC0 hE0 hC31.le hC8.le hCρ.le h2D1 hA1_eq
    hbig_x (by dsimp only [U]; rw [hXr]; push_cast; ring) hlogU (rfl : S₂ = _)
  rw [norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hsum_bd :
      ‖∑ p_idx : Idx127 qN qC Q₁, wtIdx127 N qN Q₁ j₁ p_idx.2 *
          ∫ p : ℝ × ℝ, F p *
            P1_127 (AYR x N k lam Y) (Ioc a b) (Ioc c₂ d₂) η h α βc Y Xr ϑ c₂p p_idx.1.1 p_idx.2.2.2.2 p.1 *
            P2_127 (AYR x N k lam Y) (Ioc a b) (Ioc c₂ d₂) η h α βc Y Xr ϑ c₂p p_idx.1.2
              (chi2 (dvd_mul_left qN N.natAbs) p_idx.2.2.2.1 p_idx.2.2.2.2) p.2‖ ≤
      ((qC.totient : ℝ) * (qC.totient : ℝ) * (qN.totient : ℝ) * (qN : ℝ) * (qN.totient : ℝ)) *
        (Cρ / (Xr / Na) * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi))) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [Fintype.sum_prod_type]
    calc _ ≤ ∑ ω₁ : DChar qC, ∑ ω₂ : DChar qC, ∑ _r_q : (ZMod qN)ˣ, ∑ _h_q : ZMod qN, ∑ ω : DChar qN,
            ∑ χ : DChar Q₁, ‖∫ p : ℝ × ℝ, F p *
                P1_127 (AYR x N k lam Y) (Ioc a b) (Ioc c₂ d₂) η h α βc Y Xr ϑ c₂p ω₁ χ p.1 *
                P2_127 (AYR x N k lam Y) (Ioc a b) (Ioc c₂ d₂) η h α βc Y Xr ϑ c₂p ω₂
                  (chi2 (dvd_mul_left qN N.natAbs) ω χ) p.2‖ :=
          sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
            sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => by
              rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_wtIdx127_le N qN Q₁ j₁ _)
      _ ≤ ∑ _ω₁ : DChar qC, ∑ _ω₂ : DChar qC, ∑ _r_q : (ZMod qN)ˣ, ∑ _h_q : ZMod qN, ∑ _ω : DChar qN,
            (Cρ / (Xr / Na) * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi))) :=
          sum_le_sum fun ω₁ _ => sum_le_sum fun ω₂ _ => sum_le_sum fun _ _ =>
            sum_le_sum fun _ _ => sum_le_sum fun ω _ => hχ_one ω₁ ω₂ ω
      _ = _ := by
          simp only [sum_const, card_univ, ZMod.card_units_eq_totient, ZMod.card, nsmul_eq_mul]
          have hcC : Fintype.card (DChar qC) = qC.totient := by
            rw [← Nat.card_eq_fintype_card]; exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ qC
          have hcN : Fintype.card (DChar qN) = qN.totient := by
            rw [← Nat.card_eq_fintype_card]; exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ qN
          rw [hcC, hcN]; ring
  have hq2 : (qC.totient : ℝ) * (qC.totient : ℝ) * (qN.totient : ℝ) * (qN : ℝ) ≤ L ^ (2 * A₀) := by
    have hφC : (qC.totient : ℝ) ≤ (qC : ℝ) := by exact_mod_cast Nat.totient_le qC
    have hφN : (qN.totient : ℝ) ≤ (qN : ℝ) := by exact_mod_cast Nat.totient_le qN
    have hmulq : (qN : ℝ) * (qC : ℝ) = (q : ℝ) := by exact_mod_cast qPartN_mul_qPartC N hq
    calc _ ≤ (qC : ℝ) * (qC : ℝ) * (qN : ℝ) * (qN : ℝ) := by gcongr
      _ = ((qN : ℝ) * (qC : ℝ)) * ((qN : ℝ) * (qC : ℝ)) := by ring
      _ = (q : ℝ) * (q : ℝ) := by rw [hmulq]
      _ ≤ L ^ A₀ * L ^ A₀ := mul_le_mul hqLr hqLr (by positivity) (by positivity)
      _ = L ^ (2 * A₀) := by rw [← Real.rpow_add hL0]; congr 1; ring
  have harith' : (Q₁.totient : ℝ)⁻¹ * (Cρ / (Xr / Na) * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi))) ≤
      ((89326080 * C31 + 144 * C8) * Cρ * Real.pi) * V ^ 2 * (Y : ℝ) ^ 2 * Xr * L ^ (-E - 5 * A₀) := by
    dsimp only [Ks, Kb, CB, ρ, KM, KN, T]; rw [hQ₁_eq]; exact harith
  calc ((qN.totient : ℝ) * (Q₁.totient : ℝ))⁻¹ * _
      ≤ ((qN.totient : ℝ) * (Q₁.totient : ℝ))⁻¹ *
          (((qC.totient : ℝ) * (qC.totient : ℝ) * (qN.totient : ℝ) * (qN : ℝ) * (qN.totient : ℝ)) *
            (Cρ / (Xr / Na) * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)))) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = ((qC.totient : ℝ) * (qC.totient : ℝ) * (qN.totient : ℝ) * (qN : ℝ)) *
          ((Q₁.totient : ℝ)⁻¹ * (Cρ / (Xr / Na) * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)))) := by
        field_simp [hφqNpos.ne', hφQ₁pos.ne']
    _ ≤ L ^ (2 * A₀) * (((89326080 * C31 + 144 * C8) * Cρ * Real.pi) * V ^ 2 * (Y : ℝ) ^ 2 * Xr * L ^ (-E - 5 * A₀)) :=
        mul_le_mul hq2 harith' (by positivity) (by positivity)
    _ = ((89326080 * C31 + 144 * C8) * Cρ * Real.pi) * V ^ 2 * (Y : ℝ) ^ 2 * Xr * L ^ (-E - 3 * A₀) := by
        have hpow : L ^ (2 * A₀) * L ^ (-E - 5 * A₀) = L ^ (-E - 3 * A₀) := by
          rw [← Real.rpow_add hL0]; congr 1; ring
        rw [← hpow]; ring

theorem prop33_127 : Prop33_127Stmt := by
  intro θ₂ ζ ι ϱ δ C E ε₁ ζβ k hP η ψ hη hψ
  have hP' := hP
  obtain ⟨hθ₂0, hθ₂h, hθ₂ζ, _hζ1, _hζ56, hι0, _hθιϱ, _hϱ1, hδ0, hδ1, hC0, hE0,
    hε10, hε1δ, _hζβ, _hF0, hk, _hιk⟩ := hP'
  obtain ⟨_, _, _, hcs0, _, hA0gt1, _, hD10, hB36, _, _, hB1, _, hB3⟩ := paramHyp127_facts hP
  set A₀ := A0127 C E ζ ζβ ι ϱ k with hA₀
  set Es := Es127 C E ζ ζβ ι ϱ k with hEs
  set D₁ := D1127 C E ζ ζβ ι ϱ k with hD₁
  set A₁ := Es + 10 * A₀ + 4 * C + 10 with hA₁
  set B₀ := B0127 C E ζ ζβ ι ϱ ε₁ k with hB₀
  set ε := ε₁ / 2 with hε
  have he0 : 0 < ε := by rw [hε]; linarith
  have heh : ε ≤ 1 / 2 := by rw [hε]; linarith
  have hB2 : 2 ≤ B₀ := by linarith only [hB36]
  have hB0pos : 0 < B₀ := by linarith only [hB36]
  have h2D1 : 2 * D₁ = E + 11 * A₀ + 4 * C + 4 := by
    dsimp only [D₁, D1127, D1R, EsR, A₀, A0127]; ring
  have hA1_eq : A₁ = E + 19 * A₀ + 4 * C + 11 := by
    dsimp only [A₁, Es, Es127, EsR, A₀, A0127]; ring
  have hA0ltB0 : A₀ < B₀ := by
    have hkι : 0 ≤ 2 * (k : ℝ) * ι := by positivity
    linarith only [hB1, hkι, hE0, hC0, hA0gt1]
  have hexpo : (6 * D₁ + 3 * (k : ℝ) + 4) / B₀ ≤ ε ^ 3 / 600 := by
    have h1 : (6 * D₁ + 3 * (k : ℝ) + 4) / B₀ ≤ cs127 ε₁ := by
      rw [div_le_iff₀ hB0pos]; have := hB3; rw [div_le_iff₀ hcs0] at this; linarith
    have h2 : cs127 ε₁ = ε ^ 3 / 600 := by unfold cs127; rw [hε]; ring
    linarith
  obtain ⟨Cρ, hCρ, h41⟩ := KcShiftTII.L41.lem41 ψ rhoF hψ isRho_rhoF
  obtain ⟨C31, hC31, hdiv⟩ := divisor_moment
  obtain ⟨x114, hx114, hexc114⟩ := exc_bound_114 θ₂ B₀ D₁ hθ₂0 hθ₂h hB2 k hk hD10
  obtain ⟨C8, hC8, h115⟩ := Conjectures.Goldbach.KcShiftLem115LargeSieveCharacterPairs
  obtain ⟨x115, _, h115x⟩ := h115 ε he0 heh
  obtain ⟨x_big, _, hpl_big⟩ := polylog_le (E + 10 * A₀ + 4 * C + 4) 1 (by positivity) one_pos
  obtain ⟨x_lam, _, hpl_lam⟩ := polylog_le A₀ 3 (by linarith) (by norm_num)
  obtain ⟨x_q, _, hpl_q⟩ := polylog_le (A₀ / ε) 1 (by positivity) one_pos
  obtain ⟨x_lg, _, hx_lg⟩ := x_large_127 hδ0 hε10 hθ₂0 hθ₂h hθ₂ζ hk
  set c₀ : ℝ := (89326080 * C31 + 144 * C8) * Cρ * Real.pi
  set x₀ : ℝ := max (max (max x114 x115) (max x_big x_lam)) (max (max x_q x_lg) (max 10000 (Real.exp 3)))
  refine ⟨16 * c₀ + 1, by positivity, x₀,
    le_trans hx114 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro x hx N hN hN35 lam M₁ M₂ a b c₂ d₂ α βc hD hMs h hh Y hY hne
  simp only [x₀, max_le_iff] at hx
  obtain ⟨⟨⟨hxx114, hxx115⟩, hxx_big, hxx_lam⟩, ⟨hxx_q, hxx_lg⟩, hx10000, hxe3⟩ := hx
  obtain ⟨hFam, hM₁x, hM₂x, _hXlow, hXx, haM, _hab, hbM, hcM, hcd, hdM, hαK, hβK, hαsupp, hβsupp⟩ := hD
  have hx0 : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  set L := Real.log x with hL
  have hL3 : 3 ≤ L := by rw [hL, Real.le_log_iff_exp_le hx0]; exact hxe3
  have hL1 : 1 ≤ L := by linarith
  have hL1lt : 1 < L := by linarith
  have hL0 : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hpos : 0 < lam 1 := lt_of_lt_of_le (by positivity) hFam.1
  have hsep := hFam.2.2
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast le_trans (Real.one_le_rpow hx1 hδ0.le) hM₁x
  have hM₂δ : x ^ δ ≤ (M₂ : ℝ) := (le_max_left _ _).trans hM₂x
  have hM₂N : (N.natAbs : ℝ) * x ^ ε₁ ≤ (M₂ : ℝ) := (le_max_right _ _).trans hM₂x
  have hM₂1 : 1 ≤ M₂ := by exact_mod_cast le_trans (Real.one_le_rpow hx1 hδ0.le) hM₂δ
  have hM₁r : (1 : ℝ) ≤ M₁ := by exact_mod_cast hM₁1
  have hM₂r : (1 : ℝ) ≤ M₂ := by exact_mod_cast hM₂1
  have hM₂x_le : (M₂ : ℝ) ≤ x := le_trans (by nlinarith only [hM₁r, hM₂r]) hXx
  have hLA_e : L ^ A₀ ≤ x ^ ε := by
    have h1 : L ^ (A₀ / ε) ≤ x := by simpa [one_mul] using hpl_q x hxx_q
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hL0.le _) h1 he0.le
    rwa [← Real.rpow_mul hL0.le, div_mul_cancel₀ _ he0.ne'] at h2
  have hQε_bd : (N.natAbs : ℝ) * L ^ A₀ * x ^ ε ≤ (M₂ : ℝ) := by
    calc (N.natAbs : ℝ) * L ^ A₀ * x ^ ε ≤ (N.natAbs : ℝ) * x ^ ε * x ^ ε := by gcongr
      _ = (N.natAbs : ℝ) * (x ^ ε * x ^ ε) := by ring
      _ = (N.natAbs : ℝ) * x ^ ε₁ := by rw [← Real.rpow_add hx0, hε, add_halves]
      _ ≤ (M₂ : ℝ) := hM₂N
  have hLA_exp1 : L ^ A₀ < Real.exp (lam 1) := by
    have h1 : L ^ A₀ < L ^ B₀ := Real.rpow_lt_rpow_of_exponent_lt hL1lt hA0ltB0
    have h2 : L ^ B₀ ≤ Real.exp (lam 1) := by
      rw [Real.rpow_def_of_pos hL0]; exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact hFam.1)
    linarith
  have hlamζ : Real.exp (lam 1) ≤ Real.exp (L ^ ζ) := by
    apply Real.exp_le_exp.mpr
    have h1 := lam_le_top hpos hsep ⟨0, hk⟩; simp only [zero_add] at h1
    linarith only [h1, hFam.2.1, Real.rpow_le_rpow_of_exponent_le hL1 hθ₂ζ.le]
  have h250 : (250 : ℝ) ≤ x ^ ε₁ := (hx_lg x hxx_lg).2.2.2.2.2.2
  have hΞ10 : 10 ≤ ((M₁ * M₂ : ℕ) : ℝ) / (N.natAbs : ℝ) := by
    have hNa0 : (0 : ℝ) < (N.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hN
    rw [le_div_iff₀ hNa0]
    have h1 : 10 * (N.natAbs : ℝ) ≤ (N.natAbs : ℝ) * x ^ ε₁ := by nlinarith only [hNa0, h250]
    have h2 : (M₂ : ℝ) ≤ ((M₁ * M₂ : ℕ) : ℝ) := by push_cast; nlinarith only [hM₁r, hM₂r]
    linarith only [h1, hM₂N, h2]
  have hβcop : ∀ n, βc n ≠ 0 → Nat.Coprime n N.natAbs := fun n hn => by
    by_contra hnc; exact hn (hβsupp n fun hs => hnc hs.2.2.1)
  have hpoint := prop33_127_pointwise (θ₂ := θ₂) (ζ := ζ) (C := C) (E := E) (A₀ := A₀)
    (A₁ := A₁) (D₁ := D₁) (B₀ := B₀) (ε := ε) (Cρ := Cρ) (C31 := C31) (C8 := C8)
    hA0gt1 hC0 hE0 hB0pos he0 h2D1 hA1_eq hexpo hCρ hC31 hC8 h41 hdiv hη hx10000 hL3 hN hFam
    hM₁1 hM₂1 hM₂x_le hXx haM hbM hcM hcd hdM hαK hβK hαsupp hβcop hMs hh hY hne
    hLA_exp1 hlamζ hΞ10 (by simpa [one_mul] using hpl_big x hxx_big) (hpl_lam x hxx_lam) hQε_bd
    (fun Q₁ _ hQ₁1 hQ₁x wB hwB hwB0 s => hexc114 x hxx114 N hN hN35 lam Y hFam hne Q₁ hQ₁1 hQ₁x wB hwB hwB0 s)
    (fun Q₁ _ hQ₁1 hQ₁M T₀ T hTm hTsub hvol g => by
      simpa only [Nat.floor_natCast] using h115x x hxx115 Q₁ hQ₁1 (M₂ : ℝ) hQ₁M hM₂x_le (c₂ : ℝ) (d₂ : ℝ)
        (by exact_mod_cast hcM) (by exact_mod_cast hcd) (by exact_mod_cast hdM) T₀ T hTm hTsub hvol g)
  rw [QmajYR_eq_int]
  have hvol := vol_major L A₀ Y hY hL1 (by linarith)
  refine (norm_setIntegral_le_of_norm_le_const (lt_of_le_of_lt hvol ENNReal.ofReal_lt_top) hpoint).trans ?_
  have hvr : volume.real (majorArcs L A₀ Y) ≤ 16 * L ^ (3 * A₀) / (Y : ℝ) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
  set Gb : ℝ := c₀ * VmassR x N k lam ^ 2 * (Y : ℝ) ^ 2 * ((M₁ * M₂ : ℕ) : ℝ) * L ^ (-E - 3 * A₀)
  have hXr' : ((M₁ * M₂ : ℕ) : ℝ) = (M₁ : ℝ) * (M₂ : ℝ) := by push_cast; ring
  have hYr0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  calc Gb * volume.real (majorArcs L A₀ Y) ≤ Gb * (16 * L ^ (3 * A₀) / (Y : ℝ)) :=
        mul_le_mul_of_nonneg_left hvr (by positivity)
    _ = 16 * c₀ * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * (L ^ (-E - 3 * A₀) * L ^ (3 * A₀)) := by
        dsimp only [Gb]; rw [hXr']; field_simp
    _ = 16 * c₀ * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
        congr 1; rw [← Real.rpow_add hL0]; congr 1; ring
    _ ≤ (16 * c₀ + 1) * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
        nlinarith only [show 0 ≤ VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) by positivity]

end MajorHelpers

end KcShiftCor127
