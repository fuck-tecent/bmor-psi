import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Main
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Lem41
import Conjectures.Goldbach.KcShiftLem114FewCharacterFrequency
import Conjectures.Goldbach.KcShiftLem115LargeSieveCharacterPairs
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.RegDefs

/-!
# Regular-shift Proposition 3.3 (`KcShiftReg.prop33R`)

Zero-`|N|`-loss major-arc bound for regular shifts `0 < |N| ≤ x^θ` (`θ < 1/2`), using:
- multiplicative character expansion modulo `Q = |N| * q` (`1 ≤ q ≤ L^A₀`) preserving `1 / φ(Q)`,
- `KcShiftTII.L41.lem41` (Lemma 4.1 Fourier splitting),
- `KcShiftLem113HybridMeanValue`, `KcShiftLem114FewCharacterFrequency`,
  `KcShiftLem115LargeSieveCharacterPairs`, and `CondMStarR`.
-/

noncomputable section

open Finset MeasureTheory

namespace KcShiftReg

open KcShiftTII KcShiftTII.HB

section Helpers

open Classical

/-! ## Section 1: Zero-`|N|`-loss character expansion of `Phi N q j (u - v)` -/

private def cMod (N : ℤ) (q Q : ℕ) (r : (ZMod q)ˣ) (h : ZMod q) : ZMod Q :=
  1 + (N : ZMod Q) * (h.val : ZMod Q) * (((r⁻¹ : (ZMod q)ˣ) : ZMod q).val : ZMod Q)

private def liftChar {q Q : ℕ} (hqQ : q ∣ Q) (ω : DirichletCharacter ℂ q) :
    DirichletCharacter ℂ Q :=
  DirichletCharacter.changeLevel hqQ ω

private lemma liftChar_apply_nat {q Q : ℕ} (hqQ : q ∣ Q) (ω : DirichletCharacter ℂ q)
    {v : ℕ} (hv : IsUnit (v : ZMod Q)) :
    liftChar hqQ ω (v : ZMod Q) = ω (v : ZMod q) := by
  unfold liftChar
  rw [DirichletCharacter.changeLevel_def]
  obtain ⟨u, hu⟩ := hv
  rw [← hu, MulChar.ofUnitHom_coe]
  simp only [MonoidHom.comp_apply, MulChar.coe_toUnitHom]
  have hmap : ((ZMod.unitsMap hqQ u : (ZMod q)ˣ) : ZMod q) = (v : ZMod q) := by
    change ZMod.castHom hqQ (ZMod q) (u : ZMod Q) = (v : ZMod q)
    rw [hu, map_natCast]
  rw [hmap]

private lemma mul_cMod_eq_add {N : ℤ} {q Q : ℕ} [NeZero q] (hQ : Q = N.natAbs * q)
    (r : (ZMod q)ˣ) (h : ZMod q) {v : ℕ} (hvr : (v : ZMod q) = (r : ZMod q)) :
    (v : ZMod Q) * cMod N q Q r h = (v : ZMod Q) + (N : ZMod Q) * (h.val : ZMod Q) := by
  set k : ℕ := (((r⁻¹ : (ZMod q)ˣ) : ZMod q).val) with hk_def
  have hkq : (k : ZMod q) = ((r⁻¹ : (ZMod q)ˣ) : ZMod q) := ZMod.natCast_zmod_val _
  have hvk : ((v * k : ℕ) : ZMod q) = (1 : ZMod q) := by
    rw [Nat.cast_mul, hvr, hkq]
    exact_mod_cast Units.mul_inv r
  have hq_dvd : (q : ℤ) ∣ ((v * k : ℕ) : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← Nat.cast_mul, hvk, sub_self]
  have hQ_dvd : (Q : ℤ) ∣ N * (((v * k : ℕ) : ℤ) - 1) := by
    rw [hQ, Nat.cast_mul]
    exact mul_dvd_mul (Int.natAbs_dvd.mpr dvd_rfl) hq_dvd
  have hzero : (N : ZMod Q) * ((v : ZMod Q) * (k : ZMod Q) - 1) = 0 := by
    have h0 : ((N * (((v * k : ℕ) : ℤ) - 1) : ℤ) : ZMod Q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mpr hQ_dvd
    simpa [Int.cast_mul, Int.cast_sub, Int.cast_one, Nat.cast_mul] using h0
  unfold cMod
  rw [← hk_def]
  linear_combination (h.val : ZMod Q) * hzero

private lemma char_inv_mul_apply {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (u v : ℕ) :
    χ (u : ZMod Q) * χ⁻¹ (v : ZMod Q) = χ (Ring.inverse (v : ZMod Q) * (u : ZMod Q)) := by
  rw [MulChar.inv_apply, mul_comm, ← map_mul]

private lemma Phi_eq_unit_sum {N : ℤ} (hN : N ≠ 0) {q Q : ℕ} (hq : 0 < q) [NeZero q] [NeZero Q]
    (hQ : Q = N.natAbs * q) (hqQ : q ∣ Q) (j : ℤ) {u v : ℕ}
    (hu : IsUnit (u : ZMod Q)) (hv : IsUnit (v : ZMod Q)) :
    Phi N q j ((u : ℤ) - (v : ℤ)) =
      ((q.totient : ℂ) * (Q.totient : ℂ))⁻¹ *
        ∑ r : (ZMod q)ˣ, ∑ h : ZMod q,
          if IsUnit (cMod N q Q r h) then
            ee ((j : ℝ) * (h.val : ℝ) / (q : ℝ)) *
              ∑ ω : DirichletCharacter ℂ q, ω ((r : ZMod q)⁻¹) *
                ∑ χ : DirichletCharacter ℂ Q, χ ((cMod N q Q r h)⁻¹) *
                  χ (u : ZMod Q) * (χ⁻¹ * liftChar hqQ ω : DirichletCharacter ℂ Q) (v : ZMod Q)
          else 0 := by
  have hφq_ne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hφQ_ne : (Q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))).ne'
  have hinner : ∀ (r : (ZMod q)ˣ) (h : ZMod q),
      (if IsUnit (cMod N q Q r h) then
        ee ((j : ℝ) * (h.val : ℝ) / (q : ℝ)) *
          ∑ ω : DirichletCharacter ℂ q, ω ((r : ZMod q)⁻¹) *
            ∑ χ : DirichletCharacter ℂ Q, χ ((cMod N q Q r h)⁻¹) *
              χ (u : ZMod Q) * (χ⁻¹ * liftChar hqQ ω : DirichletCharacter ℂ Q) (v : ZMod Q)
       else 0) =
      ((q.totient : ℂ) * (Q.totient : ℂ)) *
        if (r : ZMod q) = (v : ZMod q) ∧ IsUnit (cMod N q Q r h) ∧
            (v : ZMod Q) * cMod N q Q r h = (u : ZMod Q)
        then ee ((j : ℝ) * (h.val : ℝ) / (q : ℝ)) else 0 := by
    intro r h
    by_cases huc : IsUnit (cMod N q Q r h)
    · simp only [huc, ite_true]
      have hχsum : ∀ ω : DirichletCharacter ℂ q,
          (∑ χ : DirichletCharacter ℂ Q, χ ((cMod N q Q r h)⁻¹) *
              χ (u : ZMod Q) * (χ⁻¹ * liftChar hqQ ω : DirichletCharacter ℂ Q) (v : ZMod Q)) =
            ω (v : ZMod q) *
              if (v : ZMod Q) * cMod N q Q r h = (u : ZMod Q) then (Q.totient : ℂ) else 0 := by
        intro ω
        have hstep : ∀ χ : DirichletCharacter ℂ Q,
            χ ((cMod N q Q r h)⁻¹) * χ (u : ZMod Q) *
                (χ⁻¹ * liftChar hqQ ω : DirichletCharacter ℂ Q) (v : ZMod Q) =
              ω (v : ZMod q) * (χ ((cMod N q Q r h)⁻¹) *
                χ (Ring.inverse (v : ZMod Q) * (u : ZMod Q))) := by
          intro χ
          rw [MulChar.mul_apply, liftChar_apply_nat hqQ ω hv]
          linear_combination ω (v : ZMod q) * χ ((cMod N q Q r h)⁻¹) * char_inv_mul_apply χ u v
        simp_rw [hstep, ← Finset.mul_sum]
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ huc]
        congr 1
        refine if_congr ?_ rfl rfl
        obtain ⟨vu, hvu⟩ := hv
        rw [← hvu, Ring.inverse_unit]
        constructor
        · intro heq
          rw [heq, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
        · intro heq
          have h2 := congrArg (fun z : ZMod Q => ((vu⁻¹ : (ZMod Q)ˣ) : ZMod Q) * z) heq
          simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using h2
      simp_rw [hχsum]
      have hωsum : (∑ ω : DirichletCharacter ℂ q, ω ((r : ZMod q)⁻¹) *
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
    have hmap := hv.map (ZMod.castHom hqQ (ZMod q)).toMonoidHom
    simpa [map_natCast] using hmap
  set r₀ : (ZMod q)ˣ := hvq.unit with hr₀_def
  have hr₀_eq : (r₀ : ZMod q) = (v : ZMod q) := hvq.unit_spec
  rw [Finset.sum_eq_single r₀]
  · simp only [hr₀_eq, true_and]
    have hsimp : ∀ h : ZMod q,
        (IsUnit (cMod N q Q r₀ h) ∧ (v : ZMod Q) * cMod N q Q r₀ h = (u : ZMod Q)) ↔
          (v : ZMod Q) + (N : ZMod Q) * (h.val : ZMod Q) = (u : ZMod Q) := by
      intro h
      rw [mul_cMod_eq_add hQ r₀ h hr₀_eq.symm]
      refine ⟨And.right, fun heq => ⟨?_, heq⟩⟩
      have hmul : (v : ZMod Q) * cMod N q Q r₀ h = (u : ZMod Q) := by
        rw [mul_cMod_eq_add hQ r₀ h hr₀_eq.symm]; exact heq
      exact isUnit_of_mul_isUnit_right (hmul.symm ▸ hu)
    simp_rw [hsimp]
    unfold Phi
    by_cases hdiv : N ∣ (u : ℤ) - (v : ℤ)
    · simp only [hdiv, ite_true]
      set k : ℤ := ((u : ℤ) - (v : ℤ)) / N with hk_def
      have huvk : (u : ℤ) - (v : ℤ) = N * k := (Int.mul_ediv_cancel' hdiv).symm
      set h₀ : ZMod q := (k : ZMod q) with hh₀_def
      have huniq : ∀ h : ZMod q,
          ((v : ZMod Q) + (N : ZMod Q) * (h.val : ZMod Q) = (u : ZMod Q)) ↔ h = h₀ := by
        intro h
        have hiff1 : (v : ZMod Q) + (N : ZMod Q) * (h.val : ZMod Q) = (u : ZMod Q) ↔
            (((u : ℤ) - (v : ℤ) - N * (h.val : ℤ) : ℤ) : ZMod Q) = 0 := by
          push_cast
          exact ⟨fun heq => by linear_combination -heq, fun heq => by linear_combination -heq⟩
        rw [hiff1, ZMod.intCast_zmod_eq_zero_iff_dvd, huvk, ← mul_sub]
        have hiff2 : (Q : ℤ) ∣ N * (k - (h.val : ℤ)) ↔ (q : ℤ) ∣ k - (h.val : ℤ) := by
          rw [hQ, Nat.cast_mul]
          refine ⟨?_, fun hqd => mul_dvd_mul (Int.natAbs_dvd.mpr dvd_rfl) hqd⟩
          rintro ⟨w, hw⟩
          have h1 : N * (k - (h.val : ℤ)) = (N.natAbs : ℤ) * ((q : ℤ) * w) := by
            linear_combination hw
          rw [Int.natCast_natAbs] at h1
          rcases abs_choice N with hA | hA
          · exact ⟨w, mul_left_cancel₀ hN (by rw [h1, hA])⟩
          · exact ⟨-w, mul_left_cancel₀ hN (by rw [h1, hA]; ring)⟩
        rw [hiff2, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val h, ← hh₀_def, sub_eq_zero, eq_comm]
      simp_rw [huniq]
      rw [Finset.sum_ite_eq' Finset.univ h₀]
      simp only [Finset.mem_univ, ite_true]
      have hq_kh : (q : ℤ) ∣ k - (h₀.val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val h₀, hh₀_def, sub_self]
      obtain ⟨w, hw⟩ := hq_kh
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hsplit : (j : ℝ) * (k : ℝ) / (q : ℝ) =
          (j : ℝ) * (h₀.val : ℝ) / (q : ℝ) + ((j * w : ℤ) : ℝ) := by
        have hkR : (k : ℝ) = (h₀.val : ℝ) + (q : ℝ) * (w : ℝ) := by
          have hcast := congrArg (Int.cast (R := ℝ)) hw
          push_cast at hcast; linarith
        rw [hkR]; push_cast; field_simp
      rw [hsplit, ee_add, ee_int, mul_one]
    · simp only [hdiv, ite_false]
      symm
      refine Finset.sum_eq_zero fun h _ => ?_
      simp only [ite_eq_right_iff]
      intro heq
      exfalso; apply hdiv
      have h0 : (((u : ℤ) - (v : ℤ) - N * (h.val : ℤ) : ℤ) : ZMod Q) = 0 := by
        push_cast; linear_combination -heq
      have hQd : (Q : ℤ) ∣ (u : ℤ) - (v : ℤ) - N * (h.val : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mp h0
      have hNQ : N ∣ (Q : ℤ) := by
        rw [hQ, Nat.cast_mul]
        exact dvd_mul_of_dvd_left (Int.dvd_natAbs.mpr dvd_rfl) _
      simpa using dvd_add (hNQ.trans hQd) (dvd_mul_right N (h.val : ℤ))
  · intro r _ hr
    refine Finset.sum_eq_zero fun h _ => ?_
    simp only [ite_eq_right_iff]
    intro hc
    exact absurd (Units.ext (hc.1.trans hr₀_eq.symm)) hr
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Section 2: `GθR` and Fourier + character decomposition -/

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
  symm
  unfold GθR QmajYR
  rw [integral_finsetSum _ (fun i _ => integrable_of_cont hM (by
    repeat (first | exact continuous_const.mul (hc _ _ _) |
      refine continuous_finsetSum _ fun _ _ => ?_)))]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun i _ => integrable_of_cont hM (by
    repeat (first | exact continuous_const.mul (hc _ _ _) |
      refine continuous_finsetSum _ fun _ _ => ?_)))]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, integral_finsetSum _ (fun i _ => integrable_of_cont hM (by
    repeat (first | exact continuous_const.mul (hc _ _ _) |
      refine continuous_finsetSum _ fun _ _ => ?_)))]
  refine sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, integral_finsetSum _ (fun i _ => integrable_of_cont hM (by
    repeat (first | exact continuous_const.mul (hc _ _ _) |
      refine continuous_finsetSum _ fun _ _ => ?_)))]
  refine sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, integral_finsetSum _ (fun i _ => integrable_of_cont hM (by
    repeat (first | exact continuous_const.mul (hc _ _ _) |
      refine continuous_finsetSum _ fun _ _ => ?_)))]
  refine sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum, integral_finsetSum _ (fun i _ => integrable_of_cont hM (by
    exact continuous_const.mul (hc _ _ _)))]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_const_mul, Hmaj_eq]
  ring

private def wB1 (η : ℝ → ℝ) (h : ℕ → ℂ) (Y : ℕ) (θ : ℝ) (b : ℕ) : ℂ :=
  ((η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * star (h b) * ee (-(θ * b))

private def wB2 (η : ℝ → ℝ) (h : ℕ → ℂ) (Y : ℕ) (θ : ℝ) (a : ℕ) : ℂ :=
  ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * ee (θ * a)

private def Pside (S I₁ I₂ : Finset ℕ) (wB f g : ℕ → ℂ) (Yr Xr : ℝ) {Q : ℕ}
    (χ : DirichletCharacter ℂ Q) (τ : ℝ) : ℂ :=
  P3 S I₁ I₂ (fun b => wB b * χ (b : ZMod Q)) (fun m => f m * χ (m : ZMod Q))
    (fun n => g n * χ (n : ZMod Q)) Yr Xr τ

private def wtIdxR (N : ℤ) (q Q : ℕ) (j : ℤ)
    (idx : (ZMod q)ˣ × ZMod q × DirichletCharacter ℂ q × DirichletCharacter ℂ Q) : ℂ :=
  if IsUnit (cMod N q Q idx.1 idx.2.1) then
    ee ((j : ℝ) * (idx.2.1.val : ℝ) / (q : ℝ)) * idx.2.2.1 ((idx.1 : ZMod q)⁻¹) *
      idx.2.2.2 ((cMod N q Q idx.1 idx.2.1)⁻¹)
  else 0

private lemma norm_wtIdxR_le (N : ℤ) (q Q : ℕ) (j : ℤ)
    (idx : (ZMod q)ˣ × ZMod q × DirichletCharacter ℂ q × DirichletCharacter ℂ Q) :
    ‖wtIdxR N q Q j idx‖ ≤ 1 := by
  unfold wtIdxR
  split_ifs
  · rw [norm_mul, norm_mul, norm_ee, one_mul]
    calc ‖idx.2.2.1 ((idx.1 : ZMod q)⁻¹)‖ * ‖idx.2.2.2 ((cMod N q Q idx.1 idx.2.1)⁻¹)‖
        ≤ 1 * 1 := mul_le_mul (DirichletCharacter.norm_le_one _ _)
          (DirichletCharacter.norm_le_one _ _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · simp

private lemma GθR_decomp (x : ℝ) {N : ℤ} (hN : N ≠ 0) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ)
    (h : ℕ → ℂ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) {Y : ℕ} (hY : 0 < Y) (θ : ℝ)
    {q Q : ℕ} (hq : 0 < q) [NeZero q] [NeZero Q] (hQ : Q = N.natAbs * q) (hqQ : q ∣ Q) (j : ℤ)
    (hbU : ∀ b ∈ AYR x N k lam Y, IsUnit (b : ZMod Q))
    (hmU : ∀ m ∈ I₁, α m ≠ 0 → IsUnit (m : ZMod Q))
    (hnU : ∀ n ∈ I₂, β n ≠ 0 → IsUnit (n : ZMod Q))
    {Xr : ℝ} (hX : 0 < Xr) (F : ℝ × ℝ → ℂ) (hF : Integrable F)
    (hK : ∀ b ∈ AYR x N k lam Y, ∀ m ∈ I₁, ∀ n ∈ I₂, ∀ a ∈ AYR x N k lam Y, ∀ r ∈ I₁, ∀ s ∈ I₂,
      Kf ψ (Xr / N) ((θ - (j : ℝ) / q) * Y) (wfun Y Xr b m n) (wfun Y Xr a r s) =
        ∫ p : ℝ × ℝ, F p * ((wfun Y Xr b m n : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) *
          ((wfun Y Xr a r s : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ)))
    (hpos : (∀ b ∈ AYR x N k lam Y, 0 < b) ∧ (∀ m ∈ I₁, 0 < m) ∧ (∀ n ∈ I₂, 0 < n)) :
    GθR x N k lam η ψ h I₁ I₂ α β Y θ =
      ((q.totient : ℂ) * (Q.totient : ℂ))⁻¹ *
        ∑ idx : (ZMod q)ˣ × ZMod q × DirichletCharacter ℂ q × DirichletCharacter ℂ Q,
          wtIdxR N q Q j idx *
          ∫ p : ℝ × ℝ, F p *
            Pside (AYR x N k lam Y) I₁ I₂ (wB1 η h Y θ) α β Y Xr idx.2.2.2 p.1 *
            Pside (AYR x N k lam Y) I₁ I₂ (wB2 η h Y θ)
              (fun m => star (α m)) (fun n => star (β n)) Y Xr
              (idx.2.2.2⁻¹ * liftChar hqQ idx.2.2.1 : DirichletCharacter ℂ Q) p.2 := by
  set S := AYR x N k lam Y with hSdef
  have hYr : (Y : ℝ) ≠ 0 := by exact_mod_cast hY.ne'
  set lamv := (θ - (j : ℝ) / q) * Y with hlamv
  have step1 : ∀ a ∈ S, ∀ b ∈ S, ∀ m ∈ I₁, ∀ r ∈ I₁, ∀ n ∈ I₂, ∀ s ∈ I₂,
      ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * star (h b) *
        α m * star (α r) * β n * star (β s) *
        kerθ N ψ Y θ ((b : ℤ) * m * n - (a : ℤ) * r * s) a b =
      ((q.totient : ℂ) * (Q.totient : ℂ))⁻¹ *
        ∑ idx : (ZMod q)ˣ × ZMod q × DirichletCharacter ℂ q × DirichletCharacter ℂ Q,
          wtIdxR N q Q j idx *
            (((wB1 η h Y θ b * idx.2.2.2 (b : ZMod Q)) * (α m * idx.2.2.2 (m : ZMod Q)) *
                (β n * idx.2.2.2 (n : ZMod Q))) *
              ((wB2 η h Y θ a * (idx.2.2.2⁻¹ * liftChar hqQ idx.2.2.1 : DirichletCharacter ℂ Q) (a : ZMod Q)) *
                (star (α r) * (idx.2.2.2⁻¹ * liftChar hqQ idx.2.2.1 : DirichletCharacter ℂ Q) (r : ZMod Q)) *
                (star (β s) * (idx.2.2.2⁻¹ * liftChar hqQ idx.2.2.1 : DirichletCharacter ℂ Q) (s : ZMod Q))) *
              Kf ψ (Xr / N) lamv (wfun Y Xr b m n) (wfun Y Xr a r s)) := by
    intro a ha b hb m hm r hr n hn s hs
    by_cases hαm : α m = 0
    · simp [hαm]
    by_cases hαr : α r = 0
    · simp [hαr]
    by_cases hβn : β n = 0
    · simp [hβn]
    by_cases hβs : β s = 0
    · simp [hβs]
    have hw : (Xr / N) * (wfun Y Xr b m n - wfun Y Xr a r s) =
        (((b : ℤ) * m * n - (a : ℤ) * r * s : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ)) := by
      unfold wfun; push_cast; field_simp
    rw [ker_split hN ψ θ (q := q) j (Xr / N) _ _ _ a b hw hYr]
    have ht : (b : ℤ) * m * n - (a : ℤ) * r * s = ((b * m * n : ℕ) : ℤ) - ((a * r * s : ℕ) : ℤ) := by
      push_cast; ring
    rw [ht]
    have hu : IsUnit ((b * m * n : ℕ) : ZMod Q) := by
      push_cast; exact ((hbU b hb).mul (hmU m hm hαm)).mul (hnU n hn hβn)
    have hv : IsUnit ((a * r * s : ℕ) : ZMod Q) := by
      push_cast; exact ((hbU a ha).mul (hmU r hr hαr)).mul (hnU s hs hβs)
    rw [Phi_eq_unit_sum hN hq hQ hqQ j hu hv]
    set C0 : ℂ := wB1 η h Y θ b * α m * β n * wB2 η h Y θ a * star (α r) * star (β s) *
      Kf ψ (Xr / N) lamv (wfun Y Xr b m n) (wfun Y Xr a r s)
    have hrearr : ∀ z : ℂ,
        ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * star (h b) *
          α m * star (α r) * β n * star (β s) *
          (((q.totient : ℂ) * (Q.totient : ℂ))⁻¹ * z *
            Kf ψ (Xr / N) lamv (wfun Y Xr b m n) (wfun Y Xr a r s) * ee (-(θ * b)) * ee (θ * a)) =
        ((q.totient : ℂ) * (Q.totient : ℂ))⁻¹ * (C0 * z) := by
      intro z; dsimp only [C0]; unfold wB1 wB2; push_cast; ring
    rw [hrearr]
    congr 1
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    refine sum_congr rfl fun r_q _ => sum_congr rfl fun h_q _ => ?_
    by_cases huc : IsUnit (cMod N q Q r_q h_q)
    · simp only [wtIdxR, huc, ite_true, Finset.mul_sum]
      refine sum_congr rfl fun ω _ => sum_congr rfl fun χ _ => ?_
      have hχu : χ ((b * m * n : ℕ) : ZMod Q) =
          χ (b : ZMod Q) * χ (m : ZMod Q) * χ (n : ZMod Q) := by
        push_cast; rw [map_mul, map_mul]
      have hψv : (χ⁻¹ * liftChar hqQ ω : DirichletCharacter ℂ Q) ((a * r * s : ℕ) : ZMod Q) =
          (χ⁻¹ * liftChar hqQ ω : DirichletCharacter ℂ Q) (a : ZMod Q) *
          (χ⁻¹ * liftChar hqQ ω : DirichletCharacter ℂ Q) (r : ZMod Q) *
          (χ⁻¹ * liftChar hqQ ω : DirichletCharacter ℂ Q) (s : ZMod Q) := by
        push_cast; rw [map_mul, map_mul]
      rw [hχu, hψv]; dsimp only [C0]; ring
    · simp only [wtIdxR, huc, ite_false, mul_zero, zero_mul, Finset.sum_const_zero]
  have step2 : GθR x N k lam η ψ h I₁ I₂ α β Y θ =
      ((q.totient : ℂ) * (Q.totient : ℂ))⁻¹ *
        ∑ idx : (ZMod q)ˣ × ZMod q × DirichletCharacter ℂ q × DirichletCharacter ℂ Q,
          ∑ a ∈ S, ∑ b ∈ S, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
            wtIdxR N q Q j idx *
              (((wB1 η h Y θ b * idx.2.2.2 (b : ZMod Q)) * (α m * idx.2.2.2 (m : ZMod Q)) *
                  (β n * idx.2.2.2 (n : ZMod Q))) *
                ((wB2 η h Y θ a * (idx.2.2.2⁻¹ * liftChar hqQ idx.2.2.1 : DirichletCharacter ℂ Q) (a : ZMod Q)) *
                  (star (α r) * (idx.2.2.2⁻¹ * liftChar hqQ idx.2.2.1 : DirichletCharacter ℂ Q) (r : ZMod Q)) *
                  (star (β s) * (idx.2.2.2⁻¹ * liftChar hqQ idx.2.2.1 : DirichletCharacter ℂ Q) (s : ZMod Q))) *
                Kf ψ (Xr / N) lamv (wfun Y Xr b m n) (wfun Y Xr a r s)) := by
    unfold GθR
    calc ∑ a ∈ S, ∑ b ∈ S, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * star (h b) *
            α m * star (α r) * β n * star (β s) *
            kerθ N ψ Y θ ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
        = ∑ a ∈ S, ∑ b ∈ S, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
            ((q.totient : ℂ) * (Q.totient : ℂ))⁻¹ *
              ∑ idx : (ZMod q)ˣ × ZMod q × DirichletCharacter ℂ q × DirichletCharacter ℂ Q,
                wtIdxR N q Q j idx *
                  (((wB1 η h Y θ b * idx.2.2.2 (b : ZMod Q)) * (α m * idx.2.2.2 (m : ZMod Q)) *
                      (β n * idx.2.2.2 (n : ZMod Q))) *
                    ((wB2 η h Y θ a * (idx.2.2.2⁻¹ * liftChar hqQ idx.2.2.1 : DirichletCharacter ℂ Q) (a : ZMod Q)) *
                      (star (α r) * (idx.2.2.2⁻¹ * liftChar hqQ idx.2.2.1 : DirichletCharacter ℂ Q) (r : ZMod Q)) *
                      (star (β s) * (idx.2.2.2⁻¹ * liftChar hqQ idx.2.2.1 : DirichletCharacter ℂ Q) (s : ZMod Q))) *
                    Kf ψ (Xr / N) lamv (wfun Y Xr b m n) (wfun Y Xr a r s)) :=
          sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun m hm =>
            sum_congr rfl fun r hr => sum_congr rfl fun n hn => sum_congr rfl fun s hs =>
              step1 a ha b hb m hm r hr n hn s hs
      _ = ((q.totient : ℂ) * (Q.totient : ℂ))⁻¹ *
            ∑ a ∈ S, ∑ b ∈ S, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
              ∑ idx : (ZMod q)ˣ × ZMod q × DirichletCharacter ℂ q × DirichletCharacter ℂ Q,
                wtIdxR N q Q j idx *
                  (((wB1 η h Y θ b * idx.2.2.2 (b : ZMod Q)) * (α m * idx.2.2.2 (m : ZMod Q)) *
                      (β n * idx.2.2.2 (n : ZMod Q))) *
                    ((wB2 η h Y θ a * (idx.2.2.2⁻¹ * liftChar hqQ idx.2.2.1 : DirichletCharacter ℂ Q) (a : ZMod Q)) *
                      (star (α r) * (idx.2.2.2⁻¹ * liftChar hqQ idx.2.2.1 : DirichletCharacter ℂ Q) (r : ZMod Q)) *
                      (star (β s) * (idx.2.2.2⁻¹ * liftChar hqQ idx.2.2.1 : DirichletCharacter ℂ Q) (s : ZMod Q))) *
                    Kf ψ (Xr / N) lamv (wfun Y Xr b m n) (wfun Y Xr a r s)) := by
          simp only [← Finset.mul_sum]
      _ = _ := by rw [sum6_pull]
  rw [step2]
  congr 1
  refine sum_congr rfl fun idx _ => ?_
  rw [reorder6]
  simp only [← Finset.mul_sum]
  congr 1
  unfold Pside
  simp only [P3_eq_prod]
  have hwpos : ∀ p ∈ S ×ˢ (I₁ ×ˢ I₂), 0 < wfun Y Xr p.1 p.2.1 p.2.2 := by
    intro p hp
    simp only [mem_product] at hp
    have h1 := hpos.1 _ hp.1; have h2 := hpos.2.1 _ hp.2.1; have h3 := hpos.2.2 _ hp.2.2
    unfold wfun
    have : (0 : ℝ) < ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (by positivity)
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
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma half_bound_sum {ι : Type*} [Fintype ι] {Λ T₂ x Ks Kb : ℝ} (hΛ : 0 < Λ) (hT₂ : 0 < T₂)
    (hx : Λ ≤ x) (hKs : 0 ≤ Ks) (hKb : 0 ≤ Kb) (P : ι → ℝ → ℂ) (hP : ∀ i, Continuous (P i))
    (CP : ℝ) (hPb : ∀ i τ, ‖P i τ‖ ≤ CP)
    (hIb : ∀ s, ∑ i : ι, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2 ≤ Kb)
    (hIs : ∀ s, |s| ≤ x → ∑ i : ι, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2 ≤ Ks) :
    ∑ i : ι, ∫⁻ s, ∫⁻ τ, ENNReal.ofReal (wt Λ 0 s * wt T₂ 0 (2 * τ - s) * ‖P i τ‖ ^ 2) ≤
      ENNReal.ofReal ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)) := by
  have hT : 0 < T₂ / 2 := by positivity
  have inner : ∀ i s, ∫⁻ τ, ENNReal.ofReal (wt Λ 0 s * wt T₂ 0 (2 * τ - s) * ‖P i τ‖ ^ 2) =
      ENNReal.ofReal (wt Λ 0 s) * ENNReal.ofReal (∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2) := by
    intro i s
    have hint := integrable_wt_mul hT (s / 2) (P i) (hP i) CP (hPb i)
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun τ => mul_nonneg (wt_nonneg hT _ _) (by positivity)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun τ => ?_
    rw [← ENNReal.ofReal_mul (wt_nonneg hΛ _ _), wt_two_mul hT₂, mul_assoc]
  have hmeas : ∀ i ∈ (Finset.univ : Finset ι), Measurable fun s : ℝ =>
      ∫⁻ τ, ENNReal.ofReal (wt Λ 0 s * wt T₂ 0 (2 * τ - s) * ‖P i τ‖ ^ 2) := by
    intro i _
    have hc : Continuous fun p : ℝ × ℝ =>
        wt Λ 0 p.1 * wt T₂ 0 (2 * p.2 - p.1) * ‖P i p.2‖ ^ 2 := by
      have := continuous_wt hΛ 0; have := continuous_wt hT₂ 0; have := hP i; fun_prop
    exact hc.measurable.ennreal_ofReal.lintegral_prod_right'
  have hswap : (∑ i : ι, ∫⁻ s, ∫⁻ τ,
        ENNReal.ofReal (wt Λ 0 s * wt T₂ 0 (2 * τ - s) * ‖P i τ‖ ^ 2)) =
      ∫⁻ s, ENNReal.ofReal (wt Λ 0 s) *
        ENNReal.ofReal (∑ i : ι, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2) := by
    rw [← lintegral_sum_eq hmeas]
    refine lintegral_congr fun s => ?_
    simp_rw [inner, ← Finset.mul_sum]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      integral_nonneg fun τ => mul_nonneg (wt_nonneg hT _ _) (by positivity))]
  have hpt : ∀ s, ENNReal.ofReal (wt Λ 0 s) *
      ENNReal.ofReal (∑ i : ι, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2) ≤
      ENNReal.ofReal ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹) := by
    intro s
    rw [← ENNReal.ofReal_mul (wt_nonneg hΛ _ _)]
    apply ENNReal.ofReal_le_ofReal
    have hw0 := wt_nonneg hΛ 0 s
    have hinv : 0 ≤ (1 + (s / Λ) ^ 2)⁻¹ := by positivity
    by_cases hs : |s| ≤ x
    · calc wt Λ 0 s * ∑ i : ι, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2
          ≤ wt Λ 0 s * Ks := mul_le_mul_of_nonneg_left (hIs s hs) hw0
        _ ≤ (1 + (s / Λ) ^ 2)⁻¹ * Ks := mul_le_mul_of_nonneg_right (wt_le_inv_sq hΛ s) hKs
        _ ≤ (Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (Λ / x)]) hinv
    · push Not at hs
      calc wt Λ 0 s * ∑ i : ι, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2
          ≤ wt Λ 0 s * Kb := mul_le_mul_of_nonneg_left (hIb s) hw0
        _ ≤ (2 * (Λ / x) ^ 2 * (1 + (s / Λ) ^ 2)⁻¹) * Kb :=
            mul_le_mul_of_nonneg_right (wt_tail hΛ hx s hs) hKb
        _ ≤ (Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹ := by
            rw [show (2 * (Λ / x) ^ 2 * (1 + (s / Λ) ^ 2)⁻¹) * Kb =
              (2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹ by ring]
            exact mul_le_mul_of_nonneg_right (by linarith) hinv
  rw [hswap]
  calc ∫⁻ s, ENNReal.ofReal (wt Λ 0 s) *
        ENNReal.ofReal (∑ i : ι, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P i τ‖ ^ 2)
      ≤ ∫⁻ s, ENNReal.ofReal ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹) :=
        lintegral_mono hpt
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
  set A : ℝ → ℝ := wt Λ 0
  set B : ℝ → ℝ := wt T₂ 0
  have hAc : Continuous A := continuous_wt hΛ 0
  have hBc : Continuous B := continuous_wt hT₂ 0
  have hA0 : ∀ s, 0 ≤ A s := wt_nonneg hΛ 0
  have hB0 : ∀ s, 0 ≤ B s := wt_nonneg hT₂ 0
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
    apply ENNReal.ofReal_le_ofReal
    rw [norm_mul, norm_mul]
    have hamgm : ‖P₁ i τ₁‖ * ‖P₂ (σ i) τ₂‖ ≤ (‖P₁ i τ₁‖ ^ 2 + ‖P₂ (σ i) τ₂‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖P₁ i τ₁‖ - ‖P₂ (σ i) τ₂‖)]
    calc ‖F (τ₁, τ₂)‖ * ‖P₁ i τ₁‖ * ‖P₂ (σ i) τ₂‖ = ‖F (τ₁, τ₂)‖ * (‖P₁ i τ₁‖ * ‖P₂ (σ i) τ₂‖) := by ring
      _ ≤ (K₀ * A (τ₁ + τ₂) * B (τ₁ - τ₂)) * ((‖P₁ i τ₁‖ ^ 2 + ‖P₂ (σ i) τ₂‖ ^ 2) / 2) :=
          mul_le_mul (hF τ₁ τ₂) hamgm (by positivity)
            (by have := hA0 (τ₁ + τ₂); have := hB0 (τ₁ - τ₂); positivity)
      _ = K₀ / 2 * (g₁ i (τ₁, τ₂) + g₂ (σ i) (τ₁, τ₂)) := by dsimp only [g₁, g₂]; ring
  have hI1_eq : ∀ i, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₁ i p) =
      ∫⁻ s, ∫⁻ τ, ENNReal.ofReal (A s * B (2 * τ - s) * ‖P₁ i τ‖ ^ 2) := by
    intro i
    rw [Measure.volume_eq_prod, lintegral_prod _ ((hg₁c i).measurable.ennreal_ofReal.aemeasurable)]
    have hsub : ∀ τ₁, ∫⁻ τ₂, ENNReal.ofReal (g₁ i (τ₁, τ₂)) =
        ∫⁻ s, ENNReal.ofReal (A s * B (2 * τ₁ - s) * ‖P₁ i τ₁‖ ^ 2) := fun τ₁ => by
      rw [← lintegral_add_left_eq_self
        (fun s => ENNReal.ofReal (A s * B (2 * τ₁ - s) * ‖P₁ i τ₁‖ ^ 2)) τ₁]
      exact lintegral_congr fun τ₂ => by
        dsimp only [g₁]; rw [show 2 * τ₁ - (τ₁ + τ₂) = τ₁ - τ₂ by ring]
    simp_rw [hsub]
    exact lintegral_lintegral_swap (by
      have := hP₁ i; exact (Continuous.measurable (by fun_prop)).ennreal_ofReal.aemeasurable)
  have hI2_eq : ∀ j, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₂ j p) =
      ∫⁻ s, ∫⁻ τ, ENNReal.ofReal (A s * B (2 * τ - s) * ‖P₂ j τ‖ ^ 2) := by
    intro j
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ ((hg₂c j).measurable.ennreal_ofReal.aemeasurable)]
    have hsub : ∀ τ₂, ∫⁻ τ₁, ENNReal.ofReal (g₂ j (τ₁, τ₂)) =
        ∫⁻ s, ENNReal.ofReal (A s * B (2 * τ₂ - s) * ‖P₂ j τ₂‖ ^ 2) := fun τ₂ => by
      rw [← lintegral_add_left_eq_self
        (fun s => ENNReal.ofReal (A s * B (2 * τ₂ - s) * ‖P₂ j τ₂‖ ^ 2)) τ₂]
      refine lintegral_congr fun τ₁ => ?_
      dsimp only [g₂, B, wt]; congr 4
      · ring
      · rw [show τ₁ - τ₂ - 0 = -(2 * τ₂ - (τ₂ + τ₁) - 0) by ring, abs_neg]
    simp_rw [hsub]
    exact lintegral_lintegral_swap (by
      have := hP₂ j; exact (Continuous.measurable (by fun_prop)).ennreal_ofReal.aemeasurable)
  have hI1 : ∑ i : ι, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₁ i p) ≤ ENNReal.ofReal R := by
    simp_rw [hI1_eq]; exact half_bound_sum hΛ hT₂ hx hKs hKb P₁ hP₁ CP hb₁ hI₁b hI₁s
  have hI2 : ∑ i : ι, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₂ (σ i) p) ≤ ENNReal.ofReal R := by
    rw [Equiv.sum_comp σ (fun j => ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₂ j p))]
    simp_rw [hI2_eq]; exact half_bound_sum hΛ hT₂ hx hKs hKb P₂ hP₂ CP hb₂ hI₂b hI₂s
  have htot : ∑ i : ι, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ i p.1 * P₂ (σ i) p.2‖ ≤
      ENNReal.ofReal (K₀ * R) := by
    calc ∑ i : ι, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ i p.1 * P₂ (σ i) p.2‖
        ≤ ∑ i : ι, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (K₀ / 2) *
            (ENNReal.ofReal (g₁ i p) + ENNReal.ofReal (g₂ (σ i) p)) :=
          Finset.sum_le_sum fun i _ => lintegral_mono (hpt i)
      _ = ∑ i : ι, ENNReal.ofReal (K₀ / 2) *
            ((∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₁ i p)) +
              ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₂ (σ i) p)) :=
          sum_congr rfl fun i _ => by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_add_left ((hg₁c i).measurable.ennreal_ofReal)]
      _ = ENNReal.ofReal (K₀ / 2) *
            ((∑ i : ι, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₁ i p)) +
              ∑ i : ι, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₂ (σ i) p)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ ENNReal.ofReal (K₀ / 2) * (ENNReal.ofReal R + ENNReal.ofReal R) := by gcongr
      _ = ENNReal.ofReal (K₀ * R) := by
          rw [← ENNReal.ofReal_add hR0 hR0, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hne : ∀ i ∈ (Finset.univ : Finset ι),
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ i p.1 * P₂ (σ i) p.2‖ ≠ ⊤ := fun i hi =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (fun _ _ => bot_le) hi).trans htot)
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
    ∫ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2 ≤
      CB ^ 2 * ∫ τ, wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2 := by
  have hint := integrable_wt_mul hT (s / 2) (fun τ => Ms τ * Ns τ) (by fun_prop) CMN hMNb
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun τ =>
    mul_nonneg (wt_nonneg hT _ _) (by positivity)) (hint.const_mul _)
    (Filter.Eventually.of_forall fun τ => ?_)
  simp only
  rw [hP τ, mul_pow]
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
  set Jc : Set ℝ := {τ | x ^ 2 < |τ - s / 2|}
  set E := excSet x s ρ Bs
  have hJcm : MeasurableSet Jc :=
    measurableSet_lt measurable_const ((measurable_id.sub_const _).abs)
  have hEm : MeasurableSet E := measurableSet_excSet x s ρ Bs hBc
  have hint := integrable_wt_mul hT (s / 2) (fun τ => Ms τ * Ns τ) (by fun_prop) CMN hMNb
  set g : ℝ → ℝ := fun τ => wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2
  set f₁ : ℝ → ℝ := Jc.indicator (fun τ => CB ^ 2 * g τ)
  set f₂ : ℝ → ℝ := fun τ => ρ ^ 2 * g τ
  set f₃ : ℝ → ℝ := E.indicator (fun τ => CB ^ 2 * KM ^ 2 * ‖Ns τ‖ ^ 2)
  have hi₁ : Integrable f₁ := (hint.const_mul _).indicator hJcm
  have hi₂ : Integrable f₂ := hint.const_mul _
  have hi₃ : Integrable f₃ := by
    rw [integrable_indicator_iff hEm]
    exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.inter_subset_left
  have hg0 : ∀ τ, 0 ≤ g τ := fun τ => mul_nonneg (wt_nonneg hT _ _) (by positivity)
  have hpt : ∀ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2 ≤ f₁ τ + f₂ τ + f₃ τ := by
    intro τ
    have hw0 := wt_nonneg hT (s / 2) τ
    have hw1 := wt_le_one hT (s / 2) τ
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
          rw [Set.mem_Icc] at hJ
          have hs' := abs_le.mp hs
          have : x / 2 + x ^ 2 ≤ x ^ 3 := by nlinarith
          rw [abs_le]; constructor <;> nlinarith
        have hM2 : ‖Ms τ‖ ^ 2 ≤ KM ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM τ hτ) 2
        have : wt T (s / 2) τ * (‖Bs τ‖ ^ 2 * ‖Ms τ * Ns τ‖ ^ 2) ≤ f₃ τ := by
          rw [this, norm_mul, mul_pow]
          have e1 : ‖Bs τ‖ ^ 2 * (‖Ms τ‖ ^ 2 * ‖Ns τ‖ ^ 2) ≤ CB ^ 2 * (KM ^ 2 * ‖Ns τ‖ ^ 2) :=
            mul_le_mul hB2 (mul_le_mul_of_nonneg_right hM2 (sq_nonneg _))
              (by positivity) (by positivity)
          nlinarith [mul_le_mul_of_nonneg_right hw1 (by positivity : 0 ≤ ‖Bs τ‖ ^ 2 * (‖Ms τ‖ ^ 2 * ‖Ns τ‖ ^ 2))]
        linarith
  have hlhs : Integrable (fun τ => wt T (s / 2) τ * ‖P τ‖ ^ 2) := by
    refine Integrable.mono' ((hi₁.add hi₂).add hi₃) ?_ (Filter.Eventually.of_forall fun τ => ?_)
    · have hPm : AEStronglyMeasurable (fun τ => ‖P τ‖ ^ 2) volume := by
        have : (fun τ => ‖P τ‖ ^ 2) = fun τ => (‖Bs τ‖ * ‖Ms τ * Ns τ‖) ^ 2 := by
          funext τ; rw [hP τ]
        rw [this]; exact (Continuous.aestronglyMeasurable (by fun_prop))
      exact (continuous_wt hT (s / 2)).aestronglyMeasurable.mul hPm
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wt_nonneg hT _ _) (by positivity))]
      exact hpt τ
  have e1 : Integrable (fun τ => f₁ τ + f₂ τ) := hi₁.add hi₂
  calc ∫ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2 ≤ ∫ τ, (f₁ τ + f₂ τ + f₃ τ) :=
        integral_mono hlhs (e1.add hi₃) hpt
    _ = (∫ τ, f₁ τ) + (∫ τ, f₂ τ) + ∫ τ, f₃ τ := by
        rw [integral_add e1 hi₃, integral_add hi₁ hi₂]
    _ = CB ^ 2 * (∫ τ in Jc, wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2) +
        ρ ^ 2 * (∫ τ, wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2) +
        CB ^ 2 * KM ^ 2 * (∫ τ in E, ‖Ns τ‖ ^ 2) := by
        dsimp only [f₁, f₂, f₃, g]
        rw [integral_indicator hJcm, integral_const_mul, integral_const_mul,
          integral_indicator hEm, integral_const_mul]

private lemma conv_char_eq (I₁ I₂ : Finset ℕ) (f g : ℕ → ℂ) (U : ℕ)
    (hI : ∀ m ∈ I₁, ∀ n ∈ I₂, 1 ≤ m * n ∧ m * n ≤ U)
    {Q : ℕ} (χ : DirichletCharacter ℂ Q) (τ : ℝ) :
    (∑ m ∈ I₁, (f m * χ (m : ZMod Q)) * (m : ℂ) ^ (Complex.I * (τ : ℂ))) *
        (∑ n ∈ I₂, (g n * χ (n : ZMod Q)) * (n : ℂ) ^ (Complex.I * (τ : ℂ))) =
      ∑ u ∈ Icc 1 U, conv I₁ I₂ f g u * χ (u : ZMod Q) * (u : ℂ) ^ (Complex.I * (τ : ℂ)) := by
  rw [conv_eq I₁ I₂ (fun m => f m * χ (m : ZMod Q)) (fun n => g n * χ (n : ZMod Q)) U hI τ]
  refine sum_congr rfl fun u _ => ?_
  congr 1; unfold conv; rw [Finset.sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun n _ => ?_
  split_ifs with h
  · rw [← h, Nat.cast_mul, map_mul]; ring
  · simp

private theorem side_hybrid_sum {x K CB KM ρ KN T : ℝ} {M₁ M₂ a b c₂ d₂ Q : ℕ} [NeZero Q]
    (hx : 2 ≤ x) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (ha : M₁ ≤ a) (hb : b ≤ 2 * M₁)
    (hc : M₂ ≤ c₂) (hd : d₂ ≤ 2 * M₂)
    (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hKM : 0 ≤ KM) (hρ : 0 ≤ ρ) (hT : 0 < T) (hTx : T ≤ x ^ 2)
    (C31 : ℝ) (_hC31 : 0 < C31)
    (hdiv : ∀ y : ℝ, 3 ≤ y →
      ∑ u ∈ Icc 1 ⌊y⌋₊, ((u.divisors.card : ℝ) ^ 2) ≤ C31 * y * Real.log y ^ 3)
    (Sset : Finset ℕ) (hSpos : ∀ b' ∈ Sset, 0 < b') {Yr Xr : ℝ} (hYr : 0 < Yr) (hXr : 0 < Xr)
    (wB f g : ℕ → ℂ) (hf : ∀ m, ‖f m‖ ≤ K) (hg : ∀ n, ‖g n‖ ≤ K)
    (hB : ∀ (χ : DirichletCharacter ℂ Q) (τ : ℝ),
      ‖∑ b' ∈ Sset, (wB b' * χ (b' : ZMod Q)) * (b' : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤ CB)
    (hM : ∀ (χ : DirichletCharacter ℂ Q) (τ : ℝ), |τ| ≤ x ^ 3 →
      ‖∑ m ∈ Ioc a b, (f m * χ (m : ZMod Q)) * (m : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤ KM)
    (hLS : ∀ s : ℝ, |s| ≤ x →
      ∑ χ : DirichletCharacter ℂ Q,
        ∫ τ in excSet x s ρ (fun τ =>
          ∑ b' ∈ Sset, (wB b' * χ (b' : ZMod Q)) * (b' : ℂ) ^ (Complex.I * (τ : ℂ))),
          ‖∑ n ∈ Ioc c₂ d₂, (g n * χ (n : ZMod Q)) * (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 ≤ KN) :
    let U : ℝ := ((4 * M₁ * M₂ : ℕ) : ℝ)
    let S₂ : ℝ := K ^ 4 * (C31 * U * Real.log U ^ 3)
    (∀ s, ∑ χ : DirichletCharacter ℂ Q,
        ∫ τ, wt T (s / 2) τ * ‖Pside Sset (Ioc a b) (Ioc c₂ d₂) wB f g Yr Xr χ τ‖ ^ 2 ≤
      CB ^ 2 * (80 * (Q.totient : ℝ) * (T + U / (Q : ℝ)) * S₂)) ∧
    (∀ s, |s| ≤ x → ∑ χ : DirichletCharacter ℂ Q,
        ∫ τ, wt T (s / 2) τ * ‖Pside Sset (Ioc a b) (Ioc c₂ d₂) wB f g Yr Xr χ τ‖ ^ 2 ≤
      CB ^ 2 * (304 * (T / x ^ 2) ^ 3 * (Q.totient : ℝ) * (T + U / (Q : ℝ)) * S₂) +
      ρ ^ 2 * (80 * (Q.totient : ℝ) * (T + U / (Q : ℝ)) * S₂) +
      CB ^ 2 * KM ^ 2 * KN) := by
  set U_nat : ℕ := 4 * M₁ * M₂ with hU_nat
  set U : ℝ := (U_nat : ℝ) with hU
  set S₂ : ℝ := K ^ 4 * (C31 * U * Real.log U ^ 3)
  have hI1 : ∀ m ∈ Ioc a b, 0 < m := fun m hm => by have := (mem_Ioc.mp hm).1; omega
  have hI2 : ∀ n ∈ Ioc c₂ d₂, 0 < n := fun n hn => by have := (mem_Ioc.mp hn).1; omega
  have hUI : ∀ m ∈ Ioc a b, ∀ n ∈ Ioc c₂ d₂, 1 ≤ m * n ∧ m * n ≤ U_nat := by
    intro m hm n hn
    obtain ⟨hm1, hm2⟩ := mem_Ioc.mp hm; obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul (by omega) (by omega)
      _ = U_nat := by rw [hU_nat]; ring
  have hU1 : (1 : ℝ) ≤ U := by rw [hU]; exact_mod_cast (by rw [hU_nat]; nlinarith : 1 ≤ U_nat)
  have hU3 : (3 : ℝ) ≤ U := by
    have : (4 : ℝ) ≤ U := by rw [hU]; exact_mod_cast (by rw [hU_nat]; nlinarith : 4 ≤ U_nat)
    linarith
  have hS_bound : ∑ u ∈ Icc 1 ⌊U⌋₊, ‖conv (Ioc a b) (Ioc c₂ d₂) f g u‖ ^ 2 ≤ S₂ := by
    calc ∑ u ∈ Icc 1 ⌊U⌋₊, ‖conv (Ioc a b) (Ioc c₂ d₂) f g u‖ ^ 2
        ≤ ∑ u ∈ Icc 1 ⌊U⌋₊, K ^ 4 * ((u.divisors.card : ℝ) ^ 2) :=
          sum_le_sum fun u hu => by
            have h1 := norm_conv_le (Ioc a b) (Ioc c₂ d₂) f g K hK hf hg u (mem_Icc.mp hu).1
            calc ‖conv (Ioc a b) (Ioc c₂ d₂) f g u‖ ^ 2 ≤ (K ^ 2 * u.divisors.card) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) h1 2
              _ = K ^ 4 * ((u.divisors.card : ℝ) ^ 2) := by ring
      _ = K ^ 4 * ∑ u ∈ Icc 1 ⌊U⌋₊, ((u.divisors.card : ℝ) ^ 2) := by rw [Finset.mul_sum]
      _ ≤ S₂ := mul_le_mul_of_nonneg_left (hdiv U hU3) (by positivity)
  set Bs : DirichletCharacter ℂ Q → ℝ → ℂ :=
    fun χ τ => ∑ b' ∈ Sset, (wB b' * χ (b' : ZMod Q)) * (b' : ℂ) ^ (Complex.I * (τ : ℂ))
  set Ms : DirichletCharacter ℂ Q → ℝ → ℂ :=
    fun χ τ => ∑ m ∈ Ioc a b, (f m * χ (m : ZMod Q)) * (m : ℂ) ^ (Complex.I * (τ : ℂ))
  set Ns : DirichletCharacter ℂ Q → ℝ → ℂ :=
    fun χ τ => ∑ n ∈ Ioc c₂ d₂, (g n * χ (n : ZMod Q)) * (n : ℂ) ^ (Complex.I * (τ : ℂ))
  have hconv : ∀ χ τ, Ms χ τ * Ns χ τ =
      ∑ u ∈ Icc 1 ⌊U⌋₊, conv (Ioc a b) (Ioc c₂ d₂) f g u * χ (u : ZMod Q) *
        (u : ℂ) ^ (Complex.I * (τ : ℂ)) := fun χ τ => by
    rw [hU, Nat.floor_natCast]; exact conv_char_eq (Ioc a b) (Ioc c₂ d₂) f g U_nat hUI χ τ
  have hMV : ∀ s, ∑ χ : DirichletCharacter ℂ Q,
      ∫ τ, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2 ≤
        80 * (Q.totient : ℝ) * (T + U / (Q : ℝ)) * S₂ := fun s => by
    have h113 := ((Conjectures.Goldbach.KcShiftLem113HybridMeanValue Q 0 0 U le_rfl hU1
      (conv (Ioc a b) (Ioc c₂ d₂) f g)).2 T (s / 2) hT).1
    simp_rw [hconv]; exact h113.trans (mul_le_mul_of_nonneg_left hS_bound (by positivity))
  have hTail : ∀ s, ∑ χ : DirichletCharacter ℂ Q,
      ∫ τ in {τ | x ^ 2 < |τ - s / 2|}, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2 ≤
        304 * (T / x ^ 2) ^ 3 * (Q.totient : ℝ) * (T + U / (Q : ℝ)) * S₂ := fun s => by
    have h113 := ((Conjectures.Goldbach.KcShiftLem113HybridMeanValue Q 0 0 U le_rfl hU1
      (conv (Ioc a b) (Ioc c₂ d₂) f g)).2 T (s / 2) hT).2 (x ^ 2) hTx
    simp_rw [hconv]; exact h113.trans (mul_le_mul_of_nonneg_left hS_bound (by positivity))
  have hMNb : ∀ χ τ, ‖Ms χ τ * Ns χ τ‖ ≤
      (∑ m ∈ Ioc a b, ‖f m * χ (m : ZMod Q)‖) * ∑ n ∈ Ioc c₂ d₂, ‖g n * χ (n : ZMod Q)‖ := fun χ τ => by
    rw [norm_mul]
    exact mul_le_mul (norm_dpoly_le _ hI1 _ τ) (norm_dpoly_le _ hI2 _ τ) (norm_nonneg _)
      (sum_nonneg fun _ _ => norm_nonneg _)
  have hPfac : ∀ χ τ, ‖Pside Sset (Ioc a b) (Ioc c₂ d₂) wB f g Yr Xr χ τ‖ =
      ‖Bs χ τ‖ * ‖Ms χ τ * Ns χ τ‖ := fun χ τ =>
    norm_P3 Sset (Ioc a b) (Ioc c₂ d₂) hSpos hI1 hI2 _ _ _ hYr hXr τ
  refine ⟨fun s => ?_, fun s hs => ?_⟩
  · calc ∑ χ : DirichletCharacter ℂ Q,
          ∫ τ, wt T (s / 2) τ * ‖Pside Sset (Ioc a b) (Ioc c₂ d₂) wB f g Yr Xr χ τ‖ ^ 2
        ≤ ∑ χ : DirichletCharacter ℂ Q,
          CB ^ 2 * ∫ τ, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2 :=
          Finset.sum_le_sum fun χ _ => side_big_single hT s (Bs χ) (Ms χ) (Ns χ) _
            (continuous_dpoly _ hI1 _) (continuous_dpoly _ hI2 _) (hPfac χ) (hB χ) _ (hMNb χ)
      _ = CB ^ 2 * ∑ χ : DirichletCharacter ℂ Q, ∫ τ, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ CB ^ 2 * (80 * (Q.totient : ℝ) * (T + U / (Q : ℝ)) * S₂) :=
          mul_le_mul_of_nonneg_left (hMV s) (by positivity)
  · calc ∑ χ : DirichletCharacter ℂ Q,
          ∫ τ, wt T (s / 2) τ * ‖Pside Sset (Ioc a b) (Ioc c₂ d₂) wB f g Yr Xr χ τ‖ ^ 2
        ≤ ∑ χ : DirichletCharacter ℂ Q,
            (CB ^ 2 * (∫ τ in {τ | x ^ 2 < |τ - s / 2|}, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2) +
            ρ ^ 2 * (∫ τ, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2) +
            CB ^ 2 * KM ^ 2 * (∫ τ in excSet x s ρ (Bs χ), ‖Ns χ τ‖ ^ 2)) :=
          Finset.sum_le_sum fun χ _ => side_split_single hT hCB hKM hρ hx s hs (Bs χ) (Ms χ) (Ns χ) _
            (continuous_dpoly _ hSpos _) (continuous_dpoly _ hI1 _) (continuous_dpoly _ hI2 _)
            (hPfac χ) (hB χ) _ (hMNb χ) (hM χ)
      _ = CB ^ 2 * (∑ χ : DirichletCharacter ℂ Q,
            ∫ τ in {τ | x ^ 2 < |τ - s / 2|}, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2) +
          ρ ^ 2 * (∑ χ : DirichletCharacter ℂ Q,
            ∫ τ, wt T (s / 2) τ * ‖Ms χ τ * Ns χ τ‖ ^ 2) +
          CB ^ 2 * KM ^ 2 * (∑ χ : DirichletCharacter ℂ Q,
            ∫ τ in excSet x s ρ (Bs χ), ‖Ns χ τ‖ ^ 2) := by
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
  have hb' := AYR_mem.mp hb
  exact ⟨hb'.1.1, hb'.1.2, Nat.pos_of_ne_zero hb'.2.1.ne_zero⟩

private lemma AYR_subset_AY {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {Y : ℕ}
    (hpos : 0 < lam 1) (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    AYR x N k lam Y ⊆ AY x N k lam Y := by
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet x N k lam i) (markSet x N k lam j) :=
    fun i j hij => Finset.disjoint_left.mpr (markSet_disj hpos hsep i j hij)
  intro b hb
  have hb' := AYR_mem.mp hb
  exact (AY_mem Y b).mpr
    ⟨hb'.1, ((inAR_iff_inA_coprime hdisj (Nat.pos_of_ne_zero hb'.2.1.ne_zero)).mp hb'.2).1⟩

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
  refine Finset.prod_pos fun i _ =>
    Finset.sum_pos (fun ℓ hℓ => by have := (Finset.mem_filter.mp hℓ).2.1.pos; positivity)
      ⟨KcFew.sel (markSetR x N k lam) b i, (KcFew.sel_mem hAdm i).1⟩

private lemma norm_BsR_le {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB0 : 0 < B₀) (hL1 : 1 < Real.log x) (Y : ℕ)
    {Q : ℕ} (wB : ℕ → ℂ) (hw : ∀ b, ‖wB b‖ ≤ 1) (χ : DirichletCharacter ℂ Q) (τ : ℝ) :
    ‖∑ b ∈ AYR x N k lam Y, (wB b * χ (b : ZMod Q)) * (b : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤
      4 * (Y : ℝ) * VmassR x N k lam := by
  refine le_trans (norm_sum_le _ _) (le_trans ?_ (card_AYR_le hF hB0 hL1 Y))
  rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine sum_le_sum fun b hb => ?_
  rw [norm_mul, norm_mul, norm_natCpowI (AYR_range hb).2.2, mul_one]
  calc ‖wB b‖ * ‖χ (b : ZMod Q)‖ ≤ 1 * 1 :=
        mul_le_mul (hw b) (DirichletCharacter.norm_le_one χ _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma lem114_meas (θ₂ B : ℝ) (hθ : 0 < θ₂) (hθ1 : θ₂ < 1 / 2) (hB : 2 ≤ B)
    (k : ℕ) (hk : 1 ≤ k) (D₁ : ℝ) (hD₁ : 0 < D₁) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
      ∀ lam : ℕ → ℝ, ∀ Y : ℝ, ∀ g : ℕ → ℂ, KcFew.fam k B θ₂ x lam Y g →
        ∀ (Q : ℕ) [NeZero Q], 1 ≤ Q → (Q : ℝ) ≤ x → ∀ ω₀ : DirichletCharacter ℂ Q,
          ∀ n₁ : ℕ, (4 * Y) ^ n₁ ≤ (Q : ℝ) * x ^ 2 → (Q : ℝ) * x ^ 2 < (4 * Y) ^ (n₁ + 1) →
            ∀ T₀ T : ℝ, 0 ≤ T → T ≤ 4 * x ^ 2 →
              (∑ ψ : DirichletCharacter ℂ Q,
                KcFew.meas k θ₂ x lam N g Q (ψ * ω₀) ((Real.log x) ^ (-D₁)) T₀ T) ≤
                x ^ ((6 * D₁ + 3 * (k : ℝ) + 4) / B) :=
  (Conjectures.Goldbach.KcShiftLem114FewCharacterFrequency θ₂ B hθ hθ1 hB k hk).2 D₁ hD₁

private theorem exc_bound_114 (θ₂ B D₁ : ℝ) (hθ : 0 < θ₂) (hθ1 : θ₂ < 1 / 2) (hB : 2 ≤ B)
    (k : ℕ) (hk : 1 ≤ k) (hD₁ : 0 < D₁) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ (N : ℤ), N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
      ∀ (lam : ℕ → ℝ) (Y : ℕ), Family x k lam B θ₂ → (AYR x N k lam Y).Nonempty →
      ∀ (Q : ℕ) [NeZero Q], 1 ≤ Q → (Q : ℝ) ≤ x →
      ∀ wB : ℕ → ℂ, (∀ b, ‖wB b‖ ≤ 1) → (∀ b, ¬ (Y ≤ b ∧ b ≤ 4 * Y) → wB b = 0) →
      ∀ s : ℝ,
        ∑ χ : DirichletCharacter ℂ Q,
          volume.real (excSet x s (VmassR x N k lam * (Y : ℝ) * Real.log x ^ (-D₁))
            (fun τ => ∑ b ∈ AYR x N k lam Y,
              (wB b * χ (b : ZMod Q)) * (b : ℂ) ^ (Complex.I * (τ : ℂ)))) ≤
          x ^ ((6 * D₁ + 3 * (k : ℝ) + 4) / B) := by
  set θ' := (θ₂ + 1 / 2) / 2 with hθ'
  have hθ'0 : 0 < θ' := by rw [hθ']; linarith
  have hθ'1 : θ' < 1 / 2 := by rw [hθ']; linarith
  have hθθ' : θ₂ < θ' := by rw [hθ']; linarith
  obtain ⟨x₁, hx₁, hmeas⟩ := lem114_meas θ' B hθ'0 hθ'1 hB k hk D₁ hD₁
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
        have := lam_le_top hpos hsep i
        have := Real.log_le_log hxpos (by linarith : x ≤ 5 * x)
        exact Real.exp_le_exp.mpr (by linarith [hF.2.1]))
      have := Nat.le_floor h3; omega
    · rintro ⟨_, hp, h1, h2, hnd⟩
      refine ⟨⟨hp.one_lt.le, Nat.le_floor (le_trans h2 (Real.exp_le_exp.mpr ?_))⟩, hp, h1, h2, hnd⟩
      linarith [lam_le_top hpos hsep i, hF.2.1]
  have hInA : ∀ a, KcFew.inA k θ' x lam N a ↔ InAR x N k lam a := fun a => by
    simp only [KcFew.inA, InAR, hP]
  have hV : KcFew.V k θ' x lam N = VmassR x N k lam := by simp only [KcFew.V, VmassR, hP]
  have hsubAY : AYR x N k lam Y ⊆ AY x N k lam Y := AYR_subset_AY hpos hsep
  have hbig : ∀ b ∈ AYR x N k lam Y, (b : ℝ) ≤ Real.exp (2 * L ^ θ') := fun b hb =>
    le_trans (AY_upper hpos hsep (hsubAY hb)) (by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith [hF.2.1]))
  have hsub : AYR x N k lam Y ⊆ KcFew.Aset k θ' x lam N := fun b hb => by
    have hb' := AYR_mem.mp hb
    simp only [KcFew.Aset, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.pos_of_ne_zero hb'.2.1.ne_zero, Nat.le_floor (hbig b hb)⟩, (hInA b).mpr hb'.2⟩
  obtain ⟨b₀, hb₀⟩ := hne
  have hb₀' := AYR_mem.mp hb₀
  have hY0 : 0 < Y := by
    have h2 : (1 : ℝ) < b₀ := lt_of_le_of_lt (Real.one_le_exp hpos.le) (AY_lower hpos hsep hk (hsubAY hb₀))
    have : 1 < b₀ := by exact_mod_cast h2
    omega
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY0
  have hVpos := VmassR_pos ⟨b₀, hb₀⟩
  set g : ℕ → ℂ := fun b => ((b : ℂ) / (Y : ℂ)) * wB b with hg
  have hfam : KcFew.fam k B θ' x lam (Y : ℝ) g := by
    refine ⟨hF.1, le_trans hF.2.1 hθle, hsep, ?_, ?_, ?_, ?_⟩
    · have h1 := AY_lower hpos hsep hk (hsubAY hb₀)
      have h3 : L ^ B ≤ Real.exp (lam 1) := by
        rw [Real.rpow_def_of_pos hLpos, mul_comm]; exact Real.exp_le_exp.mpr hF.1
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
    have hY1r : (1 : ℝ) ≤ Y := by exact_mod_cast hY0
    linarith
  have hQx2 : (1 : ℝ) ≤ (Q : ℝ) * x ^ 2 := by
    have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
    nlinarith [le_trans hx₁ hx1]
  obtain ⟨n₁, hn₁, hn₂⟩ := exists_nat_pow_near hQx2 h4Y
  have hm := hmeas x hx1 N hN hNx lam (Y : ℝ) g hfam Q hQ1 hQx 1 n₁ hn₁ hn₂
    (s / 2 - x ^ 2) (2 * x ^ 2) (by positivity) (by nlinarith)
  refine le_trans (le_of_eq ?_) hm
  refine sum_congr rfl fun χ _ => ?_
  rw [mul_one]; unfold KcFew.meas excSet
  congr 1; rw [show s / 2 - x ^ 2 + 2 * x ^ 2 = s / 2 + x ^ 2 by ring]
  congr 1; ext τ; simp only [Set.mem_ofPred_eq]
  have hBg : KcFew.Bg k θ' x lam N g Q χ τ =
      (1 / ((VmassR x N k lam * (Y : ℝ) : ℝ) : ℂ)) *
        ∑ b ∈ AYR x N k lam Y, (wB b * χ (b : ZMod Q)) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) := by
    unfold KcFew.Bg; rw [hV]
    have hsum : ∑ b ∈ KcFew.Aset k θ' x lam N,
        g b * χ (b : ZMod Q) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) / (b : ℂ) =
        (1 / (Y : ℂ)) * ∑ b ∈ AYR x N k lam Y,
          (wB b * χ (b : ZMod Q)) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) := by
      rw [Finset.mul_sum]
      calc ∑ b ∈ KcFew.Aset k θ' x lam N,
              g b * χ (b : ZMod Q) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) / (b : ℂ)
          = ∑ b ∈ AYR x N k lam Y,
              g b * χ (b : ZMod Q) * (b : ℂ) ^ (Complex.I * (τ : ℂ)) / (b : ℂ) := by
            symm
            refine Finset.sum_subset hsub fun b hb hbn => ?_
            have hb' : b ∈ Finset.Icc 1 (Nat.floor (Real.exp (2 * (Real.log x) ^ θ'))) ∧
                KcFew.inA k θ' x lam N b := by simpa only [KcFew.Aset, Finset.mem_filter] using hb
            have : ¬ (Y ≤ b ∧ b ≤ 4 * Y) := fun h => hbn (AYR_mem.mpr ⟨h, (hInA b).mp hb'.2⟩)
            dsimp only [g]; rw [hw0 b this]; simp
        _ = ∑ b ∈ AYR x N k lam Y,
              1 / (Y : ℂ) * ((wB b * χ (b : ZMod Q)) * (b : ℂ) ^ (Complex.I * (τ : ℂ))) :=
            sum_congr rfl fun b hb => by
              have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast (AYR_range hb).2.2.ne'
              have hYC : (Y : ℂ) ≠ 0 := by exact_mod_cast hY0.ne'
              simp only [hg]; field_simp
    rw [hsum]; push_cast; field_simp
  rw [hBg, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

/-! ## Section 5: Pointwise arithmetic bookkeeping (zero `|N|` loss) -/

set_option maxHeartbeats 400000 in
private lemma arith_point_R {L x V Y Xr M₁ M₂ Na q φQ Λ C A₀ A₁ D₁ E C31 C8 Cρ U S : ℝ}
    (hL : 1 ≤ L) (hx : 1 ≤ x) (_hV : 0 ≤ V) (hY : 0 < Y) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hXr : Xr = M₁ * M₂) (hXx : Xr ≤ x) (hNa : 1 ≤ Na) (hq : 1 ≤ q) (hφQ : 0 < φQ)
    (hNφ : Na / φQ ≤ 3 * L) (hΛ1 : 1 ≤ Λ) (hΛ : Λ ≤ 3 * L ^ A₀)
    (hA0 : 1 < A₀) (hC : 0 < C) (hE : 0 < E) (hC31 : 0 ≤ C31) (hC8 : 0 ≤ C8) (hCρ : 0 ≤ Cρ)
    (h2D1 : 2 * D₁ = E + 11 * A₀ + 4 * C + 4)
    (hA1 : A₁ = E + 19 * A₀ + 4 * C + 11)
    (hbig : L ^ (E + 10 * A₀ + 4 * C + 4) ≤ x)
    (hU : U = 4 * Xr) (hlogU : Real.log U ≤ 2 * L)
    (hS : S = (L ^ C) ^ 4 * (C31 * U * Real.log U ^ 3)) :
    (φQ)⁻¹ * (Cρ / (Xr / Na) *
      (((4 * Y * V) ^ 2 * (304 * ((Λ * (Xr / Na) / 2) / x ^ 2) ^ 3 * φQ *
          (Λ * (Xr / Na) / 2 + U / (Na * q)) * S) +
        (V * Y * L ^ (-D₁)) ^ 2 * (80 * φQ * (Λ * (Xr / Na) / 2 + U / (Na * q)) * S) +
        (4 * Y * V) ^ 2 * (M₁ * L ^ (-A₁)) ^ 2 * (C8 * M₂ * L * (M₂ * (L ^ C) ^ 2)) +
        2 * (Λ / x) ^ 2 * ((4 * Y * V) ^ 2 * (80 * φQ * (Λ * (Xr / Na) / 2 + U / (Na * q)) * S))) *
        (Λ * Real.pi))) ≤
      ((89326080 * C31 + 144 * C8) * Cρ * Real.pi) * V ^ 2 * Y ^ 2 * Xr *
        L ^ (-E - 5 * A₀) := by
  set T := Λ * (Xr / Na) / 2
  set Q := Na * q
  set CB := 4 * Y * V
  set ρ := V * Y * L ^ (-D₁)
  set KM := M₁ * L ^ (-A₁)
  set KN := C8 * M₂ * L * (M₂ * (L ^ C) ^ 2)
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hXr0 : 0 < Xr := by rw [hXr]; positivity
  have hNa0 : 0 < Na := by linarith
  have hq0 : 0 < q := by linarith
  set lA := L ^ A₀
  set lC := L ^ C
  set ltgt := L ^ (-E - 5 * A₀)
  have hlA1 : 1 ≤ lA := Real.one_le_rpow hL (by linarith)
  have hltgt0 : 0 < ltgt := Real.rpow_pos_of_pos hL0 _
  set W := V ^ 2 * Y ^ 2 * Xr
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg (by rw [hU, hXr]; nlinarith only [hM₁, hM₂])
  have hlog3 : Real.log U ^ 3 ≤ 8 * L ^ 3 := by
    calc Real.log U ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hlogU0 hlogU 3
      _ = 8 * L ^ 3 := by ring
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact mul_nonneg (pow_nonneg (Real.rpow_nonneg hL0.le _) 4)
      (mul_nonneg (mul_nonneg hC31 hU0) (pow_nonneg hlogU0 3))
  have hSb : S ≤ 32 * C31 * lC ^ 4 * L ^ 3 * Xr := by
    rw [hS]
    have h1 : C31 * U * Real.log U ^ 3 ≤ C31 * U * (8 * L ^ 3) :=
      mul_le_mul_of_nonneg_left hlog3 (mul_nonneg hC31 hU0)
    calc lC ^ 4 * (C31 * U * Real.log U ^ 3)
        ≤ lC ^ 4 * (C31 * U * (8 * L ^ 3)) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg (Real.rpow_nonneg hL0.le _) 4)
      _ = 32 * C31 * lC ^ 4 * L ^ 3 * Xr := by rw [hU]; ring
  have hrat : (T + U / Q) / (Xr / Na) ≤ 15 * lA := by
    have heq : (T + U / Q) / (Xr / Na) = Λ / 2 + 4 / q := by
      dsimp only [T, Q]; rw [hU]; field_simp
    rw [heq]
    have : 4 / q ≤ 4 := (div_le_iff₀ hq0).mpr (by linarith)
    linarith [hΛ, hlA1]
  have hTx : T / x ^ 2 ≤ 2 * lA / x := by
    have hXN : Xr / Na ≤ x := le_trans (div_le_self hXr0.le hNa) hXx
    have h1 : Λ * (Xr / Na) ≤ (3 * lA) * x := mul_le_mul hΛ hXN (by positivity) (by positivity)
    have h2 : 0 ≤ lA * x := by positivity
    have hTle : T ≤ 2 * lA * x := by dsimp only [T]; linarith only [h1, h2]
    rw [div_le_div_iff₀ (by positivity) hx0]; nlinarith only [hTle, hx0]
  have hTx3 : (T / x ^ 2) ^ 3 ≤ 8 * lA ^ 3 / x ^ 3 := by
    calc (T / x ^ 2) ^ 3 ≤ (2 * lA / x) ^ 3 := pow_le_pow_left₀ (by dsimp only [T]; positivity) hTx 3
      _ = 8 * lA ^ 3 / x ^ 3 := by ring
  have hpoly_x : lA ^ 5 * lC ^ 4 * L ^ 3 ≤ x * ltgt := by
    have h1 : lA ^ 5 * lC ^ 4 * L ^ 3 = L ^ (E + 10 * A₀ + 4 * C + 3) * ltgt := by
      dsimp only [lA, lC, ltgt]
      rw [rp_pow hL0, rp_pow hL0, rp_nat, rp_mul hL0, rp_mul hL0, rp_mul hL0]
      congr 1; push_cast; ring
    have h2 : L ^ (E + 10 * A₀ + 4 * C + 3) ≤ L ^ (E + 10 * A₀ + 4 * C + 4) :=
      Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    rw [h1]; exact mul_le_mul_of_nonneg_right (h2.trans hbig) hltgt0.le
  have hx_div2 : lA ^ 4 * lC ^ 4 * L ^ 3 / x ^ 2 ≤ ltgt := by
    have h45 : lA ^ 4 ≤ lA ^ 5 := pow_le_pow_right₀ hlA1 (by norm_num)
    have hnum : lA ^ 4 * lC ^ 4 * L ^ 3 ≤ x * ltgt := le_trans (by gcongr) hpoly_x
    have hx2 : x ≤ x ^ 2 := le_self_pow₀ hx (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hnum, mul_le_mul_of_nonneg_right hx2 hltgt0.le]
  have hx_div3 : lA ^ 5 * lC ^ 4 * L ^ 3 / x ^ 3 ≤ ltgt := by
    have hx3 : x ≤ x ^ 3 := le_self_pow₀ hx (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hpoly_x, mul_le_mul_of_nonneg_right hx3 hltgt0.le]
  have hsplit : ∀ a1 a2 a3 a4 : ℝ,
      φQ⁻¹ * (Cρ / (Xr / Na) * ((a1 + a2 + a3 + a4) * (Λ * Real.pi))) =
        Cρ * Real.pi * (φQ⁻¹ * (Na / Xr) * a1 * Λ + φQ⁻¹ * (Na / Xr) * a2 * Λ +
          φQ⁻¹ * (Na / Xr) * a3 * Λ + φQ⁻¹ * (Na / Xr) * a4 * Λ) := fun a1 a2 a3 a4 => by
    field_simp [hφQ.ne', hXr0.ne', hNa0.ne']
  rw [hsplit]
  have hcancel : ∀ a b z : ℝ,
      φQ⁻¹ * (Na / Xr) * (a * (b * φQ * z * S)) * Λ = a * b * (z / (Xr / Na)) * S * Λ := fun a b z => by
    field_simp [hφQ.ne', hXr0.ne', hNa0.ne']
  have hmul4 : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ},
      0 ≤ a₁ → a₁ ≤ a₂ → 0 ≤ b₁ → b₁ ≤ b₂ → 0 ≤ c₁ → c₁ ≤ c₂ → 0 ≤ d₁ → d₁ ≤ d₂ →
      a₁ * b₁ * c₁ * d₁ ≤ a₂ * b₂ * c₂ * d₂ := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ ha0 ha hb0 hb hc0 hc hd0 hd
    have h1 := mul_le_mul ha hb hb0 (ha0.trans ha)
    have h2 := mul_le_mul h1 hc hc0 (mul_nonneg (ha0.trans ha) (hb0.trans hb))
    exact mul_le_mul h2 hd hd0 (mul_nonneg (mul_nonneg (ha0.trans ha) (hb0.trans hb)) (hc0.trans hc))
  have hT0 : 0 ≤ T := by dsimp only [T]; positivity
  have hrat0 : 0 ≤ (T + U / Q) / (Xr / Na) :=
    div_nonneg (add_nonneg hT0 (div_nonneg hU0 (by dsimp only [Q]; positivity))) (div_nonneg hXr0.le hNa0.le)
  have hW0 : 0 ≤ W := by dsimp only [W]; positivity
  have ht1 : φQ⁻¹ * (Na / Xr) * (CB ^ 2 * (304 * (T / x ^ 2) ^ 3 * φQ * (T + U / Q) * S)) * Λ ≤
      56033280 * C31 * W * ltgt := by
    rw [hcancel (CB ^ 2) (304 * (T / x ^ 2) ^ 3) (T + U / Q)]
    have hstep : (304 * (T / x ^ 2) ^ 3) * ((T + U / Q) / (Xr / Na)) * S * Λ ≤
        (304 * (8 * lA ^ 3 / x ^ 3)) * (15 * lA) * (32 * C31 * lC ^ 4 * L ^ 3 * Xr) * (3 * lA) :=
      hmul4 (mul_nonneg (by norm_num) (pow_nonneg (div_nonneg hT0 (sq_nonneg x)) 3))
        (mul_le_mul_of_nonneg_left hTx3 (by norm_num))
        hrat0 hrat hS0 hSb (by linarith) hΛ
    have hcb : CB ^ 2 * (304 * (T / x ^ 2) ^ 3) * ((T + U / Q) / (Xr / Na)) * S * Λ ≤
        CB ^ 2 * ((304 * (8 * lA ^ 3 / x ^ 3)) * (15 * lA) * (32 * C31 * lC ^ 4 * L ^ 3 * Xr) * (3 * lA)) := by
      rw [show CB ^ 2 * (304 * (T / x ^ 2) ^ 3) * ((T + U / Q) / (Xr / Na)) * S * Λ =
        CB ^ 2 * ((304 * (T / x ^ 2) ^ 3) * ((T + U / Q) / (Xr / Na)) * S * Λ) by ring]
      exact mul_le_mul_of_nonneg_left hstep (sq_nonneg CB)
    calc CB ^ 2 * (304 * (T / x ^ 2) ^ 3) * ((T + U / Q) / (Xr / Na)) * S * Λ
        ≤ CB ^ 2 * ((304 * (8 * lA ^ 3 / x ^ 3)) * (15 * lA) * (32 * C31 * lC ^ 4 * L ^ 3 * Xr) * (3 * lA)) := hcb
      _ = 56033280 * C31 * W * (lA ^ 5 * lC ^ 4 * L ^ 3 / x ^ 3) := by dsimp only [CB, W]; ring
      _ ≤ 56033280 * C31 * W * ltgt := mul_le_mul_of_nonneg_left hx_div3 (by positivity)
  have ht2 : φQ⁻¹ * (Na / Xr) * (ρ ^ 2 * (80 * φQ * (T + U / Q) * S)) * Λ ≤
      115200 * C31 * W * ltgt := by
    have hexp2 : (L ^ (-D₁)) ^ 2 * lA ^ 2 * lC ^ 4 * L ^ 3 ≤ ltgt := by
      dsimp only [lA, lC, ltgt]
      rw [rp_pow hL0, rp_pow hL0, rp_pow hL0, rp_nat, rp_mul hL0, rp_mul hL0, rp_mul hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL (by push_cast; linarith)
    rw [hcancel (ρ ^ 2) 80 (T + U / Q)]
    have hstep : (80 : ℝ) * ((T + U / Q) / (Xr / Na)) * S * Λ ≤
        80 * (15 * lA) * (32 * C31 * lC ^ 4 * L ^ 3 * Xr) * (3 * lA) :=
      hmul4 (by norm_num) le_rfl hrat0 hrat hS0 hSb (by linarith) hΛ
    have hρb : ρ ^ 2 * 80 * ((T + U / Q) / (Xr / Na)) * S * Λ ≤
        ρ ^ 2 * (80 * (15 * lA) * (32 * C31 * lC ^ 4 * L ^ 3 * Xr) * (3 * lA)) := by
      rw [show ρ ^ 2 * 80 * ((T + U / Q) / (Xr / Na)) * S * Λ =
        ρ ^ 2 * ((80 : ℝ) * ((T + U / Q) / (Xr / Na)) * S * Λ) by ring]
      exact mul_le_mul_of_nonneg_left hstep (sq_nonneg ρ)
    calc ρ ^ 2 * 80 * ((T + U / Q) / (Xr / Na)) * S * Λ
        ≤ ρ ^ 2 * (80 * (15 * lA) * (32 * C31 * lC ^ 4 * L ^ 3 * Xr) * (3 * lA)) := hρb
      _ = 115200 * C31 * W * ((L ^ (-D₁)) ^ 2 * lA ^ 2 * lC ^ 4 * L ^ 3) := by dsimp only [ρ, W]; ring
      _ ≤ 115200 * C31 * W * ltgt := mul_le_mul_of_nonneg_left hexp2 (by positivity)
  have ht3 : φQ⁻¹ * (Na / Xr) * (CB ^ 2 * KM ^ 2 * KN) * Λ ≤ 144 * C8 * W * ltgt := by
    have hexp3 : (L ^ (-A₁)) ^ 2 * lC ^ 2 * L ^ 2 * lA ≤ ltgt := by
      dsimp only [lA, lC, ltgt]
      rw [rp_pow hL0, rp_pow hL0, rp_nat, rp_mul hL0, rp_mul hL0, rp_mul hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL (by push_cast; linarith)
    have hM1M2 : ∀ z : ℝ,
        φQ⁻¹ * (Na / (M₁ * M₂)) * ((4 * Y * V) ^ 2 * (M₁ * z) ^ 2 * (C8 * M₂ * L * (M₂ * lC ^ 2))) * Λ =
        16 * C8 * (V ^ 2 * Y ^ 2 * (M₁ * M₂)) * (z ^ 2 * lC ^ 2 * L) * (Na / φQ) * Λ := fun z => by
      have hM10 : M₁ ≠ 0 := by linarith
      have hM20 : M₂ ≠ 0 := by linarith
      field_simp [hφQ.ne', hM10, hM20]; ring
    have he : φQ⁻¹ * (Na / Xr) * (CB ^ 2 * KM ^ 2 * KN) * Λ =
        16 * C8 * W * ((L ^ (-A₁)) ^ 2 * lC ^ 2 * L) * (Na / φQ) * Λ := by
      dsimp only [CB, KM, KN, W, lC]; rw [hXr]; exact hM1M2 (L ^ (-A₁))
    rw [he]
    have hpre : 0 ≤ 16 * C8 * W * ((L ^ (-A₁)) ^ 2 * lC ^ 2 * L) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC8) hW0)
        (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hL0.le)
    have hprod2 : (Na / φQ) * Λ ≤ (3 * L) * (3 * lA) :=
      mul_le_mul hNφ hΛ (by linarith) (by linarith)
    calc 16 * C8 * W * ((L ^ (-A₁)) ^ 2 * lC ^ 2 * L) * (Na / φQ) * Λ
        = 16 * C8 * W * ((L ^ (-A₁)) ^ 2 * lC ^ 2 * L) * ((Na / φQ) * Λ) := by ring
      _ ≤ 16 * C8 * W * ((L ^ (-A₁)) ^ 2 * lC ^ 2 * L) * ((3 * L) * (3 * lA)) :=
          mul_le_mul_of_nonneg_left hprod2 hpre
      _ = 144 * C8 * W * ((L ^ (-A₁)) ^ 2 * lC ^ 2 * L ^ 2 * lA) := by ring
      _ ≤ 144 * C8 * W * ltgt := mul_le_mul_of_nonneg_left hexp3 (by positivity)
  have ht4 : φQ⁻¹ * (Na / Xr) * (2 * (Λ / x) ^ 2 * (CB ^ 2 * (80 * φQ * (T + U / Q) * S))) * Λ ≤
      33177600 * C31 * W * ltgt := by
    have he : φQ⁻¹ * (Na / Xr) * (2 * (Λ / x) ^ 2 * (CB ^ 2 * (80 * φQ * (T + U / Q) * S))) * Λ =
        (160 * CB ^ 2) * ((Λ / x) ^ 2 * ((T + U / Q) / (Xr / Na)) * S * Λ) := by
      have h1 := hcancel (2 * (Λ / x) ^ 2 * CB ^ 2) 80 (T + U / Q)
      calc φQ⁻¹ * (Na / Xr) * (2 * (Λ / x) ^ 2 * (CB ^ 2 * (80 * φQ * (T + U / Q) * S))) * Λ
          = φQ⁻¹ * (Na / Xr) * ((2 * (Λ / x) ^ 2 * CB ^ 2) * (80 * φQ * (T + U / Q) * S)) * Λ := by ring
        _ = 2 * (Λ / x) ^ 2 * CB ^ 2 * 80 * ((T + U / Q) / (Xr / Na)) * S * Λ := h1
        _ = _ := by ring
    have hΛx2 : (Λ / x) ^ 2 ≤ 9 * lA ^ 2 / x ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right
        ((pow_le_pow_left₀ (by linarith) hΛ 2).trans_eq (by ring)) (sq_nonneg x)
    have hstep : (Λ / x) ^ 2 * ((T + U / Q) / (Xr / Na)) * S * Λ ≤
        (9 * lA ^ 2 / x ^ 2) * (15 * lA) * (32 * C31 * lC ^ 4 * L ^ 3 * Xr) * (3 * lA) :=
      hmul4 (sq_nonneg _) hΛx2 hrat0 hrat hS0 hSb (by linarith) hΛ
    rw [he]
    calc (160 * CB ^ 2) * ((Λ / x) ^ 2 * ((T + U / Q) / (Xr / Na)) * S * Λ)
        ≤ (160 * CB ^ 2) * ((9 * lA ^ 2 / x ^ 2) * (15 * lA) * (32 * C31 * lC ^ 4 * L ^ 3 * Xr) * (3 * lA)) :=
          mul_le_mul_of_nonneg_left hstep (mul_nonneg (by norm_num) (sq_nonneg CB))
      _ = 33177600 * C31 * W * (lA ^ 4 * lC ^ 4 * L ^ 3 / x ^ 2) := by dsimp only [CB, W]; ring
      _ ≤ 33177600 * C31 * W * ltgt := mul_le_mul_of_nonneg_left hx_div2 (by positivity)
  calc Cρ * Real.pi * _ ≤ Cρ * Real.pi * ((89326080 * C31 + 144 * C8) * W * ltgt) :=
        mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2, ht3, ht4]) (by positivity)
    _ = ((89326080 * C31 + 144 * C8) * Cρ * Real.pi) * V ^ 2 * Y ^ 2 * Xr * ltgt := by
        dsimp only [W]; ring

/-! ## Section 6: Small support helpers & Main Theorem `prop33R` -/

private lemma coprime_of_rough {m N_abs q : ℕ} {B : ℝ} (hq : 0 < q) (hqB : (q : ℝ) < B)
    (hcopN : Nat.Coprime m N_abs) (hrough : m = 1 ∨ B < (m.minFac : ℝ)) :
    Nat.Coprime m (N_abs * q) := by
  refine hcopN.mul_right ?_
  rcases hrough with rfl | h1
  · exact Nat.coprime_one_left _
  · refine Nat.coprime_of_dvd fun p hp hpm hpq => ?_
    have : ((m.minFac : ℕ) : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Nat.minFac_le_of_dvd hp.two_le hpm).trans (Nat.le_of_dvd hq hpq)
    linarith

private lemma norm_Pside_le (S I₁ I₂ : Finset ℕ) (wB f g : ℕ → ℂ) {Yr Xr : ℝ}
    (hYr : 0 < Yr) (hXr : 0 < Xr)
    (hS : ∀ b' ∈ S, 0 < b') (h₁ : ∀ m ∈ I₁, 0 < m) (h₂ : ∀ n ∈ I₂, 0 < n)
    {Q : ℕ} (χ : DirichletCharacter ℂ Q) (τ : ℝ) :
    ‖Pside S I₁ I₂ wB f g Yr Xr χ τ‖ ≤
      ∑ b' ∈ S, ∑ m ∈ I₁, ∑ n ∈ I₂, ‖wB b'‖ * ‖f m‖ * ‖g n‖ := by
  refine (norm_P3_le S I₁ I₂ _ _ _ hYr hXr hS h₁ h₂ τ).trans ?_
  refine sum_le_sum fun b' _ => sum_le_sum fun m _ => sum_le_sum fun n _ => ?_
  simp only [norm_mul]
  have ha1 := mul_le_of_le_one_right (norm_nonneg (wB b')) (DirichletCharacter.norm_le_one χ (b' : ZMod Q))
  have ha2 := mul_le_of_le_one_right (norm_nonneg (f m)) (DirichletCharacter.norm_le_one χ (m : ZMod Q))
  have ha3 := mul_le_of_le_one_right (norm_nonneg (g n)) (DirichletCharacter.norm_le_one χ (n : ZMod Q))
  exact mul_le_mul (mul_le_mul ha1 ha2 (by positivity) (norm_nonneg _)) ha3
    (by positivity) (by positivity)

set_option maxHeartbeats 600000 in
theorem prop33R : Prop33RStmt := by
  intro θ θ₂ ζ ι ϱ C E t k hP η ψ hη hψ
  have hP' := hP
  obtain ⟨hθ0, hθh, hθ₂0, hθ₂h, hθ₂ζ, _hζ1, _hζ56, hι0, _hθιϱ, _hϱ1, hC0, hE0,
    _hF0, hk, _hFt, _h2t, _htϱ⟩ := hP'
  obtain ⟨_, _, hd0, _, he0, hel, _, _, _, hcs0, _,
    hA0gt1, _, hD10, hB36, _, _, hB1, _, hB3⟩ := paramHypR_facts hP
  set A₀ := A0R t with hA₀
  set Es := EsR E t with hEs
  set D₁ := D1R C E t with hD₁
  set A₁ := Es + 10 * A₀ + 4 * C + 10 with hA₁
  set B₀ := B0R θ ι C E t k with hB₀
  set ε := eps1R θ with hε
  have hB2 : 2 ≤ B₀ := by linarith only [hB36]
  have hB0pos : 0 < B₀ := by linarith only [hB36]
  have h2D1 : 2 * D₁ = E + 11 * A₀ + 4 * C + 4 := by
    rw [hD₁]; unfold D1R EsR; rw [← hA₀]; ring
  have hA1_eq : A₁ = E + 19 * A₀ + 4 * C + 11 := by
    rw [hA₁, hEs]; unfold EsR; rw [← hA₀]; ring
  have hA0ltB0 : A₀ < B₀ := by
    have hkι : 0 ≤ 2 * (k : ℝ) * ι := by positivity
    linarith only [hB1, hkι, hE0, hC0, hA0gt1]
  have hexpo : (6 * D₁ + 3 * (k : ℝ) + 4) / B₀ ≤ ε ^ 3 / 600 := by
    have h1 : (6 * D₁ + 3 * (k : ℝ) + 4) / B₀ ≤ csR θ := by
      rw [div_le_iff₀ hB0pos]; have := hB3; rw [div_le_iff₀ hcs0] at this; linarith
    have h2 : csR θ ≤ ε ^ 3 / 600 := by
      unfold csR; rw [← hε]; linarith [show 0 ≤ ε ^ 3 by positivity]
    exact h1.trans h2
  obtain ⟨Cρ, hCρ, h41⟩ := KcShiftTII.L41.lem41 ψ rhoF hψ isRho_rhoF
  obtain ⟨C31, hC31, hdiv⟩ := divisor_moment
  obtain ⟨x114, hx114, hexc114⟩ := exc_bound_114 θ₂ B₀ D₁ hθ₂0 hθ₂h hB2 k hk hD10
  obtain ⟨C8, hC8, h115⟩ := Conjectures.Goldbach.KcShiftLem115LargeSieveCharacterPairs
  obtain ⟨x115, _, h115x⟩ := h115 ε he0 (by linarith)
  obtain ⟨x_big, _, hpl_big⟩ := polylog_le (E + 10 * A₀ + 4 * C + 4) 1 (by positivity) one_pos
  obtain ⟨x_lam, _, hpl_lam⟩ := polylog_le A₀ 3 (by linarith) (by norm_num)
  obtain ⟨x_q, _, hpl_q⟩ := polylog_le (A₀ / (2 * ε)) 1 (by positivity) one_pos
  set c₀ : ℝ := (89326080 * C31 + 144 * C8) * Cρ * Real.pi with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  set x₀ : ℝ := max (max (max x114 x115) (max x_big x_lam)) (max x_q (max 10000 (Real.exp 3)))
  refine ⟨16 * c₀ + 1, by positivity, x₀,
    le_trans hx114 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro x hx N hN hNθ lam M₁ M₂ a b c₂ d₂ α βc hD hMs h hh Y hY hne
  simp only [x₀, max_le_iff] at hx
  obtain ⟨⟨⟨hxx114, hxx115⟩, hxx_big, hxx_lam⟩, hxx_q, hx10000, hxe3⟩ := hx
  obtain ⟨hFam, hM₁x, hM₂x, hXlow, hXx, haM, hab, hbM, hcM, hcd, hdM,
    hαK, hβK, hαsupp, hβsupp⟩ := hD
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
  set Na : ℝ := (N.natAbs : ℝ) with hNa
  have hNa1 : 1 ≤ Na := by
    rw [hNa]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hN)
  have hNa35 : Na ≤ x ^ (3 / 5 : ℝ) :=
    hNθ.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hM₁1 : 1 ≤ M₁ := by
    exact_mod_cast le_trans (Real.one_le_rpow hx1 hd0.le) hM₁x
  have hM₂1 : 1 ≤ M₂ := by
    have : 0 ≤ VexpR θ := by unfold VexpR m0R; linarith
    exact_mod_cast le_trans (Real.one_le_rpow hx1 this) hM₂x
  have hM₁r : (1 : ℝ) ≤ M₁ := by exact_mod_cast hM₁1
  have hM₂r : (1 : ℝ) ≤ M₂ := by exact_mod_cast hM₂1
  have hM₂x_le : (M₂ : ℝ) ≤ x := le_trans (by nlinarith only [hM₁r, hM₂r]) hXx
  set Xr : ℝ := ((M₁ * M₂ : ℕ) : ℝ) with hXr
  have hXr' : Xr = (M₁ : ℝ) * (M₂ : ℝ) := by rw [hXr]; push_cast; ring
  have hXr0 : 0 < Xr := by rw [hXr']; positivity
  have hXrx : Xr ≤ x := by rw [hXr']; exact hXx
  have hY0 : 0 < Y := hY
  have hYr0 : (0 : ℝ) < Y := by exact_mod_cast hY0
  set V := VmassR x N k lam with hV
  have hV0 : 0 ≤ V := le_of_lt (VmassR_pos hne)
  have hLA_2e : L ^ A₀ ≤ x ^ (2 * ε) := by
    have h1 : L ^ (A₀ / (2 * ε)) ≤ x := by simpa [one_mul] using hpl_q x hxx_q
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hL0.le _) h1 (by positivity : (0 : ℝ) ≤ 2 * ε)
    rwa [← Real.rpow_mul hL0.le, div_mul_cancel₀ _ (by positivity)] at h2
  have hLA_exp1 : L ^ A₀ < Real.exp (lam 1) := by
    have h1 : L ^ A₀ < L ^ B₀ := Real.rpow_lt_rpow_of_exponent_lt hL1lt hA0ltB0
    have h2 : L ^ B₀ ≤ Real.exp (lam 1) := by
      rw [Real.rpow_def_of_pos hL0]; exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact hFam.1)
    linarith
  have hlamζ : Real.exp (lam 1) ≤ Real.exp (L ^ ζ) := by
    apply Real.exp_le_exp.mpr
    have h1 := lam_le_top hpos hsep ⟨0, hk⟩; simp only [zero_add] at h1
    linarith only [h1, hFam.2.1, Real.rpow_le_rpow_of_exponent_le hL1 hθ₂ζ.le]
  have hΞa : Xr / Na = |Xr / (N : ℝ)| := by
    rw [abs_div, abs_of_pos hXr0, hNa, Nat.cast_natAbs, Int.cast_abs]
  have hΞ10 : 10 ≤ Xr / Na := by
    rw [le_div_iff₀ (by linarith)]
    have h1 : (10 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
      have h10 : (10 : ℝ) = ((10000 : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [show (10000 : ℝ) = (10 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h10]; exact Real.rpow_le_rpow (by norm_num) hx10000 (by norm_num)
    have h2 : x ^ (1 / 4 : ℝ) * x ^ θ ≤ x ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hx0]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h3 : 10 * Na ≤ x ^ (1 / 4 : ℝ) * x ^ θ := mul_le_mul h1 hNθ (by positivity) (by positivity)
    rw [hXr']; linarith
  have hbig_x : L ^ (E + 10 * A₀ + 4 * C + 4) ≤ x := by simpa [one_mul] using hpl_big x hxx_big
  have h3LA : 3 * L ^ A₀ ≤ x := hpl_lam x hxx_lam
  have hlogU : Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ 2 * L := by
    have hUpos : (0 : ℝ) < ((4 * M₁ * M₂ : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by positivity)
    have hUx : ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ x ^ 2 := by
      rw [show ((4 * M₁ * M₂ : ℕ) : ℝ) = 4 * Xr by rw [hXr]; push_cast; ring]
      nlinarith only [hXrx, hx10000]
    calc Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ Real.log (x ^ 2) := Real.log_le_log hUpos hUx
      _ = 2 * L := by rw [Real.log_pow]; push_cast; ring
  have hηb : ∀ u, ‖((η u : ℝ) : ℂ)‖ ≤ 1 := fun u => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hη.2.2 u).1]; exact (hη.2.2 u).2
  have hη0 : ∀ b' : ℕ, ¬ (Y ≤ b' ∧ b' ≤ 4 * Y) → η ((b' : ℝ) / (Y : ℝ)) = 0 := fun b' hb' =>
    hη.2.1 _ (by
      by_contra hcon; push Not at hcon; apply hb'
      have h1 : (Y : ℝ) ≤ (b' : ℝ) := by linarith [(lt_div_iff₀ hYr0).mp hcon.1]
      have h2 : (b' : ℝ) ≤ ((4 * Y : ℕ) : ℝ) := by push_cast; linarith [(div_lt_iff₀ hYr0).mp hcon.2]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)
  have hposS : ∀ b' ∈ AYR x N k lam Y, 0 < b' := fun _ hb' => (AYR_range hb').2.2
  have hpos₁ : ∀ m ∈ Ioc a b, 0 < m := fun _ hm => by have := (mem_Ioc.mp hm).1; omega
  have hpos₂ : ∀ n ∈ Ioc c₂ d₂, 0 < n := fun _ hn => by have := (mem_Ioc.mp hn).1; omega
  have hwr : ∀ b' ∈ AYR x N k lam Y, ∀ m ∈ Ioc a b, ∀ n ∈ Ioc c₂ d₂,
      1 ≤ wfun Y Xr b' m n ∧ wfun Y Xr b' m n ≤ 16 := fun b' hb' m hm n hn => by
    obtain ⟨h1, h2, _⟩ := AYR_range hb'
    obtain ⟨hm1, hm2⟩ := mem_Ioc.mp hm; obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
    have hm_lo : M₁ ≤ m := by omega
    have hm_hi : m ≤ 2 * M₁ := by omega
    have hn_lo : M₂ ≤ n := by omega
    have hn_hi : n ≤ 2 * M₂ := by omega
    unfold wfun; rw [hXr, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor
    · have hnat1 : Y * (M₁ * M₂) ≤ b' * m * n := by
        calc Y * (M₁ * M₂) = Y * M₁ * M₂ := by ring
          _ ≤ b' * m * n := Nat.mul_le_mul (Nat.mul_le_mul h1 hm_lo) hn_lo
      have : ((Y * (M₁ * M₂) : ℕ) : ℝ) ≤ ((b' * m * n : ℕ) : ℝ) := by exact_mod_cast hnat1
      push_cast at this ⊢; linarith
    · have hnat2 : b' * m * n ≤ 16 * (Y * (M₁ * M₂)) := by
        calc b' * m * n ≤ (4 * Y) * (2 * M₁) * (2 * M₂) := Nat.mul_le_mul (Nat.mul_le_mul h2 hm_hi) hn_hi
          _ = 16 * (Y * (M₁ * M₂)) := by ring
      have : ((b' * m * n : ℕ) : ℝ) ≤ ((16 * (Y * (M₁ * M₂)) : ℕ) : ℝ) := by exact_mod_cast hnat2
      push_cast at this ⊢; linarith
  set Gb : ℝ := c₀ * V ^ 2 * (Y : ℝ) ^ 2 * Xr * L ^ (-E - 3 * A₀) with hGb
  have hpoint : ∀ ϑ ∈ majorArcs L A₀ Y,
      ‖GθR x N k lam η ψ h (Ioc a b) (Ioc c₂ d₂) α βc Y ϑ‖ ≤ Gb := by
    intro ϑ hϑ
    obtain ⟨_, _, q, hqI, j, _, _, hϑj⟩ := hϑ
    obtain ⟨hq1, hqL⟩ := mem_Icc.mp hqI
    have hq : 0 < q := hq1
    have : NeZero q := ⟨hq.ne'⟩
    have hqr1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hqLr : (q : ℝ) ≤ L ^ A₀ := le_trans (by exact_mod_cast hqL) (Nat.floor_le (by positivity))
    set Q := N.natAbs * q with hQ
    have hQpos : 0 < Q := Nat.mul_pos (Int.natAbs_pos.mpr hN) hq
    have hQ1 : 1 ≤ Q := hQpos
    have : NeZero Q := ⟨hQpos.ne'⟩
    have hqQ : q ∣ Q := by rw [hQ]; exact dvd_mul_left q N.natAbs
    have hQr_eq : (Q : ℝ) = Na * (q : ℝ) := by rw [hQ, hNa]; push_cast; ring
    have hQxε : (Q : ℝ) * x ^ ε ≤ (M₂ : ℝ) := by
      have hVe_eq : θ + 2 * ε + ε = VexpR θ := by rw [hε]; unfold VexpR eps1R; ring
      calc (Q : ℝ) * x ^ ε = Na * (q : ℝ) * x ^ ε := by rw [hQr_eq]
        _ ≤ x ^ θ * L ^ A₀ * x ^ ε := by gcongr
        _ ≤ x ^ θ * x ^ (2 * ε) * x ^ ε := by gcongr
        _ = x ^ (VexpR θ) := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, hVe_eq]
        _ ≤ (M₂ : ℝ) := hM₂x
    have hQx : (Q : ℝ) ≤ x :=
      (le_trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 he0.le)) hQxε).trans hM₂x_le
    have hφQpos : (0 : ℝ) < (Q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQpos
    have hφqpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
    have hNφ : Na / (Q.totient : ℝ) ≤ 3 * L := by
      have hNaQ : Na ≤ (Q : ℝ) := by rw [hQr_eq]; exact le_mul_of_one_le_right (by positivity) hqr1
      have hlogQ : Real.log (Q : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast hQpos) hQx
      calc Na / (Q.totient : ℝ) ≤ (Q : ℝ) / (Q.totient : ℝ) := div_le_div_of_nonneg_right hNaQ hφQpos.le
        _ ≤ 2 * Real.log (Q : ℝ) + 1 := totient_ratio_le hQ1
        _ ≤ 3 * L := by linarith
    have hq_exp1 : (q : ℝ) < Real.exp (lam 1) := lt_of_le_of_lt hqLr hLA_exp1
    have hbU : ∀ b' ∈ AYR x N k lam Y, IsUnit (b' : ZMod Q) := fun b' hb' => by
      rw [ZMod.isUnit_iff_coprime, hQ]
      exact (coprime_of_inAR (fun _ _ hij => markSetR_disjoint hFam hB0pos hL1lt hij)
        (AYR_mem.mp hb').2 (AYR_range hb').2.2).mul_right
        (AY_coprime hpos hsep (AYR_subset_AY hpos hsep hb') q hq hq_exp1)
    have hmU : ∀ m ∈ Ioc a b, α m ≠ 0 → IsUnit (m : ZMod Q) := fun m _ hm => by
      rw [ZMod.isUnit_iff_coprime, hQ]
      have hs : M₁ < m ∧ m ≤ 2 * M₁ ∧ (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) ∧
          Nat.Coprime m N.natAbs := by by_contra hc; exact hm (hαsupp m hc)
      exact coprime_of_rough hq (lt_of_lt_of_le hq_exp1 hlamζ) hs.2.2.2 hs.2.2.1
    have hnU : ∀ n ∈ Ioc c₂ d₂, βc n ≠ 0 → IsUnit (n : ZMod Q) := fun n _ hn => by
      rw [ZMod.isUnit_iff_coprime, hQ]
      have hs : M₂ < n ∧ n ≤ 2 * M₂ ∧ (n = 1 ∨ Real.exp (L ^ ζ) < (n.minFac : ℝ)) ∧
          Nat.Coprime n N.natAbs := by by_contra hc; exact hn (hβsupp n hc)
      exact coprime_of_rough hq (lt_of_lt_of_le hq_exp1 hlamζ) hs.2.2.2 hs.2.2.1
    set lamv := (ϑ - (j : ℝ) / q) * Y with hlamv
    have hlamv : |lamv| ≤ 2 * L ^ A₀ := by
      rw [hlamv, abs_mul, abs_of_pos hYr0]
      exact (mul_le_mul_of_nonneg_right hϑj hYr0.le).trans_eq (by field_simp)
    set Λ := 1 + |lamv| with hΛ
    have hΛ1 : 1 ≤ Λ := by rw [hΛ]; linarith [abs_nonneg lamv]
    have hΛ0 : 0 < Λ := by linarith
    have hΛ3 : Λ ≤ 3 * L ^ A₀ := by rw [hΛ]; linarith
    have hΛx : Λ ≤ x := hΛ3.trans h3LA
    obtain ⟨F, _hFc, hFi, hrep41, hFb41⟩ := h41 (Xr / (N : ℝ)) (by rw [← hΞa]; exact hΞ10) lamv
    have hK : ∀ b' ∈ AYR x N k lam Y, ∀ m ∈ Ioc a b, ∀ n ∈ Ioc c₂ d₂,
        ∀ a' ∈ AYR x N k lam Y, ∀ r ∈ Ioc a b, ∀ s ∈ Ioc c₂ d₂,
        Kf ψ (Xr / N) lamv (wfun Y Xr b' m n) (wfun Y Xr a' r s) =
          ∫ p : ℝ × ℝ, F p * ((wfun Y Xr b' m n : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) *
            ((wfun Y Xr a' r s : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ)) :=
      fun b' hb' m hm n hn a' ha' r hr s hs => by
        obtain ⟨w1, w2⟩ := hwr b' hb' m hm n hn; obtain ⟨w1', w2'⟩ := hwr a' ha' r hr s hs
        have h1 := hrep41 (wfun Y Xr b' m n) (wfun Y Xr a' r s) (by linarith) (by linarith)
        rw [rhoF_one w1 w2, rhoF_one w1' w2', mul_one, mul_one] at h1; exact h1
    have hFb : ∀ τ₁ τ₂ : ℝ, ‖F (τ₁, τ₂)‖ ≤
        Cρ / (Xr / Na) * wt Λ 0 (τ₁ + τ₂) * wt (Λ * (Xr / Na)) 0 (τ₁ - τ₂) := fun τ₁ τ₂ => by
      rw [wt_zero_eq hΛ0, wt_zero_eq (by positivity), hΞa, hΛ]; exact hFb41 τ₁ τ₂
    have hTx : Λ * (Xr / Na) / 2 ≤ x ^ 2 := by
      have h1 : Xr / Na ≤ x := le_trans (div_le_self hXr0.le hNa1) hXrx
      have h2 := mul_le_mul hΛx h1 (div_nonneg hXr0.le (by linarith only [hNa1])) (by linarith only [hΛx, hΛ0])
      nlinarith only [h2]
    rw [GθR_decomp x hN k lam η ψ h (Ioc a b) (Ioc c₂ d₂) α βc hY0 ϑ hq hQ hqQ j
      hbU hmU hnU hXr0 F hFi hK ⟨hposS, hpos₁, hpos₂⟩]
    set P₁ : DirichletCharacter ℂ Q → ℝ → ℂ :=
      Pside (AYR x N k lam Y) (Ioc a b) (Ioc c₂ d₂) (wB1 η h Y ϑ) α βc Y Xr
    set P₂ : DirichletCharacter ℂ Q → ℝ → ℂ :=
      Pside (AYR x N k lam Y) (Ioc a b) (Ioc c₂ d₂) (wB2 η h Y ϑ)
        (fun m => star (α m)) (fun n => star (βc n)) Y Xr
    set T := Λ * (Xr / Na) / 2
    set U : ℝ := ((4 * M₁ * M₂ : ℕ) : ℝ)
    set S₂ : ℝ := (L ^ C) ^ 4 * (C31 * U * Real.log U ^ 3)
    set CB := 4 * (Y : ℝ) * V
    set ρ := V * (Y : ℝ) * L ^ (-D₁)
    set KM := (M₁ : ℝ) * L ^ (-A₁)
    set KN := C8 * (M₂ : ℝ) * L * ((M₂ : ℝ) * (L ^ C) ^ 2)
    set Ks := CB ^ 2 * (304 * (T / x ^ 2) ^ 3 * (Q.totient : ℝ) * (T + U / (Q : ℝ)) * S₂) +
              ρ ^ 2 * (80 * (Q.totient : ℝ) * (T + U / (Q : ℝ)) * S₂) + CB ^ 2 * KM ^ 2 * KN
    set Kb := CB ^ 2 * (80 * (Q.totient : ℝ) * (T + U / (Q : ℝ)) * S₂)
    have hlogU0 : 0 ≤ Real.log U :=
      Real.log_nonneg (by dsimp only [U]; exact_mod_cast (by nlinarith only [hM₁1, hM₂1] : 1 ≤ 4 * M₁ * M₂))
    have hT0 : 0 ≤ T := div_nonneg (mul_nonneg hΛ0.le (div_nonneg hXr0.le (by linarith))) (by norm_num)
    have hU0 : 0 ≤ U := Nat.cast_nonneg _
    have hS20 : 0 ≤ S₂ := mul_nonneg (pow_nonneg (Real.rpow_nonneg hL0.le _) 4)
      (mul_nonneg (mul_nonneg hC31.le hU0) (pow_nonneg hlogU0 3))
    have hTUQ0 : 0 ≤ T + U / (Q : ℝ) := add_nonneg hT0 (div_nonneg hU0 (Nat.cast_nonneg _))
    have hKN0 : 0 ≤ KN := mul_nonneg (mul_nonneg (mul_nonneg hC8.le (Nat.cast_nonneg _)) hL0.le)
      (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    have hKb0 : 0 ≤ Kb := mul_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hφQpos.le) hTUQ0) hS20)
    have hKs0 : 0 ≤ Ks := add_nonneg (add_nonneg
      (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) (pow_nonneg (div_nonneg hT0 (sq_nonneg x)) 3)) hφQpos.le) hTUQ0) hS20))
      (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hφQpos.le) hTUQ0) hS20)))
      (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hKN0)
    have hw1 : ∀ b', ‖wB1 η h Y ϑ b'‖ ≤ 1 := fun b' => by
      unfold wB1; rw [norm_mul, norm_mul, norm_star, norm_ee, mul_one]
      calc ‖((η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ)‖ * ‖h b'‖ ≤ 1 * 1 :=
            mul_le_mul (hηb _) (hh _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hw2 : ∀ a', ‖wB2 η h Y ϑ a'‖ ≤ 1 := fun a' => by
      unfold wB2; rw [norm_mul, norm_mul, norm_ee, mul_one]
      calc ‖((η ((a' : ℝ) / (Y : ℝ)) : ℝ) : ℂ)‖ * ‖h a'‖ ≤ 1 * 1 :=
            mul_le_mul (hηb _) (hh _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hw10 : ∀ b', ¬ (Y ≤ b' ∧ b' ≤ 4 * Y) → wB1 η h Y ϑ b' = 0 := fun b' hb' => by
      unfold wB1; rw [hη0 b' hb']; simp
    have hw20 : ∀ a', ¬ (Y ≤ a' ∧ a' ≤ 4 * Y) → wB2 η h Y ϑ a' = 0 := fun a' ha' => by
      unfold wB2; rw [hη0 a' ha']; simp
    have hLS_gen : ∀ (wB g : ℕ → ℂ), (∀ b', ‖wB b'‖ ≤ 1) →
        (∀ b', ¬ (Y ≤ b' ∧ b' ≤ 4 * Y) → wB b' = 0) → (∀ n, ‖g n‖ ≤ L ^ C) →
        ∀ s : ℝ, |s| ≤ x →
          ∑ χ : DirichletCharacter ℂ Q,
            ∫ τ in excSet x s ρ (fun τ =>
              ∑ b' ∈ AYR x N k lam Y, (wB b' * χ (b' : ZMod Q)) * (b' : ℂ) ^ (Complex.I * (τ : ℂ))),
              ‖∑ n ∈ Ioc c₂ d₂, (g n * χ (n : ZMod Q)) * (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 ≤ KN := by
      intro wB g hwB hwB0 hgK s _hs
      have hvol : ∑ χ : DirichletCharacter ℂ Q,
          volume.real (excSet x s ρ (fun τ =>
            ∑ b' ∈ AYR x N k lam Y, (wB b' * χ (b' : ZMod Q)) * (b' : ℂ) ^ (Complex.I * (τ : ℂ)))) ≤
          x ^ (ε ^ 3 / 600) :=
        (hexc114 x hxx114 N hN hNa35 lam Y hFam hne Q hQ1 hQx wB hwB hwB0 s).trans
          (Real.rpow_le_rpow_of_exponent_le hx1 hexpo)
      have h115_app := h115x x hxx115 Q hQ1 (M₂ : ℝ) hQxε hM₂x_le (c₂ : ℝ) (d₂ : ℝ)
        (by exact_mod_cast hcM) (by exact_mod_cast hcd) (by exact_mod_cast hdM) (s / 2 - x ^ 2)
        (fun χ => excSet x s ρ (fun τ =>
          ∑ b' ∈ AYR x N k lam Y, (wB b' * χ (b' : ZMod Q)) * (b' : ℂ) ^ (Complex.I * (τ : ℂ))))
        (fun χ => measurableSet_excSet x s ρ _ (continuous_dpoly _ hposS _))
        (fun χ => Set.inter_subset_left.trans (Set.Icc_subset_Icc le_rfl (by nlinarith only [sq_nonneg x]))) hvol g
      simp only [Nat.floor_natCast] at h115_app
      refine h115_app.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc ∑ n ∈ Ioc c₂ d₂, ‖g n‖ ^ 2 ≤ ∑ _n ∈ Ioc c₂ d₂, (L ^ C) ^ 2 :=
            sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hgK n) 2
        _ = ((d₂ - c₂ : ℕ) : ℝ) * (L ^ C) ^ 2 := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
        _ ≤ (M₂ : ℝ) * (L ^ C) ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : d₂ - c₂ ≤ M₂)) (by positivity)
    have hside1 := side_hybrid_sum (Q := Q) (by linarith) hM₁1 hM₂1 haM hbM hcM hdM
      (K := L ^ C) (by positivity) (CB := CB) (by positivity) (KM := KM) (by positivity)
      (ρ := ρ) (by positivity) (T := T) (by dsimp only [T]; positivity) hTx C31 hC31 hdiv
      (AYR x N k lam Y) hposS hYr0 hXr0 (wB1 η h Y ϑ) α βc hαK hβK
      (fun χ τ => norm_BsR_le hFam hB0pos hL1lt Y (wB1 η h Y ϑ) hw1 χ τ)
      (fun χ τ hτ => hMs Q χ ⟨q, hq1, hqLr, hQ⟩ a b haM hbM τ hτ)
      (hLS_gen (wB1 η h Y ϑ) βc hw1 hw10 hβK)
    have hside2 := side_hybrid_sum (Q := Q) (by linarith) hM₁1 hM₂1 haM hbM hcM hdM
      (K := L ^ C) (by positivity) (CB := CB) (by positivity) (KM := KM) (by positivity)
      (ρ := ρ) (by positivity) (T := T) (by dsimp only [T]; positivity) hTx C31 hC31 hdiv
      (AYR x N k lam Y) hposS hYr0 hXr0 (wB2 η h Y ϑ) (fun m => star (α m)) (fun n => star (βc n))
      (fun m => by rw [norm_star]; exact hαK m) (fun n => by rw [norm_star]; exact hβK n)
      (fun χ τ => norm_BsR_le hFam hB0pos hL1lt Y (wB2 η h Y ϑ) hw2 χ τ)
      (fun χ τ hτ => by
        rw [star_dpoly _ hpos₁ α χ τ]
        exact hMs Q χ⁻¹ ⟨q, hq1, hqLr, hQ⟩ a b haM hbM (-τ) (by rw [abs_neg]; exact hτ))
      (hLS_gen (wB2 η h Y ϑ) (fun n => star (βc n)) hw2 hw20
        (fun n => by rw [norm_star]; exact hβK n))
    have hχ_one : ∀ ω : DirichletCharacter ℂ q,
        ∑ χ : DirichletCharacter ℂ Q,
          ‖∫ p : ℝ × ℝ, F p * P₁ χ p.1 * P₂ (χ⁻¹ * liftChar hqQ ω : DirichletCharacter ℂ Q) p.2‖ ≤
          Cρ / (Xr / Na) * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)) := fun ω => by
      set σ : DirichletCharacter ℂ Q ≃ DirichletCharacter ℂ Q :=
        Equiv.ofBijective (fun χ => χ⁻¹ * liftChar hqQ ω)
          (Function.Involutive.bijective fun χ => by
            rw [mul_inv, inv_inv, mul_assoc, inv_mul_cancel, mul_one])
      set CP := (∑ b' ∈ AYR x N k lam Y, ∑ m ∈ Ioc a b, ∑ n ∈ Ioc c₂ d₂,
            ‖wB1 η h Y ϑ b'‖ * ‖α m‖ * ‖βc n‖) +
          (∑ b' ∈ AYR x N k lam Y, ∑ m ∈ Ioc a b, ∑ n ∈ Ioc c₂ d₂,
            ‖wB2 η h Y ϑ b'‖ * ‖α m‖ * ‖βc n‖)
      refine fourier_bound_sum F (by positivity) hΛ0 (by positivity) hΛx hKs0 hKb0 hFb
        P₁ P₂ σ
        (fun _ => continuous_P3 _ _ _ hposS hpos₁ hpos₂ _ _ _ hYr0 hXr0)
        (fun _ => continuous_P3 _ _ _ hposS hpos₁ hpos₂ _ _ _ hYr0 hXr0)
        CP
        (fun χ τ => (norm_Pside_le _ _ _ _ _ _ hYr0 hXr0 hposS hpos₁ hpos₂ χ τ).trans
          (le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)))
        (fun χ τ => ((norm_Pside_le _ _ _ _ _ _ hYr0 hXr0 hposS hpos₁ hpos₂ χ τ).trans_eq (by
          simp only [norm_star])).trans
          (le_add_of_nonneg_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)))
        hside1.1 hside1.2 hside2.1 hside2.2
    have harith := arith_point_R hL1 hx1 hV0 hYr0 hM₁r hM₂r hXr' hXrx hNa1 hqr1 hφQpos hNφ
      hΛ1 hΛ3 hA0gt1 hC0 hE0 hC31.le hC8.le hCρ.le h2D1 hA1_eq hbig_x
      (by dsimp only [U]; rw [hXr]; push_cast; ring) hlogU rfl
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hsum_bd :
        ‖∑ idx : (ZMod q)ˣ × ZMod q × DirichletCharacter ℂ q × DirichletCharacter ℂ Q,
          wtIdxR N q Q j idx *
            ∫ p : ℝ × ℝ, F p * P₁ idx.2.2.2 p.1 *
              P₂ (idx.2.2.2⁻¹ * liftChar hqQ idx.2.2.1 : DirichletCharacter ℂ Q) p.2‖ ≤
        ((q.totient : ℝ) * (q : ℝ) * (q.totient : ℝ)) *
          (Cρ / (Xr / Na) * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi))) := by
      refine (norm_sum_le _ _).trans ?_
      simp only [Fintype.sum_prod_type]
      calc ∑ r_q : (ZMod q)ˣ, ∑ h_q : ZMod q, ∑ ω : DirichletCharacter ℂ q,
              ∑ χ : DirichletCharacter ℂ Q,
                ‖wtIdxR N q Q j (r_q, h_q, ω, χ) *
                  ∫ p : ℝ × ℝ, F p * P₁ χ p.1 * P₂ (χ⁻¹ * liftChar hqQ ω : DirichletCharacter ℂ Q) p.2‖
          ≤ ∑ _r_q : (ZMod q)ˣ, ∑ _h_q : ZMod q, ∑ ω : DirichletCharacter ℂ q,
              ∑ χ : DirichletCharacter ℂ Q,
                ‖∫ p : ℝ × ℝ, F p * P₁ χ p.1 * P₂ (χ⁻¹ * liftChar hqQ ω : DirichletCharacter ℂ Q) p.2‖ :=
            sum_le_sum fun r_q _ => sum_le_sum fun h_q _ => sum_le_sum fun ω _ =>
              sum_le_sum fun χ _ => by
                rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_wtIdxR_le N q Q j _)
        _ ≤ ∑ _r_q : (ZMod q)ˣ, ∑ _h_q : ZMod q, ∑ _ω : DirichletCharacter ℂ q,
              (Cρ / (Xr / Na) * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi))) :=
            sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun ω _ => hχ_one ω
        _ = ((q.totient : ℝ) * (q : ℝ) * (q.totient : ℝ)) *
              (Cρ / (Xr / Na) * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi))) := by
            simp only [sum_const, card_univ, ZMod.card_units_eq_totient, ZMod.card, nsmul_eq_mul]
            have hcard_dc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
              rw [← Nat.card_eq_fintype_card]
              exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
            rw [hcard_dc]; ring
    have hq2 : (q.totient : ℝ) * (q : ℝ) ≤ L ^ (2 * A₀) := by
      have hφq_le : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
      calc (q.totient : ℝ) * (q : ℝ) ≤ (q : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_right hφq_le (by positivity)
        _ ≤ L ^ A₀ * L ^ A₀ := mul_le_mul hqLr hqLr (by positivity) (by positivity)
        _ = L ^ (2 * A₀) := by rw [← Real.rpow_add hL0]; congr 1; ring
    have harith' : (Q.totient : ℝ)⁻¹ * (Cρ / (Xr / Na) * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi))) ≤
        c₀ * V ^ 2 * (Y : ℝ) ^ 2 * Xr * L ^ (-E - 5 * A₀) := by
      dsimp only [Ks, Kb, CB, ρ, KM, KN, T, U, S₂]; rw [hc₀, hQr_eq]; exact harith
    have hinv_cancel : ∀ z : ℝ,
        ((q.totient : ℝ) * (Q.totient : ℝ))⁻¹ * (((q.totient : ℝ) * (q : ℝ) * (q.totient : ℝ)) * z) =
          ((q.totient : ℝ) * (q : ℝ)) * ((Q.totient : ℝ)⁻¹ * z) := fun z => by
      field_simp [hφqpos.ne', hφQpos.ne']
    calc ((q.totient : ℝ) * (Q.totient : ℝ))⁻¹ * _
        ≤ ((q.totient : ℝ) * (Q.totient : ℝ))⁻¹ *
            (((q.totient : ℝ) * (q : ℝ) * (q.totient : ℝ)) *
              (Cρ / (Xr / Na) * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)))) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = ((q.totient : ℝ) * (q : ℝ)) *
            ((Q.totient : ℝ)⁻¹ * (Cρ / (Xr / Na) * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)))) :=
          hinv_cancel _
      _ ≤ L ^ (2 * A₀) * (c₀ * V ^ 2 * (Y : ℝ) ^ 2 * Xr * L ^ (-E - 5 * A₀)) :=
          mul_le_mul hq2 harith' (by positivity) (by positivity)
      _ = Gb := by
          rw [hGb]
          have hpow : L ^ (2 * A₀) * L ^ (-E - 5 * A₀) = L ^ (-E - 3 * A₀) := by
            rw [← Real.rpow_add hL0]; congr 1; ring
          calc L ^ (2 * A₀) * (c₀ * V ^ 2 * (Y : ℝ) ^ 2 * Xr * L ^ (-E - 5 * A₀))
              = c₀ * V ^ 2 * (Y : ℝ) ^ 2 * Xr * (L ^ (2 * A₀) * L ^ (-E - 5 * A₀)) := by ring
            _ = _ := by rw [hpow]
  rw [QmajYR_eq_int]
  have hvol := vol_major L A₀ Y hY hL1 (by linarith)
  have hint := norm_setIntegral_le_of_norm_le_const (lt_of_le_of_lt hvol ENNReal.ofReal_lt_top) hpoint
  refine le_trans hint ?_
  have hvr : volume.real (majorArcs L A₀ Y) ≤ 16 * L ^ (3 * A₀) / (Y : ℝ) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
  have hGb0 : 0 ≤ Gb := by rw [hGb]; positivity
  calc Gb * volume.real (majorArcs L A₀ Y) ≤ Gb * (16 * L ^ (3 * A₀) / (Y : ℝ)) :=
        mul_le_mul_of_nonneg_left hvr hGb0
    _ = 16 * c₀ * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * (L ^ (-E - 3 * A₀) * L ^ (3 * A₀)) := by
        rw [hGb, hXr']; field_simp
    _ = 16 * c₀ * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
        congr 1; rw [← Real.rpow_add hL0]; congr 1; ring
    _ ≤ (16 * c₀ + 1) * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
        rw [← hV]
        nlinarith only [show 0 ≤ V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) by positivity]

end Helpers

end KcShiftReg
