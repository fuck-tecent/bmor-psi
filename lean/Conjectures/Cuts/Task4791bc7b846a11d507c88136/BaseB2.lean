import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseB1

namespace Task4791Tiers
open Finset Cyclo43.Words Cyclo43.MomentLaw Low43.LogShort Low43.BinTransfer
open Task4791Edges Task4791Bridge
open scoped ArithmeticFunction.Moebius
private theorem centerLo_item_sound {tk i : ℕ} (htk : tk < 4) (hi : i ≤ tierCC tk)
    {st : ACState} (hp1 : 0 ≤ st.1) (hp2 : 0 ≤ st.2.2.1)
    (hv : acValid st (roughEntries.filter (fun e => decide (entryIdx tk e.2.2 ≤ i)))) :
    let xlog := nodeFn tk i * (tierJ0 tk + tierStride tk * i - (tierR tk : ℕ))
    let it := mkCenterItem tk false 1 st
    ((((it.2.1 * xlog + it.2.2.1) >>> 48) + it.2.2.2.1 - it.2.2.2.2 : ℕ) : ℝ) ≤
      (420 * ((tierR tk : ℕ) : ℝ)) * ((rho43Num : ℝ) / (rho43Den : ℝ)) *
        ∑ d ∈ Low43.Long.divs Bval (nodeFn tk i),
          (ArithmeticFunction.moebius d : ℝ) * Low43.Long.mainTerm Bval (nodeFn tk i) d := by
  dsimp only [mkCenterItem]
  simp only [force_eq, Bool.false_eq_true, ite_false]
  rw [Nat.add_zero, Nat.sub_zero, divs_sum_eq_filter htk hi, list_sum_mainTerm_eq]
  obtain ⟨hA1, _, hC1, _⟩ := hv
  have hR_pos : (0 : ℝ) < ((tierR tk : ℕ) : ℝ) := by exact_mod_cast (tierR tk).2
  have hden_pos : (0 : ℝ) < (rho43Den : ℝ) := by norm_num [rho43Den]
  have hP16_pos : (0 : ℝ) < (P16N : ℝ) := Nat.cast_pos.mpr (by decide)
  have hP48_pos : (0 : ℝ) < (P48N : ℝ) := Nat.cast_pos.mpr (by decide)
  have hP64_pos : (0 : ℝ) < (P64N : ℝ) := Nat.cast_pos.mpr (by decide)
  have h64_split : (P64N : ℝ) = (P16N : ℝ) * (P48N : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) (show P64N = P16N * P48N by decide)
    simpa only [Nat.cast_mul] using h
  have hst1 : ((st.1.toNat : ℕ) : ℝ) = (st.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hp1
  have hstC : ((st.2.2.1.toNat : ℕ) : ℝ) = (st.2.2.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hp2
  set aLo := 420 * rho43Num * st.1.toNat / (rho43Den * P16N)
  set cLo := 420 * (tierR tk : ℕ) * rho43Num * Bval * st.2.2.1.toNat / (rho43Den * P64N)
  set xlog := nodeFn tk i * (tierJ0 tk + tierStride tk * i - (tierR tk : ℕ))
  have haLo_le : (aLo : ℝ) / (P48N : ℝ) ≤ 420 * ((rho43Num : ℝ) / (rho43Den : ℝ)) * ((st.1 : ℝ) / (P64N : ℝ)) := by
    have hmul : aLo * (rho43Den * P16N) ≤ 420 * rho43Num * st.1.toNat := Nat.div_mul_le_self _ _
    have hmulR : (aLo : ℝ) * ((rho43Den : ℝ) * (P16N : ℝ)) ≤ 420 * (rho43Num : ℝ) * (st.1 : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr hmul
      simpa only [Nat.cast_mul, Nat.cast_ofNat, hst1] using h
    rw [show 420 * ((rho43Num : ℝ) / (rho43Den : ℝ)) * ((st.1 : ℝ) / (P64N : ℝ)) =
      (420 * (rho43Num : ℝ) * (st.1 : ℝ)) / ((rho43Den : ℝ) * (P64N : ℝ)) by ring]
    rw [div_le_div_iff₀ hP48_pos (mul_pos hden_pos hP64_pos), h64_split]
    have := mul_le_mul_of_nonneg_right hmulR hP48_pos.le
    linarith only [this]
  have hcLo_le : (cLo : ℝ) ≤
      420 * ((tierR tk : ℕ) : ℝ) * ((rho43Num : ℝ) / (rho43Den : ℝ)) * (Bval : ℝ) * ((st.2.2.1 : ℝ) / (P64N : ℝ)) := by
    have hmul : cLo * (rho43Den * P64N) ≤ 420 * (tierR tk : ℕ) * rho43Num * Bval * st.2.2.1.toNat :=
      Nat.div_mul_le_self _ _
    have hmulR : (cLo : ℝ) * ((rho43Den : ℝ) * (P64N : ℝ)) ≤
        420 * ((tierR tk : ℕ) : ℝ) * (rho43Num : ℝ) * (Bval : ℝ) * (st.2.2.1 : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr hmul
      simpa only [Nat.cast_mul, Nat.cast_ofNat, hstC] using h
    rw [show 420 * ((tierR tk : ℕ) : ℝ) * ((rho43Num : ℝ) / (rho43Den : ℝ)) * (Bval : ℝ) * ((st.2.2.1 : ℝ) / (P64N : ℝ)) =
      (420 * ((tierR tk : ℕ) : ℝ) * (rho43Num : ℝ) * (Bval : ℝ) * (st.2.2.1 : ℝ)) / ((rho43Den : ℝ) * (P64N : ℝ)) by ring]
    exact (le_div_iff₀ (mul_pos hden_pos hP64_pos)).mpr hmulR
  have hsh_le : (((aLo * xlog) >>> 48 : ℕ) : ℝ) ≤ (aLo : ℝ) / (P48N : ℝ) * (xlog : ℝ) := by
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ 48 = P48N from (Nat.one_shiftLeft 48).symm,
      div_mul_eq_mul_div, le_div_iff₀ hP48_pos]
    have h := Nat.cast_le (α := ℝ).mpr (Nat.div_mul_le_self (aLo * xlog) P48N)
    simpa only [Nat.cast_mul] using h
  have hxl := (xlog_bounds htk hi).1
  have hA_nn : 0 ≤ (st.1 : ℝ) / (P64N : ℝ) := div_nonneg (by exact_mod_cast hp1) hP64_pos.le
  have hxl_nn : 0 ≤ (xlog : ℝ) / ((tierR tk : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hR_pos.le
  have hA_exact_nn : 0 ≤ exactA (roughEntries.filter (fun e => decide (entryIdx tk e.2.2 ≤ i))) := hA_nn.trans hA1
  have hterm1 : (((aLo * xlog) >>> 48 : ℕ) : ℝ) ≤
      (420 * ((tierR tk : ℕ) : ℝ)) * ((rho43Num : ℝ) / (rho43Den : ℝ)) *
        (exactA (roughEntries.filter (fun e => decide (entryIdx tk e.2.2 ≤ i))) *
          ((nodeFn tk i : ℝ) * (Real.log (nodeFn tk i : ℝ) - 1))) := by
    have h1 : (aLo : ℝ) / (P48N : ℝ) * (xlog : ℝ) ≤
        420 * ((rho43Num : ℝ) / (rho43Den : ℝ)) * ((st.1 : ℝ) / (P64N : ℝ)) * (xlog : ℝ) :=
      mul_le_mul_of_nonneg_right haLo_le (Nat.cast_nonneg _)
    have h2 : ((st.1 : ℝ) / (P64N : ℝ)) * ((xlog : ℝ) / ((tierR tk : ℕ) : ℝ)) ≤
        exactA (roughEntries.filter (fun e => decide (entryIdx tk e.2.2 ≤ i))) *
          ((nodeFn tk i : ℝ) * (Real.log (nodeFn tk i : ℝ) - 1)) :=
      mul_le_mul hA1 hxl hxl_nn hA_exact_nn
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 420 * ((tierR tk : ℕ) : ℝ) * ((rho43Num : ℝ) / (rho43Den : ℝ)))
    have h4 : 420 * ((tierR tk : ℕ) : ℝ) * ((rho43Num : ℝ) / (rho43Den : ℝ)) *
        (((st.1 : ℝ) / (P64N : ℝ)) * ((xlog : ℝ) / ((tierR tk : ℕ) : ℝ))) =
        420 * ((rho43Num : ℝ) / (rho43Den : ℝ)) * ((st.1 : ℝ) / (P64N : ℝ)) * (xlog : ℝ) := by
      field_simp [hR_pos.ne']
    linarith only [hsh_le, h1, h3, h4]
  have hterm2 : (cLo : ℝ) ≤
      (420 * ((tierR tk : ℕ) : ℝ)) * ((rho43Num : ℝ) / (rho43Den : ℝ)) *
        ((Bval : ℝ) * exactC (roughEntries.filter (fun e => decide (entryIdx tk e.2.2 ≤ i)))) := by
    have h1 := mul_le_mul_of_nonneg_left hC1 (by positivity : (0 : ℝ) ≤ 420 * ((tierR tk : ℕ) : ℝ) * ((rho43Num : ℝ) / (rho43Den : ℝ)) * (Bval : ℝ))
    linarith only [hcLo_le, h1]
  rw [Nat.cast_add, mul_add]
  exact add_le_add hterm1 hterm2
private theorem centerHi_item_sound {tk i : ℕ} (htk : tk < 4) (hi : i ≤ tierCC tk)
    {st : ACState} (hp1 : 0 ≤ st.1) (hp2 : 0 ≤ st.2.2.1)
    (hv : acValid st (roughEntries.filter (fun e => decide (entryIdx tk e.2.2 ≤ i)))) :
    let xlog := nodeFn tk i * (tierJ0 tk + tierStride tk * i - (tierR tk : ℕ))
    let it := mkCenterItem tk true 1 st
    (420 * ((tierR tk : ℕ) : ℝ)) * ((rho43Num : ℝ) / (rho43Den : ℝ)) *
      ∑ d ∈ Low43.Long.divs Bval (nodeFn tk i),
        (ArithmeticFunction.moebius d : ℝ) * Low43.Long.mainTerm Bval (nodeFn tk i) d ≤
      ((((it.2.1 * xlog + it.2.2.1) >>> 48) + it.2.2.2.1 - it.2.2.2.2 : ℕ) : ℝ) := by
  dsimp only [mkCenterItem]
  simp only [force_eq, ite_true]
  rw [Nat.sub_zero, divs_sum_eq_filter htk hi, list_sum_mainTerm_eq]
  obtain ⟨hA1, hA2, hC1, hC2⟩ := hv
  have hR_pos : (0 : ℝ) < ((tierR tk : ℕ) : ℝ) := by exact_mod_cast (tierR tk).2
  have hden_pos : (0 : ℝ) < (rho43Den : ℝ) := by norm_num [rho43Den]
  have hP16_pos : (0 : ℝ) < (P16N : ℝ) := Nat.cast_pos.mpr (by decide)
  have hP48_pos : (0 : ℝ) < (P48N : ℝ) := Nat.cast_pos.mpr (by decide)
  have hP64_pos : (0 : ℝ) < (P64N : ℝ) := Nat.cast_pos.mpr (by decide)
  have h64_split : (P64N : ℝ) = (P16N : ℝ) * (P48N : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) (show P64N = P16N * P48N by decide)
    simpa only [Nat.cast_mul] using h
  have hst2_nn : 0 ≤ st.2.1 := by
    have hleR : (st.1 : ℝ) / (P64N : ℝ) ≤ (st.2.1 : ℝ) / (P64N : ℝ) := hA1.trans hA2
    have : (st.1 : ℝ) ≤ (st.2.1 : ℝ) := (div_le_div_iff_of_pos_right hP64_pos).mp hleR
    have : st.1 ≤ st.2.1 := by exact_mod_cast this
    omega
  have hstC2_nn : 0 ≤ st.2.2.2 := by
    have hleR : (st.2.2.1 : ℝ) / (P64N : ℝ) ≤ (st.2.2.2 : ℝ) / (P64N : ℝ) := hC1.trans hC2
    have : (st.2.2.1 : ℝ) ≤ (st.2.2.2 : ℝ) := (div_le_div_iff_of_pos_right hP64_pos).mp hleR
    have : st.2.2.1 ≤ st.2.2.2 := by exact_mod_cast this
    omega
  have hst2 : ((st.2.1.toNat : ℕ) : ℝ) = (st.2.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hst2_nn
  have hstC2 : ((st.2.2.2.toNat : ℕ) : ℝ) = (st.2.2.2 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hstC2_nn
  set aHi := (420 * rho43Num * st.2.1.toNat + rho43Den * P16N - 1) / (rho43Den * P16N)
  set cHiBase := (420 * (tierR tk : ℕ) * rho43Num * Bval * st.2.2.2.toNat + rho43Den * P64N - 1) / (rho43Den * P64N)
  set cHiExtra := (aHi * (2 * (tierR tk : ℕ)) + (P48N - 1)) >>> 48
  set xlog := nodeFn tk i * (tierJ0 tk + tierStride tk * i - (tierR tk : ℕ))
  have hceil_div : ∀ (N D : ℕ), 0 < D → (N : ℝ) / (D : ℝ) ≤ (((N + D - 1) / D : ℕ) : ℝ) := fun N D hD => by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hD)]
    have hdm := Nat.div_add_mod (N + D - 1) D
    have hlt := Nat.mod_lt (N + D - 1) hD
    have h := Nat.cast_le (α := ℝ).mpr (show N ≤ (N + D - 1) / D * D by rw [Nat.mul_comm]; omega)
    simpa only [Nat.cast_mul] using h
  have haHi_ge : 420 * ((rho43Num : ℝ) / (rho43Den : ℝ)) * ((st.2.1 : ℝ) / (P64N : ℝ)) ≤ (aHi : ℝ) / (P48N : ℝ) := by
    have h1 := hceil_div (420 * rho43Num * st.2.1.toNat) (rho43Den * P16N) (by unfold rho43Den P16N; decide)
    have h2 : (420 * (rho43Num : ℝ) * (st.2.1 : ℝ)) / ((rho43Den : ℝ) * (P16N : ℝ)) ≤ (aHi : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, hst2] using h1
    have h3 := div_le_div_of_nonneg_right h2 hP48_pos.le
    rw [div_div, show (rho43Den : ℝ) * (P16N : ℝ) * (P48N : ℝ) = (rho43Den : ℝ) * (P64N : ℝ) by rw [h64_split]; ring] at h3
    linarith only [h3, show 420 * ((rho43Num : ℝ) / (rho43Den : ℝ)) * ((st.2.1 : ℝ) / (P64N : ℝ)) =
      (420 * (rho43Num : ℝ) * (st.2.1 : ℝ)) / ((rho43Den : ℝ) * (P64N : ℝ)) by ring]
  have hcHi_ge : 420 * ((tierR tk : ℕ) : ℝ) * ((rho43Num : ℝ) / (rho43Den : ℝ)) * (Bval : ℝ) * ((st.2.2.2 : ℝ) / (P64N : ℝ)) ≤
      (cHiBase : ℝ) := by
    have h1 := hceil_div (420 * (tierR tk : ℕ) * rho43Num * Bval * st.2.2.2.toNat) (rho43Den * P64N) (by unfold rho43Den P64N; decide)
    have h2 : (420 * ((tierR tk : ℕ) : ℝ) * (rho43Num : ℝ) * (Bval : ℝ) * (st.2.2.2 : ℝ)) / ((rho43Den : ℝ) * (P64N : ℝ)) ≤ (cHiBase : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, hstC2] using h1
    linarith only [h2, show 420 * ((tierR tk : ℕ) : ℝ) * ((rho43Num : ℝ) / (rho43Den : ℝ)) * (Bval : ℝ) * ((st.2.2.2 : ℝ) / (P64N : ℝ)) =
      (420 * ((tierR tk : ℕ) : ℝ) * (rho43Num : ℝ) * (Bval : ℝ) * (st.2.2.2 : ℝ)) / ((rho43Den : ℝ) * (P64N : ℝ)) by ring]
  have hsh1_ge : (aHi : ℝ) / (P48N : ℝ) * (xlog : ℝ) ≤ (((aHi * xlog + (P48N - 1)) >>> 48 : ℕ) : ℝ) := by
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ 48 = P48N from (Nat.one_shiftLeft 48).symm, div_mul_eq_mul_div]
    have h1 := hceil_div (aHi * xlog) P48N (by decide)
    have h2 : (aHi * xlog + (P48N - 1)) / P48N = (aHi * xlog + P48N - 1) / P48N := by
      rw [Nat.add_sub_assoc (by decide : 1 ≤ P48N)]
    rw [h2]; simpa only [Nat.cast_mul] using h1
  have hsh2_ge : (aHi : ℝ) / (P48N : ℝ) * (2 * ((tierR tk : ℕ) : ℝ)) ≤ (cHiExtra : ℝ) := by
    dsimp only [cHiExtra]
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ 48 = P48N from (Nat.one_shiftLeft 48).symm, div_mul_eq_mul_div]
    have h1 := hceil_div (aHi * (2 * (tierR tk : ℕ))) P48N (by decide)
    have h2 : (aHi * (2 * (tierR tk : ℕ)) + (P48N - 1)) / P48N =
        (aHi * (2 * (tierR tk : ℕ)) + P48N - 1) / P48N := by
      rw [Nat.add_sub_assoc (by decide : 1 ≤ P48N)]
    rw [h2]; simpa only [Nat.cast_mul, Nat.cast_ofNat] using h1
  have hxl_hi := (xlog_bounds htk hi).2
  have hxl_nn : 0 ≤ (nodeFn tk i : ℝ) * (Real.log (nodeFn tk i : ℝ) - 1) := by
    have hlo := (xlog_bounds htk hi).1
    exact (div_nonneg (Nat.cast_nonneg _) hR_pos.le).trans hlo
  have hA_exact_nn : 0 ≤ exactA (roughEntries.filter (fun e => decide (entryIdx tk e.2.2 ≤ i))) :=
    (div_nonneg (by exact_mod_cast hp1) hP64_pos.le).trans hA1
  have hterm1 : (420 * ((tierR tk : ℕ) : ℝ)) * ((rho43Num : ℝ) / (rho43Den : ℝ)) *
      (exactA (roughEntries.filter (fun e => decide (entryIdx tk e.2.2 ≤ i))) *
        ((nodeFn tk i : ℝ) * (Real.log (nodeFn tk i : ℝ) - 1))) ≤
      (((aHi * xlog + (P48N - 1)) >>> 48 : ℕ) : ℝ) + (cHiExtra : ℝ) := by
    have h1 : exactA (roughEntries.filter (fun e => decide (entryIdx tk e.2.2 ≤ i))) *
        ((nodeFn tk i : ℝ) * (Real.log (nodeFn tk i : ℝ) - 1)) ≤
        ((st.2.1 : ℝ) / (P64N : ℝ)) * (((xlog + 2 * (tierR tk : ℕ) : ℕ) : ℝ) / ((tierR tk : ℕ) : ℝ)) :=
      mul_le_mul hA2 hxl_hi hxl_nn (div_nonneg (by exact_mod_cast hst2_nn) hP64_pos.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 420 * ((tierR tk : ℕ) : ℝ) * ((rho43Num : ℝ) / (rho43Den : ℝ)))
    have h3 : 420 * ((tierR tk : ℕ) : ℝ) * ((rho43Num : ℝ) / (rho43Den : ℝ)) *
        (((st.2.1 : ℝ) / (P64N : ℝ)) * (((xlog + 2 * (tierR tk : ℕ) : ℕ) : ℝ) / ((tierR tk : ℕ) : ℝ))) =
        420 * ((rho43Num : ℝ) / (rho43Den : ℝ)) * ((st.2.1 : ℝ) / (P64N : ℝ)) * ((xlog : ℝ) + 2 * ((tierR tk : ℕ) : ℝ)) := by
      push_cast; field_simp [hR_pos.ne']
    have h4 : 420 * ((rho43Num : ℝ) / (rho43Den : ℝ)) * ((st.2.1 : ℝ) / (P64N : ℝ)) * ((xlog : ℝ) + 2 * ((tierR tk : ℕ) : ℝ)) ≤
        (aHi : ℝ) / (P48N : ℝ) * ((xlog : ℝ) + 2 * ((tierR tk : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right haHi_ge (by positivity)
    linarith only [h2, h3, h4, hsh1_ge, hsh2_ge]
  have hterm2 : (420 * ((tierR tk : ℕ) : ℝ)) * ((rho43Num : ℝ) / (rho43Den : ℝ)) *
      ((Bval : ℝ) * exactC (roughEntries.filter (fun e => decide (entryIdx tk e.2.2 ≤ i)))) ≤
      (cHiBase : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hC2 (by positivity : (0 : ℝ) ≤ 420 * ((tierR tk : ℕ) : ℝ) * ((rho43Num : ℝ) / (rho43Den : ℝ)) * (Bval : ℝ))
    linarith only [hcHi_ge, h1]
  rw [Nat.cast_add, Nat.cast_add, mul_add]
  linarith only [hterm1, hterm2]
def computeXlogW (tk nodesW : ℕ) : ℕ :=
  (tierJ0 tk - (tierR tk : ℕ)) * nodesW + tierStride tk * fast (tierD tk) 128 nodesW
private theorem computeXlogW_eq (tk : ℕ) (htk : tk < 4) :
    computeXlogW tk (nodesValOf tk) =
      packed 128 (tierNC tk) (fun i => nodeFn tk i * (tierJ0 tk + tierStride tk * i - (tierR tk : ℕ))) := by
  unfold computeXlogW
  rw [nodesW_eq tk htk]
  have hfit : Fits 128 (tierNC tk) (nodeFn tk) := fun i hi =>
    (nodeFn_le_cap htk (by unfold tierNC at hi; omega)).trans_lt (by decide)
  have hD : tierNC tk ≤ 2 ^ tierD tk := by interval_cases tk <;> decide
  rw [fast_ok (by decide) hD (nodeFn tk) hfit, scale_pack, scale_pack, pack_add]
  refine pack_congr 128 (tierNC tk) fun i _ => ?_
  have hRle : (tierR tk : ℕ) ≤ tierJ0 tk := by
    interval_cases tk <;> decide
  have hsub : tierJ0 tk - (tierR tk : ℕ) + tierStride tk * i = tierJ0 tk + tierStride tk * i - (tierR tk : ℕ) := by omega
  rw [← hsub]; ring
private theorem checkCenterItems_unpack {tk : ℕ} (htk : tk < 4) :
    let maxXlog := nodeFn tk (tierCC tk) * (tierJ0 tk + tierStride tk * tierCC tk - (tierR tk : ℕ))
    let lo := tierCenterItems tk false
    let hi := tierCenterItems tk true
    checkSortedIdx tk 0 roughEntries = true ∧
    checkScanPos tk (tierNC tk) 0 (0, 0, 0, 0) roughEntries = true ∧
    lo.length ≤ 2048 ∧ hi.length ≤ 2048 ∧
    (∀ it ∈ lo, it.2.1 * maxXlog < 2 ^ 128 ∧ ((it.2.1 * maxXlog) >>> 48) + it.2.2.2.1 ≤ centerCapOf tk) ∧
    (∀ it ∈ hi, it.2.1 * maxXlog + ((1 <<< 48) - 1) < 2 ^ 128 ∧
      ((it.2.1 * maxXlog + ((1 <<< 48) - 1)) >>> 48) + it.2.2.2.1 ≤ centerCapOf tk) := by
  have h := List.all_eq_true.mp centerItems_ok tk (List.mem_range.mpr htk)
  unfold checkCenterItems at h
  rw [nodeFnFast_eq htk le_rfl] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.one_shiftLeft] at h
  obtain ⟨⟨⟨⟨hs, hp⟩, hl1, hl2⟩, hlo⟩, hhi⟩ := h
  exact ⟨hs, hp, hl1, hl2, hlo, hhi⟩
private theorem mkCenterItem_bias_sub (tk : ℕ) (isHi : Bool) (len : ℕ) (st : ACState) :
    (mkCenterItem tk isHi len st).2.2.1 = (if isHi then (1 <<< 48) - 1 else 0) ∧
    (mkCenterItem tk isHi len st).2.2.2.2 = 0 := by
  unfold mkCenterItem; simp only [force_eq]; cases isHi <;> simp [force_eq]
private theorem scanCenter_mem_bias_sub (tk nc : ℕ) (isHi : Bool) :
    ∀ curI st rest it, it ∈ scanCenter tk nc isHi curI st rest →
      it.2.2.1 = (if isHi then (1 <<< 48) - 1 else 0) ∧ it.2.2.2.2 = 0
  | curI, st, [], it, hit => by
    unfold scanCenter at hit; split_ifs at hit with h
    · simp only [List.mem_singleton] at hit; subst hit; exact mkCenterItem_bias_sub ..
    · cases hit
  | curI, st, e :: rest, it, hit => by
    unfold scanCenter at hit; dsimp only at hit
    split_ifs at hit with h1 h2 h3
    · simp only [List.mem_singleton] at hit; subst hit; exact mkCenterItem_bias_sub ..
    · cases hit
    · rw [forceAC_eq] at hit
      rcases List.mem_cons.mp hit with rfl | hmem
      · exact mkCenterItem_bias_sub ..
      · exact scanCenter_mem_bias_sub tk nc isHi _ _ rest it hmem
    · rw [forceAC_eq] at hit
      exact scanCenter_mem_bias_sub tk nc isHi _ _ rest it hit
private theorem xlog_le_max {tk i : ℕ} (htk : tk < 4) (hi : i ≤ tierCC tk) :
    nodeFn tk i * (tierJ0 tk + tierStride tk * i - (tierR tk : ℕ)) ≤
      nodeFn tk (tierCC tk) * (tierJ0 tk + tierStride tk * tierCC tk - (tierR tk : ℕ)) := by
  have h1 : nodeFn tk i ≤ nodeFn tk (tierCC tk) :=
    edge_mono (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _)) (nodeIdx_lt htk le_rfl)
  have h2 : tierJ0 tk + tierStride tk * i - (tierR tk : ℕ) ≤
      tierJ0 tk + tierStride tk * tierCC tk - (tierR tk : ℕ) := by
    have : tierStride tk * i ≤ tierStride tk * tierCC tk := Nat.mul_le_mul_left _ hi
    omega
  exact Nat.mul_le_mul h1 h2
private theorem tierCenter_pw_eq (tk : ℕ) (htk : tk < 4) (isHi : Bool) :
    let xFn := fun i => nodeFn tk i * (tierJ0 tk + tierStride tk * i - (tierR tk : ℕ))
    pwAffineTree 11 (tierCenterItems tk isHi) (packed 128 (tierNC tk) xFn) =
      packed 128 (tierNC tk) (pwEvalFn xFn (tierCenterItems tk isHi)) := by
  intro xFn
  obtain ⟨hsort, _, hlenLo, hlenHi, hallLo, hallHi⟩ := checkCenterItems_unpack htk
  have hplen : pwItemsLen (tierCenterItems tk isHi) = tierNC tk := by
    simpa [tierCenterItems, tierCenterItemsFrom] using scanCenter_len tk (tierNC tk) isHi 0 (0, 0, 0, 0) roughEntries (Nat.zero_le _) hsort
  have hfitX : Fits 128 (pwItemsLen (tierCenterItems tk isHi)) xFn := fun i hi => by
    rw [hplen] at hi
    have h1 := nodeFn_le_cap (i := i) htk (by unfold tierNC at hi; omega)
    have h2 : tierJ0 tk + tierStride tk * i - (tierR tk : ℕ) < 16000000 := by
      interval_cases tk <;> simp only [tierJ0, tierStride, tierCC, tierCellCount, tierNC, tierR, R524k, R262k, R131k, R65k] at hi ⊢ <;> omega
    have h3 : xFn i < 11200500000000 * 16000000 := Nat.mul_lt_mul_of_le_of_lt h1 h2 (by decide)
    exact h3.trans (by decide)
  have hplen20 : pwItemsLen (tierCenterItems tk isHi) < 2 ^ 20 := by
    rw [hplen]; interval_cases tk <;> decide
  rw [← hplen]
  refine pwAffineTree_eq 11 (tierCenterItems tk isHi) xFn (by cases isHi <;> simp_all) hplen20 hfitX ?_
  intro k hk it off j hj
  have hmem : it ∈ tierCenterItems tk isHi := by
    dsimp only [it]; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  obtain ⟨hbias, hsub0⟩ := scanCenter_mem_bias_sub tk (tierNC tk) isHi 0 (0, 0, 0, 0) roughEntries it hmem
  have hoff_lt : off + j < tierNC tk := by
    have hsplit : tierCenterItems tk isHi = (tierCenterItems tk isHi).take k ++ (tierCenterItems tk isHi).drop k :=
      (List.take_append_drop k _).symm
    have hdrop_ne : (tierCenterItems tk isHi).drop k = it :: (tierCenterItems tk isHi).drop (k + 1) := by
      dsimp only [it]; rw [List.getD_eq_getElem _ _ hk]; exact List.drop_eq_getElem_cons hk
    have hsum : pwItemsLen (tierCenterItems tk isHi) = off + it.1 + pwItemsLen ((tierCenterItems tk isHi).drop (k + 1)) := by
      conv_lhs => rw [hsplit, hdrop_ne]
      simp [pwItemsLen, List.map_append, List.sum_append, pwLen, off, Nat.add_assoc]
    omega
  have hxm := xlog_le_max htk (show off + j ≤ tierCC tk by unfold tierNC at hoff_lt; omega)
  have hmul_le : it.2.1 * xFn (off + j) ≤ it.2.1 * xFn (tierCC tk) := Nat.mul_le_mul_left _ hxm
  cases isHi
  · simp only [Bool.false_eq_true, ite_false] at hbias
    have hok : it.2.1 * xFn (tierCC tk) < 2 ^ 128 := (hallLo it hmem).1
    rw [hbias, hsub0]; exact ⟨by omega, Nat.zero_le _⟩
  · simp only [ite_true] at hbias
    have hok : it.2.1 * xFn (tierCC tk) + ((1 <<< 48) - 1) < 2 ^ 128 := (hallHi it hmem).1
    rw [hbias, hsub0]; exact ⟨by omega, Nat.zero_le _⟩
private theorem tierCenter_eval_cap (tk : ℕ) (htk : tk < 4) (isHi : Bool) (i : ℕ) (hi : i < tierNC tk) :
    let xFn := fun i => nodeFn tk i * (tierJ0 tk + tierStride tk * i - (tierR tk : ℕ))
    pwEvalFn xFn (tierCenterItems tk isHi) i ≤ centerCapOf tk := by
  intro xFn
  obtain ⟨hsort, _, _, _, hallLo, hallHi⟩ := checkCenterItems_unpack htk
  have hplen : pwItemsLen (tierCenterItems tk isHi) = tierNC tk := by
    simpa [tierCenterItems, tierCenterItemsFrom] using scanCenter_len tk (tierNC tk) isHi 0 (0, 0, 0, 0) roughEntries (Nat.zero_le _) hsort
  obtain ⟨k, hk, _, _, hev⟩ := pwEvalFn_at (tierCenterItems tk isHi) xFn i (hplen.symm ▸ hi)
  rw [hev]
  set it := (tierCenterItems tk isHi).getD k (0, 0, 0, 0, 0)
  have hmem : it ∈ tierCenterItems tk isHi := by
    dsimp only [it]; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  obtain ⟨hbias, hsub0⟩ := scanCenter_mem_bias_sub tk (tierNC tk) isHi 0 (0, 0, 0, 0) roughEntries it hmem
  have hxm := xlog_le_max htk (show i ≤ tierCC tk by unfold tierNC at hi; omega)
  have hmul_le : it.2.1 * xFn i ≤ it.2.1 * xFn (tierCC tk) := Nat.mul_le_mul_left _ hxm
  have hshr_mono : ∀ a b, a ≤ b → a >>> 48 ≤ b >>> 48 := fun a b h => by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right h
  cases isHi
  · simp only [Bool.false_eq_true, ite_false] at hbias
    have hok : ((it.2.1 * xFn (tierCC tk)) >>> 48) + it.2.2.2.1 ≤ centerCapOf tk := (hallLo it hmem).2
    rw [hbias, hsub0, Nat.add_zero, Nat.sub_zero]
    have := hshr_mono _ _ hmul_le; omega
  · simp only [ite_true] at hbias
    have hok : ((it.2.1 * xFn (tierCC tk) + ((1 <<< 48) - 1)) >>> 48) + it.2.2.2.1 ≤ centerCapOf tk := (hallHi it hmem).2
    rw [hbias, hsub0, Nat.sub_zero]
    have := hshr_mono _ _ (Nat.add_le_add_right hmul_le ((1 <<< 48) - 1)); omega
def cbrtCeilGo : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, hi, _ => hi
  | fuel + 1, lo, hi, n =>
    if hi ≤ lo then lo
    else
      force ((lo + hi) / 2) fun mid =>
        if n ≤ mid * mid * mid then cbrtCeilGo fuel lo mid n
        else cbrtCeilGo fuel (mid + 1) hi n
def cbrtCeil (n : ℕ) : ℕ := force n fun nv => cbrtCeilGo 25 0 25000 nv
def buildNetBudgetBlocks (tk cc bs : ℕ) : ℕ → ℕ → List PwItem
  | 0, _ => []
  | fuel + 1, off =>
    if cc ≤ off then []
    else
      force (min cc (off + bs)) fun hi =>
      force (tierR tk : ℕ) fun R =>
      force (tierJ0 tk + tierStride tk * hi + 1) fun Jhi =>
      force ((R * R * (1 <<< 48)) / (8 * Jhi)) fun aBlk =>
      force (cbrtCeil (nodeFnFast tk hi)) fun c3 =>
      force (840 * Jhi * c3) fun cSub =>
        (hi - off, aBlk, 0, 0, cSub) :: buildNetBudgetBlocks tk cc bs fuel hi
def tierNetBudgetItems (tk : ℕ) : List PwItem :=
  let cc := tierCC tk
  let bs := (cc + 2047) / 2048
  buildNetBudgetBlocks tk cc bs 2048 0
def netBudgetCapOf : ℕ → ℕ
  | 0 => 32000000000000000
  | 1 => 16000000000000000
  | 2 => 8000000000000000
  | _ => 4000000000000000
def checkNetBlocks (tk cc bs : ℕ) : ℕ → ℕ → Bool
  | 0, off => decide (cc ≤ off)
  | fuel + 1, off =>
    if cc ≤ off then true
    else
      force (min cc (off + bs)) fun hi =>
      let R := (tierR tk : ℕ)
      force (tierJ0 tk + tierStride tk * hi + 1) fun Jhi =>
      force ((R * R * (1 <<< 48)) / (8 * Jhi)) fun aBlk =>
      force (nodeFnFast tk hi) fun vHi =>
      force (nodeFnFast tk (hi - 1)) fun vHm1 =>
      force (nodeFnFast tk off) fun vOff =>
      force (cbrtCeil vHi) fun c3 =>
      force (840 * Jhi * c3) fun cSub =>
        decide (vHi ≤ c3 * c3 * c3 ∧
          aBlk * vHm1 < 1 <<< 128 ∧
          cSub ≤ (aBlk * vOff) >>> 48 ∧
          ((aBlk * vHm1) >>> 48) - cSub ≤ netBudgetCapOf tk) &&
        checkNetBlocks tk cc bs fuel hi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem netBlocks_ok :
    (List.range 4).all (fun tk =>
      let cc := tierCC tk
      let bs := (cc + 2047) / 2048
      decide (0 < bs ∧ (tierNetBudgetItems tk).length ≤ 2048) &&
      checkNetBlocks tk cc bs 2048 0) = true := by decide +kernel
private theorem buildNetBudgetBlocks_len (tk cc bs : ℕ) :
    ∀ fuel off, off ≤ cc → checkNetBlocks tk cc bs fuel off = true →
      pwItemsLen (buildNetBudgetBlocks tk cc bs fuel off) = cc - off
  | 0, off, hle, hchk => by
    unfold checkNetBlocks at hchk
    have hge := of_decide_eq_true hchk
    simp [buildNetBudgetBlocks, pwItemsLen]; omega
  | fuel + 1, off, hle, hchk => by
    unfold checkNetBlocks at hchk
    unfold buildNetBudgetBlocks
    simp only [force_eq] at hchk ⊢
    by_cases hdone : cc ≤ off
    · rw [ite_eq_left hdone]; simp [pwItemsLen]; omega
    · rw [ite_eq_right hdone] at hchk ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      simp only [pwItemsLen, List.map_cons, List.sum_cons, pwLen]
      have hrec := buildNetBudgetBlocks_len tk cc bs fuel (min cc (off + bs)) (Nat.min_le_left _ _) hchk.2
      unfold pwItemsLen at hrec
      omega
private theorem buildNetBudgetBlocks_at (tk cc bs : ℕ) (htk : tk < 4) (hcc : cc ≤ tierCC tk) (hbs : 0 < bs) :
    ∀ fuel off, off ≤ cc → checkNetBlocks tk cc bs fuel off = true →
      ∀ k < (buildNetBudgetBlocks tk cc bs fuel off).length,
        let L := buildNetBudgetBlocks tk cc bs fuel off
        let it := L.getD k (0, 0, 0, 0, 0)
        let lo := off + pwItemsLen (L.take k)
        let hi := lo + it.1
        hi ≤ cc ∧ 0 < it.1 ∧
        let R := (tierR tk : ℕ)
        let Jhi := tierJ0 tk + tierStride tk * hi + 1
        let c3 := cbrtCeil (nodeFn tk hi)
        it.2.1 = (R * R * (1 <<< 48)) / (8 * Jhi) ∧
        it.2.2.1 = 0 ∧ it.2.2.2.1 = 0 ∧ it.2.2.2.2 = 840 * Jhi * c3 ∧
        nodeFn tk hi ≤ c3 * c3 * c3 ∧
        it.2.1 * nodeFn tk (hi - 1) < 2 ^ 128 ∧
        it.2.2.2.2 ≤ (it.2.1 * nodeFn tk lo) >>> 48 ∧
        ((it.2.1 * nodeFn tk (hi - 1)) >>> 48) - it.2.2.2.2 ≤ netBudgetCapOf tk
  | 0, _, _, _, _, hk => by simp [buildNetBudgetBlocks] at hk
  | fuel + 1, off, hle, hchk, k, hk => by
    unfold checkNetBlocks at hchk
    unfold buildNetBudgetBlocks at hk ⊢
    simp only [force_eq] at hchk hk ⊢
    by_cases hdone : cc ≤ off
    · rw [ite_eq_left hdone] at hk; simp at hk
    · rw [ite_eq_right hdone] at hchk hk ⊢
      have hhi_le_cc : min cc (off + bs) ≤ tierCC tk := (Nat.min_le_left _ _).trans hcc
      have hnf_hi : nodeFnFast tk (min cc (off + bs)) = nodeFn tk (min cc (off + bs)) :=
        nodeFnFast_eq htk hhi_le_cc
      have hnf_hm1 : nodeFnFast tk (min cc (off + bs) - 1) = nodeFn tk (min cc (off + bs) - 1) :=
        nodeFnFast_eq htk (by omega)
      have hnf_off : nodeFnFast tk off = nodeFn tk off :=
        nodeFnFast_eq htk (by omega)
      rw [hnf_hi, hnf_hm1, hnf_off] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.one_shiftLeft] at hchk
      obtain ⟨⟨hc3, hfit, hsub, hcap⟩, hchkR⟩ := hchk
      cases k with
      | zero =>
        simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, List.take_zero, pwItemsLen,
          List.map_nil, List.sum_nil, Nat.add_zero]
        have hhi : off + (min cc (off + bs) - off) = min cc (off + bs) := by omega
        have hpos : 0 < min cc (off + bs) - off := by omega
        rw [hnf_hi, hhi]
        exact ⟨by omega, hpos, rfl, trivial, trivial, rfl, hc3, hfit, hsub, hcap⟩
      | succ k' =>
        simp only [List.length_cons] at hk
        have hrec := buildNetBudgetBlocks_at tk cc bs htk hcc hbs fuel (min cc (off + bs)) (Nat.min_le_left _ _) hchkR k' (by omega)
        simp only [List.getD, List.getElem?_cons_succ, List.take_succ_cons, pwItemsLen, List.map_cons,
          List.sum_cons, pwLen] at hrec ⊢
        have hlo : off + (min cc (off + bs) - off + (List.map pwLen ((buildNetBudgetBlocks tk cc bs fuel (min cc (off + bs))).take k')).sum) =
            min cc (off + bs) + (List.map pwLen ((buildNetBudgetBlocks tk cc bs fuel (min cc (off + bs))).take k')).sum := by
          omega
        rwa [hlo]
private theorem rpow_third_le {x c : ℕ} (h : x ≤ c * c * c) :
    (x : ℝ) ^ (1 / 3 : ℝ) ≤ (c : ℝ) := by
  have hxR : (x : ℝ) ≤ (c : ℝ) ^ (3 : ℕ) := by
    have : x ≤ c ^ 3 := by simpa [pow_succ, Nat.mul_assoc] using h
    exact_mod_cast this
  have h1 := Real.rpow_le_rpow (Nat.cast_nonneg x) hxR (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast (c : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg c)] at h1
  norm_num at h1
  exact h1
private theorem netBudget_pw_eq (tk : ℕ) (htk : tk < 4) :
    pwAffineTree 11 (tierNetBudgetItems tk) (packed 128 (tierCC tk) (nodeFn tk)) =
      packed 128 (tierCC tk) (pwEvalFn (nodeFn tk) (tierNetBudgetItems tk)) := by
  have hall := List.all_eq_true.mp netBlocks_ok tk (List.mem_range.mpr htk)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  obtain ⟨⟨hbs, hlen⟩, hchk⟩ := hall
  have hplen : pwItemsLen (tierNetBudgetItems tk) = tierCC tk := by
    simpa [tierNetBudgetItems] using buildNetBudgetBlocks_len tk (tierCC tk) ((tierCC tk + 2047) / 2048) 2048 0 (Nat.zero_le _) hchk
  have hfitN : Fits 128 (pwItemsLen (tierNetBudgetItems tk)) (nodeFn tk) := fun i hi => by
    rw [hplen] at hi
    exact (nodeFn_le_cap htk (by omega)).trans_lt (by decide)
  have hplen20 : pwItemsLen (tierNetBudgetItems tk) < 2 ^ 20 := by
    rw [hplen]; interval_cases tk <;> decide
  rw [← hplen]
  refine pwAffineTree_eq 11 (tierNetBudgetItems tk) (nodeFn tk) (by omega) hplen20 hfitN ?_
  intro k hk it off j hj
  have hat := buildNetBudgetBlocks_at tk (tierCC tk) ((tierCC tk + 2047) / 2048) htk le_rfl hbs 2048 0 (Nat.zero_le _) hchk k hk
  simp only [Nat.zero_add] at hat
  change off + it.1 ≤ tierCC tk ∧ 0 < it.1 ∧
    it.2.1 = ((tierR tk : ℕ) * (tierR tk : ℕ) * (1 <<< 48)) / (8 * (tierJ0 tk + tierStride tk * (off + it.1) + 1)) ∧
    it.2.2.1 = 0 ∧ it.2.2.2.1 = 0 ∧
    it.2.2.2.2 = 840 * (tierJ0 tk + tierStride tk * (off + it.1) + 1) * cbrtCeil (nodeFn tk (off + it.1)) ∧
    nodeFn tk (off + it.1) ≤ cbrtCeil (nodeFn tk (off + it.1)) * cbrtCeil (nodeFn tk (off + it.1)) * cbrtCeil (nodeFn tk (off + it.1)) ∧
    it.2.1 * nodeFn tk (off + it.1 - 1) < 2 ^ 128 ∧
    it.2.2.2.2 ≤ (it.2.1 * nodeFn tk off) >>> 48 ∧
    ((it.2.1 * nodeFn tk (off + it.1 - 1)) >>> 48) - it.2.2.2.2 ≤ netBudgetCapOf tk at hat
  obtain ⟨hhi_le, hpos, _, hbias0, hadd0, _, _, hfit_hi, hsub_lo, _⟩ := hat
  have hmono_lo : nodeFn tk off ≤ nodeFn tk (off + j) :=
    edge_mono (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)) (nodeIdx_lt htk (by omega))
  have hmono_hi : nodeFn tk (off + j) ≤ nodeFn tk (off + it.1 - 1) :=
    edge_mono (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)) (nodeIdx_lt htk (by omega))
  have hm1 : it.2.1 * nodeFn tk (off + j) ≤ it.2.1 * nodeFn tk (off + it.1 - 1) := Nat.mul_le_mul_left _ hmono_hi
  have hm2 : it.2.1 * nodeFn tk off ≤ it.2.1 * nodeFn tk (off + j) := Nat.mul_le_mul_left _ hmono_lo
  have hshr : (it.2.1 * nodeFn tk off) >>> 48 ≤ (it.2.1 * nodeFn tk (off + j)) >>> 48 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right hm2
  rw [hbias0, hadd0, Nat.add_zero, Nat.add_zero]
  exact ⟨by omega, by omega⟩
private theorem netBudget_eval_spec {tk i : ℕ} (htk : tk < 4) (hi : i < tierCC tk) :
    pwEvalFn (nodeFn tk) (tierNetBudgetItems tk) i ≤ netBudgetCapOf tk ∧
    (pwEvalFn (nodeFn tk) (tierNetBudgetItems tk) i : ℝ) ≤
      ((tierR tk : ℕ) : ℝ) * (nodeFn tk i : ℝ) / (8 * Real.log (nodeFn tk (i + 1) : ℝ)) -
      840 * ((tierR tk : ℕ) : ℝ) * (nodeFn tk (i + 1) : ℝ) ^ (1 / 3 : ℝ) * Real.log (nodeFn tk (i + 1) : ℝ) := by
  have hall := List.all_eq_true.mp netBlocks_ok tk (List.mem_range.mpr htk)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  obtain ⟨⟨hbs, _⟩, hchk⟩ := hall
  have hplen : pwItemsLen (tierNetBudgetItems tk) = tierCC tk := by
    simpa [tierNetBudgetItems] using buildNetBudgetBlocks_len tk (tierCC tk) ((tierCC tk + 2047) / 2048) 2048 0 (Nat.zero_le _) hchk
  obtain ⟨k, hk, hlo, hhi, hev⟩ := pwEvalFn_at (tierNetBudgetItems tk) (nodeFn tk) i (hplen.symm ▸ hi)
  set it := (tierNetBudgetItems tk).getD k (0, 0, 0, 0, 0)
  set off := pwItemsLen ((tierNetBudgetItems tk).take k)
  set hiIdx := off + it.1
  have hat := buildNetBudgetBlocks_at tk (tierCC tk) ((tierCC tk + 2047) / 2048) htk le_rfl hbs 2048 0 (Nat.zero_le _) hchk k hk
  simp only [Nat.zero_add] at hat
  change hiIdx ≤ tierCC tk ∧ 0 < it.1 ∧
    it.2.1 = ((tierR tk : ℕ) * (tierR tk : ℕ) * (1 <<< 48)) / (8 * (tierJ0 tk + tierStride tk * hiIdx + 1)) ∧
    it.2.2.1 = 0 ∧ it.2.2.2.1 = 0 ∧
    it.2.2.2.2 = 840 * (tierJ0 tk + tierStride tk * hiIdx + 1) * cbrtCeil (nodeFn tk hiIdx) ∧
    nodeFn tk hiIdx ≤ cbrtCeil (nodeFn tk hiIdx) * cbrtCeil (nodeFn tk hiIdx) * cbrtCeil (nodeFn tk hiIdx) ∧
    it.2.1 * nodeFn tk (hiIdx - 1) < 2 ^ 128 ∧
    it.2.2.2.2 ≤ (it.2.1 * nodeFn tk off) >>> 48 ∧
    ((it.2.1 * nodeFn tk (hiIdx - 1)) >>> 48) - it.2.2.2.2 ≤ netBudgetCapOf tk at hat
  obtain ⟨hhi_le, hpos, ha_eq, hbias0, hadd0, hsub_eq, hc3, _, hsub_lo, hcap⟩ := hat
  have hmono_lo : nodeFn tk off ≤ nodeFn tk i :=
    edge_mono (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hlo) _)) (nodeIdx_lt htk (by omega))
  have hmono_hi : nodeFn tk i ≤ nodeFn tk (hiIdx - 1) :=
    edge_mono (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)) (nodeIdx_lt htk (by omega))
  have hmono_n1 : nodeFn tk (i + 1) ≤ nodeFn tk hiIdx :=
    edge_mono (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)) (nodeIdx_lt htk (by omega))
  have hshr_lo : (it.2.1 * nodeFn tk off) >>> 48 ≤ (it.2.1 * nodeFn tk i) >>> 48 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ hmono_lo)
  have hshr_hi : (it.2.1 * nodeFn tk i) >>> 48 ≤ (it.2.1 * nodeFn tk (hiIdx - 1)) >>> 48 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ hmono_hi)
  rw [hev, hbias0, hadd0, Nat.add_zero, Nat.add_zero]
  refine ⟨by omega, ?_⟩
  have hsub_ge : it.2.2.2.2 ≤ (it.2.1 * nodeFn tk i) >>> 48 := hsub_lo.trans hshr_lo
  rw [Nat.cast_sub hsub_ge]
  set R := (tierR tk : ℕ)
  set Jhi := tierJ0 tk + tierStride tk * hiIdx + 1
  set c3 := cbrtCeil (nodeFn tk hiIdx)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (tierR tk).2
  have hJhi_pos : (0 : ℝ) < (Jhi : ℝ) := by exact_mod_cast (show 0 < Jhi by omega)
  have hlog_pos : 0 < Real.log (nodeFn tk (i + 1) : ℝ) := by
    have := nodeFn_ge_900B htk (by omega : i + 1 ≤ tierCC tk)
    exact Real.log_pos (by exact_mod_cast (show 1 < nodeFn tk (i + 1) by omega))
  have hlog_lt : Real.log (nodeFn tk (i + 1) : ℝ) < (Jhi : ℝ) / (R : ℝ) := by
    have h1 := nodeFn_log_hi htk (show i + 1 ≤ tierCC tk by omega)
    have h2 : tierJ0 tk + tierStride tk * (i + 1) + 1 ≤ Jhi := by
      have : tierStride tk * (i + 1) ≤ tierStride tk * hiIdx := Nat.mul_le_mul_left _ (by omega)
      omega
    have h3 : (((tierJ0 tk + tierStride tk * (i + 1) : ℕ) : ℝ) + 1) / (R : ℝ) ≤ (Jhi : ℝ) / (R : ℝ) := by
      apply div_le_div_of_nonneg_right _ hR_pos.le
      norm_cast
    exact lt_of_lt_of_le h1 h3
  have hterm1 : (((it.2.1 * nodeFn tk i) >>> 48 : ℕ) : ℝ) ≤
      (R : ℝ) * (nodeFn tk i : ℝ) / (8 * Real.log (nodeFn tk (i + 1) : ℝ)) := by
    have hP48_pos : (0 : ℝ) < (P48N : ℝ) := Nat.cast_pos.mpr (by decide)
    have ha_le : (it.2.1 : ℝ) / (P48N : ℝ) ≤ (R : ℝ) * (R : ℝ) / (8 * (Jhi : ℝ)) := by
      rw [ha_eq]
      have hm := Nat.div_mul_le_self (R * R * P48N) (8 * Jhi)
      have hmR : (((R * R * P48N) / (8 * Jhi) : ℕ) : ℝ) * (8 * (Jhi : ℝ)) ≤
          (R : ℝ) * (R : ℝ) * (P48N : ℝ) := by
        have h := Nat.cast_le (α := ℝ).mpr hm
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
      rw [div_le_div_iff₀ hP48_pos (by positivity)]
      linarith only [hmR]
    have hsh : (((it.2.1 * nodeFn tk i) >>> 48 : ℕ) : ℝ) ≤ (it.2.1 : ℝ) / (P48N : ℝ) * (nodeFn tk i : ℝ) := by
      rw [Nat.shiftRight_eq_div_pow, show 2 ^ 48 = P48N from (Nat.one_shiftLeft 48).symm,
        div_mul_eq_mul_div, le_div_iff₀ hP48_pos]
      have h := Nat.cast_le (α := ℝ).mpr (Nat.div_mul_le_self (it.2.1 * nodeFn tk i) P48N)
      simpa only [Nat.cast_mul] using h
    have hinv : (R : ℝ) / (8 * (Jhi : ℝ)) ≤ 1 / (8 * Real.log (nodeFn tk (i + 1) : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have := (lt_div_iff₀ hR_pos).mp hlog_lt
      linarith
    have hmul : (R : ℝ) * (R : ℝ) / (8 * (Jhi : ℝ)) * (nodeFn tk i : ℝ) ≤
        (R : ℝ) * (nodeFn tk i : ℝ) / (8 * Real.log (nodeFn tk (i + 1) : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ (R : ℝ) * (nodeFn tk i : ℝ))
      linarith only [h1,
        show (R : ℝ) * (nodeFn tk i : ℝ) * ((R : ℝ) / (8 * (Jhi : ℝ))) = (R : ℝ) * (R : ℝ) / (8 * (Jhi : ℝ)) * (nodeFn tk i : ℝ) by ring,
        show (R : ℝ) * (nodeFn tk i : ℝ) * (1 / (8 * Real.log (nodeFn tk (i + 1) : ℝ))) =
          (R : ℝ) * (nodeFn tk i : ℝ) / (8 * Real.log (nodeFn tk (i + 1) : ℝ)) by ring]
    exact hsh.trans ((mul_le_mul_of_nonneg_right ha_le (Nat.cast_nonneg _)).trans hmul)
  have hterm2 : 840 * (R : ℝ) * (nodeFn tk (i + 1) : ℝ) ^ (1 / 3 : ℝ) * Real.log (nodeFn tk (i + 1) : ℝ) ≤
      (it.2.2.2.2 : ℝ) := by
    rw [hsub_eq]; push_cast
    have hc3_ge : (nodeFn tk (i + 1) : ℝ) ^ (1 / 3 : ℝ) ≤ (c3 : ℝ) :=
      rpow_third_le (hmono_n1.trans hc3)
    have hlog_le : (R : ℝ) * Real.log (nodeFn tk (i + 1) : ℝ) ≤ (Jhi : ℝ) := by
      linarith only [(lt_div_iff₀ hR_pos).mp hlog_lt]
    have hprod := mul_le_mul hc3_ge hlog_le (by positivity) (Nat.cast_nonneg c3)
    have h840 := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 840)
    linarith only [h840]
  linarith only [hterm1, hterm2]
def nzEventsFrom (entries : List (ℕ × ℤ × ℕ)) (tk : ℕ) : List (ℕ × ℕ) :=
  entries.filterMap fun e =>
    let idx := entryIdx tk e.2.2
    if idx < tierNC tk then some (idx, 1) else none
def nzEvents (tk : ℕ) : List (ℕ × ℕ) := nzEventsFrom roughEntries tk
private theorem nzEvents_idx {tk : ℕ} {e : ℕ × ℕ} (he : e ∈ nzEvents tk) : e.1 < tierNC tk := by
  unfold nzEvents nzEventsFrom at he
  obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp he
  dsimp only at hx
  split_ifs at hx with h
  simp only [Option.some.injEq] at hx; subst hx; exact h
private theorem nzEvents_sum_lt (tk : ℕ) : ((nzEvents tk).map Prod.snd).sum < 2 ^ 128 - 1 := by
  have hle : ((nzEvents tk).map Prod.snd).sum ≤ roughEntries.length := by
    have h1 : ∀ (L : List (ℕ × ℤ × ℕ)),
        ((L.filterMap fun e => if entryIdx tk e.2.2 < tierNC tk then some (entryIdx tk e.2.2, 1) else none).map Prod.snd).sum ≤ L.length := by
      intro L; induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filterMap_cons, List.length_cons]
        split_ifs <;> simp <;> omega
    exact h1 roughEntries
  have hlen : roughEntries.length = 1547 :=
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp roughEntries_ok).1
  omega
private theorem nzEvents_step_eq {tk i : ℕ} (htk : tk < 4) (hi : i < tierNC tk) :
    sparseStep (nzEvents tk) i = (Low43.Long.nonzeroDivs Bval (nodeFn tk i)).card := by
  rw [nonzeroDivs_card_eq_filter htk (by unfold tierNC at hi; omega)]
  unfold sparseStep nzEvents nzEventsFrom
  have haux : ∀ (L : List (ℕ × ℤ × ℕ)),
      (((L.filterMap fun e => if entryIdx tk e.2.2 < tierNC tk then some (entryIdx tk e.2.2, 1) else none).filter
        (fun p => decide (p.1 ≤ i))).map Prod.snd).sum =
      (L.filter (fun e => decide (entryIdx tk e.2.2 ≤ i))).length := by
    intro L; induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases hlt : entryIdx tk x.2.2 < tierNC tk
      · rw [ite_eq_left hlt]
        by_cases hle : entryIdx tk x.2.2 ≤ i
        · simp [hle, ih, Nat.add_comm]
        · simp [hle, ih]
      · rw [ite_eq_right hlt]
        have hnot : ¬ entryIdx tk x.2.2 ≤ i := by omega
        simp [hnot, ih]
  exact haux roughEntries
def minKey : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [e] => e.1
  | e :: rest => min e.1 (minKey rest)
private theorem minKey_le : ∀ (es : List (ℕ × ℕ)) (e : ℕ × ℕ), e ∈ es → minKey es ≤ e.1
  | [], _, h => by cases h
  | [x], e, h => by simp only [List.mem_singleton] at h; subst h; exact le_rfl
  | x :: y :: rest, e, h => by
    unfold minKey
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.min_le_left _ _
    · exact (Nat.min_le_right _ _).trans (minKey_le (y :: rest) e hm)
private theorem le_minKey : ∀ (es : List (ℕ × ℕ)) (base : ℕ),
    es ≠ [] → (∀ e ∈ es, base ≤ e.1) → base ≤ minKey es
  | [], _, hne, _ => absurd rfl hne
  | [x], base, _, h => h x List.mem_cons_self
  | x :: y :: rest, base, _, h => by
    unfold minKey
    exact Nat.le_min.mpr ⟨h x List.mem_cons_self,
      le_minKey (y :: rest) base (List.cons_ne_nil _ _) (fun e he => h e (List.mem_cons_of_mem _ he))⟩
def sparseRelTree (w : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → ℕ
  | _, _, [] => 0
  | _, base, [e] => e.2 <<< (w * (e.1 - base))
  | 0, base, es => es.foldl (fun acc e => acc + (e.2 <<< (w * (e.1 - base)))) 0
  | fuel + 1, base, es =>
    let mid := es.length / 2
    let left := es.take mid
    let right := es.drop mid
    let rBase := minKey right
    force (sparseRelTree w fuel base left) fun l =>
    force (sparseRelTree w fuel rBase right) fun r =>
      l + (r <<< (w * (rBase - base)))
private theorem sparseWord_foldl_shift (w : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (init : ℕ),
      L.foldl (fun acc e => acc + (e.2 <<< (w * e.1))) init = init + sparseWord w L
  | [], init => by simp [sparseWord]
  | e :: rest, init => by
    simp only [List.foldl_cons, sparseWord, Nat.zero_add]
    rw [sparseWord_foldl_shift w rest, sparseWord_foldl_shift w rest (e.2 <<< (w * e.1)), Nat.add_assoc]
private theorem sparseWord_append (w : ℕ) (L R : List (ℕ × ℕ)) :
    sparseWord w (L ++ R) = sparseWord w L + sparseWord w R := by
  unfold sparseWord
  rw [List.foldl_append, sparseWord_foldl_shift]
  rfl
private theorem sparseRel_foldl_shl (w base : ℕ) :
    ∀ (es : List (ℕ × ℕ)) (init : ℕ), (∀ e ∈ es, base ≤ e.1) →
      (es.foldl (fun acc e => acc + (e.2 <<< (w * (e.1 - base)))) init) <<< (w * base) =
        (init <<< (w * base)) + sparseWord w es
  | [], init, _ => by simp [sparseWord]
  | e :: rest, init, h => by
    have hbe := h e List.mem_cons_self
    have hrest : ∀ x ∈ rest, base ≤ x.1 := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons, sparseWord, Nat.zero_add]
    rw [sparseRel_foldl_shl w base rest _ hrest, sparseWord_foldl_shift w rest (e.2 <<< (w * e.1))]
    simp only [Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hbe]
    ring
private theorem sparseRelTree_eq (w : ℕ) :
    ∀ fuel base (es : List (ℕ × ℕ)), (∀ e ∈ es, base ≤ e.1) →
      sparseRelTree w fuel base es <<< (w * base) = sparseWord w es
  | fuel, base, [], _ => by cases fuel <;> simp [sparseRelTree, sparseWord]
  | fuel, base, [e], h => by
    have hbe := h e List.mem_cons_self
    cases fuel <;>
      simp only [sparseRelTree, sparseWord, List.foldl_cons, List.foldl_nil, Nat.zero_add,
        Nat.shiftLeft_eq, Nat.mul_assoc, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hbe]
  | 0, base, e1 :: e2 :: rest, h => by
    simpa [sparseRelTree] using sparseRel_foldl_shl w base (e1 :: e2 :: rest) 0 h
  | fuel + 1, base, e1 :: e2 :: rest, h => by
    rw [sparseRelTree, force_eq, force_eq]
    · set es := e1 :: e2 :: rest
      set mid := es.length / 2
      set left := es.take mid
      set right := es.drop mid
      have happ : left ++ right = es := List.take_append_drop mid es
      have hne : right ≠ [] := by
        intro h0
        have : right.length = es.length - mid := List.length_drop
        rw [h0] at this; simp only [List.length_nil] at this
        have : 2 ≤ es.length := by simp [es]
        omega
      have hL : ∀ e ∈ left, base ≤ e.1 := fun e he => h e (happ ▸ List.mem_append_left right he)
      have hR : ∀ e ∈ right, base ≤ e.1 := fun e he => h e (happ ▸ List.mem_append_right left he)
      have hbR : base ≤ minKey right := le_minKey right base hne hR
      have hRm : ∀ e ∈ right, minKey right ≤ e.1 := fun e he => minKey_le right e he
      have hshl : (sparseRelTree w fuel base left +
          (sparseRelTree w fuel (minKey right) right <<< (w * (minKey right - base)))) <<< (w * base) =
          (sparseRelTree w fuel base left <<< (w * base)) +
          (sparseRelTree w fuel (minKey right) right <<< (w * minKey right)) := by
        simp only [Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hbR]
      rw [hshl, sparseRelTree_eq w fuel base left hL, sparseRelTree_eq w fuel (minKey right) right hRm,
        ← sparseWord_append, happ]
    · intro h0; cases h0
    · intro _ h0; cases h0
def computeNzLogFullFrom (entries : List (ℕ × ℤ × ℕ)) (tk : ℕ) : ℕ :=
  force (prefixW 128 (tierNC tk) (sparseRelTree 128 11 0 (nzEventsFrom entries tk))) fun nzW =>
    420 * ((tierJ0 tk + 1) * nzW + tierStride tk * fast (tierD tk) 128 nzW)
def computeNzLogFull (tk : ℕ) : ℕ := computeNzLogFullFrom roughEntries tk
private theorem computeNzLogFull_eq (tk : ℕ) (htk : tk < 4) :
    computeNzLogFull tk =
      packed 128 (tierNC tk) (fun i =>
        420 * (tierJ0 tk + tierStride tk * i + 1) * (Low43.Long.nonzeroDivs Bval (nodeFn tk i)).card) := by
  unfold computeNzLogFull computeNzLogFullFrom
  change force (prefixW 128 (tierNC tk) (sparseRelTree 128 11 0 (nzEvents tk))) _ = _
  have hsp : sparseRelTree 128 11 0 (nzEvents tk) = sparseWord 128 (nzEvents tk) := by
    simpa only [Nat.mul_zero, Nat.shiftLeft_zero] using
      sparseRelTree_eq 128 11 0 (nzEvents tk) (fun _ _ => Nat.zero_le _)
  rw [force_eq, hsp, sparsePrefix_eq (by decide) (nzEvents tk) (fun _ h => nzEvents_idx h) (nzEvents_sum_lt tk)]
  have hfit : Fits 128 (tierNC tk) (sparseStep (nzEvents tk)) := fun i hi => by
    have hle : sparseStep (nzEvents tk) i ≤ ((nzEvents tk).map Prod.snd).sum := by
      unfold sparseStep
      have : ∀ (L : List (ℕ × ℕ)), ((L.filter (fun e => decide (e.1 ≤ i))).map Prod.snd).sum ≤ (L.map Prod.snd).sum := by
        intro L; induction L with
        | nil => simp
        | cons x xs ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]; split_ifs <;> (try simp) <;> omega
      exact this _
    have := nzEvents_sum_lt tk; omega
  have hD : tierNC tk ≤ 2 ^ tierD tk := by interval_cases tk <;> decide
  rw [fast_ok (by decide) hD _ hfit, scale_pack, scale_pack, pack_add, scale_pack]
  refine pack_congr 128 (tierNC tk) fun i hi => ?_
  rw [nzEvents_step_eq htk hi]; ring
def sqrtMulCoeff (tk : ℕ) : ℕ :=
  (420 * (tierR tk : ℕ) * (1 <<< 48) + 999999) / 1000000
def computeSqrtUnitHiW (tk sqrtW : ℕ) : ℕ :=
  force sqrtW fun sw =>
  pwAffineTree 0 [(tierCC tk, sqrtMulCoeff tk, (1 <<< 48) - 1, 0, 0)] (sw >>> 128)
def sqrtUnitCapOf (tk : ℕ) : ℕ :=
  (sqrtMulCoeff tk * 3350000 + ((1 <<< 48) - 1)) >>> 48
private theorem computeSqrtUnitHiW_eq (tk : ℕ) (htk : tk < 4) :
    computeSqrtUnitHiW tk (sqrtValOf tk) =
      packed 128 (tierCC tk) (fun i => (sqrtMulCoeff tk * sqrtFn tk (i + 1) + ((1 <<< 48) - 1)) >>> 48) := by
  unfold computeSqrtUnitHiW
  rw [force_eq, sqrtW_eq tk htk]
  have hfitS : Fits 128 (tierNC tk) (sqrtFn tk) := fun i hi =>
    (sqrtFn_le_cap htk (by unfold tierNC at hi; omega)).trans_lt (by decide)
  have hshr : packed 128 (tierNC tk) (sqrtFn tk) >>> 128 = packed 128 (tierCC tk) (fun i => sqrtFn tk (i + 1)) :=
    Cyclo43.MomentLaw.shr_one 128 (tierCC tk) (sqrtFn tk) hfitS
  rw [hshr]
  have hplen : pwItemsLen [(tierCC tk, sqrtMulCoeff tk, (1 <<< 48) - 1, 0, 0)] = tierCC tk := by simp [pwItemsLen, pwLen]
  have hfit1 : Fits 128 (pwItemsLen [(tierCC tk, sqrtMulCoeff tk, (1 <<< 48) - 1, 0, 0)]) (fun i => sqrtFn tk (i + 1)) := by
    rw [hplen]; exact fun i hi => hfitS (i + 1) (by unfold tierNC; omega)
  have hMlt : sqrtMulCoeff tk < 2 ^ 58 := by interval_cases tk <;> decide
  have hplen20 : pwItemsLen [(tierCC tk, sqrtMulCoeff tk, (1 <<< 48) - 1, 0, 0)] < 2 ^ 20 := by
    rw [hplen]; interval_cases tk <;> decide
  have hpe := pwAffineTree_eq 0 [(tierCC tk, sqrtMulCoeff tk, (1 <<< 48) - 1, 0, 0)] (fun i => sqrtFn tk (i + 1))
    (by simp) hplen20 hfit1 (fun k hk j hj => by
      have hk0 : k = 0 := by simp at hk; exact hk
      subst hk0
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, List.take_zero, pwItemsLen,
        List.map_nil, List.sum_nil, Nat.zero_add] at hj ⊢
      have hs := sqrtFn_le_cap htk (show j + 1 ≤ tierCC tk by omega)
      refine ⟨?_, Nat.zero_le _⟩
      have h1 : sqrtMulCoeff tk * sqrtFn tk (j + 1) ≤ 2 ^ 58 * 3350000 := Nat.mul_le_mul hMlt.le hs
      have h2 : 2 ^ 58 * 3350000 + ((1 <<< 48) - 1) < 2 ^ 128 := by decide
      omega)
  rw [hplen] at hpe
  rw [hpe]
  exact pack_congr 128 (tierCC tk) fun i hi => by simp [pwEvalFn, hi]
private theorem sqrtUnitHi_spec_aux {tk i : ℕ} (htk : tk < 4) (hi : i < tierCC tk) :
    (sqrtMulCoeff tk * sqrtFn tk (i + 1) + ((1 <<< 48) - 1)) >>> 48 ≤ sqrtUnitCapOf tk ∧
    (420 * ((tierR tk : ℕ) : ℝ)) * Real.sqrt (nodeFn tk (i + 1) : ℝ) / 1000000 ≤
      (((sqrtMulCoeff tk * sqrtFn tk (i + 1) + ((1 <<< 48) - 1)) >>> 48 : ℕ) : ℝ) := by
  have hs := sqrtFn_le_cap htk (show i + 1 ≤ tierCC tk by omega)
  refine ⟨?_, ?_⟩
  · unfold sqrtUnitCapOf
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _)
  · have hsq := nodeFn_sqrt_le htk (show i + 1 ≤ tierCC tk by omega)
    have hP48_pos : (0 : ℝ) < (P48N : ℝ) := Nat.cast_pos.mpr (by decide)
    have h1 : (420 * ((tierR tk : ℕ) : ℝ)) / 1000000 ≤ (sqrtMulCoeff tk : ℝ) / (P48N : ℝ) := by
      unfold sqrtMulCoeff
      have hdm := Nat.div_add_mod (420 * (tierR tk : ℕ) * P48N + 999999) 1000000
      have hlt := Nat.mod_lt (420 * (tierR tk : ℕ) * P48N + 999999) (by decide : 0 < 1000000)
      have hle : 420 * (tierR tk : ℕ) * P48N ≤
          (420 * (tierR tk : ℕ) * P48N + 999999) / 1000000 * 1000000 := by
        rw [Nat.mul_comm] at hdm; omega
      have hleR : 420 * ((tierR tk : ℕ) : ℝ) * (P48N : ℝ) ≤
          (((420 * (tierR tk : ℕ) * P48N + 999999) / 1000000 : ℕ) : ℝ) * 1000000 := by
        have h := Nat.cast_le (α := ℝ).mpr hle
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
      rw [div_le_div_iff₀ (by norm_num) hP48_pos]
      exact hleR
    have h2 : (sqrtMulCoeff tk : ℝ) / (P48N : ℝ) * (sqrtFn tk (i + 1) : ℝ) ≤
        (((sqrtMulCoeff tk * sqrtFn tk (i + 1) + (P48N - 1)) >>> 48 : ℕ) : ℝ) := by
      rw [Nat.shiftRight_eq_div_pow, show 2 ^ 48 = P48N from (Nat.one_shiftLeft 48).symm,
        div_mul_eq_mul_div, div_le_iff₀ hP48_pos]
      have hdm := Nat.div_add_mod (sqrtMulCoeff tk * sqrtFn tk (i + 1) + (P48N - 1)) P48N
      have hlt := Nat.mod_lt (sqrtMulCoeff tk * sqrtFn tk (i + 1) + (P48N - 1)) (by decide : 0 < P48N)
      have hle : sqrtMulCoeff tk * sqrtFn tk (i + 1) ≤
          (sqrtMulCoeff tk * sqrtFn tk (i + 1) + (P48N - 1)) / P48N * P48N := by
        rw [Nat.mul_comm] at hdm; omega
      have h := Nat.cast_le (α := ℝ).mpr hle
      simpa only [Nat.cast_mul] using h
    have h3 : 420 * ((tierR tk : ℕ) : ℝ) * Real.sqrt (nodeFn tk (i + 1) : ℝ) / 1000000 ≤
        (420 * ((tierR tk : ℕ) : ℝ)) / 1000000 * (sqrtFn tk (i + 1) : ℝ) := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    exact h3.trans ((mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans h2)
def computeLog14HiW (tk : ℕ) : ℕ :=
  force (repeatBitsBin 20 128 (tierCC tk) 1) fun o =>
    5880 * ((tierJ0 tk + tierStride tk + 1) * o + tierStride tk * fast (tierD tk) 128 o)
private theorem computeLog14HiW_eq (tk : ℕ) (htk : tk < 4) :
    computeLog14HiW tk =
      packed 128 (tierCC tk) (fun i => 5880 * (tierJ0 tk + tierStride tk * (i + 1) + 1)) := by
  unfold computeLog14HiW
  have hcc20 : tierCC tk < 2 ^ 20 := by interval_cases tk <;> decide
  rw [force_eq, repeatBitsBin_eq 20 128 (tierCC tk) 1 (by decide) (by decide) hcc20]
  have hD : tierCC tk ≤ 2 ^ tierD tk := by interval_cases tk <;> decide
  rw [fast_ok (by decide) hD (fun _ => 1) (fun _ _ => Nat.one_lt_two_pow (by decide)), scale_pack, scale_pack, pack_add, scale_pack]
  refine pack_congr 128 (tierCC tk) fun i _ => by ring
structure TierWords (tk : ℕ) where
  u420RW : ℕ
  l420RW : ℕ
  netBudgetLoW : ℕ
  sqrtUnitHiW : ℕ
  centerLoW : ℕ
  centerHiW : ℕ
  nzLogLoW : ℕ
  nzLogHiW : ℕ
  log14HiW : ℕ
def buildTierWords (entries : List (ℕ × ℤ × ℕ)) (tk nodesW sqrtW : ℕ) : TierWords tk :=
  let cc := tierCC tk
  let R := (tierR tk : ℕ)
  force ((1 <<< (128 * cc)) - 1) fun mCC =>
  force (nodesW &&& mCC) fun loNodes =>
  force (nodesW >>> 128) fun hiNodes =>
  force (420 * R * hiNodes) fun uW =>
  force (420 * R * loNodes) fun lW =>
  force (pwAffineTree 11 (tierNetBudgetItems tk) loNodes) fun netW =>
  force (computeSqrtUnitHiW tk sqrtW) fun sqW =>
  force (computeXlogW tk nodesW) fun xlogW =>
  force (pwAffineTree 11 (tierCenterItemsFrom entries tk false) xlogW &&& mCC) fun cLoW =>
  force (pwAffineTree 11 (tierCenterItemsFrom entries tk true) xlogW >>> 128) fun cHiW =>
  force (computeNzLogFullFrom entries tk) fun nzF =>
  force (nzF &&& mCC) fun nzLoW =>
  force (nzF >>> 128) fun nzHiW =>
  force (computeLog14HiW tk) fun l14W =>
    ⟨uW, lW, netW, sqW, cLoW, cHiW, nzLoW, nzHiW, l14W⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNetIt0 : CacheVal (tierNetBudgetItems 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNetIt1 : CacheVal (tierNetBudgetItems 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNetIt2 : CacheVal (tierNetBudgetItems 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNetIt3 : CacheVal (tierNetBudgetItems 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cCLoIt0 : CacheVal (tierCenterItemsFrom cRoughEntries.val 0 false) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cCHiIt0 : CacheVal (tierCenterItemsFrom cRoughEntries.val 0 true)  := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cCLoIt1 : CacheVal (tierCenterItemsFrom cRoughEntries.val 1 false) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cCHiIt1 : CacheVal (tierCenterItemsFrom cRoughEntries.val 1 true)  := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cCLoIt2 : CacheVal (tierCenterItemsFrom cRoughEntries.val 2 false) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cCHiIt2 : CacheVal (tierCenterItemsFrom cRoughEntries.val 2 true)  := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cCLoIt3 : CacheVal (tierCenterItemsFrom cRoughEntries.val 3 false) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cCHiIt3 : CacheVal (tierCenterItemsFrom cRoughEntries.val 3 true)  := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cU524k : Cache (force cNodes524k.val fun nw => 420 * (tierR 0 : ℕ) * (nw >>> 128)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cL524k : Cache (420 * (tierR 0 : ℕ) * (cNodes524k.val &&& ((1 <<< (128 * tierCC 0)) - 1))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNet524k : Cache (pwAffineTree 11 cNetIt0.val (cNodes524k.val &&& ((1 <<< (128 * tierCC 0)) - 1))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSq524k : Cache (computeSqrtUnitHiW 0 cSqrt524k.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cXlog524k : Cache (computeXlogW 0 cNodes524k.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cCLo524k : Cache (force cXlog524k.val fun xw => pwAffineTree 11 cCLoIt0.val xw &&& ((1 <<< (128 * tierCC 0)) - 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cCHi524k : Cache (force cXlog524k.val fun xw => pwAffineTree 11 cCHiIt0.val xw >>> 128) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNz524k : Cache (computeNzLogFullFrom cRoughEntries.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNzLo524k : Cache (cNz524k.val &&& ((1 <<< (128 * tierCC 0)) - 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNzHi524k : Cache (force cNz524k.val fun nz => nz >>> 128) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cL14_524k : Cache (computeLog14HiW 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTW524k : CacheVal (buildTierWords cRoughEntries.val 0 cNodes524k.val cSqrt524k.val) :=
  ⟨⟨cU524k.val, cL524k.val, cNet524k.val, cSq524k.val, cCLo524k.val, cCHi524k.val, cNzLo524k.val, cNzHi524k.val, cL14_524k.val⟩, by
    rw [cU524k.eq, cL524k.eq, cNet524k.eq, cSq524k.eq, cCLo524k.eq, cCHi524k.eq, cNzLo524k.eq, cNzHi524k.eq, cL14_524k.eq,
      cXlog524k.eq, cNz524k.eq, cNetIt0.eq, cCLoIt0.eq, cCHiIt0.eq]
    unfold buildTierWords; simp only [force_eq]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cU262k : Cache (force cNodes262k.val fun nw => 420 * (tierR 1 : ℕ) * (nw >>> 128)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cL262k : Cache (420 * (tierR 1 : ℕ) * (cNodes262k.val &&& ((1 <<< (128 * tierCC 1)) - 1))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNet262k : Cache (pwAffineTree 11 cNetIt1.val (cNodes262k.val &&& ((1 <<< (128 * tierCC 1)) - 1))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSq262k : Cache (computeSqrtUnitHiW 1 cSqrt262k.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cXlog262k : Cache (computeXlogW 1 cNodes262k.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cCLo262k : Cache (force cXlog262k.val fun xw => pwAffineTree 11 cCLoIt1.val xw &&& ((1 <<< (128 * tierCC 1)) - 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cCHi262k : Cache (force cXlog262k.val fun xw => pwAffineTree 11 cCHiIt1.val xw >>> 128) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNz262k : Cache (computeNzLogFullFrom cRoughEntries.val 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNzLo262k : Cache (cNz262k.val &&& ((1 <<< (128 * tierCC 1)) - 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNzHi262k : Cache (force cNz262k.val fun nz => nz >>> 128) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cL14_262k : Cache (computeLog14HiW 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTW262k : CacheVal (buildTierWords cRoughEntries.val 1 cNodes262k.val cSqrt262k.val) :=
  ⟨⟨cU262k.val, cL262k.val, cNet262k.val, cSq262k.val, cCLo262k.val, cCHi262k.val, cNzLo262k.val, cNzHi262k.val, cL14_262k.val⟩, by
    rw [cU262k.eq, cL262k.eq, cNet262k.eq, cSq262k.eq, cCLo262k.eq, cCHi262k.eq, cNzLo262k.eq, cNzHi262k.eq, cL14_262k.eq,
      cXlog262k.eq, cNz262k.eq, cNetIt1.eq, cCLoIt1.eq, cCHiIt1.eq]
    unfold buildTierWords; simp only [force_eq]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cU131k : Cache (force cNodes131k.val fun nw => 420 * (tierR 2 : ℕ) * (nw >>> 128)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cL131k : Cache (420 * (tierR 2 : ℕ) * (cNodes131k.val &&& ((1 <<< (128 * tierCC 2)) - 1))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNet131k : Cache (pwAffineTree 11 cNetIt2.val (cNodes131k.val &&& ((1 <<< (128 * tierCC 2)) - 1))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSq131k : Cache (computeSqrtUnitHiW 2 cSqrt131k.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cXlog131k : Cache (computeXlogW 2 cNodes131k.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cCLo131k : Cache (force cXlog131k.val fun xw => pwAffineTree 11 cCLoIt2.val xw &&& ((1 <<< (128 * tierCC 2)) - 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cCHi131k : Cache (force cXlog131k.val fun xw => pwAffineTree 11 cCHiIt2.val xw >>> 128) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNz131k : Cache (computeNzLogFullFrom cRoughEntries.val 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNzLo131k : Cache (cNz131k.val &&& ((1 <<< (128 * tierCC 2)) - 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNzHi131k : Cache (force cNz131k.val fun nz => nz >>> 128) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cL14_131k : Cache (computeLog14HiW 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTW131k : CacheVal (buildTierWords cRoughEntries.val 2 cNodes131k.val cSqrt131k.val) :=
  ⟨⟨cU131k.val, cL131k.val, cNet131k.val, cSq131k.val, cCLo131k.val, cCHi131k.val, cNzLo131k.val, cNzHi131k.val, cL14_131k.val⟩, by
    rw [cU131k.eq, cL131k.eq, cNet131k.eq, cSq131k.eq, cCLo131k.eq, cCHi131k.eq, cNzLo131k.eq, cNzHi131k.eq, cL14_131k.eq,
      cXlog131k.eq, cNz131k.eq, cNetIt2.eq, cCLoIt2.eq, cCHiIt2.eq]
    unfold buildTierWords; simp only [force_eq]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cU65k : Cache (force cNodes65k.val fun nw => 420 * (tierR 3 : ℕ) * (nw >>> 128)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cL65k : Cache (420 * (tierR 3 : ℕ) * (cNodes65k.val &&& ((1 <<< (128 * tierCC 3)) - 1))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNet65k : Cache (pwAffineTree 11 cNetIt3.val (cNodes65k.val &&& ((1 <<< (128 * tierCC 3)) - 1))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSq65k : Cache (computeSqrtUnitHiW 3 cSqrt65k.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cXlog65k : Cache (computeXlogW 3 cNodes65k.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cCLo65k : Cache (force cXlog65k.val fun xw => pwAffineTree 11 cCLoIt3.val xw &&& ((1 <<< (128 * tierCC 3)) - 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cCHi65k : Cache (force cXlog65k.val fun xw => pwAffineTree 11 cCHiIt3.val xw >>> 128) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNz65k : Cache (computeNzLogFullFrom cRoughEntries.val 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNzLo65k : Cache (cNz65k.val &&& ((1 <<< (128 * tierCC 3)) - 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNzHi65k : Cache (force cNz65k.val fun nz => nz >>> 128) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cL14_65k : Cache (computeLog14HiW 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTW65k : CacheVal (buildTierWords cRoughEntries.val 3 cNodes65k.val cSqrt65k.val) :=
  ⟨⟨cU65k.val, cL65k.val, cNet65k.val, cSq65k.val, cCLo65k.val, cCHi65k.val, cNzLo65k.val, cNzHi65k.val, cL14_65k.val⟩, by
    rw [cU65k.eq, cL65k.eq, cNet65k.eq, cSq65k.eq, cCLo65k.eq, cCHi65k.eq, cNzLo65k.eq, cNzHi65k.eq, cL14_65k.eq,
      cXlog65k.eq, cNz65k.eq, cNetIt3.eq, cCLoIt3.eq, cCHiIt3.eq]
    unfold buildTierWords; simp only [force_eq]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cWbs524k : CacheVal (sliceBands 128 cSqrt524k.val 0 (tierLens 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cWbs262k : CacheVal (sliceBands 128 cSqrt262k.val 0 (tierLens 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cWbs131k : CacheVal (sliceBands 128 cSqrt131k.val 0 (tierLens 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cWbs65k : CacheVal (sliceBands 128 cSqrt65k.val 0 (tierLens 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def mkRefTier (tk : ℕ) (htk : tk < 4)
    (tw : TierWords tk)
    (htw : tw = buildTierWords cRoughEntries.val tk (nodesValOf tk) (sqrtValOf tk)) :
    RefTier := by
  let xFn : ℕ → ℕ := fun i => nodeFn tk i * (tierJ0 tk + tierStride tk * i - (tierR tk : ℕ))
  have hfitN : Fits 128 (tierNC tk) (nodeFn tk) := fun i hi =>
    (nodeFn_le_cap htk (by unfold tierNC at hi; omega)).trans_lt (by decide)
  have hloN : nodesValOf tk &&& ((1 <<< (128 * tierCC tk)) - 1) = packed 128 (tierCC tk) (nodeFn tk) := by
    rw [nodesW_eq tk htk]
    simpa only [Nat.mul_zero, Nat.shiftRight_zero, Nat.zero_add] using
      packed_slice_range (w := 128) (N := tierNC tk) (off := 0) (len := tierCC tk) (by decide) (by unfold tierNC; omega) (nodeFn tk) hfitN
  have hhiN : nodesValOf tk >>> 128 = packed 128 (tierCC tk) (fun i => nodeFn tk (i + 1)) := by
    rw [nodesW_eq tk htk]
    exact Cyclo43.MomentLaw.shr_one 128 (tierCC tk) (nodeFn tk) hfitN
  have hcapC_lt : centerCapOf tk < 2 ^ 128 := by interval_cases tk <;> decide
  have hfitCLo : Fits 128 (tierNC tk) (pwEvalFn xFn (tierCenterItems tk false)) := fun i hi =>
    (tierCenter_eval_cap tk htk false i hi).trans_lt hcapC_lt
  have hfitCHi : Fits 128 (tierNC tk) (pwEvalFn xFn (tierCenterItems tk true)) := fun i hi =>
    (tierCenter_eval_cap tk htk true i hi).trans_lt hcapC_lt
  have hnz_le_all : ∀ i < tierNC tk,
      420 * (tierJ0 tk + tierStride tk * i + 1) * (Low43.Long.nonzeroDivs Bval (nodeFn tk i)).card ≤
        420 * (tierJ0 tk + tierStride tk * tierCC tk + 1) * 1547 := fun i hi => by
    have hcard : (Low43.Long.nonzeroDivs Bval (nodeFn tk i)).card ≤ 1547 := by
      rw [nonzeroDivs_card_eq_filter htk (by unfold tierNC at hi; omega)]
      have hlen : roughEntries.length = 1547 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp roughEntries_ok).1
      exact (List.length_filter_le _ _).trans_eq hlen
    have h1 : tierJ0 tk + tierStride tk * i + 1 ≤ tierJ0 tk + tierStride tk * tierCC tk + 1 := by
      have := Nat.mul_le_mul_left (tierStride tk) (show i ≤ tierCC tk by unfold tierNC at hi; omega); omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 420 h1) hcard
  have hfitNz : Fits 128 (tierNC tk) (fun i =>
      420 * (tierJ0 tk + tierStride tk * i + 1) * (Low43.Long.nonzeroDivs Bval (nodeFn tk i)).card) := fun i hi => by
    have h2 : 420 * (tierJ0 tk + tierStride tk * tierCC tk + 1) * 1547 < 2 ^ 128 := by interval_cases tk <;> decide
    exact (hnz_le_all i hi).trans_lt h2
  have htw' : tw = ⟨420 * (tierR tk : ℕ) * packed 128 (tierCC tk) (fun i => nodeFn tk (i + 1)),
      420 * (tierR tk : ℕ) * packed 128 (tierCC tk) (nodeFn tk),
      packed 128 (tierCC tk) (pwEvalFn (nodeFn tk) (tierNetBudgetItems tk)),
      packed 128 (tierCC tk) (fun i => (sqrtMulCoeff tk * sqrtFn tk (i + 1) + ((1 <<< 48) - 1)) >>> 48),
      packed 128 (tierCC tk) (pwEvalFn xFn (tierCenterItems tk false)),
      packed 128 (tierCC tk) (fun i => pwEvalFn xFn (tierCenterItems tk true) (i + 1)),
      packed 128 (tierCC tk) (fun i => 420 * (tierJ0 tk + tierStride tk * i + 1) * (Low43.Long.nonzeroDivs Bval (nodeFn tk i)).card),
      packed 128 (tierCC tk) (fun i => 420 * (tierJ0 tk + tierStride tk * (i + 1) + 1) * (Low43.Long.nonzeroDivs Bval (nodeFn tk (i + 1))).card),
      packed 128 (tierCC tk) (fun i => 5880 * (tierJ0 tk + tierStride tk * (i + 1) + 1))⟩ := by
    rw [htw, cRoughEntries.eq]; unfold buildTierWords; dsimp only
    simp only [force_eq]
    change _ = _
    rw [hloN, hhiN, netBudget_pw_eq tk htk, computeSqrtUnitHiW_eq tk htk, computeXlogW_eq tk htk]
    change _ = _
    have hcl_eq : tierCenterItemsFrom roughEntries tk false = tierCenterItems tk false := rfl
    have hch_eq : tierCenterItemsFrom roughEntries tk true = tierCenterItems tk true := rfl
    have hnz_eq : computeNzLogFullFrom roughEntries tk = computeNzLogFull tk := rfl
    rw [hcl_eq, hch_eq, hnz_eq,
      tierCenter_pw_eq tk htk false, tierCenter_pw_eq tk htk true, computeNzLogFull_eq tk htk,
      computeLog14HiW_eq tk htk]
    have hcL : packed 128 (tierNC tk) (pwEvalFn xFn (tierCenterItems tk false)) &&& ((1 <<< (128 * tierCC tk)) - 1) =
        packed 128 (tierCC tk) (pwEvalFn xFn (tierCenterItems tk false)) := by
      simpa only [Nat.mul_zero, Nat.shiftRight_zero, Nat.zero_add] using
        packed_slice_range (w := 128) (N := tierNC tk) (off := 0) (len := tierCC tk) (by decide) (by unfold tierNC; omega) _ hfitCLo
    have hcH : packed 128 (tierNC tk) (pwEvalFn xFn (tierCenterItems tk true)) >>> 128 =
        packed 128 (tierCC tk) (fun i => pwEvalFn xFn (tierCenterItems tk true) (i + 1)) :=
      Cyclo43.MomentLaw.shr_one 128 (tierCC tk) _ hfitCHi
    have hnzL : packed 128 (tierNC tk) (fun i => 420 * (tierJ0 tk + tierStride tk * i + 1) * (Low43.Long.nonzeroDivs Bval (nodeFn tk i)).card) &&&
        ((1 <<< (128 * tierCC tk)) - 1) =
        packed 128 (tierCC tk) (fun i => 420 * (tierJ0 tk + tierStride tk * i + 1) * (Low43.Long.nonzeroDivs Bval (nodeFn tk i)).card) := by
      simpa only [Nat.mul_zero, Nat.shiftRight_zero, Nat.zero_add] using
        packed_slice_range (w := 128) (N := tierNC tk) (off := 0) (len := tierCC tk) (by decide) (by unfold tierNC; omega) _ hfitNz
    have hnzH : packed 128 (tierNC tk) (fun i => 420 * (tierJ0 tk + tierStride tk * i + 1) * (Low43.Long.nonzeroDivs Bval (nodeFn tk i)).card) >>> 128 =
        packed 128 (tierCC tk) (fun i => 420 * (tierJ0 tk + tierStride tk * (i + 1) + 1) * (Low43.Long.nonzeroDivs Bval (nodeFn tk (i + 1))).card) :=
      Cyclo43.MomentLaw.shr_one 128 (tierCC tk) _ hfitNz
    rw [hcL, hcH, hnzL, hnzH]
  refine
    { R := tierR tk
      B := Bval
      hB_pos := by decide
      bin := logBin (tierR tk)
      hbin := logBin_good (tierR tk) Bval
      stride := tierStride tk
      J0 := tierJ0 tk
      hJ0 := by interval_cases tk <;> decide
      cellCount := tierCC tk
      nodeW := 128
      hnodeW := by decide
      node := nodeFn tk
      node_ge2 := fun i hi => by have := nodeFn_ge_900B htk hi; omega
      node_power := fun i hi => by
        have hcap := nodeFn_le_cap htk hi
        have hsq : 11200500000000 ^ 2 ≤ Bval ^ 3 := by decide
        exact (Nat.pow_le_pow_left hcap 2).trans hsq
      node_prod := fun i hi => by
        have hcap := nodeFn_le_cap htk hi
        have hlt : 11200500000000 < (Bval + 1) * (Bval + 1) := by decide
        omega
      node_cap := fun i hi => by
        have hcap := nodeFn_le_cap htk hi
        have hlt : 11200500000000 < 47 ^ (Low43.LogShort.terms + 1) := by decide
        omega
      node_log_lo := fun i hi => nodeFn_log_lo htk hi
      node_log_hi := fun i hi => nodeFn_log_hi htk hi
      u420RW := tw.u420RW
      l420RW := tw.l420RW
      netBudgetLoW := tw.netBudgetLoW
      sqrtUnitHiW := tw.sqrtUnitHiW
      centerLoW := tw.centerLoW
      centerHiW := tw.centerHiW
      nzLogLoW := tw.nzLogLoW
      nzLogHiW := tw.nzLogHiW
      log14HiW := tw.log14HiW
      netBudgetLo := pwEvalFn (nodeFn tk) (tierNetBudgetItems tk)
      sqrtUnitHi := fun i => (sqrtMulCoeff tk * sqrtFn tk (i + 1) + ((1 <<< 48) - 1)) >>> 48
      centerLo := pwEvalFn xFn (tierCenterItems tk false)
      centerHi := fun i => pwEvalFn xFn (tierCenterItems tk true) (i + 1)
      nzLogLo := fun i => 420 * (tierJ0 tk + tierStride tk * i + 1) * (Low43.Long.nonzeroDivs Bval (nodeFn tk i)).card
      nzLogHi := fun i => 420 * (tierJ0 tk + tierStride tk * (i + 1) + 1) * (Low43.Long.nonzeroDivs Bval (nodeFn tk (i + 1))).card
      log14Hi := fun i => 5880 * (tierJ0 tk + tierStride tk * (i + 1) + 1)
      u420RW_eq := by rw [htw']; exact scale_pack ..
      l420RW_eq := by rw [htw']; exact scale_pack ..
      netBudgetLoW_eq := by rw [htw']
      sqrtUnitHiW_eq := by rw [htw']
      centerLoW_eq := by rw [htw']
      centerHiW_eq := by rw [htw']
      nzLogLoW_eq := by rw [htw']
      nzLogHiW_eq := by rw [htw']
      log14HiW_eq := by rw [htw']
      u420RCap := 420 * (tierR tk : ℕ) * 11200500000000
      l420RCap := 420 * (tierR tk : ℕ) * 11200500000000
      netBudgetCap := netBudgetCapOf tk
      sqrtUnitCap := sqrtUnitCapOf tk
      centerCap := centerCapOf tk
      nzLogCap := 420 * (tierJ0 tk + tierStride tk * tierCC tk + 1) * 1547
      log14Cap := 5880 * (tierJ0 tk + tierStride tk * tierCC tk + 1)
      u420R_le := fun i hi => Nat.mul_le_mul_left _ (nodeFn_le_cap htk (by omega))
      l420R_le := fun i hi => Nat.mul_le_mul_left _ (nodeFn_le_cap htk (by omega))
      netBudget_le := fun i hi => (netBudget_eval_spec htk hi).1
      sqrtUnit_le := fun i hi => (sqrtUnitHi_spec_aux htk hi).1
      centerLo_le := fun i hi => tierCenter_eval_cap tk htk false i (by unfold tierNC; omega)
      centerHi_le := fun i hi => tierCenter_eval_cap tk htk true (i + 1) (by unfold tierNC; omega)
      nzLogLo_le := fun i hi => hnz_le_all i (by unfold tierNC; omega)
      nzLogHi_le := fun i hi => hnz_le_all (i + 1) (by unfold tierNC; omega)
      log14_le := fun i hi => by
        have := Nat.mul_le_mul_left (tierStride tk) (show i + 1 ≤ tierCC tk by omega)
        exact Nat.mul_le_mul_left 5880 (by omega)
      netBudgetLo_spec := fun i hi => (netBudget_eval_spec htk hi).2
      sqrtUnitHi_spec := fun i hi => (sqrtUnitHi_spec_aux htk hi).2
      centerLo_spec := fun i hi => by
        obtain ⟨hsort, hpos, _, _, _, _⟩ := checkCenterItems_unpack htk
        have hsc := scanCenter_spec tk (tierNC tk) false roughEntries 0 (0, 0, 0, 0) [] xFn (Nat.zero_le _)
          hsort hpos (fun _ h => h) (fun _ h => by cases h) (by simp [acValid, exactA, exactC]) i (by unfold tierNC; omega)
        obtain ⟨st_i, hp1, hp2, hval, hev⟩ := hsc
        simp only [Nat.zero_add, List.nil_append] at hval hev
        change ((pwEvalFn xFn (tierCenterItems tk false) i : ℕ) : ℝ) ≤ _
        rw [tierCenterItems, tierCenterItemsFrom, hev]
        exact centerLo_item_sound htk (by omega) hp1 hp2 hval
      centerHi_spec := fun i hi => by
        obtain ⟨hsort, hpos, _, _, _, _⟩ := checkCenterItems_unpack htk
        have hsc := scanCenter_spec tk (tierNC tk) true roughEntries 0 (0, 0, 0, 0) [] xFn (Nat.zero_le _)
          hsort hpos (fun _ h => h) (fun _ h => by cases h) (by simp [acValid, exactA, exactC]) (i + 1) (by unfold tierNC; omega)
        obtain ⟨st_i, hp1, hp2, hval, hev⟩ := hsc
        simp only [Nat.zero_add, List.nil_append] at hval hev
        change _ ≤ ((pwEvalFn xFn (tierCenterItems tk true) (i + 1) : ℕ) : ℝ)
        rw [tierCenterItems, tierCenterItemsFrom, hev]
        exact centerHi_item_sound htk (by omega) hp1 hp2 hval
      nzLogLo_spec := fun i hi => by
        have hR_pos : (0 : ℝ) < ((tierR tk : ℕ) : ℝ) := Nat.cast_pos.mpr (tierR tk).2
        have hlog := nodeFn_log_hi htk (by omega : i ≤ tierCC tk)
        have h1 : ((tierR tk : ℕ) : ℝ) * Real.log (nodeFn tk i : ℝ) ≤ ((tierJ0 tk + tierStride tk * i + 1 : ℕ) : ℝ) := by
          have hlt := (lt_div_iff₀ hR_pos).mp hlog
          rw [Nat.cast_add, Nat.cast_one]; linarith only [hlt]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 420 * ((Low43.Long.nonzeroDivs Bval (nodeFn tk i)).card : ℝ))
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; linarith only [h2]
      nzLogHi_spec := fun i hi => by
        have hR_pos : (0 : ℝ) < ((tierR tk : ℕ) : ℝ) := Nat.cast_pos.mpr (tierR tk).2
        have hlog := nodeFn_log_hi htk (by omega : i + 1 ≤ tierCC tk)
        have h1 : ((tierR tk : ℕ) : ℝ) * Real.log (nodeFn tk (i + 1) : ℝ) ≤ ((tierJ0 tk + tierStride tk * (i + 1) + 1 : ℕ) : ℝ) := by
          have hlt := (lt_div_iff₀ hR_pos).mp hlog
          rw [Nat.cast_add, Nat.cast_one]; linarith only [hlt]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 420 * ((Low43.Long.nonzeroDivs Bval (nodeFn tk (i + 1))).card : ℝ))
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; linarith only [h2]
      log14Hi_spec := fun i hi => by
        have hR_pos : (0 : ℝ) < ((tierR tk : ℕ) : ℝ) := Nat.cast_pos.mpr (tierR tk).2
        have hlog := nodeFn_log_hi htk (by omega : i + 1 ≤ tierCC tk)
        have h1 : ((tierR tk : ℕ) : ℝ) * Real.log (nodeFn tk (i + 1) : ℝ) ≤ ((tierJ0 tk + tierStride tk * (i + 1) + 1 : ℕ) : ℝ) := by
          have hlt := (lt_div_iff₀ hR_pos).mp hlog
          rw [Nat.cast_add, Nat.cast_one]; linarith only [hlt]
        have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 5880)
        rw [Nat.cast_mul, Nat.cast_ofNat]; linarith only [h2] }
noncomputable def tier524k : RefTier := mkRefTier 0 (by decide) cTW524k.val cTW524k.eq
noncomputable def tier262k : RefTier := mkRefTier 1 (by decide) cTW262k.val cTW262k.eq
noncomputable def tier131k : RefTier := mkRefTier 2 (by decide) cTW131k.val cTW131k.eq
noncomputable def tier65k  : RefTier := mkRefTier 3 (by decide) cTW65k.val  cTW65k.eq
noncomputable def mkCachedBW (tk : ℕ) (htk : tk < 4) (T : RefTier)
    (hnodeW : T.nodeW = 128) (hnc : T.nodeCount = tierNC tk)
    (wbs : List ℕ)
    (hwbs : wbs = sliceBands 128 (sqrtValOf tk) 0 (tierLens tk)) : BandWeights T := by
  have hsum : (tierLens tk).sum = T.nodeCount := by
    rw [hnc]; interval_cases tk <;> decide
  let hbase := mkBandWeights (T := T) (tierLens tk) (sqrtValOf tk) (sqrtFn tk) 3350000 hsum
    (by rw [hnodeW, hnc]; exact sqrtW_eq tk htk)
    (by rw [hnodeW]; decide)
    (fun i hi => sqrtFn_le_cap htk (by rw [hnc] at hi; unfold tierNC at hi; omega))
  exact
    { lens := tierLens tk
      wbs := wbs
      W := sqrtFn tk
      maxW := 3350000
      hlen_sum := hbase.hlen_sum
      hwbs_len := by rw [hwbs, ← hnodeW]; exact hbase.hwbs_len
      hwbs_eq := fun b hb => by rw [hwbs, ← hnodeW]; exact hbase.hwbs_eq b hb
      hW_le := hbase.hW_le }
noncomputable def bw524k : BandWeights tier524k := mkCachedBW 0 (by decide) tier524k rfl rfl cWbs524k.val cWbs524k.eq
noncomputable def bw262k : BandWeights tier262k := mkCachedBW 1 (by decide) tier262k rfl rfl cWbs262k.val cWbs262k.eq
noncomputable def bw131k : BandWeights tier131k := mkCachedBW 2 (by decide) tier131k rfl rfl cWbs131k.val cWbs131k.eq
noncomputable def bw65k  : BandWeights tier65k  := mkCachedBW 3 (by decide) tier65k  rfl rfl cWbs65k.val  cWbs65k.eq
end Task4791Tiers
