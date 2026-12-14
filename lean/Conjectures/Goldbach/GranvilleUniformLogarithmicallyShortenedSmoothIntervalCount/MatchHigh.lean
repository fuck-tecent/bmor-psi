import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.MatchDefs
import Conjectures.Goldbach.GranvilleUniformReciprocalPhaseWindowBound

/-! Uniform estimates for the nonzero frequencies in the reciprocal strip. -/

open Finset
open scoped Classical
noncomputable section

namespace Slim

private def twistTerm (N θ T : ℝ) (h : ℕ) (u v : Bool) (m : ℕ) : ℂ :=
  matchBit (matchFlag N θ) u m * matchBit (matchFlag N θ) v (m+h) *
    Complex.exp (((T * Real.log (((m+h : ℕ) : ℝ) / (m:ℝ)) : ℝ) : ℂ) * Complex.I)

private def shiftControl (A ζ θ C Z : ℝ) (H : ℕ) : Prop :=
  ∀ h : ℕ, 0 < h → h ≤ H → ∀ (N T : ℝ) (m : ℕ), Z ≤ N → N ≤ (m:ℝ) →
    (m:ℝ) ≤ N * matchL A N → N ^ (11/10:ℝ) ≤ |T| → |T| ≤ N^3 →
    ∀ u v : Bool, ‖∑ n ∈ Icc 1 m, twistTerm N θ T h u v n‖ ≤
      C * (m:ℝ) / (matchL A N)^ζ

private theorem matchBit_value (N θ : ℝ) (b : Bool) (n : ℕ) :
    matchBit (matchFlag N θ) b n =
      if b then if n ∈ Nat.smoothNumbers (⌊N ^ θ⌋₊ + 1) then 1 else 0 else 1 := by
  cases b <;> simp [matchBit, matchFlag]

private theorem select_control (A ζ θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) (H : ℕ)
    (hH : 5 ≤ H) (ht : MatchTwist A ζ) :
    ∃ C Z : ℝ, 0 < C ∧ 2 ≤ Z ∧ shiftControl A ζ θ C Z H := by
  let S := Icc 1 H
  have h0 : (univ : Finset ↥S).Nonempty := ⟨⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩, mem_univ _⟩
  have h : ∀ k : ↥S, 0 < k.val := fun k => (mem_Icc.mp k.property).1
  choose C Z hs using (fun k : ↥S => ht θ k.val hθ hθ' (h k))
  obtain ⟨r, _, hr⟩ := exists_max_image univ C h0
  obtain ⟨s, _, hz⟩ := exists_max_image univ Z h0
  refine ⟨C r, Z s, (hs r).1, (hs s).2.1, ?_⟩
  intro k hk hkH N T m hN hm hm' hT hT' u v
  let t : ↥S := ⟨k, mem_Icc.mpr ⟨hk, hkH⟩⟩
  have hN0 := ((hs s).2.1.trans hN)
  have hl : 0 ≤ matchL A N := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hh := (hs t).2.2 N m T u v ((hz t (mem_univ t)).trans hN) hm hm' hT hT'
  simp only [Nat.floor_natCast] at hh
  unfold twistTerm
  simp_rw [matchBit_value]
  exact le_trans hh (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hr t (mem_univ t)) (by positivity)) (Real.rpow_nonneg hl _))

private theorem translated_sum (a t i : ℕ) (ha : 1 ≤ a) (hat : a ≤ t) (f : ℕ → ℂ) :
    ∑ n ∈ Icc a t, f (n+i) =
    (∑ n ∈ Icc 1 (t+i), f n) - (∑ n ∈ Icc 1 (a+i-1), f n) := by
  rw [← sum_sdiff_eq_sub (Icc_subset_Icc le_rfl (by omega : a+i-1 ≤ t+i))]
  refine sum_bij (fun n _ => n+i) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_Icc, mem_sdiff] at hn ⊢
    omega
  · intro x _ y _ hxy
    omega
  · intro n hn
    simp only [mem_sdiff, mem_Icc] at hn
    exact ⟨n-i, mem_Icc.mpr (by omega), by omega⟩
  · intro _ _
    rfl

private theorem translated_range {A ζ θ C Z N T Y : ℝ} {H i j a t : ℕ}
    (hC : 0 < C) (hz : 2 ≤ Z) (h : shiftControl A ζ θ C Z H) (hN : Z ≤ N)
    (hT : N ^ (11/10:ℝ) ≤ |T|) (hT' : |T| ≤ N^3)
    (hY : N+1 ≤ Y) (hHy : (H:ℝ) ≤ Y) (hYL : 2*Y+H+1 ≤ N * matchL A N)
    (hij : i < j) (hjH : j ≤ H) (hYa : Y ≤ (a:ℝ)) (hat : a ≤ t)
    (htY : (t:ℝ) ≤ 2*Y) (u v : Bool) :
    ‖∑ n ∈ Icc a t, twistTerm N θ T (j-i) u v (n+i)‖ ≤
      6 * C * Y / (matchL A N)^ζ := by
  have hm : N ≤ ((a+i-1:ℕ):ℝ) := by
    have h1 : 1 ≤ a := by exact_mod_cast (show (1:ℝ) ≤ (a:ℝ) by linarith)
    rw [Nat.cast_sub (by omega : 1 ≤ a+i)]
    push_cast
    linarith only [hY, hYa, Nat.cast_nonneg (α:=ℝ) i]
  have hi : (i:ℝ) ≤ H := by exact_mod_cast hij.le.trans hjH
  have ht : (↑(t+i:ℕ):ℝ) ≤ 2*Y+H := by push_cast; linarith
  have ht' : ((a+i-1:ℕ):ℝ) ≤ ((t+i:ℕ):ℝ) := by exact_mod_cast (show a+i-1 ≤ t+i by omega)
  have hl : 0 ≤ matchL A N := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have Hctl (m : ℕ) (h1 : N ≤ (m:ℝ)) (h2 : (m:ℝ) ≤ 2*Y+H) :
      ‖∑ n ∈ Icc 1 m, twistTerm N θ T (j-i) u v n‖ ≤
        C * (3*Y) / (matchL A N)^ζ := by
    refine (h (j-i) (by omega) (by omega) N T m hN h1 (by linarith) hT hT' u v).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) hC.le) (Real.rpow_nonneg hl _)
  have ha : 1 ≤ a := by exact_mod_cast (show (1:ℝ) ≤ (a:ℝ) by linarith)
  rw [translated_sum a t i ha hat]
  exact (norm_sub_le _ _).trans ((add_le_add (Hctl _ (hm.trans ht') ht)
    (Hctl _ hm (ht'.trans ht))).trans_eq (by ring))

private theorem twist_freq_range {N c : ℝ} {H i j k : ℕ}
    (hN : 2 ≤ N) (hHN : (H:ℝ) ≤ N ^ (9/10:ℝ)) (hk : 1 ≤ k)
    (hk' : (k:ℝ) ≤ H/c^2) (hT : 2*Real.pi * (H:ℝ) / c^2 ≤ N)
    (hij : i < j) (hj : j ≤ H) :
    let T := 2*Real.pi * ((k:ℝ) * N^2) / ((j:ℝ) - i)
    N ^ (11/10:ℝ) ≤ |T| ∧ |T| ≤ N^3 := by
  intro T
  have hn : 0 < N := by linarith
  have hi : 1 ≤ (j:ℝ) - i := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1+i ≤ j by omega)
  have hi' : (j:ℝ) - i ≤ (H:ℝ) :=
    (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hj)
  have hi0 : 0 < (j:ℝ) - i := by linarith
  have hu : 2*Real.pi * (k:ℝ) ≤ N := by
    rw [mul_div_assoc] at hT
    exact (mul_le_mul_of_nonneg_left hk' (by positivity)).trans hT
  have hl : 1 ≤ 2*Real.pi * (k:ℝ) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three])
      (by exact_mod_cast hk)
  unfold T
  rw [abs_of_nonneg (by positivity), le_div_iff₀ hi0, div_le_iff₀ hi0,
    ← mul_assoc (2*Real.pi)]
  constructor
  · calc
      _ ≤ N ^ (11/10:ℝ) * N ^ (9/10:ℝ) :=
        mul_le_mul_of_nonneg_left (hi'.trans hHN) (by positivity)
      _ = N ^ 2 := by
        rw [← Real.rpow_add hn, show (11/10:ℝ) + 9/10 = ((2:ℕ):ℝ) by norm_num,
          Real.rpow_natCast]
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hl
  · calc
      _ ≤ N * N^2 := mul_le_mul_of_nonneg_right hu (sq_nonneg _)
      _ = N^3 := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hi

private theorem reciprocal_budget {Y Q K : ℝ} {H : ℕ} {S : Finset ℕ}
    (hY : 0 < Y) (hK : 0 ≤ K) (hc : (S.card:ℝ) ≤ 2*Y)
    (hq : |Q| * H ≤ Y^2 / 4) :
    (1 + 2 * Real.pi * |Q| * (H:ℝ) / Y^2) * K +
      2 * Real.pi * (S.card:ℝ) * |Q| * (H:ℝ)^2 / Y^3 ≤ 3 * K + 4 * H := by
  apply add_le_add
  · refine mul_le_mul_of_nonneg_right ?_ hK
    have h1 : 2 * Real.pi * |Q| * (H:ℝ) / Y^2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity), mul_assoc (2 * Real.pi)]
      calc
        _ ≤ 2 * 4 * (Y^2 / 4) := by gcongr; exact Real.pi_lt_four.le
        _ = _ := by ring
    linarith
  · rw [div_le_iff₀ (by positivity)]
    calc
      _ = 2 * Real.pi * (S.card:ℝ) * (|Q| * H) * H := by ring
      _ ≤ 2 * 4 * (2*Y) * (Y^2 / 4) * H := by gcongr; exact Real.pi_lt_four.le
      _ = _ := by ring

private theorem scaled_approx {A ζ θ C Z N Q Y : ℝ} {H i j : ℕ}
    (hC : 0 < C) (hz : 2 ≤ Z) (h : shiftControl A ζ θ C Z H) (hN : Z ≤ N)
    (hT : N ^ (11/10:ℝ) ≤ |2*Real.pi*Q / ((j:ℝ)-i)|)
    (hT' : |2*Real.pi*Q / ((j:ℝ)-i)| ≤ N^3)
    (hY : N+1 ≤ Y) (hHy : (H:ℝ) ≤ Y) (hYL : 2*Y+H+1 ≤ N * matchL A N)
    (hij : i < j) (hjH : j ≤ H) (hq : |Q| * H ≤ Y^2 / 4) (u v : Bool) :
    ‖∑ n ∈ matchI Y, matchBit (matchFlag N θ) u (n+i) *
      matchBit (matchFlag N θ) v (n+j) * matchE (Q / (n:ℝ))‖ ≤
      (18*C) * Y / (matchL A N)^ζ + 4 * H := by
  have hY1 : 1 ≤ Y := by linarith
  have hy : 0 < Y := by linarith
  have ha : 1 ≤ ⌈Y⌉₊ := by exact_mod_cast (hY1.trans (Nat.le_ceil _))
  have hab : ⌈Y⌉₊ ≤ ⌊2*Y⌋₊ := (Nat.le_floor_iff (by positivity)).mpr
    (by linarith [Nat.ceil_lt_add_one hy.le])
  have hcard : ((Icc ⌈Y⌉₊ ⌊2*Y⌋₊).card:ℝ) ≤ 2*Y := by
    rw [Nat.card_Icc]
    exact (Nat.cast_le.mpr (by omega : ⌊2*Y⌋₊ + 1 - ⌈Y⌉₊ ≤ ⌊2*Y⌋₊)).trans
      (Nat.floor_le (by positivity))
  let f (n : ℕ) := matchBit (matchFlag N θ) u (n+i) * matchBit (matchFlag N θ) v (n+j)
  have hbit (b : Bool) (m : ℕ) : ‖matchBit (matchFlag N θ) b m‖ ≤ 1 := by
    unfold matchBit
    split_ifs <;> simp
  have hf : ∀ n ∈ Icc ⌈Y⌉₊ ⌊2*Y⌋₊, ‖f n‖ ≤ 1 := by
    intro n _
    unfold f
    rw [norm_mul]
    exact (mul_le_mul (hbit _ _) (hbit _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  let K := 6 * C * Y / (matchL A N)^ζ
  have hl : 0 ≤ matchL A N := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hK : 0 ≤ K := by unfold K; positivity
  have hu := Conjectures.Goldbach.GranvilleUniformReciprocalPhaseWindowBound
    _ _ i j H Y Q K f hab hij hjH hy (Nat.le_ceil _) hK hf
  refine (hu ?_).trans ((reciprocal_budget hy hK hcard hq).trans_eq (by unfold K; ring))
  intro t ht
  obtain ⟨hlow, hupp⟩ := mem_Icc.mp ht
  have hupp' := (Nat.le_floor_iff (by positivity : 0 ≤ 2*Y)).mp hupp
  refine le_trans (le_of_eq (congrArg (fun x : ℂ => ‖x‖) (sum_congr rfl ?_)))
    (translated_range hC hz h hN hT hT' hY hHy hYL hij hjH (Nat.le_ceil _) hlow hupp' u v)
  intro n _
  dsimp only [f, twistTerm]
  rw [show n+i+(j-i) = n+j by omega,
    show 2 * Real.pi * (Q / ((j:ℝ)-i) * Real.log (((n+j:ℕ):ℝ) / ((n+i:ℕ):ℝ))) =
      2 * Real.pi * Q / ((j:ℝ)-i) * Real.log (((n+j:ℕ):ℝ) / ((n+i:ℕ):ℝ)) by ring]

/-- The same estimate covers both choices of each smoothness indicator. -/
theorem match_high (A ζ θ : ℝ) (_hA : 2 ≤ A) (_hζ : 0 < ζ) (hθ : 0 < θ) (hθ' : θ < 1)
    (H : ℕ) (hH : 5 ≤ H) (ht : MatchTwist A ζ) :
    ∃ C Z : ℝ, 0 < C ∧ 2 ≤ Z ∧ ∀ N c : ℝ, Z ≤ N → 0 < c → c ≤ 1 →
      2*matchY N c H+H+1 ≤ N * matchL A N → 2*Real.pi * (H:ℝ) / c^2 ≤ N →
      MatchModes (matchFlag N θ) N c H (C * matchY N c H / (matchL A N)^ζ + 4 * H) := by
  obtain ⟨C, Z, hC, hZ, h⟩ := select_control A ζ θ hθ hθ' H hH ht
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (show (0:ℝ) < 9/10 by norm_num)).eventually_ge_atTop (H:ℝ))
  refine ⟨18*C, max Z U, by positivity, hZ.trans (le_max_left _ _), ?_⟩
  intro N c hN hc hc' hw htw k i j hk hk' hij hjH u v
  obtain ⟨hz, hu⟩ := max_le_iff.mp hN
  have hn := hZ.trans hz
  have hn0 : 0 < N := by linarith
  have hh : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  have hY : 2 * (H:ℝ) * N ≤ matchY N c H := by
    rw [matchY, le_div_iff₀ hc]
    exact mul_le_of_le_one_right (by positivity) hc'
  have hYN : N+1 ≤ matchY N c H := by
    linarith only [hn, hY, mul_le_mul_of_nonneg_right hh hn0.le]
  have hYH : (H:ℝ) ≤ matchY N c H := by
    linarith only [hh, hY, mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg H)]
  obtain ⟨hT, hT'⟩ := twist_freq_range hn (hU N hu) hk hk' htw hij hjH
  have hq : |(k:ℝ) * N^2| * H ≤ (matchY N c H)^2 / 4 := by
    rw [abs_of_nonneg (by positivity), matchY]
    calc
      _ ≤ (H:ℝ) / c^2 * N^2 * H := by gcongr
      _ = _ := by ring
  exact scaled_approx hC hZ h hz hT hT' hYN hYH hw hij hjH hq u v

end Slim
