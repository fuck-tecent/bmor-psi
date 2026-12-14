import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.SmoothBudget
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.SmoothAbel
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.MeanDyadic

/-! Average of the two smooth envelopes over a dyadic shell. -/
noncomputable section
open Finset
namespace Dwork.Tau.Mean

theorem hard_of_packet {a : ℤ} {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 1000000)
    (hb : PacketBound a e) : DyadicHardRange a (1000 * e) (e / 2) := by
  apply band_of_shell he
  let m := ⌈1 / e⌉₊
  have hm : 1 ≤ e * m := by rw [mul_comm]; exact (div_le_iff₀ he).mp (Nat.le_ceil _)
  obtain ⟨C,hC,hl⟩ := sum_low_le he hb m
  obtain ⟨D,hD,hmain⟩ := err_le_osc e he
  let P := 6 * (m : ℝ) + 2 + 2 * D
  let R := (8 : ℝ)^((1+e)/e)
  have hp : 0 < P := by unfold P; positivity
  have hr : 0 < R := by unfold R; positivity
  refine ⟨R + P + 4*C, by positivity, ?_⟩
  intro X Q u U v V w W hX hQ hQ' hQX hbox hu
  let S := (Ioc (Q/2) Q).filter (fun q => a.natAbs.Coprime q)
  have hsub : S ⊆ Ioc (Q / 2) Q := filter_subset _ _
  have hcard : (S.card : ℝ) ≤ Q := by
    exact_mod_cast ((card_le_card hsub).trans (by rw [Nat.card_Ioc]; omega : (Ioc (Q/2) Q).card ≤ Q))
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : (0:ℝ) < X := by positivity
  have hq0 : (0:ℝ) < Q := by positivity
  have hqx : (Q:ℝ) ≤ X := hQX.trans
    ((Real.rpow_le_rpow_of_exponent_le hx (show 9 / 17 - 1000 * e ≤ 1 by linarith)).trans_eq
      (Real.rpow_one _))
  have hpx : U * V * W ≤ X := hbox.2.2.2.2.2.1
  by_cases hbig : 8 ≤ (X : ℝ)^e
  case neg =>
    have hR : (X : ℝ)^(1+e) ≤ R := by
      unfold R
      calc
        _ = ((X : ℝ)^e)^((1+e)/e) := by
          rw [← Real.rpow_mul hx0.le, mul_div_cancel₀ _ he.ne']
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (le_of_not_ge hbig) (by positivity)
    calc
      _ ≤ ∑ _ ∈ S, (X : ℝ) := sum_le_sum fun q hq =>
        trivial_err a (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (hsub hq)).1) hpx u v w
      _ ≤ (X : ℝ) * X := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcard.trans hqx) (by positivity)
      _ = (X : ℝ)^(1+e) * (X : ℝ)^(1-e) := by
        rw [← Real.rpow_add hx0, show 1+e+(1-e) = 2 by ring, Real.rpow_two, sq]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hR.trans (by linarith)) (by positivity)
  obtain ⟨H,L,cut⟩ := exists_cut he he' hm hX hbig hQ' hbox
  let A := Ioc w (W + m*L)
  let B := Ioc (w + m*L) W
  have hI : W + m * L ≤ (m + 1) * W := by
    rw [Nat.add_mul, one_mul, add_comm]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ cut.fit) _
  have hlo (I : Finset ℕ) (hI' : ∀ z ∈ I, 1 ≤ z ∧ z ≤ (m + 1) * W) :
      (∑ q ∈ S, 2 * low a q u U v V I L m H) ≤ 2 * C * (X:ℝ)^(1-e) := by
    rw [← mul_sum, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (sum_le_sum_of_subset_of_nonneg hsub
      (fun q _ _ => show 0 ≤ low a q u U v V I L m H from norm_nonneg _)).trans ?_
    exact (hl X Q u U v V w W H L hX hQ hQ' hQX hbox hu cut.height cut.cap
      cut.len cut.fit I hI').trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hC.le)
  have ha := hlo A fun z hz => by have := mem_Ioc.mp hz; omega
  have hbb := hlo B fun z hz => by have := mem_Ioc.mp hz; omega
  have hcost : (∑ _ ∈ S, P * (X : ℝ)^(1-e) / Q) ≤ P * (X : ℝ)^(1-e) := by
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity :
      0 ≤ P * (X : ℝ)^(1-e) / Q)).trans_eq ?_
    field_simp
  refine (sum_le_sum (s := S) (g := fun q => P * (X:ℝ)^(1-e) / Q +
    2 * low a q u U v V A L m H + 2 * low a q u U v V B L m H) ?_).trans ?_
  · intro q hq
    obtain ⟨hq1,hq2⟩ := mem_filter.mp hq
    have hq3 := mem_Ioc.mp hq1
    apply cut_le cut hX he' (by exact_mod_cast hqx) hq1 hq2 hbox hD
    exact hmain a X q u U v V w W hX (by omega) (hq3.2.trans (by exact_mod_cast hqx))
  · rw [sum_add_distrib,sum_add_distrib]
    have ht : 0 ≤ R * (X:ℝ)^(1-e) := by positivity
    linarith only [ha,hbb,hcost,ht]

end Dwork.Tau.Mean
