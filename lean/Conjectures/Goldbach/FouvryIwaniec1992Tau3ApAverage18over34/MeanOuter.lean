import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.MeanOuterSum
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.DyadicRange

/-!
Removal of a dyadic restriction from the shortest interval.
Shrinking the upper endpoint preserves the ordering of the other sides.
If a piece leaves the central range, the outer estimate already applies
to the whole band of moduli on that piece.
-/

noncomputable section
open Finset
namespace Dwork.Tau.Mean
namespace Outer

private lemma err_split {u t U : ℕ} (a : ℤ) (q v V w W : ℕ) (hu : u ≤ t) (ht : t ≤ U) :
    err a q u U v V w W ≤ err a q u t v V w W + err a q t U v V w W := by
  have hn (b : ℕ) : N q b (Ioc u U) (Ioc v V) (Ioc w W) =
      N q b (Ioc u t) (Ioc v V) (Ioc w W) + N q b (Ioc t U) (Ioc v V) (Ioc w W) := by
    unfold N
    rw [← Ioc_union_Ioc_eq_Ioc hu ht, sum_union (Ioc_disjoint_Ioc_of_le (le_refl t))]
  have hadd (f g : ℕ → ℝ) : dev a q (fun b => f b + g b) = dev a q f + dev a q g := by
    unfold dev
    rw [sum_add_distrib]
    ring
  unfold err
  simp_rw [hn]
  rw [hadd]
  exact abs_add_le _ _

private lemma halve {u U : ℕ} (a : ℤ) (S : Finset ℕ) (v V w W : ℕ) (hu : u < U)
    {M : ℝ} (hm : 0 ≤ M)
    (hpiece : ∀ r R : ℕ, r < R → R ≤ U → R / 2 ≤ r →
      (∑ q ∈ S, err a q r R v V w W) ≤ M) :
    (∑ q ∈ S, err a q u U v V w W) ≤ (1 + (Nat.log 2 U : ℝ)) * M := by
  induction U using Nat.strong_induction_on with
  | ind U ih =>
    by_cases hlo : U / 2 ≤ u
    · exact (hpiece u U hu le_rfl hlo).trans
        (le_mul_of_one_le_left hm (le_add_of_nonneg_right (by positivity)))
    have hlt : U / 2 < U := by omega
    have h₁ := ih (U / 2) hlt (by omega)
      (fun r R hr hR => hpiece r R hr (hR.trans hlt.le))
    have h₂ := hpiece (U / 2) U hlt le_rfl le_rfl
    have hpos := Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ U)
    have hl : 1 + (Nat.log 2 (U / 2) : ℝ) = Nat.log 2 U := by
      rw [Nat.log_div_base, Nat.cast_sub hpos, Nat.cast_one]
      ring
    calc
      _ ≤ ∑ q ∈ S, (err a q u (U / 2) v V w W + err a q (U / 2) U v V w W) :=
        sum_le_sum fun q _ => err_split a q v V w W (by omega) hlt.le
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact (add_le_add h₁ h₂).trans_eq (by rw [hl]; ring)

private lemma length_bound {U X : ℕ} {η : ℝ} (hUX : U ≤ X) (hx : 1 ≤ (X : ℝ)) (hη : 0 < η) :
    1 + (Nat.log 2 U : ℝ) ≤ (1 + (η * Real.log 2)⁻¹) * (X : ℝ) ^ η := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : (Nat.log 2 U : ℝ) ≤ Nat.log 2 X := by exact_mod_cast Nat.log_mono_right hUX
  have hh := hle.trans (Real.natLog_le_logb X 2)
  rw [Real.logb, Nat.cast_ofNat] at hh
  have hl := (div_le_div_of_nonneg_right (Real.log_le_rpow_div
    (Nat.cast_nonneg (α := ℝ) X) hη) hlog.le)
  exact (add_le_add (Real.one_le_rpow hx hη.le) (hh.trans hl)).trans_eq (by ring)

theorem hard_of_dyadic {a : ℤ} {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ)
    (hard : DyadicHardRange a ε δ) : HardRange a ε (min δ (gain ε) / 2) := by
  obtain ⟨C,hC,hc⟩ := sum_outside a he
  obtain ⟨B,hB,hb⟩ := hard
  let η := min δ (gain ε) / 2
  have hg := gain_pos he
  have hη : 0 < η := by unfold η; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(1 + (η * Real.log 2)⁻¹) * (C + B), by positivity, ?_⟩
  intro X Q u U v V w W hX hQ hQX hbox
  obtain ⟨hu,hv,hw,hUV,hVW,hprod,_,_,_⟩ := hbox
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hUX := ((Nat.le_mul_of_pos_right U (Nat.zero_lt_of_lt hv)).trans
    (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt hw))).trans hprod
  let M := (C + B) * (X : ℝ) ^ (1 - min δ (gain ε))
  have hm : 0 ≤ M := by unfold M; positivity
  have hpiece (r R : ℕ) (hr : r < R) (hR : R ≤ U) (hr' : R / 2 ≤ r) :
      (∑ q ∈ band a X Q, err a q r R v V w W) ≤ M := by
    by_cases hcore : CoreBox X r R v V w W
    · refine (hb X Q r R v V w W hX hQ hQX hcore hr').trans ?_
      exact mul_le_mul (le_add_of_nonneg_left hC.le)
        (Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left (min_le_left _ _) _))
        (by positivity) (by positivity)
    have hprod' : R * V * W ≤ X :=
      (Nat.mul_le_mul_right W (Nat.mul_le_mul_right V hR)).trans hprod
    refine (hc X Q r R v V w W hX hQX hr hv hw (hR.trans hUV) hVW hprod'
      (band a X Q) (filter_subset _ _) (fun _ _ => Or.inr hcore)).trans ?_
    exact mul_le_mul (le_add_of_nonneg_right hB.le)
      (Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left (min_le_right _ _) _))
      (by positivity) (by positivity)
  refine (halve a (band a X Q) v V w W hu hm hpiece).trans ?_
  refine (mul_le_mul_of_nonneg_right (length_bound hUX hx hη) hm).trans_eq ?_
  have hpow : (X : ℝ) ^ (1 - min δ (gain ε) / 2) =
      (X : ℝ) ^ η * (X : ℝ) ^ (1 - min δ (gain ε)) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    unfold η
    ring
  rw [hpow]
  unfold M
  ring

end Outer

theorem meanBox_of_dyadic_hard {a : ℤ} {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ)
    (hard : DyadicHardRange a ε δ) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 8 ∧ MeanBox a (9 / 17 - ε) σ := by
  have hg := Outer.gain_pos he
  exact meanBox_of_hard he (by positivity) (Outer.hard_of_dyadic he hd hard)

end Dwork.Tau.Mean
