import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.MeanShell
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.MeanOuter
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.MeanTransfer
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.Packet

/-!
From the quadratic mean to the level of distribution. We obtain a power
saving and then trade it for an arbitrary fixed logarithmic saving.
-/
noncomputable section
open Finset
namespace Dwork.Tau.Mean

lemma power_mean {a : ℤ} {ε : ℝ} (hε : 0 < ε) (h : EnergyBound a) :
    ∃ δ : ℝ, 0 < δ ∧ MeanAP a (9 / 17 - ε) δ := by
  let e : ℝ := min (ε / 1000) (1 / 1000000)
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1 / 1000000 := min_le_right _ _
  have hpacket := packet_of_energy he he' h
  have hhard := hard_of_packet he he' hpacket
  obtain ⟨σ,hσ,hσ',hbox⟩ :=
    meanBox_of_dyadic_hard (by positivity) (by positivity) hhard
  obtain ⟨C,hC,hap⟩ := meanAP_of_box (by linarith) hσ hσ' hbox
  refine ⟨σ / 32, by positivity, C, hC, ?_⟩
  intro X Q hX hQ hq
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  apply hap X Q hX hQ
  exact hq.trans (Real.rpow_le_rpow_of_exponent_le hx
    (by linarith [show e ≤ ε / 1000 from min_le_left _ _]))

lemma power_log {x δ A : ℝ} (hx : 1 < x) (hδ : 0 < δ) (hA : 0 < A) :
    x^(1-δ) ≤ ((δ / A)^A)⁻¹ * x * (Real.log x)^(-A) := by
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  have ht := Real.log_le_rpow_div hx0.le (div_pos hδ hA)
  have hp : Real.log x ^ A ≤ x ^ δ / (δ / A)^A := by
    have hh := Real.rpow_le_rpow hl.le ht hA.le
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le,
      div_mul_cancel₀ _ hA.ne'] at hh
    exact hh
  rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_
  rw [← mul_div_assoc, ← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one, div_eq_inv_mul]

lemma dev_eq (a : ℤ) {q : ℕ} (hq : 0 < q) (X : ℕ) :
    dev a q (APCount X q) =
      (∑ n ∈ (Icc 1 X).filter (fun n : ℕ => ((n : ℤ) - a) % (q : ℤ) = 0), (tau3 n : ℝ)) -
      (1 / (q.totient : ℝ)) * (∑ n ∈ (Icc 1 X).filter (fun n : ℕ => n.Coprime q),
        (tau3 n : ℝ)) := by
  rw [dev, sum_units_eq hq X, APCount]
  have hfilter : (Icc 1 X).filter (fun n : ℕ => ((n : ℤ) - a) % (q : ℤ) = 0) =
      (Icc 1 X).filter (fun n : ℕ => n % q = res a q % q) :=
    filter_congr fun n _ => mod_iff hq n
  rw [hfilter]

theorem final_of_energy (h : ∀ a : ℤ, a ≠ 0 → EnergyBound a) :
    (letI := Classical.propDecidable;
    let tau3 : ℕ → ℕ := fun n => ∑ d ∈ Nat.divisors n, (Nat.divisors d).card;
    ∀ (A ε : ℝ) (a : ℤ), 0 < A → 0 < ε → a ≠ 0 →
      ∃ (C : ℝ), 0 < C ∧
        ∀ (X Q : ℕ),
          3 ≤ X → 1 ≤ Q →
          (Q : ℝ) ≤ ((X : ℝ) ^ (((1 : ℝ) / 2 + (1 : ℝ) / 34) - ε)) →
          (∑ q ∈ (Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime a.natAbs q),
            |(∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((n : ℤ) - a) % (q : ℤ) = 0), (tau3 n : ℝ)) -
              (1 / (Nat.totient q : ℝ)) *
                (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q), (tau3 n : ℝ))|) ≤
            C * (X : ℝ) * ((Real.log (X : ℝ)) ^ (-A))) := by
  intro _ A ε a hA hε ha
  obtain ⟨δ,hδ,C,hC,H⟩ := power_mean hε (h a ha)
  refine ⟨C * ((δ / A)^A)⁻¹, by positivity, ?_⟩
  intro X Q hX hQ hqx
  have hx : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  rw [show (1 : ℝ) / 2 + 1 / 34 = 9 / 17 by norm_num] at hqx
  refine le_trans (b := ∑ q ∈ mods a Q, |dev a q (APCount X q)|) ?_ ?_
  · unfold mods
    apply le_of_eq
    rw [filter_congr_decidable (Icc 1 Q) (fun q : ℕ => a.natAbs.Coprime q) _]
    refine sum_congr rfl ?_
    intro q hq
    have hq' : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
    rw [dev_eq a hq',
        filter_congr_decidable (Icc 1 X) (fun n : ℕ => ((n : ℤ) - a) % (q : ℤ) = 0) _,
        filter_congr_decidable (Icc 1 X) (fun n : ℕ => Nat.Coprime n q) _]
    rfl
  · refine (H X Q hX hQ hqx).trans ?_
    have hz := mul_le_mul_of_nonneg_left (power_log hx hδ hA) hC.le
    simpa only [mul_assoc] using hz

end Dwork.Tau.Mean
