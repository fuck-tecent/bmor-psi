import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.SmoothEnvelope

/-! The packet estimate supplies X^(1−10e). Summing the variation of the
low Fourier weights costs X^(5e), uniformly in both smoothing lengths. -/

noncomputable section
open Finset
namespace Dwork.Tau.Mean

theorem sum_low_le {a : ℤ} {e : ℝ} (he : 0 < e) (h : PacketBound a e) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Q u U v V w W H L : ℕ,
      3 ≤ X → 1 ≤ Q → (X : ℝ) ^ (51 / 100 : ℝ) ≤ Q →
      (Q : ℝ) ≤ (X : ℝ) ^ (9 / 17 - 1000 * e) →
      CoreBox X u U v V w W → U / 2 ≤ u →
      1 ≤ H → (H : ℝ) ≤ (Q : ℝ) / W * (X : ℝ) ^ (5 * e) →
      1 ≤ L → L ≤ W →
      ∀ I : Finset ℕ, (∀ z ∈ I, 1 ≤ z ∧ z ≤ (m + 1) * W) →
        (∑ q ∈ Ioc (Q / 2) Q, low a q u U v V I L m H) ≤
          C * (X : ℝ) ^ (1 - 5 * e) := by
  obtain ⟨C,hC,hpk⟩ := h
  have hf := Abel.factor_pos m
  refine ⟨2 * Abel.factor m * C, by positivity, ?_⟩
  intro X Q u U v V w W H L hX hQ hq₁ hq₂ hbox hu hH hcut hL hLW I hI
  have hW : 0 < W := lt_of_lt_of_le hL hLW
  have hW' : 0 < (W:ℝ) := Nat.cast_pos.mpr hW
  have hQ' : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  have hX' : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hY : 1 ≤ (X:ℝ)^(5*e) := Real.one_le_rpow hX' (by positivity)
  let R : ℕ → ℕ → ℂ := fun q => row a q u U v V
  let F : ℕ → ℕ → ℂ := fun q => coeffAt q I L m
  let B := C * (X:ℝ)^(1 - 10*e) / ((W:ℝ) / Q)
  let A := Abel.factor m * W * (X:ℝ)^(5*e)
  have hR : ∀ β : ℕ → ℂ, (∀ t, ‖β t‖ ≤ 1) →
      (∑ q ∈ Ioc (Q / 2) Q, ‖∑ t ∈ Icc 1 H, β t * R q t‖) ≤ B := by
    intro β hβ
    exact (le_div_iff₀' (div_pos hW' hQ')).mpr
      (hpk X Q u U v V w W H hX hQ hq₁ hq₂ hbox hu hH hcut β hβ)
  refine (Abel.separate hQ (show 0 ≤ B by unfold B; positivity) hR F
    (show 0 < A by unfold A; positivity)
    (fun t _ => Abel.coeff_end hQ hW hY hL hI t)
    (fun _ hj _ ht => Abel.coeff_step hQ hW hY hcut hL hLW hI
      (mem_Ioc.mp hj).1 (mem_Icc.mp ht).2)).trans_eq ?_
  have hx : (X:ℝ)^(1-5*e) = (X:ℝ)^(5*e) * (X:ℝ)^(1-10*e) := by
    rw [← Real.rpow_add (by positivity : 0 < (X:ℝ))]
    ring_nf
  unfold A B
  rw [hx]
  field_simp

end Dwork.Tau.Mean
