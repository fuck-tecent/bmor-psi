import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleExpand
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoGridSum
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleEnergy
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoSourceMass

/- TwoLayerZero -/
section

/-! The major-arc charge and the zeroth layer on the complementary arcs.
We compare the major and full energies at the same modulus, so one copy
of the joint average cancels before we bound the remaining three. -/

namespace Lin2
open Filter LinnikK3Outside.SteppedVariance

private theorem zero_step {W : ℕ → ℝ} {H : ℕ} [NeZero H] (hf : Wheel.Fits H W)
    {ε : ℝ} (he : 0 < ε) (N : ℕ)
    (hj : Wheel.joint H W (len N) ≤ 1.0272 + ε / 6)
    (hm : mass N (pad N (len N)) (weighted W (len N) (prime N)) ≤
      4 * Wheel.joint H W (len N) + factor * Wheel.diag H W (len N) + ε / 6)
    (hw : Wheel.joint H W (len N) + expo * factor * Wheel.diag H W (len N) - ε / 6 ≤
      energy N (major H N) (wave W N (len N) (prime N)))
    (ht : energy N (major H N)
        (fun x => tilt (1/50) (len N) x * wave W N (len N) (prime N) x) ≤
      Wheel.joint H W (len N) + (1/50)^2 * expo * factor * Wheel.diag H W (len N) + ε / 6) :
    energy N (major H N)
        (fun x => tilt (1/50) (len N) x * wave W N (len N) (prime N) x) ≤ 1.027293576 + ε ∧
      energy N (minor H N ∩ band (len N) 0) (wave W N (len N) (prime N)) ≤ 3.315538126 + ε := by
  have hd := mul_le_mul factor_le (Pole.diag_le hf (len N)) (Pole.diag_nonneg H W _)
    (by norm_num)
  have hE : energy N (major H N) (wave W N (len N) (prime N)) +
      energy N (minor H N) (wave W N (len N) (prime N)) =
      mass N (pad N (len N)) (weighted W (len N) (prime N)) :=
    (energy_split H N (continuous_sharpSum _ _)).trans (parseval _ _ _).symm
  have hz : minor H N ∩ band (len N) 0 = minor H N :=
    Set.inter_eq_self_of_subset_left (fun x _ => norm_nonneg _)
  unfold expo at hw ht
  constructor
  · linarith only [hj, ht, hd, he]
  · rw [hz]
    linarith only [hj, hm, hw, hd, hE, he]

theorem zero_price {W : ℕ → ℝ} (hW : ∃ C, ∀ n, |W n| ≤ C) {ε : ℝ} (he : 0 < ε) :
    Uniform W (fun H [NeZero H] N =>
      energy N (major H N) (fun x => tilt (1/50) (len N) x * wave W N (len N) (prime N) x)
          ≤ 1.027293576 + ε ∧
        energy N (minor H N ∩ band (len N) 0) (wave W N (len N) (prime N)) ≤ 3.315538126 + ε) := by
  have hδ : 0 < ε/6 := by positivity
  obtain ⟨Y,hY⟩ := pole_energy hW hδ
  obtain ⟨Z,hZ⟩ := Source.prime_mass hW hδ
  refine ⟨max Y Z, ?_⟩
  intro H _ hf hfull
  have h₁ : Wheel.full H Y := fun p hp h => hfull p hp (h.trans (le_max_left _ _))
  have h₂ : Wheel.full H Z := fun p hp h => hfull p hp (h.trans (le_max_right _ _))
  filter_upwards [hY H hf h₁, hZ H hf h₂, len_grows.eventually (hf.2.2.2.2.2 _ hδ)]
    with N hP hM hJ
  exact zero_step hf he N hJ hM hP.1 hP.2

end Lin2

end
