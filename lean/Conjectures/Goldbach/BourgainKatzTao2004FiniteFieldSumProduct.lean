import Mathlib
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct

theorem Conjectures.Goldbach.BourgainKatzTao2004FiniteFieldSumProduct : (letI := Classical.propDecidable;
∀ δ : ℝ, 0 < δ → δ < (1 : ℝ) / 2 → ∃ ε : ℝ, ε > 0 ∧ ∃ p₀ : ℕ,
  ∀ p : ℕ, Nat.Prime p → p ≥ p₀ → ∀ A : Finset (ZMod p),
    (p : ℝ) ^ δ ≤ (A.card : ℝ) → (A.card : ℝ) ≤ (p : ℝ) ^ (1 - δ) →
    max (((Finset.image (fun x : ZMod p × ZMod p => x.1 + x.2) (A ×ˢ A)).card : ℝ))
        (((Finset.image (fun x : ZMod p × ZMod p => x.1 * x.2) (A ×ˢ A)).card : ℝ))
      ≥ (A.card : ℝ) ^ (1 + ε)) := by
  classical
  intro δ hδ hδ₂
  obtain ⟨η,C,hη,hC,hsum⟩ :=
    Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.2.1 δ hδ (by linarith)
  have hh : 0 < η/2 := half_pos hη
  have grows : Filter.Tendsto (fun n : ℕ => (n:ℝ) ^ (δ*(η/2))) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (mul_pos hδ hh)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨p₀,hp₀⟩ := Filter.eventually_atTop.mp (grows.eventually_ge_atTop (1/C))
  refine ⟨η/2,hh,p₀,?_⟩
  intro p hp hlarge A hlo hhi
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hpp : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hnum : 0 < (A.card:ℝ) := (Real.rpow_pos_of_pos hpp δ).trans_le hlo
  have hA : 1 ≤ A.card := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hnum.ne')
  have pay : 1/C ≤ (A.card:ℝ)^(η/2) := calc
    1/C ≤ (p:ℝ)^(δ*(η/2)) := hp₀ p hlarge
    _ = ((p:ℝ)^δ)^(η/2) := Real.rpow_mul hpp.le _ _
    _ ≤ (A.card:ℝ)^(η/2) := Real.rpow_le_rpow (Real.rpow_nonneg hpp.le _) hlo hh.le
  have hOne : 1 ≤ C * (A.card:ℝ)^(η/2) := by
    simpa only [mul_comm C] using (div_le_iff₀ hC).mp pay
  have strength : (A.card:ℝ)^(1+η/2) ≤ C*(A.card:ℝ)^(1+η) := calc
    _ ≤ (A.card:ℝ)^(1+η/2) * (C*(A.card:ℝ)^(η/2)) :=
      le_mul_of_one_le_right (Real.rpow_nonneg hnum.le _) hOne
    _ = C*((A.card:ℝ)^(1+η/2) * (A.card:ℝ)^(η/2)) := by ring
    _ = _ := by rw [← Real.rpow_add hnum]; congr 2 <;> ring
  have main := strength.trans (hsum p A hA hhi)
  have card_congr (d d' : DecidableEq (ZMod p)) (f : ZMod p × ZMod p → ZMod p) :
      (@Finset.image _ _ d f (A.product A)).card = (@Finset.image _ _ d' f (A.product A)).card := by
    rw [Subsingleton.elim d d']
  exact main.trans (max_le_max
    (Nat.cast_le.mpr (card_congr _ _ (fun z => z.1 + z.2)).le)
    (Nat.cast_le.mpr (card_congr _ _ (fun z => z.1 * z.2)).le))
