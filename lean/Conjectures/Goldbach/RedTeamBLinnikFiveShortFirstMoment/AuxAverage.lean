import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.AuxBound
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.AuxMom
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.AuxLocal

/-! Combining the uniform labels and product sampling. We do not need
independence of the label modulo the different local periods. -/

noncomputable section
open Finset
open scoped BigOperators Classical
namespace Five.Aux

private def excess (d p : ℕ) [Fact p.Prime] (u : ZMod p) : ℝ :=
  max ((𝔼 j : Fin d, s p u j) - 1 / (p : ℝ)) 0 + 8 / (p : ℝ)^2

private theorem excess_avg {p d : ℕ} [Fact p.Prime] [NeZero d]
    (hp : p % 8 = 7) (hodd : Odd (orderOf (2 : ZMod p)))
    (hd : orderOf (2 : ZMod p) ∣ d) (t : ZMod p) :
    (𝔼 a : Fin d, 𝔼 b : Fin d, 𝔼 c : Fin d,
      excess d p (t - 2^a.val - 2^b.val - 2^c.val)) ≤
      2 / (p : ℝ) / (p : ℝ)^(1/4 : ℝ) + 8 / (p : ℝ)^2 := by
  simp only [excess, expect_add_distrib, Fintype.expect_const]
  exact add_le_add_left (triple_excess hp hodd hd t) _

private theorem exchange {X A : Type} [Fintype X] [Fintype A]
    (f : X → A → A → A → ℝ) :
    (𝔼 x, 𝔼 a, 𝔼 b, 𝔼 c, f x a b c) = (𝔼 a, 𝔼 b, 𝔼 c, 𝔼 x, f x a b c) := by
  rw [expect_comm]
  refine expect_congr rfl fun a _ => ?_
  rw [expect_comm]
  exact expect_congr rfl fun b _ => expect_comm _ _ _

section Product

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → ℕ} [∀ i, Fact (p i).Prime]
    {B d : ℕ} [NeZero d] (e : ZMod B ≃+* ((i : ι) → ZMod (p i)))

private theorem single_avg [∀ i, Nonempty (Choices (p i))]
    (h7 : ∀ i, p i % 8 = 7) (ho : ∀ i, Odd (orderOf (2 : ZMod (p i))))
    (hd : ∀ i, orderOf (2 : ZMod (p i)) ∣ d)
    (hC : (B : ℝ) / B.totient = ∏ i, (1 - 1 / (p i : ℝ))⁻¹) (t : ZMod B) :
    (𝔼 x : ∀ i, Choices (p i), if active B d (t - merge e x) < 1/2 then (1 : ℝ) else 0) ≤
      4 * (∑ i, excess d (p i) (e t i)) + 16 * ((B : ℝ) / B.totient)^2 *
      (∑ i, (2 / (p i : ℝ)) * (1 / (orderOf (2 : ZMod (p i)) : ℝ))) := by
  have hc (i : ι) : (𝔼 j : Fin d, 𝔼 k : Fin d,
      if e t i - (2 : ZMod (p i))^j.val = e t i - (2 : ZMod (p i))^k.val then (1 : ℝ) else 0) =
      1 / (orderOf (2 : ZMod (p i)) : ℝ) := by
    simpa only [sub_right_inj] using collision (h7 i) (hd i)
  have hv := avg_bad (A := fun i => Choices (p i)) (G := fun i => ZMod (p i))
    p (fun _ x => x.val) (fun i (j : Fin d) => e t i - 2^j.val)
    (fun i j => s (p i) (e t i) j) (fun i => by have := h7 i; omega)
    (fun i j => choices_mean (h7 i) (ho i) (e t i) j)
    (fun i j => (s_bounds (h7 i) (ho i) (e t i) j).2)
  simp only [active, hC, merge_indicator e]
  simpa only [hc, excess] using hv

private theorem shifted_avg [∀ i, Nonempty (Choices (p i))]
    (h7 : ∀ i, p i % 8 = 7) (ho : ∀ i, Odd (orderOf (2 : ZMod (p i))))
    (hd : ∀ i, orderOf (2 : ZMod (p i)) ∣ d)
    (hC : (B : ℝ) / B.totient = ∏ i, (1 - 1 / (p i : ℝ))⁻¹) (t : ZMod B) :
    (𝔼 x : ∀ i, Choices (p i), 𝔼 a : Fin d, 𝔼 b : Fin d, 𝔼 c : Fin d,
      if active B d (t - merge e x - 2^a.val - 2^b.val - 2^c.val) < 1/2 then (1 : ℝ) else 0) ≤
      loss p ((B : ℝ) / B.totient) := by
  rw [exchange]
  let V := 16 * ((B : ℝ) / B.totient)^2 *
    (∑ i, (2 / (p i : ℝ)) * (1 / (orderOf (2 : ZMod (p i)) : ℝ)))
  refine le_trans (b := 𝔼 a : Fin d, 𝔼 b : Fin d, 𝔼 c : Fin d,
    (4 * (∑ i, excess d (p i) (e t i - 2^a.val - 2^b.val - 2^c.val)) + V)) ?_ ?_
  · refine expect_le_expect fun a _ => expect_le_expect fun b _ => expect_le_expect fun c _ => ?_
    have hsub (x : ∀ i, Choices (p i)) :
        t - merge e x - 2^a.val - 2^b.val - 2^c.val =
        t - 2^a.val - 2^b.val - 2^c.val - merge e x := by abel
    simp only [hsub]
    simpa only [map_sub, map_pow, map_ofNat, Pi.sub_apply, Pi.pow_apply, Pi.ofNat_apply]
      using single_avg e h7 ho hd hC (t - 2^a.val - 2^b.val - 2^c.val)
  · simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect, expect_sum_comm]
    unfold loss
    exact add_le_add_left (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
      excess_avg (h7 i) (ho i) (hd i) (e t i)) (by norm_num)) V

include e in
theorem auxiliary_choice
    (h7 : ∀ i, p i % 8 = 7) (ho : ∀ i, Odd (orderOf (2 : ZMod (p i))))
    (hd : ∀ i, orderOf (2 : ZMod (p i)) ∣ d)
    (hC : (B : ℝ) / B.totient = ∏ i, (1 - 1 / (p i : ℝ))⁻¹) (t : ZMod B) :
    ∃ x : ZMod B, (∀ i : Fin d, IsUnit (x - 2^i.val)) ∧
    (𝔼 a : Fin d, 𝔼 b : Fin d, 𝔼 c : Fin d,
      if active B d (t - x - 2^a.val - 2^b.val - 2^c.val) < 1/2 then (1 : ℝ) else 0) ≤
      loss p ((B : ℝ) / B.totient) := by
  have : ∀ i, Nonempty (Choices (p i)) := fun i => choices_nonempty (h7 i) (ho i)
  obtain ⟨x, _, hx⟩ := exists_le_of_expect_le univ_nonempty (shifted_avg e h7 ho hd hC t)
  exact ⟨merge e x, fun i => merge_unit e h7 x i.val, hx⟩

end Product
end Five.Aux
