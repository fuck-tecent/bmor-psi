import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterActualRealization
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterQuantitativeAssembly

namespace SelectionLeinster

open LeinsterSelector BigOperators Polynomial LeinsterLattice
open scoped Classical

set_option maxHeartbeats 1300000 in
theorem paperDegree_eq (n : ℕ) :
    abstractDegrees (k := paperK n) (I := paperI n) (mainDegree n) (paperB n) (paperD n) =
      paperDegree n := by
  funext s
  rcases s with s | i | ⟨η,a⟩ <;> rfl

set_option maxHeartbeats 1300000 in
noncomputable def paperEmbedding (n : ℕ) (hn : 1000 ≤ n) :
    CoordinateEmbedding (paperK n) (paperB n) (paperI n) (paperT n) (blankCount n) (gammaHalf n) :=
  Classical.choice (LeinsterGamma.exists_coordinate_embedding (gammaHalf n) (gamma_embedding_room n hn))

set_option maxHeartbeats 1300000 in
lemma gammaHalf_pos (n : ℕ) (hn : 1000 ≤ n) : 0 < gammaHalf n :=
  Nat.mul_pos (by omega) (by omega)

set_option maxHeartbeats 1300000 in
theorem paper_from_ready (n : ℕ) (hn : 1000 ≤ n) (W : ℕ)
    (sel : ReadySelector (paperK n) (paperB n) (paperI n) (paperT n) (blankCount n) W)
    (hS : ∀ s : smalls n,
      abstractSizes (paperB n) (gammaHalf n) W (Sum.inr s) ≤ smallDegree n s) :
    HasPaperRealization n := by
  let b := paperB n
  let g := gammaHalf n
  let H : ℕ := 2^(2000*n^3)
  let R : ℕ := (1+2^b)^2
  let e := paperEmbedding n hn
  let l := abstractSizes b g W (k := paperK n) (I := paperI n)
  let M := groupMatrices e sel (referenceDigits R H)
  have hgam : l (Sum.inl ()) ≤ b := by
    change Fintype.card (Fin g ⊕ Fin g) ≤ b
    rw [LeinsterGamma.gamma_ambient_card]
    have := gamma_room_scalar n hn
    change 1+2*g ≤ b at this
    omega
  refine ⟨l,M,hgam,hS,groupMatrices_injective e (gammaHalf_pos n hn) sel _,?_⟩
  intro a ha
  have hb : 3 ≤ b := by
    change 3 ≤ n^2
    exact (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left (by omega) 2)
  have hd₀ : 3 ≤ mainDegree n := hb.trans (paper_degree_lower n hn (Sum.inl ()))
  have hd : 3 ≤ paperD n := by
    change 3 ≤ 10000*b
    omega
  have hB : R ≤ 2^(paperT n) := (binary_base_bounds b).2.2
  have hH : 2*H < R^(paperI n+1) := paper_digit_room n hn
  have hh := actual_realization_group_polynomial e (gammaHalf_pos n hn) sel
    H (mainDegree n) (paperD n) hd₀ hb hd a ha hB hH
  dsimp only at hh
  rw [paperDegree_eq, paper_gamma_card n hn] at hh
  exact hh

end SelectionLeinster
