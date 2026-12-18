import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterPaperExponents
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterActualFamily
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.SelectorMatrixFixed

namespace SelectionLeinster

open BigOperators LeinsterSelector

def paperNodeBudget (n : ℕ) : ℕ :=
  nodeBudget (paperK n) (paperB n) (paperI n) (paperT n) (blankCount n)

def paperGuardH (n : ℕ) : ℕ := 1+Fintype.card (PaperZI n)

def paperFinalW (n : ℕ) : ℕ := 3*paperNodeBudget n+2*paperGuardH n+2*gammaHalf n

theorem paper_guard_h (n : ℕ) (hn : 1000≤n) : paperGuardH n=10*paperB n := by
  unfold paperGuardH
  rw [paper_cord n hn]
  have hB : 1≤paperB n := by unfold paperB; exact Nat.one_le_pow _ _ (by omega)
  omega

theorem paper_nodeBudget_bound (n : ℕ) (hn : 1000≤n) : paperNodeBudget n≤2052*paperB n := by
  have hc : coordCount (paperK n) (paperB n) (paperI n) (paperT n) (blankCount n)=10*paperB n-1 := by
    have hh := paper_cord n hn
    rw [card_coord] at hh
    exact hh
  have hnode := nodeBudget_linear_bound (k := paperK n) (b := paperB n) (I := paperI n)
    (T := paperT n) (U := blankCount n)
  rw [hc] at hnode
  have hk : paperK n+1≤n := by unfold paperK; omega
  have hprod : (paperK n+1)*(paperI n+1)≤2000*paperB n+n := by
    calc
      _ ≤ n*(paperI n+1) := Nat.mul_le_mul_right _ hk
      _ = _ := by unfold paperI paperB; ring
  have hB : 10≤paperB n := by unfold paperB; nlinarith
  have hnB : n≤paperB n := by
    unfold paperB
    calc
      _ ≤ n*n := Nat.le_mul_of_pos_right _ (by omega)
      _ = _ := by ring
  unfold paperNodeBudget
  omega

theorem paper_finalW_bound (n : ℕ) (hn : 1000≤n) :
    paperFinalW n≤6177*paperB n ∧ paperFinalW n≤paperD n := by
  have ha := paper_nodeBudget_bound n hn
  have hh := paper_guard_h n hn
  have hg := gamma_room_scalar n hn
  unfold paperFinalW
  rw [hh]
  constructor
  · omega
  · unfold paperD
    omega

theorem paper_coordinate_size_bound (n : ℕ) (hn : 1000≤n) :
    5*(2*paperB n)+3+2*gammaHalf n≤paperD n := by
  have hg := gamma_room_scalar n hn
  have hB : 3≤paperB n := by unfold paperB; nlinarith
  unfold paperD
  omega

theorem paper_abstractSizes_bound (n : ℕ) (hn : 1000≤n)
    (s : paperFactors n) :
    abstractSizes (paperB n) (gammaHalf n) (paperFinalW n) s≤paperDegree n s := by
  cases s with
  | inl s =>
    change Fintype.card (Fin (gammaHalf n) ⊕ Fin (gammaHalf n))≤ mainDegree n
    simp only [Fintype.card_sum,Fintype.card_fin]
    have hg := gamma_room_scalar n hn
    exact (by omega : gammaHalf n+gammaHalf n≤paperB n).trans (paper_degree_lower n hn (Sum.inl ()))
  | inr s =>
    cases s with
    | inl s =>
      change Fintype.card (Fin 1 ⊕ (Fin (gammaHalf n) ⊕ Fin (gammaHalf n)))≤paperB n
      simp only [Fintype.card_sum,Fintype.card_fin]
      have hg := gamma_room_scalar n hn
      omega
    | inr s =>
      rcases s with ⟨η,a⟩
      cases a with
      | inl a =>
        change Fintype.card (LeinsterCoordinates.Vertex (2*paperB n) ⊕
          (Fin (gammaHalf n) ⊕ Fin (gammaHalf n)))≤paperD n+(η:ℕ)
        rw [LeinsterActual.coordinateFactor_card]
        exact (paper_coordinate_size_bound n hn).trans (Nat.le_add_right _ _)
      | inr a =>
        change paperFinalW n≤paperD n+(η:ℕ)
        exact (paper_finalW_bound n hn).2.trans (Nat.le_add_right _ _)

theorem paper_abstractSizes_main (n : ℕ) (hn : 1000≤n) :
    abstractSizes (paperB n) (gammaHalf n) (paperFinalW n) (Sum.inl () : paperFactors n)≤paperB n := by
  change Fintype.card (Fin (gammaHalf n) ⊕ Fin (gammaHalf n))≤paperB n
  simp only [Fintype.card_sum,Fintype.card_fin]
  have hg := gamma_room_scalar n hn
  omega

end SelectionLeinster
