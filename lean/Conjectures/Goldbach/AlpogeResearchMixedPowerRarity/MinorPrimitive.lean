import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.MinorPrimitiveClear

/- MinorPrimitive -/
section

/-! Uniform bounds on primitive integral representatives of maximal minors.
The exponent depends only on the fixed index set. -/

namespace MixPow
open Finset BLHeight

private theorem within_prod {ι : Type} (S : Finset ι) (f : ι → ℚ) {M : ℕ}
    (h : ∀ i, Within M (f i)) : Within (M^S.card) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Within]
  | @insert i S hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ']
    exact (h i).mul ih

private theorem within_sum {ι : Type} (S : Finset ι) (f : ι → ℚ) {M : ℕ}
    (h : ∀ i, Within M (f i)) : Within ((M*2)^S.card) (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Within]
  | @insert i S hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, pow_succ', mul_right_comm M 2]
    exact (h i).add ih

private theorem det_within {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ)
    {L : ℕ} (hl : 2 ≤ L) (h : ∀ j i, Within L (A i j)) :
    Within (L^((Fintype.card ι + 1) * Fintype.card (Equiv.Perm ι))) A.det := by
  classical
  let f (σ : Equiv.Perm ι) : ℚ := ((Equiv.Perm.sign σ : ℤ):ℚ) * ∏ i, A (σ i) i
  have ht (σ : Equiv.Perm ι) : Within (L^Fintype.card ι) (f σ) := by
    have hp := within_prod univ (fun i => A (σ i) i) (fun i => h i _)
    rw [card_univ] at hp
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
    · simpa [f,hσ] using hp
    · simpa [f,hσ] using hp.neg
  rw [Matrix.det_apply']
  apply (within_sum univ f ht).mono
  rw [card_univ,pow_mul,pow_succ]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hl) _

private theorem integral_unit {s : Finset Index} {k₀ : ↥s}
    {X : ℕ} {x : Index → ℚ} {Z : Matrix ↥s Col ℚ}
    (hk : k₀.val = none) (hx : Valid X x) (h : Adapted s k₀ x Z) :
    ∃ A B : ℤ, ∃ J J' : ↥s → Col,
      (A:ℚ) * (Z.submatrix id J).det + (B:ℚ) * (Z.submatrix id J').det = 1 := by
  obtain ⟨n,a,b,_,_,_,rfl⟩ := hx
  obtain ⟨J,J',he⟩ := h.unit_minors hk
  refine ⟨2 * (a 0:ℤ), 3 * (b 0:ℤ)^2, J, J', ?_⟩
  push_cast
  exact he

theorem primitive_bound (s : Finset Index) :
    ∃ C : ℕ, ∀ {k₀ : ↥s} {X L : ℕ} {x : Index → ℚ} {Z : Matrix ↥s Col ℚ},
      k₀.val = none → Valid X x → Adapted s k₀ x Z → 2 ≤ L →
      (∀ j i, BLHeight.Within L (Z i j)) →
      ∃ D : ℤ, ∃ Δ : (↥s → Col) → ℤ,
        Primitive Z D Δ ∧ D.natAbs ≤ L^C ∧ ∀ J, (Δ J).natAbs ≤ L^C := by
  classical
  let e := (Fintype.card ↥s + 1) * Fintype.card (Equiv.Perm ↥s)
  refine ⟨e * Fintype.card (↥s → Col) + e, ?_⟩
  intro k₀ X L x Z hk hx hz hl hb
  let f := fun J : ↥s → Col => (Z.submatrix id J).det
  have hf (J) : Within (L^e) (f J) :=
    det_within _ hl fun j i => hb (J j) i
  obtain ⟨D,Δ,hD,hΔ,hp,hd,hj⟩ := clear_primitive f hf (integral_unit hk hx hz)
  refine ⟨D,Δ,⟨hD,hΔ,hp⟩,?_,?_⟩
  · rw [pow_add,pow_mul]
    exact hd.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  · rw [pow_add,pow_mul]
    exact hj

end MixPow

end
