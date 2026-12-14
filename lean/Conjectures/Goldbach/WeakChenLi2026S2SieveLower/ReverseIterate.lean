import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.ReverseBudget
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.ReverseGap

/-!
# Reverse bounds for the ordinary Rosser densities

For a fixed finite table we propagate lower bounds for both gaps from
the Euler product. In a strip below index 3K the upper weight omits the
entire subtree, and this gives the full Euler product in that gap.
-/

noncomputable section
namespace Wang2.Reverse

open Finset Dyadic2k.RI

variable {N K : ℕ} {δ ε : ℝ} {X Y : ℕ → ℝ} {P : Finset ℕ}

private lemma sq_child {d p : ℕ} (hp : 0 < p) (hpd : p^3 ≤ d) :
    ∀ q ∈ P.filter (· < p), q^2 ≤ d/p := by
  intro q hq
  apply (Nat.le_div_iff_mul_le hp).mpr
  calc
    q^2*p ≤ p^2*p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (mem_filter.mp hq).2.le _)
    _ = p^3 := (pow_succ _ _).symm
    _ ≤ d := hpd

theorem iterate (hN : 1 < (N:ℝ)) (hδ : 0 < δ) (ht : Table K X Y)
    (he : Margin K X Y ε) (hs : StripLaw N K δ ε)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 2 < p) :
    (∀ i ∈ Icc (2*K) (8*K), ∀ {d v}, Window N K i d δ v P →
      (∀ p ∈ P, p^2 ≤ d) →
      rosserDensityProduct P * X i ≤ rosserDensityProduct P - mass false d P) ∧
    (∀ i ∈ Icc K (8*K), ∀ {d v}, Window N K i d δ v P →
      rosserDensityProduct P * Y i ≤ mass true d P - rosserDensityProduct P) := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    have hK := ht.hk
    have hsub (p : ℕ) (hp : p ∈ P) : P.filter (· < p) ⊂ P := by
      exact ⟨filter_subset _ _,fun h => (mem_filter.mp (h hp)).2.false⟩
    have hpr (p q : ℕ) (hq : q ∈ P.filter (· < p)) := hP q (mem_filter.mp hq).1
    constructor
    · intro i hi d v w hsq
      rw [V_sub_mass hP w.pos]
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      have hi' : i ∈ Icc K (8*K) := mem_Icc.mpr ⟨by omega,hu⟩
      have hp (p) (h : p ∈ P) : p ≤ d :=
        le_trans (Nat.le_self_pow (by decide) _) (hsq p h)
      refine w.accumulate hN hδ hP hK hi' hs (G := fun j => Y (j-K))
        ?_ (fun _ => ht.y0 _) (he.lower i hi) ?_
      · intro p h
        exact sub_nonneg.mpr (V_le_upper (hpr p) (Nat.div_pos (hp p h) (hP p h).1.pos))
      · intro j hj p h
        have hpP := w.cover hN hδ (by omega) hj h
        have hij := mem_Ioc.mp hj
        have hj' : j-K ∈ Icc K (8*K) := mem_Icc.mpr ⟨by omega,by omega⟩
        exact (ih _ (hsub p hpP) (hpr p)).2 _ hj'
          (w.child hN hδ hK (by omega) hj h (hp p hpP))
    · intro i hi d v w
      rw [mass_sub_V hP w.pos]
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      refine w.accumulate hN hδ hP hK hi hs (G := fee K X)
        ?_ ht.fee_nonneg (he.upper i hi) ?_
      · intro p hp
        by_cases hc : p^3 ≤ d
        · rw [ite_eq_left hc]
          have hp0 := (hP p hp).1.pos
          have hpd : p ≤ d := le_trans (Nat.le_self_pow (by decide) _) hc
          exact sub_nonneg.mpr (lower_le_V (hpr p) (Nat.div_pos hpd hp0) (sq_child hp0 hc))
        · rw [ite_eq_right hc]
          exact V_nonneg (hpr p)
      · intro j hj p h
        have hpP := w.cover hN hδ (hK.trans_le hl) hj h
        by_cases hc : p^3 ≤ d
        · rw [ite_eq_left hc,fee,ite_eq_right (fun h' => w.cube hN hδ hj h' h hc)]
          have hpd : p ≤ d := le_trans (Nat.le_self_pow (by decide) _) hc
          have hj3 : 3*K < j := lt_of_not_ge (fun h' => w.cube hN hδ hj h' h hc)
          have hij := mem_Ioc.mp hj
          have hj' : j-K ∈ Icc (2*K) (8*K) := mem_Icc.mpr ⟨by omega,by omega⟩
          exact (ih _ (hsub p hpP) (hpr p)).1 _ hj'
            (w.child hN hδ hK hl hj h hpd) (sq_child (hP p hpP).1.pos hc)
        · rw [ite_eq_right hc]
          apply mul_le_of_le_one_right (V_nonneg (hpr p))
          unfold fee
          split
          · exact le_rfl
          · exact ht.x1 _

end Wang2.Reverse
