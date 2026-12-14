import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.RowMass
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.WordExpand
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.TupleWord
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.PolyPowerset
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.TupleBasic

/-! Squaring any decreasing sieve profile yields a sparse Ramanujan
polynomial.  Its constant coefficient differs from one by at most the
uniform Euler error.  This argument applies unchanged after a slot has
been specialized at a prime. -/

namespace FixedCluster
open Finset
noncomputable section

namespace Square

variable {D R K : ℕ} {A : Finset ℤ} {h : Fin K → ℤ} {F : SlotWord K → ℝ} {ε : ℝ}

theorem poly_square
    (hf : ∀ u ∈ words K (alphabet D R), 0 ≤ F u)
    (ha : ∀ u ∈ words K (alphabet D R), ∀ v ∈ words K (alphabet D R), subword u v → F v ≤ F u)
    (hr : ∀ u ∈ words K (alphabet D R), F u ≠ 0 → wordProd (alphabet D R) u ≤ R)
    (hh : ∀ u ∈ words K (alphabet D R), F u ≠ 0 → ∀ p ∈ alphabet D R, ∀ i, u p = some i → h i ∈ A)
    (hpos : 0 < energy (alphabet D R) F)
    (hsep : ∀ p : ℕ, p.Prime → D < p → ∀ i j : Fin K, i ≠ j → ¬ (p : ℤ) ∣ h i - h j)
    (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hc : ∀ V : ℕ, V ≠ 0 → V ≤ R → corrEuler D R V K ≤ 1 + ε) :
    Poly D (R^2) A (squareCost K) ε (fun t =>
      (∑ u ∈ words K (alphabet D R), F u * wordMon (alphabet D R) h u t)^2 /
        energy (alphabet D R) F) := by
  let s := alphabet D R
  let E := energy s F
  have hE : 0 < E := hpos
  have hs : ∀ p ∈ s, Nat.Prime p := fun _ hp => (alphabet_spec hp).1
  have hsep' : ∀ p ∈ s, ∀ i j : Fin K, i ≠ j → ¬ (p : ℤ) ∣ h i - h j :=
    fun p hp => hsep p (hs p hp) (alphabet_spec hp).2
  refine poly_of_powerset_nonempty (s:=s) (F:=fun d t => expand s d h F t / E)
    (by unfold squareCost; positivity) (fun _ hp => alphabet_spec hp) ?_ ?_ ?_ ?_
  · let c := ∑ u ∈ words K s, ∑ v ∈ words K s, F u * F v * core s ∅ u v
    refine ⟨c / E, ?_, fun t => by rw [expand_empty]⟩
    have hb := total_le (empty_subset _) hf ha hr he hc
    rw [card_empty, pow_zero, mul_one] at hb
    have hconst : |c - E| ≤ total s ∅ F - E := constant_error hs F
    rw [show c / E - 1 = (c - E) / E by rw [sub_div, div_self hE.ne'],
      abs_div, abs_of_pos hE, div_le_iff₀ hE]
    apply hconst.trans
    change total s ∅ F ≤ (1 + ε) * E at hb
    linarith
  · intro d hd hd'
    have ht := expand_atom hd hs hsep' hh
    refine ((ht.scale E⁻¹).mono ?_).congr (fun t => ?_)
    · rw [abs_of_pos (inv_pos.mpr hE), inv_mul_le_iff₀ hE, mul_comm E]
      exact total_mass hd hd' hf ha hr he he' hc
    · exact (div_eq_inv_mul _ _).symm
  · intro d hd hbig t
    rw [expand_zero h hd hs hr hbig t, zero_div]
  · intro t
    rw [expand_sum, sum_div]

end Square

theorem poly_nu {D R K : ℕ} {A : Finset ℤ} {h : Fin K → ℤ}
    {f : (Fin K → ℕ) → ℝ} {ε : ℝ}
    (hf : ∀ d, 0 ≤ f d)
    (ha : ∀ {d e : Fin K → ℕ}, d ∈ tdom (primorial D) R K → (∀ i, e i ∣ d i) → f d ≤ f e)
    (hh : ∀ d ∈ tdom (primorial D) R K, f d ≠ 0 → ∀ i, d i ≠ 1 → h i ∈ A)
    (hpos : 0 < sieveA (primorial D) R f)
    (hsep : ∀ p : ℕ, p.Prime → D < p → ∀ i j : Fin K, i ≠ j → ¬ (p : ℤ) ∣ h i - h j)
    (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hc : ∀ V : ℕ, V ≠ 0 → V ≤ R → corrEuler D R V K ≤ 1 + ε) :
    Poly D (R^2) A (squareCost K) ε (nu (primorial D) R f h) := by
  obtain ⟨F,hF,hanti,hr,hs,hP,hA⟩ := exists_word_coeff hf ha hh
  have hE : Square.energy (Square.alphabet D R) F = sieveA (primorial D) R f := hA
  have heq : nu (primorial D) R f h = fun t =>
      (∑ u ∈ words K (Square.alphabet D R), F u * wordMon (Square.alphabet D R) h u t)^2 /
        Square.energy (Square.alphabet D R) F := by
    funext t
    rw [nu, hE, ← hP]
    rfl
  rw [heq]
  exact Square.poly_square hF hanti hr hs (hE.symm ▸ hpos) hsep he he' hc

end
end FixedCluster
