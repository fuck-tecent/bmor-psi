import Mathlib
import Conjectures.Goldbach.FctNearEven.Proof
import Conjectures.Goldbach.FctNearEven.Cert23ff
import Conjectures.Goldbach.FctNearEven.Cert24ff0
import Conjectures.Goldbach.FctNearEven.Cert24ff1
import Conjectures.Goldbach.FctNearEven.Cert24ff2
import Conjectures.Goldbach.FctNearEven.Cert25ff
import Conjectures.Goldbach.FctNearEven.Cert26ff
import Conjectures.Goldbach.FctNearEven.Cert27ff
import Conjectures.Goldbach.FctNearEven.Cert28ff
import Conjectures.Goldbach.FctNearEven.Cert23tf
import Conjectures.Goldbach.FctNearEven.Cert24tf
import Conjectures.Goldbach.FctNearEven.Cert25tf
import Conjectures.Goldbach.FctNearEven.Cert26tf
import Conjectures.Goldbach.FctNearEven.Cert27tf
import Conjectures.Goldbach.FctNearEven.Cert28tf
import Conjectures.Goldbach.FctNearEven.Cert33tf
import Conjectures.Goldbach.FctNearEven.Cert34tf
import Conjectures.Goldbach.FctNearEven.Cert35tf
import Conjectures.Goldbach.FctNearEven.Cert36tf

/- Residue matrices adapted from quietsmile, Goldbach FcxBelow,
   2a01f923031e6377f19dfe204117e544bdccc5ef.

   Sort just the two addends by exponent. For exponents at least four,
   or a cube paired with exponent at least seven, use the square root
   of the result. In the remaining cases keep the original exponent of
   the result and sieve only its values above the cutoff. -/
namespace FctNearEvenCheck

theorem squares (q : ℕ) (h : 3 ≤ q) (h' : q ≤ 8) :
    run 2 q false false (pool (need q)) = true := by
  interval_cases q
  · exact Cert23ff
  · exact run_join Cert24ff0 (run_join Cert24ff1 Cert24ff2)
  · exact Cert25ff
  · exact Cert26ff
  · exact Cert27ff
  · exact Cert28ff

theorem diffs (q : ℕ) (h : 3 ≤ q) (h' : q ≤ 8) :
    run 2 q true false (targets 2 q) = true := by
  interval_cases q
  · exact Cert23tf
  · exact Cert24tf
  · exact Cert25tf
  · exact Cert26tf
  · exact Cert27tf
  · exact Cert28tf

theorem cubes (q : ℕ) (h : 3 ≤ q) (h' : q ≤ 6) :
    run 3 q true false (targets 3 q) = true := by
  interval_cases q
  · exact Cert33tf
  · exact Cert34tf
  · exact Cert35tf
  · exact Cert36tf

theorem ordered {x a y b z c : ℕ}
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z) (ha : 2 ≤ a) (hab : a ≤ b) (hc : 2 ≤ c)
    (ht : a*b+b*c+c*a < a*b*c) (co : x.Coprime y) (eq : x^a + y^b = z^c)
    (lo : cutoff < z^c) (hi : z^c ≤ B) (even : Even c) : False := by
  obtain ⟨k,hk⟩ := even
  have hb : 3 ≤ b := by
    by_contra! h
    rw [show a = 2 by omega, show b = 2 by omega] at ht
    omega
  by_cases h2 : a = 2
  · subst a
    have hc4 : 4 ≤ c := by
      by_contra! h
      rw [show c = 2 by omega] at ht
      omega
    exact small_term (by omega) (by omega) (by omega) hb hc4
      (by intro _ h; rw [h] at ht; omega) co eq lo hi (diffs _ (by omega) (by omega))
  by_cases hs : a = 3 ∧ b ≤ 6
  · obtain ⟨rfl,h6⟩ := hs
    have hc4 : 4 ≤ c := by
      by_contra! h
      rw [show c = 2 by omega] at ht
      omega
    exact small_term (by omega) (by omega) (by omega) hb hc4 (by omega)
      co eq lo hi (cubes _ (by omega) (by omega))
  have he : z^c = (z^k)^2 := by rw [hk,pow_add,pow_two]
  rw [he] at eq lo hi
  exact square_result (by omega) (by omega) (by omega) hab (by omega)
    co eq lo hi (squares _ (by omega) (by omega))

end FctNearEvenCheck

theorem Conjectures.Goldbach.FctNearEven : (by
  classical
  exact
    ∀ x a y b z c : ℕ, 1 < x → 1 < y → 1 < z → 2 ≤ a → 2 ≤ b → 2 ≤ c →
    a*b+b*c+c*a < a*b*c → Nat.Coprime x y → x^a ≤ y^b → x^a+y^b = z^c → 902576261010649 < z^c →
    z^c ≤ 2^50 → Even c → False) := by
  intro x a y b z c hx hy hz ha hb hc ht co _hxy eq lo hi even
  rcases le_total a b with hab|hab
  · exact FctNearEvenCheck.ordered hx hy hz ha hab hc ht co eq lo hi even
  · refine FctNearEvenCheck.ordered hy hx hz hb hab hc ?_ co.symm ?_ lo hi even
    · simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_assoc,Nat.add_comm,
        Nat.add_left_comm] using ht
    · rwa [Nat.add_comm]
