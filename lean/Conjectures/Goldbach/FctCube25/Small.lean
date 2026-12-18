import Conjectures.Goldbach.FctCube25.EdFull
import Conjectures.Goldbach.FctCube25.Bridge
import Conjectures.Goldbach.FctCube25.SieveCertA
import Conjectures.Goldbach.FctCube25.SieveCertB
import Conjectures.Goldbach.FctCube25.SieveCertC
import Conjectures.Goldbach.FctCube25.SieveCertD
import Conjectures.Goldbach.FctCube25.SieveCertE
import Conjectures.Goldbach.FctCube25.SieveCertF
import Conjectures.Goldbach.FctCube25.SieveCertG
import Conjectures.Goldbach.FctCube25.SieveCertH
import Conjectures.Goldbach.FctCube25.SieveCertI
import Conjectures.Goldbach.FctCube25.SieveCertJ
import Conjectures.Goldbach.FctCube25.SieveCertK

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Edwards
namespace CubeTwentyFive

namespace Sieve

def Through : List (Form ℤ) → Prop
  | [] => True
  | v :: rest => runBlock v = true ∧ Through rest

theorem all_forms : Through Cube25.Ed.forms := by
  exact ⟨cert0, cert1, cert2, cert3, cert4, cert5, cert6, cert7, cert8, cert9, cert10, cert11, cert12, cert13, cert14, cert15, cert16, cert17, cert18, cert19, cert20, cert21, cert22, cert23, cert24, cert25, cert26, cert27, cert28, cert29, cert30, cert31, cert32, trivial⟩

lemma for_form {v : Form ℤ} {vs : List (Form ℤ)} (h : Through vs) (hv : v ∈ vs) :
    runBlock v = true := by
  induction vs with
  | nil => simp at hv
  | cons w ws ih =>
    rw [Through] at h
    rcases List.mem_cons.mp hv with rfl | m
    · exact h.1
    · exact ih h.2 m

end Sieve

theorem no_small {x y z : ℤ} (h : Core x y z)
    (hh : max (y.natAbs^3) (z.natAbs^25) ≤ 2^734) : False := by
  have hz : 1 < z.natAbs := h.2.2.1
  have hzy : z.natAbs.Coprime y.natAbs := h.2.2.2.2.2.1.symm
  have hn : -(z^5) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (Int.natAbs_pos.mp (by omega)))
  have hp : (-(z^5)).gcd y = 1 := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_neg, Int.natAbs_pow]
    exact (hzy.pow_left 5).gcd_eq_one
  have he : (-(z^5))^5 + y^3 + x^2 = 0 := by
    rw [show (-(z^5))^5 = -(z^25) by ring, ← h.2.2.2.2.2.2]
    ring
  have hm : height (-(z^5), y) ≤ 2^734 := by
    simp only [height, Int.natAbs_neg, Int.natAbs_pow, ← pow_mul]
    rw [max_comm]
    exact hh
  obtain ⟨v,hv,m,n,hp',hm',hn',e⟩ := Cube25.Ed.reduce hn hp he hm
  have g := Sieve.for_form Sieve.all_forms hv
  apply Sieve.exclude (c := -z) (y := y) g (by rwa [Int.natAbs_neg])
    (by rwa [Int.natAbs_neg]) hp' hm' hn'
  rw [e, show (-z)^5 = -(z^5) by ring]

end CubeTwentyFive
