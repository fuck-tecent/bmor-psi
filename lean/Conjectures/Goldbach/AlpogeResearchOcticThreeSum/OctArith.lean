import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part090TripleBound
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.SplitRad
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.OctLift

noncomputable section

namespace Goldbach.Octic
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open NumberField Real

structure Solution where
  k : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  hk : 9 ≤ k
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  prim : Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1
  eq : a^k + b^k + c^k = d^k

def sign {R : Type} [Neg R] (t : Bool) (x : R) : R := if t then -x else x

namespace Solution
variable (s : Solution) (j : ℕ) (t : Bool)

def v : Fin 4 → ℕ := ![s.d, s.a, s.b, s.c]

lemma pos (i : Fin 4) : 0 < s.v i := by
  fin_cases i
  · exact s.hd
  · exact s.ha
  · exact s.hb
  · exact s.hc

lemma lt : s.a < s.d ∧ s.b < s.d ∧ s.c < s.d := by
  have a := pow_pos s.ha s.k
  have b := pow_pos s.hb s.k
  have c := pow_pos s.hc s.k
  have e := s.eq
  exact ⟨lt_of_pow_lt_pow_left' _ (show s.a^s.k < s.d^s.k by omega),
    lt_of_pow_lt_pow_left' _ (show s.b^s.k < s.d^s.k by omega),
    lt_of_pow_lt_pow_left' _ (show s.c^s.k < s.d^s.k by omega)⟩

lemma le (i : Fin 4) : s.v i ≤ s.d := by
  fin_cases i
  · exact le_rfl
  · exact s.lt.1.le
  · exact s.lt.2.1.le
  · exact s.lt.2.2.le

def raw (i : Fin 4) : ℚ := sign (t && (i != 0)) ((s.v i ^ j : ℕ) : ℚ)

lemma raw_ne (i : Fin 4) : s.raw j t i ≠ 0 := by
  have ne : ((s.v i ^ j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (pow_pos (s.pos i) j).ne'
  unfold raw sign
  split
  · exact neg_ne_zero.mpr ne
  · exact ne

lemma raw_abs (v : Place ℚ) (i : Fin 4) :
    v.abv (s.raw j t i) = v.abv ((s.v i ^ j : ℕ) : ℚ) := by
  unfold raw sign
  split <;> simp

lemma raw_height : projectiveHeight (s.raw j t) = j * log (s.d : ℝ) := by
  have H := OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range (s.raw j t))
  have G := Gauge.hasMean_arch (P := Place ℚ) ((j : ℝ) * log (s.d : ℝ))
  have eq (w : Place ℚ) : log (w.abvMax (s.raw j t)) = Gauge.arch w (j * log (s.d : ℝ)) := by
    cases w with
    | inf w =>
      rw [Gauge.arch_eq (Place.isInf_inf w)]
      have e : (Place.inf w).abvMax (s.raw j t) = ((s.d ^ j : ℕ) : ℝ) := by
        refine le_antisymm ((Place.inf w).abvMax_le (by positivity) ?_) ?_
        · intro i
          rw [raw_abs]
          change w _ ≤ _
          rw [InfinitePlace.map_natCast]
          exact_mod_cast Nat.pow_le_pow_left (s.le i) j
        · have h := (Place.inf w).le_abvMax (Set.finite_range (s.raw j t)) 0
          rw [raw_abs] at h
          change w ((s.d^j : ℕ) : ℚ) ≤ _ at h
          rwa [InfinitePlace.map_natCast] at h
      rw [e,Nat.cast_pow,log_pow]
    | fin w =>
      rw [Gauge.arch_eq_zero (Place.not_isInf_fin w)]
      have e : w.place.abvMax (s.raw j t) = 1 := by
        refine le_antisymm (w.place.abvMax_le zero_le_one ?_) ?_
        · intro i
          rw [raw_abs]
          exact Splits.fin_le _ _
        obtain ⟨i, hi⟩ : ∃ i, ¬w.resPrime.val ∣ s.v i := by
          by_contra! h
          have d : w.resPrime.val ∣ Nat.gcd (Nat.gcd s.a s.b) (Nat.gcd s.c s.d) :=
            Nat.dvd_gcd (Nat.dvd_gcd (h 1) (h 2)) (Nat.dvd_gcd (h 3) (h 0))
          rw [s.prim] at d
          exact w.resPrime.property.not_dvd_one d
        have h := w.place.le_abvMax (Set.finite_range (s.raw j t)) i
        rw [raw_abs] at h
        change w.abv ((s.v i ^ j : ℕ) : ℚ) ≤ _ at h
        rwa [Splits.fin_one w (mt w.resPrime.property.dvd_of_dvd_pow hi)] at h
      rw [show Place.fin w = w.place from rfl, e,log_one]
  exact le_antisymm (H.le G fun w => (eq w).le) (G.le H fun w => (eq w).ge)

lemma raw_rad : radical (s.raw j t) ≤ 4 * log (s.d : ℝ) := by
  let a : Fin 4 → ℚ := fun i => ((s.v i ^ j : ℕ) : ℚ)
  have e : radical (s.raw j t) = radical a := by
    rw [radical_eq_mean, radical_eq_mean]
    congr 1
    funext w
    simp only [localRad,raw_abs,a]
    split <;> rfl
  rw [e]
  have ha := s.ha
  have hb := s.hb
  have hc := s.hc
  have hd := s.hd
  refine le_trans (Splits.rad_cover (f := fun i => s.v i ^ j) (m := s.d*s.a*s.b*s.c)
    (by positivity) (fun i => pow_pos (s.pos i) _) ?_) ?_
  · intro p hp i hi
    have h := hp.dvd_of_dvd_pow hi
    fin_cases i
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
    · exact dvd_mul_of_dvd_right h _
  · have h : s.d*s.a*s.b*s.c ≤ s.d^4 := by
      rw [show s.d^4 = s.d*s.d*s.d*s.d by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ s.lt.1.le)
        s.lt.2.1.le) s.lt.2.2.le
    have l := log_le_log (by positivity : 0 < ((s.d*s.a*s.b*s.c : ℕ) : ℝ))
      (Nat.cast_le.mpr h)
    simpa only [Nat.cast_pow,log_pow,Nat.cast_ofNat] using l

end Solution
end Goldbach.Octic
