import Mathlib
import Conjectures.Goldbach.Tp18OddFactor

set_option maxHeartbeats 800000 in
private theorem factorBound (p t s a b : ℚ) (hp : 5 ≤ p)
    (ht : |p*t| ≤ 2) (hs : |p*s| ≤ 2) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (P : Prop) [Decidable P] :
    |(if P then p*(1+t*s*b)/(p-1) else p*(p-2-(t+s)*a-t*s*b)/(p-1)^2)
      - 1 - (if P then 1/p else 0)| ≤ 12/p^2 := by
  have h : 0 < p := by linarith
  have hm : 0 < p-1 := by linarith
  have hs' : |s| ≤ 1 := by
    rw [abs_mul, abs_of_pos h] at hs
    nlinarith
  by_cases e : P
  · rw [ite_eq_left e, ite_eq_left e, show p*(1+t*s*b)/(p-1)-1-1/p =
        (1+(p*t)*(p*s)*b)/(p*(p-1)) by field_simp; ring,
        abs_div, abs_of_pos (mul_pos h hm)]
    have hu : |1+(p*t)*(p*s)*b| ≤ 5 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul, abs_mul (p*t)]
      calc
        1 + |p*t| * |p*s| * |b| ≤ 1 + 2*2*1 := by gcongr
        _ = 5 := by norm_num
    exact (div_le_div_of_nonneg_right hu (by positivity)).trans
      (by apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; nlinarith)
  · rw [ite_eq_right e, ite_eq_right e, sub_zero, show p*(p-2-(t+s)*a-t*s*b)/(p-1)^2-1 =
        (-1-((p*t+p*s)*a+(p*t)*s*b))/(p-1)^2 by field_simp; ring,
        abs_div, abs_of_pos (by positivity : 0 < (p-1)^2)]
    have hu : |-1-((p*t+p*s)*a+(p*t)*s*b)| ≤ 7 := by
      refine (abs_sub _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
      rw [abs_neg, abs_one, abs_mul, abs_mul ((p*t)*s), abs_mul (p*t)]
      have u : |p*t+p*s| ≤ 4 := (abs_add_le _ _).trans (by linarith)
      calc
        1+(|p*t+p*s| * |a| + |p*t| * |s| * |b|) ≤ 1+(4*1+2*1*1) := by gcongr
        _ = 7 := by norm_num
    exact (div_le_div_of_nonneg_right hu (by positivity)).trans
      (by apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; nlinarith)

theorem Conjectures.Goldbach.Tp18GoodPrimeError : (by
  classical
  exact
    ∀ c d : ℤ, 0 < c → 0 < d → Int.gcd c d = 1 →
    let S := fun (m : ℕ) (a : ℤ) =>
      (((Finset.range m) ×ˢ (Finset.range m)).filter (fun x =>
        Nat.Coprime x.1 m ∧ Int.ModEq (m : ℤ) (c*x.1^2 + d*x.2^2) a)).card
    let w := fun (m : ℕ) (a : ℤ) => if Int.gcd a m = 1 then (S m a : ℚ) else 0
    let R := fun (m : ℕ) (a : ℤ) => w m a / (∑ x ∈ Finset.range m, w m x)
    let G := fun (m : ℕ) (j : Bool) (N : ℤ) =>
      (m : ℚ) * ∑ a ∈ Finset.range m, R m a *
        (if j then R m (N-a) else if Int.gcd (N-a) m = 1 then 1/(Nat.totient m : ℚ) else 0)
    ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ (p : ℤ) ∣ c*d →
    ∀ (j : Bool) (N : ℤ),
      |G p j N - 1 - (if (p : ℤ) ∣ N then 1/(p : ℚ) else 0)| ≤ 12 / (p : ℚ)^2) := by
  intro c d hc hd gcd S w R G p hp h5 hn j N
  letI : Fact p.Prime := ⟨hp⟩
  have H : (5 : ℚ) ≤ p := by exact_mod_cast h5
  have L (x : ℤ) : |(legendreSym p x : ℚ)| ≤ 1 := by
    by_cases hx : (x : ZMod p) = 0
    · rw [(legendreSym.eq_zero_iff p x).mpr hx]
      norm_num
    rcases legendreSym.eq_one_or_neg_one p hx with e | e <;> rw [e] <;> norm_num
  have nd : ¬ (p : ℤ) ∣ d := fun h => hn (dvd_mul_of_dvd_right h c)
  have nc : ¬ (p : ℤ) ∣ c := fun h => hn (dvd_mul_of_dvd_left h d)
  have E := Conjectures.Goldbach.Tp18OddFactor c d hc hd gcd p (by omega) j N
  let t := -(legendreSym p d : ℚ) / ((p : ℚ)-1-legendreSym p (-c*d))
  have ht : |(p : ℚ)*t| ≤ 2 := by
    have h := (abs_le.mp (L (-c*d))).2
    have pos : 0 < (p : ℚ)-1-legendreSym p (-c*d) := by linarith
    unfold t
    rw [abs_mul, abs_div, abs_neg, abs_of_pos pos, abs_of_nonneg (Nat.cast_nonneg p),
      ← mul_div_assoc, div_le_iff₀ pos]
    nlinarith [L d]
  have hs : |(p : ℚ)*(if j then t else 0)| ≤ 2 := by
    split
    · exact ht
    · norm_num
  simp only [ite_eq_right nd, ite_eq_right nc] at E
  unfold G R w S
  rw [E]
  exact factorBound _ t _ _ _ H ht hs (L N) (L (-1)) ((p : ℤ) ∣ N)
