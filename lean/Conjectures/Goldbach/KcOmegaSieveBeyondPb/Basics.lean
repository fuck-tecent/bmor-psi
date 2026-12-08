import Mathlib
import Conjectures.Goldbach.KcOmegaSieveBeyondPb.Hardy
import Conjectures.Goldbach.KcOmegaSieveBeyondPb.Euler

/-! Region F, part 1: basic objects, the sum S_r, the factorisation n = P^h d^2 e and the
combinatorial cover of the counted primes. -/

open Finset

namespace KcSieve
noncomputable section

/-- least prime not dividing b -/
def Pb (b : ℤ) : ℕ := sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}

theorem Pb_mem (b : ℤ) (hb : b ≠ 0) : Nat.Prime (Pb b) ∧ ¬ ((Pb b : ℤ) ∣ b) := by
  have hne : {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}.Nonempty := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (b.natAbs + 1)
    refine ⟨p, hp2, ?_⟩
    intro hdvd
    have h1 : (p : ℤ) ≤ |b| := Int.le_of_dvd (abs_pos.mpr hb) ((dvd_abs _ _).mpr hdvd)
    have h2 : (b.natAbs : ℤ) = |b| := Int.natCast_natAbs b
    omega
  exact Nat.sInf_mem hne

theorem Pb_ge_three (b : ℤ) (hb : b ≠ 0) (he : Even b) : 3 ≤ Pb b := by
  obtain ⟨hp, hnd⟩ := Pb_mem b hb
  have h2 : Pb b ≠ 2 := by
    intro h
    apply hnd
    rw [h]
    exact_mod_cast he.two_dvd
  have := hp.two_le
  omega

theorem Pb_le (b : ℤ) (l : ℕ) (hl : l.Prime) (hlb : ¬ l ∣ b.natAbs) : Pb b ≤ l := by
  apply Nat.sInf_le
  exact ⟨hl, fun h => hlb (Int.natCast_dvd.mp h)⟩

theorem Pb_not_dvd (b : ℤ) (hb : b ≠ 0) : ¬ Pb b ∣ b.natAbs :=
  fun h => (Pb_mem b hb).2 (Int.natCast_dvd.mpr h)

/-- the summand of S_r -/
def tS (P : ℕ) (L2 : ℝ) (m h : ℕ) : ℝ :=
  (if h = 0 then 1 else ((P:ℝ)-1)/((P:ℝ)-2)) * ((P : ℝ)^h)⁻¹ *
    L2^(m-h) / ((Nat.factorial (m-h) : ℝ))

/-- the sum S_r of (1.11) -/
def Sr (P : ℕ) (L2 : ℝ) (r : ℕ) : ℝ :=
  ∑ h ∈ Finset.range (r+1), (if h = 0 then 1 else ((P:ℝ)-1)/((P:ℝ)-2)) * ((P : ℝ)^h)⁻¹ *
    L2^(r-h) / ((Nat.factorial (r-h) : ℝ))

theorem Sr_eq (P : ℕ) (L2 : ℝ) (m : ℕ) : Sr P L2 m = ∑ h ∈ Finset.range (m+1), tS P L2 m h := rfl

theorem g_ge_one (P : ℕ) (hP : 3 ≤ P) : (1:ℝ) ≤ ((P:ℝ)-1)/((P:ℝ)-2) := by
  have h3 : (3:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem tS_nonneg (P : ℕ) (hP : 3 ≤ P) (L2 : ℝ) (hL2 : 0 ≤ L2) (m h : ℕ) : 0 ≤ tS P L2 m h := by
  unfold tS
  have hg := g_ge_one P hP
  have hw : (0:ℝ) ≤ (if h = 0 then 1 else ((P:ℝ)-1)/((P:ℝ)-2)) := by
    split_ifs <;> linarith
  positivity

theorem Sr_nonneg (P : ℕ) (hP : 3 ≤ P) (L2 : ℝ) (hL2 : 0 ≤ L2) (r : ℕ) : 0 ≤ Sr P L2 r := by
  rw [Sr_eq]
  exact Finset.sum_nonneg (fun h _ => tS_nonneg P hP L2 hL2 r h)

theorem Sr_le (P : ℕ) (hP : 3 ≤ P) (L2 : ℝ) (hL2 : 0 ≤ L2) (r : ℕ) :
    Sr P L2 r ≤ ((P:ℝ)-1)/((P:ℝ)-2) * (((P:ℝ)^r)⁻¹ * Real.exp ((P:ℝ) * L2)) := by
  have hg := g_ge_one P hP
  have hPpos : (0:ℝ) < (P:ℝ) := by
    have h3 : (3:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP
    linarith
  have hterm : ∀ h ∈ Finset.range (r+1),
      (if h = 0 then 1 else ((P:ℝ)-1)/((P:ℝ)-2)) * ((P : ℝ)^h)⁻¹ * L2^(r-h) / ((Nat.factorial (r-h) : ℝ))
        ≤ ((P:ℝ)-1)/((P:ℝ)-2) * (((P:ℝ)^r)⁻¹ * (((P:ℝ) * L2)^(r-h) / ((Nat.factorial (r-h) : ℝ)))) := by
    intro h hh
    have hhr : h ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
    have hw : (if h = 0 then 1 else ((P:ℝ)-1)/((P:ℝ)-2)) ≤ ((P:ℝ)-1)/((P:ℝ)-2) := by
      split_ifs <;> linarith
    have hpow : ((P : ℝ)^h)⁻¹ = ((P:ℝ)^r)⁻¹ * (P:ℝ)^(r-h) := by
      have : (P:ℝ)^r = (P:ℝ)^h * (P:ℝ)^(r-h) := by
        rw [← pow_add]
        congr 1
        omega
      rw [this]
      field_simp
    have hrest : (0:ℝ) ≤ ((P : ℝ)^h)⁻¹ * L2^(r-h) / ((Nat.factorial (r-h) : ℝ)) := by positivity
    calc (if h = 0 then 1 else ((P:ℝ)-1)/((P:ℝ)-2)) * ((P : ℝ)^h)⁻¹ * L2^(r-h) / ((Nat.factorial (r-h) : ℝ))
        = (if h = 0 then 1 else ((P:ℝ)-1)/((P:ℝ)-2)) * (((P : ℝ)^h)⁻¹ * L2^(r-h) / ((Nat.factorial (r-h) : ℝ))) := by ring
      _ ≤ ((P:ℝ)-1)/((P:ℝ)-2) * (((P : ℝ)^h)⁻¹ * L2^(r-h) / ((Nat.factorial (r-h) : ℝ))) :=
          mul_le_mul_of_nonneg_right hw hrest
      _ = ((P:ℝ)-1)/((P:ℝ)-2) * (((P:ℝ)^r)⁻¹ * (((P:ℝ) * L2)^(r-h) / ((Nat.factorial (r-h) : ℝ)))) := by
          rw [hpow, mul_pow]
          ring
  have hsum : ∑ h ∈ Finset.range (r+1), ((P:ℝ) * L2)^(r-h) / ((Nat.factorial (r-h) : ℝ))
      = ∑ i ∈ Finset.range (r+1), ((P:ℝ) * L2)^i / ((Nat.factorial i : ℝ)) := by
    have := Finset.sum_range_reflect (fun i => ((P:ℝ) * L2)^i / ((Nat.factorial i : ℝ))) (r+1)
    simpa using this
  have hexp : ∑ i ∈ Finset.range (r+1), ((P:ℝ) * L2)^i / ((Nat.factorial i : ℝ)) ≤ Real.exp ((P:ℝ) * L2) :=
    Real.sum_le_exp_of_nonneg (by positivity) (r+1)
  have hgpos : (0:ℝ) ≤ ((P:ℝ)-1)/((P:ℝ)-2) := by linarith
  calc Sr P L2 r ≤ ∑ h ∈ Finset.range (r+1),
        ((P:ℝ)-1)/((P:ℝ)-2) * (((P:ℝ)^r)⁻¹ * (((P:ℝ) * L2)^(r-h) / ((Nat.factorial (r-h) : ℝ)))) :=
        Finset.sum_le_sum hterm
    _ = ((P:ℝ)-1)/((P:ℝ)-2) * (((P:ℝ)^r)⁻¹ *
          ∑ h ∈ Finset.range (r+1), ((P:ℝ) * L2)^(r-h) / ((Nat.factorial (r-h) : ℝ))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ((P:ℝ)-1)/((P:ℝ)-2) * (((P:ℝ)^r)⁻¹ * Real.exp ((P:ℝ) * L2)) := by
        rw [hsum]
        apply mul_le_mul_of_nonneg_left _ hgpos
        apply mul_le_mul_of_nonneg_left hexp
        positivity

/-- inequality (b) -/
theorem partB (P : ℕ) (hP : 3 ≤ P) (L : ℝ) (hL : 1 < L) (r : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (x / L^2) * Sr P (Real.log L) r ≤ ((P:ℝ)-1)/((P:ℝ)-2) * x * L^(P-2) / (P:ℝ)^r := by
  have hL0 : 0 < L := by linarith
  have hL2 : 0 ≤ Real.log L := Real.log_nonneg hL.le
  have h1 := Sr_le P hP (Real.log L) hL2 r
  have hexp : Real.exp ((P:ℝ) * Real.log L) = L^(P-2) * L^2 := by
    rw [Real.exp_nat_mul, Real.exp_log hL0, ← pow_add]
    congr 1
    omega
  rw [hexp] at h1
  have hxL : 0 ≤ x / L^2 := by positivity
  calc (x / L^2) * Sr P (Real.log L) r
      ≤ (x / L^2) * (((P:ℝ)-1)/((P:ℝ)-2) * (((P:ℝ)^r)⁻¹ * (L^(P-2) * L^2))) :=
        mul_le_mul_of_nonneg_left h1 hxL
    _ = ((P:ℝ)-1)/((P:ℝ)-2) * x * L^(P-2) / (P:ℝ)^r := by
        field_simp

theorem Sr_succ (P : ℕ) (hP : 3 ≤ P) (L2 : ℝ) (hL2 : 0 ≤ L2) (m : ℕ) :
    Sr P L2 m ≤ (P:ℝ) * Sr P L2 (m+1) := by
  have hg := g_ge_one P hP
  have hPpos : (0:ℝ) < (P:ℝ) := by
    have h3 : (3:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP
    linarith
  rw [Sr_eq, Sr_eq, Finset.sum_range_succ' _ (m+1)]
  have h0 : 0 ≤ tS P L2 (m+1) 0 := tS_nonneg P hP L2 hL2 _ _
  have hterm : ∀ h ∈ Finset.range (m+1), tS P L2 m h ≤ (P:ℝ) * tS P L2 (m+1) (h+1) := by
    intro h _
    unfold tS
    rw [if_neg (Nat.succ_ne_zero h), Nat.add_sub_add_right]
    have hw : (if h = 0 then 1 else ((P:ℝ)-1)/((P:ℝ)-2)) ≤ ((P:ℝ)-1)/((P:ℝ)-2) := by
      split_ifs <;> linarith
    have hrest : (0:ℝ) ≤ ((P : ℝ)^h)⁻¹ * L2^(m-h) / ((Nat.factorial (m-h) : ℝ)) := by positivity
    calc (if h = 0 then 1 else ((P:ℝ)-1)/((P:ℝ)-2)) * ((P : ℝ)^h)⁻¹ * L2^(m-h) /
          ((Nat.factorial (m-h) : ℝ))
        = (if h = 0 then 1 else ((P:ℝ)-1)/((P:ℝ)-2)) *
            (((P : ℝ)^h)⁻¹ * L2^(m-h) / ((Nat.factorial (m-h) : ℝ))) := by ring
      _ ≤ ((P:ℝ)-1)/((P:ℝ)-2) * (((P : ℝ)^h)⁻¹ * L2^(m-h) / ((Nat.factorial (m-h) : ℝ))) :=
          mul_le_mul_of_nonneg_right hw hrest
      _ = (P:ℝ) * (((P:ℝ)-1)/((P:ℝ)-2) * ((P : ℝ)^(h+1))⁻¹ * L2^(m-h) /
            ((Nat.factorial (m-h) : ℝ))) := by
          rw [pow_succ]
          field_simp
  calc ∑ h ∈ Finset.range (m+1), tS P L2 m h
      ≤ ∑ h ∈ Finset.range (m+1), (P:ℝ) * tS P L2 (m+1) (h+1) := Finset.sum_le_sum hterm
    _ = (P:ℝ) * ∑ h ∈ Finset.range (m+1), tS P L2 (m+1) (h+1) := by rw [Finset.mul_sum]
    _ ≤ (P:ℝ) * (∑ h ∈ Finset.range (m+1), tS P L2 (m+1) (h+1) + tS P L2 (m+1) 0) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h0) hPpos.le

theorem Sr_shift (P : ℕ) (hP : 3 ≤ P) (L2 : ℝ) (hL2 : 0 ≤ L2) (i m : ℕ) :
    Sr P L2 m ≤ (P:ℝ)^i * Sr P L2 (m+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := Sr_succ P hP L2 hL2 (m+i)
    have hPi : (0:ℝ) ≤ (P:ℝ)^i := by positivity
    calc Sr P L2 m ≤ (P:ℝ)^i * Sr P L2 (m+i) := ih
      _ ≤ (P:ℝ)^i * ((P:ℝ) * Sr P L2 (m+i+1)) := mul_le_mul_of_nonneg_left h1 hPi
      _ = (P:ℝ)^(i+1) * Sr P L2 (m+(i+1)) := by
          rw [pow_succ, Nat.add_assoc]
          ring

theorem Sr_ge (P : ℕ) (hP : 3 ≤ P) (L2 : ℝ) (hL2 : 0 ≤ L2) (r : ℕ) :
    ((P:ℝ)^r)⁻¹ ≤ Sr P L2 r := by
  have hg := g_ge_one P hP
  have h1 : tS P L2 r r ≤ Sr P L2 r := by
    rw [Sr_eq]
    exact Finset.single_le_sum (fun h _ => tS_nonneg P hP L2 hL2 r h)
      (Finset.mem_range.mpr (Nat.lt_succ_self r))
  have h2 : ((P:ℝ)^r)⁻¹ ≤ tS P L2 r r := by
    unfold tS
    rw [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    have hw : (1:ℝ) ≤ (if r = 0 then 1 else ((P:ℝ)-1)/((P:ℝ)-2)) := by
      split_ifs <;> linarith
    have hinv : (0:ℝ) ≤ ((P:ℝ)^r)⁻¹ := by positivity
    calc ((P:ℝ)^r)⁻¹ = 1 * ((P:ℝ)^r)⁻¹ := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hw hinv
  exact h2.trans h1

theorem pow_shift (L2 c C : ℝ) (hL2 : 0 < L2) (hc : 0 ≤ c) (m : ℕ) (hm : (m:ℝ) ≤ C * L2) :
    (L2 + c)^m ≤ Real.exp (c * C) * L2^m := by
  have h1 : L2 + c ≤ L2 * Real.exp (c / L2) := by
    have h2 := Real.add_one_le_exp (c / L2)
    have h3 : L2 * (c / L2 + 1) ≤ L2 * Real.exp (c / L2) := mul_le_mul_of_nonneg_left h2 hL2.le
    have e : L2 * (c / L2 + 1) = L2 + c := by
      field_simp
      ring
    linarith
  calc (L2 + c)^m ≤ (L2 * Real.exp (c / L2))^m := pow_le_pow_left₀ (by linarith) h1 m
    _ = L2^m * Real.exp ((m:ℝ) * (c / L2)) := by rw [mul_pow, ← Real.exp_nat_mul]
    _ ≤ L2^m * Real.exp (c * C) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hL2.le m)
        apply Real.exp_le_exp.mpr
        rw [← mul_div_assoc, div_le_iff₀ hL2]
        nlinarith
    _ = _ := mul_comm _ _

theorem singular_sq (d : ℕ) (hd : d ≠ 0) :
    CentralSelberg.singular (d * d) = CentralSelberg.singular d := by
  unfold CentralSelberg.singular
  rw [Nat.primeFactors_mul hd hd, Finset.union_self]

theorem singular_prime_pow_le (P h : ℕ) (hP : P.Prime) (h3 : 3 ≤ P) :
    CentralSelberg.singular (P^h) ≤ (if h = 0 then 1 else ((P:ℝ)-1)/((P:ℝ)-2)) := by
  rcases Nat.eq_zero_or_pos h with h0 | h0
  · subst h0
    simp [CentralSelberg.singular]
  · rw [if_neg h0.ne']
    unfold CentralSelberg.singular
    rw [Nat.primeFactors_prime_pow h0.ne' hP, Finset.filter_singleton,
      if_pos (by omega : 2 < P), Finset.prod_singleton]
    have h3r : (3:ℝ) ≤ (P:ℝ) := by exact_mod_cast h3
    have hpos : (0:ℝ) < (P:ℝ) - 2 := by linarith
    apply le_of_eq
    field_simp
    ring

theorem card_primeFactors_le (d : ℕ) : d.primeFactors.card ≤ ArithmeticFunction.cardFactors d := by
  rw [ArithmeticFunction.cardFactors_apply]
  exact List.toFinset_card_le _

theorem singular_le_pow (Q d : ℕ) (hQ : 3 ≤ Q) (hd : ∀ p ∈ d.primeFactors, Q < p) :
    CentralSelberg.singular d ≤ ((Q:ℝ)/((Q:ℝ)-1))^(ArithmeticFunction.cardFactors d) := by
  unfold CentralSelberg.singular
  have hQr : (3:ℝ) ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hc1 : (1:ℝ) ≤ (Q:ℝ)/((Q:ℝ)-1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  calc ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 + 1/((p:ℝ)-2))
      ≤ ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((Q:ℝ)/((Q:ℝ)-1)) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          have hpQ := hd p (Finset.mem_filter.mp hp).1
          have hpr : (Q:ℝ) + 1 ≤ (p:ℝ) := by exact_mod_cast hpQ
          have : (0:ℝ) ≤ 1/((p:ℝ)-2) := div_nonneg zero_le_one (by linarith)
          linarith
        · intro p hp
          have hpQ := hd p (Finset.mem_filter.mp hp).1
          have hpr : (Q:ℝ) + 1 ≤ (p:ℝ) := by exact_mod_cast hpQ
          have hQ1 : (Q:ℝ) - 1 ≠ 0 := by
            intro h0
            linarith
          have e : (Q:ℝ)/((Q:ℝ)-1) = 1 + 1/((Q:ℝ)-1) := by
            rw [div_eq_iff hQ1, add_mul, one_mul, one_div, inv_mul_cancel₀ hQ1]
            ring
          rw [e]
          have : 1/((p:ℝ)-2) ≤ 1/((Q:ℝ)-1) :=
            one_div_le_one_div_of_le (by linarith) (by linarith)
          linarith
    _ = ((Q:ℝ)/((Q:ℝ)-1))^((d.primeFactors.filter (fun p => 2 < p)).card) :=
        Finset.prod_const _
    _ ≤ ((Q:ℝ)/((Q:ℝ)-1))^(ArithmeticFunction.cardFactors d) := by
        apply pow_le_pow_right₀ hc1
        exact (Finset.card_filter_le _ _).trans (card_primeFactors_le d)

theorem decomp (P n : ℕ) (hP : P.Prime) (hn : n ≠ 0) :
    ∃ h d e : ℕ, n = P^h * (d * d) * e ∧ Squarefree e ∧ ¬ P ∣ d := by
  obtain ⟨h, m, hPm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn P hP.ne_one
  obtain ⟨d, e, hde, hsq⟩ := exists_sq_mul_squarefree m
  refine ⟨h, d, e, ?_, hsq, ?_⟩
  · rw [hnm, ← hde]
    ring
  · intro hd
    apply hPm
    rw [← hde]
    exact Dvd.dvd.mul_right (Dvd.dvd.pow hd two_ne_zero) e

/-- the counted primes -/
def Aset (b : ℤ) (x r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (x+1)).filter (fun p => Nat.Prime p ∧
    ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = r + 1)

/-- the counted primes whose shifted value is P^h d^2 e with e squarefree -/
def Bset (b : ℤ) (x r h d : ℕ) : Finset ℕ := by
  classical
  exact (Aset b x r).filter (fun p => b.natAbs < p ∧ ∃ e : ℕ, Squarefree e ∧
    Int.natAbs ((p:ℤ)-b) = (Pb b)^h * (d*d) * e)

theorem B_spec (b : ℤ) (hb0 : b ≠ 0) (x r h d p : ℕ) (hd : d ≠ 0)
    (hp : p ∈ Bset b x r h d) :
    p.Prime ∧ ∃ e : ℕ, Squarefree e ∧ e ≠ 0 ∧
      (Pb b)^h * (d*d) * e = Int.natAbs ((p:ℤ)-b) ∧
      (((Pb b)^h * (d*d) * e : ℕ) : ℤ) = (p:ℤ) - b ∧
      (Pb b)^h * (d*d) * e ≤ x + b.natAbs ∧
      Nat.Coprime ((Pb b)^h * (d*d) * e) b.natAbs ∧
      h + 2 * ArithmeticFunction.cardFactors d + ArithmeticFunction.cardFactors e = r + 1 := by
  classical
  unfold Bset Aset at hp
  obtain ⟨hpA, hβp, e, hesq, hn⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpx, hpP, hΩ⟩ := Finset.mem_filter.mp hpA
  have hpx' : p < x + 1 := Finset.mem_range.mp hpx
  have hβ0 : 0 < b.natAbs := Int.natAbs_pos.mpr hb0
  have hPpos : 0 < Pb b := (Pb_mem b hb0).1.pos
  have hn0 : Int.natAbs ((p:ℤ)-b) ≠ 0 := by omega
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hn
    exact hn0 hn
  have hnz : ((Int.natAbs ((p:ℤ)-b) : ℕ) : ℤ) = (p:ℤ) - b := by omega
  have hnle : Int.natAbs ((p:ℤ)-b) ≤ x + b.natAbs := by omega
  have hcop : Nat.Coprime (Int.natAbs ((p:ℤ)-b)) b.natAbs := by
    by_contra hc
    obtain ⟨q, hq, hqn, hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have h1 : (q:ℤ) ∣ (p:ℤ) - b := Int.natCast_dvd.mpr hqn
    have h2 : (q:ℤ) ∣ b := Int.natCast_dvd.mpr hqb
    have h3 : (q:ℤ) ∣ (p:ℤ) := by
      have h4 := dvd_add h1 h2
      rwa [sub_add_cancel] at h4
    have h5 : q ∣ p := Int.natCast_dvd_natCast.mp h3
    have h6 : q = p := (Nat.prime_dvd_prime_iff_eq hq hpP).mp h5
    rw [h6] at hqb
    have h7 := Nat.le_of_dvd hβ0 hqb
    omega
  have hΩ2 : ArithmeticFunction.cardFactors ((Pb b)^h * (d*d) * e) =
      h + 2 * ArithmeticFunction.cardFactors d + ArithmeticFunction.cardFactors e := by
    have hd2 : d * d ≠ 0 := Nat.mul_ne_zero hd hd
    have hPh : (Pb b)^h ≠ 0 := (pow_pos hPpos h).ne'
    rw [ArithmeticFunction.cardFactors_mul (Nat.mul_ne_zero hPh hd2) he0,
      ArithmeticFunction.cardFactors_mul hPh hd2,
      ArithmeticFunction.cardFactors_mul hd hd,
      ArithmeticFunction.cardFactors_apply_prime_pow (Pb_mem b hb0).1]
    ring
  refine ⟨hpP, e, hesq, he0, hn.symm, ?_, ?_, ?_, ?_⟩
  · rw [← hn]
    exact hnz
  · rw [← hn]
    exact hnle
  · rw [← hn]
    exact hcop
  · rw [← hΩ2, ← hn]
    exact hΩ

theorem B_main (b : ℤ) (hb0 : b ≠ 0) (x r h d : ℕ) (hd : d ≠ 0)
    (hle : h + 2 * ArithmeticFunction.cardFactors d ≤ r) :
    (Bset b x r h d).card ≤
      (Nf b ((Pb b)^h * (d*d)) (r - h - 2 * ArithmeticFunction.cardFactors d + 1)
        ((x + b.natAbs) / ((Pb b)^h * (d*d)))).card := by
  have hapos : 0 < (Pb b)^h * (d*d) :=
    Nat.mul_pos (pow_pos (Pb_mem b hb0).1.pos h)
      (Nat.mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero hd))
  apply Finset.card_le_card_of_injOn
    (fun p : ℕ => Int.natAbs ((p:ℤ)-b) / ((Pb b)^h * (d*d)))
  · intro p hp
    obtain ⟨hpP, e, hesq, he0, hn, hnz, hnle, hncop, hΩ⟩ :=
      B_spec b hb0 x r h d p hd (Finset.mem_coe.mp hp)
    have hdiv : Int.natAbs ((p:ℤ)-b) / ((Pb b)^h * (d*d)) = e := by
      rw [← hn]
      exact Nat.mul_div_cancel_left e hapos
    rw [Finset.mem_coe]
    change Int.natAbs ((p:ℤ)-b) / ((Pb b)^h * (d*d)) ∈ Nf b ((Pb b)^h * (d*d))
      (r - h - 2 * ArithmeticFunction.cardFactors d + 1) ((x + b.natAbs) / ((Pb b)^h * (d*d)))
    rw [hdiv]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero he0, ?_⟩,
      hesq, ?_, ?_, ?_⟩
    · rw [Nat.le_div_iff_mul_le hapos, Nat.mul_comm]
      exact hnle
    · have h1 : e.primeFactors.card = ArithmeticFunction.cardFactors e := by
        rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
        exact (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree he0).mpr hesq
      omega
    · exact Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl) hncop
    · have e1 : (((Pb b)^h * (d*d) : ℕ) : ℤ) * (e:ℤ) + b = (p:ℤ) := by
        have h2 := hnz
        push_cast at h2 ⊢
        linarith
      rw [e1, Int.natAbs_natCast]
      exact hpP
  · intro p1 hp1 p2 hp2 heq
    obtain ⟨-, e1, -, -, hn1, hnz1, -, -, -⟩ :=
      B_spec b hb0 x r h d p1 hd (Finset.mem_coe.mp hp1)
    obtain ⟨-, e2, -, -, hn2, hnz2, -, -, -⟩ :=
      B_spec b hb0 x r h d p2 hd (Finset.mem_coe.mp hp2)
    have heq' : Int.natAbs ((p1:ℤ)-b) / ((Pb b)^h * (d*d)) =
        Int.natAbs ((p2:ℤ)-b) / ((Pb b)^h * (d*d)) := heq
    rw [← hn1, ← hn2, Nat.mul_div_cancel_left e1 hapos, Nat.mul_div_cancel_left e2 hapos] at heq'
    rw [heq'] at hnz1
    have h3 : (p1:ℤ) - b = (p2:ℤ) - b := by rw [← hnz1, ← hnz2]
    omega

theorem B_one (b : ℤ) (hb0 : b ≠ 0) (x r h d : ℕ) (hd : d ≠ 0)
    (hlt : r < h + 2 * ArithmeticFunction.cardFactors d) :
    (Bset b x r h d).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p1 hp1 p2 hp2
  obtain ⟨-, e1, -, he1, hn1, hnz1, -, -, hΩ1⟩ := B_spec b hb0 x r h d p1 hd hp1
  obtain ⟨-, e2, -, he2, hn2, hnz2, -, -, hΩ2⟩ := B_spec b hb0 x r h d p2 hd hp2
  have h1 : ArithmeticFunction.cardFactors e1 = 0 := by omega
  have h2 : ArithmeticFunction.cardFactors e2 = 0 := by omega
  have e1eq : e1 = 1 := by
    rcases ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp h1 with h3 | h3
    · exact absurd h3 he1
    · exact h3
  have e2eq : e2 = 1 := by
    rcases ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp h2 with h3 | h3
    · exact absurd h3 he2
    · exact h3
  rw [e1eq] at hnz1
  rw [e2eq] at hnz2
  have h3 : (p1:ℤ) - b = (p2:ℤ) - b := by rw [← hnz1, ← hnz2]
  omega

theorem B_triv (b : ℤ) (hb0 : b ≠ 0) (x r h d : ℕ) (hd : d ≠ 0) :
    (Bset b x r h d).card ≤ (x + b.natAbs) / (d*d) := by
  have hd2 : 0 < d * d := Nat.mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero hd)
  have hPpos : 0 < (Pb b)^h := pow_pos (Pb_mem b hb0).1.pos h
  have hcard : (Finset.Icc 1 ((x + b.natAbs) / (d*d))).card = (x + b.natAbs) / (d*d) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun p : ℕ => Int.natAbs ((p:ℤ)-b) / (d*d))
  · intro p hp
    obtain ⟨hpP, e, hesq, he0, hn, hnz, hnle, hncop, hΩ⟩ :=
      B_spec b hb0 x r h d p hd (Finset.mem_coe.mp hp)
    have hdiv : Int.natAbs ((p:ℤ)-b) / (d*d) = (Pb b)^h * e := by
      rw [← hn]
      have e3 : (Pb b)^h * (d*d) * e = (d*d) * ((Pb b)^h * e) := by ring
      rw [e3]
      exact Nat.mul_div_cancel_left _ hd2
    rw [Finset.mem_coe]
    change Int.natAbs ((p:ℤ)-b) / (d*d) ∈ Finset.Icc 1 ((x + b.natAbs) / (d*d))
    rw [Finset.mem_Icc]
    constructor
    · rw [hdiv]
      exact Nat.mul_pos hPpos (Nat.pos_of_ne_zero he0)
    · apply Nat.div_le_div_right
      rw [← hn]
      exact hnle
  · intro p1 hp1 p2 hp2 heq
    obtain ⟨-, e1, -, -, hn1, hnz1, -, -, -⟩ :=
      B_spec b hb0 x r h d p1 hd (Finset.mem_coe.mp hp1)
    obtain ⟨-, e2, -, -, hn2, hnz2, -, -, -⟩ :=
      B_spec b hb0 x r h d p2 hd (Finset.mem_coe.mp hp2)
    have heq' : Int.natAbs ((p1:ℤ)-b) / (d*d) = Int.natAbs ((p2:ℤ)-b) / (d*d) := heq
    have hd1 : d * d ∣ Int.natAbs ((p1:ℤ)-b) := by
      rw [← hn1]
      exact Dvd.dvd.mul_right (Dvd.intro_left _ rfl) e1
    have hd2' : d * d ∣ Int.natAbs ((p2:ℤ)-b) := by
      rw [← hn2]
      exact Dvd.dvd.mul_right (Dvd.intro_left _ rfl) e2
    have h3 : Int.natAbs ((p1:ℤ)-b) = Int.natAbs ((p2:ℤ)-b) := by
      calc Int.natAbs ((p1:ℤ)-b) = Int.natAbs ((p1:ℤ)-b) / (d*d) * (d*d) :=
            (Nat.div_mul_cancel hd1).symm
        _ = Int.natAbs ((p2:ℤ)-b) / (d*d) * (d*d) := by rw [heq']
        _ = Int.natAbs ((p2:ℤ)-b) := Nat.div_mul_cancel hd2'
    have h4 : (p1:ℤ) - b = (p2:ℤ) - b := by
      rw [← hnz1, ← hnz2, hn1, hn2, h3]
    omega

/-- the admissible square parts d -/
def Dset (b : ℤ) (x : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (x + b.natAbs)).filter
    (fun d : ℕ => Nat.Coprime d b.natAbs ∧ ∀ p ∈ d.primeFactors, Pb b < p)

theorem cover (b : ℤ) (hb0 : b ≠ 0) (x r : ℕ) :
    (Aset b x r).card ≤ (b.natAbs + 1) +
      ∑ h ∈ Finset.range (r+2), ∑ d ∈ Dset b x, (Bset b x r h d).card := by
  classical
  have hβ0 : 0 < b.natAbs := Int.natAbs_pos.mpr hb0
  have hPp := (Pb_mem b hb0).1
  have hsub : Aset b x r ⊆ Finset.range (b.natAbs + 1) ∪
      (Finset.range (r+2) ×ˢ Dset b x).biUnion (fun hd => Bset b x r hd.1 hd.2) := by
    intro p hp
    have hp' := hp
    unfold Aset at hp'
    obtain ⟨hpx, hpP, hΩ⟩ := Finset.mem_filter.mp hp'
    have hpx' : p < x + 1 := Finset.mem_range.mp hpx
    by_cases hpβ : p ≤ b.natAbs
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    · apply Finset.mem_union_right
      have hβp : b.natAbs < p := not_le.mp hpβ
      have hn0 : Int.natAbs ((p:ℤ)-b) ≠ 0 := by omega
      obtain ⟨h, d, e, hn, hesq, hPd⟩ := decomp (Pb b) _ hPp hn0
      have hd0 : d ≠ 0 := by
        intro h0
        rw [h0] at hn
        simp at hn
        omega
      have hpB : p ∈ Bset b x r h d := by
        unfold Bset
        exact Finset.mem_filter.mpr ⟨hp, hβp, e, hesq, hn⟩
      obtain ⟨-, e', -, he0', hn', -, hnle', hncop', hΩ'⟩ := B_spec b hb0 x r h d p hd0 hpB
      rw [Finset.mem_biUnion]
      refine ⟨(h, d), ?_, hpB⟩
      rw [Finset.mem_product]
      constructor
      · rw [Finset.mem_range]
        omega
      · unfold Dset
        have hdn : d ∣ (Pb b)^h * (d*d) * e' :=
          Dvd.dvd.mul_right (Dvd.dvd.mul_left (Dvd.intro_left d rfl) _) e'
        have hne : (Pb b)^h * (d*d) * e' ≠ 0 := by
          rw [hn']
          exact hn0
        have hdcop : Nat.Coprime d b.natAbs := Nat.Coprime.coprime_dvd_left hdn hncop'
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0, ?_⟩, hdcop, ?_⟩
        · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdn).trans hnle'
        · intro q hq
          have hqP := Nat.prime_of_mem_primeFactors hq
          have hqd := Nat.dvd_of_mem_primeFactors hq
          have hqb : ¬ q ∣ b.natAbs := by
            intro hqb
            have h1 : q ∣ Nat.gcd d b.natAbs := Nat.dvd_gcd hqd hqb
            rw [hdcop] at h1
            exact hqP.one_lt.ne' (Nat.dvd_one.mp h1)
          have h2 := Pb_le b q hqP hqb
          rcases Nat.eq_or_lt_of_le h2 with h3 | h3
          · exfalso
            apply hPd
            rw [h3]
            exact hqd
          · exact h3
  calc (Aset b x r).card ≤ (Finset.range (b.natAbs + 1) ∪
        (Finset.range (r+2) ×ˢ Dset b x).biUnion (fun hd => Bset b x r hd.1 hd.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (b.natAbs + 1)).card +
        ((Finset.range (r+2) ×ˢ Dset b x).biUnion (fun hd => Bset b x r hd.1 hd.2)).card :=
        Finset.card_union_le _ _
    _ ≤ (b.natAbs + 1) + ∑ hd ∈ Finset.range (r+2) ×ˢ Dset b x, (Bset b x r hd.1 hd.2).card := by
        rw [Finset.card_range]
        exact Nat.add_le_add_left Finset.card_biUnion_le _
    _ = _ := by rw [Finset.sum_product]

end
end KcSieve
