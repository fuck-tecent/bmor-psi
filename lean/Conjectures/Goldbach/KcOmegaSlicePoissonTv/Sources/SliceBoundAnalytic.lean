import Mathlib
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SliceBoundHardy
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SieveBeyondPbSieve

-- Source: KcOmegaSliceBound.Basics by aaronzhu-dev.
section
open Finset

namespace KcSieve
noncomputable section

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

def tS (P : ℕ) (L2 : ℝ) (m h : ℕ) : ℝ :=
  (if h = 0 then 1 else ((P:ℝ)-1)/((P:ℝ)-2)) * ((P : ℝ)^h)⁻¹ *
    L2^(m-h) / ((Nat.factorial (m-h) : ℝ))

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

def Aset (b : ℤ) (x r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (x+1)).filter (fun p => Nat.Prime p ∧
    ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = r + 1)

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

end

-- Source: KcOmegaSliceBound.Analytic by aaronzhu-dev.
section
open Finset

namespace KcSieve
noncomputable section

theorem big (β P : ℕ) (hP : 3 ≤ P) (C : ℝ) (hC : 1 ≤ C) :
    ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x → β + 16 ≤ x ∧ ∀ r : ℕ, (r:ℝ) ≤ C * Real.log (Real.log x) →
      8 * ((β:ℝ)+1) * (C+2) * (Real.log x)^4 * ((P:ℝ)^r)^2 ≤
        ((Nat.sqrt (Nat.sqrt x) : ℕ) : ℝ) := by
  have hPr : (3:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP
  have hPpos : (0:ℝ) < (P:ℝ) := by linarith
  have hlogP : 0 ≤ Real.log (P:ℝ) := Real.log_nonneg (by linarith)
  have hβn : (0:ℝ) ≤ (β:ℝ) := Nat.cast_nonneg β
  have hκ4 : (4:ℝ) ≤ 4 + 2 * C * Real.log P := by
    have : 0 ≤ 2 * C * Real.log P := by positivity
    linarith
  have hG1 : (16:ℝ) ≤ 16 * ((β:ℝ)+1) * (C+2) := by nlinarith
  have h16 := log_sixteen_gt
  have hA0 : Real.log 16 ≤ Real.log (16 * ((β:ℝ)+1) * (C+2)) :=
    Real.log_le_log (by norm_num) hG1
  have h8κ : (0:ℝ) < 8 * (4 + 2 * C * Real.log P) := by linarith
  have hlog8κ : 0 ≤ Real.log (8 * (4 + 2 * C * Real.log P)) := Real.log_nonneg (by linarith)
  refine ⟨⌈Real.exp (8 * (Real.log (16 * ((β:ℝ)+1) * (C+2)) +
    (4 + 2 * C * Real.log P) * Real.log (8 * (4 + 2 * C * Real.log P))))⌉₊ + β + 16, ?_⟩
  intro x hx
  refine ⟨by omega, ?_⟩
  intro r hr
  have hxe : Real.exp (8 * (Real.log (16 * ((β:ℝ)+1) * (C+2)) +
      (4 + 2 * C * Real.log P) * Real.log (8 * (4 + 2 * C * Real.log P)))) ≤ (x:ℝ) := by
    have h1 := Nat.le_ceil (Real.exp (8 * (Real.log (16 * ((β:ℝ)+1) * (C+2)) +
      (4 + 2 * C * Real.log P) * Real.log (8 * (4 + 2 * C * Real.log P)))))
    have h2 : ((⌈Real.exp (8 * (Real.log (16 * ((β:ℝ)+1) * (C+2)) +
      (4 + 2 * C * Real.log P) * Real.log (8 * (4 + 2 * C * Real.log P))))⌉₊ : ℕ) : ℝ) ≤
        (x:ℝ) := by
      exact_mod_cast (by omega : ⌈Real.exp (8 * (Real.log (16 * ((β:ℝ)+1) * (C+2)) +
        (4 + 2 * C * Real.log P) * Real.log (8 * (4 + 2 * C * Real.log P))))⌉₊ ≤ x)
    linarith
  have hxpos : (0:ℝ) < (x:ℝ) := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hL : 8 * (Real.log (16 * ((β:ℝ)+1) * (C+2)) +
      (4 + 2 * C * Real.log P) * Real.log (8 * (4 + 2 * C * Real.log P))) ≤ Real.log x :=
    (Real.le_log_iff_exp_le hxpos).mpr hxe
  have hκlog : 0 ≤ (4 + 2 * C * Real.log P) * Real.log (8 * (4 + 2 * C * Real.log P)) :=
    mul_nonneg (by linarith) hlog8κ
  have hL16 : (16:ℝ) ≤ Real.log x := by linarith
  have hLpos : 0 < Real.log (x:ℝ) := by linarith
  have hlogL : Real.log (Real.log x) ≤ Real.log x / (8 * (4 + 2 * C * Real.log P)) +
      Real.log (8 * (4 + 2 * C * Real.log P)) - 1 := by
    have h3 := Real.log_le_sub_one_of_pos (div_pos hLpos h8κ)
    rw [Real.log_div hLpos.ne' h8κ.ne'] at h3
    linarith
  have hkey : Real.log (16 * ((β:ℝ)+1) * (C+2)) + 4 * Real.log (Real.log x) +
      2 * (r:ℝ) * Real.log P ≤ Real.log x / 4 := by
    have h1 : 2 * (r:ℝ) * Real.log P ≤ 2 * (C * Real.log (Real.log x)) * Real.log P := by
      apply mul_le_mul_of_nonneg_right _ hlogP
      linarith
    have h2 : (4 + 2 * C * Real.log P) * Real.log (Real.log x) ≤
        Real.log x / 8 + (4 + 2 * C * Real.log P) * Real.log (8 * (4 + 2 * C * Real.log P)) -
          (4 + 2 * C * Real.log P) := by
      have h3 := mul_le_mul_of_nonneg_left hlogL (by linarith : (0:ℝ) ≤ 4 + 2 * C * Real.log P)
      have e : (4 + 2 * C * Real.log P) * (Real.log x / (8 * (4 + 2 * C * Real.log P)) +
          Real.log (8 * (4 + 2 * C * Real.log P)) - 1) =
          Real.log x / 8 + (4 + 2 * C * Real.log P) * Real.log (8 * (4 + 2 * C * Real.log P)) -
            (4 + 2 * C * Real.log P) := by
        field_simp
      linarith
    have e2 : 4 * Real.log (Real.log x) + 2 * (C * Real.log (Real.log x)) * Real.log P =
        (4 + 2 * C * Real.log P) * Real.log (Real.log x) := by ring
    linarith
  have hexp : 16 * ((β:ℝ)+1) * (C+2) * (Real.log x)^4 * ((P:ℝ)^r)^2 ≤
      Real.exp (Real.log x / 4) := by
    have e1 : 16 * ((β:ℝ)+1) * (C+2) = Real.exp (Real.log (16 * ((β:ℝ)+1) * (C+2))) := by
      rw [Real.exp_log (by linarith)]
    have e2 : (Real.log x)^4 = Real.exp (4 * Real.log (Real.log x)) := by
      have e4 : (4:ℝ) * Real.log (Real.log x) = ((4:ℕ):ℝ) * Real.log (Real.log x) := by
        norm_num
      rw [e4, Real.exp_nat_mul, Real.exp_log hLpos]
    have e3 : ((P:ℝ)^r)^2 = Real.exp (2 * (r:ℝ) * Real.log P) := by
      have e5 : 2 * (r:ℝ) * Real.log P = ((r * 2 : ℕ):ℝ) * Real.log P := by
        push_cast
        ring
      rw [← pow_mul, e5, Real.exp_nat_mul, Real.exp_log hPpos]
    rw [e1, e2, e3, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hkey
  have hT1 : Real.exp (Real.log x / 4) < ((Nat.sqrt (Nat.sqrt x) : ℕ) : ℝ) + 1 := by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : (((Nat.sqrt (Nat.sqrt x) : ℕ) : ℝ) + 1)^4 ≤ (Real.exp (Real.log x / 4))^4 :=
      pow_le_pow_left₀ (by positivity) hcon 4
    have h2 : (Real.exp (Real.log x / 4))^4 = (x:ℝ) := by
      rw [← Real.exp_nat_mul]
      have e6 : ((4:ℕ):ℝ) * (Real.log x / 4) = Real.log x := by
        push_cast
        ring
      rw [e6, Real.exp_log hxpos]
    have h3 : x < (Nat.sqrt (Nat.sqrt x) + 1)^4 := by
      have a1 := Nat.lt_succ_sqrt' x
      have a2 := Nat.lt_succ_sqrt' (Nat.sqrt x)
      have a3 : (Nat.sqrt x).succ ≤ (Nat.sqrt (Nat.sqrt x) + 1)^2 := a2
      calc x < (Nat.sqrt x).succ ^ 2 := a1
        _ ≤ ((Nat.sqrt (Nat.sqrt x) + 1)^2)^2 := Nat.pow_le_pow_left a3 2
        _ = (Nat.sqrt (Nat.sqrt x) + 1)^4 := by ring
    have h3r : (x:ℝ) < (((Nat.sqrt (Nat.sqrt x) : ℕ) : ℝ) + 1)^4 := by exact_mod_cast h3
    linarith
  have hGL : (16:ℝ) ≤ 16 * ((β:ℝ)+1) * (C+2) * (Real.log x)^4 * ((P:ℝ)^r)^2 := by
    have hL4 : (1:ℝ) ≤ (Real.log x)^4 := one_le_pow₀ (by linarith)
    have hPr1 : (1:ℝ) ≤ ((P:ℝ)^r)^2 := one_le_pow₀ (one_le_pow₀ (by linarith))
    calc (16:ℝ) ≤ 16 * ((β:ℝ)+1) * (C+2) := hG1
      _ ≤ 16 * ((β:ℝ)+1) * (C+2) * (Real.log x)^4 := le_mul_of_one_le_right (by linarith) hL4
      _ ≤ 16 * ((β:ℝ)+1) * (C+2) * (Real.log x)^4 * ((P:ℝ)^r)^2 :=
          le_mul_of_one_le_right (by positivity) hPr1
  linarith

theorem junk_le (B1 Cp L R T x r2 xb lg1 : ℝ) (hB1 : 1 ≤ B1) (hCp : 1 ≤ Cp) (hL : 1 ≤ L)
    (hR : 1 ≤ R) (hT : 1 ≤ T) (hx : 0 < x) (hr2 : 0 ≤ r2) (hxb0 : 0 ≤ xb) (hlg0 : 0 ≤ lg1)
    (hB : 8 * B1 * Cp * L^4 * R^2 ≤ T) (hTx : T^4 ≤ x) (hr : r2 ≤ Cp * L)
    (hxb : xb ≤ 2 * x) (hlg : lg1 ≤ 3 * L) :
    B1 + r2 * T + r2 * xb * (R/T) * lg1 ≤ 3 * (x / L^2) * R⁻¹ := by
  have hB10 : 0 < B1 := by linarith
  have hCp0 : 0 < Cp := by linarith
  have hL0 : 0 < L := by linarith
  have hR0 : 0 < R := by linarith
  have hT0 : 0 < T := by linarith
  have hL24 : L^2 ≤ L^4 := pow_le_pow_right₀ hL (by norm_num)
  have hL34 : L^3 ≤ L^4 := pow_le_pow_right₀ hL (by norm_num)
  have hR2 : R ≤ R^2 := by nlinarith
  have hG : B1 * (Cp * L^4 * R^2) ≤ T / 8 := by linarith
  have hGpos : 0 < Cp * L^4 * R^2 := by positivity
  have hG1 : Cp * L^4 * R^2 ≤ T / 8 := by
    calc Cp * L^4 * R^2 = 1 * (Cp * L^4 * R^2) := (one_mul _).symm
      _ ≤ B1 * (Cp * L^4 * R^2) := mul_le_mul_of_nonneg_right hB1 hGpos.le
      _ ≤ T / 8 := hG
  have hTT : T * T ≤ x := by
    have h1 : (1:ℝ) ≤ T^2 := one_le_pow₀ hT
    have h2 : T * T ≤ T^4 := by nlinarith [sq_nonneg T]
    linarith
  have hTx1 : T ≤ x := by nlinarith
  have hLR : L^2 * R ≤ Cp * L^4 * R^2 := by
    calc L^2 * R ≤ L^4 * R^2 := mul_le_mul hL24 hR2 hR0.le (by positivity)
      _ = 1 * (L^4 * R^2) := (one_mul _).symm
      _ ≤ Cp * (L^4 * R^2) := mul_le_mul_of_nonneg_right hCp (by positivity)
      _ = _ := by ring
  have h1 : B1 * (L^2 * R) ≤ x := by
    calc B1 * (L^2 * R) ≤ B1 * (Cp * L^4 * R^2) := mul_le_mul_of_nonneg_left hLR hB10.le
      _ ≤ T / 8 := hG
      _ ≤ x := by linarith
  have hrLR : r2 * (L^2 * R) ≤ Cp * L^4 * R^2 := by
    calc r2 * (L^2 * R) ≤ (Cp * L) * (L^2 * R) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = Cp * (L^3 * R) := by ring
      _ ≤ Cp * (L^4 * R^2) := by
          apply mul_le_mul_of_nonneg_left _ hCp0.le
          exact mul_le_mul hL34 hR2 hR0.le (by positivity)
      _ = _ := by ring
  have h2 : (r2 * T) * (L^2 * R) ≤ x := by
    calc (r2 * T) * (L^2 * R) = (r2 * (L^2 * R)) * T := by ring
      _ ≤ (Cp * L^4 * R^2) * T := mul_le_mul_of_nonneg_right hrLR hT0.le
      _ ≤ (T/8) * T := mul_le_mul_of_nonneg_right hG1 hT0.le
      _ ≤ x := by nlinarith
  have hrl : r2 * lg1 ≤ (Cp * L) * (3 * L) := mul_le_mul hr hlg hlg0 (by positivity)
  have h3 : (r2 * xb * (R/T) * lg1) * (L^2 * R) ≤ x := by
    have e : (r2 * xb * (R/T) * lg1) * (L^2 * R) = (r2 * lg1) * (L^2 * R^2) * (xb / T) := by
      field_simp
    rw [e]
    have hxβ : xb / T ≤ 2 * x / T := div_le_div_of_nonneg_right hxb hT0.le
    calc (r2 * lg1) * (L^2 * R^2) * (xb / T)
        ≤ ((Cp * L) * (3 * L)) * (L^2 * R^2) * (2 * x / T) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hrl (by positivity)) hxβ
            (by positivity) (by positivity)
      _ = (6 * (Cp * L^4 * R^2)) * x / T := by ring
      _ ≤ (6 * (T/8)) * x / T := by
          apply div_le_div_of_nonneg_right _ hT0.le
          apply mul_le_mul_of_nonneg_right _ hx.le
          linarith
      _ ≤ x := by
          rw [div_le_iff₀ hT0]
          nlinarith
  have hLRpos : 0 < L^2 * R := by positivity
  have e : 3 * (x / L^2) * R⁻¹ = (3 * x) / (L^2 * R) := by
    field_simp
  rw [e, le_div_iff₀ hLRpos]
  have e2 : (B1 + r2 * T + r2 * xb * (R/T) * lg1) * (L^2 * R) =
      B1 * (L^2 * R) + (r2 * T) * (L^2 * R) + (r2 * xb * (R/T) * lg1) * (L^2 * R) := by ring
  rw [e2]
  linarith

theorem main_alg (K1 w ρΩ x Ph d L E L2k kf : ℝ) (hPh : Ph ≠ 0) (hd : d ≠ 0) (hL : L ≠ 0)
    (hkf : kf ≠ 0) :
    K1 * (w * ρΩ) * ((2*x/(Ph * (d*d))) * (1/(L/2)^2)) * (E * L2k / kf) =
      8 * K1 * E * (x / L^2) * (ρΩ / d^2) * (w * Ph⁻¹ * L2k / kf) := by
  field_simp
  ring

set_option maxHeartbeats 1000000 in

theorem main_term (b : ℤ) (hb0 : b ≠ 0) (hbe : Even b) (K1 c C : ℝ) (hK1 : 0 < K1) (hc : 1 ≤ c)
    (hH : ∀ k a Y : ℕ, 1 ≤ a → Nat.Coprime a b.natAbs →
      ((Nf b a (k+1) Y).card : ℝ) ≤ K1 * CentralSelberg.singular a * (Y:ℝ) /
        (Real.log ((Y:ℝ) + 16))^2 * (Real.log (Real.log ((Y:ℝ) + 16)) + c)^k /
          (k.factorial : ℝ))
    (x r h d : ℕ) (hx : b.natAbs + 16 ≤ x) (hL2 : 0 < Real.log (Real.log x))
    (hr : (r:ℝ) ≤ C * Real.log (Real.log x))
    (hd0 : d ≠ 0) (hdc : Nat.Coprime d b.natAbs) (hdP : ∀ p ∈ d.primeFactors, Pb b < p)
    (hT : d * (Pb b)^r ≤ Nat.sqrt (Nat.sqrt x))
    (hle : h + 2 * ArithmeticFunction.cardFactors d ≤ r) :
    ((Nf b ((Pb b)^h * (d*d)) (r - h - 2 * ArithmeticFunction.cardFactors d + 1)
        ((x + b.natAbs) / ((Pb b)^h * (d*d)))).card : ℝ) ≤
      8 * K1 * Real.exp ((c+1) * C) * ((x:ℝ) / (Real.log x)^2) *
        ((((Pb b : ℝ)/((Pb b : ℝ) - 1))^(ArithmeticFunction.cardFactors d)) / (d:ℝ)^2) *
        tS (Pb b) (Real.log (Real.log x)) (r - 2 * ArithmeticFunction.cardFactors d) h := by
  have hPp := (Pb_mem b hb0).1
  have hP3 := Pb_ge_three b hb0 hbe
  have hP3r : (3:ℝ) ≤ (Pb b : ℝ) := by exact_mod_cast hP3
  have hβ0 : 0 < b.natAbs := Int.natAbs_pos.mpr hb0
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  have hapos : 0 < (Pb b)^h * (d*d) :=
    Nat.mul_pos (pow_pos hPp.pos h) (Nat.mul_pos hdpos hdpos)
  have hacop : Nat.Coprime ((Pb b)^h * (d*d)) b.natAbs := by
    apply Nat.Coprime.mul_left
    · exact Nat.Coprime.pow_left h
        ((Nat.Prime.coprime_iff_not_dvd hPp).mpr (Pb_not_dvd b hb0))
    · exact Nat.Coprime.mul_left hdc hdc
  have h1 := hH (r - h - 2 * ArithmeticFunction.cardFactors d) ((Pb b)^h * (d*d))
    ((x + b.natAbs) / ((Pb b)^h * (d*d))) hapos hacop

  have hsing : CentralSelberg.singular ((Pb b)^h * (d*d)) ≤
      (if h = 0 then 1 else ((Pb b:ℝ)-1)/((Pb b:ℝ)-2)) *
        ((Pb b : ℝ)/((Pb b : ℝ) - 1))^(ArithmeticFunction.cardFactors d) := by
    have s1 := singular_mul_le ((Pb b)^h) (d*d) (pow_pos hPp.pos h).ne'
      (Nat.mul_pos hdpos hdpos).ne'
    rw [singular_sq d hd0] at s1
    have s2 := singular_prime_pow_le (Pb b) h hPp hP3
    have s3 := singular_le_pow (Pb b) d hP3 hdP
    have s4 := CentralSelberg.singular_one_le d
    have hg := g_ge_one (Pb b) hP3
    have hw0 : (0:ℝ) ≤ (if h = 0 then 1 else ((Pb b:ℝ)-1)/((Pb b:ℝ)-2)) := by
      split_ifs <;> linarith
    exact s1.trans (mul_le_mul s2 s3 (by linarith) hw0)
  have hw0 : (0:ℝ) ≤ (if h = 0 then 1 else ((Pb b:ℝ)-1)/((Pb b:ℝ)-2)) := by
    have hg := g_ge_one (Pb b) hP3
    split_ifs <;> linarith
  have hρ0 : (0:ℝ) ≤ ((Pb b : ℝ)/((Pb b : ℝ) - 1))^(ArithmeticFunction.cardFactors d) := by
    apply pow_nonneg
    apply div_nonneg <;> linarith

  have ha_le : (Pb b)^h * (d*d) ≤ Nat.sqrt (Nat.sqrt x) * Nat.sqrt (Nat.sqrt x) := by
    have hPhr : (Pb b)^h ≤ (Pb b)^r := Nat.pow_le_pow_right hPp.pos (by omega)
    calc (Pb b)^h * (d*d) ≤ (Pb b)^r * (d*d) := Nat.mul_le_mul_right _ hPhr
      _ = (d * (Pb b)^r) * d := by ring
      _ ≤ (d * (Pb b)^r) * (d * (Pb b)^r) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right d (pow_pos hPp.pos r))
      _ ≤ _ := Nat.mul_le_mul hT hT
  have hTT : Nat.sqrt (Nat.sqrt x) * Nat.sqrt (Nat.sqrt x) ≤ Nat.sqrt x := by
    have := Nat.sqrt_le' (Nat.sqrt x)
    rwa [sq] at this
  have hSS : Nat.sqrt x * Nat.sqrt x ≤ x := by
    have := Nat.sqrt_le' x
    rwa [sq] at this
  have haa : ((Pb b)^h * (d*d)) * ((Pb b)^h * (d*d)) ≤ x :=
    (Nat.mul_le_mul (ha_le.trans hTT) (ha_le.trans hTT)).trans hSS
  have hYle : (x + b.natAbs) / ((Pb b)^h * (d*d)) ≤ x + b.natAbs := Nat.div_le_self _ _
  have hYmul : (x + b.natAbs) / ((Pb b)^h * (d*d)) * ((Pb b)^h * (d*d)) ≤ x + b.natAbs :=
    Nat.div_mul_le_self _ _
  have hYlt : x + b.natAbs <
      ((x + b.natAbs) / ((Pb b)^h * (d*d)) + 1) * ((Pb b)^h * (d*d)) := by
    have h4 := Nat.div_add_mod (x + b.natAbs) ((Pb b)^h * (d*d))
    have h5 := Nat.mod_lt (x + b.natAbs) hapos
    nlinarith
  have hk' : r - 2 * ArithmeticFunction.cardFactors d - h =
      r - h - 2 * ArithmeticFunction.cardFactors d := by omega
  have hkr : r - h - 2 * ArithmeticFunction.cardFactors d ≤ r := by omega
  have haR : (((Pb b)^h * (d*d) : ℕ) : ℝ) = (Pb b : ℝ)^h * ((d:ℝ) * (d:ℝ)) := by push_cast; ring
  unfold tS
  rw [hk']

  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = (Pb b)^h * (d*d) := ⟨_, rfl⟩
  rw [← ha] at h1 hapos haa hYle hYmul hYlt haR hsing ⊢
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = (x + b.natAbs) / a := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = r - h - 2 * ArithmeticFunction.cardFactors d := ⟨_, rfl⟩
  rw [← hY] at h1 hYle hYmul hYlt ⊢
  rw [← hk] at h1 hkr ⊢
  have hxr : (16:ℝ) ≤ (x:ℝ) := by exact_mod_cast (by omega : 16 ≤ x)
  have hβx : (b.natAbs : ℝ) + 16 ≤ (x:ℝ) := by exact_mod_cast hx
  have hβn : (0:ℝ) ≤ (b.natAbs : ℝ) := Nat.cast_nonneg _
  have haRpos : (0:ℝ) < (a:ℝ) := by exact_mod_cast hapos
  have haaR : (a:ℝ) * (a:ℝ) ≤ (x:ℝ) := by exact_mod_cast haa
  have hYn : (0:ℝ) ≤ (Y:ℝ) := Nat.cast_nonneg Y
  have hYleR : (Y:ℝ) ≤ (x:ℝ) + (b.natAbs:ℝ) := by exact_mod_cast hYle
  have hYmulR : (Y:ℝ) * (a:ℝ) ≤ (x:ℝ) + (b.natAbs:ℝ) := by exact_mod_cast hYmul
  have hYltR : (x:ℝ) + (b.natAbs:ℝ) < ((Y:ℝ) + 1) * (a:ℝ) := by exact_mod_cast hYlt
  have hL1 : 1 < Real.log (x:ℝ) := by
    by_contra hneg
    rw [not_lt] at hneg
    have h0 : 0 ≤ Real.log (x:ℝ) := Real.log_natCast_nonneg x
    have := Real.log_nonpos h0 hneg
    linarith
  have hLpos : 0 < Real.log (x:ℝ) := by linarith

  have hy : (Y:ℝ) ≤ 2 * (x:ℝ) / (a:ℝ) := by
    rw [le_div_iff₀ haRpos]
    linarith

  have hxY : (x:ℝ) ≤ ((Y:ℝ) + 16)^2 := by
    have h_a : (x:ℝ) < ((Y:ℝ) + 16) * (a:ℝ) := by
      have h5 : ((Y:ℝ) + 1) * (a:ℝ) ≤ ((Y:ℝ) + 16) * (a:ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) haRpos.le
      linarith
    have h6 : (x:ℝ) * (x:ℝ) < (((Y:ℝ) + 16) * (a:ℝ)) * (((Y:ℝ) + 16) * (a:ℝ)) :=
      mul_self_lt_mul_self (by linarith) h_a
    have h7 : (x:ℝ) * ((a:ℝ) * (a:ℝ)) ≤ (x:ℝ) * (x:ℝ) :=
      mul_le_mul_of_nonneg_left haaR (by linarith)
    have e8 : (((Y:ℝ) + 16) * (a:ℝ)) * (((Y:ℝ) + 16) * (a:ℝ)) =
        ((Y:ℝ) + 16)^2 * ((a:ℝ) * (a:ℝ)) := by ring
    rw [e8] at h6
    have h8 : (x:ℝ) * ((a:ℝ) * (a:ℝ)) < ((Y:ℝ) + 16)^2 * ((a:ℝ) * (a:ℝ)) := by linarith
    exact le_of_lt (lt_of_mul_lt_mul_right h8 (by positivity))
  have h16 := log_sixteen_gt
  have hD2 : 2 < Real.log ((Y:ℝ) + 16) := by
    have : Real.log 16 ≤ Real.log ((Y:ℝ) + 16) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hDL : Real.log (x:ℝ) / 2 ≤ Real.log ((Y:ℝ) + 16) := by
    have h9 : Real.log (x:ℝ) ≤ Real.log (((Y:ℝ) + 16)^2) := Real.log_le_log (by linarith) hxY
    rw [Real.log_pow] at h9
    push_cast at h9
    linarith
  have hDinv : 1 / (Real.log ((Y:ℝ) + 16))^2 ≤ 1 / (Real.log (x:ℝ) / 2)^2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) hDL 2)

  have hDle : Real.log ((Y:ℝ) + 16) ≤ 2 * Real.log (x:ℝ) := by
    have h10 : (Y:ℝ) + 16 ≤ (x:ℝ)^2 := by
      have h14 := mul_le_mul_of_nonneg_right hxr (by linarith : (0:ℝ) ≤ (x:ℝ))
      rw [sq]
      linarith
    have h11 : Real.log ((Y:ℝ) + 16) ≤ Real.log ((x:ℝ)^2) := Real.log_le_log (by linarith) h10
    rw [Real.log_pow] at h11
    push_cast at h11
    linarith
  have hLLle : Real.log (Real.log ((Y:ℝ) + 16)) ≤ Real.log (Real.log (x:ℝ)) + 1 := by
    have h12 : Real.log (Real.log ((Y:ℝ) + 16)) ≤ Real.log (2 * Real.log (x:ℝ)) :=
      Real.log_le_log (by linarith) hDle
    rw [Real.log_mul (by norm_num) hLpos.ne'] at h12
    have h13 := Real.log_two_lt_d9
    linarith
  have hLL0 : 0 ≤ Real.log (Real.log ((Y:ℝ) + 16)) := Real.log_nonneg (by linarith)
  have hkC : (k:ℝ) ≤ C * Real.log (Real.log x) := by
    have : (k:ℝ) ≤ (r:ℝ) := by exact_mod_cast hkr
    linarith
  have hpw := pow_shift (Real.log (Real.log x)) (c+1) C hL2 (by linarith) k hkC
  have hpw2 : (Real.log (Real.log ((Y:ℝ) + 16)) + c)^k ≤
      Real.exp ((c+1) * C) * (Real.log (Real.log x))^k := by
    refine le_trans (pow_le_pow_left₀ (by linarith) ?_ k) hpw
    linarith
  have hfac : (0:ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hq : (Real.log (Real.log ((Y:ℝ) + 16)) + c)^k / (k.factorial : ℝ) ≤
      Real.exp ((c+1) * C) * (Real.log (Real.log x))^k / (k.factorial : ℝ) :=
    div_le_div_of_nonneg_right hpw2 hfac.le
  have hq0 : 0 ≤ (Real.log (Real.log ((Y:ℝ) + 16)) + c)^k / (k.factorial : ℝ) :=
    div_nonneg (pow_nonneg (by linarith) k) hfac.le
  have hYD : (Y:ℝ) / (Real.log ((Y:ℝ) + 16))^2 ≤
      (2 * (x:ℝ) / (a:ℝ)) * (1 / (Real.log (x:ℝ) / 2)^2) := by
    have e : (Y:ℝ) / (Real.log ((Y:ℝ) + 16))^2 = (Y:ℝ) * (1 / (Real.log ((Y:ℝ) + 16))^2) := by
      ring
    rw [e]
    exact mul_le_mul hy hDinv (by positivity) (by positivity)
  have hYD0 : 0 ≤ (Y:ℝ) / (Real.log ((Y:ℝ) + 16))^2 := by positivity
  have hsing0 : 0 ≤ CentralSelberg.singular a := by
    have := CentralSelberg.singular_one_le a
    linarith
  have hs'0 : 0 ≤ (if h = 0 then 1 else ((Pb b:ℝ)-1)/((Pb b:ℝ)-2)) *
      ((Pb b : ℝ)/((Pb b : ℝ) - 1))^(ArithmeticFunction.cardFactors d) := mul_nonneg hw0 hρ0
  have hy'0 : 0 ≤ (2 * (x:ℝ) / (a:ℝ)) * (1 / (Real.log (x:ℝ) / 2)^2) := by positivity
  have hstep : K1 * CentralSelberg.singular a * ((Y:ℝ) / (Real.log ((Y:ℝ) + 16))^2) *
      ((Real.log (Real.log ((Y:ℝ) + 16)) + c)^k / (k.factorial : ℝ)) ≤
      K1 * ((if h = 0 then 1 else ((Pb b:ℝ)-1)/((Pb b:ℝ)-2)) *
        ((Pb b : ℝ)/((Pb b : ℝ) - 1))^(ArithmeticFunction.cardFactors d)) *
        ((2 * (x:ℝ) / (a:ℝ)) * (1 / (Real.log (x:ℝ) / 2)^2)) *
        (Real.exp ((c+1) * C) * (Real.log (Real.log x))^k / (k.factorial : ℝ)) := by
    apply mul_le_mul _ hq hq0 (by positivity)
    apply mul_le_mul _ hYD hYD0 (by positivity)
    exact mul_le_mul_of_nonneg_left hsing hK1.le
  have hPh0 : (Pb b : ℝ)^h ≠ 0 := by
    have : (0:ℝ) < (Pb b : ℝ)^h := by positivity
    exact this.ne'
  have hdr0 : (d:ℝ) ≠ 0 := by exact_mod_cast hd0
  have halg := main_alg K1 (if h = 0 then 1 else ((Pb b:ℝ)-1)/((Pb b:ℝ)-2))
    (((Pb b : ℝ)/((Pb b : ℝ) - 1))^(ArithmeticFunction.cardFactors d)) (x:ℝ)
    ((Pb b : ℝ)^h) (d:ℝ) (Real.log (x:ℝ)) (Real.exp ((c+1) * C))
    ((Real.log (Real.log x))^k) (k.factorial : ℝ) hPh0 hdr0 hLpos.ne' hfac.ne'
  rw [haR] at hstep
  rw [halg] at hstep
  calc ((Nf b a (k+1) Y).card : ℝ)
      ≤ K1 * CentralSelberg.singular a * (Y:ℝ) / (Real.log ((Y:ℝ) + 16))^2 *
          (Real.log (Real.log ((Y:ℝ) + 16)) + c)^k / (k.factorial : ℝ) := h1
    _ = K1 * CentralSelberg.singular a * ((Y:ℝ) / (Real.log ((Y:ℝ) + 16))^2) *
          ((Real.log (Real.log ((Y:ℝ) + 16)) + c)^k / (k.factorial : ℝ)) := by ring
    _ ≤ _ := hstep

theorem sum_h (P : ℕ) (hP : 3 ≤ P) (L2 : ℝ) (hL2 : 0 ≤ L2) (r i : ℕ) :
    ∑ h ∈ Finset.range (r+2), (if h + i ≤ r then tS P L2 (r - i) h else 0) ≤
      (P:ℝ)^i * Sr P L2 r := by
  by_cases hi : i ≤ r
  · rw [← Finset.sum_filter]
    have hset : (Finset.range (r+2)).filter (fun h => h + i ≤ r) = Finset.range (r - i + 1) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hset, ← Sr_eq]
    have h1 := Sr_shift P hP L2 hL2 i (r - i)
    rwa [Nat.sub_add_cancel hi] at h1
  · have hz : ∀ h ∈ Finset.range (r+2), (if h + i ≤ r then tS P L2 (r - i) h else 0) = 0 := by
      intro h _
      rw [if_neg (by omega)]
    rw [Finset.sum_eq_zero hz]
    have h1 := Sr_nonneg P hP L2 hL2 r
    positivity

theorem harm_le (D : Finset ℕ) (N : ℕ) (hD : D ⊆ Finset.Icc 1 N) :
    ∑ d ∈ D, (1 / (d:ℝ)) ≤ 1 + Real.log N := by
  have h1 : ∑ d ∈ D, (1 / (d:ℝ)) ≤ ∑ d ∈ Finset.Icc 1 N, (1 / (d:ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hD (fun d _ _ => by positivity)
  have h2 : ((harmonic N : ℚ) : ℝ) = ∑ d ∈ Finset.Icc 1 N, (1 / (d:ℝ)) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp [one_div]
  have h3 := harmonic_le_one_add_log N
  linarith

theorem cnt_le (D : Finset ℕ) (N T : ℕ) (hD : D ⊆ Finset.Icc 1 N) :
    ∑ d ∈ D, (if d ≤ T then (1:ℝ) else 0) ≤ (T:ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h1 : (D.filter (fun d => d ≤ T)).card ≤ (Finset.Icc 1 T).card := by
    apply Finset.card_le_card
    intro d hd
    obtain ⟨hdD, hdT⟩ := Finset.mem_filter.mp hd
    have h2 := Finset.mem_Icc.mp (hD hdD)
    exact Finset.mem_Icc.mpr ⟨h2.1, hdT⟩
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
  exact_mod_cast h1

theorem assemble (D : Finset ℕ) (cnt : ℕ → ℕ → ℝ) (Om : ℕ → ℕ) (P : ℕ) (hP : 3 ≤ P)
    (L2 : ℝ) (hL2 : 0 ≤ L2) (E ρ M : ℝ) (N T r : ℕ) (hE : 0 ≤ E) (hρ : 0 ≤ ρ)
    (hD : D ⊆ Finset.Icc 1 N)
    (hpt : ∀ h ∈ Finset.range (r+2), ∀ d ∈ D, cnt h d ≤
        E * (ρ^(Om d) / (d:ℝ)^2) * (if h + 2 * Om d ≤ r then tS P L2 (r - 2 * Om d) h else 0) +
        (if d ≤ T then (1:ℝ) else 0) + (N:ℝ) * ((P:ℝ)^r / (T:ℝ)) * (1 / (d:ℝ)))
    (hM : ∑ d ∈ D, (ρ * (P:ℝ)^2)^(Om d) / (d:ℝ)^2 ≤ M) :
    ∑ h ∈ Finset.range (r+2), ∑ d ∈ D, cnt h d ≤
      E * M * Sr P L2 r + ((r:ℝ)+2) * (T:ℝ) +
        ((r:ℝ)+2) * ((N:ℝ) * ((P:ℝ)^r / (T:ℝ)) * (1 + Real.log N)) := by
  have hSr := Sr_nonneg P hP L2 hL2 r
  have hPT0 : (0:ℝ) ≤ (N:ℝ) * ((P:ℝ)^r / (T:ℝ)) := by positivity
  have hcard : ((Finset.range (r+2)).card : ℝ) = (r:ℝ) + 2 := by
    rw [Finset.card_range]
    push_cast
    ring
  have h1 : ∑ h ∈ Finset.range (r+2), ∑ d ∈ D, cnt h d ≤
      ∑ h ∈ Finset.range (r+2), ∑ d ∈ D,
        (E * (ρ^(Om d) / (d:ℝ)^2) *
          (if h + 2 * Om d ≤ r then tS P L2 (r - 2 * Om d) h else 0) +
        (if d ≤ T then (1:ℝ) else 0) + (N:ℝ) * ((P:ℝ)^r / (T:ℝ)) * (1 / (d:ℝ))) :=
    Finset.sum_le_sum (fun h hh => Finset.sum_le_sum (fun d hd => hpt h hh d hd))
  have h2 : ∑ h ∈ Finset.range (r+2), ∑ d ∈ D,
        (E * (ρ^(Om d) / (d:ℝ)^2) *
          (if h + 2 * Om d ≤ r then tS P L2 (r - 2 * Om d) h else 0) +
        (if d ≤ T then (1:ℝ) else 0) + (N:ℝ) * ((P:ℝ)^r / (T:ℝ)) * (1 / (d:ℝ))) =
      ∑ d ∈ D, E * (ρ^(Om d) / (d:ℝ)^2) *
          ∑ h ∈ Finset.range (r+2), (if h + 2 * Om d ≤ r then tS P L2 (r - 2 * Om d) h else 0) +
        ((r:ℝ)+2) * ∑ d ∈ D, (if d ≤ T then (1:ℝ) else 0) +
        ((r:ℝ)+2) * ((N:ℝ) * ((P:ℝ)^r / (T:ℝ)) * ∑ d ∈ D, (1 / (d:ℝ))) := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    simp only [Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
  have h3 : ∑ d ∈ D, E * (ρ^(Om d) / (d:ℝ)^2) *
        ∑ h ∈ Finset.range (r+2), (if h + 2 * Om d ≤ r then tS P L2 (r - 2 * Om d) h else 0) ≤
      E * M * Sr P L2 r := by
    have h4 : ∀ d ∈ D, E * (ρ^(Om d) / (d:ℝ)^2) *
        ∑ h ∈ Finset.range (r+2), (if h + 2 * Om d ≤ r then tS P L2 (r - 2 * Om d) h else 0) ≤
        E * Sr P L2 r * ((ρ * (P:ℝ)^2)^(Om d) / (d:ℝ)^2) := by
      intro d _
      have h5 := sum_h P hP L2 hL2 r (2 * Om d)
      have h6 : (0:ℝ) ≤ E * (ρ^(Om d) / (d:ℝ)^2) := by positivity
      calc E * (ρ^(Om d) / (d:ℝ)^2) *
            ∑ h ∈ Finset.range (r+2),
              (if h + 2 * Om d ≤ r then tS P L2 (r - 2 * Om d) h else 0)
          ≤ E * (ρ^(Om d) / (d:ℝ)^2) * ((P:ℝ)^(2 * Om d) * Sr P L2 r) :=
            mul_le_mul_of_nonneg_left h5 h6
        _ = E * Sr P L2 r * ((ρ * (P:ℝ)^2)^(Om d) / (d:ℝ)^2) := by
            rw [mul_pow, ← pow_mul]
            ring
    calc _ ≤ ∑ d ∈ D, E * Sr P L2 r * ((ρ * (P:ℝ)^2)^(Om d) / (d:ℝ)^2) :=
          Finset.sum_le_sum h4
      _ = E * Sr P L2 r * ∑ d ∈ D, (ρ * (P:ℝ)^2)^(Om d) / (d:ℝ)^2 := by rw [Finset.mul_sum]
      _ ≤ E * Sr P L2 r * M := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = _ := by ring
  have h7 := cnt_le D N T hD
  have h8 := harm_le D N hD
  have hr2 : (0:ℝ) ≤ (r:ℝ) + 2 := by positivity
  have h9 : ((r:ℝ)+2) * ∑ d ∈ D, (if d ≤ T then (1:ℝ) else 0) ≤ ((r:ℝ)+2) * (T:ℝ) :=
    mul_le_mul_of_nonneg_left h7 hr2
  have h10 : ((r:ℝ)+2) * ((N:ℝ) * ((P:ℝ)^r / (T:ℝ)) * ∑ d ∈ D, (1 / (d:ℝ))) ≤
      ((r:ℝ)+2) * ((N:ℝ) * ((P:ℝ)^r / (T:ℝ)) * (1 + Real.log N)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 hPT0) hr2
  rw [h2] at h1
  linarith

end
end KcSieve

end
