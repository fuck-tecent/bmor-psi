import Mathlib
import Conjectures.Goldbach.KcOmegaSieveBeyondPb.Euler
import Conjectures.Goldbach.KcOmegaBeyondPb.HardyLocal
import Conjectures.Goldbach.KcOmegaBeyondPb.SrBounds

/-!
# Local Sieve Combinatorics and Analytic Bounds (zero `Erdos.P12` collision)

Provides `Aset`, `Bset`, `Dset`, `B_spec`, `B_main`, `B_one`, `B_triv`, `big`,
`junk_le`, `main_term`, `harm_le`, `cnt_le` using `HardyLocal` (via `MertensB`),
`KcOmegaSieveBeyondPb.Euler`, and `SrBounds`.
-/

namespace KcBeyondPb.Sieve

noncomputable section

open Finset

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
  have h2 : Pb b ≠ 2 := by intro h; apply hnd; rw [h]; exact_mod_cast he.two_dvd
  have := hp.two_le; omega

theorem Pb_le (b : ℤ) (l : ℕ) (hl : l.Prime) (hlb : ¬ l ∣ b.natAbs) : Pb b ≤ l :=
  Nat.sInf_le ⟨hl, fun h => hlb (Int.natCast_dvd.mp h)⟩

theorem Pb_not_dvd (b : ℤ) (hb : b ≠ 0) : ¬ Pb b ∣ b.natAbs :=
  fun h => (Pb_mem b hb).2 (Int.natCast_dvd.mpr h)

theorem pow_shift (L2 c C : ℝ) (hL2 : 0 < L2) (hc : 0 ≤ c) (m : ℕ) (hm : (m : ℝ) ≤ C * L2) :
    (L2 + c) ^ m ≤ Real.exp (c * C) * L2 ^ m := by
  have h1 : L2 + c ≤ L2 * Real.exp (c / L2) := by
    have h2 := Real.add_one_le_exp (c / L2)
    have h3 : L2 * (c / L2 + 1) ≤ L2 * Real.exp (c / L2) := mul_le_mul_of_nonneg_left h2 hL2.le
    have e : L2 * (c / L2 + 1) = L2 + c := by field_simp; ring
    linarith
  calc (L2 + c) ^ m ≤ (L2 * Real.exp (c / L2)) ^ m := pow_le_pow_left₀ (by linarith) h1 m
    _ = L2 ^ m * Real.exp ((m : ℝ) * (c / L2)) := by rw [mul_pow, ← Real.exp_nat_mul]
    _ ≤ L2 ^ m * Real.exp (c * C) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hL2.le m)
        rw [← mul_div_assoc, div_le_iff₀ hL2]; nlinarith
    _ = _ := mul_comm _ _

theorem singular_sq (d : ℕ) (hd : d ≠ 0) :
    CentralSelberg.singular (d * d) = CentralSelberg.singular d := by
  unfold CentralSelberg.singular; rw [Nat.primeFactors_mul hd hd, Finset.union_self]

theorem singular_prime_pow_le (P h : ℕ) (hP : P.Prime) (h3 : 3 ≤ P) :
    CentralSelberg.singular (P ^ h) ≤ (if h = 0 then 1 else ((P : ℝ) - 1) / ((P : ℝ) - 2)) := by
  rcases Nat.eq_zero_or_pos h with rfl | h0
  · simp [CentralSelberg.singular]
  · rw [if_neg h0.ne']
    unfold CentralSelberg.singular
    rw [Nat.primeFactors_prime_pow h0.ne' hP, Finset.filter_singleton,
      if_pos (by omega : 2 < P), Finset.prod_singleton]
    have h3r : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast h3
    have hpos : (0 : ℝ) < (P : ℝ) - 2 := by linarith
    apply le_of_eq; field_simp; ring

theorem card_primeFactors_le (d : ℕ) : d.primeFactors.card ≤ ArithmeticFunction.cardFactors d := by
  rw [ArithmeticFunction.cardFactors_apply]; exact List.toFinset_card_le _

theorem singular_le_pow (Q d : ℕ) (hQ : 3 ≤ Q) (hd : ∀ p ∈ d.primeFactors, Q < p) :
    CentralSelberg.singular d ≤ ((Q : ℝ) / ((Q : ℝ) - 1)) ^ (ArithmeticFunction.cardFactors d) := by
  unfold CentralSelberg.singular
  have hQr : (3 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hc1 : (1 : ℝ) ≤ (Q : ℝ) / ((Q : ℝ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  calc ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))
      ≤ ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((Q : ℝ) / ((Q : ℝ) - 1)) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          have hpr : (Q : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hd p (Finset.mem_filter.mp hp).1
          have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 2) := div_nonneg zero_le_one (by linarith)
          linarith
        · intro p hp
          have hpr : (Q : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hd p (Finset.mem_filter.mp hp).1
          have hQ1 : (Q : ℝ) - 1 ≠ 0 := by linarith
          have e : (Q : ℝ) / ((Q : ℝ) - 1) = 1 + 1 / ((Q : ℝ) - 1) := by
            rw [div_eq_iff hQ1, add_mul, one_mul, one_div, inv_mul_cancel₀ hQ1]; ring
          rw [e]
          have : 1 / ((p : ℝ) - 2) ≤ 1 / ((Q : ℝ) - 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
          linarith
    _ = ((Q : ℝ) / ((Q : ℝ) - 1)) ^ ((d.primeFactors.filter (fun p => 2 < p)).card) := Finset.prod_const _
    _ ≤ ((Q : ℝ) / ((Q : ℝ) - 1)) ^ (ArithmeticFunction.cardFactors d) :=
        pow_le_pow_right₀ hc1 ((Finset.card_filter_le _ _).trans (card_primeFactors_le d))

def Aset (b : ℤ) (x r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧
    ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = r + 1)

def Bset (b : ℤ) (x r h d : ℕ) : Finset ℕ := by
  classical
  exact (Aset b x r).filter (fun p => b.natAbs < p ∧ ∃ e : ℕ, Squarefree e ∧
    Int.natAbs ((p : ℤ) - b) = (Pb b) ^ h * (d * d) * e)

def Dset (b : ℤ) (x : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (x + b.natAbs)).filter
    (fun d : ℕ => Nat.Coprime d b.natAbs ∧ ∀ p ∈ d.primeFactors, Pb b < p)

theorem B_spec (b : ℤ) (hb0 : b ≠ 0) (x r h d p : ℕ) (hd : d ≠ 0)
    (hp : p ∈ Bset b x r h d) :
    p.Prime ∧ ∃ e : ℕ, Squarefree e ∧ e ≠ 0 ∧
      (Pb b) ^ h * (d * d) * e = Int.natAbs ((p : ℤ) - b) ∧
      (((Pb b) ^ h * (d * d) * e : ℕ) : ℤ) = (p : ℤ) - b ∧
      (Pb b) ^ h * (d * d) * e ≤ x + b.natAbs ∧
      Nat.Coprime ((Pb b) ^ h * (d * d) * e) b.natAbs ∧
      h + 2 * ArithmeticFunction.cardFactors d + ArithmeticFunction.cardFactors e = r + 1 := by
  classical
  unfold Bset Aset at hp
  obtain ⟨hpA, hβp, e, hesq, hn⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpx, hpP, hΩ⟩ := Finset.mem_filter.mp hpA
  have hpx' : p < x + 1 := Finset.mem_range.mp hpx
  have hβ0 : 0 < b.natAbs := Int.natAbs_pos.mpr hb0
  have hPpos : 0 < Pb b := (Pb_mem b hb0).1.pos
  have hn0 : Int.natAbs ((p : ℤ) - b) ≠ 0 := by omega
  have he0 : e ≠ 0 := by intro h0; rw [h0, mul_zero] at hn; exact hn0 hn
  have hnz : ((Int.natAbs ((p : ℤ) - b) : ℕ) : ℤ) = (p : ℤ) - b := by omega
  have hnle : Int.natAbs ((p : ℤ) - b) ≤ x + b.natAbs := by omega
  have hcop : Nat.Coprime (Int.natAbs ((p : ℤ) - b)) b.natAbs := by
    by_contra hc
    obtain ⟨q, hq, hqn, hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have h1 : (q : ℤ) ∣ (p : ℤ) - b := Int.natCast_dvd.mpr hqn
    have h2 : (q : ℤ) ∣ b := Int.natCast_dvd.mpr hqb
    have h3 : (q : ℤ) ∣ (p : ℤ) := by have h4 := dvd_add h1 h2; rwa [sub_add_cancel] at h4
    have h6 : q = p := (Nat.prime_dvd_prime_iff_eq hq hpP).mp (Int.natCast_dvd_natCast.mp h3)
    rw [h6] at hqb; have h7 := Nat.le_of_dvd hβ0 hqb; omega
  have hΩ2 : ArithmeticFunction.cardFactors ((Pb b) ^ h * (d * d) * e) =
      h + 2 * ArithmeticFunction.cardFactors d + ArithmeticFunction.cardFactors e := by
    have hd2 : d * d ≠ 0 := Nat.mul_ne_zero hd hd
    have hPh : (Pb b) ^ h ≠ 0 := (pow_pos hPpos h).ne'
    rw [ArithmeticFunction.cardFactors_mul (Nat.mul_ne_zero hPh hd2) he0,
      ArithmeticFunction.cardFactors_mul hPh hd2,
      ArithmeticFunction.cardFactors_mul hd hd,
      ArithmeticFunction.cardFactors_apply_prime_pow (Pb_mem b hb0).1]
    ring
  refine ⟨hpP, e, hesq, he0, hn.symm, ?_, ?_, ?_, ?_⟩
  · rw [← hn]; exact hnz
  · rw [← hn]; exact hnle
  · rw [← hn]; exact hcop
  · rw [← hΩ2, ← hn]; exact hΩ

theorem B_main (b : ℤ) (hb0 : b ≠ 0) (x r h d : ℕ) (hd : d ≠ 0)
    (hle : h + 2 * ArithmeticFunction.cardFactors d ≤ r) :
    (Bset b x r h d).card ≤
      (Nf b ((Pb b) ^ h * (d * d)) (r - h - 2 * ArithmeticFunction.cardFactors d + 1)
        ((x + b.natAbs) / ((Pb b) ^ h * (d * d)))).card := by
  have hapos : 0 < (Pb b) ^ h * (d * d) :=
    Nat.mul_pos (pow_pos (Pb_mem b hb0).1.pos h) (Nat.mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero hd))
  apply Finset.card_le_card_of_injOn (fun p : ℕ => Int.natAbs ((p : ℤ) - b) / ((Pb b) ^ h * (d * d)))
  · intro p hp
    obtain ⟨hpP, e, hesq, he0, hn, hnz, hnle, hncop, hΩ⟩ :=
      B_spec b hb0 x r h d p hd (Finset.mem_coe.mp hp)
    have hdiv : Int.natAbs ((p : ℤ) - b) / ((Pb b) ^ h * (d * d)) = e := by
      rw [← hn]; exact Nat.mul_div_cancel_left e hapos
    rw [Finset.mem_coe]
    change Int.natAbs ((p : ℤ) - b) / ((Pb b) ^ h * (d * d)) ∈ Nf b ((Pb b) ^ h * (d * d))
      (r - h - 2 * ArithmeticFunction.cardFactors d + 1) ((x + b.natAbs) / ((Pb b) ^ h * (d * d)))
    rw [hdiv]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero he0, ?_⟩, hesq, ?_, ?_, ?_⟩
    · rw [Nat.le_div_iff_mul_le hapos, Nat.mul_comm]; exact hnle
    · have h1 : e.primeFactors.card = ArithmeticFunction.cardFactors e := by
        rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
        exact (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree he0).mpr hesq
      omega
    · exact Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl) hncop
    · have e1 : (((Pb b) ^ h * (d * d) : ℕ) : ℤ) * (e : ℤ) + b = (p : ℤ) := by
        have h2 := hnz; push_cast at h2 ⊢; linarith
      rw [e1, Int.natAbs_natCast]; exact hpP
  · intro p1 hp1 p2 hp2 heq
    obtain ⟨-, e1, -, -, hn1, hnz1, -, -, -⟩ := B_spec b hb0 x r h d p1 hd (Finset.mem_coe.mp hp1)
    obtain ⟨-, e2, -, -, hn2, hnz2, -, -, -⟩ := B_spec b hb0 x r h d p2 hd (Finset.mem_coe.mp hp2)
    have heq' : Int.natAbs ((p1 : ℤ) - b) / ((Pb b) ^ h * (d * d)) =
        Int.natAbs ((p2 : ℤ) - b) / ((Pb b) ^ h * (d * d)) := heq
    rw [← hn1, ← hn2, Nat.mul_div_cancel_left e1 hapos, Nat.mul_div_cancel_left e2 hapos] at heq'
    rw [heq'] at hnz1; have h3 : (p1 : ℤ) - b = (p2 : ℤ) - b := by rw [← hnz1, ← hnz2]
    omega

theorem B_one (b : ℤ) (hb0 : b ≠ 0) (x r h d : ℕ) (hd : d ≠ 0)
    (hlt : r < h + 2 * ArithmeticFunction.cardFactors d) :
    (Bset b x r h d).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p1 hp1 p2 hp2
  obtain ⟨-, e1, -, he1, -, hnz1, -, -, hΩ1⟩ := B_spec b hb0 x r h d p1 hd hp1
  obtain ⟨-, e2, -, he2, -, hnz2, -, -, hΩ2⟩ := B_spec b hb0 x r h d p2 hd hp2
  have h1 : ArithmeticFunction.cardFactors e1 = 0 := by omega
  have h2 : ArithmeticFunction.cardFactors e2 = 0 := by omega
  have e1eq : e1 = 1 := (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp h1).resolve_left he1
  have e2eq : e2 = 1 := (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp h2).resolve_left he2
  rw [e1eq] at hnz1; rw [e2eq] at hnz2
  have h3 : (p1 : ℤ) - b = (p2 : ℤ) - b := by rw [← hnz1, ← hnz2]
  omega

theorem B_triv (b : ℤ) (hb0 : b ≠ 0) (x r h d : ℕ) (hd : d ≠ 0) :
    (Bset b x r h d).card ≤ (x + b.natAbs) / (d * d) := by
  have hd2 : 0 < d * d := Nat.mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero hd)
  have hPpos : 0 < (Pb b) ^ h := pow_pos (Pb_mem b hb0).1.pos h
  have hcard : (Finset.Icc 1 ((x + b.natAbs) / (d * d))).card = (x + b.natAbs) / (d * d) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun p : ℕ => Int.natAbs ((p : ℤ) - b) / (d * d))
  · intro p hp
    obtain ⟨-, e, -, he0, hn, -, hnle, -, -⟩ := B_spec b hb0 x r h d p hd (Finset.mem_coe.mp hp)
    have hdiv : Int.natAbs ((p : ℤ) - b) / (d * d) = (Pb b) ^ h * e := by
      rw [← hn, show (Pb b) ^ h * (d * d) * e = (d * d) * ((Pb b) ^ h * e) by ring]
      exact Nat.mul_div_cancel_left _ hd2
    rw [Finset.mem_coe]
    change Int.natAbs ((p : ℤ) - b) / (d * d) ∈ Finset.Icc 1 ((x + b.natAbs) / (d * d))
    rw [Finset.mem_Icc]
    exact ⟨hdiv ▸ Nat.mul_pos hPpos (Nat.pos_of_ne_zero he0), Nat.div_le_div_right (hn ▸ hnle)⟩
  · intro p1 hp1 p2 hp2 heq
    obtain ⟨-, e1, -, -, hn1, hnz1, -, -, -⟩ := B_spec b hb0 x r h d p1 hd (Finset.mem_coe.mp hp1)
    obtain ⟨-, e2, -, -, hn2, hnz2, -, -, -⟩ := B_spec b hb0 x r h d p2 hd (Finset.mem_coe.mp hp2)
    have heq' : Int.natAbs ((p1 : ℤ) - b) / (d * d) = Int.natAbs ((p2 : ℤ) - b) / (d * d) := heq
    have hd1 : d * d ∣ Int.natAbs ((p1 : ℤ) - b) := hn1 ▸ Dvd.dvd.mul_right (Dvd.intro_left _ rfl) e1
    have hd2' : d * d ∣ Int.natAbs ((p2 : ℤ) - b) := hn2 ▸ Dvd.dvd.mul_right (Dvd.intro_left _ rfl) e2
    have h3 : Int.natAbs ((p1 : ℤ) - b) = Int.natAbs ((p2 : ℤ) - b) := by
      calc Int.natAbs ((p1 : ℤ) - b) = Int.natAbs ((p1 : ℤ) - b) / (d * d) * (d * d) := (Nat.div_mul_cancel hd1).symm
        _ = Int.natAbs ((p2 : ℤ) - b) / (d * d) * (d * d) := by rw [heq']
        _ = Int.natAbs ((p2 : ℤ) - b) := Nat.div_mul_cancel hd2'
    have h4 : (p1 : ℤ) - b = (p2 : ℤ) - b := by rw [← hnz1, ← hnz2, hn1, hn2, h3]
    omega

theorem big (β P : ℕ) (hP : 3 ≤ P) (C : ℝ) (hC : 1 ≤ C) :
    ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x → β + 16 ≤ x ∧ ∀ r : ℕ, (r : ℝ) ≤ C * Real.log (Real.log x) →
      8 * ((β : ℝ) + 1) * (C + 2) * (Real.log x) ^ 4 * ((P : ℝ) ^ r) ^ 2 ≤
        ((Nat.sqrt (Nat.sqrt x) : ℕ) : ℝ) := by
  have hPr : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hPpos : (0 : ℝ) < (P : ℝ) := by linarith
  have hlogP : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg (by linarith)
  have hβn : (0 : ℝ) ≤ (β : ℝ) := Nat.cast_nonneg β
  have hκ4 : (4 : ℝ) ≤ 4 + 2 * C * Real.log P := by
    have : 0 ≤ 2 * C * Real.log P := by positivity
    linarith
  have hG1 : (16 : ℝ) ≤ 16 * ((β : ℝ) + 1) * (C + 2) := by nlinarith
  have h16 := log_sixteen_gt
  have hA0 : Real.log 16 ≤ Real.log (16 * ((β : ℝ) + 1) * (C + 2)) := Real.log_le_log (by norm_num) hG1
  have h8κ : (0 : ℝ) < 8 * (4 + 2 * C * Real.log P) := by linarith
  have hlog8κ : 0 ≤ Real.log (8 * (4 + 2 * C * Real.log P)) := Real.log_nonneg (by linarith)
  refine ⟨⌈Real.exp (8 * (Real.log (16 * ((β : ℝ) + 1) * (C + 2)) +
    (4 + 2 * C * Real.log P) * Real.log (8 * (4 + 2 * C * Real.log P))))⌉₊ + β + 16, ?_⟩
  intro x hx; refine ⟨by omega, fun r hr => ?_⟩
  have hxe : Real.exp (8 * (Real.log (16 * ((β : ℝ) + 1) * (C + 2)) +
      (4 + 2 * C * Real.log P) * Real.log (8 * (4 + 2 * C * Real.log P)))) ≤ (x : ℝ) := by
    have h1 := Nat.le_ceil (Real.exp (8 * (Real.log (16 * ((β : ℝ) + 1) * (C + 2)) +
      (4 + 2 * C * Real.log P) * Real.log (8 * (4 + 2 * C * Real.log P)))))
    have h2 : ((⌈Real.exp (8 * (Real.log (16 * ((β : ℝ) + 1) * (C + 2)) +
      (4 + 2 * C * Real.log P) * Real.log (8 * (4 + 2 * C * Real.log P))))⌉₊ : ℕ) : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast (by omega : ⌈Real.exp (8 * (Real.log (16 * ((β : ℝ) + 1) * (C + 2)) +
        (4 + 2 * C * Real.log P) * Real.log (8 * (4 + 2 * C * Real.log P))))⌉₊ ≤ x)
    linarith
  have hxpos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hL : 8 * (Real.log (16 * ((β : ℝ) + 1) * (C + 2)) +
      (4 + 2 * C * Real.log P) * Real.log (8 * (4 + 2 * C * Real.log P))) ≤ Real.log x :=
    (Real.le_log_iff_exp_le hxpos).mpr hxe
  have hκlog : 0 ≤ (4 + 2 * C * Real.log P) * Real.log (8 * (4 + 2 * C * Real.log P)) := mul_nonneg (by linarith) hlog8κ
  have hL16 : (16 : ℝ) ≤ Real.log x := by linarith
  have hLpos : 0 < Real.log (x : ℝ) := by linarith
  have hlogL : Real.log (Real.log x) ≤ Real.log x / (8 * (4 + 2 * C * Real.log P)) +
      Real.log (8 * (4 + 2 * C * Real.log P)) - 1 := by
    have h3 := Real.log_le_sub_one_of_pos (div_pos hLpos h8κ)
    rw [Real.log_div hLpos.ne' h8κ.ne'] at h3; linarith
  have hkey : Real.log (16 * ((β : ℝ) + 1) * (C + 2)) + 4 * Real.log (Real.log x) +
      2 * (r : ℝ) * Real.log P ≤ Real.log x / 4 := by
    have h1 : 2 * (r : ℝ) * Real.log P ≤ 2 * (C * Real.log (Real.log x)) * Real.log P :=
      mul_le_mul_of_nonneg_right (by linarith) hlogP
    have h2 : (4 + 2 * C * Real.log P) * Real.log (Real.log x) ≤
        Real.log x / 8 + (4 + 2 * C * Real.log P) * Real.log (8 * (4 + 2 * C * Real.log P)) -
          (4 + 2 * C * Real.log P) := by
      have h3 := mul_le_mul_of_nonneg_left hlogL (by linarith : (0 : ℝ) ≤ 4 + 2 * C * Real.log P)
      have e : (4 + 2 * C * Real.log P) * (Real.log x / (8 * (4 + 2 * C * Real.log P)) +
          Real.log (8 * (4 + 2 * C * Real.log P)) - 1) =
          Real.log x / 8 + (4 + 2 * C * Real.log P) * Real.log (8 * (4 + 2 * C * Real.log P)) -
            (4 + 2 * C * Real.log P) := by field_simp
      linarith
    have e2 : 4 * Real.log (Real.log x) + 2 * (C * Real.log (Real.log x)) * Real.log P =
        (4 + 2 * C * Real.log P) * Real.log (Real.log x) := by ring
    linarith
  have hexp : 16 * ((β : ℝ) + 1) * (C + 2) * (Real.log x) ^ 4 * ((P : ℝ) ^ r) ^ 2 ≤ Real.exp (Real.log x / 4) := by
    have e1 : 16 * ((β : ℝ) + 1) * (C + 2) = Real.exp (Real.log (16 * ((β : ℝ) + 1) * (C + 2))) := by
      rw [Real.exp_log (by linarith)]
    have e2 : (Real.log x) ^ 4 = Real.exp (4 * Real.log (Real.log x)) := by
      rw [show (4 : ℝ) * Real.log (Real.log x) = ((4 : ℕ) : ℝ) * Real.log (Real.log x) by norm_num,
        Real.exp_nat_mul, Real.exp_log hLpos]
    have e3 : ((P : ℝ) ^ r) ^ 2 = Real.exp (2 * (r : ℝ) * Real.log P) := by
      rw [← pow_mul, show 2 * (r : ℝ) * Real.log P = ((r * 2 : ℕ) : ℝ) * Real.log P by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log hPpos]
    rw [e1, e2, e3, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr hkey
  have hT1 : Real.exp (Real.log x / 4) < ((Nat.sqrt (Nat.sqrt x) : ℕ) : ℝ) + 1 := by
    by_contra hcon; rw [not_lt] at hcon
    have h1 : (((Nat.sqrt (Nat.sqrt x) : ℕ) : ℝ) + 1) ^ 4 ≤ (Real.exp (Real.log x / 4)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hcon 4
    have h2 : (Real.exp (Real.log x / 4)) ^ 4 = (x : ℝ) := by
      rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (Real.log x / 4) = Real.log x by push_cast; ring, Real.exp_log hxpos]
    have h3 : x < (Nat.sqrt (Nat.sqrt x) + 1) ^ 4 := by
      have a1 := Nat.lt_succ_sqrt' x; have a2 := Nat.lt_succ_sqrt' (Nat.sqrt x)
      calc x < (Nat.sqrt x).succ ^ 2 := a1
        _ ≤ ((Nat.sqrt (Nat.sqrt x) + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left a2 2
        _ = (Nat.sqrt (Nat.sqrt x) + 1) ^ 4 := by ring
    have h3r : (x : ℝ) < (((Nat.sqrt (Nat.sqrt x) : ℕ) : ℝ) + 1) ^ 4 := by exact_mod_cast h3
    linarith
  have hGL : (16 : ℝ) ≤ 16 * ((β : ℝ) + 1) * (C + 2) * (Real.log x) ^ 4 * ((P : ℝ) ^ r) ^ 2 := by
    have hL4 : (1 : ℝ) ≤ (Real.log x) ^ 4 := one_le_pow₀ (by linarith)
    have hPr1 : (1 : ℝ) ≤ ((P : ℝ) ^ r) ^ 2 := one_le_pow₀ (one_le_pow₀ (by linarith))
    calc (16 : ℝ) ≤ 16 * ((β : ℝ) + 1) * (C + 2) := hG1
      _ ≤ 16 * ((β : ℝ) + 1) * (C + 2) * (Real.log x) ^ 4 := le_mul_of_one_le_right (by linarith) hL4
      _ ≤ 16 * ((β : ℝ) + 1) * (C + 2) * (Real.log x) ^ 4 * ((P : ℝ) ^ r) ^ 2 := le_mul_of_one_le_right (by positivity) hPr1
  linarith

theorem junk_le (B1 Cp L R T x r2 xb lg1 : ℝ) (hB1 : 1 ≤ B1) (hCp : 1 ≤ Cp) (hL : 1 ≤ L)
    (hR : 1 ≤ R) (hT : 1 ≤ T) (hx : 0 < x) (hr2 : 0 ≤ r2) (hxb0 : 0 ≤ xb) (hlg0 : 0 ≤ lg1)
    (hB : 8 * B1 * Cp * L ^ 4 * R ^ 2 ≤ T) (hTx : T ^ 4 ≤ x) (hr : r2 ≤ Cp * L)
    (hxb : xb ≤ 2 * x) (hlg : lg1 ≤ 3 * L) :
    B1 + r2 * T + r2 * xb * (R / T) * lg1 ≤ 3 * (x / L ^ 2) * R⁻¹ := by
  have hB10 : 0 < B1 := by linarith
  have hCp0 : 0 < Cp := by linarith
  have hL0 : 0 < L := by linarith
  have hR0 : 0 < R := by linarith
  have hT0 : 0 < T := by linarith
  have hL24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
  have hL34 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
  have hR2 : R ≤ R ^ 2 := by nlinarith
  have hG : B1 * (Cp * L ^ 4 * R ^ 2) ≤ T / 8 := by linarith
  have hG1 : Cp * L ^ 4 * R ^ 2 ≤ T / 8 :=
    (le_mul_of_one_le_left (by positivity) hB1).trans hG
  have hTT : T * T ≤ x := by have h1 : (1 : ℝ) ≤ T ^ 2 := one_le_pow₀ hT; nlinarith [sq_nonneg T]
  have hLR : L ^ 2 * R ≤ Cp * L ^ 4 * R ^ 2 :=
    (mul_le_mul hL24 hR2 hR0.le (by positivity)).trans
      (by simpa [mul_assoc] using le_mul_of_one_le_left (show 0 ≤ L ^ 4 * R ^ 2 by positivity) hCp)
  have h1 : B1 * (L ^ 2 * R) ≤ x :=
    (mul_le_mul_of_nonneg_left hLR hB10.le).trans (hG.trans (by nlinarith))
  have hrLR : r2 * (L ^ 2 * R) ≤ Cp * L ^ 4 * R ^ 2 := by
    calc r2 * (L ^ 2 * R) ≤ (Cp * L) * (L ^ 2 * R) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = Cp * (L ^ 3 * R) := by ring
      _ ≤ Cp * (L ^ 4 * R ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul hL34 hR2 hR0.le (by positivity)) hCp0.le
      _ = _ := by ring
  have h2 : (r2 * T) * (L ^ 2 * R) ≤ x := by
    calc (r2 * T) * (L ^ 2 * R) = (r2 * (L ^ 2 * R)) * T := by ring
      _ ≤ (Cp * L ^ 4 * R ^ 2) * T := mul_le_mul_of_nonneg_right hrLR hT0.le
      _ ≤ (T / 8) * T := mul_le_mul_of_nonneg_right hG1 hT0.le
      _ ≤ x := by nlinarith
  have hrl : r2 * lg1 ≤ (Cp * L) * (3 * L) := mul_le_mul hr hlg hlg0 (by positivity)
  have h3 : (r2 * xb * (R / T) * lg1) * (L ^ 2 * R) ≤ x := by
    rw [show (r2 * xb * (R / T) * lg1) * (L ^ 2 * R) = (r2 * lg1) * (L ^ 2 * R ^ 2) * (xb / T) by field_simp]
    calc (r2 * lg1) * (L ^ 2 * R ^ 2) * (xb / T)
        ≤ ((Cp * L) * (3 * L)) * (L ^ 2 * R ^ 2) * (2 * x / T) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hrl (by positivity))
            (div_le_div_of_nonneg_right hxb hT0.le) (by positivity) (by positivity)
      _ = (6 * (Cp * L ^ 4 * R ^ 2)) * x / T := by ring
      _ ≤ (6 * (T / 8)) * x / T := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx.le) hT0.le
      _ ≤ x := by rw [div_le_iff₀ hT0]; nlinarith
  rw [show 3 * (x / L ^ 2) * R⁻¹ = (3 * x) / (L ^ 2 * R) by field_simp, le_div_iff₀ (by positivity)]
  have e2 : (B1 + r2 * T + r2 * xb * (R / T) * lg1) * (L ^ 2 * R) =
      B1 * (L ^ 2 * R) + (r2 * T) * (L ^ 2 * R) + (r2 * xb * (R / T) * lg1) * (L ^ 2 * R) := by ring
  rw [e2]; linarith

private lemma main_alg (K1 w ρΩ x Ph d L E L2k kf : ℝ) (hPh : Ph ≠ 0) (hd : d ≠ 0) (hL : L ≠ 0)
    (hkf : kf ≠ 0) :
    K1 * (w * ρΩ) * ((2 * x / (Ph * (d * d))) * (1 / (L / 2) ^ 2)) * (E * L2k / kf) =
      8 * K1 * E * (x / L ^ 2) * (ρΩ / d ^ 2) * (w * Ph⁻¹ * L2k / kf) := by
  field_simp; ring

private lemma main_term_Y_bounds {x β a Y k : ℕ} {c C : ℝ} (hc : 1 ≤ c)
    (hβx_nat : β + 16 ≤ x) (hL2 : 0 < Real.log (Real.log (x : ℝ)))
    (hapos : 0 < a) (haa : a * a ≤ x) (hYmul : Y * a ≤ x + β) (hYlt : x + β < (Y + 1) * a)
    (hYle : Y ≤ x + β) (hkC : (k : ℝ) ≤ C * Real.log (Real.log (x : ℝ))) :
    0 < Real.log (x : ℝ) ∧
    (Y : ℝ) / (Real.log ((Y : ℝ) + 16)) ^ 2 ≤ (2 * (x : ℝ) / (a : ℝ)) * (1 / (Real.log (x : ℝ) / 2) ^ 2) ∧
    (Real.log (Real.log ((Y : ℝ) + 16)) + c) ^ k / (k.factorial : ℝ) ≤
      Real.exp ((c + 1) * C) * (Real.log (Real.log (x : ℝ))) ^ k / (k.factorial : ℝ) := by
  have hxr : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 16 ≤ x by omega)
  have hβx : (β : ℝ) + 16 ≤ (x : ℝ) := by exact_mod_cast hβx_nat
  have haRpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hapos
  have haaR : (a : ℝ) * (a : ℝ) ≤ (x : ℝ) := by exact_mod_cast haa
  have hYleR : (Y : ℝ) ≤ (x : ℝ) + (β : ℝ) := by exact_mod_cast hYle
  have hYmulR : (Y : ℝ) * (a : ℝ) ≤ (x : ℝ) + (β : ℝ) := by exact_mod_cast hYmul
  have hYltR : (x : ℝ) + (β : ℝ) < ((Y : ℝ) + 1) * (a : ℝ) := by exact_mod_cast hYlt
  have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hy : (Y : ℝ) ≤ 2 * (x : ℝ) / (a : ℝ) := by rw [le_div_iff₀ haRpos]; linarith
  have hxY : (x : ℝ) ≤ ((Y : ℝ) + 16) ^ 2 := by
    have h_a : (x : ℝ) < ((Y : ℝ) + 16) * (a : ℝ) := by
      have h5 : ((Y : ℝ) + 1) * (a : ℝ) ≤ ((Y : ℝ) + 16) * (a : ℝ) := mul_le_mul_of_nonneg_right (by linarith) haRpos.le
      linarith
    have h6 : (x : ℝ) * (x : ℝ) < (((Y : ℝ) + 16) * (a : ℝ)) * (((Y : ℝ) + 16) * (a : ℝ)) :=
      mul_self_lt_mul_self (by linarith) h_a
    have h7 : (x : ℝ) * ((a : ℝ) * (a : ℝ)) ≤ (x : ℝ) * (x : ℝ) := mul_le_mul_of_nonneg_left haaR (by linarith)
    rw [show (((Y : ℝ) + 16) * (a : ℝ)) * (((Y : ℝ) + 16) * (a : ℝ)) = ((Y : ℝ) + 16) ^ 2 * ((a : ℝ) * (a : ℝ)) by ring] at h6
    have h8 : (x : ℝ) * ((a : ℝ) * (a : ℝ)) < ((Y : ℝ) + 16) ^ 2 * ((a : ℝ) * (a : ℝ)) := by linarith
    exact le_of_lt (lt_of_mul_lt_mul_right h8 (by positivity))
  have hD2 : 2 < Real.log ((Y : ℝ) + 16) := by
    have := log_sixteen_gt
    have : Real.log 16 ≤ Real.log ((Y : ℝ) + 16) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hDL : Real.log (x : ℝ) / 2 ≤ Real.log ((Y : ℝ) + 16) := by
    have h9 : Real.log (x : ℝ) ≤ Real.log (((Y : ℝ) + 16) ^ 2) := Real.log_le_log (by linarith) hxY
    rw [Real.log_pow] at h9; push_cast at h9; linarith
  have hDinv : 1 / (Real.log ((Y : ℝ) + 16)) ^ 2 ≤ 1 / (Real.log (x : ℝ) / 2) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) hDL 2)
  have hYD : (Y : ℝ) / (Real.log ((Y : ℝ) + 16)) ^ 2 ≤ (2 * (x : ℝ) / (a : ℝ)) * (1 / (Real.log (x : ℝ) / 2) ^ 2) := by
    rw [show (Y : ℝ) / (Real.log ((Y : ℝ) + 16)) ^ 2 = (Y : ℝ) * (1 / (Real.log ((Y : ℝ) + 16)) ^ 2) by ring]
    exact mul_le_mul hy hDinv (by positivity) (by positivity)
  have hDle : Real.log ((Y : ℝ) + 16) ≤ 2 * Real.log (x : ℝ) := by
    have h10 : (Y : ℝ) + 16 ≤ (x : ℝ) ^ 2 := by
      have h14 := mul_le_mul_of_nonneg_right hxr (by linarith : (0 : ℝ) ≤ (x : ℝ))
      rw [sq]; linarith
    have h11 : Real.log ((Y : ℝ) + 16) ≤ Real.log ((x : ℝ) ^ 2) := Real.log_le_log (by linarith) h10
    rw [Real.log_pow] at h11; push_cast at h11; linarith
  have hLLle : Real.log (Real.log ((Y : ℝ) + 16)) ≤ Real.log (Real.log (x : ℝ)) + 1 := by
    have h12 : Real.log (Real.log ((Y : ℝ) + 16)) ≤ Real.log (2 * Real.log (x : ℝ)) :=
      Real.log_le_log (by linarith) hDle
    rw [Real.log_mul (by norm_num) hLpos.ne'] at h12
    linarith [Real.log_two_lt_d9]
  have hLL0 : 0 ≤ Real.log (Real.log ((Y : ℝ) + 16)) := Real.log_nonneg (by linarith)
  have hpw := pow_shift (Real.log (Real.log (x : ℝ))) (c + 1) C hL2 (by linarith) k hkC
  have hpw2 : (Real.log (Real.log ((Y : ℝ) + 16)) + c) ^ k ≤
      Real.exp ((c + 1) * C) * (Real.log (Real.log (x : ℝ))) ^ k :=
    (pow_le_pow_left₀ (by linarith) (by linarith) k).trans hpw
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  exact ⟨hLpos, hYD, div_le_div_of_nonneg_right hpw2 hfac.le⟩

theorem main_term (b : ℤ) (hb0 : b ≠ 0) (hbe : Even b) (K1 c C : ℝ) (hK1 : 0 < K1) (hc : 1 ≤ c)
    (hH : ∀ k a Y : ℕ, 1 ≤ a → Nat.Coprime a b.natAbs →
      ((Nf b a (k + 1) Y).card : ℝ) ≤ K1 * CentralSelberg.singular a * (Y : ℝ) /
        (Real.log ((Y : ℝ) + 16)) ^ 2 * (Real.log (Real.log ((Y : ℝ) + 16)) + c) ^ k /
          (k.factorial : ℝ))
    (x r h d : ℕ) (hx : b.natAbs + 16 ≤ x) (hL2 : 0 < Real.log (Real.log (x : ℝ)))
    (hr : (r : ℝ) ≤ C * Real.log (Real.log (x : ℝ)))
    (hd0 : d ≠ 0) (hdc : Nat.Coprime d b.natAbs) (hdP : ∀ p ∈ d.primeFactors, Pb b < p)
    (hT : d * (Pb b) ^ r ≤ Nat.sqrt (Nat.sqrt x))
    (hle : h + 2 * ArithmeticFunction.cardFactors d ≤ r) :
    ((Nf b ((Pb b) ^ h * (d * d)) (r - h - 2 * ArithmeticFunction.cardFactors d + 1)
        ((x + b.natAbs) / ((Pb b) ^ h * (d * d)))).card : ℝ) ≤
      8 * K1 * Real.exp ((c + 1) * C) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
        ((((Pb b : ℝ) / ((Pb b : ℝ) - 1)) ^ (ArithmeticFunction.cardFactors d)) / (d : ℝ) ^ 2) *
        KcBeyondPb.tS (Pb b) (Real.log (Real.log (x : ℝ))) (r - 2 * ArithmeticFunction.cardFactors d) h := by
  have hPp := (Pb_mem b hb0).1
  have hP3 := Pb_ge_three b hb0 hbe
  have hP3r : (3 : ℝ) ≤ (Pb b : ℝ) := by exact_mod_cast hP3
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  set a : ℕ := (Pb b) ^ h * (d * d)
  set Y : ℕ := (x + b.natAbs) / a
  set k : ℕ := r - h - 2 * ArithmeticFunction.cardFactors d
  have hapos : 0 < a := Nat.mul_pos (pow_pos hPp.pos h) (Nat.mul_pos hdpos hdpos)
  have hacop : Nat.Coprime a b.natAbs :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left h ((Nat.Prime.coprime_iff_not_dvd hPp).mpr (Pb_not_dvd b hb0)))
      (Nat.Coprime.mul_left hdc hdc)
  have h1 := hH k a Y hapos hacop
  have hw0 : (0 : ℝ) ≤ (if h = 0 then 1 else ((Pb b : ℝ) - 1) / ((Pb b : ℝ) - 2)) := by
    have := KcBeyondPb.g_ge_one (Pb b) hP3; split_ifs <;> linarith
  have hρ0 : (0 : ℝ) ≤ ((Pb b : ℝ) / ((Pb b : ℝ) - 1)) ^ (ArithmeticFunction.cardFactors d) :=
    pow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have hsing : CentralSelberg.singular a ≤
      (if h = 0 then 1 else ((Pb b : ℝ) - 1) / ((Pb b : ℝ) - 2)) *
        ((Pb b : ℝ) / ((Pb b : ℝ) - 1)) ^ (ArithmeticFunction.cardFactors d) := by
    have s1 := KcSieve.singular_mul_le ((Pb b) ^ h) (d * d) (pow_pos hPp.pos h).ne' (Nat.mul_pos hdpos hdpos).ne'
    rw [singular_sq d hd0] at s1
    exact s1.trans (mul_le_mul (singular_prime_pow_le (Pb b) h hPp hP3) (singular_le_pow (Pb b) d hP3 hdP)
      (by linarith [CentralSelberg.singular_one_le d]) hw0)
  have haa : a * a ≤ x := by
    have hPhr : (Pb b) ^ h ≤ (Pb b) ^ r := Nat.pow_le_pow_right hPp.pos (by omega)
    have ha_le : a ≤ Nat.sqrt (Nat.sqrt x) * Nat.sqrt (Nat.sqrt x) :=
      calc a ≤ (Pb b) ^ r * (d * d) := Nat.mul_le_mul_right _ hPhr
        _ = (d * (Pb b) ^ r) * d := by ring
        _ ≤ (d * (Pb b) ^ r) * (d * (Pb b) ^ r) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right d (pow_pos hPp.pos r))
        _ ≤ _ := Nat.mul_le_mul hT hT
    have hTT : Nat.sqrt (Nat.sqrt x) * Nat.sqrt (Nat.sqrt x) ≤ Nat.sqrt x := by
      have := Nat.sqrt_le' (Nat.sqrt x); rwa [sq] at this
    have hSS : Nat.sqrt x * Nat.sqrt x ≤ x := by have := Nat.sqrt_le' x; rwa [sq] at this
    exact (Nat.mul_le_mul (ha_le.trans hTT) (ha_le.trans hTT)).trans hSS
  have hYlt : x + b.natAbs < (Y + 1) * a := by
    dsimp only [Y]; have := Nat.div_add_mod (x + b.natAbs) a; have := Nat.mod_lt (x + b.natAbs) hapos; nlinarith
  have hkC : (k : ℝ) ≤ C * Real.log (Real.log (x : ℝ)) := by
    have : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show k ≤ r by omega)
    linarith
  obtain ⟨hLpos, hYD, hq⟩ := main_term_Y_bounds hc hx hL2 hapos haa
    (Nat.div_mul_le_self _ _) hYlt (Nat.div_le_self _ _) hkC
  have hq0 : 0 ≤ (Real.log (Real.log ((Y : ℝ) + 16)) + c) ^ k / (k.factorial : ℝ) := by
    have hD2 : 2 < Real.log ((Y : ℝ) + 16) := by
      have := log_sixteen_gt
      have : Real.log 16 ≤ Real.log ((Y : ℝ) + 16) :=
        Real.log_le_log (by norm_num) (by have : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg _; linarith)
      linarith
    have : 0 ≤ Real.log (Real.log ((Y : ℝ) + 16)) := Real.log_nonneg (by linarith)
    exact div_nonneg (pow_nonneg (by linarith) k) (Nat.cast_nonneg _)
  have hstep : K1 * CentralSelberg.singular a * ((Y : ℝ) / (Real.log ((Y : ℝ) + 16)) ^ 2) *
      ((Real.log (Real.log ((Y : ℝ) + 16)) + c) ^ k / (k.factorial : ℝ)) ≤
      K1 * ((if h = 0 then 1 else ((Pb b : ℝ) - 1) / ((Pb b : ℝ) - 2)) *
        ((Pb b : ℝ) / ((Pb b : ℝ) - 1)) ^ (ArithmeticFunction.cardFactors d)) *
        ((2 * (x : ℝ) / (a : ℝ)) * (1 / (Real.log (x : ℝ) / 2) ^ 2)) *
        (Real.exp ((c + 1) * C) * (Real.log (Real.log (x : ℝ))) ^ k / (k.factorial : ℝ)) := by
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsing hK1.le) hYD (by positivity) (by positivity))
      hq hq0 (by positivity)
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have haR : (a : ℝ) = (Pb b : ℝ) ^ h * ((d : ℝ) * (d : ℝ)) := by dsimp only [a]; push_cast; ring
  have halg := main_alg K1 (if h = 0 then 1 else ((Pb b : ℝ) - 1) / ((Pb b : ℝ) - 2))
    (((Pb b : ℝ) / ((Pb b : ℝ) - 1)) ^ (ArithmeticFunction.cardFactors d)) (x : ℝ)
    ((Pb b : ℝ) ^ h) (d : ℝ) (Real.log (x : ℝ)) (Real.exp ((c + 1) * C))
    ((Real.log (Real.log (x : ℝ))) ^ k) (k.factorial : ℝ)
    (pow_ne_zero h (by linarith)) (by exact_mod_cast hd0) hLpos.ne' hfac.ne'
  rw [haR, halg] at hstep
  have hk' : r - 2 * ArithmeticFunction.cardFactors d - h = k := by omega
  unfold KcBeyondPb.tS; rw [hk']
  calc ((Nf b a (k + 1) Y).card : ℝ)
      ≤ K1 * CentralSelberg.singular a * (Y : ℝ) / (Real.log ((Y : ℝ) + 16)) ^ 2 *
          (Real.log (Real.log ((Y : ℝ) + 16)) + c) ^ k / (k.factorial : ℝ) := h1
    _ = K1 * CentralSelberg.singular a * ((Y : ℝ) / (Real.log ((Y : ℝ) + 16)) ^ 2) *
          ((Real.log (Real.log ((Y : ℝ) + 16)) + c) ^ k / (k.factorial : ℝ)) := by ring
    _ ≤ _ := hstep

theorem harm_le (D : Finset ℕ) (N : ℕ) (hD : D ⊆ Finset.Icc 1 N) :
    ∑ d ∈ D, (1 / (d : ℝ)) ≤ 1 + Real.log N := by
  have h1 : ∑ d ∈ D, (1 / (d : ℝ)) ≤ ∑ d ∈ Finset.Icc 1 N, (1 / (d : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hD (fun _ _ _ => by positivity)
  have h2 : ((harmonic N : ℚ) : ℝ) = ∑ d ∈ Finset.Icc 1 N, (1 / (d : ℝ)) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  linarith [harmonic_le_one_add_log N]

theorem cnt_le (D : Finset ℕ) (N T : ℕ) (hD : D ⊆ Finset.Icc 1 N) :
    ∑ d ∈ D, (if d ≤ T then (1 : ℝ) else 0) ≤ (T : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h1 : (D.filter (fun d => d ≤ T)).card ≤ (Finset.Icc 1 T).card := by
    refine Finset.card_le_card fun d hd => ?_
    obtain ⟨hdD, hdT⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hD hdD)).1, hdT⟩
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1; exact_mod_cast h1

end
end KcBeyondPb.Sieve
