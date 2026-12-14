import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.GroupTheory.OrderOfElement
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M13
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.D06

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.Deuring.Exists.SS.HurwitzVal
section
section
namespace RamanujanPetersson
lemma p_odd (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) : p % 2 = 1 := by
  rcases hp.out.eq_two_or_odd with h | h <;> omega
lemma jacobi_neg_four (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    jacobiSym (-4) p = if p % 4 = 3 then -1 else 1 := by
  have h2 := p_odd p hp5
  rw [jacobiSym.mod_right (-4) (Nat.odd_iff.mpr h2)]
  have h16 : p % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have h4 : p % 4 = p % 16 % 4 := by omega
  have e : ((-4 : ℤ).natAbs) = 4 := rfl
  rw [e, show 4 * 4 = 16 by norm_num, h4]
  have : p % 16 % 2 = 1 := by omega
  generalize p % 16 = r at *
  interval_cases r <;> first | omega | decide +kernel
lemma jacobi_neg_three (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    jacobiSym (-3) p = if p % 3 = 2 then -1 else 1 := by
  have h2 := p_odd p hp5
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Fact.out : p.Prime)).1 (by omega)
    omega
  rw [jacobiSym.mod_right (-3) (Nat.odd_iff.mpr h2)]
  have h12 : p % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have h3' : p % 3 = p % 12 % 3 := by omega
  have e : ((-3 : ℤ).natAbs) = 3 := rfl
  rw [e, show 4 * 3 = 12 by norm_num, h3']
  have : p % 12 % 2 = 1 := by omega
  have : p % 12 % 3 ≠ 0 := by omega
  generalize p % 12 = r at *
  interval_cases r <;> first | omega | decide +kernel
lemma hurwitzP_of_not_dvd (p : ℕ) (M : ℤ) (h : ¬ (p : ℤ) ^ 2 ∣ M) : hurwitzP p M = hurwitz M := by
  unfold hurwitzP; rw [ite_eq_right h, sub_zero]
lemma hurwitzP_sq_mul_of_dvd (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (M : ℤ) (hM : 0 < M)
    (hpM : (p : ℤ) ∣ M) : hurwitzP p ((p : ℤ) ^ 2 * M) = hurwitzP p M := by
  rw [hurwitzP_sq_mul p hp.out (by omega) M hM]
  have hJ : jacobiSym (-M) p = 0 := by
    rw [jacobiSym.eq_zero_iff]
    refine ⟨hp.out.ne_zero, fun h1 => ?_⟩
    have h2 : (p : ℤ) ∣ ((-M).gcd (p : ℤ) : ℤ) := Int.dvd_coe_gcd ((dvd_neg).2 hpM) dvd_rfl
    rw [h1] at h2
    have := Int.le_of_dvd (by norm_num) h2
    omega
  rw [hJ]; simp
lemma not_sq_dvd (p : ℕ) [_hp : Fact p.Prime] (_hp5 : 5 ≤ p) (c : ℤ) (hc : 0 < c)
    (hcp : c < (p : ℤ) ^ 2) :
    ¬ (p : ℤ) ^ 2 ∣ c := fun h => by
  have := Int.le_of_dvd hc h
  omega
theorem hurwitzP_four_pow_even (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : 1 ≤ m) :
    hurwitzP p (4 * (p : ℤ) ^ (2 * m)) = if p % 4 = 3 then 1 else 0 := by
  have hp0 : (0 : ℤ) < p := by omega
  have hp25 : (25 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith [show (5 : ℤ) ≤ p by exact_mod_cast hp5]
  induction m, hm using Nat.le_induction with
  | base =>
    have e : 4 * (p : ℤ) ^ (2 * 1) = (p : ℤ) ^ 2 * 4 := by ring
    rw [e, hurwitzP_sq_mul p (Fact.out) (by omega) 4 (by norm_num),
      hurwitzP_of_not_dvd p 4 (not_sq_dvd p hp5 4 (by norm_num) (by omega)),
      show (-(4 : ℤ)) = -4 by rfl]
    have h4 : hurwitz 4 = 1 / 2 := by unfold hurwitz; decide +kernel
    rw [jacobi_neg_four p hp5, h4]
    split_ifs <;> norm_num
  | succ m hm ih =>
    have e : 4 * (p : ℤ) ^ (2 * (m + 1)) = (p : ℤ) ^ 2 * (4 * (p : ℤ) ^ (2 * m)) := by ring
    rw [e, hurwitzP_sq_mul_of_dvd p hp5 _ (by positivity)
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _), ih]
theorem hurwitzP_three_pow_even (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : 1 ≤ m) :
    hurwitzP p (3 * (p : ℤ) ^ (2 * m)) = if p % 3 = 2 then 2 / 3 else 0 := by
  have hp0 : (0 : ℤ) < p := by omega
  have hp25 : (25 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith [show (5 : ℤ) ≤ p by exact_mod_cast hp5]
  induction m, hm using Nat.le_induction with
  | base =>
    have e : 3 * (p : ℤ) ^ (2 * 1) = (p : ℤ) ^ 2 * 3 := by ring
    rw [e, hurwitzP_sq_mul p (Fact.out) (by omega) 3 (by norm_num),
      hurwitzP_of_not_dvd p 3 (not_sq_dvd p hp5 3 (by norm_num) (by omega))]
    have h3 : hurwitz 3 = 1 / 3 := by unfold hurwitz; decide +kernel
    rw [jacobi_neg_three p hp5, h3]
    split_ifs <;> norm_num
  | succ m hm ih =>
    have e : 3 * (p : ℤ) ^ (2 * (m + 1)) = (p : ℤ) ^ 2 * (3 * (p : ℤ) ^ (2 * m)) := by ring
    rw [e, hurwitzP_sq_mul_of_dvd p hp5 _ (by positivity)
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _), ih]
lemma hurwitzPrim_eq_zero_of_mod_four (N : ℤ) (hN : N % 4 = 1) : hurwitzPrim N = 0 := by
  unfold hurwitzPrim
  refine Finset.sum_eq_zero fun x hx => ?_
  exfalso
  simp only [Finset.mem_filter] at hx
  obtain ⟨-, -, hd, -⟩ := hx
  rcases Int.even_or_odd x.2.1 with ⟨r, hr⟩ | ⟨r, hr⟩
  · have : N = 4 * (x.1 * x.2.2 - r * r) := by rw [← hd, hr]; ring
    omega
  · have : N = 4 * (x.1 * x.2.2 - r * r - r - 1) + 3 := by rw [← hd, hr]; ring
    omega
lemma hurwitz_four_mul_prime (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    hurwitz (4 * p) = hurwitzPrim (4 * p) + hurwitzPrim p := by
  have hpos : (0 : ℤ) < 4 * p := by omega
  rw [hurwitz_eq_sum_prim _ hpos]
  have : (Finset.Icc (1 : ℤ) (4 * p)).filter (fun f => f ^ 2 ∣ 4 * (p : ℤ)) = {1, 2} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, -⟩, hd⟩
      have hpf : ¬ (p : ℤ) ∣ f := fun hpf => by
        have h := (pow_dvd_pow_of_dvd hpf 2).trans hd
        have : (p : ℤ) ^ 2 ∣ (p : ℤ) * 4 := by simpa [mul_comm] using h
        have h' : (p : ℤ) ∣ 4 := by
          have := (pow_two (p : ℤ)) ▸ this
          exact (mul_dvd_mul_iff_left (by positivity)).1 this
        have := Int.le_of_dvd (by norm_num) h'
        omega
      have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
      have hcop : IsCoprime (f ^ 2) (p : ℤ) :=
        ((hpi.irreducible.coprime_iff_not_dvd).2 hpf).symm.pow_left
      have h4 : f ^ 2 ∣ 4 := hcop.dvd_of_dvd_mul_right hd
      have := Int.le_of_dvd (by norm_num) h4
      have hf2 : f ≤ 2 := by nlinarith
      omega
    · rintro (rfl | rfl)
      · exact ⟨⟨le_refl _, by omega⟩, by simp⟩
      · exact ⟨⟨by norm_num, by omega⟩, ⟨p, by ring⟩⟩
  rw [this, Finset.sum_pair (by norm_num)]
  norm_num
theorem hurwitzP_four_pow_odd (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (k : ℕ) :
    hurwitzP p (4 * (p : ℤ) ^ (2 * k + 1)) =
      (primFormCount (4 * p) : ℚ) + if p % 4 = 3 then (primFormCount p : ℚ) else 0 := by
  have hp0 : (0 : ℤ) < p := by omega
  induction k with
  | zero =>
    have hp5' : (5 : ℤ) ≤ p := by exact_mod_cast hp5
    have e : 4 * (p : ℤ) ^ (2 * 0 + 1) = 4 * p := by simp
    rw [e, hurwitzP_of_not_dvd p _ (not_sq_dvd p hp5 _ (by omega) (by nlinarith)),
      hurwitz_four_mul_prime p hp5, hurwitzPrim_eq _ (by omega)]
    have u1 : unitCount (4 * (p : ℤ)) = 2 := by
      unfold unitCount; split_ifs with h h' <;> first | rfl | omega
    have u2 : unitCount (p : ℤ) = 2 := by
      unfold unitCount; split_ifs with h h' <;> first | rfl | omega
    have h2 := p_odd p hp5
    have hc : ((4 * p : ℕ) : ℤ) = 4 * (p : ℤ) := by push_cast; ring
    rw [u1]
    by_cases h4 : p % 4 = 3
    · rw [hurwitzPrim_eq _ (by omega), u2, ite_eq_left h4]
      push_cast; ring
    · rw [hurwitzPrim_eq_zero_of_mod_four _ (by omega), ite_eq_right h4]
      push_cast; ring
  | succ k ih =>
    have e : 4 * (p : ℤ) ^ (2 * (k + 1) + 1) = (p : ℤ) ^ 2 * (4 * (p : ℤ) ^ (2 * k + 1)) := by ring
    rw [e, hurwitzP_sq_mul_of_dvd p hp5 _ (by positivity)
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _), ih]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.SS.Even
section
section
namespace RamanujanPetersson
private lemma card_gf (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n ≠ 0) :
    Fintype.card (GaloisField p n) = p ^ n := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n hn
private lemma ringChar_gf (p : ℕ) [Fact p.Prime] (n : ℕ) : ringChar (GaloisField p n) = p :=
  ringChar.eq (GaloisField p n) p
private lemma trace_sq_even (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (a b : ZMod p)
    (hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (h0 : traceFrob (shortW a b) = 0) (m : ℕ) (hm : 1 ≤ m) :
    traceFrob (shortW (algebraMap (ZMod p) (GaloisField p (2 * m)) a)
        (algebraMap (ZMod p) (GaloisField p (2 * m)) b)) ^ 2 = 4 * ((p : ℤ) ^ (2 * m)) := by
  rw [traceFrob_baseChange_of_traceFrob_eq_zero p hp5 a b hab h0 (2 * m) (by omega)]
  rw [ite_eq_right (by simp)]
  have e : ((-(p : ℤ)) ^ m) ^ 2 = (p : ℤ) ^ (2 * m) := by
    rw [← pow_mul, mul_comm, pow_mul, neg_sq, ← pow_mul]
  rw [show 2 * m / 2 = m by omega, mul_pow, e]
  norm_num
private lemma p_mod (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    (p % 4 = 1 ∨ p % 4 = 3) ∧ (p % 3 = 1 ∨ p % 3 = 2) := by
  have h2 : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h | h
    · omega
    · exact h
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  omega
theorem traceCount_zero_ge_even (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : 1 ≤ m) :
    ((p : ℚ) ^ (2 * m) - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ (2 * m)) ≤
      (traceCount (GaloisField p (2 * m)) 0 : ℚ) := by
  rw [hurwitzP_four_pow_even p hp5 m hm]
  by_cases h4 : p % 4 = 3
  swap
  · rw [ite_eq_right h4]; simp
  rw [ite_eq_left h4, mul_one]
  set F := GaloisField p (2 * m)
  have hc : Fintype.card F = p ^ (2 * m) := card_gf p _ (by omega)
  have hF : ringChar F ≠ 2 := by
    rw [ringChar_gf]; intro h; omega
  have hsq1 : IsSquare (-1 : F) := by
    rw [FiniteField.isSquare_neg_one_iff, hc, pow_mul]
    have hodd : p % 2 = 1 := by omega
    have : (p ^ 2) % 4 = 1 := by
      have : p % 4 = 3 := h4
      rw [Nat.pow_mod, this]
    rw [Nat.pow_mod, this]; simp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hns : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; simp [h4]
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  have hab : 4 * (1 : ZMod p) ^ 3 + 27 * (0 : ZMod p) ^ 2 ≠ 0 := by simpa using h4ne
  have h0 := traceFrob_shortW_a_zero_of_not_isSquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega) hns 1 one_ne_zero
  have h4q : traceFrob (shortW (1 : F) 0) ^ 2 = 4 * (Fintype.card F : ℤ) := by
    have := trace_sq_even p hp5 1 0 hab h0 m hm
    simpa [hc] using this
  have hT := card_traceFrob_shortW_a_zero_ge hF hsq1 h4q
  have hcq : (Fintype.card F : ℚ) = (p : ℚ) ^ (2 * m) := by rw [hc]; push_cast; rfl
  have hle : (Finset.univ.filter fun a : F => a ≠ 0 ∧ traceFrob (shortW a 0) = 0).card ≤
      traceCount F 0 := by
    unfold traceCount
    have hinj : Function.Injective (fun a : F => (a, (0 : F))) := fun x y h => by
      simpa using congrArg Prod.fst h
    rw [← Finset.card_image_of_injective _ hinj]
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨a, ⟨ha, ht⟩, rfl⟩ := hx
    refine ⟨?_, ht⟩
    have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero hF
    have : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 ^ 2 := by norm_num
      rw [this]; exact pow_ne_zero _ h2F
    simpa using mul_ne_zero this (pow_ne_zero 3 ha)
  have := hT.trans (by exact_mod_cast hle :
      ((Finset.univ.filter fun a : F => a ≠ 0 ∧ traceFrob (shortW a 0) = 0).card : ℚ) ≤
        (traceCount F 0 : ℚ))
  rwa [hcq] at this
theorem traceCount_ge_of_sq_eq_even (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : 1 ≤ m)
    (t : ℤ) (ht : t ^ 2 = (p : ℤ) ^ (2 * m)) :
    ((p : ℚ) ^ (2 * m) - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ (2 * m) - t ^ 2) ≤
      (traceCount (GaloisField p (2 * m)) t : ℚ) := by
  rw [ht, show 4 * (p : ℤ) ^ (2 * m) - (p : ℤ) ^ (2 * m) = 3 * (p : ℤ) ^ (2 * m) by ring,
    hurwitzP_three_pow_even p hp5 m hm]
  by_cases h3 : p % 3 = 2
  swap
  · rw [ite_eq_right h3]; simp
  rw [ite_eq_left h3]
  set F := GaloisField p (2 * m)
  have hc : Fintype.card F = p ^ (2 * m) := card_gf p _ (by omega)
  have hF : ringChar F ≠ 2 := by
    rw [ringChar_gf]; intro h; omega
  have hF3 : ringChar F ≠ 3 := by
    rw [ringChar_gf]; intro h; omega
  have hcard3 : Fintype.card F % 3 = 1 := by
    rw [hc, pow_mul, Nat.pow_mod, Nat.pow_mod p, h3]
    norm_num
  have h3p : (3 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h27 : (27 : ZMod p) ≠ 0 := by
    have : (27 : ZMod p) = 3 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero _ h3p
  have hab : 4 * (0 : ZMod p) ^ 3 + 27 * (1 : ZMod p) ^ 2 ≠ 0 := by simpa using h27
  have hcp : Fintype.card (ZMod p) % 3 = 2 := by rw [ZMod.card]; exact h3
  have h0 := traceFrob_shortW_zero_b_of_card_mod_three (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega) hcp 1 one_ne_zero
  have h4q : traceFrob (shortW 0 (1 : F)) ^ 2 = 4 * (Fintype.card F : ℤ) := by
    have := trace_sq_even p hp5 0 1 hab h0 m hm
    simpa [hc] using this
  have ht' : t ^ 2 = Fintype.card F := by rw [hc]; exact_mod_cast ht
  have hT := card_traceFrob_shortW_zero_b_ge hF hF3 hcard3 h4q t ht'
  have hcq : (Fintype.card F : ℚ) = (p : ℚ) ^ (2 * m) := by rw [hc]; push_cast; rfl
  have hle : (Finset.univ.filter fun b : F => b ≠ 0 ∧ traceFrob (shortW 0 b) = t).card ≤
      traceCount F t := by
    unfold traceCount
    have hinj : Function.Injective (fun b : F => ((0 : F), b)) := fun x y h => by
      simpa using congrArg Prod.snd h
    rw [← Finset.card_image_of_injective _ hinj]
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨b, ⟨hb, htb⟩, rfl⟩ := hx
    refine ⟨?_, htb⟩
    have h27F : (27 : F) ≠ 0 := by
      have h3F : (3 : F) ≠ 0 := by
        intro h
        apply hF3
        have : ringChar F ∣ 3 := ringChar.dvd (by exact_mod_cast h)
        exact (Nat.prime_dvd_prime_iff_eq (by rw [ringChar_gf]; exact Fact.out)
          Nat.prime_three).mp this
      have : (27 : F) = 3 ^ 3 := by norm_num
      rw [this]; exact pow_ne_zero _ h3F
    simpa using mul_ne_zero h27F (pow_ne_zero 2 hb)
  have := hT.trans (by exact_mod_cast hle :
      ((Finset.univ.filter fun b : F => b ≠ 0 ∧ traceFrob (shortW 0 b) = t).card : ℚ) ≤
        (traceCount F t : ℚ))
  rw [hcq] at this
  linarith
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.SS.AutBound
section
section
namespace RamanujanPetersson
open TauCeti.Isogeny
theorem no_sq_pow_eq (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : Odd n)
    (b c : ℤ) (k : ℕ) (hk : k = 1 ∨ k = 3) (hb : b ≠ 0)
    (h : b ^ 2 * (p : ℤ) ^ n = k * c ^ 2) : False := by
  have hc : c ≠ 0 := by
    rintro rfl
    have h0 : b ^ 2 * (p : ℤ) ^ n = 0 := by simpa using h
    exact (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))) h0
  have h' : b.natAbs ^ 2 * p ^ n = k * c.natAbs ^ 2 := by
    have := congrArg Int.natAbs h
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hb' : b.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hb
  have hc' : c.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hc
  have hk0 : k ≠ 0 := by rcases hk with rfl | rfl <;> norm_num
  have hkp : multiplicity p k = 0 := by
    apply multiplicity_eq_zero_of_not_dvd
    rcases hk with rfl | rfl
    · simpa using hp.out.one_lt.ne'
    · intro hd; have := Nat.le_of_dvd (by norm_num) hd; omega
  have := congrArg (multiplicity p) h'
  rw [Nat.multiplicity_mul (pow_ne_zero _ hb') (pow_ne_zero _ hp.out.ne_zero),
    Nat.multiplicity_mul hk0 (pow_ne_zero _ hc'), Nat.multiplicity_pow b.natAbs 2,
    Nat.multiplicity_pow c.natAbs 2, Nat.multiplicity_prime_pow, hkp] at this
  obtain ⟨j, hj⟩ := hn
  omega
variable {F : Type*} [Field F] [Finite F] {A : WeierstrassCurve.Affine F} [A.IsElliptic]
omit [Finite F] in
theorem eq_one_or_neg_one_of_degree_eq_one (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ)
    (hn : Odd n) (π : Hom A A) (hcomm : ∀ w : Hom A A, π * w = w * π) (hπ : π.dual = -π)
    (hππ : π * π = -(((p : ℤ) ^ n : ℤ) : Hom A A)) (z : Hom A A) (hz : z.degree = 1) :
    z = 1 ∨ z = -1 := by
  have key : ∀ a b : ℤ, a • (1 : Hom A A) = b • (1 : Hom A A) → a = b := fun a b h => by
    simpa [Int.smul_one_eq_cast] using h
  set τ : ℤ := QuadraticMap.polar (fun h : Hom A A ↦ (h.degree : ℤ)) z 1 with hτ
  have hz2 : z * z = τ • z - (1 : ℤ) • (1 : Hom A A) := by
    have := Hom.mul_self_eq_polar_smul_sub_degree z
    rw [hz, Nat.cast_one] at this
    exact this
  set x : Hom A A := 2 • z - τ • 1 with hx
  have hxd : x.dual = -x := Hom.dual_two_nsmul_sub_polar_smul_one z
  have hxx : x * x = -((x.degree : ℤ) • (1 : Hom A A)) :=
    Hom.mul_self_eq_neg_degree_of_dual_eq_neg hxd
  have hxx' : x * x = (τ ^ 2 - 4) • (1 : Hom A A) := by
    simp only [hx, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, hz2]
    module
  have hdeg : (x.degree : ℤ) = 4 - τ ^ 2 := by
    have := key (-(x.degree : ℤ)) (τ ^ 2 - 4) (by rw [neg_smul, ← hxx, hxx'])
    omega
  have hx' : x = (2 : Hom A A) * z - (τ : Hom A A) := by
    simp [hx, two_mul, two_smul]
  have hxπ : x * π = π * x := (hcomm x).symm
  have hθd : (π * x).dual = π * x := by
    have h1 : (π * x).dual = x.dual * π.dual := Hom.dual_comp π x
    rw [h1, hxd, hπ, neg_mul_neg, hxπ]
  set tθ : ℤ := QuadraticMap.polar (fun h : Hom A A ↦ (h.degree : ℤ)) (π * x) 1 with htθ
  have h2θ : (2 : Hom A A) * (π * x) = (tθ : Hom A A) := by
    have h := Hom.dual_eq_polar_smul_one_sub (π * x)
    rw [hθd, Int.smul_one_eq_cast] at h
    rw [two_mul]
    rw [eq_sub_iff_add_eq] at h
    exact h
  have hθθ : (π * x) * (π * x) = π * π * (x * x) := by
    calc (π * x) * (π * x) = π * (x * π) * x := by simp only [mul_assoc]
      _ = π * (π * x) * x := by rw [hxπ]
      _ = π * π * (x * x) := by simp only [mul_assoc]
  have hmain : (tθ : Hom A A) * tθ = ((4 * ((p : ℤ) ^ n) * (x.degree : ℤ) : ℤ) : Hom A A) := by
    rw [← h2θ]
    calc (2 : Hom A A) * (π * x) * (2 * (π * x)) = 4 * ((π * x) * (π * x)) := by
          noncomm_ring
      _ = _ := by
          rw [hθθ, hππ, hxx, Int.smul_one_eq_cast]
          push_cast; noncomm_ring
  have ht : tθ * tθ = 4 * ((p : ℤ) ^ n) * (x.degree : ℤ) := by
    have := hmain
    rw [← Int.cast_mul] at this
    exact_mod_cast this
  have hd0 : (0 : ℤ) ≤ x.degree := by positivity
  rcases (Nat.eq_zero_or_pos x.degree) with h0 | hpos
  · have hx0 : x = 0 := (Hom.degree_eq_zero_iff x).mp h0
    have hτ2 : τ ^ 2 = 4 := by
      rw [h0] at hdeg
      simpa using hdeg.symm ▸ (by omega : (4 : ℤ) - τ ^ 2 = 0) |> fun h => by nlinarith
    have hτ : τ = 2 ∨ τ = -2 := by
      have : (τ - 2) * (τ + 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; omega
      · right; omega
    rw [hx'] at hx0
    have h2ne : (2 : Hom A A) ≠ 0 := two_ne_zero
    rcases hτ with hτe | hτe
    · rw [hτe] at hx0
      left
      have : (2 : Hom A A) * (z - 1) = 0 := by
        have : (2 : Hom A A) * z - ((2 : ℤ) : Hom A A) = 0 := hx0
        push_cast at this
        rw [mul_sub, mul_one]; exact this
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h2ne
      · exact sub_eq_zero.mp h
    · rw [hτe] at hx0
      right
      have : (2 : Hom A A) * (z + 1) = 0 := by
        have : (2 : Hom A A) * z - ((-2 : ℤ) : Hom A A) = 0 := hx0
        push_cast at this
        rw [mul_add, mul_one]; rw [sub_neg_eq_add] at this; exact this
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h2ne
      · exact eq_neg_of_add_eq_zero_left h
  · exfalso
    have hτ4 : τ ^ 2 < 4 := by omega
    have hτ1 : -1 ≤ τ ∧ τ ≤ 1 := by constructor <;> nlinarith
    have hq' : (p : ℤ) ^ n = (p : ℤ) ^ n := rfl
    obtain ⟨hl, hu⟩ := hτ1
    have hcases : τ = -1 ∨ τ = 0 ∨ τ = 1 := by omega
    rcases hcases with h | h | h
    · have hd : (x.degree : ℤ) = 3 := by rw [hdeg, h]; norm_num
      rw [hd] at ht
      exact no_sq_pow_eq p hp5 n hn 6 tθ 3 (Or.inr rfl) (by norm_num) (by push_cast; nlinarith)
    · have hd : (x.degree : ℤ) = 4 := by rw [hdeg, h]; norm_num
      rw [hd] at ht
      exact no_sq_pow_eq p hp5 n hn 4 tθ 1 (Or.inl rfl) (by norm_num) (by push_cast; nlinarith)
    · have hd : (x.degree : ℤ) = 3 := by rw [hdeg, h]; norm_num
      rw [hd] at ht
      exact no_sq_pow_eq p hp5 n hn 6 tθ 3 (Or.inr rfl) (by norm_num) (by push_cast; nlinarith)
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Tate.LocalTateSS
section
noncomputable section
namespace RamanujanPetersson
theorem hom_mul_comm_of_sq_lt {F : Type*} [Field F] [Fintype F]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (ht : W.frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ))
    (α β : TauCeti.Isogeny.Hom W.toAffine W.toAffine) : α * β = β * α := by
  have ht' : W.frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ) := by
    rwa [Nat.card_eq_fintype_card]
  exact SS.hom_mul_comm W (SS.frobenius_notMem_range_of_sq_lt W ht') α β
theorem finrank_hom_of_sq_lt {F : Type*} [Field F] [Fintype F]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (ht : W.frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ)) :
    Module.finrank ℤ (TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 2 := by
  have ht' : W.frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ) := by
    rwa [Nat.card_eq_fintype_card]
  exact SS.finrank_hom W (SS.frobenius_notMem_range_of_sq_lt W ht')
theorem exists_generator_torsion_of_sq_lt {F : Type*} [Field F] [Fintype F]
    {p : ℕ} [Fact p.Prime] [CharP F p] (hp5 : 5 ≤ p) (W : WeierstrassCurve F) [W.IsElliptic]
    (ht : W.frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ)) (N : ℕ) (hN0 : 0 < N)
    (hN : N.Coprime p) [DecidableEq (AlgebraicClosure F)] :
    ∃ P : (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point, N • P = 0 ∧
      ∀ Q : (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point, N • Q = 0 →
        ∃ α : TauCeti.Isogeny.Hom W.toAffine W.toAffine,
          (α.map (algebraMap F (AlgebraicClosure F))).pointMap P = Q := by
  classical
  obtain ⟨P, hP, hgen⟩ := exists_generator_of_prime_pow (endAct W) N hN0 (fun ℓ hℓ hℓN => by
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have hne : ℓ ≠ p := by
      rintro rfl
      exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : ℓ.Prime)).1 hN.symm hℓN |>.elim
    exact exists_generator_prime_pow W ht ℓ hne (N.factorization ℓ))
  exact ⟨P, hP, fun Q hQ => by
    obtain ⟨r, hr⟩ := hgen Q hQ
    exact ⟨r, by rw [← endAct_apply]; exact hr⟩⟩
abbrev commEnd {F : Type*} [Field F] [Fintype F] [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] (ht : W.frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ)) :
    CommRing (TauCeti.Isogeny.Hom W.toAffine W.toAffine) :=
  { (inferInstance : Ring (TauCeti.Isogeny.Hom W.toAffine W.toAffine)) with
    mul_comm := hom_mul_comm_of_sq_lt W ht }
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.SS.OddEndPhi
section
noncomputable section
namespace RamanujanPetersson
open WeierstrassCurve WeierstrassCurve.Affine
lemma shortW_map {F K : Type*} [CommRing F] [CommRing K] (f : F →+* K) (a b : F) :
    (shortW a b).map f = shortW (f a) (f b) := by
  ext <;> simp [shortW]
universe u
theorem exists_phi (p : ℕ) [Fact p.Prime] {F : Type u} [Field F] (ι : ZMod p →+* F)
    (a b : ZMod p) [(shortW a b).IsElliptic] (h0 : traceFrob (shortW a b) = 0)
    (V : WeierstrassCurve F) (hV : V = (shortW a b).map ι) [V.IsElliptic] :
    ∃ φ : TauCeti.Isogeny.Hom V.toAffine V.toAffine,
      φ * φ = -((p : ℤ) : TauCeti.Isogeny.Hom V.toAffine V.toAffine) ∧
      ∀ (K : Type u) [Field K] [Algebra F K] [DecidableEq K]
        (x y : K) (h : (V.toAffine.map (algebraMap F K)).Nonsingular x y),
        ∃ h' : (V.toAffine.map (algebraMap F K)).Nonsingular (x ^ p) (y ^ p),
          (φ.map (algebraMap F K)).pointMap (Point.some x y h) = Point.some (x ^ p) (y ^ p) h' := by
  subst hV
  classical
  have hπ : TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.frobeniusIsogeny (shortW a b).toAffine) *
      TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.frobeniusIsogeny (shortW a b).toAffine) =
      -((p : ℤ) : TauCeti.Isogeny.Hom (shortW a b).toAffine (shortW a b).toAffine) := by
    have h := TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny
      (shortW a b).toAffine
    rw [TauCeti.Isogeny.Hom.mul_def, h, ← traceFrob_eq_frobeniusTrace, h0, zero_smul,
      zero_sub, Nat.card_zmod, nsmul_eq_mul, ← TauCeti.Isogeny.Hom.one_def, mul_one]
    simp
  refine ⟨(TauCeti.Isogeny.Hom.ofIsogeny
    (TauCeti.Isogeny.frobeniusIsogeny (shortW a b).toAffine)).map ι, ?_, ?_⟩
  · have := congrArg (TauCeti.Isogeny.Hom.mapRingHom ι) hπ
    rw [map_mul, map_neg, map_intCast] at this
    simpa only [TauCeti.Isogeny.Hom.mapRingHom_apply] using this
  · intro K _ _ _ x y hxy
    let P : (((shortW a b).map ι).toAffine.map (algebraMap F K)).Point := Point.some x y hxy
    rw [TauCeti.Isogeny.Hom.map_map]
    let : Algebra (ZMod p) K := ((algebraMap F K).comp ι).toAlgebra
    have h1 := TauCeti.Isogeny.Hom.pointMap_ofIsogeny_baseChangeFrobenius (K := K)
      (shortW a b).toAffine P
    have h2 : ((TauCeti.Isogeny.Hom.ofIsogeny
        (TauCeti.Isogeny.frobeniusIsogeny (shortW a b).toAffine)).map
          ((algebraMap F K).comp ι)).pointMap P =
        (TauCeti.Isogeny.Hom.ofIsogeny
          (TauCeti.Isogeny.baseChangeFrobenius K (shortW a b).toAffine)).pointMap P := by
      rw [TauCeti.Isogeny.Hom.ofIsogeny_map, TauCeti.Isogeny.baseChangeFrobenius_def]; rfl
    have h3 := h2.trans h1
    have hm := Point.map_some (FiniteField.frobeniusAlgHom (ZMod p) K)
      (W' := (shortW a b).toAffine) (x := x) (y := y) hxy
    simp only [FiniteField.coe_frobeniusAlgHom, ZMod.card] at hm
    exact ⟨_, h3.trans hm⟩
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.SS.OddEndTors
section
noncomputable section
namespace RamanujanPetersson
open WeierstrassCurve WeierstrassCurve.Affine
section TwoTorsion
variable {K : Type*} [Field K] [DecidableEq K] {A B : K} {W : WeierstrassCurve K}
omit [DecidableEq K] in
lemma shortW_psi2 (hW : W = shortW A B) (x y : K) :
    W.toAffine.polynomialY.evalEval x y = 2 * y := by
  subst hW
  simp [shortW, evalEval_polynomialY]
omit [DecidableEq K] in
lemma shortW_equation_iff (hW : W = shortW A B) (x y : K) :
    W.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + A * x + B := by
  subst hW
  simp [equation_iff, shortW]
omit [DecidableEq K] in
lemma shortW_nonsingular_of_root (hW : W = shortW A B) (hd : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {x : K} (hx : x ^ 3 + A * x + B = 0) : W.toAffine.Nonsingular x 0 := by
  have hW' := hW
  subst hW
  rw [nonsingular_iff, equation_iff]
  refine ⟨by simp [shortW]; linear_combination -hx, ?_⟩
  left
  simp only [shortW]
  intro h
  apply hd
  have h3 : 3 * x ^ 2 + A = 0 := by simp at h; linear_combination -h
  have hA : A = -3 * x ^ 2 := by linear_combination h3
  have hB : B = 2 * x ^ 3 := by linear_combination hx - x * h3
  rw [hA, hB]; ring
lemma shortW_some_add_self (hW : W = shortW A B) {x : K} (h : W.toAffine.Nonsingular x 0) :
    Point.some x 0 h + Point.some x 0 h = 0 := by
  rw [Point.some_add_self_eq_zero_iff, shortW_psi2 hW]; simp
lemma shortW_two_torsion (h2 : (2 : K) ≠ 0) (hW : W = shortW A B) {P : W.toAffine.Point}
    (hP : P + P = 0) :
    P = 0 ∨ ∃ (x : K) (h : W.toAffine.Nonsingular x 0), x ^ 3 + A * x + B = 0 ∧
      P = Point.some x 0 h := by
  rcases P with _ | ⟨x, y, h⟩
  · exact Or.inl rfl
  right
  have hψ := (Point.some_add_self_eq_zero_iff h).1 hP
  rw [shortW_psi2 hW] at hψ
  have hy : y = 0 := by
    rcases mul_eq_zero.1 hψ with h | h
    · exact absurd h h2
    · exact h
  subst hy
  have := (shortW_equation_iff hW x 0).1 h.1
  exact ⟨x, h, by linear_combination -this, rfl⟩
end TwoTorsion
section Roots
open Polynomial
lemma exists_eq_of_pow_eq (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] (κ : ZMod p →+* K) {x : K}
    (hx : x ^ p = x) : ∃ c : ZMod p, κ c = x := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hq : (X ^ p - X : K[X]) ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hp1
  have hdeg : (X ^ p - X : K[X]).natDegree = p := Polynomial.natDegree_X_pow_sub_X hp1
  set S : Finset K := (X ^ p - X : K[X]).roots.toFinset with hS
  have hSc : S.card ≤ p := by
    calc S.card ≤ Multiset.card (X ^ p - X : K[X]).roots := Multiset.toFinset_card_le _
      _ ≤ (X ^ p - X : K[X]).natDegree := card_roots' _
      _ = p := hdeg
  set T : Finset K := Finset.univ.image κ with hT
  have hTc : T.card = p := by
    rw [hT, Finset.card_image_of_injective _ κ.injective, Finset.card_univ, ZMod.card]
  have hTS : T ⊆ S := by
    intro y hy
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
    rw [hS, Multiset.mem_toFinset, mem_roots hq]
    simp [IsRoot.def, ← map_pow, ZMod.pow_card]
  have := Finset.eq_of_subset_of_card_le hTS (by omega)
  have hxS : x ∈ S := by
    rw [hS, Multiset.mem_toFinset, mem_roots hq]
    simp [IsRoot.def, hx]
  rw [← this] at hxS
  obtain ⟨c, -, hc⟩ := Finset.mem_image.1 hxS
  exact ⟨c, hc⟩
lemma exists_three_roots {K : Type*} [Field K] [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (A B : K) :
    ∃ r₁ r₂ r₃ : K, ∀ x : K, x ^ 3 + A * x + B = (x - r₁) * (x - r₂) * (x - r₃) := by
  obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root (X ^ 3 + C A * X + C B : K[X]) (by
    have : (X ^ 3 + C A * X + C B : K[X]).degree = 3 := by compute_degree!
    rw [this]; norm_num)
  simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hr₁
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (-3 * r₁ ^ 2 - 4 * A)
  refine ⟨r₁, (-r₁ + s) / 2, (-r₁ - s) / 2, fun x => ?_⟩
  field_simp
  have hB : B = -(r₁ ^ 3 + A * r₁) := by linear_combination hr₁
  subst hB
  linear_combination (-(x - r₁)) * hs
end Roots
section Fix
universe u
open TauCeti.Isogeny
lemma pointMap_fix_of_half {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
    [DecidableEq K] {V : WeierstrassCurve F} [V.IsElliptic]
    [(V.toAffine.map (algebraMap F K)).IsElliptic] (φ ω : Hom V.toAffine V.toAffine) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (hω : 2 * ω = (ε : Hom V.toAffine V.toAffine) * φ + 1)
    (Q : (V.toAffine.map (algebraMap F K)).Point) (hQ : Q + Q = 0) :
    (φ.map (algebraMap F K)).pointMap Q = Q := by
  have h := congrArg (Hom.mapRingHom (algebraMap F K)) hω
  simp only [map_mul, map_add, map_one, map_intCast, map_ofNat, Hom.mapRingHom_apply] at h
  have h0 : ((2 : Hom (V.toAffine.map (algebraMap F K)) (V.toAffine.map (algebraMap F K))) *
      ω.map (algebraMap F K)).pointMap Q = 0 := by
    rw [two_mul, Hom.add_pointMap, ← Hom.pointMap_add, hQ, Hom.pointMap_zero]
  rw [h] at h0
  rcases hε with rfl | rfl
  · simp only [Int.cast_one, one_mul] at h0
    rw [Hom.add_pointMap, Hom.one_def, Hom.id_pointMap] at h0
    exact (eq_neg_of_add_eq_zero_left h0).trans (neg_eq_of_add_eq_zero_left hQ)
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h0
    rw [Hom.add_pointMap, Hom.one_def, Hom.id_pointMap, Hom.neg_pointMap] at h0
    exact neg_add_eq_zero.1 h0
lemma two_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
  have := Nat.le_of_dvd (by norm_num) h'
  omega
theorem exists_split_of_half (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) {F : Type u} [Field F]
    (ι : ZMod p →+* F) (a b : ZMod p) (hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (V : WeierstrassCurve F) (hV : V = shortW (ι a) (ι b)) [V.IsElliptic]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] [DecidableEq K]
    [(V.toAffine.map (algebraMap F K)).IsElliptic]
    (φ ω : Hom V.toAffine V.toAffine)
    (hφ : ∀ (x y : K) (h : (V.toAffine.map (algebraMap F K)).Nonsingular x y),
        ∃ h' : (V.toAffine.map (algebraMap F K)).Nonsingular (x ^ p) (y ^ p),
          (φ.map (algebraMap F K)).pointMap (Point.some x y h) = Point.some (x ^ p) (y ^ p) h')
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (hω : 2 * ω = (ε : Hom V.toAffine V.toAffine) * φ + 1) :
    ∃ e₁ e₂ e₃ : ZMod p, ∀ X : ZMod p,
      X ^ 3 + a * X + b = (X - e₁) * (X - e₂) * (X - e₃) := by
  set κ : ZMod p →+* K := (algebraMap F K).comp ι with hκ
  have h2 : (2 : K) ≠ 0 := by
    intro h
    apply two_ne_zero_zmod p hp5
    apply κ.injective
    rw [map_ofNat, map_zero]
    exact h
  have hVK : V.toAffine.map (algebraMap F K) = shortW (κ a) (κ b) := by
    change V.map (algebraMap F K) = _
    rw [hV, shortW_map]; rfl
  have hd : 4 * (κ a) ^ 3 + 27 * (κ b) ^ 2 ≠ 0 := by
    intro h; apply hab; apply κ.injective
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero]; exact h
  obtain ⟨r₁, r₂, r₃, hr⟩ := exists_three_roots h2 (κ a) (κ b)
  have hroot : ∀ r : K, r ^ 3 + κ a * r + κ b = 0 → ∃ c : ZMod p, κ c = r := by
    intro r hr0
    have hns := shortW_nonsingular_of_root hVK hd hr0
    have hQ := shortW_some_add_self hVK hns
    have hfix := pointMap_fix_of_half K φ ω ε hε hω _ hQ
    obtain ⟨h', he⟩ := hφ r 0 hns
    rw [he] at hfix
    exact exists_eq_of_pow_eq p κ (Point.some.inj hfix).1
  obtain ⟨c₁, hc₁⟩ := hroot r₁ (by rw [hr r₁]; ring)
  obtain ⟨c₂, hc₂⟩ := hroot r₂ (by rw [hr r₂]; ring)
  obtain ⟨c₃, hc₃⟩ := hroot r₃ (by rw [hr r₃]; ring)
  refine ⟨c₁, c₂, c₃, fun X => κ.injective ?_⟩
  simp only [map_add, map_mul, map_pow, map_sub, hc₁, hc₂, hc₃]
  exact hr (κ X)
end Fix
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.SS.OddEndGB
section
noncomputable section
namespace RamanujanPetersson
universe u
open WeierstrassCurve WeierstrassCurve.Affine TauCeti.Isogeny
theorem not_all_poly_of_split (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) {F : Type u} [Field F]
    (ι : ZMod p →+* F) (a b : ZMod p) (hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (V : WeierstrassCurve F) (hV : V = shortW (ι a) (ι b)) [V.IsElliptic]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] [DecidableEq K]
    [(V.toAffine.map (algebraMap F K)).IsElliptic]
    (φ : Hom V.toAffine V.toAffine)
    (hφ : ∀ (x y : K) (h : (V.toAffine.map (algebraMap F K)).Nonsingular x y),
        ∃ h' : (V.toAffine.map (algebraMap F K)).Nonsingular (x ^ p) (y ^ p),
          (φ.map (algebraMap F K)).pointMap (Point.some x y h) = Point.some (x ^ p) (y ^ p) h')
    (e₁ e₂ e₃ : ZMod p)
    (hs : ∀ X : ZMod p, X ^ 3 + a * X + b = (X - e₁) * (X - e₂) * (X - e₃))
    (hgen : ∃ P : (V.toAffine.map (algebraMap F K)).Point, 2 • P = 0 ∧
      ∀ Q : (V.toAffine.map (algebraMap F K)).Point, 2 • Q = 0 →
        ∃ α : Hom V.toAffine V.toAffine, (α.map (algebraMap F K)).pointMap P = Q) :
    ¬ ∀ z : Hom V.toAffine V.toAffine, ∃ uv : ℤ × ℤ,
      z = ((uv.1 : ℤ) : Hom V.toAffine V.toAffine) +
        ((uv.2 : ℤ) : Hom V.toAffine V.toAffine) * φ := by
  intro H
  set κ : ZMod p →+* K := (algebraMap F K).comp ι with hκ
  have h2p : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp5
  have h2 : (2 : K) ≠ 0 := by
    intro h
    apply h2p
    apply κ.injective
    rw [map_ofNat, map_zero]
    exact h
  have hVK : V.toAffine.map (algebraMap F K) = shortW (κ a) (κ b) := by
    change V.map (algebraMap F K) = _
    rw [hV, shortW_map]; rfl
  have hd : 4 * (κ a) ^ 3 + 27 * (κ b) ^ 2 ≠ 0 := by
    intro h; apply hab; apply κ.injective
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero]; exact h
  have hs0 := hs 0
  have hs1 := hs 1
  have hsm := hs (-1)
  have hsum : e₁ + e₂ + e₃ = 0 := by
    apply mul_left_cancel₀ h2p
    linear_combination hs1 + hsm - 2 * hs0
  have ha : a = e₁ * e₂ + e₁ * e₃ + e₂ * e₃ := by
    apply mul_left_cancel₀ h2p
    linear_combination hs1 - hsm
  have hb : b = -(e₁ * e₂ * e₃) := by linear_combination hs0
  have hid : ∀ x : K, x ^ 3 + κ a * x + κ b = (x - κ e₁) * (x - κ e₂) * (x - κ e₃) := by
    intro x
    have h1 := congrArg κ hsum
    have h2' := congrArg κ ha
    have h3 := congrArg κ hb
    simp only [map_add, map_mul, map_neg, map_zero] at h1 h2' h3
    rw [h2', h3]
    linear_combination (x ^ 2) * h1
  have hrootK : ∀ i : ZMod p, i = e₁ ∨ i = e₂ ∨ i = e₃ →
      (κ i) ^ 3 + κ a * κ i + κ b = 0 := by
    intro i hi
    rw [hid]
    rcases hi with rfl | rfl | rfl <;> ring
  have hfix : ∀ Q : (V.toAffine.map (algebraMap F K)).Point, Q + Q = 0 →
      (φ.map (algebraMap F K)).pointMap Q = Q := by
    intro Q hQ
    rcases shortW_two_torsion h2 hVK hQ with rfl | ⟨x, hx, hxr, rfl⟩
    · exact Hom.pointMap_zero _
    · obtain ⟨h', he⟩ := hφ x 0 hx
      rw [he]
      have hx3 : (x - κ e₁) * (x - κ e₂) * (x - κ e₃) = 0 := by rw [← hid]; exact hxr
      have hxp : x ^ p = x := by
        rcases mul_eq_zero.1 hx3 with h | h
        · rcases mul_eq_zero.1 h with h | h
          · rw [sub_eq_zero.1 h, ← map_pow, ZMod.pow_card]
          · rw [sub_eq_zero.1 h, ← map_pow, ZMod.pow_card]
        · rw [sub_eq_zero.1 h, ← map_pow, ZMod.pow_card]
      simp only [hxp, zero_pow (Fact.out : p.Prime).ne_zero]
  obtain ⟨P, hP2, hP⟩ := hgen
  have hPP : P + P = 0 := by rw [← two_nsmul]; exact hP2
  have hPfix := hfix P hPP
  have hzs : ∀ k : ℤ, k • P = 0 ∨ k • P = P := by
    intro k
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · left; rw [mul_comm, mul_zsmul, two_zsmul, hPP, zsmul_zero]
    · right; rw [add_zsmul, mul_comm, mul_zsmul, two_zsmul, hPP, zsmul_zero, zero_add, one_zsmul]
  have hcast : ∀ (n : ℤ) (Q : (V.toAffine.map (algebraMap F K)).Point),
      ((n : Hom (V.toAffine.map (algebraMap F K)) (V.toAffine.map (algebraMap F K)))).pointMap Q
        = n • Q := by
    intro n Q
    rw [← Int.smul_one_eq_cast, Hom.zsmul_pointMap, Hom.one_def, Hom.id_pointMap]
  have hα : ∀ α : Hom V.toAffine V.toAffine, ∃ k : ℤ,
      (α.map (algebraMap F K)).pointMap P = k • P := by
    intro α
    obtain ⟨⟨u, v⟩, hα⟩ := H α
    refine ⟨u + v, ?_⟩
    have h := congrArg (Hom.mapRingHom (algebraMap F K)) hα
    simp only [map_mul, map_add, map_intCast, Hom.mapRingHom_apply] at h
    rw [h, Hom.add_pointMap, Hom.mul_def, Hom.comp_pointMap, hPfix, hcast, hcast, add_zsmul]
  have hQ : ∀ i : ZMod p, (i = e₁ ∨ i = e₂ ∨ i = e₃) →
      ∃ hn : (V.toAffine.map (algebraMap F K)).Nonsingular (κ i) 0,
        Point.some (κ i) 0 hn = P := by
    intro i hi
    have hn := shortW_nonsingular_of_root hVK hd (hrootK i hi)
    refine ⟨hn, ?_⟩
    obtain ⟨α, hαP⟩ := hP (Point.some (κ i) 0 hn) (by
      rw [two_nsmul]; exact shortW_some_add_self hVK hn)
    obtain ⟨k, hk⟩ := hα α
    rw [hk] at hαP
    rcases hzs k with h | h
    · rw [h] at hαP
      exact absurd hαP.symm (by simp)
    · rw [h] at hαP; exact hαP.symm
  obtain ⟨hn1, h1⟩ := hQ e₁ (Or.inl rfl)
  obtain ⟨hn2, h2'⟩ := hQ e₂ (Or.inr (Or.inl rfl))
  have hee : e₁ = e₂ := by
    have := (Point.some.inj (h1.trans h2'.symm)).1
    exact κ.injective this
  apply hab
  have he3 : e₃ = -(e₁ + e₂) := by linear_combination hsum
  rw [ha, hb, he3, ← hee]
  ring
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.SS.OddEndMain
section
noncomputable section
namespace RamanujanPetersson
abbrev bcAB (p n : ℕ) [Fact p.Prime] (x : ZMod p × ZMod p) : GaloisField p n × GaloisField p n :=
  (algebraMap (ZMod p) (GaloisField p n) x.1, algebraMap (ZMod p) (GaloisField p n) x.2)
theorem endBasis_core (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : Odd n)
    (x : ZMod p × ZMod p) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    (h0 : traceFrob (shortW x.1 x.2) = 0)
    [(shortW (bcAB p n x).1 (bcAB p n x).2).IsElliptic] :
    ∃ ω : EndF (bcAB p n x),
      (∀ z : EndF (bcAB p n x), ∃! uv : ℤ × ℤ,
        z = ((uv.1 : ℤ) : EndF (bcAB p n x)) + ((uv.2 : ℤ) : EndF (bcAB p n x)) * ω) ∧
      ((ω ^ 2 = ((0 : ℤ) : EndF (bcAB p n x)) * ω - ((p : ℤ) : EndF (bcAB p n x)) ∧
        (endIndex (bcAB p n x) : ℤ) ^ 2 * (4 * p) = 4 * (p : ℤ) ^ n ∧
        ¬ ∃ e₁ e₂ e₃ : ZMod p, ∀ X : ZMod p,
          X ^ 3 + x.1 * X + x.2 = (X - e₁) * (X - e₂) * (X - e₃)) ∨
       (p % 4 = 3 ∧ (∃ e₁ e₂ e₃ : ZMod p, ∀ X : ZMod p,
          X ^ 3 + x.1 * X + x.2 = (X - e₁) * (X - e₂) * (X - e₃)) ∧
        ω ^ 2 = ((1 : ℤ) : EndF (bcAB p n x)) * ω - (((p + 1) / 4 : ℤ) : EndF (bcAB p n x)) ∧
        (endIndex (bcAB p n x) : ℤ) ^ 2 * p = 4 * (p : ℤ) ^ n)) := by
  classical
  have hn1 : 1 ≤ n := hn.pos
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp5
  have hE0 : (shortW x.1 x.2).IsElliptic := shortW_isElliptic h2 _ _ hx
  set F := GaloisField p n
  set ι : ZMod p →+* F := algebraMap (ZMod p) F with hι
  set x' := bcAB p n x with hx'
  have hcard : Nat.card F = p ^ n := GaloisField.card p n (by omega)
  have ht0 : traceFrob (shortW x'.1 x'.2) = 0 := by
    have := traceFrob_baseChange_of_traceFrob_eq_zero p hp5 x.1 x.2 hx h0 n hn1
    rw [ite_eq_left hn] at this; exact this
  let : Fintype F := Fintype.ofFinite F
  have htr : (shortW x'.1 x'.2).frobeniusTrace = 0 := by
    rw [← traceFrob_eq_frobeniusTrace]; exact ht0
  have hlt : (shortW x'.1 x'.2).frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ) := by
    rw [htr, ← Nat.card_eq_fintype_card, hcard]
    have : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
    push_cast; positivity
  have hfin := finrank_hom_of_sq_lt (shortW x'.1 x'.2) hlt
  let : CommRing (EndF x') := commEnd (shortW x'.1 x'.2) hlt
  have : Module.Finite ℤ (EndF x') :=
    SS.module_finite_hom (shortW x'.1 x'.2)
      (SS.frobenius_notMem_range_of_sq_lt (shortW x'.1 x'.2) (by rwa [Nat.card_eq_fintype_card]))
  have hV' : shortW x'.1 x'.2 = shortW (ι x.1) (ι x.2) := rfl
  have hV : shortW x'.1 x'.2 = (shortW x.1 x.2).map ι := by rw [shortW_map]
  obtain ⟨φ, hφφ, hφpt⟩ := exists_phi p ι x.1 x.2 h0 (shortW x'.1 x'.2) hV
  have hπ0 : frobEnd x' * frobEnd x' = -((p ^ n : ℕ) : EndF x') := by
    have h := TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny
      (shortW x'.1 x'.2).toAffine
    rw [TauCeti.Isogeny.Hom.mul_def]
    unfold frobEnd
    rw [h, htr, zero_smul, zero_sub, nsmul_eq_mul, hcard, ← TauCeti.Isogeny.Hom.one_def, mul_one]
  have hπ' : frobEnd x' ^ 2 = -((p ^ n : ℕ) : EndF x') := by rw [sq]; exact hπ0
  have hφ' : φ ^ 2 = -(p : EndF x') := by rw [sq, hφφ]; push_cast; rfl
  obtain ⟨c, hc, hcases⟩ := endBasis_dichotomy (R := EndF x') hfin p (Fact.out) hp5 n hn
    (frobEnd x') φ hπ' hφ'
  have hend : endIndex x' = c := by
    unfold endIndex
    rw [dite_eq_left (inferInstance : (shortW x'.1 x'.2).IsElliptic)]
    exact hc
  rcases hcases with ⟨hb, hidx⟩ | ⟨hp4, ω, hb, hω, ⟨ε, hε, h2ω⟩, hidx⟩
  · refine ⟨φ, hb, Or.inl ⟨?_, ?_, ?_⟩⟩
    · rw [sq, hφφ]; simp
    · rw [hend]; exact hidx
    · rintro ⟨e₁, e₂, e₃, hs⟩
      have : CharP F p := inferInstance
      obtain ⟨P, hP2, hPgen⟩ := exists_generator_torsion_of_sq_lt (F := F) hp5
        (shortW x'.1 x'.2) hlt 2 (by norm_num) (by
          rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (Fact.out)]
          intro h; have := Nat.le_of_dvd (by norm_num) h; omega)
      exact not_all_poly_of_split p hp5 ι x.1 x.2 hx (shortW x'.1 x'.2) hV'
        (AlgebraicClosure F) φ (hφpt (AlgebraicClosure F)) e₁ e₂ e₃ hs ⟨P, hP2, hPgen⟩
        (fun z => (hb z).exists)
  · refine ⟨ω, hb, Or.inr ⟨hp4, ?_, hω, ?_⟩⟩
    · exact exists_split_of_half p hp5 ι x.1 x.2 hx (shortW x'.1 x'.2) hV'
        (AlgebraicClosure F) φ ω (hφpt (AlgebraicClosure F)) ε hε h2ω
    · rw [hend]; exact hidx
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.SS.OddEnd
section
noncomputable section
namespace RamanujanPetersson
theorem autCard_le_two_of_traceFrob_zero (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ)
    (hn : Odd n) (y : GaloisField p n × GaloisField p n) (hy : 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0)
    (h0 : traceFrob (shortW y.1 y.2) = 0) : autCard y ≤ 2 := by
  classical
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    rw [← map_ofNat (algebraMap (ZMod p) (GaloisField p n)) 2]
    intro h
    have := (map_eq_zero_iff _ (algebraMap (ZMod p) (GaloisField p n)).injective).mp h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast this)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h3 : (3 : GaloisField p n) ≠ 0 := by
    rw [← map_ofNat (algebraMap (ZMod p) (GaloisField p n)) 3]
    intro h
    have := (map_eq_zero_iff _ (algebraMap (ZMod p) (GaloisField p n)).injective).mp h
    have := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast this)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have : (shortW y.1 y.2).IsElliptic := shortW_isElliptic h2 _ _ hy
  rw [autCard_eq_card_units h2 h3 y hy]
  by_contra hlt
  rw [not_le] at hlt
  set W := (shortW y.1 y.2).toAffine with hW
  set π : TauCeti.Isogeny.Hom W W :=
    TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.frobeniusIsogeny W) with hπdef
  have hcard : Nat.card (GaloisField p n) = p ^ n :=
    GaloisField.card p n (by rintro rfl; simp at hn)
  have htr : (shortW y.1 y.2).frobeniusTrace = 0 := by
    rw [← traceFrob_eq_frobeniusTrace]; exact h0
  have hππ : π * π = -((((p : ℤ) ^ n : ℤ)) : TauCeti.Isogeny.Hom W W) := by
    have := TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W
    rw [TauCeti.Isogeny.Hom.mul_def]
    rw [this, htr, hcard]
    simp
  have hπ : π.dual = -π := by
    have := TauCeti.Isogeny.ofIsogeny_dualFrobeniusIsogeny W
    rw [hπdef, TauCeti.Isogeny.Hom.dual_ofIsogeny, TauCeti.Isogeny.dual_frobeniusIsogeny, this, htr]
    simp
  have hcomm : ∀ w : TauCeti.Isogeny.Hom W W, π * w = w * π := fun w =>
    TauCeti.Isogeny.Hom.frobenius_comp w
  have hsub : (Set.univ : Set (TauCeti.Isogeny.Hom W W)ˣ) ⊆ {1, -1} := by
    intro u _
    have := eq_one_or_neg_one_of_degree_eq_one p hp5 n hn π hcomm hπ hππ
      (u : TauCeti.Isogeny.Hom W W) (TauCeti.Isogeny.Hom.degree_coe_units u)
    rcases this with h | h
    · left; exact Units.ext h
    · right; exact Units.ext (by simpa using h)
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_univ] at this
  have h2' : ({1, -1} : Set (TauCeti.Isogeny.Hom W W)ˣ).ncard ≤ 2 :=
    (Set.ncard_insert_le _ _).trans (by simp)
  omega
theorem exists_endBasis_sqrt (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : Odd n)
    (x : ZMod p × ZMod p) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    (h0 : traceFrob (shortW x.1 x.2) = 0)
    (hns : p % 4 = 1 ∨ ¬ ∃ e₁ e₂ e₃ : ZMod p, ∀ X : ZMod p,
      X ^ 3 + x.1 * X + x.2 = (X - e₁) * (X - e₂) * (X - e₃))
    [(shortW (bcAB p n x).1 (bcAB p n x).2).IsElliptic] :
    ∃ ω : EndF (bcAB p n x),
      (∀ z : EndF (bcAB p n x), ∃! uv : ℤ × ℤ,
        z = ((uv.1 : ℤ) : EndF (bcAB p n x)) + ((uv.2 : ℤ) : EndF (bcAB p n x)) * ω) ∧
      ω ^ 2 = ((0 : ℤ) : EndF (bcAB p n x)) * ω - ((p : ℤ) : EndF (bcAB p n x)) ∧
      (endIndex (bcAB p n x) : ℤ) ^ 2 * (4 * p) = 4 * (p : ℤ) ^ n := by
  obtain ⟨ω, hb, h⟩ := endBasis_core p hp5 n hn x hx h0
  rcases h with ⟨h1, h2, -⟩ | ⟨h4, h5, -, -⟩
  · exact ⟨ω, hb, h1, h2⟩
  · rcases hns with h | h
    · omega
    · exact absurd h5 h
theorem exists_endBasis_half (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (_hp4 : p % 4 = 3) (n : ℕ)
    (hn : Odd n) (x : ZMod p × ZMod p) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    (h0 : traceFrob (shortW x.1 x.2) = 0)
    (hs : ∃ e₁ e₂ e₃ : ZMod p, ∀ X : ZMod p,
      X ^ 3 + x.1 * X + x.2 = (X - e₁) * (X - e₂) * (X - e₃))
    [(shortW (bcAB p n x).1 (bcAB p n x).2).IsElliptic] :
    ∃ ω : EndF (bcAB p n x),
      (∀ z : EndF (bcAB p n x), ∃! uv : ℤ × ℤ,
        z = ((uv.1 : ℤ) : EndF (bcAB p n x)) + ((uv.2 : ℤ) : EndF (bcAB p n x)) * ω) ∧
      ω ^ 2 = ((1 : ℤ) : EndF (bcAB p n x)) * ω - (((p + 1) / 4 : ℤ) : EndF (bcAB p n x)) ∧
      (endIndex (bcAB p n x) : ℤ) ^ 2 * p = 4 * (p : ℤ) ^ n := by
  obtain ⟨ω, hb, h⟩ := endBasis_core p hp5 n hn x hx h0
  rcases h with ⟨-, -, h3⟩ | ⟨-, -, h1, h2⟩
  · exact absurd hs h3
  · exact ⟨ω, hb, h1, h2⟩
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.SS.CM
section
section
namespace RamanujanPetersson
open TauCeti.Isogeny in
theorem exists_separableDegree_eq_one_of_sq_eq_neg (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p]
    (W : WeierstrassCurve κ) [W.IsElliptic] (δ : Hom W.toAffine W.toAffine)
    (hδ : δ * δ + (p : ℤ) • (1 : Hom W.toAffine W.toAffine) = 0) :
    ∃ φ : TauCeti.Isogeny W.toAffine W.toAffine, φ.separableDegree = 1 ∧
      Hom.ofIsogeny φ * Hom.ofIsogeny φ - (0 : ℤ) • Hom.ofIsogeny φ +
        ((p : ℤ) ^ 1) • (1 : Hom W.toAffine W.toAffine) = 0 := by
  have hpp : p.Prime := Fact.out
  have hrel : δ * δ - (0 : ℤ) • δ + (p : ℤ) • (1 : Hom W.toAffine W.toAffine) = 0 := by
    rw [zero_smul, sub_zero]; exact hδ
  have hd := degree_eq_of_quadratic 0 (p : ℤ) (by positivity) δ hrel
  have hne : δ ≠ 0 := fun h => by
    rw [h, Hom.degree_zero] at hd; simp at hd; omega
  set φ := Hom.toIsogeny hne with hφ
  have ho : Hom.ofIsogeny φ = δ := Hom.ofIsogeny_toIsogeny hne
  have hdeg : φ.degree = p := by
    have := Hom.degree_ofIsogeny φ
    rw [ho] at this; omega
  refine ⟨φ, ?_, by rw [ho, pow_one]; exact hrel⟩
  have hmul := separableDegree_mul_inseparableDegree φ
  rw [hdeg] at hmul
  have hdvd : φ.separableDegree ∣ p := ⟨_, hmul.symm⟩
  rcases (Nat.dvd_prime hpp).1 hdvd with h | h
  · exact h
  exfalso
  have hsep : Algebra.IsSeparable (φ.comp φ).fieldPullback.fieldRange W.toAffine.FunctionField := by
    rw [← separableDegree_eq_degree_iff_isSeparable, separableDegree_comp, degree_comp, h, hdeg]
  have h1 := (isSeparable_iff_pullbackDifferential_ne_zero (φ.comp φ)).1 hsep
  apply h1
  rw [← Hom.pullbackDifferential_ofIsogeny, ← Hom.ofIsogeny_comp_ofIsogeny, ho, ← Hom.mul_def]
  have : δ * δ = (-(p : ℤ)) • Hom.id W.toAffine := by
    rw [neg_smul, ← Hom.one_def]; exact eq_neg_of_add_eq_zero_left hδ
  rw [this, Hom.pullbackDifferential_zsmul_id_invariantDifferential,
    WeierstrassCurve.Affine.zsmul_invariantDifferential_eq_zero_iff]
  simp
private theorem natCast_ne_zero_zmod (p : ℕ) [Fact p.Prime] (_hp5 : 5 ≤ p) (m : ℕ) (_hm : 0 < m)
    (_hm' : m < 28) (hpm : ¬ p ∣ m) : ((m : ℕ) : ZMod p) ≠ 0 := fun h =>
  hpm ((ZMod.natCast_eq_zero_iff m p).1 h)
theorem exists_traceFrob_zero_zmod (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∃ x : ZMod p × ZMod p, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = 0 := by
  have hpp : p.Prime := Fact.out
  have hr : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have h4 : ((4 : ℕ) : ZMod p) ≠ 0 :=
    natCast_ne_zero_zmod p hp5 4 (by norm_num) (by norm_num) (fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega)
  have h27 : ((27 : ℕ) : ZMod p) ≠ 0 :=
    natCast_ne_zero_zmod p hp5 27 (by norm_num) (by norm_num) (fun h => by
      have h3 : p ∣ 3 ^ 3 := by simpa using h
      have := Nat.le_of_dvd (by norm_num) (hpp.dvd_of_dvd_pow h3); omega)
  by_cases h3 : p % 4 = 3
  · refine ⟨(1, 0), by simpa using h4, ?_⟩
    refine traceFrob_shortW_a_zero_of_not_isSquare hr ?_ 1 one_ne_zero
    intro h
    have := ZMod.exists_sq_eq_neg_one_iff.1 h
    omega
  by_cases h2 : p % 3 = 2
  · refine ⟨(0, 1), by simpa using h27, ?_⟩
    exact traceFrob_shortW_zero_b_of_card_mod_three hr (by rw [hcard]; exact h2) 1 one_ne_zero
  obtain ⟨κ, _, _, _, _, W, _, γ, hγ⟩ := exists_reduction_cm p hp5 0 1 p
    (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.ofNat_pos,
            mul_pos_iff_of_pos_left, Int.natCast_pos]; exact_mod_cast hpp.pos) (by
      intro h
      have : (p : ℤ) ∣ 1 := by
        have := (Int.dvd_add_right (dvd_refl (p : ℤ))).1 (by simpa [add_comm] using h)
        simpa using this
      have := Int.le_of_dvd one_pos this
      omega)
  have hδ : (γ - (1 : ℤ) • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine)) *
      (γ - (1 : ℤ) • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine)) +
      (p : ℤ) • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 0 := by
    rw [← hγ]
    simp only [mul_sub, sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_smul, add_smul]
    module
  obtain ⟨φ, hφ, hrel⟩ := exists_separableDegree_eq_one_of_sq_eq_neg p hp5 W _ hδ
  obtain ⟨x, hx, htr⟩ := exists_traceFrob_eq_of_separableDegree_eq_one p hp5 1 le_rfl 0
    (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_one, Nat.ofNat_pos,
            mul_pos_iff_of_pos_left, Int.natCast_pos]; exact_mod_cast hpp.pos) W φ hφ hrel
  have hcard1 : Fintype.card (GaloisField p 1) = Fintype.card (ZMod p) := by
    rw [hcard, ← Nat.card_eq_fintype_card, GaloisField.card p 1 one_ne_zero, pow_one]
  let e : GaloisField p 1 ≃+* ZMod p := FiniteField.ringEquivOfCardEq hcard1
  refine ⟨(e x.1, e x.2), ?_, ?_⟩
  · intro h
    apply hx
    apply e.injective
    simpa [map_add, map_mul, map_pow, map_ofNat] using h
  · rw [← htr, ← traceFrob_map_ringEquiv (shortW x.1 x.2) e]
    congr 1
    simp [shortW, WeierstrassCurve.map]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.SSEnd
section
noncomputable section
namespace RamanujanPetersson
open TauCeti.Isogeny
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def SSHyp (x : F × F) [(shortW x.1 x.2).IsElliptic] : Prop :=
  (shortW x.1 x.2).frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ)
def SSEnd (x : F × F) [(shortW x.1 x.2).IsElliptic] (_h : SSHyp x) : Type _ :=
  Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine
namespace SSEnd
variable (x : F × F) [(shortW x.1 x.2).IsElliptic] (h : SSHyp x)
instance : CommRing (SSEnd x h) where
  toRing := inferInstanceAs (Ring (Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine))
  mul_comm := by
    dsimp only [SSEnd]
    exact SS.hom_mul_comm _ (SS.frobenius_notMem_range_of_sq_lt _ h)
instance : IsDomain (SSEnd x h) :=
  inferInstanceAs (IsDomain (Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine))
instance : CharZero (SSEnd x h) :=
  inferInstanceAs (CharZero (Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine))
def ringEquiv : SSEnd x h ≃+* Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine :=
  RingEquiv.refl _
end SSEnd
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.Defs
section
noncomputable section
namespace RamanujanPetersson
namespace FSS
open TauCeti TauCeti.Isogeny Waterhouse
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]
def actO (x : F × F) [(shortW x.1 x.2).IsElliptic] (hW : SSHyp x)
    (α : SSEnd x hW) : AddMonoid.End (GeomPt (shortW x.1 x.2)) :=
  actEnd (shortW x.1 x.2) (SSEnd.ringEquiv x hW α)
def torsionIdeal (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : SSHyp x) (𝔞 : Ideal (SSEnd x hW)) :
    AddSubgroup (GeomPt (shortW x.1 x.2)) :=
  { carrier := {P | ∀ α ∈ 𝔞, actO x hW α P = 0}, add_mem' := fun {P Q} hP hQ α hα => by rw [map_add, hP α hα, hQ α hα, add_zero]
    zero_mem' := fun α _ => map_zero _
    neg_mem' := fun {P} hP α hα => by rw [map_neg, hP α hα, neg_zero]
  }
def annOf (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : SSHyp x) (G : AddSubgroup (GeomPt (shortW x.1 x.2))) :
    Ideal (SSEnd x hW) :=
  { carrier := {α | ∀ P ∈ G, actO x hW α P = 0}, add_mem' := fun {α β} hα hβ P hP => by
      have h1 := hα P hP
      have h2 := hβ P hP
      have e : actO x hW (α + β) P = actO x hW α P + actO x hW β P := by
        simp only [actO, map_add]; rfl
      change actO x hW (α + β) P = 0
      rw [e, h1, h2, add_zero]
    zero_mem' := fun P _ => by simp [actO]
    smul_mem' := fun c {α} hα P hP => by
      have h1 := hα P hP
      have e : actO x hW (c • α) P = actO x hW c (actO x hW α P) := by
        simp only [actO, smul_eq_mul, map_mul]; rfl
      change actO x hW (c • α) P = 0
      rw [e, h1, map_zero]
  }
private theorem zeroAfterCommute {R A : Type*} [CommRing R] [AddCommGroup A]
    (u : R → AddMonoid.End A) (hm : ∀ x y, u (x*y) = u x * u y)
    (a b : R) (P : A) (h : u a P = 0) : u a (u b P) = 0 := by
  change (u a * u b) P = 0
  rw [← hm, mul_comm, hm]
  change u b (u a P) = 0
  rw [h, map_zero]
omit [DecidableEq F] in
theorem act_mem_torsionIdeal (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : SSHyp x) (𝔞 : Ideal (SSEnd x hW))
    (α : Isogeny.Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)
    {P : GeomPt (shortW x.1 x.2)} (hP : P ∈ torsionIdeal x hW 𝔞) :
    act α P ∈ torsionIdeal x hW 𝔞 := by
  intro γ hγ
  set α' : SSEnd x hW := (SSEnd.ringEquiv x hW).symm α with hα'
  have e1 : act α = actO x hW α' := by
    simp only [actO, hα', RingEquiv.apply_symm_apply]; rfl
  have hm : ∀ a b : SSEnd x hW, actO x hW (a * b) = actO x hW a * actO x hW b :=
    fun a b => by simp only [actO, map_mul]
  change actO x hW γ (act α P) = 0
  rw [e1]
  exact zeroAfterCommute (actO x hW) hm γ α' P (hP γ hγ)
end FSS
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.RepsAux
section
noncomputable section
namespace RamanujanPetersson
namespace FSS
open TauCeti.Isogeny
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
omit [DecidableEq F] in
theorem qord_ssEnd (x : F × F) [(shortW x.1 x.2).IsElliptic] (hW : SSHyp x) :
    Nonempty (QOrd (SSEnd x hW)) := by
  have hπ := SS.frobenius_notMem_range_of_sq_lt (shortW x.1 x.2) hW
  set e := SSEnd.ringEquiv x hW with he
  let eℤ : SSEnd x hW ≃ₗ[ℤ] Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine :=
    e.toAddEquiv.toIntLinearEquiv
  have : Module.Finite ℤ (Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) :=
    SS.module_finite_hom (shortW x.1 x.2) hπ
  have : Module.Finite ℤ (SSEnd x hW) := Module.Finite.equiv eℤ.symm
  have hrange : ∀ r : SSEnd x hW,
      e r ∈ Set.range (Int.cast : ℤ → Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) ↔
        r ∈ Set.range (Int.cast : ℤ → SSEnd x hW) := by
    intro r
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, e.injective (by rw [map_intCast, hk])⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, (map_intCast e k).symm⟩
  refine exists_qord (SSEnd x hW) (by
    rw [eℤ.finrank_eq]; exact SS.finrank_hom (shortW x.1 x.2) hπ) ?_ ?_
  · intro n r hn h
    have : n • e r ∈
        Set.range (Int.cast : ℤ → Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) := by
      have := (hrange (n • r)).2 h
      rwa [map_zsmul] at this
    exact (hrange r).1 (Hom.mem_range_of_zsmul_mem_range
      (ι := Int.castRingHom (Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine))
      Int.cast_injective hn this)
  · intro s m u hu hnot
    refine disc_neg_of_not_int (shortW x.1 x.2).toAffine s m (e u) ?_
      (fun h => hnot ((hrange u).1 h))
    have h1 := congrArg e hu
    simp only [map_pow, map_sub, map_mul, map_intCast] at h1
    simpa [sq, zsmul_eq_mul] using h1
end FSS
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.Reps
section
noncomputable section
namespace RamanujanPetersson
namespace FSS
open TauCeti
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]
omit [DecidableEq F] [DecidableEq (AlgebraicClosure F)] [ExpChar F p] in
theorem exists_rep_coprime (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : SSHyp x) (c : ClassGroup (SSEnd x hW)) :
    ∃ (𝔞 : Ideal (SSEnd x hW))
      (h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (SSEnd x hW))
        (FractionRing (SSEnd x hW)))),
      invClass 𝔞 h = c ∧ (Nat.card (SSEnd x hW ⧸ 𝔞)).Coprime p := by
  classical
  obtain ⟨Q⟩ := qord_ssEnd x hW
  obtain ⟨I, hI, hcls, hcop⟩ := Q.exists_invt_coprime p (Fact.out : p.Prime).pos c
  exact ⟨I, hI.isUnit, hcls, hcop⟩
end FSS
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.EndQBasis
section
noncomputable section
namespace RamanujanPetersson
namespace FSS
open TauCeti TauCeti.Isogeny
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
omit [DecidableEq F] in
theorem nonempty_qBasis_ssEnd (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : SSHyp x) : Nonempty (QBasis (SSEnd x hW)) := by
  classical
  have ht' : (shortW x.1 x.2).frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ) := hW
  obtain ⟨ω, hω⟩ := exists_basis_one_omega (shortW x.1 x.2) ht'
  set φ := SSEnd.ringEquiv x hW with hφ
  refine ⟨⟨φ.symm ω,
    QuadraticMap.polar
      (fun h : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine ↦ (h.degree : ℤ)) ω 1,
    (ω.degree : ℤ), ?_, ?_⟩⟩
  · intro z
    obtain ⟨uv, h, huniq⟩ := hω (φ z)
    refine ⟨uv, φ.injective ?_, fun uv' h' => huniq uv' ?_⟩
    · simpa [map_add, map_mul, map_intCast] using h
    · simpa [map_add, map_mul, map_intCast] using congrArg φ h'
  · apply φ.injective
    have h := Hom.mul_self_eq_polar_smul_sub_degree ω
    have e1 : (QuadraticMap.polar
          (fun h : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine ↦ (h.degree : ℤ))
          ω 1 : ℤ) • ω =
        ((QuadraticMap.polar
          (fun h : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine ↦ (h.degree : ℤ))
          ω 1 : ℤ) : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) * ω :=
      zsmul_eq_mul _ _
    have e2 : ((ω.degree : ℤ)) • (1 : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) =
        ((ω.degree : ℤ) : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) := zsmul_one _
    rw [e1, e2] at h
    simpa [map_sub, map_mul, map_pow, map_intCast, pow_two] using h
end FSS
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.TorsionGeom
section
noncomputable section
namespace RamanujanPetersson
namespace FSS
open TauCeti TauCeti.Isogeny Waterhouse
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]
omit [DecidableEq F] in
theorem exists_torsion_equiv (hp5 : 5 ≤ p) (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : SSHyp x) (Q : QBasis (SSEnd x hW)) (N : ℕ) [NeZero N]
    (hN : N.Coprime p) :
    ∃ e : QuotN N (O := SSEnd x hW) ≃ {R : GeomPt (shortW x.1 x.2) // N • R = 0},
      ∀ (a : SSEnd x hW) (z : QuotN N (O := SSEnd x hW)),
        (e (Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) a * z) : GeomPt (shortW x.1 x.2)) =
          actO x hW a (e z) := by
  classical
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have : CharP F p := charP_of_expChar_fact
  obtain ⟨P, hPN, hPgen⟩ := exists_generator_torsion_of_sq_lt hp5 (shortW x.1 x.2)
    (by simpa [SSHyp, Nat.card_eq_fintype_card] using hW) N hN0 hN
  have hadd : ∀ (a b : SSEnd x hW) (R : GeomPt (shortW x.1 x.2)),
      actO x hW (a + b) R = actO x hW a R + actO x hW b R := fun a b R => by
    simp only [actO, map_add]; rfl
  have hmul : ∀ (a b : SSEnd x hW) (R : GeomPt (shortW x.1 x.2)),
      actO x hW (a * b) R = actO x hW a (actO x hW b R) := fun a b R => by
    simp only [actO, map_mul]; rfl
  have hnat : ∀ (n : ℕ) (R : GeomPt (shortW x.1 x.2)), actO x hW (n : SSEnd x hW) R = n • R :=
    fun n R => by
      simp only [actO, map_natCast]; rfl
  have hzero : ∀ R : GeomPt (shortW x.1 x.2), actO x hW (0 : SSEnd x hW) R = 0 := fun R => by
    simp only [actO, map_zero]; rfl
  let f : SSEnd x hW → GeomPt (shortW x.1 x.2) := fun α => actO x hW α P
  have hfJ : ∀ r : SSEnd x hW, f (r * (N : SSEnd x hW)) = 0 := fun r => by
    change actO x hW (r * (N : SSEnd x hW)) P = 0
    rw [hmul, hnat, hPN]
    exact (actO x hW r).map_zero
  let ev : QuotN N (O := SSEnd x hW) → GeomPt (shortW x.1 x.2) :=
    fun a => f (Ideal.Quotient.mk_surjective a).choose
  have ev_mk :
      ∀ z : SSEnd x hW, ev (Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) z) = f z := by
    intro z
    change f (Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) z)).choose = f z
    set w :=
      (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) z)).choose
    have hw : Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) w =
        Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) z :=
      (Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) z)).choose_spec
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hw
    obtain ⟨r, hr⟩ := hw
    have : w = z + r * (N : SSEnd x hW) := by rw [hr]; ring
    change f w = f z
    rw [this]
    change actO x hW (z + r * (N : SSEnd x hW)) P = actO x hW z P
    rw [hadd]
    have := hfJ r
    change actO x hW (r * (N : SSEnd x hW)) P = 0 at this
    rw [this, add_zero]
  have hev_mem : ∀ z, N • ev z = 0 := by
    intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [ev_mk]
    change N • actO x hW w P = 0
    rw [← hnat, ← hmul, mul_comm, hmul, hnat, hPN]
    exact (actO x hW w).map_zero
  have hev_act : ∀ (a : SSEnd x hW) (z : QuotN N (O := SSEnd x hW)),
      ev (Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) a * z) = actO x hW a (ev z) := by
    intro a z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_mul, ev_mk, ev_mk]
    exact hmul a w P
  have : Finite (QuotN N (O := SSEnd x hW)) := finite_quotN Q N
  let g : QuotN N (O := SSEnd x hW) → {R : GeomPt (shortW x.1 x.2) // N • R = 0} :=
    fun z => ⟨ev z, hev_mem z⟩
  have hsurj : Function.Surjective g := by
    rintro ⟨R, hR⟩
    obtain ⟨α, hα⟩ := hPgen R hR
    refine ⟨Ideal.Quotient.mk _ ((SSEnd.ringEquiv x hW).symm α), Subtype.ext ?_⟩
    change ev _ = R
    rw [ev_mk]
    change actO x hW ((SSEnd.ringEquiv x hW).symm α) P = R
    simp only [actO, RingEquiv.apply_symm_apply]
    exact (Hom.pointMapHom_apply (α.map (algebraMap F (AlgebraicClosure F))) P).trans hα
  have hK : (N : AlgebraicClosure F) ≠ 0 := by
    have : ExpChar (AlgebraicClosure F) p :=
      expChar_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
    have : CharP (AlgebraicClosure F) p :=
      (TauCeti.CompatE.expChar_prime_iff (R := AlgebraicClosure F) Fact.out).1 ‹_›
    intro h0
    rw [CharP.cast_eq_zero_iff (AlgebraicClosure F) p] at h0
    exact (Fact.out : p.Prime).one_lt.ne' (hN.symm.eq_one_of_dvd h0)
  have hcardE : Nat.card {R : GeomPt (shortW x.1 x.2) // N • R = 0} = N ^ 2 := by
    have := (shortW x.1 x.2).toAffine.map (algebraMap F (AlgebraicClosure F))
      |>.natCard_setOf_zsmul_eq_zero (n := (N : ℤ)) (by simpa using hK)
    simp only [Int.natAbs_natCast] at this
    rw [← this]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun R => ?_)
    rw [Set.mem_ofPred_eq, natCast_zsmul]
  have hbij : Function.Bijective g :=
    hsurj.bijective_of_nat_card_le (by
      rw [hcardE, card_quotN Q N])
  exact ⟨Equiv.ofBijective g hbij, hev_act⟩
omit [DecidableEq F] in
theorem mem_torsionIdeal_iff (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : SSHyp x) (N : ℕ)
    (e : QuotN N (O := SSEnd x hW) ≃ {R : GeomPt (shortW x.1 x.2) // N • R = 0})
    (he : ∀ (a : SSEnd x hW) (z : QuotN N (O := SSEnd x hW)),
        (e (Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) a * z) : GeomPt (shortW x.1 x.2)) =
          actO x hW a (e z))
    (𝔞 : Ideal (SSEnd x hW)) (hN𝔞 : (N : SSEnd x hW) ∈ 𝔞) (R : GeomPt (shortW x.1 x.2)) :
    R ∈ torsionIdeal x hW 𝔞 ↔ ∃ z : QuotN N (O := SSEnd x hW),
      (∀ a ∈ 𝔞, Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) a * z = 0) ∧
        (e z : GeomPt (shortW x.1 x.2)) = R := by
  have hnat : ∀ (n : ℕ) (R : GeomPt (shortW x.1 x.2)), actO x hW (n : SSEnd x hW) R = n • R :=
    fun n R => by
      simp only [actO, map_natCast]; rfl
  have e0 : (e 0 : GeomPt (shortW x.1 x.2)) = 0 := by
    have := he 0 0
    rw [map_zero, zero_mul] at this
    rw [this]
    simp only [actO, map_zero]; rfl
  have einj : ∀ z, (e z : GeomPt (shortW x.1 x.2)) = 0 → z = 0 := fun z hz =>
    e.injective (Subtype.ext (hz.trans e0.symm))
  constructor
  · intro hR
    have hRN : N • R = 0 := by
      rw [← hnat]; exact hR _ hN𝔞
    refine ⟨e.symm ⟨R, hRN⟩, fun a ha => einj _ ?_, by simp⟩
    rw [he]
    simpa using hR a ha
  · rintro ⟨z, hz, rfl⟩ a ha
    rw [← he, hz a ha]
    exact e0
end FSS
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.Torsion
section
noncomputable section
namespace RamanujanPetersson
namespace FSS
open TauCeti Waterhouse
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]
theorem natCard_cast_quot_eq_zero {R : Type*} [CommRing R] (I : Ideal R) [Finite (R ⧸ I)] :
    (Nat.card (R ⧸ I) : R ⧸ I) = 0 := by
  have := Fintype.ofFinite (R ⧸ I)
  have h := card_nsmul_eq_zero (G := R ⧸ I) (x := 1)
  rw [← Nat.card_eq_fintype_card, nsmul_one] at h
  exact h
omit [DecidableEq F] in
theorem card_torsionIdeal (hp5 : 5 ≤ p) (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : SSHyp x) (𝔞 : Ideal (SSEnd x hW))
    (_h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (SSEnd x hW))
        (FractionRing (SSEnd x hW))))
    (hcop : (Nat.card (SSEnd x hW ⧸ 𝔞)).Coprime p) :
    Nat.card (torsionIdeal x hW 𝔞) = Nat.card (SSEnd x hW ⧸ 𝔞) := by
  classical
  obtain ⟨Q⟩ := nonempty_qBasis_ssEnd x hW
  have hN0 : Nat.card (SSEnd x hW ⧸ 𝔞) ≠ 0 := by
    intro h0
    rw [h0] at hcop
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left p |>.1 hcop)
  have : NeZero (Nat.card (SSEnd x hW ⧸ 𝔞)) := ⟨hN0⟩
  have : Finite (SSEnd x hW ⧸ 𝔞) := Nat.finite_of_card_ne_zero hN0
  set N := Nat.card (SSEnd x hW ⧸ 𝔞) with hNdef
  have hN𝔞 : (N : SSEnd x hW) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact natCard_cast_quot_eq_zero 𝔞
  obtain ⟨e, he⟩ := exists_torsion_equiv hp5 x hW Q N hcop
  have hmem := mem_torsionIdeal_iff x hW N e he 𝔞 hN𝔞
  refine Eq.trans ?_ (card_ann Q N 𝔞 hN𝔞)
  let g : {z : QuotN N (O := SSEnd x hW) //
      ∀ a ∈ 𝔞, Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) a * z = 0} →
      torsionIdeal x hW 𝔞 := fun z => ⟨(e z.1).1, (hmem _).2 ⟨z.1, z.2, rfl⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun z z' hzz => ?_, fun R => ?_⟩
    · have h1 : (e z.1).1 = (e z'.1).1 := congrArg (fun r : torsionIdeal x hW 𝔞 => r.1) hzz
      exact Subtype.ext (e.injective (Subtype.ext h1))
    · obtain ⟨z, hz, hzR⟩ := (hmem R.1).1 R.2
      exact ⟨⟨z, hz⟩, Subtype.ext hzR⟩
  exact (Nat.card_congr (Equiv.ofBijective g hg)).symm
omit [DecidableEq F] in
theorem annOf_torsionIdeal (hp5 : 5 ≤ p) (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : SSHyp x) (𝔞 : Ideal (SSEnd x hW))
    (_h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (SSEnd x hW))
        (FractionRing (SSEnd x hW))))
    (hcop : (Nat.card (SSEnd x hW ⧸ 𝔞)).Coprime p) :
    annOf x hW (torsionIdeal x hW 𝔞) = 𝔞 := by
  classical
  obtain ⟨Q⟩ := nonempty_qBasis_ssEnd x hW
  have hN0 : Nat.card (SSEnd x hW ⧸ 𝔞) ≠ 0 := by
    intro h0
    rw [h0] at hcop
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left p |>.1 hcop)
  have : NeZero (Nat.card (SSEnd x hW ⧸ 𝔞)) := ⟨hN0⟩
  have : Finite (SSEnd x hW ⧸ 𝔞) := Nat.finite_of_card_ne_zero hN0
  set N := Nat.card (SSEnd x hW ⧸ 𝔞) with hNdef
  have hN𝔞 : (N : SSEnd x hW) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact natCard_cast_quot_eq_zero 𝔞
  obtain ⟨e, he⟩ := exists_torsion_equiv hp5 x hW Q N hcop
  have hmem := mem_torsionIdeal_iff x hW N e he 𝔞 hN𝔞
  have e0 : (e 0 : GeomPt (shortW x.1 x.2)) = 0 := by
    have := he 0 0
    rw [map_zero, zero_mul] at this
    rw [this]
    simp only [actO, map_zero]; rfl
  have einj : ∀ z, (e z : GeomPt (shortW x.1 x.2)) = 0 → z = 0 := fun z hz =>
    e.injective (Subtype.ext (hz.trans e0.symm))
  ext α
  have key : α ∈ annOf x hW (torsionIdeal x hW 𝔞) ↔
      ∀ z : QuotN N (O := SSEnd x hW),
        (∀ a ∈ 𝔞, Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) a * z = 0) →
          Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) α * z = 0 := by
    constructor
    · intro hα z hz
      apply einj
      rw [he]
      exact hα _ ((hmem _).2 ⟨z, hz, rfl⟩)
    · intro hα R hR
      obtain ⟨z, hz, rfl⟩ := (hmem R).1 hR
      rw [← he, hα z hz]
      exact e0
  rw [key, ann_ann Q N 𝔞 (Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) α)]
  have hle : (nIdeal N : Ideal (SSEnd x hW)) ≤ 𝔞 := by
    rw [Ideal.span_le]; simpa using hN𝔞
  constructor
  · intro h
    obtain ⟨a, ha, haα⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h
    rw [Ideal.Quotient.eq] at haα
    have := hle (Ideal.neg_mem_iff _ |>.2 haα)
    have h2 : α = a - (a - α) := by ring
    rw [h2]
    exact 𝔞.sub_mem ha (hle haα)
  · intro h
    exact Ideal.mem_map_of_mem _ h
end FSS
end RamanujanPetersson
end
end
