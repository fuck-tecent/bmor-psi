import Conjectures.Goldbach.Anon16Fermat5p29.Part7HighSound

namespace Fermat529.Cert.High
open NumberField Ideal Fermat529.Certificate
open scoped nonZeroDivisors

def eligible (f p : ℕ) : Bool :=
  (p^f-1) % 29 == 0 && (p^2-1) % 29 != 0 &&
    decide (500000 < p^f) && decide (p^f ≤ 2660292872242386) &&
    (List.range 85).all fun i => decide (i < 2) || decide (p ≤ i) || p % i != 0

theorem mem_list {p f n : ℕ} (hp : Nat.Prime p) (hf : 2 < f)
    (hb : 2660292872242386 < n^f)
    (hl : 500000 < p^f) (hu : p^f ≤ 2660292872242386)
    (hd : ∀ d : ℕ, 29 ∣ p^d-1 → f ∣ d*29)
    (hc : (p^f-1).Coprime 29 → f ∣ 1) (hn : ¬ f ∣ 2*29) :
    p ∈ (List.range n).filter (eligible f) := by
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_range.mpr
    exact lt_of_not_ge fun h => hb.not_ge ((Nat.pow_le_pow_left h f).trans hu)
  · have h1 : 29 ∣ p^f-1 := by
      by_contra he
      have hcop := (by decide : Nat.Prime 29).coprime_iff_not_dvd.mpr he
      have := Nat.eq_one_of_dvd_one (hc hcop.symm)
      omega
    have h2 : (p^2-1) % 29 ≠ 0 := fun he => hn (hd 2 (Nat.dvd_of_mod_eq_zero he))
    simp only [eligible, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
    refine ⟨⟨⟨⟨Nat.mod_eq_zero_of_dvd h1,h2⟩,hl⟩,hu⟩, List.all_eq_true.mpr ?_⟩
    intro i _
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
    by_contra! hc
    exact (Nat.prime_def_lt'.mp hp).2 i (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hc.2)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem sieve14 : (List.range 13).filter (eligible 14) =
    [5, 7] := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem sieve7 : (List.range 160).filter (eligible 7) =
    [7, 23, 53, 83, 103, 107, 139] := by
  decide +kernel

def fourth := (List.range 248).flatMap fun k => [29*k+12,29*k+17]

theorem mod_test {p n : ℕ} (hp : Nat.Prime p) :
    29 ∣ p^n-1 ↔ 1 = (p % 29)^n % 29 := by
  rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)]
  change 1 % 29 = p^n % 29 ↔ _
  rw [Nat.pow_mod p]

theorem in_fourth {p : ℕ} (hp : Nat.Prime p) (hm : p ∈ (List.range 7182).filter (eligible 4)) :
    p ∈ fourth.filter (eligible 4) := by
  obtain ⟨h,hf⟩ := List.mem_filter.mp hm
  refine List.mem_filter.mpr ⟨?_, hf⟩
  have hlt := List.mem_range.mp h
  simp only [eligible, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hf
  have he := (mod_test hp (n:=4)).mp (Nat.dvd_of_mod_eq_zero hf.1.1.1.1)
  have hn : ¬ 1 = (p % 29)^2 % 29 := fun hh =>
    hf.1.1.1.2 (Nat.mod_eq_zero_of_dvd ((mod_test hp).mpr hh))
  have hl : p % 29 < 29 := by omega
  have hh : p % 29 = 12 ∨ p % 29 = 17 := by
    generalize p % 29 = r at he hn hl ⊢
    interval_cases r <;> first | decide | exact False.elim (hn (by decide)) | norm_num at he
  refine List.mem_flatMap.mpr ⟨p/29, List.mem_range.mpr (by omega),?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem sieve4 : fourth.filter (eligible 4) =
    [41, 157, 191, 307, 331, 389, 563, 829, 853, 887, 911, 1061, 1201, 1259, 1409, 1433, 1549, 1583, 1607, 1699, 1723, 1873, 1931, 2129, 2221, 2477, 2593, 2767, 2801, 2917, 2999, 3323, 3347, 3463, 3613, 3637, 3671, 4019, 4159, 4217, 4391, 4483, 4507, 4657, 4831, 4889, 5087, 5179, 5237, 5261, 5527, 5701, 5783, 6073, 6131, 6247, 6397, 6421, 6571, 6653, 6803, 6827, 6977, 7001, 7151] := by
  decide +kernel

end Fermat529.Cert.High
