import Conjectures.Goldbach.LiuLinkGfinite.Masks

namespace LiuCert

-- Multiples by doubling, adapted from the fast refute kit bitmask sieve.
theorem testBit_repMask (d : ℕ) (hd : 0 < d) :
    ∀ k t : ℕ, (repMask d k).testBit t = decide (d ∣ t ∧ t < d * 2 ^ k)
  | 0, t => by
    simp only [repMask, Nat.pow_zero, mul_one]
    by_cases ht : t = 0
    · subst ht; simp [hd]
    · have hb : (1 : ℕ).testBit t = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h1 : 1 < 2 ^ t := Nat.one_lt_two_pow ht
        rw [Nat.div_eq_of_lt h1]
        rfl
      rw [hb]
      symm
      rw [decide_eq_false_iff_not]
      intro ⟨hdiv, hlt⟩
      exact ht (Nat.eq_zero_of_dvd_of_lt hdiv hlt)
  | k + 1, t => by
    simp only [repMask, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_repMask d hd k]
    by_cases hle : d * 2 ^ k ≤ t
    · have hlt_false : ¬ (t < d * 2 ^ k) := Nat.not_lt.mpr hle
      simp only [hlt_false, and_false, decide_false, Bool.false_or, ge_iff_le, hle, decide_true, Bool.true_and]
      have hsub : d ∣ t - d * 2 ^ k ↔ d ∣ t := by
        have hmul : d ∣ d * 2 ^ k := dvd_mul_right d _
        exact Nat.dvd_sub_iff_left hle hmul
      have hpow : d * 2 ^ (k + 1) = d * 2 ^ k + d * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
      simp only [hsub, hpow]
      have hlt_iff : t - d * 2 ^ k < d * 2 ^ k ↔ t < d * 2 ^ k + d * 2 ^ k := by omega
      simp [hlt_iff]
    · have hlt : t < d * 2 ^ k := Nat.lt_of_not_ge hle
      have hlt2 : t < d * 2 ^ (k + 1) := by
        have : d * 2 ^ k ≤ d * 2 ^ (k + 1) := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      simp [hle, hlt, hlt2]

theorem bits_spec (w i : ℕ) : (bits w).testBit i = decide (i < w) := by
  rw [bits, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

def listed : List ℕ → ℕ
  | [] => 0
  | d :: ds => (1 <<< d) ||| listed ds

theorem of_listed (ds : List ℕ) (i : ℕ) (h : (listed ds).testBit i = true) :
    i ∈ ds := by
  induction ds with
  | nil => simp [listed] at h
  | cons d ds ih =>
    rw [listed, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    rw [List.mem_cons]
    exact h.imp (by rintro ⟨_, _⟩; omega) ih

def coarse : ℕ → ℕ
  | 0 => 7
  | k + 1 => coarse k ||| (repMask (k+2) 13 <<< (2 * (k+2)))

theorem coarse_aux (i : ℕ) (hi : 3 ≤ i) (hp : i.Prime) (k : ℕ) :
    (coarse k).testBit i = false := by
  induction k with
  | zero =>
    have h : (7 : ℕ) = 2 ^ 3 - 1 := rfl
    rw [coarse, h, Nat.testBit_two_pow_sub_one, decide_eq_false (by omega)]
  | succ k ih =>
    rw [coarse, Nat.testBit_or, ih, Bool.false_or, Nat.testBit_shiftLeft,
      testBit_repMask _ (by omega)]
    apply Bool.eq_false_iff.mpr
    rw [ne_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    rintro ⟨h, hd, _⟩
    have hd' := (Nat.dvd_sub_iff_left h (dvd_mul_left (k+2) 2)).mp hd
    exact Nat.not_prime_of_dvd_of_lt hd' (by omega) (by omega) hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem complete : (listed divisors ||| coarse 98) &&& bits 10000 = bits 10000 := by
  decide +kernel

theorem in_divisors {d : ℕ} (hd : d.Prime) (hl : 3 ≤ d) (hu : d < 10000) :
    d ∈ divisors := by
  have h := congrArg (fun m : ℕ => m.testBit d) complete
  rw [Nat.testBit_and, Nat.testBit_or, coarse_aux _ hl hd, Bool.or_false,
    bits_spec, decide_eq_true hu, Bool.and_true] at h
  exact of_listed _ _ h

theorem phase_dvd (a d : ℕ) (hd : 3 ≤ d) (ho : d % 2 = 1) :
    d ∣ 2 * (a + offset a d) + 1 := by
  unfold offset
  split
  · subst a
    refine ⟨3, ?_⟩
    omega
  · have hb := Nat.mod_lt a (show 0 < d by omega)
    have h₁ := Nat.div_add_mod a d
    have h₂ := Nat.div_add_mod (d / 2 + d - a % d) d
    have h₃ : d ∣ 2 * (a + (d / 2 + d - a % d)) + 1 := by
      refine ⟨2 * (a / d) + 3, ?_⟩
      rw [Nat.mul_add d, Nat.mul_left_comm d 2]
      omega
    have h₄ : d ∣ d * ((d / 2 + d - a % d) / d) * 2 :=
      dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have h₅ := Nat.dvd_sub h₃ h₄
    convert h₅ using 1
    omega

theorem row_true {a w i d : ℕ} (hi : i < w) (hd : d.Prime) (hl : 3 ≤ d)
    (hs : d ^ 2 ≤ 2 * (a+i) + 1) (hdiv : d ∣ 2 * (a+i) + 1) :
    (row a w d).testBit i = true := by
  have ho := hd.eq_two_or_odd.resolve_left (by omega)
  have hphase := phase_dvd a d hl ho
  have htwo : ¬ d ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hle : offset a d ≤ i := by
    by_cases ha : a = 0
    · have h := Nat.mul_le_mul_right d hl
      rw [pow_two] at hs
      rw [offset, ite_eq_left ha]
      omega
    by_contra h
    have hoff : offset a d < d := by
      rw [offset, ite_eq_right ha]
      exact Nat.mod_lt _ (by omega)
    have hsub := Nat.dvd_sub hphase hdiv
    rw [show 2 * (a + offset a d) + 1 - (2 * (a + i) + 1) = 2 * (offset a d - i) by omega] at hsub
    have := Nat.le_of_dvd (by omega) ((hd.dvd_mul.mp hsub).resolve_left htwo)
    omega
  have hsub := Nat.dvd_sub hdiv hphase
  rw [show 2 * (a + i) + 1 - (2 * (a + offset a d) + 1) = 2 * (i - offset a d) by omega] at hsub
  have hbound : w < d * 2 ^ ((w / d).log2 + 1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega)).mp Nat.lt_log2_self
  rw [row, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    testBit_repMask _ (by omega), decide_eq_true_eq]
  exact ⟨hle, (hd.dvd_mul.mp hsub).resolve_left htwo, by omega⟩

theorem marked_mem {a w i d : ℕ} {ds : List ℕ}
    (hm : d ∈ ds) (hr : (row a w d).testBit i = true) :
    (marked a w ds).testBit i = true := by
  induction ds with
  | nil => simp at hm
  | cons p ps ih =>
    rw [marked, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hm with rfl | h
    · exact Or.inl hr
    · exact Or.inr (ih h)

theorem marked_zero (a w : ℕ) (ds : List ℕ) : (marked a w ds).testBit 0 = true := by
  induction ds with
  | nil => simp [marked]
  | cons p ps ih => rw [marked, Nat.testBit_or, ih, Bool.or_true]

theorem prime_of_clear {a w i : ℕ} (hi : i < w) (hb : 2 * (a+i) + 1 < 100000000)
    (h : (marked a w divisors).testBit i = false) : (2 * (a+i) + 1).Prime := by
  have hne : i ≠ 0 := by
    intro he
    rw [he, marked_zero] at h
    contradiction
  by_contra hn
  let d := (2 * (a+i) + 1).minFac
  have hp : d.Prime := Nat.minFac_prime (by omega)
  have hd : d ∣ 2 * (a+i) + 1 := Nat.minFac_dvd _
  have hs : d ^ 2 ≤ 2 * (a+i) + 1 := Nat.minFac_sq_le_self (by omega) hn
  have hl : 3 ≤ d := by
    have := hp.two_le
    by_contra hx
    rw [show d = 2 by omega] at hd
    omega
  have hu : d < 10000 := by
    by_contra hx
    have := Nat.pow_le_pow_left (show 10000 ≤ d by omega) 2
    omega
  have hm := marked_mem (in_divisors hp hl hu) (row_true hi hp hl hs hd)
  rw [hm] at h
  contradiction

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem small_ok : small.all (fun p => decide (p ≤ 1093 ∧ p % 2 = 1 ∧
    (marked 0 550 divisors).testBit (p / 2) = false)) = true := by
  decide +kernel

theorem small_prime {p : ℕ} (h : p ∈ small) :
    p ≤ 1093 ∧ p.Prime ∧ p % 2 = 1 := by
  obtain ⟨hp, ho, hm⟩ := of_decide_eq_true (List.all_eq_true.mp small_ok p h)
  have hq := prime_of_clear (by omega) (by omega) hm
  rw [show 2 * (0 + p / 2) + 1 = p by omega] at hq
  exact ⟨hp, hq, ho⟩

theorem of_shifted {m i : ℕ} {ps : List ℕ} (h : (shifted m ps).testBit i = true) :
    ∃ p ∈ ps, p / 2 ≤ i ∧ m.testBit (i - p / 2) = true := by
  induction ps with
  | nil => simp [shifted] at h
  | cons p ps ih =>
    rw [shifted, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨p, List.mem_cons_self, h⟩
    · obtain ⟨q, hq, hh⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, hh⟩

def Segment (lo hi : ℕ) : Prop :=
  ∀ x : ℕ, lo ≤ x → x < hi → x < 50000000 →
    ∃ p : ℕ, p ≤ 1093 ∧ p.Prime ∧ (2 * (x + 1) - p).Prime

theorem join {l m r : ℕ} (h₁ : Segment l m) (h₂ : Segment m r) : Segment l r := by
  intro x hl hr hb
  rcases Nat.lt_or_ge x m with h | h
  · exact h₁ x hl h hb
  · exact h₂ x h hr hb

theorem segment_of_good {a w : ℕ} (h : good a w) :
    Segment (a + (if a = 0 then 2 else 550)) (a+w) := by
  intro x hl hr hb
  let i := x - a
  have hi : i < w := by unfold i; omega
  have hi' : ¬ i < (if a = 0 then 2 else 550) := by unfold i; omega
  have he := congrArg (fun m : ℕ => m.testBit i) h
  rw [Nat.testBit_or, Nat.testBit_and, bits_spec, decide_eq_true hi,
    bits_spec, decide_eq_false hi', Bool.or_false, Bool.and_true] at he
  obtain ⟨p, hmem, hp, hm⟩ := of_shifted he
  have ⟨hle, hprime, hodd⟩ := small_prime hmem
  have hw : i - p / 2 < w := by omega
  rw [Nat.testBit_xor, bits_spec, decide_eq_true hw, Bool.true_xor, Bool.not_eq_true'] at hm
  have hax : a + i = x := by unfold i; omega
  have hq := prime_of_clear hw (by omega) hm
  rw [show 2 * (a + (i - p / 2)) + 1 = 2 * (x + 1) - p by omega] at hq
  exact ⟨p, hle, hprime, hq⟩

end LiuCert
