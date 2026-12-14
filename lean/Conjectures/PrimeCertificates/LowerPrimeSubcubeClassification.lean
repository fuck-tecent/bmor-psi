import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

namespace LowerSubcube

lemma pow_pred_le_of_size {b n : ℕ} (hb : 0 < b) (hn : n.size = b) : 2 ^ (b - 1) ≤ n := by
  by_contra h
  push Not at h
  have hle : n.size ≤ b - 1 := Nat.size_le.mpr h
  omega

lemma lt_pow_of_size {b n : ℕ} (hn : n.size = b) : n < 2 ^ b := by
  have := Nat.lt_size_self n
  rwa [hn] at this

lemma testBit_top_of_size {b n : ℕ} (hb : 0 < b) (hn : n.size = b) :
    n.testBit (b - 1) = true := by
  have h1 : 2 ^ (b - 1) ≤ n := pow_pred_le_of_size hb hn
  have h2 : n < 2 ^ b := lt_pow_of_size hn
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hq : n / 2 ^ (b - 1) = 1 := by
    have hlo : 1 ≤ n / 2 ^ (b - 1) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using h1)
    have hhi : n / 2 ^ (b - 1) < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
      have : 2 * 2 ^ (b - 1) = 2 ^ b := by rw [mul_comm, ← Nat.pow_succ]; congr 1; omega
      omega)
    omega
  simp [hq]

lemma size_xor_pow_of_lt {b p i : ℕ} (hp : p.size = b) (hi : i + 1 < b) :
    (p ^^^ 2 ^ i).size = b := by
  have hb : 0 < b := by omega
  have h2 : p < 2 ^ b := lt_pow_of_size hp
  have h2i_lt : 2 ^ i < 2 ^ (b - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hbit_top : (p ^^^ 2 ^ i).testBit (b - 1) = true := by
    rw [Nat.testBit_xor, testBit_top_of_size hb hp, Nat.testBit_two_pow]
    simp [show i ≠ b - 1 by omega]
  have hlt_pow : p ^^^ 2 ^ i < 2 ^ b :=
    Nat.xor_lt_two_pow h2 (lt_trans h2i_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hge_pow : 2 ^ (b - 1) ≤ p ^^^ 2 ^ i := by
    by_contra hlt; push Not at hlt
    have hf := Nat.testBit_lt_two_pow hlt
    rw [hbit_top] at hf; exact Bool.noConfusion hf
  have hle : (p ^^^ 2 ^ i).size ≤ b := Nat.size_le.mpr hlt_pow
  have hge : b ≤ (p ^^^ 2 ^ i).size := by
    by_contra h; push Not at h
    have hlt2 : p ^^^ 2 ^ i < 2 ^ (b - 1) :=
      lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  omega

lemma flip_add_sub : ∀ (i n : ℕ),
    (n.testBit i = false → (n ^^^ 2 ^ i) = n + 2 ^ i) ∧
    (n.testBit i = true → (n ^^^ 2 ^ i) + 2 ^ i = n) := by
  intro i
  induction i with
  | zero =>
    intro n
    have h1 : ∀ k : ℕ, (2 * k) ^^^ 1 = 2 * k + 1 := by
      intro k
      apply Nat.eq_of_testBit_eq; intro j
      cases j with
      | zero => simp [Nat.testBit_zero]
      | succ j =>
        rw [Nat.testBit_xor]
        have h1j : (1 : ℕ).testBit (j + 1) = false := by
          simpa using (Nat.testBit_two_pow (n := 0) (m := j + 1))
        simp [h1j, Nat.testBit_succ, Nat.mul_add_div (by decide : 0 < 2)]
    constructor
    · intro hf
      have hev : n % 2 = 0 := by
        rw [Nat.testBit_zero] at hf; simp at hf; exact hf
      have hn : n = 2 * (n / 2) := by omega
      rw [pow_zero]
      calc (n ^^^ 1) = ((2 * (n / 2)) ^^^ 1) := by rw [← hn]
        _ = 2 * (n / 2) + 1 := h1 (n / 2)
        _ = n + 1 := by omega
    · intro ht
      have hod : n % 2 = 1 := by
        rw [Nat.testBit_zero] at ht; simp at ht; exact ht
      have hn : n = 2 * (n / 2) + 1 := by omega
      have hsub : (2 * (n / 2) + 1) ^^^ 1 = 2 * (n / 2) := by
        rw [← h1 (n / 2), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [pow_zero]
      calc (n ^^^ 1) + 1 = ((2 * (n / 2) + 1) ^^^ 1) + 1 := by rw [← hn]
        _ = 2 * (n / 2) + 1 := by rw [hsub]
        _ = n := hn.symm
  | succ i ih =>
    intro n
    have hdiv : (n ^^^ 2 ^ (i + 1)) / 2 = (n / 2) ^^^ 2 ^ i := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [← Nat.testBit_succ, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_succ, Nat.testBit_two_pow, Nat.testBit_two_pow]
      simp [Nat.succ_eq_add_one]
    have hmod : (n ^^^ 2 ^ (i + 1)) % 2 = n % 2 := by
      have ht : (n ^^^ 2 ^ (i + 1)).testBit 0 = n.testBit 0 := by
        rw [Nat.testBit_xor, Nat.testBit_two_pow]; simp
      simp only [Nat.testBit_zero, decide_eq_decide] at ht
      omega
    have hre : (n ^^^ 2 ^ (i + 1)) = 2 * ((n / 2) ^^^ 2 ^ i) + n % 2 := by
      have h := Nat.div_add_mod (n ^^^ 2 ^ (i + 1)) 2
      rw [hdiv, hmod] at h
      exact h.symm
    have hbit : n.testBit (i + 1) = (n / 2).testBit i := Nat.testBit_succ n i
    constructor
    · intro hf
      rw [hbit] at hf
      have hstep := (ih (n / 2)).1 hf
      rw [hre, hstep, pow_succ']
      omega
    · intro ht
      rw [hbit] at ht
      have hstep := (ih (n / 2)).2 ht
      rw [hre, pow_succ']
      omega

lemma exists_composite_of_two_bits {b p i j : ℕ} (hb : 3 ≤ b) (hp : p.Prime) (hsz : p.size = b)
    (hi : i + 1 < b) (hj : j + 1 < b) (hij : i ≠ j) :
    ∃ n ∈ ({p ^^^ 2 ^ i, p ^^^ 2 ^ j, (p ^^^ 2 ^ i) ^^^ 2 ^ j} : Finset ℕ), ¬ n.Prime := by
  have hge4 : ∀ n : ℕ, n.size = b → 4 ≤ n := by
    intro n hn
    have h1 : 2 ^ (b - 1) ≤ n := pow_pred_le_of_size (by omega) hn
    have hpow : 4 ≤ 2 ^ (b - 1) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsz_i : (p ^^^ 2 ^ i).size = b := size_xor_pow_of_lt hsz hi
  have hsz_j : (p ^^^ 2 ^ j).size = b := size_xor_pow_of_lt hsz hj
  have hsz_ij : ((p ^^^ 2 ^ i) ^^^ 2 ^ j).size = b := size_xor_pow_of_lt hsz_i hj
  have h4i : 4 ≤ p ^^^ 2 ^ i := hge4 _ hsz_i
  have h4j : 4 ≤ p ^^^ 2 ^ j := hge4 _ hsz_j
  have h4ij : 4 ≤ (p ^^^ 2 ^ i) ^^^ 2 ^ j := hge4 _ hsz_ij
  have hmod2 : ∀ k : ℕ, 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
    intro k; induction k with
    | zero => left; decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have hbit_ij : (p ^^^ 2 ^ i).testBit j = p.testBit j := by
    rw [Nat.testBit_xor, Nat.testBit_two_pow]; simp [hij]
  have hp3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have h4p : 4 ≤ p := hge4 _ hsz
    by_contra h
    rcases hp.eq_one_or_self_of_dvd 3 (by omega : 3 ∣ p) with h1 | h2 <;> omega
  have hnp3 : ∀ n : ℕ, 4 ≤ n → n % 3 = 0 → ¬ n.Prime := by
    intro n hn hm hpr
    rcases hpr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm) with h1 | h2 <;> omega
  have hmod_cases : (p ^^^ 2 ^ i) % 3 = 0 ∨ (p ^^^ 2 ^ j) % 3 = 0 ∨
      ((p ^^^ 2 ^ i) ^^^ 2 ^ j) % 3 = 0 := by
    have h1 := flip_add_sub i p
    have h2 := flip_add_sub j p
    have h3 := flip_add_sub j (p ^^^ 2 ^ i)
    rw [hbit_ij] at h3
    rcases hp3 with hp3 | hp3 <;>
    rcases hmod2 i with hi3 | hi3 <;>
    rcases hmod2 j with hj3 | hj3 <;>
    cases hbi : p.testBit i <;>
    cases hbj : p.testBit j
    all_goals first
      | (have := h1.1 hbi; have := h2.1 hbj; have := h3.1 hbj; omega)
      | (have := h1.1 hbi; have := h2.2 hbj; have := h3.2 hbj; omega)
      | (have := h1.2 hbi; have := h2.1 hbj; have := h3.1 hbj; omega)
      | (have := h1.2 hbi; have := h2.2 hbj; have := h3.2 hbj; omega)
  rcases hmod_cases with h | h | h
  · exact ⟨p ^^^ 2 ^ i, by simp, hnp3 _ h4i h⟩
  · exact ⟨p ^^^ 2 ^ j, by simp, hnp3 _ h4j h⟩
  · exact ⟨(p ^^^ 2 ^ i) ^^^ 2 ^ j, by simp, hnp3 _ h4ij h⟩

end LowerSubcube

theorem Conjectures.PrimeCertificates.LowerPrimeSubcubeClassification : (by
  classical
  exact ∀ (b p : ℕ), 3 ≤ b → p.Prime → p.size = b → ∀ Q : Finset (Fin b),
    let U := (Finset.univ : Finset (Fin b)).filter (fun i => i.val + 1 < b ∧ i ∉ Q)
    let safe := ∀ n : ℕ, n.size = b →
      (∀ i ∈ Q, n.testBit i.val = p.testBit i.val) → n.Prime
    (safe ↔ (U.card ≤ 1 ∧ ∀ i ∈ U, (p ^^^ (2^i.val)).Prime)) ∧
      (safe → b - 2 ≤ Q.card)) := by
  classical
  intro b p hb hp hsz Q U safe
  have hiff : safe ↔ (U.card ≤ 1 ∧ ∀ i ∈ U, (p ^^^ 2 ^ i.val).Prime) := by
    constructor
    · intro hsafe
      have hall : ∀ i ∈ U, (p ^^^ 2 ^ i.val).Prime := by
        intro i hi
        have hi' := Finset.mem_filter.mp hi
        apply hsafe (p ^^^ 2 ^ i.val) (LowerSubcube.size_xor_pow_of_lt hsz hi'.2.1)
        intro k hk
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        have hne : i.val ≠ k.val := fun heq => hi'.2.2 (by convert hk; exact Fin.ext heq)
        simp [hne]
      refine ⟨?_, hall⟩
      by_contra hgt; push Not at hgt
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
      have hi' := Finset.mem_filter.mp hi
      have hj' := Finset.mem_filter.mp hj
      have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      obtain ⟨n, hn_mem, hn_np⟩ :=
        LowerSubcube.exists_composite_of_two_bits hb hp hsz hi'.2.1 hj'.2.1 hne_val
      have hn_sz : n.size = b := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn_mem
        rcases hn_mem with rfl | rfl | rfl
        · exact LowerSubcube.size_xor_pow_of_lt hsz hi'.2.1
        · exact LowerSubcube.size_xor_pow_of_lt hsz hj'.2.1
        · exact LowerSubcube.size_xor_pow_of_lt (LowerSubcube.size_xor_pow_of_lt hsz hi'.2.1) hj'.2.1
      have hn_eq : ∀ k ∈ Q, n.testBit k.val = p.testBit k.val := by
        intro k hk
        have hki : i.val ≠ k.val := fun h => hi'.2.2 (by convert hk; exact Fin.ext h)
        have hkj : j.val ≠ k.val := fun h => hj'.2.2 (by convert hk; exact Fin.ext h)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn_mem
        rcases hn_mem with rfl | rfl | rfl
        · rw [Nat.testBit_xor, Nat.testBit_two_pow]; simp [hki]
        · rw [Nat.testBit_xor, Nat.testBit_two_pow]; simp [hkj]
        · rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow]
          simp [hki, hkj]
      exact hn_np (hsafe n hn_sz hn_eq)
    · rintro ⟨hcard, hall⟩ n hn_sz hn_eq
      have htop_eq : ∀ k : ℕ, b - 1 ≤ k → n.testBit k = p.testBit k := by
        intro k hk
        by_cases hkb : k = b - 1
        · subst hkb
          rw [LowerSubcube.testBit_top_of_size (by omega) hn_sz,
            LowerSubcube.testBit_top_of_size (by omega) hsz]
        · have hge : b ≤ k := by omega
          have h1 : n < 2 ^ k := lt_of_lt_of_le (LowerSubcube.lt_pow_of_size hn_sz)
            (Nat.pow_le_pow_right (by decide) hge)
          have h2 : p < 2 ^ k := lt_of_lt_of_le (LowerSubcube.lt_pow_of_size hsz)
            (Nat.pow_le_pow_right (by decide) hge)
          rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
      by_cases hU0 : U.card = 0
      · have hnp : n = p := by
          apply Nat.eq_of_testBit_eq; intro k
          by_cases hk : k + 1 < b
          · let kf : Fin b := ⟨k, by omega⟩
            by_cases hkQ : kf ∈ Q
            · exact hn_eq kf hkQ
            · exfalso
              have hmem : kf ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hkQ⟩
              have := Finset.card_pos.mpr ⟨kf, hmem⟩
              omega
          · exact htop_eq k (by omega)
        rwa [hnp]
      · have hU1 : U.card = 1 := by omega
        obtain ⟨i, hiU⟩ := Finset.card_eq_one.mp hU1
        have hi_mem : i ∈ U := by rw [hiU]; exact Finset.mem_singleton_self i
        by_cases hdiff : n.testBit i.val = p.testBit i.val
        · have hnp : n = p := by
            apply Nat.eq_of_testBit_eq; intro k
            by_cases hk : k + 1 < b
            · let kf : Fin b := ⟨k, by omega⟩
              by_cases hkQ : kf ∈ Q
              · exact hn_eq kf hkQ
              · have hmem : kf ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hkQ⟩
                rw [hiU, Finset.mem_singleton] at hmem
                rw [show k = i.val from congrArg Fin.val hmem]
                exact hdiff
            · exact htop_eq k (by omega)
          rwa [hnp]
        · have hnp : n = p ^^^ 2 ^ i.val := by
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_xor, Nat.testBit_two_pow]
            by_cases hk : k + 1 < b
            · let kf : Fin b := ⟨k, by omega⟩
              by_cases hki : i.val = k
              · subst hki
                simp only [decide_true]
                cases hn : n.testBit i.val <;> cases hp' : p.testBit i.val <;> simp_all
              · simp only [decide_eq_false hki, Bool.xor_false]
                by_cases hkQ : kf ∈ Q
                · exact hn_eq kf hkQ
                · exfalso
                  have hmem : kf ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hkQ⟩
                  rw [hiU, Finset.mem_singleton] at hmem
                  exact hki (congrArg Fin.val hmem).symm
            · have hi_lt : i.val + 1 < b := (Finset.mem_filter.mp hi_mem).2.1
              have hne : i.val ≠ k := by omega
              simp only [decide_eq_false hne, Bool.xor_false]
              exact htop_eq k (by omega)
          rw [hnp]
          exact hall i hi_mem
  refine ⟨hiff, fun hsafe => ?_⟩
  have hUle : U.card ≤ 1 := (hiff.mp hsafe).1
  let L : Finset (Fin b) := Finset.univ.filter (fun i : Fin b => i.val + 1 < b)
  have hLcard : L.card = b - 1 := by
    have heq : L = Finset.univ.erase ⟨b - 1, by omega⟩ := by
      ext i
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro h heq; have := congrArg Fin.val heq; dsimp at this; omega
      · intro h; have : i.val ≠ b - 1 := fun hv => h (Fin.ext hv); omega
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsub : L ⊆ U ∪ Q := by
    intro i hi
    by_cases hiQ : i ∈ Q
    · exact Finset.mem_union_right _ hiQ
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2, hiQ⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le U Q)
  omega
