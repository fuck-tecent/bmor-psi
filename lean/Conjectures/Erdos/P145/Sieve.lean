import Mathlib

/-!
Elementary sieve counts for runs of non-squarefree integers (Erdős problem 145).

* `card_le_of_modEq`: a set of naturals in an interval of length `len` whose elements are pairwise
  congruent modulo `q` has at most `len / q + 1` elements.
* `good_count`: with `M = ((2k)!)^2`, an interval of length `len` contains at least
  `len / (2M) - 1 - k P` numbers `n ≡ 1 (mod M)` such that no `n + j M` (`j < k`) is divisible by
  `p ^ 2` for a prime `p ≤ P`.
* `tuple_count`: the number of `n < T` such that every `n + j M` (`j < k`) has a prime square
  divisor `p ^ 2` with `p > P` is at most `T / P ^ k + Y ^ k + k (T / Y + sqrt (T + k M) + 1)`.
-/

namespace Erdos145

open Finset

/-- The modulus used for the arithmetic progressions. -/
def Mk (k : ℕ) : ℕ := ((2 * k).factorial) ^ 2

lemma Mk_pos (k : ℕ) : 0 < Mk k := by
  unfold Mk; positivity

lemma sq_dvd_Mk {k p : ℕ} (hp : p.Prime) (hpk : p ≤ 2 * k) : p ^ 2 ∣ Mk k :=
  pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpk) 2

lemma coprime_Mk {k p : ℕ} (hp : p.Prime) (hpk : 2 * k < p) : Nat.Coprime (p ^ 2) (Mk k) := by
  unfold Mk
  apply Nat.Coprime.pow
  rw [Nat.Prime.coprime_iff_not_dvd hp, hp.dvd_factorial]
  omega

lemma not_sq_dvd_of_small {k n j p : ℕ} (hn : n ≡ 1 [MOD Mk k]) (hp : p.Prime)
    (hpk : p ≤ 2 * k) : ¬ p ^ 2 ∣ n + j * Mk k := by
  intro h
  have h1 : n + j * Mk k ≡ 1 [MOD p ^ 2] := by
    have := (hn.of_dvd (sq_dvd_Mk hp hpk))
    have h2 : j * Mk k ≡ 0 [MOD p ^ 2] :=
      (Nat.modEq_zero_iff_dvd).2 (dvd_mul_of_dvd_right (sq_dvd_Mk hp hpk) j)
    simpa using this.add h2
  have h3 : 1 ≡ 0 [MOD p ^ 2] := h1.symm.trans ((Nat.modEq_zero_iff_dvd).2 h)
  have h4 : p ^ 2 ∣ 1 := (Nat.modEq_zero_iff_dvd).1 h3.symm.symm
  have : p ^ 2 ≤ 1 := Nat.le_of_dvd one_pos h4
  have : 2 ≤ p := hp.two_le
  nlinarith

/-- Pairwise congruent elements of an interval. -/
lemma card_le_of_modEq {S : Finset ℕ} {lo len q : ℕ} (hq : 0 < q)
    (hS : S ⊆ Finset.Ico lo (lo + len)) (hmod : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD q]) :
    S.card ≤ len / q + 1 := by
  have h : S.card ≤ (Finset.range (len / q + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun x => (x - lo) / q)
    · intro x hx
      have := Finset.mem_Ico.1 (hS hx)
      simp only [Finset.coe_range, Set.mem_Iio]
      have : (x - lo) / q ≤ len / q := Nat.div_le_div_right (by omega)
      omega
    · intro x hx y hy hxy
      have hx' := Finset.mem_Ico.1 (hS hx)
      have hy' := Finset.mem_Ico.1 (hS hy)
      have hm : (x - lo) ≡ (y - lo) [MOD q] := by
        have := hmod x hx y hy
        have e1 : x = (x - lo) + lo := by omega
        have e2 : y = (y - lo) + lo := by omega
        rw [e1, e2] at this
        exact Nat.ModEq.add_right_cancel' lo this
      have hd : (x - lo) / q = (y - lo) / q := hxy
      have ex := Nat.div_add_mod (x - lo) q
      have ey := Nat.div_add_mod (y - lo) q
      unfold Nat.ModEq at hm
      rw [hd, hm] at ex
      omega
  simpa using h

/-- Real form of `card_le_of_modEq`. -/
lemma card_le_of_modEq_real {S : Finset ℕ} {lo len q : ℕ} (hq : 0 < q)
    (hS : S ⊆ Finset.Ico lo (lo + len)) (hmod : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD q]) :
    (S.card : ℝ) ≤ (len : ℝ) / q + 1 := by
  have h := card_le_of_modEq hq hS hmod
  have h2 : ((len / q : ℕ) : ℝ) ≤ (len : ℝ) / q := Nat.cast_div_le
  calc (S.card : ℝ) ≤ ((len / q + 1 : ℕ) : ℝ) := by exact_mod_cast h
    _ = ((len / q : ℕ) : ℝ) + 1 := by push_cast; ring
    _ ≤ (len : ℝ) / q + 1 := by linarith

/-- Telescoping bound `∑_{m ∈ (a, b]} 1/m² ≤ 1/a`. -/
lemma sum_inv_sq_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ m ∈ Finset.Ioc a b, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
  have key : ∀ m : ℕ, 1 ≤ m → (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
      1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
    intro m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith
  induction b with
  | zero => simp <;> positivity
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [Finset.sum_Ioc_succ_top hab]
      have hb : 1 ≤ b := le_trans ha hab
      have h1 := key b hb
      -- telescoping: compare with 1/a - 1/(b+1)
      have aux : ∀ c : ℕ, a ≤ c → ∑ m ∈ Finset.Ioc a c, (1 : ℝ) / (m : ℝ) ^ 2 ≤
          1 / (a : ℝ) - 1 / (c : ℝ) := by
        intro c hc
        induction c, hc using Nat.le_induction with
        | base => simp
        | succ c hc ihc =>
          rw [Finset.sum_Ioc_succ_top hc]
          have := key c (le_trans ha hc)
          linarith
      have := aux b hab
      have hpos : (0 : ℝ) ≤ 1 / ((b + 1 : ℕ) : ℝ) := by positivity
      linarith
    · have : Finset.Ioc a (b + 1) = ∅ ∨ a = b + 1 := by
        rcases Nat.lt_or_ge b a with h | h
        · rcases Nat.lt_or_ge (b + 1) a with h' | h'
          · left; ext m; simp; omega
          · right; omega
        · omega
      rcases this with h | h
      · rw [h]; simp <;> positivity
      · subst h; simp <;> positivity

lemma two_le_Mk {k : ℕ} (hk : 1 ≤ k) : 2 ≤ Mk k := by
  unfold Mk
  have h : 2 ≤ (2 * k).factorial := by
    calc 2 = (2 : ℕ).factorial := rfl
      _ ≤ (2 * k).factorial := Nat.factorial_le (by omega)
  nlinarith

lemma modEq_of_sq_dvd {k p t t' j : ℕ} (hp : p.Prime) (hpk : 2 * k < p)
    (ht : p ^ 2 ∣ 1 + Mk k * t + j * Mk k) (ht' : p ^ 2 ∣ 1 + Mk k * t' + j * Mk k) :
    t ≡ t' [MOD p ^ 2] := by
  have h1 : (1 + j * Mk k) + Mk k * t ≡ (1 + j * Mk k) + Mk k * t' [MOD p ^ 2] := by
    have e1 : (1 + j * Mk k) + Mk k * t = 1 + Mk k * t + j * Mk k := by ring
    have e2 : (1 + j * Mk k) + Mk k * t' = 1 + Mk k * t' + j * Mk k := by ring
    rw [e1, e2]
    exact ((Nat.modEq_zero_iff_dvd).2 ht).trans ((Nat.modEq_zero_iff_dvd).2 ht').symm
  have h2 := Nat.ModEq.add_left_cancel' _ h1
  exact Nat.ModEq.cancel_left_of_coprime ((coprime_Mk hp hpk)) h2

/-- Many starting points `n` whose progression `n + j M` avoids all small prime squares. -/
theorem good_count (k : ℕ) (hk : 1 ≤ k) (P lo len : ℕ) :
    ∃ G : Finset ℕ, G ⊆ Finset.Ico lo (lo + len) ∧
      (∀ n ∈ G, ∀ j < k, ∀ p : ℕ, p.Prime → p ≤ P → ¬ p ^ 2 ∣ n + j * Mk k) ∧
      (len : ℝ) / (2 * Mk k) - 1 - k * P ≤ G.card := by
  classical
  have hM2 := two_le_Mk hk
  set M := Mk k with hMdef
  have hM : 0 < M := by omega
  set m' := len / M - 1 with hm'
  set t0 := lo / M + 1 with ht0
  set I := Finset.Ico t0 (t0 + m') with hI
  let good : ℕ → Prop := fun t => ∀ j < k, ∀ p : ℕ, p.Prime → 2 * k < p → p ≤ P →
    ¬ p ^ 2 ∣ 1 + M * t + j * M
  let Ps := (Finset.Ioc (2 * k) P).filter Nat.Prime
  let J := (Finset.range k) ×ˢ Ps
  let bad : ℕ × ℕ → Finset ℕ := fun jp => I.filter (fun t => jp.2 ^ 2 ∣ 1 + M * t + jp.1 * M)
  have hsub : I \ J.biUnion bad ⊆ I.filter good := by
    intro t ht
    rw [Finset.mem_sdiff, Finset.mem_biUnion] at ht
    rw [Finset.mem_filter]
    refine ⟨ht.1, fun j hj p hp hpk hpP hdvd => ht.2 ⟨(j, p), ?_, ?_⟩⟩
    · simp only [J, Ps, Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨hj, ⟨hpk, hpP⟩, hp⟩
    · simp only [bad, Finset.mem_filter]
      exact ⟨ht.1, hdvd⟩
  have hbad : ∀ jp ∈ J, ((bad jp).card : ℝ) ≤ (m' : ℝ) / (jp.2 : ℝ) ^ 2 + 1 := by
    intro jp hjp
    simp only [J, Ps, Finset.mem_product, Finset.mem_filter, Finset.mem_Ioc] at hjp
    have hp := hjp.2.2
    have h := card_le_of_modEq_real (S := bad jp) (lo := t0) (len := m') (q := jp.2 ^ 2)
      (by have := hp.pos; positivity) (Finset.filter_subset _ _) (by
        intro x hx y hy
        simp only [bad, Finset.mem_filter] at hx hy
        exact modEq_of_sq_dvd hp hjp.2.1.1 hx.2 hy.2)
    simpa using h
  have hsumbad : ((J.biUnion bad).card : ℝ) ≤ (m' : ℝ) / 2 + (k : ℝ) * (P : ℝ) := by
    have h1 : ((J.biUnion bad).card : ℝ) ≤ ∑ jp ∈ J, ((bad jp).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ jp ∈ J, ((bad jp).card : ℝ) ≤ ∑ jp ∈ J, ((m' : ℝ) / (jp.2 : ℝ) ^ 2 + 1) :=
      Finset.sum_le_sum hbad
    have h3 : ∑ jp ∈ J, ((m' : ℝ) / (jp.2 : ℝ) ^ 2 + 1) =
        (k : ℝ) * ∑ p ∈ Ps, ((m' : ℝ) / (p : ℝ) ^ 2 + 1) := by
      simp only [J, Finset.sum_product, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h4 : ∑ p ∈ Ps, ((m' : ℝ) / (p : ℝ) ^ 2 + 1) ≤
        ∑ p ∈ Finset.Ioc (2 * k) P, ((m' : ℝ) / (p : ℝ) ^ 2 + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by positivity)
    have h5 : ∑ p ∈ Finset.Ioc (2 * k) P, ((m' : ℝ) / (p : ℝ) ^ 2 + 1) ≤
        (m' : ℝ) / (2 * k) + P := by
      rw [Finset.sum_add_distrib]
      have hs := sum_inv_sq_le (2 * k) P (by omega)
      have e : ∑ p ∈ Finset.Ioc (2 * k) P, (m' : ℝ) / (p : ℝ) ^ 2 =
          (m' : ℝ) * ∑ p ∈ Finset.Ioc (2 * k) P, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; congr 1; ext p; ring
      have hc : ∑ p ∈ Finset.Ioc (2 * k) P, (1 : ℝ) ≤ P := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
        exact_mod_cast Nat.sub_le _ _
      have hm0 : (0 : ℝ) ≤ m' := by positivity
      have : (m' : ℝ) * ∑ p ∈ Finset.Ioc (2 * k) P, (1 : ℝ) / (p : ℝ) ^ 2 ≤
          (m' : ℝ) * (1 / ((2 * k : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hs hm0
      rw [e]
      push_cast at this
      have : (m' : ℝ) * (1 / (2 * (k : ℝ))) = (m' : ℝ) / (2 * k) := by ring
      linarith
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h6 : (k : ℝ) * ((m' : ℝ) / (2 * k) + P) = (m' : ℝ) / 2 + (k : ℝ) * (P : ℝ) := by
      field_simp
    calc ((J.biUnion bad).card : ℝ) ≤ (k : ℝ) * ∑ p ∈ Ps, ((m' : ℝ) / (p : ℝ) ^ 2 + 1) := by
          rw [← h3]; exact h1.trans h2
      _ ≤ (k : ℝ) * ((m' : ℝ) / (2 * k) + P) := by
          apply mul_le_mul_of_nonneg_left (h4.trans h5) (by positivity)
      _ = (m' : ℝ) / 2 + (k : ℝ) * (P : ℝ) := h6
  have hgoodcard : (m' : ℝ) / 2 - (k : ℝ) * (P : ℝ) ≤ ((I.filter good).card : ℝ) := by
    have h1 : (I.card : ℝ) ≤ (I \ J.biUnion bad).card + (J.biUnion bad).card := by
      exact_mod_cast Finset.card_le_card_sdiff_add_card
    have h2 : ((I \ J.biUnion bad).card : ℝ) ≤ (I.filter good).card := by
      exact_mod_cast Finset.card_le_card hsub
    have hIc : (I.card : ℝ) = m' := by simp [hI]
    linarith
  have hinj : Set.InjOn (fun t => 1 + M * t) ((I.filter good : Finset ℕ) : Set ℕ) := by
    intro a _ b _ hab
    have : M * a = M * b := by simpa using hab
    exact Nat.eq_of_mul_eq_mul_left hM this
  refine ⟨(I.filter good).image (fun t => 1 + M * t), ?_, ?_, ?_⟩
  · intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨t, ht, rfl⟩ := hn
    rw [Finset.mem_filter, hI, Finset.mem_Ico] at ht
    rw [Finset.mem_Ico]
    have hlo : lo < M * t0 := by
      rw [ht0, mul_add, mul_one]
      exact Nat.lt_div_mul_add hM |>.trans_le (by rw [mul_comm])
    have hlen : M * (len / M) ≤ len := Nat.mul_div_le len M
    have hlo2 : M * (lo / M) ≤ lo := Nat.mul_div_le lo M
    have hm'pos : 1 ≤ len / M := by omega
    have ht1 : t + 1 ≤ lo / M + 1 + (len / M - 1) := by omega
    have h3 : M * (t + 1) ≤ M * (lo / M + 1 + (len / M - 1)) := Nat.mul_le_mul_left M ht1
    have h4 : M * (lo / M + 1 + (len / M - 1)) = M * (lo / M) + M * (len / M) := by
      have : lo / M + 1 + (len / M - 1) = lo / M + len / M := by omega
      rw [this, mul_add]
    have h5 : M * t0 ≤ M * t := Nat.mul_le_mul_left M ht.1.1
    constructor
    · omega
    · rw [mul_add, mul_one] at h3
      omega
  · intro n hn j hj p hp hpP
    rw [Finset.mem_image] at hn
    obtain ⟨t, ht, rfl⟩ := hn
    rw [Finset.mem_filter] at ht
    by_cases hpk : p ≤ 2 * k
    · apply not_sq_dvd_of_small _ hp hpk
      show 1 + M * t ≡ 1 + 0 [MOD Mk k]
      exact (Nat.ModEq.refl 1).add ((Nat.modEq_zero_iff_dvd).2 (dvd_mul_right M t))
    · exact ht.2 j hj p hp (by omega) hpP
  · rw [Finset.card_image_of_injOn hinj]
    have hm'r : (len : ℝ) / M - 2 ≤ m' := by
      have a1 : ((len / M : ℕ) : ℝ) ≥ (len : ℝ) / M - 1 := by
        have := Nat.lt_div_mul_add (a := len) hM
        have h' : (len : ℝ) < ((len / M : ℕ) : ℝ) * M + M := by exact_mod_cast this
        have hMr : (0 : ℝ) < M := by exact_mod_cast hM
        rw [ge_iff_le, div_sub_one hMr.ne', div_le_iff₀ hMr]
        linarith
      have a2 : ((len / M : ℕ) : ℝ) - 1 ≤ (m' : ℝ) := by
        rw [hm']
        rcases Nat.eq_zero_or_pos (len / M) with h0 | h0
        · rw [h0]; simp
        · rw [Nat.cast_sub (by omega)]; simp
      linarith
    have : (len : ℝ) / (2 * M) = (len : ℝ) / M / 2 := by ring
    rw [this]
    linarith

lemma modEq_prod_of_forall {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ι → ℕ)
    (hco : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (q i) (q j)) {a b : ℕ}
    (h : ∀ i ∈ s, a ≡ b [MOD q i]) : a ≡ b [MOD ∏ i ∈ s, q i] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hc : Nat.Coprime (q i) (∏ j ∈ s, q j) := by
      apply Nat.Coprime.prod_right
      intro j hj
      exact hco i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj)
        (fun h => hi (h ▸ hj))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).1 ⟨h i (Finset.mem_insert_self i s),
      ih (fun x hx y hy hxy => hco x (Finset.mem_insert_of_mem hx) y
        (Finset.mem_insert_of_mem hy) hxy) (fun x hx => h x (Finset.mem_insert_of_mem hx))⟩

lemma modEq_of_both_dvd {q n n' c : ℕ} (h : q ∣ n + c) (h' : q ∣ n' + c) : n ≡ n' [MOD q] :=
  Nat.ModEq.add_right_cancel' c
    (((Nat.modEq_zero_iff_dvd).2 h).trans ((Nat.modEq_zero_iff_dvd).2 h').symm)

lemma prime_eq_absurd {M i j p n : ℕ} (hM : 0 < M) (hp : p.Prime) (hij : i < j) (hpj : j * M < p)
    (hi : p ^ 2 ∣ n + i * M) (hj : p ^ 2 ∣ n + j * M) : False := by
  have h1 : p ∣ n + i * M := (dvd_pow_self p two_ne_zero).trans hi
  have h2 : p ∣ n + j * M := (dvd_pow_self p two_ne_zero).trans hj
  have e : n + j * M = (n + i * M) + (j - i) * M := by
    rw [Nat.sub_mul]; have : i * M ≤ j * M := Nat.mul_le_mul_right M hij.le; omega
  rw [e] at h2
  have h3 : p ∣ (j - i) * M := (Nat.dvd_add_right h1).1 h2
  have hpos : 0 < (j - i) * M := Nat.mul_pos (by omega) hM
  have h4 : p ≤ (j - i) * M := Nat.le_of_dvd hpos h3
  have : (j - i) * M ≤ j * M := Nat.mul_le_mul_right M (Nat.sub_le j i)
  omega

open scoped Classical in
/-- Counting starting points all of whose progression terms have a large prime square factor. -/
theorem tuple_count (k M P Y T : ℕ) (hM : 0 < M) (hP : k * M < P) (hY : 1 ≤ Y) :
    (((Finset.range T).filter (fun n => 0 < n ∧ ∀ j < k, ∃ p : ℕ, p.Prime ∧ P < p ∧
        p ^ 2 ∣ n + j * M)).card : ℝ) ≤
      (T : ℝ) * (1 / (P : ℝ)) ^ k + (Y : ℝ) ^ k + k * ((T : ℝ) / Y + Nat.sqrt (T + k * M)) := by
  classical
  set R := Nat.sqrt (T + k * M) with hR
  let Q := (Finset.Ioc P Y).filter Nat.Prime
  let tuples := Fintype.piFinset (fun _ : Fin k => Q)
  let Sol : (Fin k → ℕ) → Finset ℕ := fun f =>
    (Finset.range T).filter (fun n => ∀ j : Fin k, (f j) ^ 2 ∣ n + (j : ℕ) * M)
  let Big : ℕ → Finset ℕ := fun j =>
    (Finset.range T).filter (fun n => 0 < n ∧ ∃ p : ℕ, p.Prime ∧ Y < p ∧ p ^ 2 ∣ n + j * M)
  have hcover : (Finset.range T).filter (fun n => 0 < n ∧ ∀ j < k, ∃ p : ℕ, p.Prime ∧ P < p ∧
      p ^ 2 ∣ n + j * M) ⊆ tuples.biUnion Sol ∪ (Finset.range k).biUnion Big := by
    intro n hn
    rw [Finset.mem_filter] at hn
    by_cases hall : ∀ j : Fin k, ∃ p : ℕ, p.Prime ∧ P < p ∧ p ≤ Y ∧ p ^ 2 ∣ n + (j : ℕ) * M
    · choose f hf using hall
      apply Finset.mem_union_left
      rw [Finset.mem_biUnion]
      refine ⟨f, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro j
        simp only [Q, Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨(hf j).2.1, (hf j).2.2.1⟩, (hf j).1⟩
      · simp only [Sol, Finset.mem_filter]
        exact ⟨hn.1, fun j => (hf j).2.2.2⟩
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      obtain ⟨p, hp, hPp, hdvd⟩ := hn.2.2 j j.isLt
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_range.2 j.isLt, ?_⟩
      simp only [Big, Finset.mem_filter]
      refine ⟨hn.1, hn.2.1, p, hp, ?_, hdvd⟩
      by_contra hle
      push Not at hle
      exact hj p hp hPp hle hdvd
  -- bound for each tuple
  have hSol : ∀ f ∈ tuples, ((Sol f).card : ℝ) ≤ (T : ℝ) / ∏ j, ((f j : ℕ) : ℝ) ^ 2 + 1 := by
    intro f hf
    rw [Fintype.mem_piFinset] at hf
    have hfp : ∀ j, (f j).Prime ∧ P < f j := by
      intro j
      have := hf j
      simp only [Q, Finset.mem_filter, Finset.mem_Ioc] at this
      exact ⟨this.2, this.1.1⟩
    by_cases hinj : Function.Injective f
    · have hprodpos : 0 < ∏ j, (f j) ^ 2 :=
        Finset.prod_pos (fun j _ => pow_pos (hfp j).1.pos 2)
      have h := card_le_of_modEq_real (S := Sol f) (lo := 0) (len := T)
        (q := ∏ j, (f j) ^ 2) hprodpos (by
          intro n hn; simp only [Sol, Finset.mem_filter, Finset.mem_range] at hn
          simp [hn.1]) (by
          intro x hx y hy
          simp only [Sol, Finset.mem_filter] at hx hy
          apply modEq_prod_of_forall
          · intro i _ j _ hij
            apply Nat.Coprime.pow
            exact (Nat.coprime_primes (hfp i).1 (hfp j).1).2 (fun h => hij (hinj h))
          · intro j _
            exact modEq_of_both_dvd (hx.2 j) (hy.2 j))
      simpa using h
    · have hempty : Sol f = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro n hn
        simp only [Sol, Finset.mem_filter] at hn
        simp only [Function.Injective, not_forall] at hinj
        obtain ⟨a, b, hab, hne⟩ := hinj
        rcases lt_or_gt_of_ne (fun h : (a : ℕ) = b => hne (Fin.ext h)) with h | h
        · exact prime_eq_absurd hM (hfp a).1 h
            (by have := (hfp a).2; have := Nat.mul_le_mul_right M (b.isLt.le); omega)
            (hn.2 a) (hab ▸ hn.2 b)
        · exact prime_eq_absurd hM (hfp b).1 h
            (by have := (hfp b).2; have := Nat.mul_le_mul_right M (a.isLt.le); omega)
            (hn.2 b) (hab ▸ hn.2 a)
      rw [hempty]
      simp only [Finset.card_empty, Nat.cast_zero]
      have : (0 : ℝ) ≤ (T : ℝ) / ∏ j, ((f j : ℕ) : ℝ) ^ 2 :=
        div_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg (fun _ _ => sq_nonneg _))
      linarith
  have hBig : ∀ j ∈ Finset.range k, ((Big j).card : ℝ) ≤ (T : ℝ) / Y + R := by
    intro j hj
    have hjk := Finset.mem_range.1 hj
    let Q2 := (Finset.Ioc Y R).filter Nat.Prime
    let D : ℕ → Finset ℕ := fun p => (Finset.range T).filter (fun n => p ^ 2 ∣ n + j * M)
    have hsub : Big j ⊆ Q2.biUnion D := by
      intro n hn
      simp only [Big, Finset.mem_filter, Finset.mem_range] at hn
      obtain ⟨hnT, hn0, p, hp, hYp, hdvd⟩ := hn
      rw [Finset.mem_biUnion]
      refine ⟨p, ?_, ?_⟩
      · simp only [Q2, Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨hYp, ?_⟩, hp⟩
        rw [hR, Nat.le_sqrt']
        have h1 : p ^ 2 ≤ n + j * M := Nat.le_of_dvd (by omega) hdvd
        have h2 : j * M ≤ k * M := Nat.mul_le_mul_right M hjk.le
        have : p * p = p ^ 2 := by ring
        omega
      · simp only [D, Finset.mem_filter, Finset.mem_range]
        exact ⟨hnT, hdvd⟩
    have hD : ∀ p ∈ Q2, ((D p).card : ℝ) ≤ (T : ℝ) / (p : ℝ) ^ 2 + 1 := by
      intro p hp
      simp only [Q2, Finset.mem_filter] at hp
      have h := card_le_of_modEq_real (S := D p) (lo := 0) (len := T) (q := p ^ 2)
        (pow_pos hp.2.pos 2) (by
          intro n hn; simp only [D, Finset.mem_filter, Finset.mem_range] at hn
          simp [hn.1]) (by
          intro x hx y hy
          simp only [D, Finset.mem_filter] at hx hy
          exact modEq_of_both_dvd hx.2 hy.2)
      simpa using h
    calc ((Big j).card : ℝ) ≤ ((Q2.biUnion D).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ p ∈ Q2, ((D p).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ p ∈ Q2, ((T : ℝ) / (p : ℝ) ^ 2 + 1) := Finset.sum_le_sum hD
      _ ≤ ∑ p ∈ Finset.Ioc Y R, ((T : ℝ) / (p : ℝ) ^ 2 + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ ≤ (T : ℝ) / Y + R := by
          rw [Finset.sum_add_distrib]
          have hs := sum_inv_sq_le Y R hY
          have e : ∑ p ∈ Finset.Ioc Y R, (T : ℝ) / (p : ℝ) ^ 2 =
              (T : ℝ) * ∑ p ∈ Finset.Ioc Y R, (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; congr 1; ext p; ring
          have hc : ∑ p ∈ Finset.Ioc Y R, (1 : ℝ) ≤ R := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
            exact_mod_cast Nat.sub_le _ _
          have hT0 : (0 : ℝ) ≤ T := by positivity
          have := mul_le_mul_of_nonneg_left hs hT0
          rw [e]
          have : (T : ℝ) * (1 / (Y : ℝ)) = (T : ℝ) / Y := by ring
          linarith
  -- assemble
  have hsumtuples : ∑ f ∈ tuples, ((T : ℝ) / ∏ j, ((f j : ℕ) : ℝ) ^ 2 + 1) ≤
      (T : ℝ) * (1 / (P : ℝ)) ^ k + (Y : ℝ) ^ k := by
    rw [Finset.sum_add_distrib]
    have e1 : ∑ f ∈ tuples, (T : ℝ) / ∏ j, ((f j : ℕ) : ℝ) ^ 2 =
        (T : ℝ) * ∏ _j : Fin k, ∑ m ∈ Q, (1 : ℝ) / (m : ℝ) ^ 2 := by
      rw [Finset.prod_univ_sum, Finset.mul_sum]
      congr 1; ext f
      rw [div_eq_mul_one_div, Finset.prod_div_distrib, Finset.prod_const_one]
    have hQ : ∑ m ∈ Q, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (P : ℝ) := by
      have hP1 : 1 ≤ P := by omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by positivity)).trans (sum_inv_sq_le P Y hP1)
    have e2 : ∏ _j : Fin k, ∑ m ∈ Q, (1 : ℝ) / (m : ℝ) ^ 2 =
        (∑ m ∈ Q, (1 : ℝ) / (m : ℝ) ^ 2) ^ k := by simp
    have hpow : (∑ m ∈ Q, (1 : ℝ) / (m : ℝ) ^ 2) ^ k ≤ (1 / (P : ℝ)) ^ k :=
      pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hQ k
    have hcard : ∑ f ∈ tuples, (1 : ℝ) ≤ (Y : ℝ) ^ k := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, tuples, Fintype.card_piFinset,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have : Q.card ≤ Y := (Finset.card_filter_le _ _).trans (by simp)
      exact_mod_cast Nat.pow_le_pow_left this k
    rw [e1, e2]
    have hT0 : (0 : ℝ) ≤ T := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpow hT0]
  calc (((Finset.range T).filter (fun n => 0 < n ∧ ∀ j < k, ∃ p : ℕ, p.Prime ∧ P < p ∧
        p ^ 2 ∣ n + j * M)).card : ℝ)
      ≤ ((tuples.biUnion Sol ∪ (Finset.range k).biUnion Big).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hcover
    _ ≤ ((tuples.biUnion Sol).card : ℝ) + ((Finset.range k).biUnion Big).card := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ ∑ f ∈ tuples, ((Sol f).card : ℝ) + ∑ j ∈ Finset.range k, ((Big j).card : ℝ) := by
        gcongr
        · exact_mod_cast Finset.card_biUnion_le
        · exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ f ∈ tuples, ((T : ℝ) / ∏ j, ((f j : ℕ) : ℝ) ^ 2 + 1) +
        ∑ j ∈ Finset.range k, ((T : ℝ) / Y + R) := by
        gcongr with f hf j hj
        · exact hSol f hf
        · exact hBig j hj
    _ ≤ (T : ℝ) * (1 / (P : ℝ)) ^ k + (Y : ℝ) ^ k + k * ((T : ℝ) / Y + R) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        linarith

end Erdos145
