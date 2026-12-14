import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

namespace RandBitQuery

lemma pow_pred_le_of_size {b n : ℕ} (hb : 0 < b) (hn : n.size = b) : 2 ^ (b - 1) ≤ n := by
  by_contra h; push Not at h
  have hle : n.size ≤ b - 1 := Nat.size_le.mpr h
  omega

lemma lt_pow_of_size {b n : ℕ} (hn : n.size = b) : n < 2 ^ b := by
  have := Nat.lt_size_self n; rwa [hn] at this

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
      have hev : n % 2 = 0 := by rw [Nat.testBit_zero] at hf; simp at hf; exact hf
      have hn : n = 2 * (n / 2) := by omega
      rw [pow_zero]
      calc (n ^^^ 1) = ((2 * (n / 2)) ^^^ 1) := by rw [← hn]
        _ = 2 * (n / 2) + 1 := h1 (n / 2)
        _ = n + 1 := by omega
    · intro ht
      have hod : n % 2 = 1 := by rw [Nat.testBit_zero] at ht; simp at ht; exact ht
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
    · intro hf; rw [hbit] at hf; have hstep := (ih (n / 2)).1 hf; rw [hre, hstep, pow_succ']; omega
    · intro ht; rw [hbit] at ht; have hstep := (ih (n / 2)).2 ht; rw [hre, pow_succ']; omega

lemma not_prime_xor_one {b p : ℕ} (hb : 3 ≤ b) (hp : p.Prime) (hsz : p.size = b) :
    ¬ (p ^^^ 2 ^ 0).Prime := by
  have hp4 : 4 ≤ p := by
    have h1 : 2 ^ (b - 1) ≤ p := pow_pred_le_of_size (by omega) hsz
    have hpow : 4 ≤ 2 ^ (b - 1) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hodd : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hp with rfl | h
    · omega
    · exact h
  have hbit0 : p.testBit 0 = true := by rw [Nat.testBit_zero]; simp [hodd]
  have hsub := (flip_add_sub 0 p).2 hbit0
  have hxe : p ^^^ 2 ^ 0 = p - 1 := by omega
  rw [hxe]
  intro hpr
  rcases hpr.eq_one_or_self_of_dvd 2 (by omega : 2 ∣ p - 1) with h | h <;> omega

lemma exists_composite_in_pair {b p i j : ℕ} (hb : 3 ≤ b) (hp : p.Prime) (hsz : p.size = b)
    (hi : i + 1 < b) (hj : j + 1 < b) (hij : i ≠ j) :
    ∃ n : ℕ, n.size = b ∧ ¬ n.Prime ∧
      ∀ k : ℕ, k ≠ i → k ≠ j → n.testBit k = p.testBit k := by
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
  have hcases : (p ^^^ 2 ^ i) % 3 = 0 ∨ (p ^^^ 2 ^ j) % 3 = 0 ∨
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
  rcases hcases with h | h | h
  · refine ⟨p ^^^ 2 ^ i, hsz_i, hnp3 _ h4i h, fun k hki _ => ?_⟩
    rw [Nat.testBit_xor, Nat.testBit_two_pow]; simp [hki.symm]
  · refine ⟨p ^^^ 2 ^ j, hsz_j, hnp3 _ h4j h, fun k _ hkj => ?_⟩
    rw [Nat.testBit_xor, Nat.testBit_two_pow]; simp [hkj.symm]
  · refine ⟨(p ^^^ 2 ^ i) ^^^ 2 ^ j, hsz_ij, hnp3 _ h4ij h, fun k hki hkj => ?_⟩
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow]
    simp [hki.symm, hkj.symm]

lemma trace_eq_of_bits_eq {b R : ℕ}
    (next : Fin R → List Bool → List Bool → Sum Bool (Fin b))
    (c : List Bool) (r : Fin R) (p n : ℕ) (t : ℕ)
    (hbits : ∀ i ∈ (Nat.rec (motive := fun _ => List Bool × Finset (Fin b)) ([], ∅)
      (fun _ s => match next r c s.1 with
        | .inl _ => s
        | .inr i => (s.1 ++ [p.testBit i.val], insert i s.2)) t).2,
      n.testBit i.val = p.testBit i.val) :
    Nat.rec (motive := fun _ => List Bool × Finset (Fin b)) ([], ∅)
      (fun _ s => match next r c s.1 with
        | .inl _ => s
        | .inr i => (s.1 ++ [n.testBit i.val], insert i s.2)) t =
    Nat.rec (motive := fun _ => List Bool × Finset (Fin b)) ([], ∅)
      (fun _ s => match next r c s.1 with
        | .inl _ => s
        | .inr i => (s.1 ++ [p.testBit i.val], insert i s.2)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    set sp := Nat.rec (motive := fun _ => List Bool × Finset (Fin b)) ([], ∅)
      (fun _ s => match next r c s.1 with
        | .inl _ => s
        | .inr i => (s.1 ++ [p.testBit i.val], insert i s.2)) t
    have hsub : sp.2 ⊆ (match next r c sp.1 with
        | .inl _ => sp
        | .inr i => (sp.1 ++ [p.testBit i.val], insert i sp.2)).2 := by
      cases next r c sp.1 with
      | inl _ => exact Finset.Subset.refl _
      | inr i => exact Finset.subset_insert i sp.2
    have hprev := ih (fun i hi => hbits i (hsub hi))
    change (match next r c _ with | .inl _ => _ | .inr i => _) =
      (match next r c sp.1 with | .inl _ => sp | .inr i => (sp.1 ++ [p.testBit i.val], insert i sp.2))
    rw [hprev]
    cases hnx : next r c sp.1 with
    | inl _ => rfl
    | inr i =>
      dsimp only
      have hi : i ∈ (match next r c sp.1 with
          | .inl _ => sp
          | .inr j => (sp.1 ++ [p.testBit j.val], insert j sp.2)).2 := by
        rw [hnx]; exact Finset.mem_insert_self i sp.2
      rw [hbits i hi]

end RandBitQuery

theorem Conjectures.PrimeCertificates.LowerRandomizedBitQueryCost : (by
  classical
  exact ∀ (b R T : ℕ), 3 ≤ b → 0 < R →
    ∀ next : Fin R → List Bool → List Bool → Sum Bool (Fin b),
      let trace := fun (n : ℕ) (c : List Bool) (r : Fin R) =>
        Nat.rec (motive := fun _ => List Bool × Finset (Fin b)) ([], ∅)
          (fun _ s => match next r c s.1 with
            | .inl _ => s
            | .inr i => (s.1 ++ [n.testBit i.val], insert i s.2)) T
      let A := fun (n : ℕ) (c : List Bool) =>
        ((Finset.univ : Finset (Fin R)).filter
          (fun r => next r c (trace n c r).1 = Sum.inl true)).card
      (∀ (n : ℕ) (c : List Bool), n.size = b → ¬ n.Prime → 3 * A n c ≤ R) →
      ∀ (p : ℕ) (c : List Bool), p.Prime → p.size = b → 2 * R ≤ 3 * A p c →
        R * (b / 2) ≤ 3 * ∑ r : Fin R, (trace p c r).2.card) := by
  classical
  intro b R T hb hR next trace A hsound p c hp hsz hcomp
  let block : ℕ → Finset (Fin b) := fun m =>
    if hm : m = 0 then
      {⟨0, by omega⟩}
    else if hm2 : 2 * m < b - 1 then
      {⟨2 * m - 1, by omega⟩, ⟨2 * m, by omega⟩}
    else ∅
  have hblock_comp : ∀ m ∈ Finset.range (b / 2),
      ∃ n : ℕ, n.size = b ∧ ¬ n.Prime ∧
        ∀ i : Fin b, i ∉ block m → n.testBit i.val = p.testBit i.val := by
    intro m hm
    have hm_lt : m < b / 2 := Finset.mem_range.mp hm
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨p ^^^ 2 ^ 0, RandBitQuery.size_xor_pow_of_lt hsz (by omega),
        RandBitQuery.not_prime_xor_one hb hp hsz, fun i hi => ?_⟩
      have hi0 : i.val ≠ 0 := by
        intro h; apply hi
        simp only [block, dite_true, Finset.mem_singleton]
        exact Fin.ext h
      rw [Nat.testBit_xor, Nat.testBit_two_pow]; simp [hi0.symm]
    · have hm2 : 2 * m < b - 1 := by omega
      obtain ⟨n, hnsz, hnnp, hnbits⟩ :=
        RandBitQuery.exists_composite_in_pair hb hp hsz
          (i := 2 * m - 1) (j := 2 * m) (by omega) (by omega) (by omega)
      refine ⟨n, hnsz, hnnp, fun i hi => ?_⟩
      have hne1 : i.val ≠ 2 * m - 1 := by
        intro h; apply hi
        simp only [block, dite_eq_right_iff, dite_eq_left_iff]
        rw [dif_neg hm0, dif_pos hm2]
        exact Finset.mem_insert.mpr (Or.inl (Fin.ext h))
      have hne2 : i.val ≠ 2 * m := by
        intro h; apply hi
        rw [show block m = {⟨2 * m - 1, by omega⟩, ⟨2 * m, by omega⟩} by
          simp only [block, dif_neg hm0, dif_pos hm2]]
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h)))
      exact hnbits i.val hne1 hne2
  have hblock_hit : ∀ m ∈ Finset.range (b / 2),
      R ≤ 3 * ((Finset.univ : Finset (Fin R)).filter
        (fun r => ((trace p c r).2 ∩ block m).Nonempty)).card := by
    intro m hm
    obtain ⟨n, hnsz, hnnp, hnbits⟩ := hblock_comp m hm
    have hsound_n := hsound n c hnsz hnnp
    let AccP := (Finset.univ : Finset (Fin R)).filter
      (fun r => next r c (trace p c r).1 = Sum.inl true)
    let AccN := (Finset.univ : Finset (Fin R)).filter
      (fun r => next r c (trace n c r).1 = Sum.inl true)
    let HitM := (Finset.univ : Finset (Fin R)).filter
      (fun r => ((trace p c r).2 ∩ block m).Nonempty)
    have hsub : AccP ⊆ AccN ∪ HitM := by
      intro r hr
      by_cases hhit : ((trace p c r).2 ∩ block m).Nonempty
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit⟩)
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        have hdisj : ∀ i ∈ (trace p c r).2, i ∉ block m := fun i hi hbm =>
          hhit ⟨i, Finset.mem_inter.mpr ⟨hi, hbm⟩⟩
        have htr : trace n c r = trace p c r :=
          RandBitQuery.trace_eq_of_bits_eq next c r p n T (fun i hi => hnbits i (hdisj i hi))
        rw [htr]
        exact (Finset.mem_filter.mp hr).2
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le AccN HitM)
    change A p c ≤ A n c + ((Finset.univ : Finset (Fin R)).filter
      (fun r => ((trace p c r).2 ∩ block m).Nonempty)).card at hle
    omega
  have hsum_R : R * (b / 2) ≤
      3 * ∑ m ∈ Finset.range (b / 2),
        ((Finset.univ : Finset (Fin R)).filter
          (fun r => ((trace p c r).2 ∩ block m).Nonempty)).card := by
    calc
      R * (b / 2) = ∑ _m ∈ Finset.range (b / 2), R := by
        rw [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul, mul_comm]
      _ ≤ ∑ m ∈ Finset.range (b / 2),
            3 * ((Finset.univ : Finset (Fin R)).filter
              (fun r => ((trace p c r).2 ∩ block m).Nonempty)).card :=
        Finset.sum_le_sum hblock_hit
      _ = 3 * ∑ m ∈ Finset.range (b / 2),
            ((Finset.univ : Finset (Fin R)).filter
              (fun r => ((trace p c r).2 ∩ block m).Nonempty)).card := by
        rw [← Finset.mul_sum]
  have hswap : ∑ m ∈ Finset.range (b / 2),
        ((Finset.univ : Finset (Fin R)).filter
          (fun r => ((trace p c r).2 ∩ block m).Nonempty)).card =
      ∑ r : Fin R, ((Finset.range (b / 2)).filter
        (fun m => ((trace p c r).2 ∩ block m).Nonempty)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hdisj_blocks : ∀ r : Fin R,
      ((Finset.range (b / 2)).filter
        (fun m => ((trace p c r).2 ∩ block m).Nonempty)).card ≤ (trace p c r).2.card := by
    intro r
    let M := (Finset.range (b / 2)).filter (fun m => ((trace p c r).2 ∩ block m).Nonempty)
    have hdisj : ∀ m₁ ∈ Finset.range (b / 2), ∀ m₂ ∈ Finset.range (b / 2),
        m₁ ≠ m₂ → Disjoint (block m₁) (block m₂) := by
      intro m₁ hm₁ m₂ hm₂ hne
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 : m₁ < b / 2 := Finset.mem_range.mp hm₁
      have h2 : m₂ < b / 2 := Finset.mem_range.mp hm₂
      have hv1 : (m₁ = 0 ∧ i.val = 0) ∨ (0 < m₁ ∧ (i.val = 2 * m₁ - 1 ∨ i.val = 2 * m₁)) := by
        by_cases h0 : m₁ = 0
        · rw [show block m₁ = {⟨0, by omega⟩} by simp [block, h0]] at hi1
          exact Or.inl ⟨h0, by rw [Finset.mem_singleton.mp hi1]⟩
        · have hlt : 2 * m₁ < b - 1 := by omega
          rw [show block m₁ = {⟨2 * m₁ - 1, by omega⟩, ⟨2 * m₁, by omega⟩} by
            simp [block, h0, hlt]] at hi1
          rcases Finset.mem_insert.mp hi1 with rfl | hmem
          · exact Or.inr ⟨by omega, Or.inl rfl⟩
          · rw [Finset.mem_singleton.mp hmem]; exact Or.inr ⟨by omega, Or.inr rfl⟩
      have hv2 : (m₂ = 0 ∧ i.val = 0) ∨ (0 < m₂ ∧ (i.val = 2 * m₂ - 1 ∨ i.val = 2 * m₂)) := by
        by_cases h0 : m₂ = 0
        · rw [show block m₂ = {⟨0, by omega⟩} by simp [block, h0]] at hi2
          exact Or.inl ⟨h0, by rw [Finset.mem_singleton.mp hi2]⟩
        · have hlt : 2 * m₂ < b - 1 := by omega
          rw [show block m₂ = {⟨2 * m₂ - 1, by omega⟩, ⟨2 * m₂, by omega⟩} by
            simp [block, h0, hlt]] at hi2
          rcases Finset.mem_insert.mp hi2 with rfl | hmem
          · exact Or.inr ⟨by omega, Or.inl rfl⟩
          · rw [Finset.mem_singleton.mp hmem]; exact Or.inr ⟨by omega, Or.inr rfl⟩
      rcases hv1 with ⟨rfl, h01⟩ | ⟨hp1, h01 | h01⟩ <;>
      rcases hv2 with ⟨rfl, h02⟩ | ⟨hp2, h02 | h02⟩ <;> omega
    have hcard_le : M.card ≤ ∑ m ∈ M, ((trace p c r).2 ∩ block m).card := by
      calc
        M.card = ∑ _m ∈ M, 1 := by simp
        _ ≤ ∑ m ∈ M, ((trace p c r).2 ∩ block m).card := by
          refine Finset.sum_le_sum fun m hm => Finset.one_le_card.mpr (Finset.mem_filter.mp hm).2
    have hbiu : ∑ m ∈ M, ((trace p c r).2 ∩ block m).card =
        (M.biUnion (fun m => (trace p c r).2 ∩ block m)).card := by
      symm
      apply Finset.card_biUnion
      intro m₁ hm₁ m₂ hm₂ hne
      exact (hdisj m₁ (Finset.mem_filter.mp hm₁).1 m₂ (Finset.mem_filter.mp hm₂).1 hne).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hsub_tr : M.biUnion (fun m => (trace p c r).2 ∩ block m) ⊆ (trace p c r).2 := by
      intro i hi
      obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_inter.mp hm).1
    exact hcard_le.trans (by rw [hbiu]; exact Finset.card_le_card hsub_tr)
  calc
    R * (b / 2) ≤ 3 * ∑ m ∈ Finset.range (b / 2),
        ((Finset.univ : Finset (Fin R)).filter
          (fun r => ((trace p c r).2 ∩ block m).Nonempty)).card := hsum_R
    _ = 3 * ∑ r : Fin R, ((Finset.range (b / 2)).filter
        (fun m => ((trace p c r).2 ∩ block m).Nonempty)).card := by rw [hswap]
    _ ≤ 3 * ∑ r : Fin R, (trace p c r).2.card :=
        Nat.mul_le_mul_left 3 (Finset.sum_le_sum fun r _ => hdisj_blocks r)
