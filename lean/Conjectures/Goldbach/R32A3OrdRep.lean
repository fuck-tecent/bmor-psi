import Mathlib

/-!
# Ordered Representation Count for the Base-3 Set `A₃`

Proves `Conjectures.Goldbach.R32A3OrdRep`: the number of ordered pairs `(a, b)` in `A₃ × A₃`
with `a + b = n` equals `2 ^ (Nat.digits 3 n).count 1`, using the carry-free base-3 recursion.
-/

namespace R32A3OrdRepAux

private def A3 (n : ℕ) : Prop :=
  ∃ (k : ℕ) (f : ℕ → ℕ),
    (∀ i, f i ≤ 1) ∧ (∀ i, k ≤ i → f i = 0) ∧ n = ∑ i ∈ Finset.range k, f i * 3 ^ i

private lemma A3_zero : A3 0 :=
  ⟨0, fun _ => 0, fun _ => Nat.zero_le 1, fun _ _ => rfl, by simp⟩

private lemma A3_iff (n : ℕ) : A3 n ↔ Nat.mod n 3 ≤ 1 ∧ A3 (n / 3) := by
  constructor
  · rintro ⟨k, f, hf1, hfk, hn⟩
    cases k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty] at hn
      subst hn
      exact ⟨by decide, A3_zero⟩
    | succ m =>
      rw [Finset.sum_range_succ'] at hn
      simp only [pow_zero, mul_one] at hn
      have hsum : ∑ i ∈ Finset.range m, f (i + 1) * 3 ^ (i + 1) =
          3 * ∑ i ∈ Finset.range m, f (i + 1) * 3 ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ']
        ring
      rw [hsum] at hn
      have hf0 : f 0 ≤ 1 := hf1 0
      have hmod : Nat.mod n 3 = f 0 := by
        change n % 3 = f 0
        omega
      have hdiv : n / 3 = ∑ i ∈ Finset.range m, f (i + 1) * 3 ^ i := by omega
      refine ⟨hmod.le.trans hf0, m, fun i => f (i + 1), fun i => hf1 (i + 1),
        fun i hi => hfk (i + 1) (Nat.succ_le_succ hi), hdiv⟩
  · rintro ⟨hmod, m, g, hg1, hgm, hdiv⟩
    refine ⟨m + 1, fun i => match i with | 0 => Nat.mod n 3 | i + 1 => g i, ?_, ?_, ?_⟩
    · intro i
      cases i with
      | zero => exact hmod
      | succ j => exact hg1 j
    · intro i hi
      cases i with
      | zero => omega
      | succ j => exact hgm j (Nat.le_of_succ_le_succ hi)
    · rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one]
      have hsum : ∑ i ∈ Finset.range m, g i * 3 ^ (i + 1) =
          3 * ∑ i ∈ Finset.range m, g i * 3 ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ']
        ring
      rw [hsum, ← hdiv]
      change n = 3 * (n / 3) + n % 3
      omega

private noncomputable def repSet (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter (fun x : ℕ × ℕ => A3 x.1 ∧ A3 x.2 ∧ x.1 + x.2 = n)

private lemma mem_repSet {n : ℕ} {x : ℕ × ℕ} :
    x ∈ repSet n ↔ A3 x.1 ∧ A3 x.2 ∧ x.1 + x.2 = n := by
  classical
  simp only [repSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.zero_le, true_and]
  constructor
  · exact fun h => h.2
  · rintro ⟨h1, h2, hsum⟩
    exact ⟨⟨by omega, by omega⟩, h1, h2, hsum⟩

private lemma A3_mul3_add {a r : ℕ} (ha : A3 a) (hr : r ≤ 1) : A3 (3 * a + r) := by
  rw [A3_iff]
  have hm : Nat.mod (3 * a + r) 3 = r := by change (3 * a + r) % 3 = r; omega
  have hd : (3 * a + r) / 3 = a := by omega
  rw [hm, hd]
  exact ⟨hr, ha⟩

private lemma repSet_card_rec (n : ℕ) (_hn : 0 < n) :
    (repSet n).card = (if Nat.mod n 3 = 1 then 2 else 1) * (repSet (n / 3)).card := by
  classical
  have hmod_lt : Nat.mod n 3 < 3 := Nat.mod_lt n (by decide)
  by_cases hm1 : Nat.mod n 3 = 1
  · simp only [hm1, ↓reduceIte]
    let f0 : ℕ × ℕ → ℕ × ℕ := fun p => (3 * p.1, 3 * p.2 + 1)
    let f1 : ℕ × ℕ → ℕ × ℕ := fun p => (3 * p.1 + 1, 3 * p.2)
    have hf0_inj : Function.Injective f0 := by
      rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
      simp only [f0, Prod.mk.injEq] at h
      ext <;> omega
    have hf1_inj : Function.Injective f1 := by
      rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
      simp only [f1, Prod.mk.injEq] at h
      ext <;> omega
    have hdisj : Disjoint ((repSet (n / 3)).image f0) ((repSet (n / 3)).image f1) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx0
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hx1
      simp only [f0, f1, Prod.mk.injEq] at hq
      omega
    have heq : repSet n = (repSet (n / 3)).image f0 ∪ (repSet (n / 3)).image f1 := by
      ext ⟨a, b⟩
      simp only [mem_repSet, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨ha, hb, hab⟩
        have ⟨ha_m, ha_d⟩ := (A3_iff a).mp ha
        have ⟨hb_m, hb_d⟩ := (A3_iff b).mp hb
        have hm1' : n % 3 = 1 := hm1
        have ha_m' : a % 3 ≤ 1 := ha_m
        have hb_m' : b % 3 ≤ 1 := hb_m
        have hdiv : a / 3 + b / 3 = n / 3 := by omega
        by_cases ha0 : a % 3 = 0
        · left
          refine ⟨(a / 3, b / 3), ⟨ha_d, hb_d, hdiv⟩, ?_⟩
          simp only [f0, Prod.mk.injEq]
          omega
        · right
          refine ⟨(a / 3, b / 3), ⟨ha_d, hb_d, hdiv⟩, ?_⟩
          simp only [f1, Prod.mk.injEq]
          omega
      · rintro (⟨⟨p1, p2⟩, ⟨hp1, hp2, hpsum⟩, hmk⟩ | ⟨⟨p1, p2⟩, ⟨hp1, hp2, hpsum⟩, hmk⟩)
        · simp only [f0, Prod.mk.injEq] at hmk
          rcases hmk with ⟨rfl, rfl⟩
          have hm1' : n % 3 = 1 := hm1
          exact ⟨by simpa using A3_mul3_add hp1 (Nat.zero_le 1), A3_mul3_add hp2 le_rfl, by omega⟩
        · simp only [f1, Prod.mk.injEq] at hmk
          rcases hmk with ⟨rfl, rfl⟩
          have hm1' : n % 3 = 1 := hm1
          exact ⟨A3_mul3_add hp1 le_rfl, by simpa using A3_mul3_add hp2 (Nat.zero_le 1), by omega⟩
    rw [heq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hf0_inj, Finset.card_image_of_injective _ hf1_inj]
    ring
  · simp only [hm1, ↓reduceIte, one_mul]
    by_cases hm0 : Nat.mod n 3 = 0
    · let f : ℕ × ℕ → ℕ × ℕ := fun p => (3 * p.1, 3 * p.2)
      have hf_inj : Function.Injective f := by
        rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
        simp only [f, Prod.mk.injEq] at h
        ext <;> omega
      have heq : repSet n = (repSet (n / 3)).image f := by
        ext ⟨a, b⟩
        simp only [mem_repSet, Finset.mem_image]
        constructor
        · rintro ⟨ha, hb, hab⟩
          have ⟨ha_m, ha_d⟩ := (A3_iff a).mp ha
          have ⟨hb_m, hb_d⟩ := (A3_iff b).mp hb
          have hm0' : n % 3 = 0 := hm0
          have ha_m' : a % 3 ≤ 1 := ha_m
          have hb_m' : b % 3 ≤ 1 := hb_m
          refine ⟨(a / 3, b / 3), ⟨ha_d, hb_d, by omega⟩, ?_⟩
          simp only [f, Prod.mk.injEq]
          omega
        · rintro ⟨⟨p1, p2⟩, ⟨hp1, hp2, hpsum⟩, hmk⟩
          simp only [f, Prod.mk.injEq] at hmk
          rcases hmk with ⟨rfl, rfl⟩
          have hm0' : n % 3 = 0 := hm0
          exact ⟨by simpa using A3_mul3_add hp1 (Nat.zero_le 1),
            by simpa using A3_mul3_add hp2 (Nat.zero_le 1), by omega⟩
      rw [heq, Finset.card_image_of_injective _ hf_inj]
    · have hm2 : Nat.mod n 3 = 2 := by
        have hm1' : n % 3 ≠ 1 := hm1
        have hm0' : n % 3 ≠ 0 := hm0
        change n % 3 = 2
        omega
      let f : ℕ × ℕ → ℕ × ℕ := fun p => (3 * p.1 + 1, 3 * p.2 + 1)
      have hf_inj : Function.Injective f := by
        rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
        simp only [f, Prod.mk.injEq] at h
        ext <;> omega
      have heq : repSet n = (repSet (n / 3)).image f := by
        ext ⟨a, b⟩
        simp only [mem_repSet, Finset.mem_image]
        constructor
        · rintro ⟨ha, hb, hab⟩
          have ⟨ha_m, ha_d⟩ := (A3_iff a).mp ha
          have ⟨hb_m, hb_d⟩ := (A3_iff b).mp hb
          have hm2' : n % 3 = 2 := hm2
          have ha_m' : a % 3 ≤ 1 := ha_m
          have hb_m' : b % 3 ≤ 1 := hb_m
          refine ⟨(a / 3, b / 3), ⟨ha_d, hb_d, by omega⟩, ?_⟩
          simp only [f, Prod.mk.injEq]
          omega
        · rintro ⟨⟨p1, p2⟩, ⟨hp1, hp2, hpsum⟩, hmk⟩
          simp only [f, Prod.mk.injEq] at hmk
          rcases hmk with ⟨rfl, rfl⟩
          have hm2' : n % 3 = 2 := hm2
          exact ⟨A3_mul3_add hp1 le_rfl, A3_mul3_add hp2 le_rfl, by omega⟩
      rw [heq, Finset.card_image_of_injective _ hf_inj]

private lemma repSet_card_eq (n : ℕ) : (repSet n).card = 2 ^ (Nat.digits 3 n).count 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn
      have h0 : repSet 0 = {(0, 0)} := by
        ext ⟨a, b⟩
        simp only [mem_repSet, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, _, hab⟩; omega
        · rintro ⟨rfl, rfl⟩; exact ⟨A3_zero, A3_zero, rfl⟩
      rw [h0]
      simp
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      have hlt : n / 3 < n := Nat.div_lt_self hpos (by decide)
      rw [repSet_card_rec n hpos, ih (n / 3) hlt]
      rw [Nat.digits_def' (by decide : 2 ≤ 3) hpos]
      simp only [List.count_cons]
      change (if n % 3 = 1 then 2 else 1) * 2 ^ (Nat.digits 3 (n / 3)).count 1 =
        2 ^ ((Nat.digits 3 (n / 3)).count 1 + if (n % 3 == 1) = true then 1 else 0)
      by_cases hm1 : n % 3 = 1
      · simp [hm1, pow_succ']
      · simp [hm1]

end R32A3OrdRepAux

theorem Conjectures.Goldbach.R32A3OrdRep : (by
    classical
    have A3 : ℕ → Prop := fun n => ∃ (k : ℕ) (f : ℕ → ℕ),
      (∀ i, f i ≤ 1) ∧ (∀ i, k ≤ i → f i = 0) ∧ n = ∑ i ∈ Finset.range k, f i * 3 ^ i
    exact ∀ n : ℕ,
      ((Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter (fun x : ℕ × ℕ =>
        A3 x.1 ∧ A3 x.2 ∧ x.1 + x.2 = n)).card = 2 ^ (Nat.digits 3 n).count 1) := by
  classical
  dsimp only
  intro n
  exact R32A3OrdRepAux.repSet_card_eq n
