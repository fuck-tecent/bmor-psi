import Mathlib

namespace Conjectures.TriangleLogSaving.Lc1Aux

open Finset

noncomputable section

def blockMaj (B x j : ℕ) : Bool :=
  decide (B < 2 * ((Finset.range B).filter fun i => x.testBit (j * B + i) = true).card)

private lemma testBit_eq_mod2 (n i : ℕ) :
    n.testBit i = decide ((n / 2 ^ i) % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]

private lemma testBit_add_two_pow_mul_lt {B y q i : ℕ} (hi : i < B) :
    (y + 2 ^ B * q).testBit i = y.testBit i := by
  rw [testBit_eq_mod2, testBit_eq_mod2]
  have hpow : 2 ^ B = 2 ^ i * 2 ^ (B - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi.le]
  have hdiv : (y + 2 ^ B * q) / 2 ^ i = y / 2 ^ i + 2 ^ (B - i) * q := by
    rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
  have heven : 2 ∣ 2 ^ (B - i) := dvd_pow_self 2 (by omega)
  have hmod : (y / 2 ^ i + 2 ^ (B - i) * q) % 2 = (y / 2 ^ i) % 2 := by
    rcases heven with ⟨t, ht⟩
    rw [ht, mul_assoc, Nat.add_mul_mod_self_left]
  rw [hdiv, hmod]

private lemma testBit_add_two_pow_mul_ge {B y q r : ℕ} (hy : y < 2 ^ B) :
    (y + 2 ^ B * q).testBit (B + r) = q.testBit r := by
  rw [testBit_eq_mod2, testBit_eq_mod2]
  have hdiv1 : (y + 2 ^ B * q) / 2 ^ B = q := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hy, zero_add]
  rw [pow_add, ← Nat.div_div_eq_div_mul, hdiv1]

private lemma testBit_sub_from_all_ones {B y i : ℕ} (hy : y < 2 ^ B) (hi : i < B) :
    ((2 ^ B - 1 - y).testBit i) = !(y.testBit i) := by
  -- Use bitwise identity: for y < 2^B, (2^B - 1 - y) + y = 2^B - 1 with no carries
  have hadd : (2 ^ B - 1 - y) + y = 2 ^ B - 1 := Nat.sub_add_cancel (by omega)
  have hpow : 2 ^ B = 2 ^ (i + 1) * 2 ^ (B - (i + 1)) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hdiv_all : (2 ^ B - 1) / 2 ^ i = 2 ^ (B - i) - 1 := by
    have h1 : 2 ^ B = 2 ^ i * 2 ^ (B - i) := by rw [← pow_add, Nat.add_sub_of_le hi.le]
    have h2 : 1 ≤ 2 ^ (B - i) := Nat.one_le_pow _ _ (by decide)
    have h3 : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by decide)
    have h4 : 2 ^ B - 1 = (2 ^ i - 1) + 2 ^ i * (2 ^ (B - i) - 1) := by
      have hle : 2 ^ i ≤ 2 ^ B := by rw [h1]; exact Nat.le_mul_of_pos_right _ (by positivity)
      have : 2 ^ i * (2 ^ (B - i) - 1) = 2 ^ i * 2 ^ (B - i) - 2 ^ i := Nat.mul_sub_one _ _
      omega
    rw [h4, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (Nat.sub_lt (by positivity) zero_lt_one), zero_add]
  have hmod_sum : (2 ^ B - 1 - y) % 2 ^ i + y % 2 ^ i = 2 ^ i - 1 := by
    have h1 : 2 ^ i ∣ 2 ^ B := pow_dvd_pow 2 hi.le
    rcases h1 with ⟨k, hk⟩
    have hk1 : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      rw [this, mul_zero] at hk
      have : 0 < 2 ^ B := by positivity
      omega
    have hdiv_eq : (2 ^ B - 1) % 2 ^ i = 2 ^ i - 1 := by
      have hsub : 2 ^ B - 1 = (2 ^ i - 1) + 2 ^ i * (k - 1) := by
        have hle : 2 ^ i ≤ 2 ^ B := by rw [hk]; exact Nat.le_mul_of_pos_right _ (by omega)
        have : 2 ^ i * (k - 1) = 2 ^ i * k - 2 ^ i := Nat.mul_sub_one _ _
        have : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by decide)
        omega
      rw [hsub, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (Nat.sub_lt (by positivity) zero_lt_one)]
    have hle1 : (2 ^ B - 1 - y) % 2 ^ i < 2 ^ i := Nat.mod_lt _ (by positivity)
    have hle2 : y % 2 ^ i < 2 ^ i := Nat.mod_lt _ (by positivity)
    -- If their sum were ≥ 2^i, then carrying into the quotient would contradict the exact sum;
    -- Wait: simply notice ((2^B - 1 - y) % 2^i + y % 2^i) % 2^i = (2^B - 1) % 2^i = 2^i - 1
    -- and sum < 2 * 2^i - 1, so sum = 2^i - 1!
    have hcong : ((2 ^ B - 1 - y) % 2 ^ i + y % 2 ^ i) % 2 ^ i = 2 ^ i - 1 := by
      rw [← Nat.add_mod, hadd, hdiv_eq]
    have hlt_twice : (2 ^ B - 1 - y) % 2 ^ i + y % 2 ^ i < 2 * 2 ^ i - 1 := by omega
    by_contra hne
    have hge : 2 ^ i ≤ (2 ^ B - 1 - y) % 2 ^ i + y % 2 ^ i := by
      by_contra hlt
      have := Nat.mod_eq_of_lt (by omega : (2 ^ B - 1 - y) % 2 ^ i + y % 2 ^ i < 2 ^ i)
      omega
    have hmod2 : ((2 ^ B - 1 - y) % 2 ^ i + y % 2 ^ i) % 2 ^ i =
        (2 ^ B - 1 - y) % 2 ^ i + y % 2 ^ i - 2 ^ i := by
      have hsub := Nat.mod_eq_sub_mod hge
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
    omega
  have hdiv_sum : (2 ^ B - 1 - y) / 2 ^ i + y / 2 ^ i = 2 ^ (B - i) - 1 := by
    have ha := Nat.div_add_mod (2 ^ B - 1 - y) (2 ^ i)
    have hb := Nat.div_add_mod y (2 ^ i)
    have hc := Nat.div_add_mod (2 ^ B - 1) (2 ^ i)
    have h1 : 2 ^ i * ((2 ^ B - 1 - y) / 2 ^ i + y / 2 ^ i) = 2 ^ i * ((2 ^ B - 1) / 2 ^ i) := by
      have hdiv_eq : (2 ^ B - 1) % 2 ^ i = 2 ^ i - 1 := by
        have : 2 ^ i * ((2 ^ B - 1) / 2 ^ i) + (2 ^ B - 1) % 2 ^ i = 2 ^ B - 1 := hc
        rw [hdiv_all] at this
        have hpow' : 2 ^ B = 2 ^ i * 2 ^ (B - i) := by rw [← pow_add, Nat.add_sub_of_le hi.le]
        have hm : 2 ^ i * (2 ^ (B - i) - 1) = 2 ^ i * 2 ^ (B - i) - 2 ^ i := Nat.mul_sub_one _ _
        have hpos1 : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by decide)
        have hpos2 : 1 ≤ 2 ^ (B - i) := Nat.one_le_pow _ _ (by decide)
        omega
      linarith
    have h2 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ i) h1
    rw [hdiv_all] at h2
    exact h2
  have hodd : (2 ^ (B - i) - 1) % 2 = 1 := by
    have hev : 2 ∣ 2 ^ (B - i) := dvd_pow_self 2 (by omega)
    have hge2 : 2 ≤ 2 ^ (B - i) := by
      rcases hev with ⟨k, hk⟩
      have : 0 < 2 ^ (B - i) := by positivity
      omega
    rcases hev with ⟨k, hk⟩
    omega
  rw [testBit_eq_mod2, testBit_eq_mod2]
  have ha2 : ((2 ^ B - 1 - y) / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb2 : (y / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hsum2 : ((2 ^ B - 1 - y) / 2 ^ i + y / 2 ^ i) % 2 = 1 := by rw [hdiv_sum]; exact hodd
  rw [Nat.add_mod] at hsum2
  by_cases hyb : (y / 2 ^ i) % 2 = 1
  · have hzero : ((2 ^ B - 1 - y) / 2 ^ i) % 2 = 0 := by omega
    simp [hyb, hzero]
  · have hzero : (y / 2 ^ i) % 2 = 0 := by omega
    have hone : ((2 ^ B - 1 - y) / 2 ^ i) % 2 = 1 := by omega
    simp [hzero, hone]

lemma card_blockMaj_zero (B : ℕ) (hOdd : Odd B) (b : Bool) :
    ((Finset.range (2 ^ B)).filter (fun y => blockMaj B y 0 = b)).card = 2 ^ (B - 1) := by
  rcases hOdd with ⟨q, hBq⟩
  have hB1 : 1 ≤ B := by omega
  let flip : ℕ → ℕ := fun y => 2 ^ B - 1 - y
  have hflip_maj : ∀ y < 2 ^ B, blockMaj B (flip y) 0 = !(blockMaj B y 0) := by
    intro y hy
    unfold blockMaj
    simp only [zero_mul, zero_add]
    have hcompl :
        ((Finset.range B).filter fun i => (flip y).testBit i = true) =
        (Finset.range B).filter fun i => ¬ (y.testBit i = true) := by
      ext i
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨hi, hbit⟩
        refine ⟨hi, ?_⟩
        rw [testBit_sub_from_all_ones hy hi] at hbit
        cases h : y.testBit i <;> simp_all
      · rintro ⟨hi, hbit⟩
        refine ⟨hi, ?_⟩
        rw [testBit_sub_from_all_ones hy hi]
        cases h : y.testBit i <;> simp_all
    rw [hcompl]
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range B)
      (fun i => y.testBit i = true)
    rw [Finset.card_range] at hsum
    by_cases h : B < 2 * ((Finset.range B).filter fun i => y.testBit i = true).card
    · have h' : ¬ B < 2 * ((Finset.range B).filter fun i => ¬ y.testBit i = true).card := by omega
      rw [decide_eq_true h, decide_eq_false h']; rfl
    · have h' : B < 2 * ((Finset.range B).filter fun i => ¬ y.testBit i = true).card := by omega
      rw [decide_eq_false h, decide_eq_true h']; rfl
  have heq :
      ((Finset.range (2 ^ B)).filter (fun y => blockMaj B y 0 = true)).card =
      ((Finset.range (2 ^ B)).filter (fun y => blockMaj B y 0 = false)).card := by
    refine Finset.card_bij (fun y _ => flip y) ?_ ?_ ?_
    · intro y hy
      obtain ⟨hyR, hmaj⟩ := Finset.mem_filter.mp hy
      have hylt : y < 2 ^ B := Finset.mem_range.mp hyR
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [flip]; omega), ?_⟩
      rw [hflip_maj y hylt, hmaj]; rfl
    · intro y1 hy1 y2 hy2 heq
      have h1 : y1 < 2 ^ B := Finset.mem_range.mp (Finset.mem_filter.mp hy1).1
      have h2 : y2 < 2 ^ B := Finset.mem_range.mp (Finset.mem_filter.mp hy2).1
      dsimp only [flip] at heq
      omega
    · intro y hy
      obtain ⟨hyR, hmaj⟩ := Finset.mem_filter.mp hy
      have hylt : y < 2 ^ B := Finset.mem_range.mp hyR
      refine ⟨flip y, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [flip]; omega), ?_⟩, ?_⟩
      · rw [hflip_maj y hylt, hmaj]; rfl
      · dsimp only [flip]; omega
  have hsum :
      ((Finset.range (2 ^ B)).filter (fun y => blockMaj B y 0 = true)).card +
      ((Finset.range (2 ^ B)).filter (fun y => blockMaj B y 0 = false)).card = 2 ^ B := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 ^ B))
      (fun y => blockMaj B y 0 = true)
    have hflt : (Finset.range (2 ^ B)).filter (fun y => ¬ blockMaj B y 0 = true) =
        (Finset.range (2 ^ B)).filter (fun y => blockMaj B y 0 = false) := by
      ext y; simp only [mem_filter, Bool.not_eq_true]
    rw [hflt, Finset.card_range] at h
    exact h
  have hpow : 2 ^ B = 2 * 2 ^ (B - 1) := by
    have : B = (B - 1) + 1 := by omega
    nth_rw 1 [this]; rw [pow_succ]; ring
  cases b <;> omega

lemma card_tag_fiber (B : ℕ) (hOdd : Odd B) :
    ∀ (k M : ℕ), k * B ≤ M → ∀ (t : Fin k → Bool),
      ((Finset.range (2 ^ M)).filter (fun x => (fun j : Fin k => blockMaj B x j.val) = t)).card =
        2 ^ (M - k) := by
  intro k
  induction k with
  | zero =>
    intro M _ t
    have hflt : (Finset.range (2 ^ M)).filter (fun x => (fun j : Fin 0 => blockMaj B x j.val) = t) =
        Finset.range (2 ^ M) := by
      ext x; simp only [mem_filter, and_iff_left_iff_imp]; intro _; funext j; exact Fin.elim0 j
    rw [hflt, Finset.card_range, Nat.sub_zero]
  | succ k ih =>
    intro M hkM t
    have hB1 : 1 ≤ B := by rcases hOdd with ⟨q, hq⟩; omega
    have hBM : B ≤ M := by nlinarith
    have hkMB : k * B ≤ M - B := by
      have : (k + 1) * B = k * B + B := by ring
      omega
    let S0 := (Finset.range (2 ^ B)).filter (fun y => blockMaj B y 0 = t 0)
    let S1 := (Finset.range (2 ^ (M - B))).filter
      (fun q => (fun j : Fin k => blockMaj B q j.val) = fun j => t j.succ)
    let Stot := (Finset.range (2 ^ M)).filter
      (fun x => (fun j : Fin (k + 1) => blockMaj B x j.val) = t)
    have hMpow : 2 ^ M = 2 ^ B * 2 ^ (M - B) := by rw [← pow_add, Nat.add_sub_of_le hBM]
    have hmaj0 : ∀ y < 2 ^ B, ∀ q : ℕ, blockMaj B (y + 2 ^ B * q) 0 = blockMaj B y 0 := by
      intro y hy q
      unfold blockMaj
      simp only [zero_mul, zero_add]
      have hset : ((Finset.range B).filter fun i => (y + 2 ^ B * q).testBit i = true) =
          (Finset.range B).filter fun i => y.testBit i = true := by
        ext i
        simp only [mem_filter, mem_range]
        exact ⟨fun ⟨hi, hb⟩ => ⟨hi, by rwa [← testBit_add_two_pow_mul_lt hi]⟩,
               fun ⟨hi, hb⟩ => ⟨hi, by rwa [testBit_add_two_pow_mul_lt hi]⟩⟩
      rw [hset]
    have hmajS : ∀ y < 2 ^ B, ∀ q : ℕ, ∀ j : Fin k,
        blockMaj B (y + 2 ^ B * q) j.succ.val = blockMaj B q j.val := by
      intro y hy q j
      unfold blockMaj
      have hset : ((Finset.range B).filter fun i => (y + 2 ^ B * q).testBit (j.succ.val * B + i) = true) =
          (Finset.range B).filter fun i => q.testBit (j.val * B + i) = true := by
        ext i
        simp only [mem_filter, mem_range]
        have hidx : j.succ.val * B + i = B + (j.val * B + i) := by
          simp only [Fin.val_succ]; ring
        constructor
        · rintro ⟨hi, hb⟩
          rw [hidx, testBit_add_two_pow_mul_ge hy] at hb
          exact ⟨hi, hb⟩
        · rintro ⟨hi, hb⟩
          refine ⟨hi, ?_⟩
          rw [hidx, testBit_add_two_pow_mul_ge hy]
          exact hb
      rw [hset]
    have hcard : Stot.card = (S0 ×ˢ S1).card := by
      symm
      refine Finset.card_bij (fun p _ => p.1 + 2 ^ B * p.2) ?_ ?_ ?_
      · rintro ⟨y, q⟩ hp
        obtain ⟨hy, hq⟩ := Finset.mem_product.mp hp
        obtain ⟨hyR, hymaj⟩ := Finset.mem_filter.mp hy
        obtain ⟨hqR, hqmaj⟩ := Finset.mem_filter.mp hq
        have hylt : y < 2 ^ B := Finset.mem_range.mp hyR
        have hqlt : q < 2 ^ (M - B) := Finset.mem_range.mp hqR
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · dsimp only
          rw [hMpow]
          have : q + 1 ≤ 2 ^ (M - B) := hqlt
          have h1 : 2 ^ B * (q + 1) ≤ 2 ^ B * 2 ^ (M - B) := Nat.mul_le_mul_left _ this
          have h2 : 2 ^ B * (q + 1) = 2 ^ B * q + 2 ^ B := by ring
          omega
        · funext j
          dsimp only
          refine Fin.cases ?_ ?_ j
          · rw [Fin.val_zero, hmaj0 y hylt q]; exact hymaj
          · intro j'; rw [hmajS y hylt q j']; exact congrFun hqmaj j'
      · rintro ⟨y1, q1⟩ hp1 ⟨y2, q2⟩ hp2 heq
        have hy1 : y1 < 2 ^ B := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).1
        have hy2 : y2 < 2 ^ B := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).1
        dsimp only at heq
        have hqeq : q1 = q2 := by
          have h1 : (y1 + 2 ^ B * q1) / 2 ^ B = q1 := by
            rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hy1, zero_add]
          have h2 : (y2 + 2 ^ B * q2) / 2 ^ B = q2 := by
            rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hy2, zero_add]
          rw [← h1, heq, h2]
        subst hqeq
        have hyeq : y1 = y2 := by omega
        subst hyeq; rfl
      · intro x hx
        obtain ⟨hxR, hxmaj⟩ := Finset.mem_filter.mp hx
        have hxlt : x < 2 ^ M := Finset.mem_range.mp hxR
        let y := x % 2 ^ B
        let q := x / 2 ^ B
        have hylt : y < 2 ^ B := Nat.mod_lt _ (by positivity)
        have hqlt : q < 2 ^ (M - B) := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          rw [mul_comm, ← hMpow]
          exact hxlt
        have hxeq : y + 2 ^ B * q = x := by
          dsimp only [y, q]; rw [add_comm]; exact Nat.div_add_mod x (2 ^ B)
        refine ⟨(y, q), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hylt, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqlt, ?_⟩⟩, hxeq⟩
        · rw [← hmaj0 y hylt q, hxeq]
          exact congrFun hxmaj 0
        · funext j'
          rw [← hmajS y hylt q j', hxeq]
          exact congrFun hxmaj j'.succ
    rw [hcard, Finset.card_product, card_blockMaj_zero B hOdd (t 0), ih (M - B) hkMB _, ← pow_add]
    have hk1M : k + 1 ≤ M := le_trans (Nat.le_mul_of_pos_right _ hB1) hkM
    have hkMB' : k ≤ M - B := le_trans (Nat.le_mul_of_pos_right _ hB1) hkMB
    congr 1
    omega

/-! ### Part 2: Exact mean & variance over uniform shifts `τ : (Fin m → Bool) → Fin 73` -/

private lemma sum_two_coords_zero {T : Type*} [Fintype T] [DecidableEq T]
    {t₁ t₂ : T} (hne : t₁ ≠ t₂) (φ₁ φ₂ : Fin 73 → ℝ) (hzero : ∑ r : Fin 73, φ₁ r = 0) :
    ∑ τ : T → Fin 73, φ₁ (τ t₁) * φ₂ (τ t₂) = 0 := by
  let e := Equiv.piSplitAt t₁ (fun _ : T => Fin 73)
  have hfn : ∀ τ : T → Fin 73, φ₁ (τ t₁) * φ₂ (τ t₂) =
      φ₁ (e τ).1 * φ₂ ((e τ).2 ⟨t₂, hne.symm⟩) := fun _ => rfl
  simp_rw [hfn]
  rw [Fintype.sum_equiv e _ (fun p => φ₁ p.1 * φ₂ (p.2 ⟨t₂, hne.symm⟩)) (fun _ => rfl),
      Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, hzero, zero_mul]

private lemma sum_ind_73 (a : ℕ) :
    (∑ r : Fin 73, if (a + 73 - r.val) % 73 ∈ ({1, 3, 5} : Finset ℕ) then (1 : ℝ) else 0) = 3 := by
  let e : Fin 73 ≃ Fin 73 :=
    { toFun := fun r => ⟨(a + 73 - r.val) % 73, Nat.mod_lt _ (by decide)⟩
      invFun := fun c => ⟨(a + 73 - c.val) % 73, Nat.mod_lt _ (by decide)⟩
      left_inv := fun r => by
        ext; dsimp only
        have hr : r.val < 73 := r.isLt
        omega
      right_inv := fun c => by
        ext; dsimp only
        have hc : c.val < 73 := c.isLt
        omega }
  rw [Fintype.sum_equiv e
    (fun r : Fin 73 => if (a + 73 - r.val) % 73 ∈ ({1, 3, 5} : Finset ℕ) then (1 : ℝ) else 0)
    (fun c : Fin 73 => if c.val ∈ ({1, 3, 5} : Finset ℕ) then (1 : ℝ) else 0)
    (fun _ => rfl)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter fun c : Fin 73 => c.val ∈ ({1, 3, 5} : Finset ℕ)).card = 3 := by
    decide
  rw [hcard]; norm_num

lemma variance_S_inter_C {B M m : ℕ} (hOdd : Odd B) (hmB : m * B ≤ M)
    (n : ℕ → ℕ) {C : Finset ℕ} (hCG : C ⊆ Finset.range (2 ^ M)) :
    let tag : ℕ → (Fin m → Bool) := fun x j => blockMaj B x j.val
    let Ω : Finset ((Fin m → Bool) → Fin 73) := Finset.univ
    let S : ((Fin m → Bool) → Fin 73) → Finset ℕ := fun τ =>
      (Finset.range (2 ^ M)).filter fun x =>
        (n x + 73 - (τ (tag x)).val) % 73 ∈ ({1, 3, 5} : Finset ℕ)
    ∑ τ ∈ Ω, (((S τ ∩ C).card : ℝ) - (3 / 73 : ℝ) * (C.card : ℝ)) ^ 2 ≤
      (2 : ℝ) ^ M * (2 : ℝ) ^ (M - m) * (Ω.card : ℝ) := by
  intro tag Ω S
  let ind : ℕ → Fin 73 → ℝ := fun x r =>
    (if (n x + 73 - r.val) % 73 ∈ ({1, 3, 5} : Finset ℕ) then (1 : ℝ) else 0) - (3 / 73 : ℝ)
  have hind_zero : ∀ x : ℕ, ∑ r : Fin 73, ind x r = 0 := by
    intro x
    dsimp only [ind]
    rw [Finset.sum_sub_distrib, sum_ind_73, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    norm_num
  have hind_abs : ∀ x : ℕ, ∀ r : Fin 73, |ind x r| ≤ 1 := by
    intro x r
    dsimp only [ind]
    split_ifs <;> norm_num
  have hdiff : ∀ τ : (Fin m → Bool) → Fin 73,
      ((S τ ∩ C).card : ℝ) - (3 / 73 : ℝ) * (C.card : ℝ) =
        ∑ x ∈ C, ind x (τ (tag x)) := by
    intro τ
    have hinter : S τ ∩ C = C.filter fun x =>
        (n x + 73 - (τ (tag x)).val) % 73 ∈ ({1, 3, 5} : Finset ℕ) := by
      ext x
      simp only [S, mem_inter, mem_filter]
      exact ⟨fun ⟨⟨_, h2⟩, hxC⟩ => ⟨hxC, h2⟩, fun ⟨hxC, h2⟩ => ⟨⟨hCG hxC, h2⟩, hxC⟩⟩
    rw [hinter]
    dsimp only [ind]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (C.card : ℝ),
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hdiff, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∀ x ∈ C,
      (∑ τ ∈ Ω, ∑ y ∈ C, ind x (τ (tag x)) * ind y (τ (tag y))) =
      ∑ y ∈ C, ∑ τ ∈ Ω, ind x (τ (tag x)) * ind y (τ (tag y)) := fun _ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hswap]
  have hpair : ∀ x ∈ C, ∀ y ∈ C,
      (∑ τ ∈ Ω, ind x (τ (tag x)) * ind y (τ (tag y))) ≤
        if tag x = tag y then (Ω.card : ℝ) else 0 := by
    intro x _ y _
    by_cases hxy : tag x = tag y
    · simp only [hxy, ↓reduceIte]
      calc
        ∑ τ ∈ Ω, ind x (τ (tag y)) * ind y (τ (tag y))
          ≤ ∑ _τ ∈ Ω, (1 : ℝ) := Finset.sum_le_sum fun τ _ => by
            calc
              ind x (τ (tag y)) * ind y (τ (tag y))
                ≤ |ind x (τ (tag y)) * ind y (τ (tag y))| := le_abs_self _
              _ = |ind x (τ (tag y))| * |ind y (τ (tag y))| := abs_mul _ _
              _ ≤ 1 * 1 := mul_le_mul (hind_abs x _) (hind_abs y _) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = (Ω.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    · simp only [hxy, ↓reduceIte]
      exact (sum_two_coords_zero hxy (ind x) (ind y) (hind_zero x)).le
  have hrow : ∀ x ∈ C,
      (∑ y ∈ C, ∑ τ ∈ Ω, ind x (τ (tag x)) * ind y (τ (tag y))) ≤
        (2 : ℝ) ^ (M - m) * (Ω.card : ℝ) := by
    intro x hx
    calc
      ∑ y ∈ C, ∑ τ ∈ Ω, ind x (τ (tag x)) * ind y (τ (tag y))
        ≤ ∑ y ∈ C, (if tag x = tag y then (Ω.card : ℝ) else 0) :=
          Finset.sum_le_sum fun y hy => hpair x hx y hy
      _ = ((C.filter (fun y => tag y = tag x)).card : ℝ) * (Ω.card : ℝ) := by
          have heq : (∑ y ∈ C, if tag x = tag y then (Ω.card : ℝ) else 0) =
              ∑ y ∈ C.filter (fun y => tag y = tag x), (Ω.card : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ => by
              by_cases h : tag x = tag y
              · simp [h]
              · simp [h, Ne.symm h]
          rw [heq, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (M - m) * (Ω.card : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have hsub : C.filter (fun y => tag y = tag x) ⊆
              (Finset.range (2 ^ M)).filter (fun y => tag y = tag x) :=
            Finset.filter_subset_filter _ hCG
          have hc := (Finset.card_le_card hsub).trans_eq (card_tag_fiber B hOdd m M hmB (tag x))
          exact_mod_cast hc
  calc
    ∑ x ∈ C, ∑ y ∈ C, ∑ τ ∈ Ω, ind x (τ (tag x)) * ind y (τ (tag y))
      ≤ ∑ _x ∈ C, ((2 : ℝ) ^ (M - m) * (Ω.card : ℝ)) := Finset.sum_le_sum hrow
    _ = (C.card : ℝ) * ((2 : ℝ) ^ (M - m) * (Ω.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ M * ((2 : ℝ) ^ (M - m) * (Ω.card : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hc := (Finset.card_le_card hCG).trans_eq (Finset.card_range (2 ^ M))
        exact_mod_cast hc
    _ = (2 : ℝ) ^ M * (2 : ℝ) ^ (M - m) * (Ω.card : ℝ) := by ring

lemma chebyshev_bad_card {B M m : ℕ} (hOdd : Odd B) (hmB : m * B ≤ M)
    (n : ℕ → ℕ) {C : Finset ℕ} (hCG : C ⊆ Finset.range (2 ^ M))
    {Pcard : ℝ} (hP : 0 < Pcard) {va ε : ℝ} (hε : 0 < ε)
    (hmean : |(3 / 73 : ℝ) * (C.card : ℝ) / Pcard - va| ≤ ε / 2)
    (hsmall : 4 * (2 : ℝ) ^ M * (2 : ℝ) ^ (M - m) < ε ^ 3 * Pcard ^ 2) :
    let tag : ℕ → (Fin m → Bool) := fun x j => blockMaj B x j.val
    let Ω : Finset ((Fin m → Bool) → Fin 73) := Finset.univ
    let S : ((Fin m → Bool) → Fin 73) → Finset ℕ := fun τ =>
      (Finset.range (2 ^ M)).filter fun x =>
        (n x + 73 - (τ (tag x)).val) % 73 ∈ ({1, 3, 5} : Finset ℕ)
    let bad := Ω.filter fun τ => ε ≤ |((S τ ∩ C).card : ℝ) / Pcard - va|
    (bad.card : ℝ) < ε * (Ω.card : ℝ) := by
  intro tag Ω S bad
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by
    have : 0 < Ω.card := Finset.univ_nonempty.card_pos
    exact_mod_cast this
  have hlb : ∀ τ ∈ bad, (ε / 2 * Pcard) ^ 2 ≤
      (((S τ ∩ C).card : ℝ) - (3 / 73 : ℝ) * (C.card : ℝ)) ^ 2 := by
    intro τ hτ
    have hge : ε ≤ |((S τ ∩ C).card : ℝ) / Pcard - va| := (Finset.mem_filter.mp hτ).2
    have htri : |((S τ ∩ C).card : ℝ) / Pcard - va| ≤
        |((S τ ∩ C).card : ℝ) / Pcard - (3 / 73 : ℝ) * (C.card : ℝ) / Pcard| +
        |(3 / 73 : ℝ) * (C.card : ℝ) / Pcard - va| := by
      have : ((S τ ∩ C).card : ℝ) / Pcard - va =
          (((S τ ∩ C).card : ℝ) / Pcard - (3 / 73 : ℝ) * (C.card : ℝ) / Pcard) +
          ((3 / 73 : ℝ) * (C.card : ℝ) / Pcard - va) := by ring
      rw [this]; exact abs_add_le _ _
    have h1 : ε / 2 ≤ |((S τ ∩ C).card : ℝ) / Pcard - (3 / 73 : ℝ) * (C.card : ℝ) / Pcard| := by
      linarith
    have h2 : |((S τ ∩ C).card : ℝ) / Pcard - (3 / 73 : ℝ) * (C.card : ℝ) / Pcard| =
        |((S τ ∩ C).card : ℝ) - (3 / 73 : ℝ) * (C.card : ℝ)| / Pcard := by
      rw [← sub_div, abs_div, abs_of_pos hP]
    rw [h2, le_div_iff₀ hP] at h1
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rwa [sq_abs] at hsq
  have hvar := variance_S_inter_C hOdd hmB n hCG
  have hmarkov : (bad.card : ℝ) * (ε / 2 * Pcard) ^ 2 ≤
      (2 : ℝ) ^ M * (2 : ℝ) ^ (M - m) * (Ω.card : ℝ) := by
    calc
      (bad.card : ℝ) * (ε / 2 * Pcard) ^ 2
        = ∑ _τ ∈ bad, (ε / 2 * Pcard) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ τ ∈ bad, (((S τ ∩ C).card : ℝ) - (3 / 73 : ℝ) * (C.card : ℝ)) ^ 2 :=
          Finset.sum_le_sum hlb
      _ ≤ ∑ τ ∈ Ω, (((S τ ∩ C).card : ℝ) - (3 / 73 : ℝ) * (C.card : ℝ)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ ≤ (2 : ℝ) ^ M * (2 : ℝ) ^ (M - m) * (Ω.card : ℝ) := hvar
  have hstrict : (bad.card : ℝ) * (ε ^ 2 * Pcard ^ 2) <
      (ε * (Ω.card : ℝ)) * (ε ^ 2 * Pcard ^ 2) := by
    have h1 : (bad.card : ℝ) * (ε ^ 2 * Pcard ^ 2) ≤
        (4 * (2 : ℝ) ^ M * (2 : ℝ) ^ (M - m)) * (Ω.card : ℝ) := by linarith
    have h2 : (4 * (2 : ℝ) ^ M * (2 : ℝ) ^ (M - m)) * (Ω.card : ℝ) <
        (ε ^ 3 * Pcard ^ 2) * (Ω.card : ℝ) := mul_lt_mul_of_pos_right hsmall hΩ_pos
    linarith [show (ε * (Ω.card : ℝ)) * (ε ^ 2 * Pcard ^ 2) = (ε ^ 3 * Pcard ^ 2) * (Ω.card : ℝ) by ring]
  exact lt_of_mul_lt_mul_right hstrict (by positivity)

end

end Conjectures.TriangleLogSaving.Lc1Aux
