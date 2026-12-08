import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationSquaresHalfPrimesV2.Sieve3

namespace PrimeSquareEnergy

open Real Finset BigOperators
open scoped Classical

private noncomputable def PrimesLE (Z : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor Z)).filter Nat.Prime

private noncomputable def QuadSet (Z : ℝ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let P := PrimesLE Z
  ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun q => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)

private noncomputable def OrdSet (Z : ℝ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (QuadSet Z).filter (fun q => q.2.1 < q.1.1 ∧ q.2.2 ≤ q.2.1 ∧ q.1.2 < q.2.2 ∧ 3 ≤ q.1.2)

private noncomputable def PairsSet (Z : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (Nat.floor (Real.sqrt Z))).biUnion fun b =>
    ((Finset.Ico 1 b).filter (fun a => Nat.Coprime a b)).image fun a => (a, b)

private noncomputable def BoxSet (Z : ℝ) (ab : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  let H := Nat.floor (Z / (ab.2 : ℝ))
  let D := Nat.floor ((H : ℝ) ^ (1 / 8 : ℝ))
  let SD := (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (P_ab ab.1 ab.2))
  (Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter (fun xy : ℕ × ℕ =>
    ∀ d ∈ SD, 2 ≤ d → ¬ ((d : ℤ) ∣ F_ab ab.1 ab.2 (xy.1 : ℤ) (xy.2 : ℤ)))

private noncomputable abbrev C_G_const : ℝ := 4 * Real.exp 8 * (96 : ℝ) ^ 4
private noncomputable abbrev C_avg_const : ℝ := 4 * Real.exp 660 * (2 * Real.exp 2080 + 3 * Real.exp 1040)
private noncomputable abbrev C_small_b_const : ℝ := (2 * Real.exp 40) ^ 6
private noncomputable abbrev C_sieve_const : ℝ :=
  16 * (C_G_const * (20 : ℝ) ^ 4 * ((C_avg_const + C_small_b_const) * (3 * Real.exp 22)) + 3 * (20 : ℝ) ^ 4)

private lemma diag_card_le {Z : ℝ} (hZ : 18 ≤ Z) :
    (((QuadSet Z).filter (fun q => q.1.1 = q.2.1 ∨ q.1.1 = q.2.2)).card : ℝ) ≤
      288 * Z ^ 2 / (Real.log Z) ^ 2 := by
  let P := PrimesLE Z
  let Quad := QuadSet Z
  let Diag := Quad.filter (fun q => q.1.1 = q.2.1 ∨ q.1.1 = q.2.2)
  change (Diag.card : ℝ) ≤ 288 * Z ^ 2 / (Real.log Z) ^ 2
  have hsub1 : Diag ⊆ (Quad.filter (fun q => q.1.1 = q.2.1)) ∪ (Quad.filter (fun q => q.1.1 = q.2.2)) := by
    intro q hq
    rcases (Finset.mem_filter.mp hq).2 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, h2⟩)
  have hc1 : (Quad.filter (fun q => q.1.1 = q.2.1)).card ≤ P.card * P.card := by
    have hinj : Set.InjOn (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1, q.1.2))
        ((Quad.filter (fun q => q.1.1 = q.2.1)) : Set _) := by
      intro q1 hq1 q2 hq2 heq
      have e1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).2
      have e2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).2
      have d1 := (Finset.mem_filter.mp hq1).2
      have d2 := (Finset.mem_filter.mp hq2).2
      have hf : q1.1.1 = q2.1.1 := congr_arg Prod.fst heq
      have hs : q1.1.2 = q2.1.2 := congr_arg Prod.snd heq
      have hsq1 : q1.2.2 ^ 2 = q1.1.2 ^ 2 := by nlinarith
      have hsq2 : q2.2.2 ^ 2 = q2.1.2 ^ 2 := by nlinarith
      have h22_1 : q1.2.2 = q1.1.2 := by nlinarith
      have h22_2 : q2.2.2 = q2.1.2 := by nlinarith
      exact Prod.ext (Prod.ext hf hs) (Prod.ext (by omega) (by omega))
    rw [← Finset.card_product, ← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card ?_
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
  have hc2 : (Quad.filter (fun q => q.1.1 = q.2.2)).card ≤ P.card * P.card := by
    have hinj : Set.InjOn (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1, q.1.2))
        ((Quad.filter (fun q => q.1.1 = q.2.2)) : Set _) := by
      intro q1 hq1 q2 hq2 heq
      have e1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).2
      have e2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).2
      have d1 := (Finset.mem_filter.mp hq1).2
      have d2 := (Finset.mem_filter.mp hq2).2
      have hf : q1.1.1 = q2.1.1 := congr_arg Prod.fst heq
      have hs : q1.1.2 = q2.1.2 := congr_arg Prod.snd heq
      have h21_1 : q1.2.1 = q1.1.2 := by nlinarith
      have h21_2 : q2.2.1 = q2.1.2 := by nlinarith
      exact Prod.ext (Prod.ext hf hs) (Prod.ext (by omega) (by omega))
    rw [← Finset.card_product, ← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card ?_
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
  have hD_nat : Diag.card ≤ 2 * (P.card * P.card) := by
    have := (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _); omega
  have hP_le := card_primes_le_of_grh Z hZ
  have hD_R : (Diag.card : ℝ) ≤ 2 * (P.card : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast hD_nat
  have hP2 : (P.card : ℝ) ^ 2 ≤ (12 * Z / Real.log Z) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hP_le 2
  have hrew : 2 * (12 * Z / Real.log Z) ^ 2 = (288 : ℝ) * Z ^ 2 / (Real.log Z) ^ 2 := by
    ring
  linarith

private lemma off_le_eight_ord (Z : ℝ) :
    ((QuadSet Z).filter (fun q => q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2)).card ≤
      8 * (OrdSet Z).card := by
  let P := PrimesLE Z
  let Quad := QuadSet Z
  let Off := Quad.filter (fun q => q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2)
  let Ord := OrdSet Z
  change Off.card ≤ 8 * Ord.card
  -- Map Off into Fin 8 × Ord (via 3 booleans: swap pairs, swap 1st pair, swap 2nd pair)
  let orient : ((ℕ × ℕ) × (ℕ × ℕ)) → (Bool × Bool × Bool) × ((ℕ × ℕ) × (ℕ × ℕ)) := fun q =>
    let sw1 := decide (q.1.1 < q.1.2)
    let a1 := if sw1 then q.1.2 else q.1.1
    let a2 := if sw1 then q.1.1 else q.1.2
    let sw2 := decide (q.2.1 < q.2.2)
    let b1 := if sw2 then q.2.2 else q.2.1
    let b2 := if sw2 then q.2.1 else q.2.2
    let sw0 := decide (a1 < b1)
    if sw0 then ((true, sw1, sw2), ((b1, b2), (a1, a2)))
    else ((false, sw1, sw2), ((a1, a2), (b1, b2)))
  have hor_mem : ∀ q ∈ Off, orient q ∈ (Finset.univ : Finset (Bool × Bool × Bool)) ×ˢ Ord := by
    intro q hq
    have hqQ := (Finset.mem_filter.mp hq).1
    have hq_ne := (Finset.mem_filter.mp hq).2
    have hqP := Finset.mem_product.mp (Finset.mem_filter.mp hqQ).1
    have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp hqP.1).1).2
    have hp2 := (Finset.mem_filter.mp (Finset.mem_product.mp hqP.1).2).2
    have hp3 := (Finset.mem_filter.mp (Finset.mem_product.mp hqP.2).1).2
    have hp4 := (Finset.mem_filter.mp (Finset.mem_product.mp hqP.2).2).2
    have heq := (Finset.mem_filter.mp hqQ).2
    -- None of p1, p2, p3, p4 can be 2!
    have hne2 : q.1.1 ≠ 2 ∧ q.1.2 ≠ 2 ∧ q.2.1 ≠ 2 ∧ q.2.2 ≠ 2 := by
      have hsq_mod2 : ∀ p : ℕ, (p ^ 2) % 2 = p % 2 := fun p => by
        rw [sq, Nat.mul_mod]
        have hlt := Nat.mod_lt p (by norm_num : 0 < 2)
        interval_cases (p % 2) <;> norm_num
      have hsum_mod2 : (q.1.1 % 2 + q.1.2 % 2) % 2 = (q.2.1 % 2 + q.2.2 % 2) % 2 := by
        have h := congr_arg (· % 2) heq
        have h1 := hsq_mod2 q.1.1; have h2 := hsq_mod2 q.1.2
        have h3 := hsq_mod2 q.2.1; have h4 := hsq_mod2 q.2.2
        omega
      have hne_other : q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 := by
        constructor <;> intro h
        · have hsq : q.1.1 ^ 2 = q.2.2 ^ 2 := by rw [h] at heq; omega
          exact hq_ne.2 (Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq)
        · have hsq : q.1.1 ^ 2 = q.2.1 ^ 2 := by rw [h] at heq; omega
          exact hq_ne.1 (Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq)
      have hnot_two : ∀ p1 p2 p3 p4 : ℕ, Nat.Prime p1 → Nat.Prime p2 → Nat.Prime p3 → Nat.Prime p4 →
          p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 → p1 ≠ p3 → p1 ≠ p4 → p1 ≠ 2 := by
        intro p1 p2 p3 p4 _ hp2 hp3 hp4 hsq hn3 hn4 hp12
        have h3o : p3 % 2 = 1 := hp3.eq_two_or_odd.resolve_left (by omega)
        have h4o : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
        have hmod : (p1 ^ 2 + p2 ^ 2) % 2 = (p3 ^ 2 + p4 ^ 2) % 2 := congr_arg (· % 2) hsq
        have hs1 := hsq_mod2 p1; have hs2 := hsq_mod2 p2; have hs3 := hsq_mod2 p3; have hs4 := hsq_mod2 p4
        have hp2_even : p2 % 2 = 0 := by omega
        have hp22 : p2 = 2 := hp2.eq_two_or_odd.resolve_right (by omega)
        have hp3_ge3 : 3 ≤ p3 := by have := hp3.two_le; omega
        have hp4_ge3 : 3 ≤ p4 := by have := hp4.two_le; omega
        have : 9 ≤ p3 ^ 2 := by nlinarith
        have : 9 ≤ p4 ^ 2 := by nlinarith
        rw [hp12, hp22] at hsq; omega
      exact ⟨hnot_two q.1.1 q.1.2 q.2.1 q.2.2 hp1 hp2 hp3 hp4 heq hq_ne.1 hq_ne.2,
        hnot_two q.1.2 q.1.1 q.2.1 q.2.2 hp2 hp1 hp3 hp4 (by omega) hne_other.1 hne_other.2,
        hnot_two q.2.1 q.2.2 q.1.1 q.1.2 hp3 hp4 hp1 hp2 heq.symm hq_ne.1.symm hne_other.1.symm,
        hnot_two q.2.2 q.2.1 q.1.1 q.1.2 hp4 hp3 hp1 hp2 (by omega) hq_ne.2.symm hne_other.2.symm⟩
    have hge3 : 3 ≤ q.1.1 ∧ 3 ≤ q.1.2 ∧ 3 ≤ q.2.1 ∧ 3 ≤ q.2.2 := by
      have := hp1.two_le; have := hp2.two_le; have := hp3.two_le; have := hp4.two_le; omega
    have hmax_ne : max q.1.1 q.1.2 ≠ max q.2.1 q.2.2 := by
      intro hm
      rcases max_choice q.1.1 q.1.2 with h1 | h1 <;> rcases max_choice q.2.1 q.2.2 with h2 | h2
      · exact hq_ne.1 (by omega)
      · exact hq_ne.2 (by omega)
      · have hsq : q.1.1 ^ 2 = q.2.2 ^ 2 := by rw [h1, h2] at hm; rw [hm] at heq; omega
        exact hq_ne.2 (Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq)
      · have hsq : q.1.1 ^ 2 = q.2.1 ^ 2 := by rw [h1, h2] at hm; rw [hm] at heq; omega
        exact hq_ne.1 (Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq)
    have hord_pair : ∀ x1 x2 y1 y2 : ℕ,
        x1 ^ 2 + x2 ^ 2 = y1 ^ 2 + y2 ^ 2 → x2 ≤ x1 → y2 ≤ y1 → y1 < x1 → x2 < y2 := by
      intro x1 x2 y1 y2 hs _ _ hlt
      have h1 : y1 ^ 2 < x1 ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
      have h2 : x2 ^ 2 < y2 ^ 2 := by omega
      by_contra hge
      have : y2 ^ 2 ≤ x2 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp [orient]
    set sw1 := decide (q.1.1 < q.1.2)
    set a1 := if sw1 then q.1.2 else q.1.1
    set a2 := if sw1 then q.1.1 else q.1.2
    set sw2 := decide (q.2.1 < q.2.2)
    set b1 := if sw2 then q.2.2 else q.2.1
    set b2 := if sw2 then q.2.1 else q.2.2
    have ha_ord : a2 ≤ a1 := by dsimp [a1, a2, sw1]; split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
    have hb_ord : b2 ≤ b1 := by dsimp [b1, b2, sw2]; split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
    have ha_max : a1 = max q.1.1 q.1.2 := by dsimp [a1, sw1]; split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
    have hb_max : b1 = max q.2.1 q.2.2 := by dsimp [b1, sw2]; split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
    have hab_eq : a1 ^ 2 + a2 ^ 2 = b1 ^ 2 + b2 ^ 2 := by
      dsimp [a1, a2, b1, b2, sw1, sw2]; split_ifs <;> omega
    have ha_mem : a1 ∈ P ∧ a2 ∈ P := by
      dsimp [a1, a2, sw1]; split_ifs
      · exact ⟨(Finset.mem_product.mp hqP.1).2, (Finset.mem_product.mp hqP.1).1⟩
      · exact ⟨(Finset.mem_product.mp hqP.1).1, (Finset.mem_product.mp hqP.1).2⟩
    have hb_mem : b1 ∈ P ∧ b2 ∈ P := by
      dsimp [b1, b2, sw2]; split_ifs
      · exact ⟨(Finset.mem_product.mp hqP.2).2, (Finset.mem_product.mp hqP.2).1⟩
      · exact ⟨(Finset.mem_product.mp hqP.2).1, (Finset.mem_product.mp hqP.2).2⟩
    have ha2_ge3 : 3 ≤ a2 := by dsimp [a2, sw1]; split_ifs <;> omega
    have hb2_ge3 : 3 ≤ b2 := by dsimp [b2, sw2]; split_ifs <;> omega
    split_ifs with h0
    · simp only [decide_eq_true_eq] at h0
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr hb_mem, Finset.mem_product.mpr ha_mem⟩, hab_eq.symm⟩,
        h0, ha_ord, hord_pair b1 b2 a1 a2 hab_eq.symm hb_ord ha_ord h0, hb2_ge3⟩
    · simp only [decide_eq_true_eq, not_lt] at h0
      have hgt : b1 < a1 := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ha_mem, Finset.mem_product.mpr hb_mem⟩, hab_eq⟩,
        hgt, hb_ord, hord_pair a1 a2 b1 b2 hab_eq ha_ord hb_ord hgt, ha2_ge3⟩
  have hor_inj : Set.InjOn orient (Off : Set _) := by
    intro q1 _ q2 _ heq
    have hsw : ∀ (s1 s2 : Bool) (x1 x2 y1 y2 : ℕ), s1 = s2 →
        (if s1 then x2 else x1) = (if s2 then y2 else y1) →
        (if s1 then x1 else x2) = (if s2 then y1 else y2) → x1 = y1 ∧ x2 = y2 := by
      intro s1 s2 x1 x2 y1 y2 hs ha hb
      subst hs; cases s1 <;> simp_all
    dsimp only [orient] at heq
    cases h01 : decide ((if decide (q1.1.1 < q1.1.2) then q1.1.2 else q1.1.1) <
        (if decide (q1.2.1 < q1.2.2) then q1.2.2 else q1.2.1)) <;>
    cases h02 : decide ((if decide (q2.1.1 < q2.1.2) then q2.1.2 else q2.1.1) <
        (if decide (q2.2.1 < q2.2.2) then q2.2.2 else q2.2.1))
    all_goals simp only [h01, h02, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
    · rcases heq with ⟨⟨_, hs1, hs2⟩, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
      have hA := hsw _ _ _ _ _ _ hs1 ha1 ha2
      have hB := hsw _ _ _ _ _ _ hs2 hb1 hb2
      exact Prod.ext (Prod.ext hA.1 hA.2) (Prod.ext hB.1 hB.2)
    · exact absurd heq.1.1 (by decide)
    · exact absurd heq.1.1 (by decide)
    · rcases heq with ⟨⟨_, hs1, hs2⟩, ⟨hb1, hb2⟩, ⟨ha1, ha2⟩⟩
      have hA := hsw _ _ _ _ _ _ hs1 ha1 ha2
      have hB := hsw _ _ _ _ _ _ hs2 hb1 hb2
      exact Prod.ext (Prod.ext hA.1 hA.2) (Prod.ext hB.1 hB.2)
  have hcard_le : Off.card ≤ ((Finset.univ : Finset (Bool × Bool × Bool)) ×ˢ Ord).card := by
    rw [← Finset.card_image_of_injOn hor_inj]
    refine Finset.card_le_card ?_
    intro x hx; rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩; exact hor_mem q hq
  rw [Finset.card_product] at hcard_le
  simpa using hcard_le
-- Split Ord into small p2 (p2 ≤ Z^(1/8)) and large p2 (p2 > Z^(1/8))

private lemma ord_small_le {Z : ℝ} (hZbig : Real.exp 420 ≤ Z) :
    8 * (((OrdSet Z).filter (fun q => (q.1.2 : ℝ) ≤ Z ^ (1 / 8 : ℝ))).card : ℝ) ≤
      (8 * (3 : ℝ) ^ 16) * Z ^ 2 / (Real.log Z) ^ 2 := by
  have hZpos : 0 < Z := lt_of_lt_of_le (Real.exp_pos 420) hZbig
  have hlogZ_pos : 0 < Real.log Z := by
    have : (420 : ℝ) ≤ Real.log Z := by
      calc (420 : ℝ) = Real.log (Real.exp 420) := (Real.log_exp 420).symm
      _ ≤ Real.log Z := Real.log_le_log (Real.exp_pos 420) hZbig
    linarith
  let Ord := OrdSet Z
  let OrdSmall := Ord.filter (fun q => (q.1.2 : ℝ) ≤ Z ^ (1 / 8 : ℝ))
  change 8 * (OrdSmall.card : ℝ) ≤ (8 * (3 : ℝ) ^ 16) * Z ^ 2 / (Real.log Z) ^ 2
  -- Map q ∈ OrdSmall to (p2, p4, p1 - p3) where p2 ≤ Z^(1/8), p4 ≤ Z, (p1 - p3) ∈ (p4^2 - p2^2).divisors
  let Tsm := (Finset.Icc 1 (Nat.floor (Z ^ (1 / 8 : ℝ)))).biUnion fun p2 =>
    (Finset.Icc 1 (Nat.floor Z)).biUnion fun p4 =>
      if p2 < p4 then (p4 ^ 2 - p2 ^ 2).divisors.image fun d => (p2, p4, d) else ∅
  let mapSm : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ × ℕ × ℕ := fun q => (q.1.2, q.2.2, q.1.1 - q.2.1)
  have hmap_mem : ∀ q ∈ OrdSmall, mapSm q ∈ Tsm := by
    intro q hq
    have hqOrd := (Finset.mem_filter.mp hq).1
    have hp2_le := (Finset.mem_filter.mp hq).2
    have hqQ := (Finset.mem_filter.mp hqOrd).1
    have hord := (Finset.mem_filter.mp hqOrd).2
    have hqP := Finset.mem_product.mp (Finset.mem_filter.mp hqQ).1
    have hp2_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hqP.1).2).1
    have hp4_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hqP.2).2).1
    have heq := (Finset.mem_filter.mp hqQ).2
    have hdvd : (q.1.1 - q.2.1) ∣ (q.2.2 ^ 2 - q.1.2 ^ 2) := by
      refine ⟨q.1.1 + q.2.1, ?_⟩
      have h1 : (q.1.1 - q.2.1) * (q.1.1 + q.2.1) = q.1.1 ^ 2 - q.2.1 ^ 2 := by
        zify [hord.1.le, Nat.pow_le_pow_left hord.1.le 2]; ring
      have h2 : q.1.1 ^ 2 - q.2.1 ^ 2 = q.2.2 ^ 2 - q.1.2 ^ 2 := by omega
      omega
    have hpos : q.2.2 ^ 2 - q.1.2 ^ 2 ≠ 0 := by
      have hlt : q.1.2 ^ 2 < q.2.2 ^ 2 := Nat.pow_lt_pow_left hord.2.2.1 (by norm_num)
      omega
    dsimp [Tsm, mapSm]
    refine Finset.mem_biUnion.mpr ⟨q.1.2, Finset.mem_Icc.mpr ⟨hp2_mem.1, Nat.le_floor hp2_le⟩,
      Finset.mem_biUnion.mpr ⟨q.2.2, Finset.mem_Icc.mpr ⟨hp4_mem.1, hp4_mem.2⟩, ?_⟩⟩
    simp only [hord.2.2.1, ↓reduceIte]
    exact Finset.mem_image.mpr ⟨q.1.1 - q.2.1, Nat.mem_divisors.mpr ⟨hdvd, hpos⟩, rfl⟩
  have hmap_inj : Set.InjOn mapSm (OrdSmall : Set _) := by
    intro q1 hq1 q2 hq2 heq
    have ho1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).2
    have ho2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).2
    have he1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).1).2
    have he2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).1).2
    dsimp [mapSm] at heq
    have hp2 : q1.1.2 = q2.1.2 := congr_arg Prod.fst heq
    have hp4 : q1.2.2 = q2.2.2 := congr_arg (fun t => t.2.1) heq
    have hd : q1.1.1 - q1.2.1 = q2.1.1 - q2.2.1 := congr_arg (fun t => t.2.2) heq
    have hmul1 : (q1.1.1 - q1.2.1) * (q1.1.1 + q1.2.1) = q1.2.2 ^ 2 - q1.1.2 ^ 2 := by
      have : (q1.1.1 - q1.2.1) * (q1.1.1 + q1.2.1) = q1.1.1 ^ 2 - q1.2.1 ^ 2 := by
        zify [ho1.1.le, Nat.pow_le_pow_left ho1.1.le 2]; ring
      omega
    have hmul2 : (q2.1.1 - q2.2.1) * (q2.1.1 + q2.2.1) = q2.2.2 ^ 2 - q2.1.2 ^ 2 := by
      have : (q2.1.1 - q2.2.1) * (q2.1.1 + q2.2.1) = q2.1.1 ^ 2 - q2.2.1 ^ 2 := by
        zify [ho2.1.le, Nat.pow_le_pow_left ho2.1.le 2]; ring
      omega
    have hsum_eq : q1.1.1 + q1.2.1 = q2.1.1 + q2.2.1 := by
      have hpos : 0 < q1.1.1 - q1.2.1 := by omega
      exact Nat.eq_of_mul_eq_mul_left hpos (by rw [hmul1, hd, hmul2, hp2, hp4])
    exact Prod.ext (Prod.ext (by omega) hp2) (Prod.ext (by omega) hp4)
  have hcard_Tsm : (OrdSmall.card : ℝ) ≤ (3 : ℝ) ^ 16 * Z ^ (13 / 8 : ℝ) := by
    have h1 : OrdSmall.card ≤ Tsm.card := by
      rw [← Finset.card_image_of_injOn hmap_inj]
      exact Finset.card_le_card fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩; exact hmap_mem q hq
    have h2 : (Tsm.card : ℝ) ≤
        ∑ p2 ∈ Finset.Icc 1 (Nat.floor (Z ^ (1 / 8 : ℝ))),
          ∑ p4 ∈ Finset.Icc 1 (Nat.floor Z), (3 : ℝ) ^ 16 * Z ^ (1 / 2 : ℝ) := by
      dsimp [Tsm]
      have hnat : Tsm.card ≤ ∑ p2 ∈ Finset.Icc 1 (Nat.floor (Z ^ (1 / 8 : ℝ))),
          ∑ p4 ∈ Finset.Icc 1 (Nat.floor Z),
            if p2 < p4 then (p4 ^ 2 - p2 ^ 2).divisors.card else 0 := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p2 _ => ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p4 _ => ?_)
        split_ifs
        · exact Finset.card_image_le
        · simp
      refine (Nat.cast_le.mpr hnat).trans ?_
      push_cast
      refine Finset.sum_le_sum fun p2 _ => Finset.sum_le_sum fun p4 hp4 => ?_
      split_ifs with hlt
      · have hpos : 1 ≤ p4 ^ 2 - p2 ^ 2 := by
          have : p2 ^ 2 < p4 ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
          omega
        have hd_le := card_divisors_le_rpow_quarter (p4 ^ 2 - p2 ^ 2) hpos
        have hleZ2 : ((p4 ^ 2 - p2 ^ 2 : ℕ) : ℝ) ≤ Z ^ 2 := by
          have h1 : p4 ^ 2 - p2 ^ 2 ≤ p4 ^ 2 := Nat.sub_le _ _
          have h2 : (p4 : ℝ) ≤ Z := (Nat.cast_le.mpr (Finset.mem_Icc.mp hp4).2).trans (Nat.floor_le hZpos.le)
          calc ((p4 ^ 2 - p2 ^ 2 : ℕ) : ℝ) ≤ ((p4 ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
          _ = (p4 : ℝ) ^ 2 := by push_cast; rfl
          _ ≤ Z ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
        have hrpow : ((p4 ^ 2 - p2 ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ Z ^ (1 / 2 : ℝ) := by
          calc _ ≤ (Z ^ 2) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hleZ2 (by norm_num)
          _ = Z ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hZpos.le]; norm_num
        exact hd_le.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
      · positivity
    have h3 : (∑ _p2 ∈ Finset.Icc 1 (Nat.floor (Z ^ (1 / 8 : ℝ))),
          ∑ _p4 ∈ Finset.Icc 1 (Nat.floor Z), (3 : ℝ) ^ 16 * Z ^ (1 / 2 : ℝ)) ≤
        (3 : ℝ) ^ 16 * Z ^ (13 / 8 : ℝ) := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hf1 : (Nat.floor (Z ^ (1 / 8 : ℝ)) : ℝ) ≤ Z ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
      have hf2 : (Nat.floor Z : ℝ) ≤ Z := Nat.floor_le hZpos.le
      have hmul : (Nat.floor (Z ^ (1 / 8 : ℝ)) : ℝ) * ((Nat.floor Z : ℝ) * ((3 : ℝ) ^ 16 * Z ^ (1 / 2 : ℝ))) ≤
          Z ^ (1 / 8 : ℝ) * (Z * ((3 : ℝ) ^ 16 * Z ^ (1 / 2 : ℝ))) := by
        gcongr
      have hpow : Z ^ (1 / 8 : ℝ) * (Z * ((3 : ℝ) ^ 16 * Z ^ (1 / 2 : ℝ))) = (3 : ℝ) ^ 16 * Z ^ (13 / 8 : ℝ) := by
        have hA : Z ^ (1 / 8 : ℝ) * Z = Z ^ (9 / 8 : ℝ) := by
          nth_rw 2 [← Real.rpow_one Z]
          rw [← Real.rpow_add hZpos]; norm_num
        have hz1 : Z ^ (1 / 8 : ℝ) * Z * Z ^ (1 / 2 : ℝ) = Z ^ (13 / 8 : ℝ) := by
          rw [hA, ← Real.rpow_add hZpos]; norm_num
        linarith
      linarith
    exact (Nat.cast_le.mpr h1).trans (h2.trans h3)
  -- Compare Z^(13/8) with Z^2 / (log Z)^2 for Z ≥ exp 420
  have hlog_kill : Z ^ (13 / 8 : ℝ) ≤ Z ^ 2 / (Real.log Z) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hlogZ_pos)]
    have hlog_le : Real.log Z ≤ 8 * Z ^ (1 / 8 : ℝ) := by
      have := Real.log_le_rpow_div hZpos.le (show (0 : ℝ) < 1 / 8 by norm_num); linarith
    have hlog2 : (Real.log Z) ^ 2 ≤ 64 * Z ^ (1 / 4 : ℝ) := by
      have h := pow_le_pow_left₀ hlogZ_pos.le hlog_le 2
      rw [mul_pow, ← Real.rpow_natCast (Z ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hZpos.le] at h
      norm_num at h; exact h
    have h64_le : (64 : ℝ) ≤ Z ^ (1 / 8 : ℝ) := by
      have h := Real.rpow_le_rpow (Real.exp_pos 420).le hZbig (show (0 : ℝ) ≤ 1 / 8 by norm_num)
      rw [← Real.exp_mul] at h; norm_num at h
      have h52 : (64 : ℝ) ≤ Real.exp (105 / 2 : ℝ) := by
        have := Real.add_one_le_exp (105 / 2 : ℝ)
        have h1 : (2.7 : ℝ) ^ 6 ≤ Real.exp 6 := by
          calc (2.7 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 6
          _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
        have h2 : Real.exp 6 ≤ Real.exp (105 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
        linarith [show (64 : ℝ) ≤ (2.7 : ℝ) ^ 6 by norm_num]
      linarith
    have hcomb : Z ^ (13 / 8 : ℝ) * (Real.log Z) ^ 2 ≤ Z ^ (13 / 8 : ℝ) * (Z ^ (1 / 8 : ℝ) * Z ^ (1 / 4 : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact hlog2.trans (mul_le_mul_of_nonneg_right h64_le (by positivity))
    have hrhs : Z ^ (13 / 8 : ℝ) * (Z ^ (1 / 8 : ℝ) * Z ^ (1 / 4 : ℝ)) = Z ^ 2 := by
      rw [← mul_assoc, ← Real.rpow_add hZpos, ← Real.rpow_add hZpos]
      norm_num
    linarith
  
  have hmul := mul_le_mul_of_nonneg_left hlog_kill (show (0 : ℝ) ≤ 8 * (3 : ℝ) ^ 16 by positivity)
  have h1 : 8 * (OrdSmall.card : ℝ) ≤ 8 * (3 : ℝ) ^ 16 * Z ^ (13 / 8 : ℝ) := by linarith
  have h2 : 8 * (3 : ℝ) ^ 16 * (Z ^ 2 / (Real.log Z) ^ 2) = 8 * (3 : ℝ) ^ 16 * Z ^ 2 / (Real.log Z) ^ 2 := by ring
  linarith
-- Bound 3: OrdLarge via (u, v, g, w) parameterization + Case A / Case B + 1-variable Selberg sieve

private lemma box_card_bound {Z : ℝ} (hZbig : Real.exp 420 ≤ Z) :
    ∀ ab ∈ PairsSet Z,
      ((BoxSet Z ab).card : ℝ) ≤
        (C_G_const * (20 : ℝ) ^ 4 * fSing (P_ab ab.1 ab.2) + 3 * (20 : ℝ) ^ 4) *
          (Z / (ab.2 : ℝ)) ^ 2 / (Real.log Z) ^ 4 := by
  have hZpos : 0 < Z := lt_of_lt_of_le (Real.exp_pos 420) hZbig
  have hlogZ_ge : 420 ≤ Real.log Z := by
    calc (420 : ℝ) = Real.log (Real.exp 420) := (Real.log_exp 420).symm
    _ ≤ Real.log Z := Real.log_le_log (Real.exp_pos 420) hZbig
  have hlogZ_pos : 0 < Real.log Z := by linarith
  intro ab hab
  dsimp [PairsSet] at hab
  rcases Finset.mem_biUnion.mp hab with ⟨b, hb, hab_img⟩
  rcases Finset.mem_image.mp hab_img with ⟨a, ha, heq_ab⟩
  have hb1 := (Finset.mem_Icc.mp hb).1
  have hbB := (Finset.mem_Icc.mp hb).2
  have ha1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1
  have hab_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2
  cases heq_ab
  dsimp [BoxSet]
  set H := Nat.floor (Z / (b : ℝ))
  set D := Nat.floor ((H : ℝ) ^ (1 / 8 : ℝ))
  have hb_le_sqrt : (b : ℝ) ≤ Real.sqrt Z :=
    (Nat.cast_le.mpr hbB).trans (Nat.floor_le (Real.sqrt_nonneg Z))
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hZb_ge : Real.sqrt Z ≤ Z / (b : ℝ) := by
    rw [le_div_iff₀ hb_pos]
    have hsq : Real.sqrt Z * Real.sqrt Z = Z := Real.mul_self_sqrt hZpos.le
    nlinarith [Real.sqrt_nonneg Z]
  have hsqrt_ge : Real.exp 210 ≤ Real.sqrt Z := by
    have h := Real.sqrt_le_sqrt hZbig
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul] at h
    norm_num at h; exact h
  have hH_ge : Real.exp 209 ≤ (H : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Z / (b : ℝ))
    have hdiff : Real.exp 209 + 1 ≤ Real.exp 210 := by
      have h1 : Real.exp 209 * Real.exp 1 = Real.exp 210 := by rw [← Real.exp_add]; norm_num
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h3 : (1 : ℝ) ≤ Real.exp 209 := Real.one_le_exp (by norm_num)
      nlinarith
    linarith
  have hH_ge_half : (1 / 2 : ℝ) * Real.sqrt Z ≤ (H : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Z / (b : ℝ))
    have h2 : (2 : ℝ) ≤ Real.sqrt Z := by
      have : (2 : ℝ) ≤ Real.exp 210 := by linarith [Real.add_one_le_exp (210 : ℝ)]
      linarith
    linarith
  have hD_ge24 : Real.exp 24 ≤ (D : ℝ) := by
    have h1 : Real.exp 26 ≤ (H : ℝ) ^ (1 / 8 : ℝ) := by
      have h := Real.rpow_le_rpow (Real.exp_pos 209).le hH_ge (show (0 : ℝ) ≤ 1 / 8 by norm_num)
      rw [← Real.exp_mul] at h
      have h26 : Real.exp 26 ≤ Real.exp (209 * (1 / 8 : ℝ)) := Real.exp_le_exp.mpr (by norm_num)
      exact h26.trans h
    have hlt := Nat.lt_floor_add_one ((H : ℝ) ^ (1 / 8 : ℝ))
    have hdiff : Real.exp 24 + 1 ≤ Real.exp 26 := by
      have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have hmul : Real.exp 24 * Real.exp 2 = Real.exp 26 := by rw [← Real.exp_add]; norm_num
      have h1 : (1 : ℝ) ≤ Real.exp 24 := Real.one_le_exp (by norm_num)
      nlinarith
    linarith
  have hD1 : 1 ≤ D := by
    have : (1 : ℝ) ≤ (D : ℝ) := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 24)).trans hD_ge24
    exact_mod_cast this
  have hlogD_ge : Real.log Z / 20 ≤ Real.log (D : ℝ) := by
    have hD_ge_half : (1 / 2 : ℝ) * (H : ℝ) ^ (1 / 8 : ℝ) ≤ (D : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((H : ℝ) ^ (1 / 8 : ℝ))
      have h2 : (2 : ℝ) ≤ (H : ℝ) ^ (1 / 8 : ℝ) := by
        have h := Real.rpow_le_rpow (Real.exp_pos 209).le hH_ge (show (0 : ℝ) ≤ 1 / 8 by norm_num)
        rw [← Real.exp_mul] at h
        have : (2 : ℝ) ≤ Real.exp (209 * (1 / 8 : ℝ)) := by linarith [Real.add_one_le_exp (209 * (1 / 8 : ℝ))]
        linarith
      linarith
    have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith [Real.exp_pos 209]
    have hD_pow : Z ^ (1 / 20 : ℝ) ≤ (D : ℝ) := by
      have hH_lb : Z ^ (9 / 20 : ℝ) ≤ (H : ℝ) := by
        have hhalf : (1 / 2 : ℝ) * Z ^ (1 / 2 : ℝ) ≤ (H : ℝ) := by
          rwa [← Real.sqrt_eq_rpow]
        have hZ120 : (2 : ℝ) ≤ Z ^ (1 / 20 : ℝ) := by
          have h := Real.rpow_le_rpow (Real.exp_pos 420).le hZbig (show (0 : ℝ) ≤ 1 / 20 by norm_num)
          rw [← Real.exp_mul] at h; norm_num at h
          linarith [Real.add_one_le_exp (21 : ℝ)]
        have hsplit : Z ^ (1 / 2 : ℝ) = Z ^ (1 / 20 : ℝ) * Z ^ (9 / 20 : ℝ) := by
          rw [← Real.rpow_add hZpos]; norm_num
        rw [hsplit] at hhalf
        nlinarith [Real.rpow_pos_of_pos hZpos (9 / 20 : ℝ)]
      have hH18 : Z ^ (9 / 160 : ℝ) ≤ (H : ℝ) ^ (1 / 8 : ℝ) := by
        calc Z ^ (9 / 160 : ℝ) = (Z ^ (9 / 20 : ℝ)) ^ (1 / 8 : ℝ) := by
              rw [← Real.rpow_mul hZpos.le]; norm_num
        _ ≤ (H : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hH_lb (by norm_num)
      have hZ1160 : (2 : ℝ) ≤ Z ^ (1 / 160 : ℝ) := by
        have h := Real.rpow_le_rpow (Real.exp_pos 420).le hZbig (show (0 : ℝ) ≤ 1 / 160 by norm_num)
        rw [← Real.exp_mul] at h
        have : (2 : ℝ) ≤ Real.exp (420 * (1 / 160 : ℝ)) := by linarith [Real.add_one_le_exp (420 * (1 / 160 : ℝ))]
        linarith
      have hsplit2 : Z ^ (9 / 160 : ℝ) = Z ^ (1 / 160 : ℝ) * Z ^ (1 / 20 : ℝ) := by
        rw [← Real.rpow_add hZpos]; norm_num
      nlinarith [Real.rpow_pos_of_pos hZpos (1 / 20 : ℝ)]
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hZpos (1 / 20 : ℝ)) hD_pow
    rw [Real.log_rpow hZpos] at hlog
    linarith
  have hsieve := selberg_sieve_upper_bound (H := H) (D := D) ha1 hab_lt hD1
  have h6P : 6 ∣ P_ab a b := ⟨a * b * (b ^ 4 - a ^ 4), by dsimp [P_ab]; ring⟩
  have hPpos : 0 < P_ab a b := by
    dsimp [P_ab]
    have h4 : 0 < b ^ 4 - a ^ 4 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hab_lt (by norm_num))
    positivity
  have hinvG := inv_G_upper_bound hPpos h6P hD_ge24
  have hH_le : (H : ℝ) ≤ Z / (b : ℝ) := Nat.floor_le (by positivity)
  have hinv_logD4 : 1 / (Real.log (D : ℝ)) ^ 4 ≤ (20 : ℝ) ^ 4 / (Real.log Z) ^ 4 := by
    have hpow4 : (Real.log Z / 20) ^ 4 ≤ (Real.log (D : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hlogD_ge 4
    rw [div_pow] at hpow4
    rw [div_le_div_iff₀ (pow_pos (by linarith) 4) (pow_pos hlogZ_pos 4)]
    have hmul := mul_le_mul_of_nonneg_right hpow4 (show (0 : ℝ) ≤ (20 : ℝ) ^ 4 by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    linarith
  have hmain_le : (H : ℝ) ^ 2 / (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (P_ab a b)), hFun d) ≤
      (C_G_const * (20 : ℝ) ^ 4 * fSing (P_ab a b)) * (Z / (b : ℝ)) ^ 2 / (Real.log Z) ^ 4 := by
    have hH2 : (H : ℝ) ^ 2 ≤ (Z / (b : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hH_le 2
    have hfnn : 0 ≤ fSing (P_ab a b) := Finset.prod_nonneg fun _ _ => by positivity
    have h1 : (H : ℝ) ^ 2 / (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (P_ab a b)), hFun d) =
        (H : ℝ) ^ 2 * (1 / (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (P_ab a b)), hFun d)) := by ring
    rw [h1]
    have hG_nn : 0 ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (P_ab a b)), hFun d :=
      Finset.sum_nonneg fun d hd => (hFun_pos_of_coprime_six ((Finset.mem_filter.mp hd).2.2.coprime_dvd_right h6P)).le
    calc
      _ ≤ (Z / (b : ℝ)) ^ 2 * (C_G_const * fSing (P_ab a b) / (Real.log (D : ℝ)) ^ 4) :=
            mul_le_mul hH2 hinvG (one_div_nonneg.mpr hG_nn) (by positivity)
      _ = C_G_const * fSing (P_ab a b) * (Z / (b : ℝ)) ^ 2 * (1 / (Real.log (D : ℝ)) ^ 4) := by ring
      _ ≤ C_G_const * fSing (P_ab a b) * (Z / (b : ℝ)) ^ 2 * ((20 : ℝ) ^ 4 / (Real.log Z) ^ 4) :=
            mul_le_mul_of_nonneg_left hinv_logD4 (by positivity)
      _ = (C_G_const * (20 : ℝ) ^ 4 * fSing (P_ab a b)) * (Z / (b : ℝ)) ^ 2 / (Real.log Z) ^ 4 := by ring
  -- Error term: (2*H + D^2)*D^4 ≤ 3 * H^(3/2) ≤ 3 * 20^4 * (Z/b)^2 / (log Z)^4
  have herr_le : (2 * (H : ℝ) + (D : ℝ) ^ 2) * (D : ℝ) ^ 4 ≤
      3 * (20 : ℝ) ^ 4 * (Z / (b : ℝ)) ^ 2 / (Real.log Z) ^ 4 := by
    have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith [Real.exp_pos 209]
    have hD_le : (D : ℝ) ≤ (H : ℝ) ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
    have hD2_le : (D : ℝ) ^ 2 ≤ (H : ℝ) := by
      calc (D : ℝ) ^ 2 ≤ ((H : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le 2
      _ = (H : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]; norm_num
      _ ≤ (H : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 209)]) (by norm_num)
      _ = (H : ℝ) := Real.rpow_one _
    have hD4_le : (D : ℝ) ^ 4 ≤ (H : ℝ) ^ (1 / 2 : ℝ) := by
      calc (D : ℝ) ^ 4 ≤ ((H : ℝ) ^ (1 / 8 : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le 4
      _ = (H : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]; norm_num
    have h3H : (2 * (H : ℝ) + (D : ℝ) ^ 2) * (D : ℝ) ^ 4 ≤ 3 * (H : ℝ) ^ (3 / 2 : ℝ) := by
      have h1 : (2 * (H : ℝ) + (D : ℝ) ^ 2) * (D : ℝ) ^ 4 ≤ (3 * (H : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul (by linarith) hD4_le (by positivity) (by positivity)
      have h2 : (H : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ) = (H : ℝ) ^ (3 / 2 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (H : ℝ)]
        rw [← Real.rpow_add hH_pos]; norm_num
      linarith
    -- Show H^(3/2) * (log Z)^4 ≤ 20^4 * H^2 via log Z ≤ 20 * log D ≤ 20 * log H ≤ 320 * H^(1/16)
    have hH_kill : (H : ℝ) ^ (3 / 2 : ℝ) ≤ (20 : ℝ) ^ 4 * (H : ℝ) ^ 2 / (Real.log Z) ^ 4 := by
      rw [le_div_iff₀ (pow_pos hlogZ_pos 4)]
      have hlogZ_le : Real.log Z ≤ 20 * Real.log (H : ℝ) := by
        have hDH : (D : ℝ) ≤ (H : ℝ) := hD_le.trans (by
          calc (H : ℝ) ^ (1 / 8 : ℝ) ≤ (H : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 209)]) (by norm_num)
          _ = (H : ℝ) := Real.rpow_one _)
        have hlogDH := Real.log_le_log (by linarith [Real.exp_pos 24]) hDH
        linarith
      have hlogH_le : Real.log (H : ℝ) ≤ 16 * (H : ℝ) ^ (1 / 16 : ℝ) := by
        have := Real.log_le_rpow_div hH_pos.le (show (0 : ℝ) < 1 / 16 by norm_num); linarith
      have hlogH4 : (Real.log (H : ℝ)) ^ 4 ≤ (16 : ℝ) ^ 4 * (H : ℝ) ^ (1 / 4 : ℝ) := by
        have h := pow_le_pow_left₀ (Real.log_nonneg (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 209)])) hlogH_le 4
        rw [mul_pow, ← Real.rpow_natCast ((H : ℝ) ^ (1 / 16 : ℝ)) 4, ← Real.rpow_mul hH_pos.le] at h
        have hexp : (1 / 16 : ℝ) * ((4 : ℕ) : ℝ) = 1 / 4 := by norm_num
        rw [hexp] at h; exact h
      have h16_4_le : (16 : ℝ) ^ 4 ≤ (H : ℝ) ^ (1 / 4 : ℝ) := by
        have h := Real.rpow_le_rpow (Real.exp_pos 209).le hH_ge (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        rw [← Real.exp_mul] at h
        have h52 : (16 : ℝ) ^ 4 ≤ Real.exp (209 * (1 / 4 : ℝ)) := by
          have h1 : (2.7 : ℝ) ^ 12 ≤ Real.exp 12 := by
            calc (2.7 : ℝ) ^ 12 ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 12
            _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
          have h2 : Real.exp 12 ≤ Real.exp (209 * (1 / 4 : ℝ)) := Real.exp_le_exp.mpr (by norm_num)
          linarith [show (16 : ℝ) ^ 4 ≤ (2.7 : ℝ) ^ 12 by norm_num]
        linarith
      have hlogZ4 : (Real.log Z) ^ 4 ≤ (20 : ℝ) ^ 4 * (H : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 := pow_le_pow_left₀ hlogZ_pos.le hlogZ_le 4
        rw [mul_pow] at h1
        have h2 : (Real.log (H : ℝ)) ^ 4 ≤ (H : ℝ) ^ (1 / 4 : ℝ) * (H : ℝ) ^ (1 / 4 : ℝ) :=
          hlogH4.trans (mul_le_mul_of_nonneg_right h16_4_le (by positivity))
        rw [← Real.rpow_add hH_pos] at h2; norm_num at h2
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      calc
        (H : ℝ) ^ (3 / 2 : ℝ) * (Real.log Z) ^ 4
            ≤ (H : ℝ) ^ (3 / 2 : ℝ) * ((20 : ℝ) ^ 4 * (H : ℝ) ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hlogZ4 (by positivity)
        _ = (20 : ℝ) ^ 4 * ((H : ℝ) ^ (3 / 2 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = (20 : ℝ) ^ 4 * (H : ℝ) ^ 2 := by
              rw [← Real.rpow_add hH_pos]; norm_num
    have hH2 : (H : ℝ) ^ 2 ≤ (Z / (b : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hH_le 2
    calc
      (2 * (H : ℝ) + (D : ℝ) ^ 2) * (D : ℝ) ^ 4 ≤ 3 * (H : ℝ) ^ (3 / 2 : ℝ) := h3H
      _ ≤ 3 * ((20 : ℝ) ^ 4 * (H : ℝ) ^ 2 / (Real.log Z) ^ 4) := by linarith
      _ ≤ 3 * ((20 : ℝ) ^ 4 * (Z / (b : ℝ)) ^ 2 / (Real.log Z) ^ 4) := by gcongr
      _ = 3 * (20 : ℝ) ^ 4 * (Z / (b : ℝ)) ^ 2 / (Real.log Z) ^ 4 := by ring
  calc
    ((BoxSet Z (a, b)).card : ℝ)
        ≤ (H : ℝ) ^ 2 / (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (P_ab a b)), hFun d) +
          (2 * (H : ℝ) + (D : ℝ) ^ 2) * (D : ℝ) ^ 4 := hsieve
    _ ≤ (C_G_const * (20 : ℝ) ^ 4 * fSing (P_ab a b)) * (Z / (b : ℝ)) ^ 2 / (Real.log Z) ^ 4 +
          3 * (20 : ℝ) ^ 4 * (Z / (b : ℝ)) ^ 2 / (Real.log Z) ^ 4 := by linarith
    _ = (C_G_const * (20 : ℝ) ^ 4 * fSing (P_ab a b) + 3 * (20 : ℝ) ^ 4) *
          (Z / (b : ℝ)) ^ 2 / (Real.log Z) ^ 4 := by ring
-- Sum hBox_bound over ab ∈ Pairs

private lemma pairs_sum_bound {Z : ℝ} (hZbig : Real.exp 420 ≤ Z) :
    (∑ ab ∈ PairsSet Z, ((BoxSet Z ab).card : ℝ)) ≤
      (C_G_const * (20 : ℝ) ^ 4 * ((C_avg_const + C_small_b_const) * (3 * Real.exp 22)) + 3 * (20 : ℝ) ^ 4) *
        Z ^ 2 / (Real.log Z) ^ 2 := by
  have hZpos : 0 < Z := lt_of_lt_of_le (Real.exp_pos 420) hZbig
  have hlogZ_ge : 420 ≤ Real.log Z := by
    calc (420 : ℝ) = Real.log (Real.exp 420) := (Real.log_exp 420).symm
    _ ≤ Real.log Z := Real.log_le_log (Real.exp_pos 420) hZbig
  have hlogZ_pos : 0 < Real.log Z := by linarith
  let Bmax := Nat.floor (Real.sqrt Z)
  have h1 : (∑ ab ∈ PairsSet Z, ((BoxSet Z ab).card : ℝ)) ≤
      ∑ b ∈ Finset.Icc 1 Bmax, ∑ a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b),
        (C_G_const * (20 : ℝ) ^ 4 * fSing (P_ab a b) + 3 * (20 : ℝ) ^ 4) *
          (Z / (b : ℝ)) ^ 2 / (Real.log Z) ^ 4 := by
    dsimp [PairsSet]
    refine (real_sum_biUnion_le _ _ _ (fun _ => Nat.cast_nonneg _)).trans ?_
    refine Finset.sum_le_sum fun b hb => ?_
    refine (real_sum_image_le _ _ _ (fun _ => Nat.cast_nonneg _)).trans ?_
    refine Finset.sum_le_sum fun a ha => ?_
    exact box_card_bound hZbig (a, b) (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩)
  -- Bound fSing (P_ab a b) ≤ fSing b * fSing a * fSing (b - a) * fSing (b + a) * fSing (b^2 + a^2)
  have hfP_le : ∀ b ∈ Finset.Icc 1 Bmax, ∀ a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b),
      fSing (P_ab a b) ≤ fSing b * (fSing a * fSing (b - a) * fSing (b + a) * fSing (b ^ 2 + a ^ 2)) := by
    intro b _ a ha
    have ha1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1
    have hab := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2
    have hfact : b ^ 4 - a ^ 4 = (b - a) * (b + a) * (b ^ 2 + a ^ 2) := by
      zify [hab.le, Nat.pow_le_pow_left hab.le 4]; ring
    have hPeq : P_ab a b = 6 * a * b * ((b - a) * (b + a) * (b ^ 2 + a ^ 2)) := by
      dsimp [P_ab]; rw [hfact]
    rw [hPeq]
    have hne6 : (6 : ℕ) ≠ 0 := by norm_num
    have hnea : a ≠ 0 := by omega
    have hneb : b ≠ 0 := by omega
    have hne_sub : b - a ≠ 0 := by omega
    have hne_add : b + a ≠ 0 := by omega
    have hne_sq : b ^ 2 + a ^ 2 ≠ 0 := by nlinarith
    have hfnn : ∀ n, 0 ≤ fSing n := fun n => Finset.prod_nonneg fun _ _ => by positivity
    calc
      fSing (6 * a * b * ((b - a) * (b + a) * (b ^ 2 + a ^ 2)))
          ≤ fSing (6 * a * b) * fSing ((b - a) * (b + a) * (b ^ 2 + a ^ 2)) :=
              fSing_mul_le _ _ (by positivity) (by positivity)
      _ ≤ (fSing (6 * a) * fSing b) * (fSing ((b - a) * (b + a)) * fSing (b ^ 2 + a ^ 2)) :=
            mul_le_mul (fSing_mul_le _ _ (by positivity) hneb)
              (fSing_mul_le _ _ (by positivity) hne_sq) (hfnn _) (mul_nonneg (hfnn _) (hfnn _))
      _ ≤ ((fSing 6 * fSing a) * fSing b) * ((fSing (b - a) * fSing (b + a)) * fSing (b ^ 2 + a ^ 2)) := by
            have h1 := fSing_mul_le 6 a hne6 hnea
            have h2 := fSing_mul_le (b - a) (b + a) hne_sub hne_add
            exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (hfnn b))
              (mul_le_mul_of_nonneg_right h2 (hfnn (b ^ 2 + a ^ 2)))
              (mul_nonneg (hfnn _) (hfnn _)) (mul_nonneg (mul_nonneg (hfnn _) (hfnn _)) (hfnn _))
      _ = fSing b * (fSing a * fSing (b - a) * fSing (b + a) * fSing (b ^ 2 + a ^ 2)) := by
            rw [fSing_six_eq_one]; ring
  -- Bound inner sum over a for each b ∈ Icc 1 Bmax
  have hinner_a : ∀ b ∈ Finset.Icc 1 Bmax,
      (∑ a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b),
        fSing a * fSing (b - a) * fSing (b + a) * fSing (b ^ 2 + a ^ 2)) ≤
        (C_avg_const + C_small_b_const) * (b : ℝ) := by
    intro b hb
    by_cases hb20 : Real.exp 20 ≤ (b : ℝ)
    · have hbig := avg_singular_over_a hb20
      have hnn : 0 ≤ C_small_b_const * (b : ℝ) := by positivity
      dsimp [C_avg_const] at *; linarith
    · have hble : (b : ℝ) ≤ Real.exp 20 := le_of_not_ge hb20
      have hb1 := (Finset.mem_Icc.mp hb).1
      have hterm : ∀ a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b),
          fSing a * fSing (b - a) * fSing (b + a) * fSing (b ^ 2 + a ^ 2) ≤ C_small_b_const := by
        intro a ha
        have ha1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1
        have hab := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2
        have haR : (a : ℝ) ≤ 2 * Real.exp 40 := by
          have h1 : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab.le
          have h2 : Real.exp 20 ≤ Real.exp 40 := Real.exp_le_exp.mpr (by norm_num)
          linarith [Real.exp_pos 40]
        have hsubR : ((b - a : ℕ) : ℝ) ≤ 2 * Real.exp 40 := by
          have h1 : ((b - a : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast (Nat.sub_le b a)
          have h2 : Real.exp 20 ≤ Real.exp 40 := Real.exp_le_exp.mpr (by norm_num)
          linarith [Real.exp_pos 40]
        have haddR : ((b + a : ℕ) : ℝ) ≤ 2 * Real.exp 40 := by
          have h1 : ((b + a : ℕ) : ℝ) ≤ 2 * (b : ℝ) := by push_cast; linarith [show (a : ℝ) ≤ (b : ℝ) by exact_mod_cast hab.le]
          have h2 : Real.exp 20 ≤ Real.exp 40 := Real.exp_le_exp.mpr (by norm_num)
          linarith
        have hsqR : ((b ^ 2 + a ^ 2 : ℕ) : ℝ) ≤ 2 * Real.exp 40 := by
          have h1 : ((b ^ 2 + a ^ 2 : ℕ) : ℝ) ≤ 2 * (b : ℝ) ^ 2 := by
            push_cast; nlinarith [show (a : ℝ) ≤ (b : ℝ) by exact_mod_cast hab.le]
          have h2 : (b : ℝ) ^ 2 ≤ Real.exp 40 := by
            calc (b : ℝ) ^ 2 ≤ (Real.exp 20) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hble 2
            _ = Real.exp 40 := by rw [← Real.exp_nat_mul]; norm_num
          linarith
        have h1 := (fSing_le_self a ha1).trans haR
        have h2 := (fSing_le_self (b - a) (by omega)).trans hsubR
        have h3 := (fSing_le_self (b + a) (by omega)).trans haddR
        have h4 := (fSing_le_self (b ^ 2 + a ^ 2) (by nlinarith)).trans hsqR
        have hfnn : ∀ n, 0 ≤ fSing n := fun n => Finset.prod_nonneg fun _ _ => by positivity
        have hprod : fSing a * fSing (b - a) * fSing (b + a) * fSing (b ^ 2 + a ^ 2) ≤
            (2 * Real.exp 40) ^ 4 := by
          have hE : 0 ≤ 2 * Real.exp 40 := by positivity
          have hp12 : fSing a * fSing (b - a) ≤ (2 * Real.exp 40) * (2 * Real.exp 40) :=
            mul_le_mul h1 h2 (hfnn _) hE
          have hp123 : fSing a * fSing (b - a) * fSing (b + a) ≤
              (2 * Real.exp 40) * (2 * Real.exp 40) * (2 * Real.exp 40) :=
            mul_le_mul hp12 h3 (hfnn _) (mul_nonneg hE hE)
          have hp1234 := mul_le_mul hp123 h4 (hfnn _) (mul_nonneg (mul_nonneg hE hE) hE)
          linarith [show (2 * Real.exp 40) * (2 * Real.exp 40) * (2 * Real.exp 40) * (2 * Real.exp 40) =
            (2 * Real.exp 40) ^ 4 by ring]
        have h4le6 : (2 * Real.exp 40) ^ 4 ≤ (2 * Real.exp 40) ^ 6 :=
          pow_le_pow_right₀ (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 40)]) (by norm_num)
        exact hprod.trans h4le6
      calc
        _ ≤ ∑ _a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b), C_small_b_const := Finset.sum_le_sum hterm
        _ = (((Finset.Ico 1 b).filter (fun a => Nat.Coprime a b)).card : ℝ) * C_small_b_const := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (b : ℝ) * C_small_b_const := by
              have hcard : ((Finset.Ico 1 b).filter (fun a => Nat.Coprime a b)).card ≤ b := by
                calc _ ≤ (Finset.Ico 1 b).card := Finset.card_le_card (Finset.filter_subset _ _)
                _ = b - 1 := Nat.card_Ico 1 b
                _ ≤ b := Nat.sub_le b 1
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ ≤ (C_avg_const + C_small_b_const) * (b : ℝ) := by
              have : 0 ≤ C_avg_const * (b : ℝ) := by positivity
              linarith
  -- Sum over b ∈ Icc 1 Bmax
  have hlogB_le : Real.log ((Bmax + 1 : ℕ) : ℝ) + 1 ≤ 3 * Real.log Z := by
    have hB1 : ((Bmax + 1 : ℕ) : ℝ) ≤ Z := by
      push_cast
      have hf : (Bmax : ℝ) ≤ Real.sqrt Z := Nat.floor_le (Real.sqrt_nonneg Z)
      have hsq : Real.sqrt Z * Real.sqrt Z = Z := Real.mul_self_sqrt hZpos.le
      have hge2 : (2 : ℝ) ≤ Real.sqrt Z := by
        have h := Real.sqrt_le_sqrt hZbig
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul] at h; norm_num at h
        linarith [Real.add_one_le_exp (210 : ℝ)]
      nlinarith
    have hlog := Real.log_le_log (by positivity) hB1
    linarith
  have hsum_fSing_b : (∑ b ∈ Finset.Icc 1 Bmax, fSing b / (b : ℝ)) ≤ 3 * Real.exp 22 * Real.log Z := by
    have h := sum_fSing_div_le Bmax
    have h2 := mul_le_mul_of_nonneg_left hlogB_le (Real.exp_pos 22).le
    linarith
  have hsum_inv_b : (∑ b ∈ Finset.Icc 1 Bmax, (1 : ℝ) / (b : ℝ)) ≤ 3 * Real.log Z := by
    have h1 : (∑ b ∈ Finset.Icc 1 Bmax, (1 : ℝ) / (b : ℝ)) ≤
        ∑ b ∈ Finset.Icc 1 Bmax, fSing b / (b : ℝ) := by
      refine Finset.sum_le_sum fun b _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg b)
      dsimp [fSing]
      exact real_one_le_prod _ fun p _ => by linarith [show (0 : ℝ) ≤ 11 / (p : ℝ) by positivity]
    -- Even tighter: directly use ∑ 1/b ≤ log(Bmax+1) + 1 ≤ 3 * log Z
    have haux : ∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) ≤ Real.log (n : ℝ) + 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ihm =>
        by_cases hm : m = 0
        · subst hm; simp
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
          have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          have h1' : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log ((m : ℕ) : ℝ) := by
            have hlt := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) / ((m + 1 : ℕ) : ℝ) by positivity)
            rw [Real.log_div (by positivity) (by positivity)] at hlt
            have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
              push_cast; field_simp; ring
            linarith
          linarith [ihm hm1]
    by_cases hB0 : Bmax = 0
    · rw [hB0]; simp; positivity
    · have h := haux Bmax (Nat.one_le_iff_ne_zero.mpr hB0)
      have hmono : Real.log (Bmax : ℝ) ≤ Real.log ((Bmax + 1 : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr hB0))
          (by exact_mod_cast (by omega : Bmax ≤ Bmax + 1))
      linarith
  -- Put double sum together!
  have hdouble :
      (∑ b ∈ Finset.Icc 1 Bmax, ∑ a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b),
        (C_G_const * (20 : ℝ) ^ 4 * fSing (P_ab a b) + 3 * (20 : ℝ) ^ 4) *
          (Z / (b : ℝ)) ^ 2 / (Real.log Z) ^ 4) ≤
      (C_G_const * (20 : ℝ) ^ 4 * ((C_avg_const + C_small_b_const) * (3 * Real.exp 22)) + 3 * (20 : ℝ) ^ 4) *
        Z ^ 2 / (Real.log Z) ^ 2 := by
    have hstep_b : ∀ b ∈ Finset.Icc 1 Bmax,
        (∑ a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b),
          (C_G_const * (20 : ℝ) ^ 4 * fSing (P_ab a b) + 3 * (20 : ℝ) ^ 4) *
            (Z / (b : ℝ)) ^ 2 / (Real.log Z) ^ 4) ≤
        (C_G_const * (20 : ℝ) ^ 4 * (C_avg_const + C_small_b_const) * (fSing b / (b : ℝ)) +
          3 * (20 : ℝ) ^ 4 * (1 / (b : ℝ))) * (Z ^ 2 / (Real.log Z) ^ 4) := by
      intro b hb
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hb).1
      have hfact_sum :
          (∑ a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b),
            (C_G_const * (20 : ℝ) ^ 4 * fSing (P_ab a b) + 3 * (20 : ℝ) ^ 4) *
              (Z / (b : ℝ)) ^ 2 / (Real.log Z) ^ 4) =
          ((C_G_const * (20 : ℝ) ^ 4) *
            (∑ a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b), fSing (P_ab a b)) +
            3 * (20 : ℝ) ^ 4 * (((Finset.Ico 1 b).filter (fun a => Nat.Coprime a b)).card : ℝ)) *
            (1 / (b : ℝ) ^ 2) * (Z ^ 2 / (Real.log Z) ^ 4) := by
        have h1 : (∑ a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b),
            C_G_const * (20 : ℝ) ^ 4 * fSing (P_ab a b) * (Z / (b : ℝ)) ^ 2 / (Real.log Z) ^ 4) =
            C_G_const * (20 : ℝ) ^ 4 * (∑ a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b), fSing (P_ab a b)) *
            (1 / (b : ℝ) ^ 2) * (Z ^ 2 / (Real.log Z) ^ 4) := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
        have h2 : (∑ _a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b),
            3 * (20 : ℝ) ^ 4 * (Z / (b : ℝ)) ^ 2 / (Real.log Z) ^ 4) =
            3 * (20 : ℝ) ^ 4 * (((Finset.Ico 1 b).filter (fun a => Nat.Coprime a b)).card : ℝ) *
            (1 / (b : ℝ) ^ 2) * (Z ^ 2 / (Real.log Z) ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
        have h0 : (∑ a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b),
            (C_G_const * (20 : ℝ) ^ 4 * fSing (P_ab a b) + 3 * (20 : ℝ) ^ 4) *
              (Z / (b : ℝ)) ^ 2 / (Real.log Z) ^ 4) =
            (∑ a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b),
              C_G_const * (20 : ℝ) ^ 4 * fSing (P_ab a b) * (Z / (b : ℝ)) ^ 2 / (Real.log Z) ^ 4) +
            (∑ _a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b),
              3 * (20 : ℝ) ^ 4 * (Z / (b : ℝ)) ^ 2 / (Real.log Z) ^ 4) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [h0, h1, h2]; ring
      rw [hfact_sum]
      have hfP_sum : (∑ a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b), fSing (P_ab a b)) ≤
          fSing b * ((C_avg_const + C_small_b_const) * (b : ℝ)) := by
        calc
          _ ≤ ∑ a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b),
                fSing b * (fSing a * fSing (b - a) * fSing (b + a) * fSing (b ^ 2 + a ^ 2)) :=
                Finset.sum_le_sum fun a ha => hfP_le b hb a ha
          _ = fSing b * ∑ a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b),
                fSing a * fSing (b - a) * fSing (b + a) * fSing (b ^ 2 + a ^ 2) := (Finset.mul_sum _ _ _).symm
          _ ≤ fSing b * ((C_avg_const + C_small_b_const) * (b : ℝ)) :=
                mul_le_mul_of_nonneg_left (hinner_a b hb) (Finset.prod_nonneg fun _ _ => by positivity)
      have hcard_le : (((Finset.Ico 1 b).filter (fun a => Nat.Coprime a b)).card : ℝ) ≤ (b : ℝ) := by
        have hnat : ((Finset.Ico 1 b).filter (fun a => Nat.Coprime a b)).card ≤ b := by
          calc _ ≤ (Finset.Ico 1 b).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = b - 1 := Nat.card_Ico 1 b
          _ ≤ b := Nat.sub_le b 1
        exact_mod_cast hnat
      have hcoeff : ((C_G_const * (20 : ℝ) ^ 4) *
            (∑ a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b), fSing (P_ab a b)) +
            3 * (20 : ℝ) ^ 4 * (((Finset.Ico 1 b).filter (fun a => Nat.Coprime a b)).card : ℝ)) *
            (1 / (b : ℝ) ^ 2) ≤
          C_G_const * (20 : ℝ) ^ 4 * (C_avg_const + C_small_b_const) * (fSing b / (b : ℝ)) +
          3 * (20 : ℝ) ^ 4 * (1 / (b : ℝ)) := by
        have h1 : (C_G_const * (20 : ℝ) ^ 4) *
            (∑ a ∈ (Finset.Ico 1 b).filter (fun a => Nat.Coprime a b), fSing (P_ab a b)) +
            3 * (20 : ℝ) ^ 4 * (((Finset.Ico 1 b).filter (fun a => Nat.Coprime a b)).card : ℝ) ≤
            (C_G_const * (20 : ℝ) ^ 4) * (fSing b * ((C_avg_const + C_small_b_const) * (b : ℝ))) +
            3 * (20 : ℝ) ^ 4 * (b : ℝ) := by
          gcongr
        calc
          _ ≤ ((C_G_const * (20 : ℝ) ^ 4) * (fSing b * ((C_avg_const + C_small_b_const) * (b : ℝ))) +
                3 * (20 : ℝ) ^ 4 * (b : ℝ)) * (1 / (b : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = C_G_const * (20 : ℝ) ^ 4 * (C_avg_const + C_small_b_const) * (fSing b / (b : ℝ)) +
                3 * (20 : ℝ) ^ 4 * (1 / (b : ℝ)) := by
                field_simp [hb_pos.ne']
      exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    calc
      _ ≤ ∑ b ∈ Finset.Icc 1 Bmax,
            (C_G_const * (20 : ℝ) ^ 4 * (C_avg_const + C_small_b_const) * (fSing b / (b : ℝ)) +
              3 * (20 : ℝ) ^ 4 * (1 / (b : ℝ))) * (Z ^ 2 / (Real.log Z) ^ 4) :=
            Finset.sum_le_sum hstep_b
      _ = (C_G_const * (20 : ℝ) ^ 4 * (C_avg_const + C_small_b_const) * (∑ b ∈ Finset.Icc 1 Bmax, fSing b / (b : ℝ)) +
            3 * (20 : ℝ) ^ 4 * (∑ b ∈ Finset.Icc 1 Bmax, (1 : ℝ) / (b : ℝ))) *
            (Z ^ 2 / (Real.log Z) ^ 4) := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (C_G_const * (20 : ℝ) ^ 4 * (C_avg_const + C_small_b_const) * (3 * Real.exp 22 * Real.log Z) +
            3 * (20 : ℝ) ^ 4 * (3 * Real.log Z)) * (Z ^ 2 / (Real.log Z) ^ 4) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            gcongr
      _ = (C_G_const * (20 : ℝ) ^ 4 * ((C_avg_const + C_small_b_const) * (3 * Real.exp 22)) + 3 * (20 : ℝ) ^ 4 * 3) *
            (Real.log Z * Z ^ 2 / (Real.log Z) ^ 4) := by ring
      _ ≤ (C_G_const * (20 : ℝ) ^ 4 * ((C_avg_const + C_small_b_const) * (3 * Real.exp 22)) + 3 * (20 : ℝ) ^ 4) *
            Z ^ 2 / (Real.log Z) ^ 2 := by
            -- Use 3 / log Z ≤ 1 (since log Z ≥ 420)
            have h3log : (3 : ℝ) * Real.log Z ≤ (Real.log Z) ^ 2 := by nlinarith
            have h1log : Real.log Z ≤ (Real.log Z) ^ 2 := by nlinarith
            have hnum : (C_G_const * (20 : ℝ) ^ 4 * ((C_avg_const + C_small_b_const) * (3 * Real.exp 22)) + 3 * (20 : ℝ) ^ 4 * 3) *
                  (Real.log Z * Z ^ 2 / (Real.log Z) ^ 4) =
                (C_G_const * (20 : ℝ) ^ 4 * ((C_avg_const + C_small_b_const) * (3 * Real.exp 22)) * Real.log Z +
                  3 * (20 : ℝ) ^ 4 * (3 * Real.log Z)) * Z ^ 2 / (Real.log Z) ^ 4 := by ring
            rw [hnum]
            have hrhs_eq : (C_G_const * (20 : ℝ) ^ 4 * ((C_avg_const + C_small_b_const) * (3 * Real.exp 22)) + 3 * (20 : ℝ) ^ 4) *
                  Z ^ 2 / (Real.log Z) ^ 2 =
                (C_G_const * (20 : ℝ) ^ 4 * ((C_avg_const + C_small_b_const) * (3 * Real.exp 22)) * (Real.log Z) ^ 2 +
                  3 * (20 : ℝ) ^ 4 * (Real.log Z) ^ 2) * Z ^ 2 / (Real.log Z) ^ 4 := by
              field_simp [hlogZ_pos.ne']
            rw [hrhs_eq]
            gcongr
  exact h1.trans hdouble

private lemma ord_param_props {Z : ℝ} (hZpos : 0 < Z) {q : (ℕ × ℕ) × (ℕ × ℕ)} (hqOrd : q ∈ OrdSet Z) :
    let Bmax := Nat.floor (Real.sqrt Z)
    let a0 := (q.1.1 - q.2.1) / 2
    let b0 := (q.1.1 + q.2.1) / 2
    let c0 := (q.2.2 - q.1.2) / 2
    let g := Nat.gcd a0 c0
    let u := a0 / g
    let v := c0 / g
    let w := b0 / v
    1 ≤ u ∧ u < v ∧ Nat.Coprime u v ∧ 1 ≤ g ∧ g < w ∧ Nat.Coprime g w ∧
    v * w + g * u = q.1.1 ∧ v * w - g * u = q.2.1 ∧
    u * w + g * v = q.2.2 ∧ u * w - g * v = q.1.2 ∧
    (v ≤ Bmax ∨ w ≤ Bmax) := by
  intro Bmax
  have hqQ := (Finset.mem_filter.mp hqOrd).1
  have hord := (Finset.mem_filter.mp hqOrd).2
  have hqP := Finset.mem_product.mp (Finset.mem_filter.mp hqQ).1
  have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp hqP.1).1).2
  have hp2 := (Finset.mem_filter.mp (Finset.mem_product.mp hqP.1).2).2
  have hp3 := (Finset.mem_filter.mp (Finset.mem_product.mp hqP.2).1).2
  have hp4 := (Finset.mem_filter.mp (Finset.mem_product.mp hqP.2).2).2
  have hp1_le : (q.1.1 : ℝ) ≤ Z :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hqP.1).1).1).2).trans
      (Nat.floor_le hZpos.le)
  have heq := (Finset.mem_filter.mp hqQ).2
  have hodd1 : q.1.1 % 2 = 1 := hp1.eq_two_or_odd.resolve_left (by omega)
  have hodd2 : q.1.2 % 2 = 1 := hp2.eq_two_or_odd.resolve_left (by omega)
  have hodd3 : q.2.1 % 2 = 1 := hp3.eq_two_or_odd.resolve_left (by omega)
  have hodd4 : q.2.2 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  dsimp only
  set a0 := (q.1.1 - q.2.1) / 2
  set b0 := (q.1.1 + q.2.1) / 2
  set c0 := (q.2.2 - q.1.2) / 2
  set d0 := (q.2.2 + q.1.2) / 2
  have ha0_eq : 2 * a0 = q.1.1 - q.2.1 := by omega
  have hb0_eq : 2 * b0 = q.1.1 + q.2.1 := by omega
  have hc0_eq : 2 * c0 = q.2.2 - q.1.2 := by omega
  have hd0_eq : 2 * d0 = q.2.2 + q.1.2 := by omega
  have hab_cd : a0 * b0 = c0 * d0 := by
    have h1 : (2 * a0) * (2 * b0) = q.1.1 ^ 2 - q.2.1 ^ 2 := by
      rw [ha0_eq, hb0_eq]; zify [hord.1.le, Nat.pow_le_pow_left hord.1.le 2]; ring
    have h2 : (2 * c0) * (2 * d0) = q.2.2 ^ 2 - q.1.2 ^ 2 := by
      rw [hc0_eq, hd0_eq]; zify [hord.2.2.1.le, Nat.pow_le_pow_left hord.2.2.1.le 2]; ring
    have h3 : q.1.1 ^ 2 - q.2.1 ^ 2 = q.2.2 ^ 2 - q.1.2 ^ 2 := by omega
    nlinarith
  have ha0_pos : 0 < a0 := by omega
  have hc0_pos : 0 < c0 := by omega
  have hb0_gt_d0 : d0 < b0 := by omega
  have ha0_lt_c0 : a0 < c0 := by nlinarith
  set g := Nat.gcd a0 c0
  set u := a0 / g
  set v := c0 / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left c0 ha0_pos
  have ha0_gu : a0 = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a0 c0)).symm
  have hc0_gv : c0 = g * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a0 c0)).symm
  have huv_cop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg_pos
  have hu_pos : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd ha0_pos (Nat.gcd_dvd_left a0 c0)) hg_pos
  have huv_lt : u < v := by nlinarith
  have hub_vd : u * b0 = v * d0 := by
    have : g * (u * b0) = g * (v * d0) := by
      calc g * (u * b0) = (g * u) * b0 := by ring
      _ = a0 * b0 := by rw [← ha0_gu]
      _ = c0 * d0 := hab_cd
      _ = (g * v) * d0 := by rw [hc0_gv]
      _ = g * (v * d0) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos this
  have hv_dvd_b0 : v ∣ b0 := huv_cop.symm.dvd_of_dvd_mul_left ⟨d0, hub_vd⟩
  set w := b0 / v
  have hb0_vw : b0 = v * w := (Nat.mul_div_cancel' hv_dvd_b0).symm
  have hd0_uw : d0 = u * w := by
    have : v * d0 = v * (u * w) := by rw [← hub_vd, hb0_vw]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < v) this
  have hp1_eq : v * w + g * u = q.1.1 := by omega
  have hp3_eq : v * w - g * u = q.2.1 := by omega
  have hp4_eq : u * w + g * v = q.2.2 := by omega
  have hp2_eq : u * w - g * v = q.1.2 := by omega
  have hgw_lt : g < w := by
    have hgv_lt : g * v < u * w := by omega
    have hw_pos : 0 < w := by
      have : 0 < u * w := by omega
      exact Nat.pos_of_mul_pos_left this
    have huw_lt : u * w < v * w := Nat.mul_lt_mul_of_pos_right huv_lt hw_pos
    have hg_lt_w : g * v < w * v := by rw [mul_comm w v]; exact hgv_lt.trans huw_lt
    exact Nat.lt_of_mul_lt_mul_right hg_lt_w
  have hgw_cop : Nat.Coprime g w := by
    by_contra hnc
    have hgd_pos : 0 < Nat.gcd g w := Nat.gcd_pos_of_pos_left w hg_pos
    have hgd_ge2 : 2 ≤ Nat.gcd g w := by
      have : Nat.gcd g w ≠ 1 := hnc; omega
    have hmp := Nat.minFac_prime (by omega : Nat.gcd g w ≠ 1)
    have hmp_g : (Nat.gcd g w).minFac ∣ g := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left g w)
    have hmp_w : (Nat.gcd g w).minFac ∣ w := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right g w)
    have hmp_p1 : (Nat.gcd g w).minFac ∣ q.1.1 := by
      rw [← hp1_eq]; exact dvd_add (hmp_w.trans (dvd_mul_left w v)) (hmp_g.trans (dvd_mul_right g u))
    have hmp_p3 : (Nat.gcd g w).minFac ∣ q.2.1 := by
      rw [← hp3_eq]; exact Nat.dvd_sub (hmp_w.trans (dvd_mul_left w v)) (hmp_g.trans (dvd_mul_right g u))
    have heq1 : (Nat.gcd g w).minFac = q.1.1 := (hp1.eq_one_or_self_of_dvd _ hmp_p1).resolve_left hmp.ne_one
    have heq3 : (Nat.gcd g w).minFac = q.2.1 := (hp3.eq_one_or_self_of_dvd _ hmp_p3).resolve_left hmp.ne_one
    omega
  have hmin_le : v ≤ Bmax ∨ w ≤ Bmax := by
    have hvw_le : v * w ≤ Nat.floor Z := by
      have h1 : v * w ≤ q.1.1 := by omega
      exact h1.trans (Nat.le_floor hp1_le)
    have hvw_R : (v : ℝ) * (w : ℝ) ≤ Z := by
      have h1 : ((v * w : ℕ) : ℝ) ≤ (Nat.floor Z : ℝ) := by exact_mod_cast hvw_le
      push_cast at h1; exact h1.trans (Nat.floor_le hZpos.le)
    by_cases hvB : (v : ℝ) ≤ Real.sqrt Z
    · exact Or.inl (Nat.le_floor hvB)
    · push Not at hvB
      have hwB : (w : ℝ) ≤ Real.sqrt Z := by
        have hsq : Real.sqrt Z * Real.sqrt Z = Z := Real.mul_self_sqrt hZpos.le
        nlinarith [Real.sqrt_nonneg Z]
      exact Or.inr (Nat.le_floor hwB)
  exact ⟨hu_pos, huv_lt, huv_cop, hg_pos, hgw_lt, hgw_cop, hp1_eq, hp3_eq, hp4_eq, hp2_eq, hmin_le⟩

private lemma ord_large_le {Z : ℝ} (hZbig : Real.exp 420 ≤ Z) :
    8 * (((OrdSet Z).filter (fun q => Z ^ (1 / 8 : ℝ) < (q.1.2 : ℝ))).card : ℝ) ≤
      C_sieve_const * Z ^ 2 / (Real.log Z) ^ 2 := by
  have hZpos : 0 < Z := lt_of_lt_of_le (Real.exp_pos 420) hZbig
  let Ord := OrdSet Z
  let OrdLarge := Ord.filter (fun q => Z ^ (1 / 8 : ℝ) < (q.1.2 : ℝ))
  change 8 * (OrdLarge.card : ℝ) ≤ C_sieve_const * Z ^ 2 / (Real.log Z) ^ 2
  let Bmax := Nat.floor (Real.sqrt Z)
  let Pairs := PairsSet Z
  let Box := BoxSet Z
  let param : ((ℕ × ℕ) × (ℕ × ℕ)) → Bool × (ℕ × ℕ) × (ℕ × ℕ) := fun q =>
    let a0 := (q.1.1 - q.2.1) / 2
    let b0 := (q.1.1 + q.2.1) / 2
    let c0 := (q.2.2 - q.1.2) / 2
    let g := Nat.gcd a0 c0
    let u := a0 / g
    let v := c0 / g
    let w := b0 / v
    if v ≤ Bmax then (false, (u, v), (w, g)) else (true, (g, w), (v, u))
  have hparam_props := fun q (hq : q ∈ OrdLarge) => ord_param_props hZpos (Finset.mem_filter.mp hq).1
  -- Prove param injects OrdLarge into Bool × (Pairs.biUnion fun ab => (Box ab).image fun xy => (ab, xy))
  let Target := (Finset.univ : Finset Bool) ×ˢ
    (Pairs.biUnion fun ab => (Box ab).image fun xy => (ab, xy))
  have hparam_mem : ∀ q ∈ OrdLarge, param q ∈ Target := by
    intro q hq
    have hp := hparam_props q hq
    have hp2_gt : Z ^ (1 / 8 : ℝ) < (q.1.2 : ℝ) := (Finset.mem_filter.mp hq).2
    have hqOrd := (Finset.mem_filter.mp hq).1
    have hqQ := (Finset.mem_filter.mp hqOrd).1
    have hord := (Finset.mem_filter.mp hqOrd).2
    have hqP := Finset.mem_product.mp (Finset.mem_filter.mp hqQ).1
    have hp1_pr := (Finset.mem_filter.mp (Finset.mem_product.mp hqP.1).1).2
    have hp2_pr := (Finset.mem_filter.mp (Finset.mem_product.mp hqP.1).2).2
    have hp3_pr := (Finset.mem_filter.mp (Finset.mem_product.mp hqP.2).1).2
    have hp4_pr := (Finset.mem_filter.mp (Finset.mem_product.mp hqP.2).2).2
    have hp1_le : (q.1.1 : ℝ) ≤ Z :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hqP.1).1).1).2).trans
        (Nat.floor_le hZpos.le)
    -- Helper: any divisor d of ± p1*p2*p3*p4 with 2 ≤ d ≤ Z^(1/8) is impossible since all p_i > Z^(1/8) are prime
    have hno_small_dvd : ∀ d : ℕ, 2 ≤ d → (d : ℝ) ≤ Z ^ (1 / 8 : ℝ) →
        ¬ ((d : ℤ) ∣ ((q.1.1 : ℤ) * (q.2.1 : ℤ) * (q.2.2 : ℤ) * (q.1.2 : ℤ))) := by
      intro d hd2 hdle hdvd
      have hmp := Nat.minFac_prime (by omega : d ≠ 1)
      have hmp_le : (d.minFac : ℝ) ≤ Z ^ (1 / 8 : ℝ) :=
        (Nat.cast_le.mpr (Nat.minFac_le (by omega))).trans hdle
      have hmp_dvdZ : (d.minFac : ℤ) ∣ ((q.1.1 : ℤ) * (q.2.1 : ℤ) * (q.2.2 : ℤ) * (q.1.2 : ℤ)) :=
        (Int.ofNat_dvd.mpr (Nat.minFac_dvd d)).trans hdvd
      have hmp_dvd : d.minFac ∣ q.1.1 * q.2.1 * q.2.2 * q.1.2 := by
        exact_mod_cast hmp_dvdZ
      have hcases : d.minFac ∣ q.1.1 ∨ d.minFac ∣ q.2.1 ∨ d.minFac ∣ q.2.2 ∨ d.minFac ∣ q.1.2 := by
        rcases hmp.dvd_mul.mp hmp_dvd with h123 | h4
        · rcases hmp.dvd_mul.mp h123 with h12 | h3
          · rcases hmp.dvd_mul.mp h12 with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr h4))
      have hlt_p2 : d.minFac < q.1.2 := by
        have : (d.minFac : ℝ) < (q.1.2 : ℝ) := lt_of_le_of_lt hmp_le hp2_gt
        exact_mod_cast this
      rcases hcases with h1 | h2 | h3 | h4
      · have heq := (hp1_pr.eq_one_or_self_of_dvd _ h1).resolve_left hmp.ne_one; omega
      · have heq := (hp3_pr.eq_one_or_self_of_dvd _ h2).resolve_left hmp.ne_one; omega
      · have heq := (hp4_pr.eq_one_or_self_of_dvd _ h3).resolve_left hmp.ne_one; omega
      · have heq := (hp2_pr.eq_one_or_self_of_dvd _ h4).resolve_left hmp.ne_one; omega
    dsimp only [Target, param]
    let a0 := (q.1.1 - q.2.1) / 2
    let b0 := (q.1.1 + q.2.1) / 2
    let c0 := (q.2.2 - q.1.2) / 2
    let g := Nat.gcd a0 c0
    let u := a0 / g
    let v := c0 / g
    let w := b0 / v
    rcases hp with ⟨hu1, huv, huv_c, hg1, hgw, hgw_c, hp1e, hp3e, hp4e, hp2e, hmin⟩
    change (if v ≤ Bmax then (false, (u, v), (w, g)) else (true, (g, w), (v, u))) ∈
      (Finset.univ : Finset Bool) ×ˢ (Pairs.biUnion fun ab => (Box ab).image fun xy => (ab, xy))
    have hu1' : 1 ≤ u := hu1
    have huv' : u < v := huv
    have hg1' : 1 ≤ g := hg1
    have hgw' : g < w := hgw
    have hp1e' : v * w + g * u = q.1.1 := hp1e
    have hp3e' : v * w - g * u = q.2.1 := hp3e
    have hp4e' : u * w + g * v = q.2.2 := hp4e
    have hp2e' : u * w - g * v = q.1.2 := hp2e
    have hgu_le_vw : g * u ≤ v * w := by
      have h1 : g * u ≤ w * v := Nat.mul_le_mul hgw'.le huv'.le
      rwa [mul_comm w v] at h1
    have hgv_le_uw : g * v ≤ u * w := by omega
    have hD_le_Z18 : ∀ b' : ℕ, 1 ≤ b' →
        ((Nat.floor ((Nat.floor (Z / (b' : ℝ)) : ℝ) ^ (1 / 8 : ℝ)) : ℕ) : ℝ) ≤ Z ^ (1 / 8 : ℝ) := by
      intro b' hb'
      have h1 : (Nat.floor (Z / (b' : ℝ)) : ℝ) ≤ Z := by
        have hle : Z / (b' : ℝ) ≤ Z := div_le_self hZpos.le (by exact_mod_cast hb')
        exact (Nat.floor_le (by positivity)).trans hle
      exact (Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by norm_num))
    have hv1 : 1 ≤ v := hu1'.trans huv'.le
    have hw1 : 1 ≤ w := hg1'.trans hgw'.le
    have hvw_le_p1 : v * w ≤ q.1.1 := hp1e' ▸ Nat.le_add_right (v * w) (g * u)
    split_ifs with hvB
    · refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨(u, v), ?_, ?_⟩⟩
      · dsimp only [Pairs, PairsSet]
        exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_Icc.mpr ⟨hv1, hvB⟩,
          Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hu1', huv'⟩, huv_c⟩, rfl⟩⟩
      · refine Finset.mem_image.mpr ⟨(w, g), ?_, rfl⟩
        dsimp only [Box, BoxSet]
        have hw_le : w ≤ Nat.floor (Z / (v : ℝ)) := by
          refine Nat.le_floor ?_
          rw [le_div_iff₀ (Nat.cast_pos.mpr hv1)]
          have h1 : ((v * w : ℕ) : ℝ) ≤ (q.1.1 : ℝ) := Nat.cast_le.mpr hvw_le_p1
          rw [Nat.cast_mul, mul_comm] at h1
          exact h1.trans hp1_le
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hw1, hw_le⟩, Finset.mem_Icc.mpr ⟨hg1', hgw'.le.trans hw_le⟩⟩, ?_⟩
        intro d hd hd2 hdvd
        have hF_eq : F_ab u v (w : ℤ) (g : ℤ) = (q.1.1 : ℤ) * (q.2.1 : ℤ) * (q.2.2 : ℤ) * (q.1.2 : ℤ) := by
          dsimp only [F_ab]
          have e1 : (v : ℤ) * (w : ℤ) + (u : ℤ) * (g : ℤ) = (q.1.1 : ℤ) := by
            have hZ : ((v * w + g * u : ℕ) : ℤ) = (q.1.1 : ℤ) := congr_arg Nat.cast hp1e'
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, mul_comm (g : ℤ) (u : ℤ)] at hZ; exact hZ
          have e2 : (v : ℤ) * (w : ℤ) - (u : ℤ) * (g : ℤ) = (q.2.1 : ℤ) := by
            have hZ : ((v * w - g * u : ℕ) : ℤ) = (q.2.1 : ℤ) := congr_arg Nat.cast hp3e'
            rw [Nat.cast_sub hgu_le_vw, Nat.cast_mul, Nat.cast_mul, mul_comm (g : ℤ) (u : ℤ)] at hZ; exact hZ
          have e3 : (u : ℤ) * (w : ℤ) + (v : ℤ) * (g : ℤ) = (q.2.2 : ℤ) := by
            have hZ : ((u * w + g * v : ℕ) : ℤ) = (q.2.2 : ℤ) := congr_arg Nat.cast hp4e'
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, mul_comm (g : ℤ) (v : ℤ)] at hZ; exact hZ
          have e4 : (u : ℤ) * (w : ℤ) - (v : ℤ) * (g : ℤ) = (q.1.2 : ℤ) := by
            have hZ : ((u * w - g * v : ℕ) : ℤ) = (q.1.2 : ℤ) := congr_arg Nat.cast hp2e'
            rw [Nat.cast_sub hgv_le_uw, Nat.cast_mul, Nat.cast_mul, mul_comm (g : ℤ) (v : ℤ)] at hZ; exact hZ
          rw [e1, e2, e3, e4]
        rw [hF_eq] at hdvd
        have hd_le := (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2).trans
          (hD_le_Z18 v hv1)
        exact hno_small_dvd d hd2 hd_le hdvd
    · have hwB : w ≤ Bmax := hmin.resolve_left hvB
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨(g, w), ?_, ?_⟩⟩
      · dsimp only [Pairs, PairsSet]
        exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_Icc.mpr ⟨hw1, hwB⟩,
          Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hg1', hgw'⟩, hgw_c⟩, rfl⟩⟩
      · refine Finset.mem_image.mpr ⟨(v, u), ?_, rfl⟩
        dsimp only [Box, BoxSet]
        have hv_le : v ≤ Nat.floor (Z / (w : ℝ)) := by
          refine Nat.le_floor ?_
          rw [le_div_iff₀ (Nat.cast_pos.mpr hw1)]
          have h1 : ((v * w : ℕ) : ℝ) ≤ (q.1.1 : ℝ) := Nat.cast_le.mpr hvw_le_p1
          rw [Nat.cast_mul] at h1
          exact h1.trans hp1_le
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hv1, hv_le⟩, Finset.mem_Icc.mpr ⟨hu1', huv'.le.trans hv_le⟩⟩, ?_⟩
        intro d hd hd2 hdvd
        have hF_eq : F_ab g w (v : ℤ) (u : ℤ) = -((q.1.1 : ℤ) * (q.2.1 : ℤ) * (q.2.2 : ℤ) * (q.1.2 : ℤ)) := by
          dsimp only [F_ab]
          have e1 : (w : ℤ) * (v : ℤ) + (g : ℤ) * (u : ℤ) = (q.1.1 : ℤ) := by
            have hZ : ((v * w + g * u : ℕ) : ℤ) = (q.1.1 : ℤ) := congr_arg Nat.cast hp1e'
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, mul_comm (v : ℤ) (w : ℤ)] at hZ; exact hZ
          have e2 : (w : ℤ) * (v : ℤ) - (g : ℤ) * (u : ℤ) = (q.2.1 : ℤ) := by
            have hZ : ((v * w - g * u : ℕ) : ℤ) = (q.2.1 : ℤ) := congr_arg Nat.cast hp3e'
            rw [Nat.cast_sub hgu_le_vw, Nat.cast_mul, Nat.cast_mul, mul_comm (v : ℤ) (w : ℤ)] at hZ; exact hZ
          have e3 : (g : ℤ) * (v : ℤ) + (w : ℤ) * (u : ℤ) = (q.2.2 : ℤ) := by
            have hZ : ((u * w + g * v : ℕ) : ℤ) = (q.2.2 : ℤ) := congr_arg Nat.cast hp4e'
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, mul_comm (u : ℤ) (w : ℤ), add_comm] at hZ; exact hZ
          have e4 : (g : ℤ) * (v : ℤ) - (w : ℤ) * (u : ℤ) = -(q.1.2 : ℤ) := by
            have hZ : ((u * w - g * v : ℕ) : ℤ) = (q.1.2 : ℤ) := congr_arg Nat.cast hp2e'
            rw [Nat.cast_sub hgv_le_uw, Nat.cast_mul, Nat.cast_mul, mul_comm (u : ℤ) (w : ℤ)] at hZ
            linarith only [hZ]
          rw [e1, e2, e3, e4]; ring
        rw [hF_eq, dvd_neg] at hdvd
        have hd_le := (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2).trans
          (hD_le_Z18 w hw1)
        exact hno_small_dvd d hd2 hd_le hdvd
  have hparam_inj : Set.InjOn param (OrdLarge : Set _) := by
    intro q1 hq1 q2 hq2 heq
    have hp1 := hparam_props q1 hq1
    have hp2 := hparam_props q2 hq2
    dsimp [param] at heq
    split_ifs at heq with h1 h2 h2
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨_, ⟨hu, hv⟩, ⟨hw, hg⟩⟩
      exact Prod.ext (Prod.ext (by rw [← hp1.2.2.2.2.2.2.1, ← hp2.2.2.2.2.2.2.1, hw, hu, hv, hg])
          (by rw [← hp1.2.2.2.2.2.2.2.2.2.1, ← hp2.2.2.2.2.2.2.2.2.2.1, hw, hu, hv, hg]))
        (Prod.ext (by rw [← hp1.2.2.2.2.2.2.2.1, ← hp2.2.2.2.2.2.2.2.1, hw, hu, hv, hg])
          (by rw [← hp1.2.2.2.2.2.2.2.2.1, ← hp2.2.2.2.2.2.2.2.2.1, hw, hu, hv, hg]))
    · exfalso; simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (by decide)
    · exfalso; simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (by decide)
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨_, ⟨hg, hw⟩, ⟨hv, hu⟩⟩
      exact Prod.ext (Prod.ext (by rw [← hp1.2.2.2.2.2.2.1, ← hp2.2.2.2.2.2.2.1, hw, hu, hv, hg])
          (by rw [← hp1.2.2.2.2.2.2.2.2.2.1, ← hp2.2.2.2.2.2.2.2.2.2.1, hw, hu, hv, hg]))
        (Prod.ext (by rw [← hp1.2.2.2.2.2.2.2.1, ← hp2.2.2.2.2.2.2.2.1, hw, hu, hv, hg])
          (by rw [← hp1.2.2.2.2.2.2.2.2.1, ← hp2.2.2.2.2.2.2.2.2.1, hw, hu, hv, hg]))
  have hOrdLarge_sum : (OrdLarge.card : ℝ) ≤ 2 * ∑ ab ∈ PairsSet Z, ((BoxSet Z ab).card : ℝ) := by
    have hnat : OrdLarge.card ≤ 2 * ∑ ab ∈ PairsSet Z, (BoxSet Z ab).card := by
      have h1 : OrdLarge.card ≤ Target.card := by
        rw [← Finset.card_image_of_injOn hparam_inj]
        exact Finset.card_le_card fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩; exact hparam_mem q hq
      have h2 : Target.card ≤ 2 * ∑ ab ∈ PairsSet Z, (BoxSet Z ab).card := by
        dsimp only [Target, Pairs, Box]
        rw [Finset.card_product]
        have hbool : (Finset.univ : Finset Bool).card = 2 := by decide
        rw [hbool]
        refine Nat.mul_le_mul_left 2 ?_
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ab _ => Finset.card_image_le)
      exact h1.trans h2
    exact_mod_cast hnat
  have hPairs_sum := pairs_sum_bound hZbig
  have h16 := mul_le_mul_of_nonneg_left hPairs_sum (show (0 : ℝ) ≤ 16 by norm_num)
  have hrhs : 16 * ((C_G_const * (20 : ℝ) ^ 4 * ((C_avg_const + C_small_b_const) * (3 * Real.exp 22)) +
      3 * (20 : ℝ) ^ 4) * Z ^ 2 / (Real.log Z) ^ 2) =
      C_sieve_const * Z ^ 2 / (Real.log Z) ^ 2 := by
    dsimp only [C_sieve_const]; ring
  linarith only [hOrdLarge_sum, h16, hrhs]

theorem prime_square_energy_bound :
    ∃ C_sq : ℝ, 1 ≤ C_sq ∧ ∀ Z : ℝ, 18 ≤ Z →
      let P := (Finset.Icc 1 (Nat.floor Z)).filter Nat.Prime
      (∑ p1 ∈ P, ∑ p2 ∈ P, ∑ p3 ∈ P, ∑ p4 ∈ P,
        if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0) ≤
        C_sq * Z ^ 2 / (Real.log Z) ^ 2 := by
  let Z0 : ℝ := Real.exp 420
  let C_p2 : ℝ := 8 * (3 : ℝ) ^ 16
  let C_diag : ℝ := 288
  let C_large : ℝ := C_diag + C_p2 + C_sieve_const + 1
  let C_smallZ : ℝ := Z0 ^ 2 * (Real.log Z0) ^ 2 + 1
  let C_sq : ℝ := max C_large C_smallZ
  have hCsq_ge1 : 1 ≤ C_sq := by
    refine le_trans ?_ (le_max_left _ _)
    have hnn : 0 ≤ C_diag + C_p2 + C_sieve_const := by
      dsimp [C_diag, C_p2, C_sieve_const, C_G_const, C_avg_const, C_small_b_const]; positivity
    dsimp [C_large]; linarith
  refine ⟨C_sq, hCsq_ge1, ?_⟩
  intro Z hZ P
  have hZpos : 0 < Z := by linarith
  have hlogZ_pos : 0 < Real.log Z := Real.log_pos (by linarith)
  by_cases hZbig : Z0 ≤ Z
  · let Quad := QuadSet Z
    have hsum_eq_card :
        (∑ p1 ∈ P, ∑ p2 ∈ P, ∑ p3 ∈ P, ∑ p4 ∈ P,
          if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0) = (Quad.card : ℝ) := by
      dsimp [Quad, QuadSet]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum,
        Finset.sum_filter (s := (PrimesLE Z ×ˢ PrimesLE Z) ×ˢ (PrimesLE Z ×ˢ PrimesLE Z))]
      simp only [Finset.sum_product, Nat.cast_one]
      rfl
    rw [hsum_eq_card]
    let Diag := Quad.filter (fun q => q.1.1 = q.2.1 ∨ q.1.1 = q.2.2)
    let Off := Quad.filter (fun q => q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2)
    have hQuad_split : Quad.card ≤ Diag.card + Off.card := by
      have hsub : Quad ⊆ Diag ∪ Off := by
        intro q hq
        by_cases hd : q.1.1 = q.2.1 ∨ q.1.1 = q.2.2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hd⟩)
        · push Not at hd; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hd⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    let Ord := OrdSet Z
    let OrdSmall := Ord.filter (fun q => (q.1.2 : ℝ) ≤ Z ^ (1 / 8 : ℝ))
    let OrdLarge := Ord.filter (fun q => Z ^ (1 / 8 : ℝ) < (q.1.2 : ℝ))
    have hOrd_split : Ord.card ≤ OrdSmall.card + OrdLarge.card := by
      have hsub : Ord ⊆ OrdSmall ∪ OrdLarge := by
        intro q hq
        by_cases hle : (q.1.2 : ℝ) ≤ Z ^ (1 / 8 : ℝ)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hle⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, lt_of_not_ge hle⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hDiag_le : (Diag.card : ℝ) ≤ C_diag * Z ^ 2 / (Real.log Z) ^ 2 := diag_card_le hZ
    have hOff_le_8Ord : Off.card ≤ 8 * Ord.card := off_le_eight_ord Z
    have hOrdSmall_le : 8 * (OrdSmall.card : ℝ) ≤ C_p2 * Z ^ 2 / (Real.log Z) ^ 2 := ord_small_le hZbig
    have hOrdLarge_le : 8 * (OrdLarge.card : ℝ) ≤ C_sieve_const * Z ^ 2 / (Real.log Z) ^ 2 := ord_large_le hZbig
    have hQuad_R : (Quad.card : ℝ) ≤ (Diag.card : ℝ) + (Off.card : ℝ) := by exact_mod_cast hQuad_split
    have hOff_R : (Off.card : ℝ) ≤ 8 * (Ord.card : ℝ) := by exact_mod_cast hOff_le_8Ord
    have hOrd_R : (Ord.card : ℝ) ≤ (OrdSmall.card : ℝ) + (OrdLarge.card : ℝ) := by exact_mod_cast hOrd_split
    have hC_le : C_diag + C_p2 + C_sieve_const ≤ C_sq := by
      have : C_diag + C_p2 + C_sieve_const ≤ C_large := by dsimp [C_large]; linarith
      exact this.trans (le_max_left _ _)
    have hcomb : (Quad.card : ℝ) ≤ (C_diag + C_p2 + C_sieve_const) * Z ^ 2 / (Real.log Z) ^ 2 := by
      have hr : (C_diag + C_p2 + C_sieve_const) * Z ^ 2 / (Real.log Z) ^ 2 =
          C_diag * Z ^ 2 / (Real.log Z) ^ 2 + C_p2 * Z ^ 2 / (Real.log Z) ^ 2 +
          C_sieve_const * Z ^ 2 / (Real.log Z) ^ 2 := by ring
      linarith
    exact hcomb.trans (by gcongr)
  · -- Small 18 ≤ Z < Z0
    have hZle : Z ≤ Z0 := le_of_not_ge hZbig
    have hP_le : (P.card : ℝ) ≤ Z := by
      have hnat : P.card ≤ Nat.floor Z := by
        calc P.card ≤ (Finset.Icc 1 (Nat.floor Z)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = Nat.floor Z := by simp
      exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hZpos.le)
    have hsum_le :
        (∑ p1 ∈ P, ∑ p2 ∈ P, ∑ p3 ∈ P, ∑ p4 ∈ P,
          if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0) ≤ (P.card : ℝ) ^ 4 := by
      have h1 : ∀ p1 ∈ P, ∀ p2 ∈ P, ∀ p3 ∈ P,
          (∑ p4 ∈ P, if p1 ^ 2 + p2 ^ 2 = p3 ^ 2 + p4 ^ 2 then (1 : ℝ) else 0) ≤ (P.card : ℝ) := by
        intro p1 _ p2 _ p3 _
        calc _ ≤ ∑ _p4 ∈ P, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (P.card : ℝ) := by simp
      calc
        _ ≤ ∑ _p1 ∈ P, ∑ _p2 ∈ P, ∑ _p3 ∈ P, (P.card : ℝ) :=
              Finset.sum_le_sum fun p1 hp1 => Finset.sum_le_sum fun p2 hp2 => Finset.sum_le_sum fun p3 hp3 =>
                h1 p1 hp1 p2 hp2 p3 hp3
        _ = (P.card : ℝ) ^ 4 := by simp [nsmul_eq_mul]; ring
    have hZ4_le : Z ^ 4 ≤ C_smallZ * Z ^ 2 / (Real.log Z) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hlogZ_pos)]
      have hlog_le : Real.log Z ≤ Real.log Z0 := Real.log_le_log hZpos hZle
      have hZ2_le : Z ^ 2 ≤ Z0 ^ 2 := pow_le_pow_left₀ hZpos.le hZle 2
      have hlog2_le : (Real.log Z) ^ 2 ≤ (Real.log Z0) ^ 2 := pow_le_pow_left₀ hlogZ_pos.le hlog_le 2
      have hprod : Z ^ 2 * (Real.log Z) ^ 2 ≤ Z0 ^ 2 * (Real.log Z0) ^ 2 :=
        mul_le_mul hZ2_le hlog2_le (sq_nonneg _) (sq_nonneg _)
      have hC_ge : Z0 ^ 2 * (Real.log Z0) ^ 2 ≤ C_smallZ := by dsimp [C_smallZ]; linarith
      calc
        Z ^ 4 * (Real.log Z) ^ 2 = Z ^ 2 * (Z ^ 2 * (Real.log Z) ^ 2) := by ring
        _ ≤ Z ^ 2 * (Z0 ^ 2 * (Real.log Z0) ^ 2) := mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
        _ ≤ Z ^ 2 * C_smallZ := mul_le_mul_of_nonneg_left hC_ge (sq_nonneg _)
        _ = C_smallZ * Z ^ 2 := by ring
    have hP4 : (P.card : ℝ) ^ 4 ≤ Z ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP_le 4
    have hC_le : C_smallZ ≤ C_sq := le_max_right _ _
    exact (hsum_le.trans (hP4.trans hZ4_le)).trans (by gcongr)

end PrimeSquareEnergy
