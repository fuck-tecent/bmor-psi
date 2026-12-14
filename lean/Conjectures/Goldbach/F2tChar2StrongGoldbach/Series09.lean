import Conjectures.Goldbach.F2tChar2StrongGoldbach.Part27b2ABinPackAndRankinFq
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series01
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series08
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted for this bundle from SuperPolyChar2.Part32c1DirSelectionAndMertens. See entry for licenses and changes.
section Part32c1DirSelectionAndMertens
namespace SuperPolyChar2.Part32c

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1
open SuperPolyChar2.Part32a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
def r0Target (d k Hmax : ℕ) (isEvenN : Bool) : ℕ :=
  let base := 4 * (Nat.log 2 (d * k + 1) + 1) + Hmax + 10
  if base % 2 == (if isEvenN then 1 else 0) then base else base + 1

set_option maxHeartbeats 4000000 in
theorem r0Target_parity (d k Hmax : ℕ) (isEvenN : Bool) :
    r0Target d k Hmax isEvenN % 2 = if isEvenN then 1 else 0 := by
  unfold r0Target
  set base := 4 * (Nat.log 2 (d * k + 1) + 1) + Hmax + 10
  cases isEvenN
  · dsimp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h : base % 2 = 0
    · simp [h]
    · simp [beq_iff_eq, h]; omega
  · dsimp only [↓reduceIte]
    by_cases h : base % 2 = 1
    · simp [h]
    · simp [beq_iff_eq, h]; omega

set_option maxHeartbeats 4000000 in
theorem r0Target_ge_base (d k Hmax : ℕ) (isEvenN : Bool) :
    4 * (Nat.log 2 (d * k + 1) + 1) + Hmax + 10 ≤ r0Target d k Hmax isEvenN := by
  unfold r0Target; dsimp only; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem r0Target_le_base_add_one (d k Hmax : ℕ) (isEvenN : Bool) :
    r0Target d k Hmax isEvenN ≤ 4 * (Nat.log 2 (d * k + 1) + 1) + Hmax + 11 := by
  unfold r0Target; dsimp only; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem Hmax_lt_r0Target (d k Hmax : ℕ) (isEvenN : Bool) :
    Hmax < r0Target d k Hmax isEvenN := by
  have := r0Target_ge_base d k Hmax isEvenN; omega

set_option maxHeartbeats 4000000 in
theorem card_monicIrred_r0Target_gt {d k Hmax : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (isEvenN : Bool) :
    d ^ 2 * k ^ 3 + d < Iq K (r0Target d k Hmax isEvenN) := by
  set r0 := r0Target d k Hmax isEvenN
  set x := d * k + 1
  set c := Nat.log 2 x + 1
  have hr0_ge : 4 * c + Hmax + 10 ≤ r0 := r0Target_ge_base d k Hmax isEvenN
  have hr0_le : r0 ≤ 4 * c + Hmax + 11 := r0Target_le_base_add_one d k Hmax isEvenN
  have hr0_pos : 1 ≤ r0 := by omega
  have hx_lt : x < 2 ^ c := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  have hc_le_pow : c ≤ 2 ^ c := le_of_lt Nat.lt_two_pow_self
  have hH_le_pow : Hmax ≤ 2 ^ Hmax := le_of_lt Nat.lt_two_pow_self
  have h1_powH : 1 ≤ 2 ^ Hmax := Nat.one_le_two_pow
  have h1_powc : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  have hr0_small : 2 * r0 < 1024 * 2 ^ Hmax * 2 ^ c := by
    set P := 2 ^ Hmax * 2 ^ c
    have hP1 : 1 ≤ P := Nat.mul_pos h1_powH h1_powc
    have h1 : 2 * r0 ≤ 8 * c + 2 * Hmax + 22 := by omega
    have h2 : 8 * c ≤ 8 * P := by
      calc 8 * c ≤ 8 * 2 ^ c := Nat.mul_le_mul_left 8 hc_le_pow
        _ ≤ 8 * P := Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left _ h1_powH)
    have h3 : 2 * Hmax ≤ 2 * P := by
      calc 2 * Hmax ≤ 2 * 2 ^ Hmax := Nat.mul_le_mul_left 2 hH_le_pow
        _ ≤ 2 * P := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ h1_powc)
    have h4 : 22 ≤ 22 * P := Nat.le_mul_of_pos_right 22 hP1
    have hmul : 1024 * 2 ^ Hmax * 2 ^ c = 1024 * P := by dsimp only [P]; ring
    rw [hmul]; omega
  have hdk_le : d ^ 2 * k ^ 3 + d ≤ x ^ 3 := by
    have hdk1 : d ^ 2 * k ^ 3 ≤ (d * k) ^ 3 := by
      rw [mul_pow]; exact Nat.mul_le_mul_right (k ^ 3) (Nat.pow_le_pow_right hd (by decide : 2 ≤ 3))
    have hd_le : d ≤ d * k := Nat.le_mul_of_pos_right d hk
    have hx3 : x ^ 3 = (d * k) ^ 3 + 3 * (d * k) ^ 2 + 3 * (d * k) + 1 := by dsimp only [x]; ring
    omega
  have hx3_le : x ^ 3 ≤ (2 ^ c) ^ 3 := Nat.pow_le_pow_left (le_of_lt hx_lt) 3
  have hpow_ge : 1024 * 2 ^ Hmax * 2 ^ c * (2 ^ c) ^ 3 ≤ qK K ^ r0 := by
    have h1 : 1024 * 2 ^ Hmax * 2 ^ c * (2 ^ c) ^ 3 = 2 ^ (4 * c + Hmax + 10) := by
      have : (2 ^ c) ^ 3 = 2 ^ (3 * c) := by rw [← pow_mul, mul_comm]
      rw [this, show (1024 : ℕ) = 2 ^ 10 by decide]
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    rw [h1]
    calc 2 ^ (4 * c + Hmax + 10) ≤ 2 ^ r0 := Nat.pow_le_pow_right (by decide) hr0_ge
      _ ≤ qK K ^ r0 := Nat.pow_le_pow_left (two_le_qK (K := K)) r0
  have hstrict : 2 * r0 * (d ^ 2 * k ^ 3 + d) < qK K ^ r0 := by
    calc 2 * r0 * (d ^ 2 * k ^ 3 + d)
        ≤ 2 * r0 * (2 ^ c) ^ 3 := Nat.mul_le_mul_left _ (hdk_le.trans hx3_le)
      _ < (1024 * 2 ^ Hmax * 2 ^ c) * (2 ^ c) ^ 3 :=
          Nat.mul_lt_mul_of_pos_right hr0_small (by positivity)
      _ ≤ qK K ^ r0 := hpow_ge
  have hlow := Iq_lower_bound (K := K) hr0_pos
  have hmul_lt : 2 * r0 * (d ^ 2 * k ^ 3 + d) < 2 * r0 * Iq K r0 := by
    calc 2 * r0 * (d ^ 2 * k ^ 3 + d) < qK K ^ r0 := hstrict
      _ ≤ 2 * (r0 * Iq K r0) := hlow
      _ = 2 * r0 * Iq K r0 := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

set_option maxHeartbeats 4000000 in
private theorem axisD_ne_zero_of_deg_lt {π G : K[X]} (hπi : Irreducible π)
    (hG0 : G ≠ 0) (hGdeg : G.natDegree < π.natDegree) : axisD π G ≠ 0 := by
  intro h0
  have hid := axis_frob_identity π G
  rw [h0, zero_pow (by decide), mul_zero, add_zero] at hid
  have hPr : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπi
  have hπE : π ∣ axisE π G := hPr.dvd_of_dvd_pow ⟨G, hid.symm⟩
  obtain ⟨Q, hQ⟩ := hπE
  have hπG : π ∣ G := by
    refine ⟨Q ^ 2, ?_⟩
    apply mul_left_cancel₀ hπi.ne_zero
    rw [hid, hQ]; ring
  have hle := Polynomial.natDegree_le_of_dvd hπG hG0
  omega

set_option maxHeartbeats 4000000 in
theorem axis3x3Det_swap12 (π₁ π₂ π₃ h₁ h₂ h₃ : K[X]) :
    axis3x3Det π₂ π₁ π₃ h₂ h₁ h₃ = axis3x3Det π₁ π₂ π₃ h₁ h₂ h₃ := by
  rw [axis3x3Det_eq_linear_comb π₂ π₁ π₃ 0 h₂ h₁ h₃,
    axis3x3Det_eq_linear_comb π₁ π₂ π₃ 0 h₁ h₂ h₃]
  simp only [zero_add, axisDet_symm π₂ π₁, axisDet_symm π₁ π₃, axisDet_symm π₂ π₃]
  ring

set_option maxHeartbeats 4000000 in
theorem axis3x3Det_swap13 (π₁ π₂ π₃ h₁ h₂ h₃ : K[X]) :
    axis3x3Det π₃ π₂ π₁ h₃ h₂ h₁ = axis3x3Det π₁ π₂ π₃ h₁ h₂ h₃ := by
  rw [axis3x3Det_eq_linear_comb π₃ π₂ π₁ 0 h₃ h₂ h₁,
    axis3x3Det_eq_linear_comb π₁ π₂ π₃ 0 h₁ h₂ h₃]
  simp only [zero_add, axisDet_symm π₃ π₁, axisDet_symm π₂ π₁, axisDet_symm π₃ π₂]
  ring

set_option maxHeartbeats 4000000 in
theorem axis3x3Det_swap23 (π₁ π₂ π₃ h₁ h₂ h₃ : K[X]) :
    axis3x3Det π₁ π₃ π₂ h₁ h₃ h₂ = axis3x3Det π₁ π₂ π₃ h₁ h₂ h₃ := by
  rw [axis3x3Det_eq_linear_comb π₁ π₃ π₂ 0 h₁ h₃ h₂,
    axis3x3Det_eq_linear_comb π₁ π₂ π₃ 0 h₁ h₂ h₃]
  simp only [zero_add, axisDet_symm π₃ π₂]
  ring

set_option maxHeartbeats 4000000 in
private theorem axis3x3Det_unique_bad_irred {π₁ π₂ h₁ h₂ h₃ : K[X]}
    (h1m : π₁.Monic) (h1i : Irreducible π₁) (h2m : π₂.Monic) (h2i : Irreducible π₂)
    (h12 : π₁ ≠ π₂) (h13_ne : h₃ ≠ h₁)
    (h13_deg : (h₃ + h₁).natDegree < π₁.natDegree)
    {p q : K[X]} (hpm : p.Monic) (hpi : Irreducible p) (hqm : q.Monic) (hqi : Irreducible q)
    (hp0 : axis3x3Det π₁ π₂ p h₁ h₂ h₃ = 0)
    (hq0 : axis3x3Det π₁ π₂ q h₁ h₂ h₃ = 0) : p = q := by
  set A : K[X] := axisDet π₁ π₂ * split1K (h₃ + h₁) + split1K π₁ * axisD π₂ (h₂ + h₁)
  set B : K[X] := axisDet π₁ π₂ * split0K (h₃ + h₁) + split0K π₁ * axisD π₂ (h₂ + h₁)
  have hlin : ∀ π : K[X], axis3x3Det π₁ π₂ π h₁ h₂ h₃ = A * split0K π + B * split1K π := fun π => by
    unfold axis3x3Det axisDet; rw [axisD_eq π (h₃ + h₁)]; dsimp only [A, B]; unfold axisDet; ring
  have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
    by_contra hboth; push Not at hboth
    have htwo : (2 : K[X]) = 0 := two_eq_zero_polyK
    have hcomb : split0K π₁ * A + split1K π₁ * B = axisDet π₁ π₂ * axisD π₁ (h₃ + h₁) := by
      dsimp only [A, B]; rw [axisD_eq π₁ (h₃ + h₁)]
      calc split0K π₁ * (axisDet π₁ π₂ * split1K (h₃ + h₁) + split1K π₁ * axisD π₂ (h₂ + h₁)) +
            split1K π₁ * (axisDet π₁ π₂ * split0K (h₃ + h₁) + split0K π₁ * axisD π₂ (h₂ + h₁))
          = axisDet π₁ π₂ * (split0K π₁ * split1K (h₃ + h₁) + split1K π₁ * split0K (h₃ + h₁)) +
            (2 : K[X]) * (split0K π₁ * split1K π₁ * axisD π₂ (h₂ + h₁)) := by ring
        _ = axisDet π₁ π₂ * (split0K π₁ * split1K (h₃ + h₁) + split1K π₁ * split0K (h₃ + h₁)) := by
            rw [htwo, zero_mul, add_zero]
    rw [hboth.1, hboth.2, mul_zero, mul_zero, add_zero] at hcomb
    have hdet_ne : axisDet π₁ π₂ ≠ 0 := axisDet_ne_zero_of_monic_irred_ne h1m h1i h2m h2i h12
    have hG0 : h₃ + h₁ ≠ 0 := fun h0 => h13_ne (add_eq_zero_iff_eq_polyK.mp h0)
    have hD_ne : axisD π₁ (h₃ + h₁) ≠ 0 := axisD_ne_zero_of_deg_lt h1i hG0 h13_deg
    exact mul_ne_zero hdet_ne hD_ne hcomb.symm
  rw [hlin p] at hp0; rw [hlin q] at hq0
  have hdet_zero : axisDet p q = 0 := by
    have htwo : (2 : K[X]) = 0 := two_eq_zero_polyK
    rcases hAB_ne with hA | hB
    · apply mul_left_cancel₀ hA; rw [mul_zero]
      unfold axisDet
      linear_combination split1K q * hp0 + split1K p * hq0 -
        (B * split1K p * split1K q) * htwo
    · apply mul_left_cancel₀ hB; rw [mul_zero]
      unfold axisDet
      linear_combination split0K q * hp0 + split0K p * hq0 -
        (A * split0K p * split0K q) * htwo
  by_contra hne
  exact axisDet_ne_zero_of_monic_irred_ne hpm hpi hqm hqi hne hdet_zero

set_option maxHeartbeats 4000000 in
theorem exists_generic_directions {d k Hmax : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (h : Fin k → K[X]) (hinj : Function.Injective h)
    (hdeg : ∀ i, (h i).natDegree ≤ Hmax) (isEvenN : Bool) :
    ∃ π : Fin d → K[X],
      (∀ j, (π j).Monic ∧ Irreducible (π j) ∧ (π j).natDegree = r0Target d k Hmax isEvenN) ∧
      Function.Injective π ∧
      (∀ a b : Fin d, a ≠ b → axisDet (π a) (π b) ≠ 0) ∧
      (∀ a b c : Fin d, a ≠ b → a ≠ c → b ≠ c →
        ∀ ia ib ic : Fin k, ia ≠ ib → ia ≠ ic → ib ≠ ic →
          axis3x3Det (π a) (π b) (π c) (h ia) (h ib) (h ic) ≠ 0) := by
  set r0 := r0Target d k Hmax isEvenN
  set Pset := monicIrredFinsetK K r0
  have hcard : d ^ 2 * k ^ 3 + d < Pset.card := card_monicIrred_r0Target_gt (K := K) hd hk isEvenN
  have hHr0 : Hmax < r0 := Hmax_lt_r0Target d k Hmax isEvenN
  have hstep : ∀ m : ℕ, m ≤ d →
      ∃ π : Fin m → K[X],
        (∀ j, π j ∈ Pset) ∧
        Function.Injective π ∧
        (∀ a b c : Fin m, a ≠ b → a ≠ c → b ≠ c →
          ∀ ia ib ic : Fin k, ia ≠ ib → ia ≠ ic → ib ≠ ic →
            axis3x3Det (π a) (π b) (π c) (h ia) (h ib) (h ic) ≠ 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
    | succ m ih =>
      intro hmd
      obtain ⟨π, hπmem, hπinj, hπ3⟩ := ih (by omega)
      let Sused : Finset K[X] := univ.image π
      let Idx := Fin m × Fin m × Fin k × Fin k × Fin k
      let Sbad3 : Finset K[X] := (univ : Finset Idx).biUnion (fun t =>
        let (a, b, ia, ib, ic) := t
        if a ≠ b ∧ ia ≠ ib ∧ ia ≠ ic ∧ ib ≠ ic then
          Pset.filter (fun p => axis3x3Det (π a) (π b) p (h ia) (h ib) (h ic) = 0)
        else ∅)
      have hused_le : Sused.card ≤ m := (Finset.card_image_le).trans (by simp)
      have hbad3_le : Sbad3.card ≤ m ^ 2 * k ^ 3 := by
        refine Finset.card_biUnion_le.trans ?_
        have hterm : ∀ t : Idx, (let (a, b, ia, ib, ic) := t
            if a ≠ b ∧ ia ≠ ib ∧ ia ≠ ic ∧ ib ≠ ic then
              Pset.filter (fun p => axis3x3Det (π a) (π b) p (h ia) (h ib) (h ic) = 0)
            else ∅).card ≤ 1 := by
          rintro ⟨a, b, ia, ib, ic⟩; dsimp only
          split_ifs with hc
          · obtain ⟨hab, _, hiac, _⟩ := hc
            refine Finset.card_le_one.mpr (fun p hp q hq => ?_)
            have hpm := mem_monicIrredFinsetK.mp (Finset.mem_filter.mp hp).1
            have hqm := mem_monicIrredFinsetK.mp (Finset.mem_filter.mp hq).1
            have ha := mem_monicIrredFinsetK.mp (hπmem a)
            have hb := mem_monicIrredFinsetK.mp (hπmem b)
            have hdeg13 : (h ic + h ia).natDegree < (π a).natDegree := by
              calc (h ic + h ia).natDegree
                  ≤ max (h ic).natDegree (h ia).natDegree := Polynomial.natDegree_add_le _ _
                _ ≤ Hmax := max_le (hdeg ic) (hdeg ia)
                _ < r0 := hHr0
                _ = (π a).natDegree := ha.2.1.symm
            exact axis3x3Det_unique_bad_irred ha.1 ha.2.2 hb.1 hb.2.2
              (fun heq => hab (hπinj heq)) (fun heq => hiac (hinj heq).symm) hdeg13
              hpm.1 hpm.2.2 hqm.1 hqm.2.2 (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
          · simp
        calc _ ≤ ∑ _t : Idx, 1 := Finset.sum_le_sum (fun t _ => hterm t)
          _ = Fintype.card Idx := by simp
          _ = m ^ 2 * k ^ 3 := by
              simp only [Idx, Fintype.card_prod, Fintype.card_fin]; ring
      have hforb_lt : (Sused ∪ Sbad3).card < Pset.card := by
        have h1 : (Sused ∪ Sbad3).card ≤ m + m ^ 2 * k ^ 3 :=
          (Finset.card_union_le Sused Sbad3).trans (Nat.add_le_add hused_le hbad3_le)
        have hm_le : m ≤ d := by omega
        have h2 : m ^ 2 * k ^ 3 ≤ d ^ 2 * k ^ 3 :=
          Nat.mul_le_mul_right (k ^ 3) (Nat.pow_le_pow_left hm_le 2)
        omega
      obtain ⟨p_new, hp_mem, hp_nforb⟩ := Finset.exists_mem_notMem_of_card_lt_card hforb_lt
      have hp_nused : p_new ∉ Sused := fun hm => hp_nforb (Finset.mem_union_left _ hm)
      have hp_nbad3 : p_new ∉ Sbad3 := fun hm => hp_nforb (Finset.mem_union_right _ hm)
      let π' : Fin (m + 1) → K[X] := Fin.snoc π p_new
      have hπ'_mem : ∀ j : Fin (m + 1), π' j ∈ Pset :=
        Fin.lastCases (by simpa [π'] using hp_mem) (fun j => by simpa [π'] using hπmem j)
      have hπ'_inj : Function.Injective π' := by
        intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun _ => rfl) (fun j' hij' => ?_) j
          exfalso; simp only [π', Fin.snoc_last, Fin.snoc_castSucc] at hij'
          exact hp_nused (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hij'.symm⟩)
        · refine Fin.lastCases (fun hij' => ?_) (fun j' hij' => ?_) j
          · exfalso; simp only [π', Fin.snoc_last, Fin.snoc_castSucc] at hij'
            exact hp_nused (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hij'⟩)
          · simp only [π', Fin.snoc_castSucc] at hij'
            exact congrArg Fin.castSucc (hπinj hij')
      have hlast_ne : ∀ (a b : Fin m), a ≠ b →
          ∀ (ia ib ic : Fin k), ia ≠ ib → ia ≠ ic → ib ≠ ic →
            axis3x3Det (π a) (π b) p_new (h ia) (h ib) (h ic) ≠ 0 := by
        intro a b hab ia ib ic h12 h13 h23 h0
        apply hp_nbad3
        refine Finset.mem_biUnion.mpr ⟨(a, b, ia, ib, ic), Finset.mem_univ _, ?_⟩
        dsimp only; rw [ite_eq_left ⟨hab, h12, h13, h23⟩]
        exact Finset.mem_filter.mpr ⟨hp_mem, h0⟩
      refine ⟨π', hπ'_mem, hπ'_inj, fun a b c => ?_⟩
      refine Fin.lastCases ?_ (fun a' => ?_) a
      · refine Fin.lastCases (fun hab => absurd rfl hab) (fun b' => ?_) b
        refine Fin.lastCases (fun _ hac => absurd rfl hac) (fun c' _ _ hbc ia ib ic h12 h13 h23 => ?_) c
        have hbc' : b' ≠ c' := fun heq => hbc (congrArg Fin.castSucc heq)
        simp only [π', Fin.snoc_last, Fin.snoc_castSucc]
        rw [← axis3x3Det_swap13 p_new (π b') (π c') (h ia) (h ib) (h ic)]
        exact hlast_ne c' b' hbc'.symm ic ib ia h23.symm h13.symm h12.symm
      · refine Fin.lastCases ?_ (fun b' => ?_) b
        · refine Fin.lastCases (fun _ _ hbc => absurd rfl hbc) (fun c' _ hac _ ia ib ic h12 h13 h23 => ?_) c
          have hac' : a' ≠ c' := fun heq => hac (congrArg Fin.castSucc heq)
          simp only [π', Fin.snoc_last, Fin.snoc_castSucc]
          rw [← axis3x3Det_swap23 (π a') p_new (π c') (h ia) (h ib) (h ic)]
          exact hlast_ne a' c' hac' ia ic ib h13 h12 h23.symm
        · refine Fin.lastCases ?_ (fun c' hab hac hbc ia ib ic h12 h13 h23 => ?_) c
          · intro hab _ _ ia ib ic h12 h13 h23
            have hab' : a' ≠ b' := fun heq => hab (congrArg Fin.castSucc heq)
            simp only [π', Fin.snoc_last, Fin.snoc_castSucc]
            exact hlast_ne a' b' hab' ia ib ic h12 h13 h23
          · have hab' : a' ≠ b' := fun heq => hab (congrArg Fin.castSucc heq)
            have hac' : a' ≠ c' := fun heq => hac (congrArg Fin.castSucc heq)
            have hbc' : b' ≠ c' := fun heq => hbc (congrArg Fin.castSucc heq)
            simp only [π', Fin.snoc_castSucc]
            exact hπ3 a' b' c' hab' hac' hbc' ia ib ic h12 h13 h23
  obtain ⟨π, hπmem, hπinj, hπ3⟩ := hstep d le_rfl
  refine ⟨π, fun j => ?_, hπinj, fun a b hab => ?_, hπ3⟩
  · have hm := mem_monicIrredFinsetK.mp (hπmem j)
    exact ⟨hm.1, hm.2.2, hm.2.1⟩
  · have ha := mem_monicIrredFinsetK.mp (hπmem a)
    have hb := mem_monicIrredFinsetK.mp (hπmem b)
    exact axisDet_ne_zero_of_monic_irred_ne ha.1 ha.2.2 hb.1 hb.2.2 (fun heq => hab (hπinj heq))

set_option maxHeartbeats 4000000 in
theorem sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s₁ ∩ s₂, 0 ≤ f x) :
    (∑ x ∈ s₁ ∪ s₂, f x) ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have hu := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg hf
  linarith

set_option maxHeartbeats 4000000 in
theorem Iq_exact_lower_bound {j : ℕ} (hj : 1 ≤ j) :
    qK K ^ j ≤ j * Iq K j + qK K ^ (j / 2 + 1) := by
  have hq : 2 ≤ qK K := two_le_qK (K := K)
  have hsum := sum_divisors_mul_Iq_eq_pow (K := K) j hj
  have hself : j ∈ Nat.divisors j := Nat.mem_divisors_self j (by omega)
  have hsplit : qK K ^ j = j * Iq K j + ∑ k ∈ (Nat.divisors j).erase j, k * Iq K k := by
    rw [← hsum, ← Finset.add_sum_erase (Nat.divisors j) (fun k => k * Iq K k) hself]
  have hrest_le : (∑ k ∈ (Nat.divisors j).erase j, k * Iq K k) ≤ ∑ k ∈ Finset.Icc 1 (j / 2), qK K ^ k := by
    have hsub : (Nat.divisors j).erase j ⊆ Finset.Icc 1 (j / 2) := by
      intro k hk
      obtain ⟨hne, hkj⟩ := Finset.mem_erase.mp hk
      obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hkj
      have hkpos : 1 ≤ k := Nat.pos_of_dvd_of_pos hdvd (by omega)
      obtain ⟨t, ht⟩ := hdvd
      have ht2 : 2 ≤ t := by
        by_contra hlt; interval_cases t
        · omega
        · simp at ht; exact hne ht.symm
      exact Finset.mem_Icc.mpr ⟨hkpos, by rw [ht]; exact (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)⟩
    calc ∑ k ∈ (Nat.divisors j).erase j, k * Iq K k
        ≤ ∑ k ∈ (Nat.divisors j).erase j, qK K ^ k := Finset.sum_le_sum (fun k hk =>
          Iq_upper_bound (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_erase.mp hk).2).1 (by omega)))
      _ ≤ ∑ k ∈ Finset.Icc 1 (j / 2), qK K ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hgeom : ∀ N : ℕ, (qK K - 1) * ∑ k ∈ Finset.Icc 1 N, qK K ^ k ≤ qK K ^ (N + 1) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add]
      have hstep : (qK K - 1) * qK K ^ (N + 1) + qK K ^ (N + 1) = qK K ^ (N + 2) := by
        zify [show 1 ≤ qK K by omega]; rw [pow_succ]; ring
      have hadd := Nat.add_le_add_left ih ((qK K - 1) * qK K ^ (N + 1))
      rw [hstep] at hadd; exact hadd
  have hq1 : 1 ≤ qK K - 1 := by omega
  have hbound : ∑ k ∈ Finset.Icc 1 (j / 2), qK K ^ k ≤ qK K ^ (j / 2 + 1) :=
    le_trans (Nat.le_mul_of_pos_left _ hq1) (hgeom (j / 2))
  omega

set_option maxHeartbeats 4000000 in
theorem sum_inv_Icc_ge_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) ≤ ∑ j ∈ Finset.Icc a b, (1 : ℝ) / (j : ℝ) := by
  have hstep : ∀ j : ℕ, 1 ≤ j → Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) ≤ (1 : ℝ) / (j : ℝ) := by
    intro j hj
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hdiv : ((j + 1 : ℕ) : ℝ) / (j : ℝ) = 1 + 1 / (j : ℝ) := by push_cast; field_simp
    rw [← Real.log_div (by positivity) hjpos.ne', hdiv]
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (j : ℝ))]
  have htele : ∀ n : ℕ, a ≤ n →
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (a : ℝ) ≤ ∑ j ∈ Finset.Icc a n, (1 : ℝ) / (j : ℝ) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro han
      by_cases heq : a = n + 1
      · rw [heq, Finset.Icc_self, Finset.sum_singleton]
        exact hstep (n + 1) (by omega)
      · have han' : a ≤ n := by omega
        have hIcc : Finset.Icc a (n + 1) = insert (n + 1) (Finset.Icc a n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        linarith [ih han', hstep (n + 1) (by omega)]
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  rw [Real.log_div (by positivity) hapos.ne']
  exact htele b hab

set_option maxHeartbeats 4000000 in
theorem sum_inv_Icc_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, (1 : ℝ) / (j : ℝ) ≤ Real.log ((b : ℝ) / (a : ℝ)) + 1 / (a : ℝ) := by
  have hstep : ∀ j : ℕ, 2 ≤ j → (1 : ℝ) / (j : ℝ) ≤ Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ) := by
    intro j hj
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hj1pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
    have hdiv : ((j - 1 : ℕ) : ℝ) / (j : ℝ) = 1 - 1 / (j : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ j)]; push_cast; field_simp
    have hlog := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) / (j : ℝ))
    rw [Real.log_div hj1pos.ne' hjpos.ne', hdiv] at hlog
    linarith
  have htele : ∀ n : ℕ, a ≤ n →
      ∑ j ∈ Finset.Icc a n, (1 : ℝ) / (j : ℝ) ≤ Real.log (n : ℝ) - Real.log (a : ℝ) + 1 / (a : ℝ) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro han
      by_cases heq : a = n + 1
      · rw [heq, Finset.Icc_self, Finset.sum_singleton]; linarith
      · have han' : a ≤ n := by omega
        have hIcc : Finset.Icc a (n + 1) = insert (n + 1) (Finset.Icc a n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hst := hstep (n + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hst
        linarith [ih han']
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  rw [Real.log_div hbpos.ne' hapos.ne']
  exact htele b hab

set_option maxHeartbeats 4000000 in
theorem sum_Iq_div_qpow_ge {jMin z : ℕ} (hj : 1 ≤ jMin) (hz : jMin ≤ z) :
    Real.log (((z + 1 : ℕ) : ℝ) / (jMin : ℝ)) - 4 ≤
      ∑ j ∈ Finset.Icc jMin z, (Iq K j : ℝ) / (qK K : ℝ) ^ j := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hq2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  let err : ℕ → ℝ := fun j => if j ≤ 2 then 1 / (j : ℝ) else (1 / 2 : ℝ) ^ ((j - 1) / 2)
  have hpt : ∀ j ∈ Finset.Icc jMin z,
      (1 : ℝ) / (j : ℝ) - err j ≤ (Iq K j : ℝ) / (qK K : ℝ) ^ j := by
    intro j hjmem
    have hj1 : 1 ≤ j := le_trans hj (Finset.mem_Icc.mp hjmem).1
    dsimp only [err]
    split_ifs with hj2
    · rw [sub_self]; positivity
    · have hj3 : 3 ≤ j := by omega
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hlow : (qK K : ℝ) ^ j ≤ (j : ℝ) * (Iq K j : ℝ) + (qK K : ℝ) ^ (j / 2 + 1) := by
        exact_mod_cast Iq_exact_lower_bound (K := K) hj1
      have hdiv_ge : (1 : ℝ) / (j : ℝ) - (qK K : ℝ) ^ (j / 2 + 1) / ((j : ℝ) * (qK K : ℝ) ^ j) ≤
          (Iq K j : ℝ) / (qK K : ℝ) ^ j := by
        have hden : (0 : ℝ) < (j : ℝ) * (qK K : ℝ) ^ j := by positivity
        have hlhs : ((1 : ℝ) / (j : ℝ) - (qK K : ℝ) ^ (j / 2 + 1) / ((j : ℝ) * (qK K : ℝ) ^ j)) *
            ((j : ℝ) * (qK K : ℝ) ^ j) = (qK K : ℝ) ^ j - (qK K : ℝ) ^ (j / 2 + 1) := by
          field_simp [hjpos.ne', (pow_ne_zero j hqpos.ne')]
        have hrhs : ((Iq K j : ℝ) / (qK K : ℝ) ^ j) * ((j : ℝ) * (qK K : ℝ) ^ j) =
            (j : ℝ) * (Iq K j : ℝ) := by
          field_simp [pow_ne_zero j hqpos.ne']
        nlinarith
      refine le_trans ?_ hdiv_ge
      refine sub_le_sub_left ?_ _
      have hexp : j / 2 + 1 + (j - 1) / 2 = j := by omega
      have hpow : (qK K : ℝ) ^ j = (qK K : ℝ) ^ (j / 2 + 1) * (qK K : ℝ) ^ ((j - 1) / 2) := by
        rw [← pow_add, hexp]
      have h1 : (qK K : ℝ) ^ (j / 2 + 1) / ((j : ℝ) * (qK K : ℝ) ^ j) =
          1 / ((j : ℝ) * (qK K : ℝ) ^ ((j - 1) / 2)) := by
        rw [hpow]; field_simp [pow_ne_zero _ hqpos.ne']
      rw [h1, one_div_pow]
      have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have h2pow : (2 : ℝ) ^ ((j - 1) / 2) ≤ (qK K : ℝ) ^ ((j - 1) / 2) :=
        pow_le_pow_left₀ (by norm_num) hq2 _
      exact one_div_le_one_div_of_le (by positivity)
        (by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ ((j - 1) / 2) by positivity])
  have herr_sum : ∑ j ∈ Finset.Icc 1 z, err j ≤ 4 := by
    have hsplit : ∑ j ∈ Finset.Icc 1 z, err j ≤ (1 + 1 / 2 : ℝ) + ∑ j ∈ Finset.Icc 3 z, (1 / 2 : ℝ) ^ ((j - 1) / 2) := by
      have hsub : Finset.Icc 1 z ⊆ ({1, 2} : Finset ℕ) ∪ Finset.Icc 3 z := by
        intro j hj; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
        omega
      calc ∑ j ∈ Finset.Icc 1 z, err j
          ≤ ∑ j ∈ ({1, 2} : Finset ℕ) ∪ Finset.Icc 3 z, err j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by dsimp only [err]; split_ifs <;> positivity)
        _ ≤ (∑ j ∈ ({1, 2} : Finset ℕ), err j) + ∑ j ∈ Finset.Icc 3 z, err j :=
            sum_union_le_of_nonneg (fun j _ => by dsimp only [err]; split_ifs <;> positivity)
        _ = (1 + 1 / 2 : ℝ) + ∑ j ∈ Finset.Icc 3 z, (1 / 2 : ℝ) ^ ((j - 1) / 2) := by
            rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
            have h12 : err 1 + err 2 = 1 + 1 / 2 := by dsimp only [err]; norm_num
            rw [h12]; congr 1
            refine Finset.sum_congr rfl (fun j hj => ?_)
            have hj3 := (Finset.mem_Icc.mp hj).1
            dsimp only [err]; rw [ite_eq_right (by omega)]
    have htail : ∑ j ∈ Finset.Icc 3 z, (1 / 2 : ℝ) ^ ((j - 1) / 2) ≤ 2 := by
      have hcov : ∑ j ∈ Finset.Icc 3 z, (1 / 2 : ℝ) ^ ((j - 1) / 2) ≤
          ∑ k ∈ Finset.Icc 1 z, (2 : ℝ) * (1 / 2 : ℝ) ^ k := by
        have hmaps : ∀ j ∈ Finset.Icc 3 z, (j - 1) / 2 ∈ Finset.Icc 1 z := fun j hj => by
          have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_le_sum (fun k _ => ?_)
        have hfib_sub : (Finset.Icc 3 z).filter (fun j => (j - 1) / 2 = k) ⊆ {2 * k + 1, 2 * k + 2} := by
          intro j hj
          have h0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
          have h1 := (Finset.mem_filter.mp hj).2
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        calc ∑ j ∈ (Finset.Icc 3 z).filter (fun j => (j - 1) / 2 = k), (1 / 2 : ℝ) ^ ((j - 1) / 2)
            = (((Finset.Icc 3 z).filter (fun j => (j - 1) / 2 = k)).card : ℝ) * (1 / 2 : ℝ) ^ k := by
              rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
                Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (1 / 2 : ℝ) ^ k := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hc : ((Finset.Icc 3 z).filter (fun j => (j - 1) / 2 = k)).card ≤ 2 :=
                (Finset.card_le_card hfib_sub).trans Finset.card_le_two
              exact_mod_cast hc
      have hgeom : ∑ k ∈ Finset.Icc 1 z, (2 : ℝ) * (1 / 2 : ℝ) ^ k ≤ 2 := by
        rw [← Finset.mul_sum]
        have h1 : ∑ k ∈ Finset.Icc 1 z, (1 / 2 : ℝ) ^ k ≤ 1 := by
          by_cases hz1 : 1 ≤ z
          · have hsh : ∑ k ∈ Finset.Icc 1 z, (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) * ∑ i ∈ Finset.range z, (1 / 2 : ℝ) ^ i := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun k _ => k - 1)
                (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega))
                (fun k₁ h1 k₂ h2 heq => by have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega)
                (fun i hi => ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
                (fun k hk => by rw [← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1])
            rw [hsh, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ z := by positivity
            rw [show (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ z - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ z by ring]
            linarith
          · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
        linarith
      exact hcov.trans hgeom
    linarith
  have herr_sub : ∑ j ∈ Finset.Icc jMin z, err j ≤ 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_left hj) (fun j _ _ => by dsimp only [err]; split_ifs <;> positivity)).trans herr_sum
  have hsum_le := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib] at hsum_le
  linarith [sum_inv_Icc_ge_log hj hz]

set_option maxHeartbeats 4000000 in
theorem sum_Iq_div_qpow_sq_le {jMin z : ℕ} (hj : 1 ≤ jMin) :
    ∑ j ∈ Finset.Icc jMin z, (Iq K j : ℝ) / ((qK K : ℝ) ^ j) ^ 2 ≤
      2 / ((jMin : ℝ) * (qK K : ℝ) ^ jMin) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hq2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hjpos : (0 : ℝ) < (jMin : ℝ) := by exact_mod_cast (by omega : 0 < jMin)
  have hpt : ∀ j ∈ Finset.Icc jMin z,
      (Iq K j : ℝ) / ((qK K : ℝ) ^ j) ^ 2 ≤ (1 / (jMin : ℝ)) * ((qK K : ℝ)⁻¹) ^ j := by
    intro j hjmem
    have hj_ge : jMin ≤ j := (Finset.mem_Icc.mp hjmem).1
    have hj1 : 1 ≤ j := le_trans hj hj_ge
    have hup : (j : ℝ) * (Iq K j : ℝ) ≤ (qK K : ℝ) ^ j := by exact_mod_cast Iq_upper_bound (K := K) hj1
    have hjR : (jMin : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge
    have hup' : (jMin : ℝ) * (Iq K j : ℝ) ≤ (qK K : ℝ) ^ j :=
      (mul_le_mul_of_nonneg_right hjR (Nat.cast_nonneg _)).trans hup
    rw [show (1 / (jMin : ℝ)) * ((qK K : ℝ)⁻¹) ^ j = 1 / ((jMin : ℝ) * (qK K : ℝ) ^ j) by rw [inv_pow]; field_simp,
      sq, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (Iq K j : ℝ) * ((jMin : ℝ) * (qK K : ℝ) ^ j) = ((jMin : ℝ) * (Iq K j : ℝ)) * (qK K : ℝ) ^ j := by ring
    rw [h1, one_mul]
    exact mul_le_mul_of_nonneg_right hup' (by positivity)
  calc ∑ j ∈ Finset.Icc jMin z, (Iq K j : ℝ) / ((qK K : ℝ) ^ j) ^ 2
      ≤ ∑ j ∈ Finset.Icc jMin z, (1 / (jMin : ℝ)) * ((qK K : ℝ)⁻¹) ^ j := Finset.sum_le_sum hpt
    _ = (1 / (jMin : ℝ)) * ∑ j ∈ Finset.Icc jMin z, ((qK K : ℝ)⁻¹) ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / (jMin : ℝ)) * (2 * ((qK K : ℝ)⁻¹) ^ jMin) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases hle : jMin ≤ z
        · have hsh : ∑ j ∈ Finset.Icc jMin z, ((qK K : ℝ)⁻¹) ^ j =
              ((qK K : ℝ)⁻¹) ^ jMin * ∑ i ∈ Finset.range (z - jMin + 1), ((qK K : ℝ)⁻¹) ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun j _ => j - jMin)
              (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).1; have := (Finset.mem_Icc.mp hj).2; omega))
              (fun j₁ h1 j₂ h2 heq => by have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega)
              (fun i hi => ⟨i + jMin, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
              (fun j hj => by rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hj).1])
          rw [hsh]
          have hinv_le : (qK K : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hqpos (by norm_num)]; linarith
          have hgeom : ∑ i ∈ Finset.range (z - jMin + 1), ((qK K : ℝ)⁻¹) ^ i ≤ 2 := by
            calc _ ≤ ∑ i ∈ Finset.range (z - jMin + 1), (1 / 2 : ℝ) ^ i :=
                  Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (by positivity) hinv_le i)
              _ = ((1 / 2 : ℝ) ^ (z - jMin + 1) - 1) / (1 / 2 - 1) :=
                  geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (z - jMin + 1)
              _ ≤ 2 := by
                  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (z - jMin + 1) := by positivity
                  rw [show ((1 / 2 : ℝ) ^ (z - jMin + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (z - jMin + 1) by ring]
                  linarith
          nlinarith [pow_nonneg (inv_nonneg.mpr hqpos.le) jMin]
        · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]; positivity
    _ = 2 / ((jMin : ℝ) * (qK K : ℝ) ^ jMin) := by rw [inv_pow]; field_simp

end SuperPolyChar2.Part32c

end Part32c1DirSelectionAndMertens

-- Adapted for this bundle from SuperPolyChar2.Part52LocalDensity. See entry for licenses and changes.
section Part52LocalDensity
namespace SuperPolyChar2.Part52LocalDensity

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32c Part52ProductEnvelope
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
noncomputable def primeBand (K : Type*) [Field K] [Fintype K] (a z : ℕ) : Finset K[X] :=
  (Icc a z).biUnion (monicIrredFinsetK K)

set_option maxHeartbeats 4000000 in
noncomputable def densityPrimes (h : K[X]) (z : ℕ) : Finset K[X] :=
  (primeBand K 1 z).filter (fun P => ¬ P∣h ∧ 4≤ qK K^P.natDegree)

set_option maxHeartbeats 4000000 in
noncomputable def densityProduct (h : K[X]) (z : ℕ) : ℝ :=
  ∏ P ∈ densityPrimes h z, (1-1/((qK K:ℝ)^P.natDegree-1))

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem band_sum (a z : ℕ) (f : ℕ→ℝ) :
    ∑ P ∈ primeBand K a z, f P.natDegree =
      ∑ j ∈ Icc a z, (Iq K j:ℝ)*f j := by
  classical
  unfold primeBand
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro j _
    rw [sum_congr rfl (fun P hP => congrArg f (mem_monicIrredFinsetK_iff.mp hP).2.2)]
    simp [Iq,nsmul_eq_mul]
  · intro i _ j _ hne
    apply disjoint_left.mpr
    intro P hi hj
    exact hne ((mem_monicIrredFinsetK_iff.mp hi).2.2.symm.trans
      (mem_monicIrredFinsetK_iff.mp hj).2.2)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem tail_subset {h : K[X]} (h0 : h≠0) (z : ℕ) :
    primeBand K (max 2 (h.natDegree+1)) z ⊆ densityPrimes h z := by
  intro P hp
  obtain ⟨j,hj,hpj⟩ := mem_biUnion.mp hp
  obtain ⟨_,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hpj
  have jlo := (mem_Icc.mp hj).1
  have jhi := (mem_Icc.mp hj).2
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨by omega,jhi⟩,hpj⟩,?_,?_⟩
  · intro hd
    have bad := natDegree_le_of_dvd hd h0
    exact (by omega : False)
  · rw [pd]
    have q2 : 2≤ qK K := Fintype.one_lt_card
    calc
      4 = 2^2 := by decide
      _ ≤ qK K^2 := Nat.pow_le_pow_left q2 2
      _ ≤ qK K^j := Nat.pow_le_pow_right (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem density_bounds {h : K[X]} (h0 : h≠0) {z : ℕ}
    (hz : max 2 (h.natDegree+1)≤ z) :
    Real.exp (-(Real.log ((max 2 (h.natDegree+1):ℕ):ℝ)+16))/(z:ℝ) ≤ densityProduct h z ∧
    densityProduct h z ≤ Real.exp (Real.log ((max 2 (h.natDegree+1):ℕ):ℝ)+8)/(z:ℝ) := by
  classical
  let a := max 2 (h.natDegree+1)
  let q : ℝ := qK K
  let x (P : K[X]) := (q^P.natDegree)⁻¹
  let S := densityPrimes h z
  let B : ℝ := Real.log (a:ℝ)+4
  have q2 : 2≤ q := qK_cast_ge_two
  have qp : 0< q := by linarith
  have ap : 1≤ a := by dsimp [a]; omega
  have zn : 1≤ z := ap.trans hz
  have zp : 0<(z:ℝ) := by exact_mod_cast zn
  have ax (P : K[X]) : 0≤ x P := by positivity
  have xbound (P) (hp : P∈ S) : x P≤1/4 := by
    have h : (4:ℝ)≤ q^P.natDegree := by
      dsimp only [q]
      exact_mod_cast (mem_filter.mp hp).2.2
    simpa only [x, one_div] using ((inv_le_inv₀ (pow_pos qp _) (by norm_num : (0:ℝ)<4)).mpr h)
  have L : Real.log (z:ℝ)-B ≤ ∑ P ∈ S,x P := by
    have h := Part32c.sum_Iq_div_qpow_ge (K:=K) ap hz
    have logle : Real.log (z:ℝ)≤ Real.log ((z+1:ℕ):ℝ) :=
      Real.log_le_log zp (by exact_mod_cast (Nat.le_succ z))
    have aa : (a:ℝ)≠0 := by positivity
    rw [Real.log_div (by positivity) aa] at h
    have lower : Real.log (z:ℝ)-B ≤
        ∑ j ∈ Icc a z, (Iq K j:ℝ)*(q^j)⁻¹ := by
      dsimp [B,q]
      simp only [div_eq_mul_inv] at h
      linarith only [logle,h]
    apply lower.trans
    rw [←band_sum]
    exact sum_le_sum_of_subset_of_nonneg (tail_subset h0 z) (fun _ _ _ => ax _)
  have H : (∑ P ∈ S,x P)≤ Real.log (z:ℝ)+B := by
    apply (sum_le_sum_of_subset_of_nonneg
      (show S⊆ primeBand K 1 z from filter_subset _ _) (fun _ _ _ => ax _)).trans
    change (∑ P ∈ primeBand K 1 z,(q^P.natDegree)⁻¹)≤_
    rw [band_sum (K:=K) 1 z (fun j => (q^j)⁻¹)]
    have harmonic := Part32c.sum_inv_Icc_le_log (show 1≤(1:ℕ) by decide) zn
    simp only [Nat.cast_one,div_one] at harmonic
    have leterm (j : ℕ) (hj : j∈ Icc 1 z) :
        (Iq K j:ℝ)*(q^j)⁻¹ ≤ 1/(j:ℝ) := by
      have jp := (mem_Icc.mp hj).1
      have jpos : 0<(j:ℝ) := by exact_mod_cast (show 0< j from jp)
      rw [←div_eq_mul_inv]
      apply (div_le_div_iff₀ (pow_pos qp _) jpos).mpr
      dsimp [q]
      rw [one_mul]
      exact_mod_cast (show Iq K j*j≤ qK K^j by simpa only [mul_comm] using Iq_upper_bound (K:=K) jp)
    have la : 0≤ Real.log (a:ℝ) := Real.log_nonneg (by exact_mod_cast ap)
    exact (sum_le_sum leterm).trans (harmonic.trans (by dsimp [B]; linarith))
  have Q : (∑ P ∈ S,(x P)^2)≤2 := by
    apply (sum_le_sum_of_subset_of_nonneg
      (show S⊆ primeBand K 1 z from filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
    change (∑ P ∈ primeBand K 1 z,((q^P.natDegree)⁻¹)^2)≤_
    rw [band_sum (K:=K) 1 z (fun j => ((q^j)⁻¹)^2)]
    have h := Part32c.sum_Iq_div_qpow_sq_le (K:=K) (z:=z) (show 1≤(1:ℕ) by decide)
    simp only [Nat.cast_one,one_mul,pow_one,div_eq_mul_inv,inv_pow] at h ⊢
    apply h.trans
    simpa only [div_eq_mul_inv] using (div_le_self (by norm_num : (0:ℝ)≤2) (by linarith : 1≤ q))
  have product := reduced_local_density_scale S x zp (fun P _ => ax P) xbound L H Q
  have eq (P : K[X]) (hp : P∈ S) : x P/(1-x P) = 1/(q^P.natDegree-1) := by
    have pos : 0< q^P.natDegree := pow_pos qp _
    have large : (4:ℝ)≤ q^P.natDegree := by
      dsimp only [q]
      exact_mod_cast (mem_filter.mp hp).2.2
    dsimp [x]
    field_simp [pos.ne',show q^P.natDegree-1≠0 by linarith]
  have he : (∏ P ∈ S, (1-x P/(1-x P))) = densityProduct h z := by
    apply prod_congr rfl
    intro P hp
    rw [eq P hp]
  rw [he] at product
  have lowEq : -(B+6*(2:ℝ))=-(Real.log (a:ℝ)+16) := by dsimp [B]; ring
  have upEq : B+2*(2:ℝ)=Real.log (a:ℝ)+8 := by dsimp [B]; ring
  rw [lowEq,upEq] at product
  exact product

set_option maxHeartbeats 4000000 in
theorem degree_bin_mass (h : K[X]) (z a b : ℕ) (a1 : 1≤ a) (ab : a≤ b) (ratio : b≤2*a) :
    (∑ P ∈ densityPrimes h z ∩ primeBand K a b,
      1/((qK K:ℝ)^P.natDegree-1)) ≤ (3:ℝ) := by
  classical
  let S := densityPrimes h z ∩ primeBand K a b
  let q : ℝ := qK K
  let x (P : K[X]) := (q^P.natDegree)⁻¹
  have q2 : 2≤ q := qK_cast_ge_two
  have qp : 0< q := by linarith
  have bound (P) (hp : P∈ S) : 1/(q^P.natDegree-1)≤(4/3:ℝ)*x P := by
    have big : (4:ℝ)≤ q^P.natDegree := by
      dsimp only [q]
      exact_mod_cast (mem_filter.mp (mem_inter.mp hp).1).2.2
    dsimp [x]
    rw [←one_div (q^P.natDegree), mul_one_div]
    apply (div_le_div_iff₀ (by linarith : 0< q^P.natDegree-1) (pow_pos qp _)).mpr
    nlinarith only [big]
  have harmon : (∑ j∈ Icc a b,(1:ℝ)/(j:ℝ)) ≤ 2 := by
    have H := Part32c.sum_inv_Icc_le_log a1 ab
    have ap : (0:ℝ)< a := by exact_mod_cast (show 0< a from a1)
    have bp : (0:ℝ)< b := by exact_mod_cast (show 0< b by omega)
    have r : (b:ℝ)/(a:ℝ) ≤ 2 := by
      apply (div_le_iff₀ ap).mpr
      exact_mod_cast ratio
    have log2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have l := Real.log_le_log (div_pos bp ap) r
    have ai : (1:ℝ)/(a:ℝ) ≤ 1 := (div_le_one ap).mpr (by exact_mod_cast a1)
    exact H.trans (by linarith only [log2,l,ai])
  have wb : (∑ P∈ primeBand K a b,x P)≤2 := by
    dsimp [x]
    rw [band_sum (K:=K) a b (fun j => (q^j)⁻¹)]
    apply le_trans _ harmon
    apply sum_le_sum
    intro j hj
    have jp := (mem_Icc.mp hj).1
    have jpos : 0<(j:ℝ) := by exact_mod_cast (show 0< j by omega)
    rw [←div_eq_mul_inv]
    apply (div_le_div_iff₀ (pow_pos qp _) jpos).mpr
    rw [one_mul]
    dsimp [q]
    have ub := Iq_upper_bound (K:=K) (by omega : 0< j)
    rw [mul_comm]
    exact_mod_cast ub
  calc
    _ ≤ ∑ P∈ S,(4/3:ℝ)*x P := sum_le_sum bound
    _ = (4/3:ℝ)*∑ P∈ S,x P := by rw [mul_sum]
    _ ≤ (4/3:ℝ)*2 := by
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => by dsimp [x]; positivity)).trans wb)
        (by norm_num)
    _ ≤ _ := by norm_num

end SuperPolyChar2.Part52LocalDensity

end Part52LocalDensity

-- Adapted for this bundle from SuperPolyChar2.Part46iSmallPrimeSieve. See entry for licenses and changes.
section Part46iSmallPrimeSieve
namespace SuperPolyChar2.Part46i

open Finset Polynomial GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part46a
open scoped Classical
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
private theorem partial_binomial (v l : ℕ) :
    ∑ j ∈ range (l+1), (-1:ℝ)^j * (v+1).choose j = (-1:ℝ)^l * v.choose l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

set_option maxHeartbeats 4000000 in
private theorem count_remainder (v k : ℕ) :
    |(if v=0 then (1:ℝ) else 0) -
      ∑ j ∈ range k, (-1:ℝ)^j * v.choose j| ≤ v.choose k := by
  cases k with
  | zero => split <;> simp [*]
  | succ l =>
    cases v with
    | zero =>
      simp only [ite_true,Nat.choose_zero_succ, Nat.cast_zero]
      rw [sum_range_succ']
      simp
    | succ v =>
      simp only [Nat.succ_ne_zero, ite_false,zero_sub,abs_neg]
      rw [partial_binomial,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
        abs_of_nonneg (Nat.cast_nonneg _),Nat.choose_succ_succ,Nat.cast_add]
      exact le_add_of_nonneg_right (by positivity)

set_option maxHeartbeats 4000000 in
private theorem binom_lower (x y : ℝ) (hx : 0≤ x) (hy : 0≤ y) (m : ℕ) :
    x^(m+1)+(m+1)*y*x^m ≤ (x+y)^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    rw [pow_succ (x+y) (m+1)]
    apply le_trans _ h
    push_cast
    rw [pow_succ x m]
    simp only [pow_succ]
    nlinarith only [show 0 ≤ ((m:ℝ)+1)*y^2*x^m by positivity]

set_option maxHeartbeats 4000000 in
theorem subset_moment {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0≤ w i) (k : ℕ) :
    (k.factorial : ℝ) * (∑ U ∈ s.powersetCard k, ∏ x ∈ U, w x) ≤ (∑ i ∈ s, w i)^k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k => simp [powersetCard_eq_empty.mpr (by simp : (∅ : Finset ι).card < k+1)]
  | @insert x s hx ih =>
    cases k with
    | zero => simp [powersetCard_zero]
    | succ k =>
      have hxin {j} {U : Finset ι} (hU : U ∈ s.powersetCard j) :
          x ∉ U := fun h => hx ((mem_powersetCard.mp hU).1 h)
      have dis : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert x)) := by
        apply disjoint_left.mpr
        intro V h he
        obtain ⟨U, hu, eq⟩ := mem_image.mp he
        exact hxin h (eq ▸ mem_insert_self x U)
      rw [powersetCard_succ_insert hx, sum_union dis, sum_image]
      · have prod (U) (hU : U ∈ s.powersetCard k) :
            (∏ z ∈ insert x U,w z) = w x*(∏ z ∈ U,w z) := prod_insert (hxin hU)
        rw [sum_congr rfl prod, ← mul_sum, sum_insert hx, mul_add]
        have h1 := ih (k+1)
        have h2 := mul_le_mul_of_nonneg_left (ih k)
          (mul_nonneg (show 0≤(k:ℝ)+1 by positivity) (hw x))
        have hfac : ((k+1).factorial : ℝ) = ((k:ℝ)+1) * k.factorial := by
          rw [Nat.factorial_succ]; push_cast; ring
        calc
          _ ≤ (∑ i ∈ s,w i)^(k+1)+((k:ℝ)+1)*w x*(∑ i ∈ s,w i)^k := by
            apply add_le_add h1
            rw [hfac]; linarith only [h2]
          _ ≤ _ := by
            simpa only [add_comm (w x)] using
              binom_lower (∑ i ∈ s,w i) (w x) (sum_nonneg fun i _ => hw i) (hw x) k
      · intro U hU V hV eq
        have hh := congrArg (fun t : Finset ι => t.erase x) eq
        simpa only [erase_insert (hxin hU),erase_insert (hxin hV)] using hh

variable (K : Type*) [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
noncomputable def sievePrimes (z : ℕ) : Finset K[X] := smoothPrimesK K (z-1)

set_option maxHeartbeats 4000000 in
noncomputable def divisibilityMoment (z j : ℕ) (F : K[X]) : ℝ :=
  ∑ U ∈ (sievePrimes K z).powersetCard j,
    if (∏ p ∈ U,p) ∣ F then (1:ℝ) else 0

set_option maxHeartbeats 4000000 in
noncomputable def roughWeight (z k : ℕ) (F : K[X]) : ℝ :=
  ∑ j ∈ range k, (-1:ℝ)^j * divisibilityMoment K z j F

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem moment_eq_choose (z j : ℕ) (F : K[X]) :
    divisibilityMoment K z j F = (((sievePrimes K z).filter (· ∣ F)).card.choose j : ℕ) := by
  classical
  unfold divisibilityMoment
  rw [Finset.sum_boole, ← card_powersetCard]
  apply congrArg (fun t : Finset (Finset K[X]) => (t.card:ℝ))
  ext U
  constructor
  · intro h
    obtain ⟨hU,hF⟩ := mem_filter.mp h
    obtain ⟨hU',hc⟩ := mem_powersetCard.mp hU
    refine mem_powersetCard.mpr ⟨fun p hp => mem_filter.mpr ⟨hU' hp,?_⟩,hc⟩
    exact (dvd_prod_of_mem id hp).trans hF
  · intro h
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp h
    have hs {p} (hp : p∈ U) := mem_smoothPrimesK_iff.mp (mem_filter.mp (hu hp)).1
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun p hp => (mem_filter.mp (hu hp)).1,hc⟩,
      (prod_monic_primes_dvd_iff_K (fun _ hp => (hs hp).1)
        (fun _ hp => (hs hp).2.1.prime) F).mpr fun _ hp => (mem_filter.mp (hu hp)).2⟩

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem rough_weight_error (z k : ℕ) {F : K[X]} (hF : F ≠ 0) :
    |(if Rough z F then (1:ℝ) else 0) - roughWeight K z k F| ≤ divisibilityMoment K z k F := by
  classical
  let S := (sievePrimes K z).filter (· ∣ F)
  have same : Rough z F ↔ S.card=0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    constructor
    · rintro hr p hp
      obtain ⟨hm,hi,hd⟩ := mem_smoothPrimesK_iff.mp (mem_filter.mp hp).1
      have hh := hr p ((Polynomial.mem_normalizedFactors_iff hF).mpr ⟨hi,hm,(mem_filter.mp hp).2⟩)
      have := hi.natDegree_pos
      omega
    · intro h p hp
      obtain ⟨hi,hm,hpF⟩ := (Polynomial.mem_normalizedFactors_iff hF).mp hp
      by_contra! hn
      exact h p (mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨hm,hi,by omega⟩,hpF⟩)
  simpa only [same,roughWeight,moment_eq_choose,S] using count_remainder S.card k

set_option maxHeartbeats 4000000 in
noncomputable def primeMass (z : ℕ) : ℝ :=
  ∑ p ∈ sievePrimes K z, ((qK K:ℝ)^p.natDegree)⁻¹

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem divisor_sum_le (n : ℕ) (D : K[X]) (hm : D.Monic) :
    (∑ F : MonicDegK K n, if D∣F.1 then (1:ℝ) else 0) ≤
      (qK K:ℝ)^n *((qK K:ℝ)^D.natDegree)⁻¹ := by
  classical
  rw [Finset.sum_boole]
  change ((dvdFinsetK K n D).card:ℝ) ≤ _
  rw [card_monicDegK_dvd n hm]
  by_cases h : D.natDegree≤ n
  · rw [ite_eq_left h]
    have hq : 0 < (qK K:ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
    push_cast
    rw [show (qK K:ℝ)^n = (qK K:ℝ)^(n-D.natDegree)*(qK K:ℝ)^D.natDegree by
      rw [←pow_add,Nat.sub_add_cancel h]]
    exact le_of_eq (by field_simp)
  · rw [ite_eq_right h,Nat.cast_zero]
    positivity

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem rough_weight_L1 (z k n : ℕ) :
    (∑ F : MonicDegK K n, |(if Rough z F.1 then (1:ℝ) else 0)-roughWeight K z k F.1|) ≤
      (qK K:ℝ)^n * (primeMass K z)^k / k.factorial := by
  classical
  let w (p : K[X]) := ((qK K:ℝ)^p.natDegree)⁻¹
  let S := sievePrimes K z
  have hs := subset_moment S w (fun p => by dsimp [w]; positivity) k
  have hex : (∑ U ∈ S.powersetCard k, ∏ p ∈ U,w p) ≤ (primeMass K z)^k/k.factorial :=
    (le_div_iff₀ (by positivity)).mpr (by simpa only [S,w,primeMass,mul_comm (k.factorial:ℝ)] using hs)
  calc
    _ ≤ ∑ F : MonicDegK K n, divisibilityMoment K z k F.1 :=
      sum_le_sum fun F _ => rough_weight_error K z k F.2.1.ne_zero
    _ = ∑ U ∈ S.powersetCard k, ∑ F : MonicDegK K n,
          if (∏ p ∈ U,p) ∣ F.1 then (1:ℝ) else 0 := sum_comm
    _ ≤ ∑ U ∈ S.powersetCard k, (qK K:ℝ)^n * ∏ p ∈ U,w p := by
      apply sum_le_sum
      intro U hu
      have hm (p) (hp : p∈ U) := (mem_smoothPrimesK_iff.mp ((mem_powersetCard.mp hu).1 hp)).1
      have HB := divisor_sum_le K n _ (monic_prod_of_monic U id hm)
      have hd := natDegree_prod_of_monic U id hm
      rw [hd] at HB
      simpa only [id_eq,w,Finset.prod_inv_distrib,Finset.prod_pow_eq_pow_sum] using HB
    _ = _ := (mul_sum ..).symm
    _ ≤ (qK K:ℝ)^n * ((primeMass K z)^k / k.factorial) :=
      mul_le_mul_of_nonneg_left hex (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
noncomputable def supports (z k : ℕ) : Finset (Finset K[X]) :=
  (sievePrimes K z).powerset.filter (fun U => U.card< k)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem rough_weight_eq_moduli (z k : ℕ) (F : K[X]) :
    roughWeight K z k F = ∑ U ∈ supports K z k,
      if (∏ p ∈ U,p) ∣ F then (-1:ℝ)^U.card else 0 := by
  classical
  let val (U : Finset K[X]) := if (∏ p ∈ U,p) ∣ F then (-1:ℝ)^U.card else 0
  have hm : ∀ U ∈ supports K z k, U.card ∈ range k := fun _ hu => mem_range.mpr (mem_filter.mp hu).2
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to hm val)
  unfold roughWeight
  apply sum_congr rfl
  intro j hj
  have he : ((supports K z k).filter (fun U => U.card=j))=(sievePrimes K z).powersetCard j := by
    ext U
    simp only [supports,mem_filter,mem_powerset,mem_powersetCard]
    have := mem_range.mp hj
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,by omega⟩,h.2⟩
  rw [he,divisibilityMoment,mul_sum]
  apply sum_congr rfl
  intro U hu
  have hcard := (mem_powersetCard.mp hu).2
  dsimp [val]
  split_ifs <;> simp [hcard]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem modulus_spec {z k : ℕ} {U : Finset K[X]} (hu : U ∈ supports K z k) :
    (∏ p ∈ U,p).Monic ∧ (∏ p ∈ U,p).natDegree ≤ (k-1)*(z-1) ∧
      irredSuppK (∏ p ∈ U,p) = U := by
  have hs := mem_powerset.mp (mem_filter.mp hu).1
  have hp (p) (h : p∈ U) := mem_smoothPrimesK_iff.mp (hs h)
  have hm (p) (h : p∈ U) := (hp p h).1
  refine ⟨monic_prod_of_monic U id hm, ?_,
    irredSuppK_prod_monic_primes U (fun p h => ⟨hm p h,(hp p h).2.1.prime⟩)⟩
  rw [natDegree_prod_of_monic U (fun p => p) hm]
  apply (sum_le_sum fun p h => (hp p h).2.2).trans
  rw [sum_const,nsmul_eq_mul]
  change U.card * (z-1) ≤ _
  have lim : U.card< k := (mem_filter.mp hu).2
  exact Nat.mul_le_mul_right _ (by omega)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem modulus_injective {z k : ℕ} :
    Set.InjOn (fun U : Finset K[X] => ∏ p ∈ U,p) (supports K z k : Set (Finset K[X])) := by
  intro U hu V hv he
  exact (modulus_spec K hu).2.2.symm.trans ((congrArg irredSuppK he).trans (modulus_spec K hv).2.2)

set_option maxHeartbeats 4000000 in
theorem prime_mass_le_log {z : ℕ} (hz : 0 < z) : primeMass K z ≤ 1+Real.log z := by
  classical
  have hp (p) (h : p ∈ sievePrimes K z) := mem_smoothPrimesK_iff.mp h
  have hm : ∀ p ∈ sievePrimes K z, p.natDegree ∈ Icc 1 z :=
    fun p h => mem_Icc.mpr ⟨(hp p h).2.1.natDegree_pos,(hp p h).2.2.trans (Nat.sub_le ..)⟩
  unfold primeMass
  rw [←sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ i ∈ Icc 1 z, 1/(i:ℝ) := by
      apply sum_le_sum
      intro i hi
      have hl := (mem_Icc.mp hi).1
      let T := (sievePrimes K z).filter (fun p => p.natDegree=i)
      have sub : T ⊆ monicIrredFinsetK K i := by
        intro p h
        obtain ⟨h₁,h₂⟩ := mem_filter.mp h
        exact mem_monicIrredFinsetK.mpr ⟨(hp p h₁).1,h₂,(hp p h₁).2.1⟩
      have he : (∑ p ∈ T, ((qK K:ℝ)^p.natDegree)⁻¹) = T.card / (qK K:ℝ)^i := by
        rw [sum_congr rfl (fun p h => by rw [(mem_filter.mp h).2]),sum_const,nsmul_eq_mul,div_eq_mul_inv]
      rw [he]
      apply (div_le_div_iff₀ (pow_pos (qK_cast_pos (K:=K)) _) (by exact_mod_cast hl)).mpr
      rw [one_mul,mul_comm]
      exact_mod_cast (Nat.mul_le_mul_left i (card_le_card sub)).trans (Iq_upper_bound (K:=K) hl)
    _ ≤ _ := by simpa only [Nat.cast_one,div_one,one_div_one,add_comm] using
                 (Part32c.sum_inv_Icc_le_log (a:=1) (b:=z) (by decide) hz)

set_option maxHeartbeats 4000000 in
theorem small_prime_error_exp {z : ℕ} (hz : 0< z) (k : ℕ) :
    (primeMass K z)^k/k.factorial ≤ Real.exp 2 * (z:ℝ)^2 / 2^k := by
  have hp : 0≤ primeMass K z := by unfold primeMass; positivity
  have hb := Real.pow_div_factorial_le_exp (2*primeMass K z) (by positivity) k
  have hm := prime_mass_le_log K hz
  have he : Real.exp (2 * (1+Real.log z)) = Real.exp 2 * (z:ℝ)^2 := by
    rw [mul_add,mul_one,Real.exp_add,two_mul,Real.exp_add,Real.exp_log (by exact_mod_cast hz)]
    ring
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (2*primeMass K z)^k / k.factorial := by rw [mul_pow]; ring
    _ ≤ _ := hb.trans ((Real.exp_le_exp.mpr (by linarith : 2*primeMass K z ≤ 2*(1+Real.log z))).trans_eq he)

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem marked_weight_eq_moduli (z k : ℕ) {P : K[X]} (hp : P.Monic) (F : K[X]) :
    (if P ∣ F then roughWeight K z k (F /ₘ P) else 0) =
      ∑ U ∈ supports K z k, if P*(∏ p ∈ U,p) ∣ F then (-1:ℝ)^U.card else 0 := by
  classical
  by_cases h : P ∣ F
  · obtain ⟨a,rfl⟩ := h
    rw [ite_eq_left (dvd_mul_right _ _),mul_divByMonic_cancel_left _ hp,rough_weight_eq_moduli]
    simp only [mul_dvd_mul_iff_left hp.ne_zero]
  · rw [ite_eq_right h]
    symm
    apply sum_eq_zero
    intro U _
    exact ite_eq_right fun hd => h ((dvd_mul_right _ _).trans hd)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem marked_moment (z k : ℕ) {P F : K[X]} (hp : P.Monic) :
    (if P ∣ F then divisibilityMoment K z k (F /ₘ P) else 0) =
      ∑ U ∈ (sievePrimes K z).powersetCard k, if P*(∏ p ∈ U,p) ∣ F then (1:ℝ) else 0 := by
  classical
  by_cases h : P ∣ F
  · obtain ⟨a,rfl⟩ := h
    rw [ite_eq_left (dvd_mul_right _ _),mul_divByMonic_cancel_left _ hp]
    simp only [divisibilityMoment,mul_dvd_mul_iff_left hp.ne_zero]
  · rw [ite_eq_right h]
    symm
    apply sum_eq_zero
    intro U _
    exact ite_eq_right fun hd => h ((dvd_mul_right _ _).trans hd)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem one_mark_L1 (z k n : ℕ) {P : K[X]} (hP : P.Monic) :
    (∑ F : MonicDegK K n, if P∣F.1 then
       |(if Rough z (F.1 /ₘ P) then (1:ℝ) else 0)-roughWeight K z k (F.1 /ₘ P)| else 0) ≤
       ((qK K:ℝ)^n *((qK K:ℝ)^P.natDegree)⁻¹) * ((primeMass K z)^k/k.factorial) := by
  classical
  let S := sievePrimes K z
  let w (p : K[X]) := ((qK K:ℝ)^p.natDegree)⁻¹
  have H := subset_moment S w (fun i => by dsimp [w]; positivity) k
  have hb : (∑ U ∈ S.powersetCard k, ∏ p ∈ U,w p) ≤ (primeMass K z)^k/k.factorial :=
    (le_div_iff₀ (by positivity)).mpr (by simpa only [S,w,primeMass,mul_comm (k.factorial:ℝ)] using H)
  calc
    _ ≤ ∑ F : MonicDegK K n, if P ∣ F.1 then divisibilityMoment K z k (F.1 /ₘ P) else 0 := by
      apply sum_le_sum
      intro F _
      by_cases hd : P ∣ F.1
      · have hn : F.1 /ₘ P ≠ 0 := by
          obtain ⟨Q,hQ⟩ := hd
          rw [hQ,mul_divByMonic_cancel_left _ hP]
          exact fun h0 => F.2.1.ne_zero (by rw [hQ,h0,mul_zero])
        simpa only [hd,ite_true] using rough_weight_error K z k hn
      · simp [hd]
    _ = ∑ U ∈ S.powersetCard k, ∑ F : MonicDegK K n,
      if P*(∏ p ∈ U,p) ∣ F.1 then (1:ℝ) else 0 := by simp_rw [marked_moment K z k hP]; rw [sum_comm]
    _ ≤ ∑ U ∈ S.powersetCard k, ((qK K:ℝ)^n*((qK K:ℝ)^P.natDegree)⁻¹) *
        ∏ p ∈ U,w p := by
      apply sum_le_sum
      intro U hu
      have hm (p) (h : p∈ U) := (mem_smoothPrimesK_iff.mp ((mem_powersetCard.mp hu).1 h)).1
      have hD := monic_prod_of_monic U (fun p => p) hm
      have h := divisor_sum_le K n _ (hP.mul hD)
      rwa [natDegree_mul hP.ne_zero hD.ne_zero,natDegree_prod_of_monic _ (fun p => p) hm,
        pow_add,mul_inv,←Finset.prod_pow_eq_pow_sum,←Finset.prod_inv_distrib,←mul_assoc] at h
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

set_option maxHeartbeats 4000000 in
theorem marked_rough_L1 (z k n lo hi : ℕ) (hlo : 0< lo) :
    (∑ e ∈ Icc lo hi, ∑ P ∈ monicIrredFinsetK K e, ∑ F : MonicDegK K n,
      if P ∣ F.1 then |(if Rough z (F.1 /ₘ P) then (1:ℝ) else 0)-roughWeight K z k (F.1 /ₘ P)| else 0)
    ≤ ((Icc lo hi).card:ℝ)/(lo:ℝ) * ((qK K:ℝ)^n * ((primeMass K z)^k/k.factorial)) := by
  classical
  let main := (qK K:ℝ)^n * ((primeMass K z)^k/k.factorial)
  have mp : 0 ≤ primeMass K z := by unfold primeMass; positivity
  have hmain : 0≤ main := by dsimp [main]; positivity
  calc
    _ ≤ ∑ _e ∈ Icc lo hi, (1/(lo:ℝ))*main := by
      apply sum_le_sum
      intro e he
      have he0 := (mem_Icc.mp he).1
      calc
        _ ≤ ∑ _P ∈ monicIrredFinsetK K e, ((qK K:ℝ)^e)⁻¹*main := by
          apply sum_le_sum
          intro P hp
          obtain ⟨hm,hd,_⟩ := mem_monicIrredFinsetK.mp hp
          have h := one_mark_L1 K z k n hm
          rw [hd] at h
          dsimp only [main]; linarith only [h]
        _ = ((Iq K e:ℝ)/(qK K:ℝ)^e)*main := by simp [Iq,nsmul_eq_mul,div_eq_mul_inv,mul_assoc]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hmain
          apply (div_le_div_iff₀ (pow_pos (qK_cast_pos (K:=K)) _) (by exact_mod_cast hlo)).mpr
          rw [one_mul,mul_comm]
          exact_mod_cast (Nat.mul_le_mul_right (Iq K e) he0).trans (Iq_upper_bound (K:=K) (by omega))
    _ = _ := by simp [main,nsmul_eq_mul,div_eq_mul_inv,mul_assoc]

end SuperPolyChar2.Part46i

end Part46iSmallPrimeSieve

-- Adapted for this bundle from SuperPolyChar2.Part52BinMoments. See entry for licenses and changes.
section Part52BinMoments
namespace SuperPolyChar2.Part52BinMoments

open Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
noncomputable def bernoulliMass {ι : Type*} (s A : Finset ι) (p : ι→ℝ) : ℝ :=
  (∏ i ∈ A, p i)*(∏ i ∈ (s \ A), (1-p i))

set_option maxHeartbeats 4000000 in
theorem total_mass {ι : Type*} (s : Finset ι) (p : ι→ℝ) :
    ∑ A∈ s.powerset,bernoulliMass s A p = 1 := by
  classical
  unfold bernoulliMass
  rw [←Finset.prod_add]
  simp

set_option maxHeartbeats 4000000 in
theorem containment_moment {ι : Type*} {s U : Finset ι} (hu : U⊆ s) (p : ι→ℝ) :
    ∑ A∈ s.powerset.filter (fun A => U⊆ A),bernoulliMass s A p = ∏ i∈ U,p i := by
  classical
  have eq :
      (∑ A∈ s.powerset.filter (fun A => U⊆ A),bernoulliMass s A p) =
      ∑ V∈(s\U).powerset, (∏ i∈ U,p i)*bernoulliMass (s\U) V p := by
    refine sum_bij' (fun A _ => A\U) (fun V _ => U∪V) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      have aS := mem_powerset.mp (mem_filter.mp hA).1
      apply mem_powerset.mpr
      intro x hx
      exact mem_sdiff.mpr ⟨aS (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    · intro V hV
      have vs := mem_powerset.mp hV
      exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset hu (vs.trans sdiff_subset)),
        subset_union_left⟩
    · intro A hA
      have ua := (mem_filter.mp hA).2
      ext x
      simp only [mem_union,mem_sdiff]
      exact ⟨fun H => H.elim (fun g => ua g) And.left,fun H => by
        by_cases h : x∈ U
        · exact Or.inl h
        · exact Or.inr ⟨H,h⟩⟩
    · intro V hV
      have vs := mem_powerset.mp hV
      ext x
      simp only [mem_sdiff,mem_union]
      constructor
      · rintro ⟨hu|hv,hn⟩
        · exact (hn hu).elim
        · exact hv
      · intro hv
        exact ⟨Or.inr hv,(mem_sdiff.mp (vs hv)).2⟩
    · intro A hA
      have ua := (mem_filter.mp hA).2
      have e : (s \ U) \ (A \ U) = s \ A := by
        ext x
        simp only [mem_sdiff]
        constructor
        · rintro ⟨⟨hs,nu⟩,na⟩
          exact ⟨hs,fun ha => na ⟨ha,nu⟩⟩
        · rintro ⟨hs,na⟩
          exact ⟨⟨hs,fun hu => na (ua hu)⟩,fun hc => na hc.1⟩
      unfold bernoulliMass
      rw [e,←mul_assoc,←prod_union (disjoint_sdiff : Disjoint U (A\U))]
      have ue : U ∪ (A \ U)=A := by
        ext i
        simp only [mem_union,mem_sdiff]
        exact ⟨fun H => H.elim (fun h => ua h) And.left,fun H => by tauto⟩
      rw [ue]
  rw [eq,←mul_sum,total_mass,mul_one]

set_option maxHeartbeats 4000000 in
theorem binomial_moment {ι : Type*} (s : Finset ι) (p : ι→ℝ) (k : ℕ) :
    (∑ A ∈ s.powerset, bernoulliMass s A p*(A.card.choose k:ℝ)) =
      ∑ U ∈ s.powersetCard k, ∏ i∈ U,p i := by
  classical
  calc
    _ = ∑ A ∈ s.powerset, ∑ U ∈ s.powersetCard k,
          if U⊆ A then bernoulliMass s A p else 0 := by
      apply sum_congr rfl
      intro A hA
      have eq : (s.powersetCard k).filter (fun U => U⊆ A) = A.powersetCard k := by
        ext U
        simp only [mem_filter,mem_powersetCard]
        constructor
        · rintro ⟨⟨_,hc⟩,hu⟩
          exact ⟨hu,hc⟩
        · rintro ⟨hu,hc⟩
          exact ⟨⟨hu.trans (mem_powerset.mp hA),hc⟩,hu⟩
      rw [←sum_filter,eq,sum_const,nsmul_eq_mul,card_powersetCard,mul_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro U hU
      rw [←sum_filter]
      exact containment_moment (mem_powersetCard.mp hU).1 p

set_option maxHeartbeats 4000000 in
theorem model_gap_bound {ι : Type*} (s : Finset ι) (p : ι→ℝ)
    (h0 : ∀ i, 0≤ p i) (k : ℕ) :
    (∑ A ∈ s.powerset, bernoulliMass s A p*(A.card.choose k:ℝ)) ≤
      (∑ i ∈ s,p i)^k/(k.factorial:ℝ) := by
  rw [binomial_moment]
  apply (le_div_iff₀ (by positivity : 0<(k.factorial:ℝ))).mpr
  rw [mul_comm]
  exact Part46i.subset_moment s p h0 k

set_option maxHeartbeats 4000000 in
noncomputable def binLower (v k : ℕ) : ℝ :=
  ∑ j∈ range (2*k+2),(-1:ℝ)^j*(v.choose j:ℝ)

set_option maxHeartbeats 4000000 in
noncomputable def binUpper (v k : ℕ) : ℝ :=
  ∑ j∈ range (2*k+3),(-1:ℝ)^j*(v.choose j:ℝ)

set_option maxHeartbeats 4000000 in
noncomputable def expect {ι : Type*} (s : Finset ι) (p : ι→ℝ) (f : ℕ→ℝ) : ℝ :=
  ∑ A∈ s.powerset,bernoulliMass s A p*f A.card

set_option maxHeartbeats 4000000 in
theorem bin_model_spec {ι : Type*} (s : Finset ι) (p : ι→ℝ) (k : ℕ)
    (p0 : ∀ i, 0≤ p i) (p1 : ∀ i∈ s, p i≤1) :
    expect s p (fun v => binLower v k) ≤ (∏ i∈ s, (1-p i)) ∧
    (∏ i∈ s, (1-p i)) ≤ expect s p (fun v => binUpper v k) ∧
    expect s p (fun v => binUpper v k)-expect s p (fun v => binLower v k) ≤
      (∑ i∈ s,p i)^(2*k+2)/(((2*k+2).factorial):ℝ) := by
  classical
  have non (A) (hA : A∈ s.powerset) : 0≤ bernoulliMass s A p := by
    unfold bernoulliMass
    exact mul_nonneg (prod_nonneg (fun i _ => p0 i))
      (prod_nonneg (fun i hi => sub_nonneg.mpr (p1 i (mem_sdiff.mp hi).1)))
  have mz : expect s p (fun v => if v=0 then 1 else 0) = ∏ i∈ s,(1-p i) := by
    unfold expect
    rw [sum_eq_single (∅ : Finset ι)]
    · simp [bernoulliMass]
    · intro A _ hA
      simp [card_eq_zero,hA]
    · simp
  have spec (A : Finset ι) := Part52ProductEnvelope.bonferroni_bin A.card k
  refine ⟨?_,?_,?_⟩
  · rw [←mz]
    apply sum_le_sum
    intro A hA
    exact mul_le_mul_of_nonneg_left (spec A).1 (non A hA)
  · rw [←mz]
    apply sum_le_sum
    intro A hA
    exact mul_le_mul_of_nonneg_left (spec A).2.1 (non A hA)
  · unfold expect
    rw [←sum_sub_distrib]
    simp_rw [←mul_sub]
    have H (A : Finset ι) : binUpper A.card k-binLower A.card k=(A.card.choose (2*k+2):ℝ) :=
      (spec A).2.2
    simp_rw [H]
    exact model_gap_bound s p p0 (2*k+2)

set_option maxHeartbeats 4000000 in
theorem dyadic_model_gap {ι : Type*} (J : Finset ℕ) (bins : ℕ→Finset ι)
    (p : ι→ℝ) (k : ℕ) {C : ℝ} (C0 : 0≤ C) (p0 : ∀ i, 0≤ p i)
    (half : ∀ j∈ J, ∀ i∈ bins j, p i≤1/2)
    (mass : ∀ j∈ J, (∑ i∈ bins j,p i)≤ C) :
    let L j := expect (bins j) p (fun v => binLower v (k+j))
    let U j := expect (bins j) p (fun v => binUpper v (k+j))
    let V j := ∏ i∈ bins j,(1-p i)
    let E := (4/3:ℝ)*Real.exp (4*C)*(1/2:ℝ)^(2*k+2)
    (∏ j∈ J,V j) ≤ Part52ProductEnvelope.upper J U ∧
    Part52ProductEnvelope.gap J L U ≤
      (∏ j∈ J,V j)*Real.exp E*E := by
  classical
  intro L U V E
  let ε (j : ℕ) := Real.exp (4*C)*(1/2:ℝ)^(2*(k+j)+2)
  have Vlo (j) (hj : j∈ J) : Real.exp (-2*C) ≤ V j := by
    have H := (Part52ProductEnvelope.log_product_bracket (bins j) p (half j hj)).1
    apply le_trans _ H
    apply Real.exp_le_exp.mpr
    have hsq : (∑ i∈ bins j,(p i)^2) ≤ (1/2:ℝ)*∑ i∈ bins j,p i := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have he := mul_nonneg (p0 i) (sub_nonneg.mpr (half j hj i hi))
      nlinarith only [he]
    linarith only [hsq,mass j hj]
  have V0 (j) (hj : j∈ J) : 0≤ V j := (Real.exp_pos _).le.trans (Vlo j hj)
  have bin (j) (hj : j∈ J) := bin_model_spec (bins j) p (k+j) p0
    (fun i hi => (half j hj i hi).trans (by norm_num))
  have rel (j) (hj : j∈ J) : U j-L j≤ε j*V j := by
    have eu : U j-L j ≤ C^(2*(k+j)+2)/(((2*(k+j)+2).factorial):ℝ) := by
      apply (bin j hj).2.2.trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (sum_nonneg fun i _ => p0 i) (mass j hj) _
    let M := 2*(k+j)+2
    have he := Real.pow_div_factorial_le_exp (2*C) (by positivity) M
    have hn : (C^M/(M.factorial:ℝ)) ≤ Real.exp (2*C)*(1/2:ℝ)^M := by
      have hp := mul_le_mul_of_nonneg_right he (by positivity : 0≤(1/2:ℝ)^M)
      rw [mul_pow] at hp
      have e : ((2:ℝ)^M*C^M/(M.factorial:ℝ))*(1/2:ℝ)^M =
          C^M/(M.factorial:ℝ) := by
        rw [div_mul_eq_mul_div, mul_right_comm,←mul_pow]
        norm_num
      rwa [e] at hp
    apply eu.trans (hn.trans _)
    have rhs : Real.exp (2*C)*(1/2:ℝ)^M = ε j*Real.exp (-2*C) := by
      dsimp [ε,M]
      rw [mul_right_comm,←Real.exp_add,show 4*C+(-2*C)=2*C by ring]
    rw [rhs]
    exact mul_le_mul_of_nonneg_left (Vlo j hj) (by positivity)
  have hε (j) : 0≤ε j := by dsimp [ε]; positivity
  have esum : ∑ j∈ J,ε j≤ E := by
    have e (j) : ε j = (Real.exp (4*C)*(1/2:ℝ)^(2*k+2))*(1/4:ℝ)^j := by
      dsimp [ε]
      rw [show 2*(k+j)+2=(2*k+2)+2*j by omega,pow_add,pow_mul]
      norm_num [mul_assoc]
    simp_rw [e,←mul_sum]
    have hgeo : (∑ j∈ J,(1/4:ℝ)^j)≤4/3 := by
      have H := (hasSum_geometric_of_lt_one (by norm_num : 0≤(1/4:ℝ))
        (by norm_num : (1/4:ℝ)<1))
      have hh := H.summable.sum_le_tsum J (fun _ _ => by positivity)
      rw [H.tsum_eq] at hh
      norm_num at hh ⊢
      exact hh
    dsimp [E]
    rw [show (4/3:ℝ)*Real.exp (4*C)*(1/2:ℝ)^(2*k+2) =
      (Real.exp (4*C)*(1/2:ℝ)^(2*k+2))*(4/3) by ring]
    exact mul_le_mul_of_nonneg_left hgeo (by positivity)
  have bracket := Part52ProductEnvelope.relative_gap J L V U ε V0
    (fun j hj => (bin j hj).1) (fun j hj => (bin j hj).2.1) (fun j _ => hε j) rel
  refine ⟨prod_le_prod₀ V0 (fun j hj => (bin j hj).2.1), bracket.2.trans ?_⟩
  have non : 0≤∏ j∈ J,V j := prod_nonneg V0
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr esum) non)
    esum (sum_nonneg fun j _ => hε j) (by positivity)

set_option maxHeartbeats 4000000 in
theorem alternating_expectation {ι : Type*} (s : Finset ι) (p : ι→ℝ) (k : ℕ) :
    expect s p (fun v => ∑ j∈ range k,(-1:ℝ)^j*(v.choose j:ℝ)) =
      ∑ A∈ s.powerset,(if A.card< k then (-1:ℝ)^A.card else 0)*(∏ i∈ A,p i) := by
  classical
  let F := s.powerset.filter (fun A => A.card< k)
  let weight (A : Finset ι) := (-1:ℝ)^A.card*(∏ i∈ A,p i)
  have map (A : Finset ι) (hA : A∈ F) : A.card ∈ range k :=
    mem_range.mpr (mem_filter.mp hA).2
  have hs : (∑ A∈ s.powerset,(if A.card< k then (-1:ℝ)^A.card else 0)*(∏ i∈ A,p i))
      = ∑ A∈ F,weight A := by
    simp only [F,sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases h : A.card< k <;> simp [h,weight]
  rw [hs,←sum_fiberwise_of_maps_to (t:=range k) map]
  unfold expect
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have sub : (F.filter (fun A => A.card=j))=s.powersetCard j := by
    ext A
    simp only [F,mem_filter,mem_powerset,mem_powersetCard]
    constructor
    · rintro ⟨⟨ha,_⟩,hd⟩
      exact ⟨ha,hd⟩
    · rintro ⟨ha,hd⟩
      exact ⟨⟨ha,hd ▸ mem_range.mp hj⟩,hd⟩
  rw [sub]
  calc
    _ = (-1:ℝ)^j * ∑ A∈ s.powerset, bernoulliMass s A p*(A.card.choose j:ℝ) := by
      rw [mul_sum]; apply sum_congr rfl; intro _ _; ring
    _ = (-1:ℝ)^j * ∑ A∈ s.powersetCard j, ∏ i∈ A,p i := by rw [binomial_moment]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro A hA
      simp only [weight,(mem_powersetCard.mp hA).2]

end SuperPolyChar2.Part52BinMoments

end Part52BinMoments

-- Adapted for this bundle from SuperPolyChar2.Part63AxisDeterminant. See entry for licenses and changes.
section Part63AxisDeterminant
namespace SuperPolyChar2.Part63
open Polynomial GoldbachF2tExp2CorrAux.Part27a1 SuperPolyChar2.Part32a

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem axis_eq_of_axisD_eq {p t t' : K[X]} {r : ℕ}
    (hp : IsMonicOfDegree p r) (hi : Irreducible p)
    (ht : IsMonicOfDegree t r) (ht' : IsMonicOfDegree t' r)
    (h : axisD p t = axisD p t') : t = t' := by
  have hz : axisD p (t - t') = 0 := by
    rw [CharTwo.sub_eq_add, axisD_add, h, CharTwo.add_self_eq_zero]
  have hs : p * (t - t') = (axisE p (t - t')) ^ 2 := by
    have he := frobenius_split_exists_K (p*(t-t'))
    change p*(t-t') = (axisE p (t-t'))^2 + X*(axisD p (t-t'))^2 at he
    simpa [hz] using he
  have hpd : p ∣ axisE p (t-t') :=
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hi).dvd_of_dvd_pow ⟨_,hs.symm⟩
  obtain ⟨y, hy⟩ := hpd
  have he : t - t' = p * y^2 := by
    apply mul_left_cancel₀ hp.monic.ne_zero
    rw [hs,hy]
    ring
  apply sub_eq_zero.mp
  apply eq_zero_of_dvd_of_degree_lt ⟨y^2, he⟩
  have hr0 : r ≠ 0 := by
    intro r0
    subst r
    exact hi.ne_one (isMonicOfDegree_zero_iff.mp hp)
  rw [degree_eq_natDegree hp.monic.ne_zero,hp.natDegree_eq]
  by_cases he0 : t-t'=0
  · simp [he0]
  · rw [degree_eq_natDegree he0]
    exact_mod_cast ht.natDegree_sub_lt hr0 ht'

end SuperPolyChar2.Part63

end Part63AxisDeterminant

