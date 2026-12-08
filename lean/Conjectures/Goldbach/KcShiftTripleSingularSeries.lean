import Mathlib

open Filter Finset
open scoped BigOperators Topology

namespace KcShiftTriple

private noncomputable def nu (N : ℤ) (a b : ℕ) (p : ℕ) : ℝ :=
  ((@Finset.filter ℕ (fun u : ℕ => Nat.Coprime u p ∧
    Int.emod (((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N)) (p : ℤ) = 0)
    (Classical.decPred _) (Finset.range p)).card : ℝ)

private noncomputable def fTerm (N : ℤ) (a b : ℕ) (p : ℕ) : ℝ :=
  if Nat.Prime p then (1 - nu N a b p / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ)) ^ (-(2 : ℝ)) else 1

private noncomputable def gTerm (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 5 ≤ p then (p : ℝ) ^ 2 * ((p : ℝ) - 3) / ((p : ℝ) - 1) ^ 3 else 1

private lemma nat_not_dvd_of_primeFactors_gt {a : ℕ} (ha : a ≠ 0)
    (hpf : ∀ r ∈ a.primeFactors, 3 < r) {q : ℕ} (hq : Nat.Prime q) (hq3 : q ≤ 3) :
    ¬ q ∣ a := by
  intro hdvd
  have hmem : q ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdvd, ha⟩
  have hgt := hpf q hmem
  omega

private lemma ne_zero_of_coprime_even {N : ℤ} {a b : ℕ} (hEven : Even N)
    (hcop : Nat.Coprime (a * b) N.natAbs) : a ≠ 0 ∧ b ≠ 0 := by
  have hNne1 : N.natAbs ≠ 1 := by
    obtain ⟨k, hk⟩ := hEven
    have h2 : 2 ∣ N.natAbs := by
      have : (2 : ℤ) ∣ N := ⟨k, by linarith⟩
      exact Int.ofNat_dvd_left.mp this
    intro h1
    rw [h1] at h2
    omega
  constructor
  · intro ha0
    rw [ha0, zero_mul, Nat.coprime_zero_left] at hcop
    exact hNne1 hcop
  · intro hb0
    rw [hb0, mul_zero, Nat.coprime_zero_left] at hcop
    exact hNne1 hcop

private lemma rpow_neg_two_eq {x : ℝ} (hx : 0 < x) :
    x ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
  rw [Real.rpow_neg hx.le, Real.rpow_two]

private lemma one_sub_inv_rpow_neg_two {p : ℕ} (hp : 2 ≤ p) :
    (1 - 1 / (p : ℝ)) ^ (-(2 : ℝ)) = ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hsub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h1 : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by
    field_simp [hp0.ne']
  rw [h1, rpow_neg_two_eq (div_pos hsub hp0), div_pow, inv_div, ← div_pow]

private lemma nu_at_two {N : ℤ} {a b : ℕ} (hEven : Even N)
    (ha2 : ¬ 2 ∣ a) (hb2 : ¬ 2 ∣ b) : nu N a b 2 = 0 := by
  unfold nu
  suffices h : (@Finset.filter ℕ (fun u : ℕ => Nat.Coprime u 2 ∧
      Int.emod (((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N)) ((2 : ℕ) : ℤ) = 0)
      (Classical.decPred _) (Finset.range 2)) = ∅ by
    rw [h, Finset.card_empty, Nat.cast_zero]
  ext u
  simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
  intro hu hcop hmod
  have hu1 : u = 1 := by
    rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
    · simp at hcop
    · rfl
  subst hu1
  have h2p : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
  obtain ⟨k, hk⟩ := hEven
  have h2N : (2 : ℤ) ∣ N := ⟨k, by linarith⟩
  have h2prod : (2 : ℤ) ∣ ((a : ℤ) * 1 + N) * ((b : ℤ) * 1 + N) :=
    Int.dvd_of_emod_eq_zero hmod
  rcases h2p.dvd_or_dvd h2prod with h1 | h2
  · have h2a : (2 : ℤ) ∣ (a : ℤ) := by
      have : (a : ℤ) = ((a : ℤ) * 1 + N) - N := by ring
      rw [this]; exact dvd_sub h1 h2N
    exact ha2 (Int.ofNat_dvd.mp h2a)
  · have h2b : (2 : ℤ) ∣ (b : ℤ) := by
      have : (b : ℤ) = ((b : ℤ) * 1 + N) - N := by ring
      rw [this]; exact dvd_sub h2 h2N
    exact hb2 (Int.ofNat_dvd.mp h2b)

private lemma fTerm_at_two {N : ℤ} {a b : ℕ} (hEven : Even N)
    (ha2 : ¬ 2 ∣ a) (hb2 : ¬ 2 ∣ b) : fTerm N a b 2 = 4 := by
  unfold fTerm
  simp only [Nat.prime_two, ↓reduceIte]
  rw [nu_at_two hEven ha2 hb2, one_sub_inv_rpow_neg_two (by norm_num)]
  norm_num

private lemma nu_at_three_zero {N : ℤ} {a b : ℕ} (hN3 : 3 ∣ N.natAbs)
    (ha3 : ¬ 3 ∣ a) (hb3 : ¬ 3 ∣ b) : nu N a b 3 = 0 := by
  unfold nu
  suffices h : (@Finset.filter ℕ (fun u : ℕ => Nat.Coprime u 3 ∧
      Int.emod (((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N)) ((3 : ℕ) : ℤ) = 0)
      (Classical.decPred _) (Finset.range 3)) = ∅ by
    rw [h, Finset.card_empty, Nat.cast_zero]
  have hN3z : (3 : ℤ) ∣ N := Int.ofNat_dvd_left.mpr hN3
  ext u
  simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
  intro hu hcop hmod
  have hu12 : u = 1 ∨ u = 2 := by
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl
    · simp at hcop
    · left; rfl
    · right; rfl
  have h3dvd : (3 : ℤ) ∣ ((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N) :=
    Int.dvd_of_emod_eq_zero hmod
  have h3p : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
  rcases h3p.dvd_or_dvd h3dvd with h1 | h2
  · have h3au : (3 : ℤ) ∣ (a : ℤ) * (u : ℤ) := by
      have : (a : ℤ) * (u : ℤ) = ((a : ℤ) * (u : ℤ) + N) - N := by ring
      rw [this]; exact dvd_sub h1 hN3z
    rcases h3p.dvd_or_dvd h3au with h3a | h3u
    · exact ha3 (Int.ofNat_dvd.mp h3a)
    · have : 3 ∣ u := Int.ofNat_dvd.mp h3u
      rcases hu12 with rfl | rfl <;> omega
  · have h3bu : (3 : ℤ) ∣ (b : ℤ) * (u : ℤ) := by
      have : (b : ℤ) * (u : ℤ) = ((b : ℤ) * (u : ℤ) + N) - N := by ring
      rw [this]; exact dvd_sub h2 hN3z
    rcases h3p.dvd_or_dvd h3bu with h3b | h3u
    · exact hb3 (Int.ofNat_dvd.mp h3b)
    · have : 3 ∣ u := Int.ofNat_dvd.mp h3u
      rcases hu12 with rfl | rfl <;> omega

private lemma zmod3_ne_zero_cases (x : ZMod 3) (hx : x ≠ 0) : x = 1 ∨ x = 2 := by
  fin_cases x
  · exact absurd rfl hx
  · left; rfl
  · right; rfl

private lemma nu_at_three_eq_two {N : ℤ} {a b : ℕ} (hN3 : ¬ 3 ∣ N.natAbs)
    (ha3 : ¬ 3 ∣ a) (hb3 : ¬ 3 ∣ b) (hab : Nat.mod a 3 ≠ Nat.mod b 3) :
    nu N a b 3 = 2 := by
  unfold nu
  suffices h : (@Finset.filter ℕ (fun u : ℕ => Nat.Coprime u 3 ∧
      Int.emod (((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N)) ((3 : ℕ) : ℤ) = 0)
      (Classical.decPred _) (Finset.range 3)) = {1, 2} by
    rw [h, Finset.card_pair (by decide)]
    norm_num
  have hNz : (N : ZMod 3) ≠ 0 := fun h =>
    hN3 (Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd N 3).mp h))
  have haz : (a : ZMod 3) ≠ 0 := fun h => ha3 ((ZMod.natCast_eq_zero_iff a 3).mp h)
  have hbz : (b : ZMod 3) ≠ 0 := fun h => hb3 ((ZMod.natCast_eq_zero_iff b 3).mp h)
  have habz : (a : ZMod 3) ≠ (b : ZMod 3) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast] at hv
    exact hab hv
  ext u
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hu, hcop, _⟩
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl
    · simp at hcop
    · left; rfl
    · right; rfl
  · rintro (rfl | rfl)
    · refine ⟨by omega, by decide, ?_⟩
      apply Int.emod_eq_zero_of_dvd
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      push_cast
      rcases zmod3_ne_zero_cases (N : ZMod 3) hNz with hN | hN <;>
        rcases zmod3_ne_zero_cases (a : ZMod 3) haz with ha | ha <;>
        rcases zmod3_ne_zero_cases (b : ZMod 3) hbz with hb | hb
      all_goals rw [ha, hb] at habz
      all_goals try exact absurd rfl habz
      all_goals rw [hN, ha, hb]; decide
    · refine ⟨by omega, by decide, ?_⟩
      apply Int.emod_eq_zero_of_dvd
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      push_cast
      rcases zmod3_ne_zero_cases (N : ZMod 3) hNz with hN | hN <;>
        rcases zmod3_ne_zero_cases (a : ZMod 3) haz with ha | ha <;>
        rcases zmod3_ne_zero_cases (b : ZMod 3) hbz with hb | hb
      all_goals rw [ha, hb] at habz
      all_goals try exact absurd rfl habz
      all_goals rw [hN, ha, hb]; decide

private lemma nu_at_three_le_one {N : ℤ} {a b : ℕ} (hN3 : ¬ 3 ∣ N.natAbs)
    (ha3 : ¬ 3 ∣ a) (hb3 : ¬ 3 ∣ b) (hab : Nat.mod a 3 = Nat.mod b 3) :
    nu N a b 3 ≤ 1 := by
  unfold nu
  have hNz : (N : ZMod 3) ≠ 0 := fun h =>
    hN3 (Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd N 3).mp h))
  have haz : (a : ZMod 3) ≠ 0 := fun h => ha3 ((ZMod.natCast_eq_zero_iff a 3).mp h)
  have habz : (a : ZMod 3) = (b : ZMod 3) := by
    apply ZMod.val_injective 3
    rw [ZMod.val_natCast, ZMod.val_natCast]
    exact hab
  have hnotboth : ¬ (Int.emod (((a : ℤ) * 1 + N) * ((b : ℤ) * 1 + N)) ((3 : ℕ) : ℤ) = 0 ∧
      Int.emod (((a : ℤ) * 2 + N) * ((b : ℤ) * 2 + N)) ((3 : ℕ) : ℤ) = 0) := by
    rintro ⟨h1, h2⟩
    have hz1 : ((((a : ℤ) * 1 + N) * ((b : ℤ) * 1 + N) : ℤ) : ZMod 3) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (Int.dvd_of_emod_eq_zero h1)
    have hz2 : ((((a : ℤ) * 2 + N) * ((b : ℤ) * 2 + N) : ℤ) : ZMod 3) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (Int.dvd_of_emod_eq_zero h2)
    push_cast at hz1 hz2
    rw [← habz] at hz1 hz2
    rcases zmod3_ne_zero_cases (N : ZMod 3) hNz with hN | hN <;>
      rcases zmod3_ne_zero_cases (a : ZMod 3) haz with ha | ha <;>
      rw [hN, ha] at hz1 hz2 <;>
      (first | exact absurd hz1 (by decide) | exact absurd hz2 (by decide))
  have hsub : (@Finset.filter ℕ (fun u : ℕ => Nat.Coprime u 3 ∧
      Int.emod (((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N)) ((3 : ℕ) : ℤ) = 0)
      (Classical.decPred _) (Finset.range 3)).card ≤ 1 := by
    by_cases h1 : Int.emod (((a : ℤ) * 1 + N) * ((b : ℤ) * 1 + N)) ((3 : ℕ) : ℤ) = 0
    · have h2 : Int.emod (((a : ℤ) * 2 + N) * ((b : ℤ) * 2 + N)) ((3 : ℕ) : ℤ) ≠ 0 :=
        fun hc => hnotboth ⟨h1, hc⟩
      have hss : (@Finset.filter ℕ (fun u : ℕ => Nat.Coprime u 3 ∧
          Int.emod (((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N)) ((3 : ℕ) : ℤ) = 0)
          (Classical.decPred _) (Finset.range 3)) ⊆ {1} := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at hu ⊢
        rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl
        · simp at hu
        · rfl
        · exact absurd hu.2.2 h2
      exact (Finset.card_le_card hss).trans (by simp)
    · have hss : (@Finset.filter ℕ (fun u : ℕ => Nat.Coprime u 3 ∧
          Int.emod (((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N)) ((3 : ℕ) : ℤ) = 0)
          (Classical.decPred _) (Finset.range 3)) ⊆ {2} := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at hu ⊢
        rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl
        · simp at hu
        · exact absurd hu.2.2 h1
        · rfl
      exact (Finset.card_le_card hss).trans (by simp)
  exact_mod_cast hsub

private lemma fTerm_at_three_ge {N : ℤ} {a b : ℕ} (ha3 : ¬ 3 ∣ a) (hb3 : ¬ 3 ∣ b)
    (hcase : ¬ (¬ (3 ∣ N.natAbs) ∧ Nat.mod a 3 ≠ Nat.mod b 3)) :
    (9 / 8 : ℝ) ≤ fTerm N a b 3 := by
  unfold fTerm
  simp only [Nat.prime_three, ↓reduceIte]
  rw [one_sub_inv_rpow_neg_two (by norm_num)]
  have hnu : nu N a b 3 ≤ 1 := by
    by_cases hN3 : 3 ∣ N.natAbs
    · rw [nu_at_three_zero hN3 ha3 hb3]; norm_num
    · have hab : Nat.mod a 3 = Nat.mod b 3 := by
        by_contra hne
        exact hcase ⟨hN3, hne⟩
      exact nu_at_three_le_one hN3 ha3 hb3 hab
  norm_num at hnu ⊢
  linarith

private lemma nu_le_two {N : ℤ} {a b p : ℕ} (hp : Nat.Prime p)
    (hcop : Nat.Coprime (a * b) N.natAbs) : nu N a b p ≤ 2 := by
  unfold nu
  haveI : Fact p.Prime := ⟨hp⟩
  let S := @Finset.filter ℕ (fun u : ℕ => Nat.Coprime u p ∧
      Int.emod (((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N)) (p : ℤ) = 0)
      (Classical.decPred _) (Finset.range p)
  let Sa := (Finset.range p).filter (fun u : ℕ => ((a : ZMod p) * (u : ZMod p) + (N : ZMod p)) = 0)
  let Sb := (Finset.range p).filter (fun u : ℕ => ((b : ZMod p) * (u : ZMod p) + (N : ZMod p)) = 0)
  have hsub : S ⊆ Sa ∪ Sb := by
    intro u hu
    simp only [S, Finset.mem_filter, Finset.mem_range] at hu
    have hdvd : (p : ℤ) ∣ ((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N) :=
      Int.dvd_of_emod_eq_zero hu.2.2
    have hzero : ((((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    push_cast at hzero
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu.1, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu.1, h2⟩)
  have hcard_lin : ∀ c : ℕ, Nat.Coprime c N.natAbs →
      ((Finset.range p).filter (fun u : ℕ =>
        ((c : ZMod p) * (u : ZMod p) + (N : ZMod p)) = 0)).card ≤ 1 := by
    intro c hcN
    by_cases hcp : (c : ZMod p) = 0
    · have hpc : p ∣ c := (ZMod.natCast_eq_zero_iff c p).mp hcp
      have hpN : ¬ p ∣ N.natAbs := fun h => hp.not_dvd_one (hcN.gcd_eq_one ▸ Nat.dvd_gcd hpc h)
      have hNz : (N : ZMod p) ≠ 0 := by
        intro h0
        exact hpN (Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd N p).mp h0))
      have hemp : (Finset.range p).filter (fun u : ℕ =>
          ((c : ZMod p) * (u : ZMod p) + (N : ZMod p)) = 0) = ∅ := by
        ext u
        simp [hcp, hNz]
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le 1
    · refine Finset.card_le_one.mpr ?_
      intro u hu v hv
      simp only [Finset.mem_filter, Finset.mem_range] at hu hv
      have huv : (u : ZMod p) = (v : ZMod p) := by
        have h1 : (c : ZMod p) * (u : ZMod p) = (c : ZMod p) * (v : ZMod p) := by
          linear_combination hu.2 - hv.2
        exact mul_left_cancel₀ hcp h1
      have hval := congrArg ZMod.val huv
      rw [ZMod.val_natCast_of_lt hu.1, ZMod.val_natCast_of_lt hv.1] at hval
      exact hval
  have hcA : Nat.Coprime a N.natAbs := (Nat.coprime_mul_iff_left.mp hcop).1
  have hcB : Nat.Coprime b N.natAbs := (Nat.coprime_mul_iff_left.mp hcop).2
  have h1 : Sa.card ≤ 1 := hcard_lin a hcA
  have h2 : Sb.card ≤ 1 := hcard_lin b hcB
  have h3 : S.card ≤ (Sa ∪ Sb).card := Finset.card_le_card hsub
  have h4 : (Sa ∪ Sb).card ≤ Sa.card + Sb.card := Finset.card_union_le Sa Sb
  have hcard : S.card ≤ 2 := by omega
  change (S.card : ℝ) ≤ (2 : ℕ)
  exact Nat.cast_le.mpr hcard

private lemma nu_eq_two_of_large {N : ℤ} {a b p : ℕ} (hp : Nat.Prime p)
    (hN : N ≠ 0) (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hpa : a < p) (hpb : b < p) (hpN : N.natAbs < p) :
    nu N a b p = 2 := by
  unfold nu
  haveI : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff a p).mp h
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hd
    omega
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff b p).mp h
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hd
    omega
  have hN0 : (N : ZMod p) ≠ 0 := by
    intro h
    have hd := Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd N p).mp h)
    have hpos : 0 < N.natAbs := Int.natAbs_pos.mpr hN
    have := Nat.le_of_dvd hpos hd
    omega
  have hab0 : (a : ZMod p) ≠ (b : ZMod p) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hpa, ZMod.val_natCast_of_lt hpb] at hv
    exact hab hv
  let z1 : ZMod p := -(N : ZMod p) * (a : ZMod p)⁻¹
  let z2 : ZMod p := -(N : ZMod p) * (b : ZMod p)⁻¹
  have hz1_ne : z1 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hN0) (inv_ne_zero ha0)
  have hz2_ne : z2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hN0) (inv_ne_zero hb0)
  have hz12 : z1 ≠ z2 := by
    intro h
    have hinv : (a : ZMod p)⁻¹ = (b : ZMod p)⁻¹ :=
      mul_left_cancel₀ (neg_ne_zero.mpr hN0) h
    exact hab0 (inv_injective hinv)
  let u1 : ℕ := z1.val
  let u2 : ℕ := z2.val
  have hu1_lt : u1 < p := ZMod.val_lt z1
  have hu2_lt : u2 < p := ZMod.val_lt z2
  have hu1_ne0 : u1 ≠ 0 := by
    intro h
    apply hz1_ne
    rw [← ZMod.natCast_zmod_val z1, show z1.val = 0 from h, Nat.cast_zero]
  have hu2_ne0 : u2 ≠ 0 := by
    intro h
    apply hz2_ne
    rw [← ZMod.natCast_zmod_val z2, show z2.val = 0 from h, Nat.cast_zero]
  have hu12 : u1 ≠ u2 := fun h => hz12 (ZMod.val_injective p h)
  suffices h : (@Finset.filter ℕ (fun u : ℕ => Nat.Coprime u p ∧
      Int.emod (((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N)) (p : ℤ) = 0)
      (Classical.decPred _) (Finset.range p)) = {u1, u2} by
    rw [h, Finset.card_pair hu12]
    norm_num
  ext u
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hu, _, hmod⟩
    have hdvd : (p : ℤ) ∣ ((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N) :=
      Int.dvd_of_emod_eq_zero hmod
    have hzero : ((((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    push_cast at hzero
    rcases mul_eq_zero.mp hzero with h1 | h2
    · left
      have hz : (u : ZMod p) = z1 := by
        dsimp [z1]
        have h1' : (a : ZMod p) * (u : ZMod p) = -(N : ZMod p) := eq_neg_of_add_eq_zero_left h1
        calc (u : ZMod p) = (a : ZMod p)⁻¹ * ((a : ZMod p) * (u : ZMod p)) := by
              rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
          _ = (a : ZMod p)⁻¹ * (-(N : ZMod p)) := by rw [h1']
          _ = -(N : ZMod p) * (a : ZMod p)⁻¹ := mul_comm _ _
      have := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hu] at this
      exact this
    · right
      have hz : (u : ZMod p) = z2 := by
        dsimp [z2]
        have h2' : (b : ZMod p) * (u : ZMod p) = -(N : ZMod p) := eq_neg_of_add_eq_zero_left h2
        calc (u : ZMod p) = (b : ZMod p)⁻¹ * ((b : ZMod p) * (u : ZMod p)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
          _ = (b : ZMod p)⁻¹ * (-(N : ZMod p)) := by rw [h2']
          _ = -(N : ZMod p) * (b : ZMod p)⁻¹ := mul_comm _ _
      have := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hu] at this
      exact this
  · rintro (rfl | rfl)
    · refine ⟨hu1_lt, ?_, ?_⟩
      · exact (hp.coprime_iff_not_dvd.mpr (fun hd =>
          absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hu1_ne0) hd) (by omega))).symm
      · apply Int.emod_eq_zero_of_dvd
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
        push_cast
        have h1 : (a : ZMod p) * (u1 : ZMod p) + (N : ZMod p) = 0 := by
          rw [show (u1 : ZMod p) = z1 from ZMod.natCast_zmod_val z1]
          dsimp [z1]
          rw [mul_comm (-(N : ZMod p)), ← mul_assoc, mul_inv_cancel₀ ha0, one_mul, neg_add_cancel]
        rw [h1, zero_mul]
    · refine ⟨hu2_lt, ?_, ?_⟩
      · exact (hp.coprime_iff_not_dvd.mpr (fun hd =>
          absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hu2_ne0) hd) (by omega))).symm
      · apply Int.emod_eq_zero_of_dvd
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
        push_cast
        have h2 : (b : ZMod p) * (u2 : ZMod p) + (N : ZMod p) = 0 := by
          rw [show (u2 : ZMod p) = z2 from ZMod.natCast_zmod_val z2]
          dsimp [z2]
          rw [mul_comm (-(N : ZMod p)), ← mul_assoc, mul_inv_cancel₀ hb0, one_mul, neg_add_cancel]
        rw [h2, mul_zero]

private lemma gTerm_pos (p : ℕ) : 0 < gTerm p := by
  unfold gTerm
  split_ifs with h
  · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have h3 : (0 : ℝ) < (p : ℝ) - 3 := by linarith
    positivity
  · norm_num

private lemma gTerm_le_fTerm {N : ℤ} {a b p : ℕ}
    (hcop : Nat.Coprime (a * b) N.natAbs) (hp5 : 5 ≤ p) :
    gTerm p ≤ fTerm N a b p := by
  unfold gTerm fTerm
  by_cases hp : Nat.Prime p
  · simp only [hp, hp5, and_self, ↓reduceIte]
    rw [one_sub_inv_rpow_neg_two (by omega)]
    have hnu : nu N a b p ≤ 2 := nu_le_two hp hcop
    have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hsub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have h1 : 1 - 2 / ((p : ℝ) - 1) ≤ 1 - nu N a b p / ((p : ℝ) - 1) := by
      have : nu N a b p / ((p : ℝ) - 1) ≤ 2 / ((p : ℝ) - 1) :=
        div_le_div_of_nonneg_right hnu hsub.le
      linarith
    have hsq : 0 ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := sq_nonneg _
    have h2 := mul_le_mul_of_nonneg_right h1 hsq
    have heq : (1 - 2 / ((p : ℝ) - 1)) * ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 =
        (p : ℝ) ^ 2 * ((p : ℝ) - 3) / ((p : ℝ) - 1) ^ 3 := by
      field_simp [hsub.ne']
      ring
    linarith
  · simp only [hp, false_and, ↓reduceIte, le_refl]

private lemma fTerm_eq_gTerm_of_large {N : ℤ} {a b p : ℕ}
    (hN : N ≠ 0) (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hpa : a < p) (hpb : b < p) (hpN : N.natAbs < p) (hp5 : 5 ≤ p) :
    fTerm N a b p = gTerm p := by
  unfold fTerm gTerm
  by_cases hp : Nat.Prime p
  · simp only [hp, hp5, and_self, ↓reduceIte]
    rw [nu_eq_two_of_large hp hN hab ha hb hpa hpb hpN,
      one_sub_inv_rpow_neg_two (by omega)]
    have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hsub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    field_simp [hsub.ne']
    ring
  · simp only [hp, false_and, ↓reduceIte]

private lemma summable_log_gTerm : Summable (fun p : ℕ => Real.log (gTerm p)) := by
  have h1 : Summable (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsum_inv_sq : Summable (fun p : ℕ => (16 : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2)) :=
    h1.mul_left 16
  refine Summable.of_norm_bounded_eventually hsum_inv_sq ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 5] with p hp5
  rw [Real.norm_eq_abs]
  unfold gTerm
  by_cases hp : Nat.Prime p
  · simp only [hp, hp5, and_self, ↓reduceIte]
    have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hsub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have h3 : (0 : ℝ) < (p : ℝ) - 3 := by linarith
    have hnum : (0 : ℝ) < (p : ℝ) ^ 2 * ((p : ℝ) - 3) := by positivity
    have hval_le_one : (p : ℝ) ^ 2 * ((p : ℝ) - 3) / ((p : ℝ) - 1) ^ 3 ≤ 1 := by
      rw [div_le_one (pow_pos hsub 3)]
      nlinarith
    have hval_pos : 0 < (p : ℝ) ^ 2 * ((p : ℝ) - 3) / ((p : ℝ) - 1) ^ 3 :=
      div_pos hnum (pow_pos hsub 3)
    have hlog_nonpos : Real.log ((p : ℝ) ^ 2 * ((p : ℝ) - 3) / ((p : ℝ) - 1) ^ 3) ≤ 0 :=
      Real.log_nonpos hval_pos.le hval_le_one
    rw [abs_of_nonpos hlog_nonpos]
    have hlog_ge : 1 - (((p : ℝ) ^ 2 * ((p : ℝ) - 3) / ((p : ℝ) - 1) ^ 3)⁻¹) ≤
        Real.log ((p : ℝ) ^ 2 * ((p : ℝ) - 3) / ((p : ℝ) - 1) ^ 3) :=
      Real.one_sub_inv_le_log_of_pos hval_pos
    have hinv_sub : (((p : ℝ) ^ 2 * ((p : ℝ) - 3) / ((p : ℝ) - 1) ^ 3)⁻¹) - 1 =
        (3 * (p : ℝ) - 1) / ((p : ℝ) ^ 2 * ((p : ℝ) - 3)) := by
      rw [inv_div]
      field_simp [hnum.ne']
      ring
    have hbd : (3 * (p : ℝ) - 1) / ((p : ℝ) ^ 2 * ((p : ℝ) - 3)) ≤
        (16 : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
      rw [mul_one_div, div_le_div_iff₀ hnum (by positivity)]
      nlinarith
    linarith
  · simp only [hp, false_and, ↓reduceIte, Real.log_one, abs_zero]
    positivity

private lemma multipliable_gTerm : Multipliable gTerm := by
  have h2 : HasProd (fun p : ℕ => Real.exp (Real.log (gTerm p)))
      (Real.exp (∑' p : ℕ, Real.log (gTerm p))) :=
    summable_log_gTerm.hasSum.rexp
  have heq : (fun p : ℕ => Real.exp (Real.log (gTerm p))) = gTerm := by
    ext p
    exact Real.exp_log (gTerm_pos p)
  rw [heq] at h2
  exact h2.multipliable

private lemma multipliable_fTerm_of_pos {N : ℤ} {a b : ℕ}
    (hN : N ≠ 0) (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hfpos : ∀ p, 0 < fTerm N a b p) : Multipliable (fTerm N a b) := by
  let M := max (max a b) (max N.natAbs 5)
  have hlog : Summable (fun p : ℕ => Real.log (fTerm N a b p)) := by
    refine summable_log_gTerm.congr_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop M] with p hpM
    have hpa : a < p := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hpM
    have hpb : b < p := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hpM
    have hpN : N.natAbs < p := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hpM
    have hp5 : 5 ≤ p := le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hpM)
    rw [fTerm_eq_gTerm_of_large hN hab ha hb hpa hpb hpN hp5]
  have h2 : HasProd (fun p : ℕ => Real.exp (Real.log (fTerm N a b p)))
      (Real.exp (∑' p : ℕ, Real.log (fTerm N a b p))) := hlog.hasSum.rexp
  have heq : (fun p : ℕ => Real.exp (Real.log (fTerm N a b p))) = fTerm N a b := by
    ext p
    exact Real.exp_log (hfpos p)
  rw [heq] at h2
  exact h2.multipliable

private lemma tprod_eq_zero_of_factor_zero {f : ℕ → ℝ} {i : ℕ} (hi : f i = 0) :
    ∏' p : ℕ, f p = 0 := by
  have hhas : HasProd f 0 := by
    rw [HasProd]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop ({i} : Finset ℕ)] with s hs
    have him : i ∈ s := hs (Finset.mem_singleton_self i)
    exact (Finset.prod_eq_zero him hi).symm
  exact hhas.tprod_eq

end KcShiftTriple

open KcShiftTriple in
theorem Conjectures.Goldbach.KcShiftTripleSingularSeries :
    (let nu := fun (N : ℤ) (a b : ℕ) (p : ℕ) =>
      ((@Finset.filter ℕ (fun u : ℕ => Nat.Coprime u p ∧
        Int.emod (((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N)) (p : ℤ) = 0)
        (Classical.decPred _) (Finset.range p)).card : ℝ)
    let Sab := fun (N : ℤ) (a b : ℕ) =>
      ∏' p : ℕ, if Nat.Prime p then
        (1 - nu N a b p / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ)) ^ (-(2 : ℝ))
      else 1
    ∀ N : ℤ, N ≠ 0 → Even N → ∀ a b : ℕ, a ≠ b → Nat.Coprime (a * b) N.natAbs →
      (∀ r ∈ a.primeFactors, 3 < r) → (∀ r ∈ b.primeFactors, 3 < r) →
      ((¬ (3 ∣ N.natAbs) ∧ Nat.mod a 3 ≠ Nat.mod b 3) → Sab N a b = 0) ∧
      ((¬ (¬ (3 ∣ N.natAbs) ∧ Nat.mod a 3 ≠ Nat.mod b 3)) →
        (9 / 2 : ℝ) * (∏' p : ℕ, if Nat.Prime p ∧ 5 ≤ p then
          (p : ℝ) ^ 2 * ((p : ℝ) - 3) / ((p : ℝ) - 1) ^ 3 else 1) ≤ Sab N a b)) := by
  intro nu0 Sab0 N hN hEven a b hab hcop ha_pf hb_pf
  obtain ⟨ha0, hb0⟩ := ne_zero_of_coprime_even hEven hcop
  have ha2 : ¬ 2 ∣ a := nat_not_dvd_of_primeFactors_gt ha0 ha_pf Nat.prime_two (by norm_num)
  have hb2 : ¬ 2 ∣ b := nat_not_dvd_of_primeFactors_gt hb0 hb_pf Nat.prime_two (by norm_num)
  have ha3 : ¬ 3 ∣ a := nat_not_dvd_of_primeFactors_gt ha0 ha_pf Nat.prime_three (by norm_num)
  have hb3 : ¬ 3 ∣ b := nat_not_dvd_of_primeFactors_gt hb0 hb_pf Nat.prime_three (by norm_num)
  constructor
  · rintro ⟨hN3, hab3⟩
    change ∏' p : ℕ, fTerm N a b p = 0
    apply tprod_eq_zero_of_factor_zero (i := 3)
    unfold fTerm
    simp only [Nat.prime_three, ↓reduceIte]
    rw [nu_at_three_eq_two hN3 ha3 hb3 hab3]
    norm_num
  · intro hcase
    change (9 / 2 : ℝ) * (∏' p : ℕ, gTerm p) ≤ ∏' p : ℕ, fTerm N a b p
    have hf2 : fTerm N a b 2 = 4 := fTerm_at_two hEven ha2 hb2
    have hf3 : (9 / 8 : ℝ) ≤ fTerm N a b 3 := fTerm_at_three_ge ha3 hb3 hcase
    have hfpos : ∀ p, 0 < fTerm N a b p := by
      intro p
      by_cases hp5 : 5 ≤ p
      · exact lt_of_lt_of_le (gTerm_pos p) (gTerm_le_fTerm hcop hp5)
      · rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 by omega) with
          rfl | rfl | rfl | rfl | rfl
        · simp [fTerm, Nat.not_prime_zero]
        · simp [fTerm, Nat.not_prime_one]
        · rw [hf2]; norm_num
        · linarith
        · simp [fTerm, show ¬ Nat.Prime 4 by decide]
    have hmf : Multipliable (fTerm N a b) := multipliable_fTerm_of_pos hN hab ha0 hb0 hfpos
    have hmg : Multipliable gTerm := multipliable_gTerm
    have htf : Tendsto (fun s : Finset ℕ => ∏ p ∈ s, fTerm N a b p) atTop
        (nhds (∏' p : ℕ, fTerm N a b p)) := hmf.hasProd
    have htg : Tendsto (fun s : Finset ℕ => (9 / 2 : ℝ) * ∏ p ∈ s, gTerm p) atTop
        (nhds ((9 / 2 : ℝ) * ∏' p : ℕ, gTerm p)) :=
      hmg.hasProd.const_mul (9 / 2 : ℝ)
    refine le_of_tendsto_of_tendsto htg htf ?_
    filter_upwards [Filter.eventually_ge_atTop (Finset.range 5)] with s hs
    have hsplit_f : ∏ p ∈ s, fTerm N a b p =
        (∏ p ∈ Finset.range 5, fTerm N a b p) * ∏ p ∈ s \ Finset.range 5, fTerm N a b p := by
      rw [mul_comm, Finset.prod_sdiff hs]
    have hsplit_g : ∏ p ∈ s, gTerm p =
        (∏ p ∈ Finset.range 5, gTerm p) * ∏ p ∈ s \ Finset.range 5, gTerm p := by
      rw [mul_comm, Finset.prod_sdiff hs]
    have hprod_g5 : ∏ p ∈ Finset.range 5, gTerm p = 1 := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
      simp [gTerm]
    have hprod_f5 : (9 / 2 : ℝ) ≤ ∏ p ∈ Finset.range 5, fTerm N a b p := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
      have hf0 : fTerm N a b 0 = 1 := by simp [fTerm, Nat.not_prime_zero]
      have hf1 : fTerm N a b 1 = 1 := by simp [fTerm, Nat.not_prime_one]
      have hf4 : fTerm N a b 4 = 1 := by simp [fTerm, show ¬ Nat.Prime 4 by decide]
      rw [hf0, hf1, hf2, hf4]
      linarith
    have htail_le : ∏ p ∈ s \ Finset.range 5, gTerm p ≤
        ∏ p ∈ s \ Finset.range 5, fTerm N a b p := by
      apply Finset.prod_le_prod₀
      · intro p _
        exact (gTerm_pos p).le
      · intro p hp
        have hp5 : 5 ≤ p := by
          have := (Finset.mem_sdiff.mp hp).2
          simp only [Finset.mem_range, not_lt] at this
          exact this
        exact gTerm_le_fTerm hcop hp5
    have htail_nonneg : 0 ≤ ∏ p ∈ s \ Finset.range 5, gTerm p :=
      Finset.prod_nonneg (fun p _ => (gTerm_pos p).le)
    rw [hsplit_f, hsplit_g, hprod_g5, one_mul]
    calc (9 / 2 : ℝ) * ∏ p ∈ s \ Finset.range 5, gTerm p
        ≤ (∏ p ∈ Finset.range 5, fTerm N a b p) * ∏ p ∈ s \ Finset.range 5, gTerm p :=
          mul_le_mul_of_nonneg_right hprod_f5 htail_nonneg
      _ ≤ (∏ p ∈ Finset.range 5, fTerm N a b p) * ∏ p ∈ s \ Finset.range 5, fTerm N a b p :=
          mul_le_mul_of_nonneg_left htail_le (by linarith)
