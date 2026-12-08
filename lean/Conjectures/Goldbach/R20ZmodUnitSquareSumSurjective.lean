import Mathlib

namespace R20ZmodUnitSquareSumSurjectiveAux

private lemma two_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma exists_sq_eq_neg_one_of_mod_four (p : ℕ) [Fact p.Prime] (hmod : Nat.mod p 4 = 1) :
    ∃ i : ZMod p, i ^ 2 = -1 := by
  have hne3 : Nat.mod p 4 ≠ 3 := by omega
  have hiff : IsSquare (-1 : ZMod p) ↔ Nat.mod p 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff
  obtain ⟨i, hi⟩ := hiff.mpr hne3
  refine ⟨i, ?_⟩
  rw [sq, ← hi]

private lemma card_nonzero_squares (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) :
    2 * ((Finset.univ.filter (fun x : ZMod p => x ≠ 0)).image (fun x : ZMod p => x ^ 2)).card = p - 1 := by
  classical
  let U : Finset (ZMod p) := Finset.univ.filter (fun x : ZMod p => x ≠ 0)
  let S : Finset (ZMod p) := U.image (fun x : ZMod p => x ^ 2)
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp7
  have hU_card : U.card = p - 1 := by
    have h1 : U = Finset.univ.erase (0 : ZMod p) := by
      ext x; simp [U]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hfib : ∀ y ∈ S, (U.filter (fun x : ZMod p => x ^ 2 = y)).card = 2 := by
    intro y hy
    obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp hy
    have hx0 : x ≠ 0 := (Finset.mem_filter.mp hxU).2
    have hneq : x ≠ -x := by
      intro heq
      have h2x : (2 : ZMod p) * x = 0 := by
        calc
          (2 : ZMod p) * x = x + x := by ring
          _ = x + (-x) := by nth_rw 2 [heq]
          _ = 0 := add_neg_cancel x
      rcases mul_eq_zero.mp h2x with h2 | hx
      · exact h2ne h2
      · exact hx0 hx
    have hset : U.filter (fun t : ZMod p => t ^ 2 = x ^ 2) = {x, -x} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, U, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hsq⟩
        have hfac : (t - x) * (t + x) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left; exact sub_eq_zero.mp h1
        · right; exact eq_neg_of_add_eq_zero_left h2
      · rintro (rfl | rfl)
        · exact ⟨hx0, rfl⟩
        · exact ⟨neg_ne_zero.mpr hx0, neg_sq x⟩
    rw [hset, Finset.card_pair hneq]
  have hsum : U.card = ∑ y ∈ S, (U.filter (fun x : ZMod p => x ^ 2 = y)).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun x : ZMod p => x ^ 2) (s := U) (t := S)]
    intro x hx
    exact Finset.mem_image_of_mem _ hx
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  change 2 * S.card = p - 1
  omega

private lemma main_proof (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hmod : Nat.mod p 4 = 1) (c : ZMod p) :
    ∃ a b : ZMod p, IsUnit a ∧ IsUnit b ∧ a ^ 2 + b ^ 2 = c := by
  classical
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp7
  obtain ⟨i, hi⟩ := exists_sq_eq_neg_one_of_mod_four p hmod
  by_cases hc0 : c = 0
  · subst hc0
    have hi0 : i ≠ 0 := by
      intro h0
      rw [h0] at hi
      simp at hi
    refine ⟨1, i, isUnit_one, isUnit_iff_ne_zero.mpr hi0, ?_⟩
    rw [one_pow, hi, add_neg_cancel]
  · by_cases hsq : ∃ r : ZMod p, r ^ 2 = c
    · obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by decide)] at hr
        exact hc0 hr.symm
      let bad : Finset (ZMod p) := {0, 1, -1, i, -i}
      have hbad_card : bad.card ≤ 5 := by
        calc
          bad.card ≤ ({1, -1, i, -i} : Finset (ZMod p)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({-1, i, -i} : Finset (ZMod p)).card + 1 + 1 := by
            have := Finset.card_insert_le (1 : ZMod p) {-1, i, -i}; omega
          _ ≤ ({i, -i} : Finset (ZMod p)).card + 1 + 1 + 1 := by
            have := Finset.card_insert_le (-1 : ZMod p) {i, -i}; omega
          _ ≤ ({-i} : Finset (ZMod p)).card + 1 + 1 + 1 + 1 := by
            have := Finset.card_insert_le i {-i}; omega
          _ = 5 := by simp
      have hlt : bad.card < (Finset.univ : Finset (ZMod p)).card := by
        rw [Finset.card_univ, ZMod.card]
        omega
      obtain ⟨t, _, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have ht0 : t ≠ 0 := fun h => ht_not (by simp [bad, h])
      have ht1 : t ≠ 1 := fun h => ht_not (by simp [bad, h])
      have htm1 : t ≠ -1 := fun h => ht_not (by simp [bad, h])
      have hti : t ≠ i := fun h => ht_not (by simp [bad, h])
      have htmi : t ≠ -i := fun h => ht_not (by simp [bad, h])
      have hdenom : 1 + t ^ 2 ≠ 0 := by
        intro h
        have hsq_eq : t ^ 2 = i ^ 2 := by
          rw [hi]
          exact eq_neg_of_add_eq_zero_right h
        have hfac : (t - i) * (t + i) = 0 := by linear_combination hsq_eq
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact hti (sub_eq_zero.mp h1)
        · exact htmi (eq_neg_of_add_eq_zero_left h2)
      have hnum1 : 1 - t ^ 2 ≠ 0 := by
        intro h
        have hfac : (t - 1) * (t + 1) = 0 := by linear_combination -h
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact ht1 (sub_eq_zero.mp h1)
        · exact htm1 (eq_neg_of_add_eq_zero_left h2)
      let u : ZMod p := (1 - t ^ 2) / (1 + t ^ 2)
      let v : ZMod p := (2 * t) / (1 + t ^ 2)
      have hu0 : u ≠ 0 := div_ne_zero hnum1 hdenom
      have hv0 : v ≠ 0 := div_ne_zero (mul_ne_zero h2ne ht0) hdenom
      refine ⟨r * u, r * v, isUnit_iff_ne_zero.mpr (mul_ne_zero hr0 hu0),
        isUnit_iff_ne_zero.mpr (mul_ne_zero hr0 hv0), ?_⟩
      have huv : u ^ 2 + v ^ 2 = 1 := by
        simp only [u, v]
        field_simp [hdenom]
        ring
      calc
        (r * u) ^ 2 + (r * v) ^ 2 = r ^ 2 * (u ^ 2 + v ^ 2) := by ring
        _ = c * 1 := by rw [hr, huv]
        _ = c := mul_one c
    · -- c is a nonsquare
      let U : Finset (ZMod p) := Finset.univ.filter (fun x : ZMod p => x ≠ 0)
      let S : Finset (ZMod p) := U.image (fun x : ZMod p => x ^ 2)
      let T : Finset (ZMod p) := S.image (fun s : ZMod p => c - s)
      have hScard : 2 * S.card = p - 1 := card_nonzero_squares p hp7
      have hTcard : T.card = S.card := by
        apply Finset.card_image_of_injective
        intro x y hxy
        exact sub_right_inj.mp hxy
      have h0S : (0 : ZMod p) ∉ S := by
        intro h
        obtain ⟨x, hxU, hx0⟩ := Finset.mem_image.mp h
        have hx_ne : x ≠ 0 := (Finset.mem_filter.mp hxU).2
        exact hx_ne (sq_eq_zero_iff.mp hx0)
      have hcS : c ∉ S := by
        intro h
        obtain ⟨x, _, hxc⟩ := Finset.mem_image.mp h
        exact hsq ⟨x, hxc⟩
      have h0T : (0 : ZMod p) ∉ T := by
        intro h
        obtain ⟨s, hsS, hs0⟩ := Finset.mem_image.mp h
        have hsc : s = c := (sub_eq_zero.mp hs0).symm
        exact hcS (hsc ▸ hsS)
      have hcT : c ∉ T := by
        intro h
        obtain ⟨s, hsS, hsc⟩ := Finset.mem_image.mp h
        have hs0 : s = 0 := by linear_combination -hsc
        exact h0S (hs0 ▸ hsS)
      have hnotdisj : ¬ Disjoint S T := by
        intro hdisj
        have hunion_card : (S ∪ T).card = p - 1 := by
          rw [Finset.card_union_of_disjoint hdisj, hTcard]
          omega
        have hsub : S ∪ T ⊆ Finset.univ \ ({0, c} : Finset (ZMod p)) := by
          intro x hx
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ x, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · rcases Finset.mem_union.mp hx with h | h
            · exact h0S h
            · exact h0T h
          · rcases Finset.mem_union.mp hx with h | h
            · exact hcS h
            · exact hcT h
        have hle := Finset.card_le_card hsub
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
          Finset.card_pair (Ne.symm hc0)] at hle
        omega
      rw [Finset.not_disjoint_iff] at hnotdisj
      obtain ⟨s, hsS, hsT⟩ := hnotdisj
      obtain ⟨a, haU, ha_sq⟩ := Finset.mem_image.mp hsS
      obtain ⟨s', hs'S, hs'_eq⟩ := Finset.mem_image.mp hsT
      obtain ⟨b, hbU, hb_sq⟩ := Finset.mem_image.mp hs'S
      have ha0 : a ≠ 0 := (Finset.mem_filter.mp haU).2
      have hb0 : b ≠ 0 := (Finset.mem_filter.mp hbU).2
      refine ⟨a, b, isUnit_iff_ne_zero.mpr ha0, isUnit_iff_ne_zero.mpr hb0, ?_⟩
      rw [ha_sq, hb_sq]
      linear_combination -hs'_eq

end R20ZmodUnitSquareSumSurjectiveAux

theorem Conjectures.Goldbach.R20ZmodUnitSquareSumSurjective : (by
    classical
    exact ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p → p % 4 = 1 → ∀ c : ZMod p,
      ∃ a b : ZMod p, IsUnit a ∧ IsUnit b ∧ a ^ 2 + b ^ 2 = c) := by
  classical
  intro p _ hp7 hmod c
  exact R20ZmodUnitSquareSumSurjectiveAux.main_proof p hp7 hmod c
