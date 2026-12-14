import Mathlib

-- Adapted from l1ssandra's ChowlaReflectedExceptionalPairs, Apache-2.0,
-- Goldbach-Proofs, commit b5245cfb214dc8ae847724f91d6767ffc43e7386.
-- Extracted bad_residues_card as a standalone Mathlib proof.
-- https://github.com/Goldbach-Proofs/binary-goldbach-chowla/blob/631ef17a1a11c6d78557cf7d6fc6f5f2a9eeae6e/Conjectures/Goldbach/ChowlaReflectedExceptionalPairs.lean#L902

theorem Conjectures.Goldbach.PortCorradiReflectedCrtResidueCount : (by
  classical
  exact
    ∀ (H : ℕ) (D : Finset ℕ), (∀ p ∈ D, Nat.Prime p ∧ ¬ p ∣ H) →
      let d := ∏ p ∈ D, p
      ((Finset.range d).filter (fun a => ∀ p ∈ D, a % p = 0 ∨ a % p = H % p)).card =
        2 ^ D.card) := by
  intro H D hD
  classical
  induction D using Finset.induction_on with
  | empty =>
    simp
  | @insert p s hp ih =>
    intro d
    have hp_cond := hD p (Finset.mem_insert_self p s)
    have hs_cond : ∀ q ∈ s, Nat.Prime q ∧ ¬ q ∣ H :=
      fun q hq => hD q (Finset.mem_insert_of_mem hq)
    have ihs := ih hs_cond
    dsimp only at ihs
    set ds := ∏ q ∈ s, q
    have hd_eq : d = p * ds := Finset.prod_insert hp
    have hcop : Nat.Coprime p ds := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqPrime := (hs_cond q hq).1
      exact (Nat.coprime_primes hp_cond.1 hqPrime).mpr (fun heq => hp (heq ▸ hq))
    have hHmod_ne : H % p ≠ 0 := by
      intro h0
      exact hp_cond.2 (Nat.dvd_of_mod_eq_zero h0)
    have hHmod_lt : H % p < p := Nat.mod_lt H hp_cond.1.pos
    have hds_pos : 0 < ds := Finset.prod_pos (fun q hq => (hs_cond q hq).1.pos)
    have hp_pos : 0 < p := hp_cond.1.pos
    let S_p : Finset ℕ := {0, H % p}
    let S_s : Finset ℕ := (Finset.range ds).filter (fun b => ∀ q ∈ s, b % q = 0 ∨ b % q = H % q)
    have hSp_card : S_p.card = 2 := Finset.card_pair hHmod_ne.symm
    have hbij : ((Finset.range d).filter (fun a => ∀ q ∈ insert p s, a % q = 0 ∨ a % q = H % q)).card =
        (S_p ×ˢ S_s).card := by
      refine Finset.card_bij (fun a _ => (a % p, a % ds)) ?_ ?_ ?_
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨_, hcond⟩
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · have hcp := hcond p (Finset.mem_insert_self p s)
          simp only [S_p, Finset.mem_insert, Finset.mem_singleton]
          exact hcp
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hds_pos), ?_⟩
          intro q hq
          have hqdvd : q ∣ ds := Finset.dvd_prod_of_mem _ hq
          rw [Nat.mod_mod_of_dvd a hqdvd]
          exact hcond q (Finset.mem_insert_of_mem hq)
      · intro a₁ ha₁ a₂ ha₂ heq
        have hlt1 : a₁ < p * ds := hd_eq ▸ Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
        have hlt2 : a₂ < p * ds := hd_eq ▸ Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
        have hm1 : a₁ ≡ a₂ [MOD p] := congrArg Prod.fst heq
        have hm2 : a₁ ≡ a₂ [MOD ds] := congrArg Prod.snd heq
        have hm := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hm
        exact hm
      · intro ⟨r, b⟩ hrb
        rcases Finset.mem_product.mp hrb with ⟨hr, hb⟩
        rcases Finset.mem_filter.mp hb with ⟨hb_lt, hb_cond⟩
        have hr_lt : r < p := by
          simp only [S_p, Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl
          · exact hp_pos
          · exact hHmod_lt
        obtain ⟨a, ha_p, ha_ds⟩ := Nat.chineseRemainder hcop r b
        refine ⟨a % (p * ds), ?_, ?_⟩
        · have hlt_d : a % (p * ds) < d := by
            rw [hd_eq]; exact Nat.mod_lt a (Nat.mul_pos hp_pos hds_pos)
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_d, ?_⟩
          intro q hq
          rcases Finset.mem_insert.mp hq with hqp | hqs
          · subst hqp
            rw [Nat.mod_mod_of_dvd a (dvd_mul_right q ds)]
            have : a % q = r := by
              rw [Nat.ModEq] at ha_p
              rwa [Nat.mod_eq_of_lt hr_lt] at ha_p
            rw [this]
            simp only [S_p, Finset.mem_insert, Finset.mem_singleton] at hr
            exact hr
          · have hqdvd : q ∣ ds := Finset.dvd_prod_of_mem _ hqs
            rw [Nat.mod_mod_of_dvd a (dvd_mul_of_dvd_right hqdvd p)]
            have : a % ds = b := by
              rw [Nat.ModEq] at ha_ds
              rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hb_lt)] at ha_ds
            rw [← Nat.mod_mod_of_dvd a hqdvd, this]
            exact hb_cond q hqs
        · ext
          · dsimp only
            rw [Nat.mod_mod_of_dvd a (dvd_mul_right p ds)]
            rw [Nat.ModEq] at ha_p
            rwa [Nat.mod_eq_of_lt hr_lt] at ha_p
          · dsimp only
            rw [Nat.mod_mod_of_dvd a (dvd_mul_left ds p)]
            rw [Nat.ModEq] at ha_ds
            rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hb_lt)] at ha_ds
    rw [hbij, Finset.card_product, hSp_card, ihs, Finset.card_insert_of_notMem hp, pow_succ']
