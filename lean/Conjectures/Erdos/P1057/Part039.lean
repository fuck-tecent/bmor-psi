import Conjectures.Erdos.P1057.Part038

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rpow_le_exp_sqrt (T : ℝ) :
    ∀ᶠ L : ℝ in atTop, L^T ≤ Real.exp (Real.sqrt L) := by
  filter_upwards [eventually_exp_neg_rpow_mul_rpow_le
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) < 1) T 0]
    with L hL
  simp only [neg_one_mul, neg_zero, Real.rpow_zero, ← Real.sqrt_eq_rpow] at hL
  have h := mul_le_mul_of_nonneg_left hL (Real.exp_nonneg (Real.sqrt L))
  have he : Real.exp (Real.sqrt L) * Real.exp (-Real.sqrt L) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simpa only [← mul_assoc, he, one_mul, mul_one] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rough_interval_character_power_bound {a : ℝ} (ha : 0 < a)
    (T Bsave : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, Real.exp (a*L) ≤ Y →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ ≠ 1 → (r : ℝ) ≤ L^T →
      ∀ A B : ℕ, A ≤ B → (B : ℝ) ≤ 2*Y →
        ‖∑ n ∈ (Ioc A B).filter (fun n : ℕ =>
          ∀ p ∈ n.primeFactors, Real.exp (Real.sqrt L) < (p : ℝ)),
            χ (n : ZMod r)‖ ≤ Y * L^(-Bsave) := by
  obtain ⟨K, hK, hcount⟩ := exists_rough_interval_character_bound
  have hK' : 0 ≤ 2*K+1 := by linarith
  filter_upwards [eventually_rough_cell_sieve_parameters ha,
    eventually_rough_cell_error_profile_le ha hK' (-1) (Bsave + T),
    eventually_rpow_le_exp_sqrt T, eventually_ge_atTop (1 : ℝ)]
    with L hpar hprofile hmod hL
  intro Y hY r hr χ hχ hrT A B hAB hBY
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  have hrpos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hpf : ∀ p ∈ r.primeFactors, (p : ℝ) ≤ Real.exp (Real.sqrt L) := by
    intro p hp
    exact (Nat.cast_le.mpr (Nat.le_of_dvd hrpos (Nat.dvd_of_mem_primeFactors hp))).trans
      (hrT.trans hmod)
  have hraw := hcount A B r χ hχ hpar.2.2.1 hAB hpf hpar.1 hpar.2.1
  let V := ∏ p ∈ primeBand 0 (Real.exp (Real.sqrt L)), (1 - 1/(p : ℝ))
  let M := (((B : ℝ)-A)/r.totient) * V
  let E := Real.exp (-L^(1/8 : ℝ))
  let F := Real.exp (-(a/2)*L)
  have hV0 : 0 ≤ V := (finite_prime_avoidance_product_pos _
    (fun _ hp => small_prime_pool_prime hp)).le
  have hV1 : V ≤ 1 := finite_prime_avoidance_product_le_one _
    (fun _ hp => small_prime_pool_prime hp)
  have hlen : 0 ≤ (B : ℝ)-A := sub_nonneg.mpr (Nat.cast_le.mpr hAB)
  have hphi : (1 : ℝ) ≤ r.totient := by exact_mod_cast Nat.totient_pos.mpr hrpos
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hM : M ≤ 2*Y := by
    calc
      _ ≤ ((B : ℝ)-A)/r.totient := mul_le_of_le_one_right (by positivity) hV1
      _ ≤ (B : ℝ)-A := div_le_self hlen hphi
      _ ≤ B := sub_le_self _ (Nat.cast_nonneg A)
      _ ≤ 2*Y := hBY
  have hEF : 0 ≤ E ∧ 0 ≤ F := ⟨Real.exp_nonneg _, Real.exp_nonneg _⟩
  have hlevel :
      (Real.exp (Real.sqrt L))^(4*(roughCellSieveOrder L : ℝ)+2) ≤ Y*F := by
    apply hpar.2.2.2.1.trans
    have h := mul_le_mul_of_nonneg_right hY hEF.2
    have he : Real.exp (a*L) * F = Real.exp ((a/2)*L) := by
      dsimp [F]
      rw [← Real.exp_add]
      congr 1
      ring
    rwa [he] at h
  have hpoly : (2*K+1)*(E+F) ≤ L^(-(Bsave+T)) := by
    simpa only [neg_add_cancel, Real.rpow_zero, one_mul, E, F] using hprofile
  have hinside : 2*K*E+F ≤ (2*K+1)*(E+F) := by
    nlinarith
  have hfirst : M*K*Real.exp (-(roughCellSieveOrder L : ℝ)) ≤ 2*Y*K*E :=
    mul_le_mul (mul_le_mul_of_nonneg_right hM hK.le) hpar.2.2.2.2
      (Real.exp_nonneg _) (by positivity)
  calc
    _ ≤ (r : ℝ) * (M*K*Real.exp (-(roughCellSieveOrder L : ℝ)) +
        (Real.exp (Real.sqrt L))^(4*(roughCellSieveOrder L : ℝ)+2)) := hraw
    _ ≤ L^T * (2*Y*K*E+Y*F) :=
      mul_le_mul hrT (add_le_add hfirst hlevel) (by positivity) (by positivity)
    _ = Y*L^T*(2*K*E+F) := by ring
    _ ≤ Y*L^T*((2*K+1)*(E+F)) := mul_le_mul_of_nonneg_left hinside (by positivity)
    _ ≤ Y*L^T*L^(-(Bsave+T)) := mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = Y*L^(-Bsave) := by
      rw [mul_assoc, ← Real.rpow_add hL0]
      congr 2
      ring
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_residue_pair_preimage_card (r : ℕ) [NeZero r]
    (S : Finset (ZMod r × ZMod r)) :
    (((Finset.product (range r) (range r)).filter
      (fun v : ℕ × ℕ => ((v.1 : ZMod r), (v.2 : ZMod r)) ∈ S)).card) = S.card := by
  classical
  apply card_bij (fun v _ => ((v.1 : ZMod r), (v.2 : ZMod r)))
  · intro v hv
    exact (mem_filter.mp hv).2
  · intro v hv w hw heq
    have hv' := (mem_filter.mp hv).1
    have hw' := (mem_filter.mp hw).1
    simp only [Finset.product_eq_sprod, mem_product, mem_range] at hv' hw'
    have h1 := congrArg (fun a : ZMod r × ZMod r => a.1.val) heq
    have h2 := congrArg (fun a : ZMod r × ZMod r => a.2.val) heq
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hv'.1, Nat.mod_eq_of_lt hw'.1] at h1
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hv'.2, Nat.mod_eq_of_lt hw'.2] at h2
    exact Prod.ext h1 h2
  · intro v hv
    refine ⟨(v.1.val, v.2.val), mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.product_eq_sprod, mem_product]
      exact ⟨mem_range.mpr v.1.val_lt, mem_range.mpr v.2.val_lt⟩
    · simpa only [ZMod.natCast_zmod_val, Prod.mk.eta] using hv
    · simp only [ZMod.natCast_zmod_val, Prod.mk.eta]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def natPairBaseResidues (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.product (range m) (range m)).filter (fun v => (v.1*v.2) % m = 1 % m)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def natPairBadResidues (p : ℕ) (rough banned : Bool) : Finset (ℕ × ℕ) :=
  (Finset.product (range p) (range p)).filter (fun v =>
    (rough = true ∧ (v.1*v.2) % p = 0) ∨ (banned = true ∧ (v.1*v.2) % p = 1 % p))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_pair_base_residue_card (m : ℕ) [NeZero m] :
    (natPairBaseResidues m).card = m.totient := by
  classical
  have hset : natPairBaseResidues m =
      (Finset.product (range m) (range m)).filter (fun v : ℕ × ℕ =>
        ((v.1 : ZMod m), (v.2 : ZMod m)) ∈
          (univ : Finset (ZMod m × ZMod m)).filter (fun w => w.1*w.2 = 1)) := by
    apply filter_congr
    intro v _
    simp only [mem_filter, mem_univ, true_and]
    have he : ((v.1*v.2 : ℕ) : ZMod m) = 1 ↔ (v.1*v.2) % m = 1 % m := by
      simpa only [Nat.cast_one] using ZMod.natCast_eq_natCast_iff' (v.1*v.2) 1 m
    simpa only [Nat.cast_mul] using he.symm
  rw [hset, nat_residue_pair_preimage_card, finite_mul_one_pair_card, ZMod.card_units_eq_totient]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_pair_bad_residue_density (p : ℕ) [Fact p.Prime] (rough banned : Bool) :
    ((natPairBadResidues p rough banned).card : ℝ) / (p : ℝ)^2 =
      pairSieveDensity p rough banned := by
  classical
  have hset : natPairBadResidues p rough banned =
      (Finset.product (range p) (range p)).filter (fun v : ℕ × ℕ =>
        ((v.1 : ZMod p), (v.2 : ZMod p)) ∈ pairSieveBadResidues p rough banned) := by
    apply filter_congr
    intro v _
    simp only [pairSieveBadResidues, mem_filter, mem_univ, true_and]
    have h0 : ((v.1*v.2 : ℕ) : ZMod p) = 0 ↔ (v.1*v.2) % p = 0 := by
      simpa only [Nat.cast_zero, Nat.zero_mod] using ZMod.natCast_eq_natCast_iff' (v.1*v.2) 0 p
    have h1 : ((v.1*v.2 : ℕ) : ZMod p) = 1 ↔ (v.1*v.2) % p = 1 % p := by
      simpa only [Nat.cast_one] using ZMod.natCast_eq_natCast_iff' (v.1*v.2) 1 p
    simp only [← Nat.cast_mul, h0, h1]
  rw [hset, nat_residue_pair_preimage_card, pair_sieve_density_eq_card]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_pair_base_residue_bounds (m : ℕ) {v : ℕ × ℕ}
    (hv : v ∈ natPairBaseResidues m) : v.1 < m ∧ v.2 < m := by
  have h := (mem_filter.mp hv).1
  simpa only [Finset.product_eq_sprod, mem_product, mem_range] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_pair_bad_residue_bounds (p : ℕ) (rough banned : Bool) {v : ℕ × ℕ}
    (hv : v ∈ natPairBadResidues p rough banned) : v.1 < p ∧ v.2 < p := by
  have h := (mem_filter.mp hv).1
  simpa only [Finset.product_eq_sprod, mem_product, mem_range] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_pair_sieve_residue_card (m : ℕ) [NeZero m]
    (P : Finset ℕ) (rough banned : ℕ → Bool)
    (hP : ∀ p ∈ P, p.Prime) (hPm : ∀ p ∈ P, ¬p ∣ m) :
    (natPairSieveResidues m (natPairBaseResidues m) P
      (fun p => natPairBadResidues p (rough p) (banned p))).card =
      m.totient * ∏ p ∈ P, (natPairBadResidues p (rough p) (banned p)).card := by
  rw [nat_pair_sieve_residues_card m (Nat.pos_of_ne_zero (NeZero.ne m)) _
    (fun _ hv => nat_pair_base_residue_bounds m hv) P _ hP hPm
    (fun p _ _ hv => nat_pair_bad_residue_bounds p (rough p) (banned p) hv),
    nat_pair_base_residue_card]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulli_mask_inverse_avoidance (P : Finset ℕ) (q : ℝ)
    (hP : ∀ p ∈ P, 2 ≤ p) :
    (∑ S ∈ P.powerset, bernoulliSubsetWeight q P S *
      ∏ p ∈ S, (1 - 1/(p : ℝ))⁻¹) =
      ∏ p ∈ P, (1 + q/((p : ℝ)-1)) := by
  rw [show (∑ S ∈ P.powerset, bernoulliSubsetWeight q P S *
      ∏ p ∈ S, (1 - 1/(p : ℝ))⁻¹) =
      ∏ p ∈ P, ((1-q)+q*(1-1/(p : ℝ))⁻¹) from
    subset_weighted_product_expansion P q (1-q) (fun p => (1-1/(p : ℝ))⁻¹)]
  apply prod_congr rfl
  intro p hp
  have hpR : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hP p hp)
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ)-1 ≠ 0 := by linarith
  field_simp
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulli_mask_contains {α : Type*} [DecidableEq α]
    (P F : Finset α) (hF : F ⊆ P) (q : ℝ) :
    (∑ S ∈ P.powerset, if F ⊆ S then bernoulliSubsetWeight q P S else 0) = q^F.card := by
  classical
  let b : α → ℝ := fun p => if p ∈ F then 0 else 1-q
  have hcomp (S : Finset α) (hS : S ⊆ P) :
      (∏ p ∈ P \ S, b p) = if F ⊆ S then (1-q)^(P.card-S.card) else 0 := by
    by_cases hFS : F ⊆ S
    · rw [if_pos hFS]
      calc
        _ = ∏ _p ∈ P \ S, (1-q) := by
          apply prod_congr rfl
          intro p hp
          exact if_neg (fun hpF => (mem_sdiff.mp hp).2 (hFS hpF))
        _ = _ := by rw [prod_const, card_sdiff_of_subset hS]
    · rw [if_neg hFS]
      obtain ⟨p, hpF, hpS⟩ := Set.not_subset.mp hFS
      exact prod_eq_zero (mem_sdiff.mpr ⟨hF hpF, hpS⟩) (if_pos hpF)
  have hid : (∏ p ∈ P, (q + b p)) = q^F.card := by
    have hp : (∏ p ∈ P, (q + b p)) = ∏ p ∈ P, if p ∈ F then q else 1 := by
      apply prod_congr rfl
      intro p _
      by_cases hp : p ∈ F <;> simp [b, hp]
    rw [hp, ← prod_filter]
    have hfilter : P.filter (fun p => p ∈ F) = F := filter_mem_eq_inter.trans (inter_eq_right.mpr hF)
    rw [hfilter, prod_const]
  rw [← hid, prod_add]
  apply sum_congr rfl
  intro S hS
  rw [hcomp S (mem_powerset.mp hS), prod_const]
  by_cases hFS : F ⊆ S <;> simp [hFS, bernoulliSubsetWeight]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def maskedPairPrimes (m : ℕ) (z : ℝ) : Finset ℕ :=
  (primeBand 0 z).filter (fun p => p ≠ 2 ∧ ¬p ∣ m)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def maskedPairRoughPrimes (m : ℕ) (W z : ℝ) : Finset ℕ := by
  classical
  exact (maskedPairPrimes m z).filter (fun p : ℕ => (p : ℝ) ≤ W)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def maskedPairBannedPrimes (m : ℕ) (z : ℝ) (A : Finset ℕ) : Finset ℕ :=
  maskedPairPrimes m z \ A
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_masked_pair_primes {m p : ℕ} {z : ℝ} (hz : 0 ≤ z) :
    p ∈ maskedPairPrimes m z ↔ p.Prime ∧ (p : ℝ) ≤ z ∧ p ≠ 2 ∧ ¬p ∣ m := by
  simp only [maskedPairPrimes, mem_filter, mem_primeBand_iff le_rfl hz]
  constructor
  · rintro ⟨⟨hp, _, hpz⟩, hp2, hpm⟩
    exact ⟨hp, hpz, hp2, hpm⟩
  · rintro ⟨hp, hpz, hp2, hpm⟩
    exact ⟨⟨hp, Nat.cast_pos.mpr hp.pos, hpz⟩, hp2, hpm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem masked_pair_rough_omission (m : ℕ) (hm : m ≠ 0) (W z : ℝ)
    (hW : 0 ≤ W) (hWz : W ≤ z) :
    (∏ p ∈ maskedPairRoughPrimes m W z, (1 - 1/(p : ℝ))) ≤
      2 * (∏ p ∈ primeBand 0 W, (1 - 1/(p : ℝ))) *
        (∏ p ∈ m.primeFactors, (1 - 1/(p : ℝ))⁻¹) := by
  classical
  have hz := hW.trans hWz
  have hQ : ∀ p ∈ primeBand 0 W, 2 ≤ p := fun p hp =>
    ((mem_primeBand_iff le_rfl hW p).mp hp).1.two_le
  have hP : ∀ p ∈ maskedPairRoughPrimes m W z, 2 ≤ p := fun p hp =>
    ((mem_masked_pair_primes hz).mp (mem_filter.mp hp).1).1.two_le
  have hmP : ∀ p ∈ m.primeFactors, 2 ≤ p := fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
  have hE : ∀ p ∈ insert 2 m.primeFactors, 2 ≤ p := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact le_rfl
    · exact hmP p hp
  have hcover : primeBand 0 W \ insert 2 m.primeFactors ⊆ maskedPairRoughPrimes m W z := by
    intro p hp
    obtain ⟨hpW, hpE⟩ := mem_sdiff.mp hp
    obtain ⟨hprime, _, hpW⟩ := (mem_primeBand_iff le_rfl hW p).mp hpW
    have hp2 : p ≠ 2 := fun he => hpE (mem_insert.mpr (Or.inl he))
    have hpm : ¬p ∣ m := fun hd => hpE (mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hprime, hd, hm⟩))
    exact mem_filter.mpr ⟨(mem_masked_pair_primes hz).mpr ⟨hprime, hpW.trans hWz, hp2, hpm⟩, hpW⟩
  have hb := finite_avoidance_omission_bound _ _ _ hP hQ hE hcover
  have hc := mul_le_mul_of_nonneg_left (inverse_avoidance_insert_two_le m.primeFactors hmP)
    (prod_nonneg (fun p hp => (avoidance_factor_bounds (hQ p hp)).1.le))
  exact hb.trans (hc.trans_eq (by ring))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem masked_pair_banned_omission (m : ℕ) (hm : m ≠ 0) (z : ℝ) (hz : 0 ≤ z)
    (A : Finset ℕ) (hA : ∀ p ∈ A, 2 ≤ p) :
    (∏ p ∈ maskedPairBannedPrimes m z A, (1 - 1/(p : ℝ))) ≤
      2 * (∏ p ∈ primeBand 0 z, (1 - 1/(p : ℝ))) *
        (∏ p ∈ m.primeFactors, (1 - 1/(p : ℝ))⁻¹) *
        (∏ p ∈ A, (1 - 1/(p : ℝ))⁻¹) := by
  have hQ : ∀ p ∈ primeBand 0 z, 2 ≤ p := fun p hp =>
    ((mem_primeBand_iff le_rfl hz p).mp hp).1.two_le
  have hP : ∀ p ∈ maskedPairBannedPrimes m z A, 2 ≤ p := fun p hp =>
    ((mem_masked_pair_primes hz).mp (mem_sdiff.mp hp).1).1.two_le
  have hmP : ∀ p ∈ m.primeFactors, 2 ≤ p := fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
  have hU : ∀ p ∈ m.primeFactors ∪ A, 2 ≤ p := fun p hp => (mem_union.mp hp).elim (hmP p) (hA p)
  have hE : ∀ p ∈ insert 2 (m.primeFactors ∪ A), 2 ≤ p := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact le_rfl
    · exact hU p hp
  have hcover : primeBand 0 z \ insert 2 (m.primeFactors ∪ A) ⊆ maskedPairBannedPrimes m z A := by
    intro p hp
    obtain ⟨hpz, hpE⟩ := mem_sdiff.mp hp
    obtain ⟨hprime, _, hpz⟩ := (mem_primeBand_iff le_rfl hz p).mp hpz
    have hp2 : p ≠ 2 := fun he => hpE (mem_insert.mpr (Or.inl he))
    have hpm : ¬p ∣ m := fun hd => hpE (mem_insert_of_mem (mem_union_left _
      (Nat.mem_primeFactors.mpr ⟨hprime, hd, hm⟩)))
    have hpA : p ∉ A := fun hh => hpE (mem_insert_of_mem (mem_union_right _ hh))
    exact mem_sdiff.mpr ⟨(mem_masked_pair_primes hz).mpr ⟨hprime, hpz, hp2, hpm⟩, hpA⟩
  have hb := finite_avoidance_omission_bound _ _ _ hP hQ hE hcover
  have hI := (inverse_avoidance_insert_two_le (m.primeFactors ∪ A) hU).trans
    (mul_le_mul_of_nonneg_left (inverse_avoidance_union_le m.primeFactors A hmP hA) (by norm_num))
  have hc := mul_le_mul_of_nonneg_left hI
    (prod_nonneg (fun p hp => (avoidance_factor_bounds (hQ p hp)).1.le))
  exact hb.trans (hc.trans_eq (by ring))
end Bounty
end
section
open Finset
namespace Bounty
section
variable
  {L : ℝ}
  (hL : 1 ≤ L)
  (m : ℕ)
  (hm : m ≠ 0)
  (hmL : (m : ℝ) ≤ Real.exp L)
  (hmin : ∀ p ∈ m.primeFactors, L^2 ≤ (p : ℝ))
include L hL m hm hmL hmin
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem large_prime_modulus_inverse_bound  :
    (∏ p ∈ m.primeFactors, (1 - 1/(p : ℝ))⁻¹) ≤ Real.exp 4 := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hlog : Real.log (m : ℝ) ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log hm0 hmL
  have hcard : (m.primeFactors.card : ℝ) ≤ 2*L :=
    (primeFactors_card_le_two_log (Nat.pos_of_ne_zero hm)).trans (by linarith)
  have hsum : (∑ p ∈ m.primeFactors, 1/(p : ℝ)) ≤ 2 := by
    calc
      _ ≤ ∑ _p ∈ m.primeFactors, 1/L^2 := sum_le_sum (fun p hp =>
        one_div_le_one_div_of_le (sq_pos_of_pos hL0) (hmin p hp))
      _ = (m.primeFactors.card : ℝ) * (1/L^2) := by simp
      _ ≤ (2*L) * (1/L^2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ 2 := by
        rw [mul_one_div]
        apply (div_le_iff₀ (sq_pos_of_pos hL0)).mpr
        nlinarith
  have hb := finite_inverse_avoidance_le_exp m.primeFactors
    (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
  exact hb.trans (Real.exp_le_exp.mpr (by linarith))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem large_prime_modulus_inverse_cube_bound  :
    (∏ p ∈ m.primeFactors, (1 - 1/(p : ℝ))⁻¹)^3 ≤ Real.exp 12 := by
  have hI0 : 0 ≤ ∏ p ∈ m.primeFactors, (1 - 1/(p : ℝ))⁻¹ :=
    prod_nonneg (fun p hp => inv_nonneg.mpr
      (avoidance_factor_bounds (Nat.mem_primeFactors.mp hp).1.two_le).1.le)
  have h := pow_le_pow_left₀ hI0 (large_prime_modulus_inverse_bound hL m hm hmL hmin) 3
  calc
    _ ≤ (Real.exp 4)^3 := h
    _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_D_split
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (source : RepeatedBigLists P J ell)
    (a : ∀ i : A, P i.val.1) (b : ∀ i : B, P i.val.1) :
    repeatedBigD (repeatedBigAuxCut A B) source
        ((repeatedBigAuxSplitEquiv P A B hU hAB).symm (a, b)) =
      (∏ i : ↥(repeatedBigFlatActive J ell \ (A ∪ B)),
        (repeatedBigFlatEquiv P J ell source i.val).val) *
      (∏ i : A, (a i).val) * (∏ i : B, (b i).val) := by
  unfold repeatedBigD
  rw [prod_mul_distrib, repeated_big_shared_label_product_flat,
    repeatedBigAuxCut_shared, repeatedBigAuxSplitEquiv_symm_label_prod]
  exact (mul_assoc _ _ _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_unbanned_kernel_eq
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (Q : ℕ) (h : ℝ)
    (keptA keptB : Finset (RepeatedBigFlatIndex G J ell) → Finset ℤ)
    (ζ Θ : ℝ) (source target : RepeatedBigLists P J ell) :
    (∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
      repeatedBigUnbannedKernel V (fun _ _ => 1) (repeatedBigAuxCut A B) ζ
        (repeatedBigPrimeCoefficient P V A B hU hAB Q h (keptA A) (keptB B))
        aux source target * physicalReturnPhase Θ (repeatedBigD (repeatedBigAuxCut A B) source aux)) =
      primeAsymmetricComparisonKernel (fun i : RepeatedBigFlatIndex G J ell => P i.1)
        (fun i => V i.1) (repeatedBigFlatActive J ell) Q h keptA keptB ζ Θ A B
        (repeatedBigFlatEquiv P J ell source) (repeatedBigFlatEquiv P J ell target) := by
  rw [prime_asymmetric_comparison_kernel_eq_aux_sum]
  have hc := repeated_big_shared_compatible_flat (repeatedBigAuxCut A B) source target
  rw [repeatedBigAuxCut_shared] at hc
  by_cases hxy : repeatedBigSharedCompatible (repeatedBigAuxCut A B) source target
  · rw [if_pos (hc.mp hxy)]
    calc
      _ = ∑ ab : (∀ i : A, P i.val.1) × (∀ i : B, P i.val.1),
          repeatedBigUnbannedKernel V (fun _ _ => 1) (repeatedBigAuxCut A B) ζ
            (repeatedBigPrimeCoefficient P V A B hU hAB Q h (keptA A) (keptB B))
            ((repeatedBigAuxSplitEquiv P A B hU hAB).symm ab) source target *
          physicalReturnPhase Θ (repeatedBigD (repeatedBigAuxCut A B) source
            ((repeatedBigAuxSplitEquiv P A B hU hAB).symm ab)) :=
        ((repeatedBigAuxSplitEquiv P A B hU hAB).symm.sum_comp _).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        unfold repeatedBigUnbannedKernel
        rw [if_pos hxy, repeatedBigAuxSplitEquiv_symm_mass,
          repeated_big_target_mass_flat, repeatedBigAuxCut_shared,
          repeated_big_prime_coefficient_split, repeated_big_prime_D_split]
        rfl
  · rw [if_neg (fun h => hxy (hc.mpr h))]
    apply sum_eq_zero
    intro aux _
    simp only [repeatedBigUnbannedKernel, if_neg hxy, zero_mul]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_floor_le_inverse_prime_product (z : ℝ) (hz : 0 ≤ z) :
    (harmonic ⌊z⌋₊ : ℝ) ≤ ∏ p ∈ primeBand 0 z, (1 - 1/(p : ℝ))⁻¹ := by
  classical
  have hP : ∀ p ∈ primeBand 0 z, p.Prime := fun p hp =>
    ((mem_primeBand_iff le_rfl hz p).mp hp).1
  have hS : ∀ n ∈ Icc 1 ⌊z⌋₊, n ∈ Nat.factoredNumbers (primeBand 0 z) := by
    intro n hn
    obtain ⟨hn1, hnz⟩ := mem_Icc.mp hn
    apply Nat.mem_factoredNumbers_iff_forall_le.mpr
    refine ⟨by omega, ?_⟩
    intro p hpn hp _
    exact (mem_primeBand_iff le_rfl hz p).mpr
      ⟨hp, Nat.cast_pos.mpr hp.pos, (Nat.cast_le.mpr (hpn.trans hnz)).trans (Nat.floor_le hz)⟩
  have hfinite : (∑ n ∈ Icc 1 ⌊z⌋₊, (n : ℝ)^(-(1 : ℝ))) ≤
      ∑' n : Nat.factoredNumbers (primeBand 0 z), (n.val : ℝ)^(-(1 : ℝ)) := by
    rw [← sum_subtype_of_mem (fun n : ℕ => (n : ℝ)^(-(1 : ℝ))) hS]
    apply (smooth_rpow_summable_and_sum _ hP (by norm_num : (0 : ℝ) < 1)).1.sum_le_tsum
    intro n _
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [(smooth_rpow_summable_and_sum _ hP (by norm_num : (0 : ℝ) < 1)).2] at hfinite
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    Real.rpow_neg_one, one_div] using hfinite
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_prime_avoidance_upper {z : ℝ} (hz : 1 < z) :
    (∏ p ∈ primeBand 0 z, (1 - 1/(p : ℝ))) ≤ 1/Real.log z := by
  have hz0 := (zero_lt_one.trans hz).le
  have hP : ∀ p ∈ primeBand 0 z, 2 ≤ p := fun p hp =>
    ((mem_primeBand_iff le_rfl hz0 p).mp hp).1.two_le
  have hV0 : 0 ≤ ∏ p ∈ primeBand 0 z, (1 - 1/(p : ℝ)) :=
    prod_nonneg (fun p hp => (avoidance_factor_bounds (hP p hp)).1.le)
  have hid : (∏ p ∈ primeBand 0 z, (1 - 1/(p : ℝ))) *
      (∏ p ∈ primeBand 0 z, (1 - 1/(p : ℝ))⁻¹) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one (fun p hp => mul_inv_cancel₀ (avoidance_factor_bounds (hP p hp)).1.ne')
  have hlog := (log_le_harmonic_floor z hz0).trans (harmonic_floor_le_inverse_prime_product z hz0)
  have hm := mul_le_mul_of_nonneg_left hlog hV0
  rw [hid] at hm
  exact (le_div_iff₀ (Real.log_pos hz)).mpr hm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_prime_avoidance_exp_upper {t : ℝ} (ht : 0 < t) :
    (∏ p ∈ primeBand 0 (Real.exp t), (1 - 1/(p : ℝ))) ≤ 1/t := by
  simpa only [Real.log_exp] using full_prime_avoidance_upper (Real.one_lt_exp_iff.mpr ht)
end Bounty
end
section
namespace Bounty
section Ledger
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, DecidableEq (P g)]
    (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
    (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedLedgerPathBirthLabel
    (x : FullMixedLedgerState n (M := M) B)
    (p : FullMixedLedgerPath n S B A Δ D steps x)
    (a : FullMixedBirthAddress S B steps) : Option ((g : Fin N) × P g) :=
  (fullMixedLedgerPathBornData n S B A Δ D steps x p a).map (fullMixedBornPrime n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ledger_birth_label_projection
    (H : (g : Fin N) → Finset (P g))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullMixedLedgerPath n S B A Δ D steps (H, x))
    (a : FullMixedBirthAddress S B steps) :
    fullMixedLedgerPathBirthLabel n S B A Δ D steps (H, x) p a =
      fullMixedPathBirthLabel n S B A Δ D steps x
        (finiteLedgerEventPathEquiv (FullPermutationMixedEvent n S B A Δ D)
          (fullPermutationMixedEventTarget n S B A Δ D)
          (fullMixedLedgerUpdate n S B A Δ D) steps H x p) a := by
  unfold fullMixedLedgerPathBirthLabel fullMixedPathBirthLabel
  rw [full_mixed_ledger_birth_projection]
end Ledger
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_micro_assignment_product_ne_zero (c L : ℝ) (r jStar J : ℕ)
    (x : ∀ i, candidateMicroAssignmentChoices c L r jStar J i) :
    orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  cases i with
  | inl slot =>
    exact candidate_Q_slot_nonzero c L r jStar
      (⟨slot.1.val, (mem_filter.mp slot.1.property).1⟩, slot.2) (x (Sum.inl slot)).property
  | inr g =>
    exact (mem_filter.mp (x (Sum.inr g)).property).2.ne_zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_micro_assignment_total_weight {c : ℝ} (hc : 0 < c) (r J : ℕ)
    (hJ : (12/5 : ℝ)*(r : ℝ)*c/(2 : ℝ)^J ≤ 1/25) :
    ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ,
      (∑ _x : ∀ i, candidateMicroAssignmentChoices c L r jStar J i,
        1 / candidateMicroAssignmentNormalization c L r J) ≤
        Real.exp ((1/20 : ℝ)*L) * candidateMicroQHarmonicMass c L r jStar J := by
  filter_upwards [eventually_candidate_micro_assignment_size hc r J hJ,
    eventually_candidate_micro_assignment_normalization hc] with L hsize hnorm
  intro jStar
  obtain ⟨hnorm0, hnormeq⟩ := hnorm r jStar J
  have hpoint (x : ∀ i, candidateMicroAssignmentChoices c L r jStar J i) :
      1 / candidateMicroAssignmentNormalization c L r J ≤
        Real.exp ((1/20 : ℝ)*L) * ((1 / candidateMicroAssignmentNormalization c L r J) /
          (orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x : ℝ)) := by
    have hD : (0 : ℝ) < orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (candidate_micro_assignment_product_ne_zero c L r jStar J x))
    calc
      _ = (orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x : ℝ) *
          ((1 / candidateMicroAssignmentNormalization c L r J) /
            (orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hsize jStar x) (by positivity)
  calc
    _ ≤ ∑ x : ∀ i, candidateMicroAssignmentChoices c L r jStar J i,
        Real.exp ((1/20 : ℝ)*L) * ((1 / candidateMicroAssignmentNormalization c L r J) /
          (orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x : ℝ)) :=
      sum_le_sum (fun x _ => hpoint x)
    _ = Real.exp ((1/20 : ℝ)*L) *
        (∑ x : ∀ i, candidateMicroAssignmentChoices c L r jStar J i,
          (1 / candidateMicroAssignmentNormalization c L r J) /
          (orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x : ℝ)) := (mul_sum _ _ _).symm
    _ = _ := by rw [hnormeq]
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_micro_cutoff {c : ℝ} (hc : 0 < c) (r : ℕ) :
    ∃ J : ℕ, ∃ θ : ℝ, 0 < θ ∧
      (6/5 : ℝ)*c/(2 : ℝ)^J < θ ∧ θ < 2*c/(2 : ℝ)^J ∧
      10*θ ≤ 1/20 ∧ (12/5 : ℝ)*(r : ℝ)*c/(2 : ℝ)^J ≤ 1/25 := by
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt
    (max (320*c) (60*(r : ℝ)*c)) (by norm_num : (1 : ℝ) < 2)
  have hpow : (0 : ℝ) < 2^J := by positivity
  have hlarge : 320*c < (2 : ℝ)^J := (le_max_left _ _).trans_lt hJ
  have hsize : 60*(r : ℝ)*c < (2 : ℝ)^J := (le_max_right _ _).trans_lt hJ
  refine ⟨J, (8/5 : ℝ)*c/(2 : ℝ)^J, by positivity, ?_, ?_, ?_, ?_⟩
  · exact (div_lt_div_iff_of_pos_right hpow).mpr (by linarith)
  · exact (div_lt_div_iff_of_pos_right hpow).mpr (by linarith)
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ hpow).mpr
    linarith
  · apply (div_le_iff₀ hpow).mpr
    linarith
end Bounty
end
section
open scoped BigOperators
open Classical
namespace Bounty
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
    (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
    (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
    (encode : ((g : Fin N) × P g) → ℤ)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (paths : Finset (FullPermutationMixedPath n S B A Δ D steps x))
    (w : FullPermutationMixedPath n S B A Δ D steps x → ℂ)
end Bounty
end
section
open scoped BigOperators
open Classical
namespace Bounty
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
    (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
    (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedBirthAffectedOperations
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps))) :
    Finset (Fin steps.length) :=
  birthForestAffectedOperations code (fullMixedIndexedBirthOwner S B steps)
variable (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
    (θ : (Fin (Fintype.card (FullMixedBirthAddress S B steps)) ×
      Fin (Fintype.card (FullMixedBirthAddress S B steps))) → ℝ)
    (encode : ((g : Fin N) × P g) → ℤ)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps x)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanFullMemoryCutoff {G R : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell B : ℕ}
    (f : CleanFullMemoryState P J ell B → R → ℂ)
    (x : CleanFullMemoryState P J ell B) (r : R) : ℂ :=
  productMemoryCutoff (fun y => f y r) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_cutoff_slice {G R : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell B : ℕ}
    (f : CleanFullMemoryState P J ell B → R → ℂ)
    (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val)) :
    cleanFullMemorySlice (cleanFullMemoryCutoff f) N p =
      if (∑ g, (N g).val) ≤ B then cleanFullMemorySlice f N p else 0 := by
  by_cases h : (∑ g, (N g).val) ≤ B
  · rw [if_pos h]
    funext source r
    simp only [cleanFullMemorySlice, cleanFullMemoryCutoff, productMemoryCutoff,
      cleanFullMemoryState_total_memory]
    exact if_pos h
  · rw [if_neg h]
    funext source r
    simp only [cleanFullMemorySlice, cleanFullMemoryCutoff, productMemoryCutoff,
      cleanFullMemoryState_total_memory, Pi.zero_apply]
    exact if_neg h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_cutoff_idempotent {G R : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell B : ℕ}
    (f : CleanFullMemoryState P J ell B → R → ℂ) :
    cleanFullMemoryCutoff (cleanFullMemoryCutoff f) = cleanFullMemoryCutoff f := by
  funext x r
  exact congrFun (productMemoryCutoff_idempotent (fun y => f y r)) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_cutoff_active_map {G R : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell B : ℕ}
    (f : CleanFullMemoryState P J ell B → R → ℂ) :
    cleanFullMemoryCutoff (cleanFullMemoryActiveMap f) =
      cleanFullMemoryActiveMap (cleanFullMemoryCutoff f) := by
  funext x r
  by_cases h : productTotalMemory x ≤ B <;>
    simp only [cleanFullMemoryCutoff, cleanFullMemoryActiveMap, productMemoryCutoff,
      fullActiveAverage, fullActivePermutation_total_memory, h, if_true, if_false,
      mul_zero, sum_const_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_cutoff_damped_action {I S G : Type*}
    [Fintype I] [Fintype S] [Fintype G]
    {Ps : S → Finset ℕ} {Pb : G → Finset ℕ} {J ell B : ℕ}
    (Vb : G → ℝ) (b : ∀ g, Pb g → ℝ) (C : I → G → Finset (Fin J))
    (ζ θ ρ : ℝ) (k : ℤ)
    (K : ∀ i, RepeatedBigLists Pb J ell → RepeatedBigLists Pb J ell → PhysicalAuxLabels Pb (C i) → ℂ)
    (d : PhysicalSharedLists Ps J)
    (f : CleanFullMemoryState Pb J ell B → PhysicalResidues Ps → ℂ) :
    cleanFullMemoryCutoff (cleanFullMemoryPatternDampedAction Vb b C ζ θ ρ k K d f) =
      cleanFullMemoryPatternDampedAction Vb b C ζ θ ρ k K d (cleanFullMemoryCutoff f) := by
  apply clean_full_memory_slice_ext
  intro N p
  rw [clean_full_memory_cutoff_slice]
  unfold cleanFullMemoryPatternDampedAction
  rw [clean_full_memory_lift_slice, clean_full_memory_lift_slice, clean_full_memory_cutoff_slice]
  by_cases h : (∑ g, (N g).val) ≤ B
  · simp only [if_pos h]
  · simp only [if_neg h]
    funext source r
    simp only [cleanHybridPatternDampedAction, Pi.zero_apply, mul_zero, sum_const_zero]
section
variable
  {I S G : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : Fintype S]
  [sharedInstance3 : Fintype G]
  [sharedInstance4 : DecidableEq G]
  {Ps : S → Finset ℕ}
  {Pb : G → Finset ℕ}
  {J ell B : ℕ}
  (Vb : G → ℝ)
  (b : ∀ g, Pb g → ℝ)
  (C : I → G → Finset (Fin J))
  (ζ θ ρ : ℝ)
  (k : ℤ)
  (K : ∀ i, RepeatedBigLists Pb J ell → RepeatedBigLists Pb J ell → PhysicalAuxLabels Pb (C i) → ℂ)
  (d : PhysicalSharedLists Ps J)
  (f : CleanFullMemoryState Pb J ell B → PhysicalResidues Ps → ℂ)
include I S G sharedInstance1 sharedInstance2 sharedInstance3 sharedInstance4 Ps Pb J ell B Vb b C ζ θ ρ k K d f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_cutoff_projected_damped_action  :
    cleanFullMemoryCutoff (cleanFullMemoryActiveMap
      (cleanFullMemoryPatternDampedAction Vb b C ζ θ ρ k K d (cleanFullMemoryActiveMap f))) =
      cleanFullMemoryActiveMap (cleanFullMemoryPatternDampedAction Vb b C ζ θ ρ k K d
        (cleanFullMemoryActiveMap (cleanFullMemoryCutoff f))) := by
  rw [clean_full_memory_cutoff_active_map, clean_full_memory_cutoff_damped_action,
    clean_full_memory_cutoff_active_map]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_double_cutoff_projected_damped_action  :
    cleanFullMemoryCutoff (cleanFullMemoryActiveMap (cleanFullMemoryPatternDampedAction
      Vb b C ζ θ ρ k K d (cleanFullMemoryActiveMap (cleanFullMemoryCutoff f)))) =
      cleanFullMemoryCutoff (cleanFullMemoryActiveMap
        (cleanFullMemoryPatternDampedAction Vb b C ζ θ ρ k K d (cleanFullMemoryActiveMap f))) := by
  rw [← clean_full_memory_cutoff_projected_damped_action,
    clean_full_memory_cutoff_idempotent]
end
section
variable
  {G R : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  [sharedInstance3 : Fintype R]
  {P : G → Finset ℕ}
  {J ell B : ℕ}
  [sharedInstance6 : ∀ g (p : P g), NeZero p.val]
  (μ ν : ∀ g, P g → ℝ)
  (hμ : ∀ g p, 0 ≤ μ g p)
  (hν : ∀ g p, 0 ≤ ν g p)
include G R sharedInstance1 sharedInstance2 sharedInstance3 P J ell B sharedInstance6 μ ν hμ hν
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_cutoff_norm_le
    (f : CleanFullMemoryState P J ell B → R → ℂ) :
    cleanWeightedNorm (productMemoryWeight μ (fun g z => ν g z.1)) (cleanFullMemoryCutoff f) ≤
      cleanWeightedNorm (productMemoryWeight μ (fun g z => ν g z.1)) f := by
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _
    (productMemoryWeight_nonneg μ (fun g z => ν g z.1) hμ (fun g z => hν g z.1) x)
  apply sum_le_sum
  intro r _
  exact pow_le_pow_left₀ (norm_nonneg _) (productMemoryCutoff_norm_le (fun y => f y r) x) 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_cutoff_sandwich_norm_le
    (A : (CleanFullMemoryState P J ell B → R → ℂ) → CleanFullMemoryState P J ell B → R → ℂ)
    (M : ℝ) (hM : 0 ≤ M)
    (hA : ∀ f, cleanWeightedNorm (productMemoryWeight μ (fun g z => ν g z.1)) (A f) ≤
      M * cleanWeightedNorm (productMemoryWeight μ (fun g z => ν g z.1)) f)
    (f : CleanFullMemoryState P J ell B → R → ℂ) :
    cleanWeightedNorm (productMemoryWeight μ (fun g z => ν g z.1))
        (cleanFullMemoryCutoff (A (cleanFullMemoryCutoff f))) ≤
      M * cleanWeightedNorm (productMemoryWeight μ (fun g z => ν g z.1)) f :=
  (clean_full_memory_cutoff_norm_le μ ν hμ hν _).trans
    ((hA _).trans (mul_le_mul_of_nonneg_left (clean_full_memory_cutoff_norm_le μ ν hμ hν f) hM))
end
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_micro_Q_product_free {c L : ℝ} (hcL : 0 ≤ c*L)
    (hpool : ∀ p ∈ (candidatePIndices c L).biUnion (candidatePBand (c*L)),
      (p : ℝ) ≤ Real.exp (Real.sqrt L)) (r jStar J : ℕ)
    (x : ∀ i, candidateMicroQSlotChoices c L r jStar J i) :
    Disjoint (orderedSlotProduct (candidateMicroQSlotChoices c L r jStar J) x).primeFactors
      ((candidatePIndices c L).biUnion (candidatePBand (c*L))) := by
  classical
  apply disjoint_left.mpr
  intro p hp hP
  obtain ⟨hpp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨slot, _, hpslot⟩ := ((Nat.prime_iff.mp hpp).dvd_finsetProd_iff (fun slot => (x slot).val)).mp hpdvd
  let s : (candidateQIndices c L) × Fin r :=
    (⟨slot.1.val, (mem_filter.mp slot.1.property).1⟩, slot.2)
  have hmem : p ∈ (x slot).val.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hpp, hpslot, candidate_Q_slot_nonzero c L r jStar s (x slot).property⟩
  exact disjoint_left.mp (candidate_Q_slot_primeFactors_disjoint hcL hpool s (x slot).property) hmem hP
end Bounty
end
section
open scoped Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, DecidableEq (P g)]
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (k : K) (target : (g : Fin N) → Fin (S k g)ᶜ.card → P g)
  (H : (g : Fin N) → Finset (P g))
  (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
  (e : FullPermutationMixedEvent (J := J) n S B A Δ D (some (.inr k)) s)
end Full
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_active_clean_event_sum {G : Type*} [Fintype G] [dG : DecidableEq G]
    {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {M : G → ℕ}
    (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : SharedActiveLabels P S → Type*) [∀ c, Fintype (A c)]
    (Δ D : ∀ c, A c → G → ℤ)
    (ω : ∀ c, A c → ℝ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
    (θ : ∀ c, A c → (∀ g, Fin (S g)ᶜ.card → P g) → ℂ)
    (f : ∀ c, A c → ProductBoundedOrderedState P
      (fun g => UnrestrictedResidueParticle (n g)) M B → ℂ)
    (hf : ∀ c a, ProductMemorySymmetric (f c a))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    let c := (productActiveMemorySplit S B x).1
    let s := (productActiveMemorySplit S B x).2
    (∑ e : FullActiveEdgeEvent n S B A Δ D x,
      (fullActiveEdgeEventWeight n S B A Δ D ω μ ρ V x e : ℂ) *
        (if ∀ g, (e.2 g).1 = ∅ ∧ (e.2 g).2.1 = ∅ then
          θ c e.1 (fun g =>
            (unrestrictedJointEventTarget n (Δ c e.1) (D c e.1)
              (fun g => (S g)ᶜ.card) B s e.2 g).1) else 0) *
        f c e.1 (fullActiveEdgeEventTarget n S B A Δ D x e)) =
      if productTotalMemory x ≤ B then
        ∑ a : A c, (ω c a : ℂ) *
          (∏ g, (unrestrictedBoundedCleanFactor (n g) (Δ c a g) ρ (s g) : ℂ)) *
          ∑ target : (∀ g, Fin (S g)ᶜ.card → P g),
            ((∏ g, ∏ j, μ g (target g j) : ℝ) : ℂ) * θ c a target *
              f c a ((productActiveMemorySplit S B).symm (c,
                fun g => unrestrictedBoundedCleanTarget (n g) (Δ c a g) (s g) (target g)))
      else 0 := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro c s
  let F := fun a : A c => equivFiberSlice (productActiveMemorySplit S B) (f c a) c
  have hF (a : A c) : ProductMemorySymmetric (F a) :=
    productActiveMemorySlice_symmetric S B (f c a) (hf c a) c
  have hrow (a : A c) := unrestricted_joint_clean_event_phase_sum n (Δ c a) (D c a)
    μ ρ V (fun g => (S g)ᶜ.card) B (θ c a) (F a) (hF a) s
  simp only [mul_assoc] at hrow
  have htotal : productTotalMemory s = productTotalMemory x :=
    productActiveMemorySplit_total_memory S B x
  rw [Fintype.sum_sigma]
  simp only [fullActiveEdgeEventWeight, fullActiveEdgeEventTarget, Complex.ofReal_mul]
  change (∑ a : A c, ∑ e : UnrestrictedJointEvent n (Δ c a) (D c a)
      (fun g => (S g)ᶜ.card) B s,
      (ω c a : ℂ) * (unrestrictedJointCutoffEventWeight n (Δ c a) (D c a)
        μ ρ V (fun g => (S g)ᶜ.card) B s e : ℂ) *
        (if ∀ g, (e g).1 = ∅ ∧ (e g).2.1 = ∅ then θ c a
          (fun g => (unrestrictedJointEventTarget n (Δ c a) (D c a)
            (fun g => (S g)ᶜ.card) B s e g).1) else 0) *
        F a (unrestrictedJointEventTarget n (Δ c a) (D c a)
          (fun g => (S g)ᶜ.card) B s e)) = _
  simp only [mul_assoc, ← mul_sum]
  simp_rw [hrow]
  rw [htotal]
  split_ifs
  · apply sum_congr rfl
    intro a _
    simp only [F, equivFiberSlice, Complex.ofReal_prod]
    apply congrArg (fun z : ℂ => (ω c a : ℂ) *
      ((∏ g, (unrestrictedBoundedCleanFactor (n g) (Δ c a g) ρ (s g) : ℂ)) * z))
    apply sum_congr
    · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
    · intro target _
      rfl
  · simp only [mul_zero, sum_const_zero]
end Bounty
end
section
open Finset Classical
namespace Bounty
section Ghost
variable {G : Type*} [Fintype G] [DecidableEq G] {P : G → Type*}
    [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (μ : ∀ g, P g → ℝ) (q ρ : ℝ) (V : G → ℝ) (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B)
    (sk : CoupledGhostSkeleton t B s) (i : CoupledGhostSampleIndex t B s sk) (p : P i.1)
    (F : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℝ)
end Ghost
end Bounty
end
section
namespace Bounty
section Paths
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
    (n : ∀ g, P g → ℕ) {M : Fin N → ℕ}
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps x)
end Paths
end Bounty
end
section
open scoped Classical
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
end Physical
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_edge_row_bound_nonneg {ρ v vmin : ℝ} (hρ : ρ < 1)
    (hv : 0 ≤ v) (T : ℕ) : 0 ≤ unrestrictedEdgeRowBound ρ v vmin T := by
  unfold unrestrictedEdgeRowBound unrestrictedEdgeChoiceBound
  exact mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (unrestrictedEdgeDampingBound_nonneg hρ T) (pow_nonneg hv _))
      (by positivity))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_joint_length_row_le {G : Type*} [Fintype G]
    {P : G → Type*} [∀ g, Fintype (P g)] (n : ∀ g, P g → ℕ)
    (Δ D : G → ℤ) (μ : ∀ g, P g → ℝ) {ρ v vmin : ℝ} (V : G → ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v) (hvmin : 0 < vmin)
    (hV : ∀ g, vmin ≤ V g) (hμ : ∀ g p, 0 ≤ μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
    (t : G → ℕ) (B T : ℕ) (ht : ∀ g, t g ≤ T)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B) :
    (∑ e : UnrestrictedJointEvent n Δ D t B s,
      |unrestrictedJointCutoffEventWeight n Δ D μ ρ V t B s e| *
        productLengthLyapunov v (unrestrictedJointEventTarget n Δ D t B s e)) ≤
      productLengthLyapunov v s * unrestrictedEdgeRowBound ρ v vmin T ^ Fintype.card G := by
  have h := finite_product_gated_row_le
    (fun g => unrestrictedBoundedEventWeight (n g) (Δ g) (D g) (μ g) ρ (V g) (t g) B (s g))
    (fun g e => v ^ (unrestrictedBoundedEventTarget (n g) (Δ g) (D g) (t g) B (s g) e).2.1.val)
    (fun _ _ => pow_nonneg (zero_lt_one.trans hv).le _)
    (fun g => v ^ (s g).2.1.val * unrestrictedEdgeRowBound ρ v vmin T)
    (fun g => unrestricted_bounded_length_row_le (n g) (Δ g) (D g) (μ g)
      hρ0 hρ1 hv hvmin (hV g) (hμ g) (hmass g) (t g) B T (ht g) (s g))
    (fun e => productTotalMemory s ≤ B ∧
      productTotalMemory (unrestrictedJointEventTarget n Δ D t B s e) ≤ B)
  simpa only [unrestrictedJointCutoffEventWeight, unrestrictedJointEventTarget,
    productLengthLyapunov, prod_mul_distrib, prod_const, card_univ] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_active_edge_length_row_le {G : Type*} [Fintype G]
    {P : G → Type*} [∀ g, Fintype (P g)] (n : ∀ g, P g → ℕ)
    {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : SharedActiveLabels P S → Type*) [∀ c, Fintype (A c)]
    (Δ D : ∀ c, A c → G → ℤ) (ω : ∀ c, A c → ℝ)
    (μ : ∀ g, P g → ℝ) {ρ v vmin : ℝ} (V : G → ℝ)
    (hω : ∀ c a, 0 ≤ ω c a) (hωmass : ∀ c, ∑ a, ω c a ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v) (hvmin : 0 < vmin)
    (hV : ∀ g, vmin ≤ V g) (hμ : ∀ g p, 0 ≤ μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
    (T : ℕ) (ht : ∀ g, (S g)ᶜ.card ≤ T)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    (∑ e : FullActiveEdgeEvent n S B A Δ D s, |fullActiveEdgeEventWeight n S B A Δ D ω μ ρ V s e| *
      productLengthLyapunov v (fullActiveEdgeEventTarget n S B A Δ D s e)) ≤
      productLengthLyapunov v s * unrestrictedEdgeRowBound ρ v vmin T ^ Fintype.card G := by
  let c := (productActiveMemorySplit S B s).1
  let r := (productActiveMemorySplit S B s).2
  have hL : 0 ≤ productLengthLyapunov v s * unrestrictedEdgeRowBound ρ v vmin T ^ Fintype.card G :=
    mul_nonneg (productLengthLyapunov_nonneg (zero_lt_one.trans hv).le s)
      (pow_nonneg (unrestricted_edge_row_bound_nonneg hρ1 (zero_lt_one.trans hv).le T) _)
  rw [Fintype.sum_sigma]
  simp only [fullActiveEdgeEventWeight, abs_mul, fullActiveEdgeEventTarget,
    productLengthLyapunov_reassemble, abs_of_nonneg (hω _ _), mul_assoc, ← mul_sum]
  calc
    _ ≤ ∑ a : A c, ω c a *
        (productLengthLyapunov v r * unrestrictedEdgeRowBound ρ v vmin T ^ Fintype.card G) := by
      apply sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left
        (unrestricted_joint_length_row_le n (Δ c a) (D c a) μ V hρ0 hρ1 hv hvmin hV hμ hmass
          (fun g => (S g)ᶜ.card) B T ht r) (hω c a)
    _ = (∑ a : A c, ω c a) *
        (productLengthLyapunov v s * unrestrictedEdgeRowBound ρ v vmin T ^ Fintype.card G) := by
      rw [← sum_mul, productLengthLyapunov_split]
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hωmass c) hL
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_ghost_length_damping {P : Type*} (n : P → ℕ) (q ρ v : ℝ)
    (hq1 : q ≤ 1) (hρ : 0 < ρ) (hv : 0 < v)
    (hD : q / ρ ^ 2 + ((1 - q) / ρ) / v ≤ 1) (z : UnrestrictedResidueParticle n) :
    physicalGhostRetention n q ρ z * v + |physicalGhostTermination n q ρ z| ≤ v := by
  have hd : 0 ≤ (1 - q) / ρ := div_nonneg (sub_nonneg.mpr hq1) hρ.le
  unfold physicalGhostRetention physicalGhostTermination
  split_ifs
  · rw [abs_neg, abs_of_nonneg hd]
    have h := mul_le_mul_of_nonneg_right hD hv.le
    rwa [add_mul, div_mul_cancel₀ _ hv.ne', one_mul] at h
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bounded_ghost_length_row_le {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ) (q ρ V v : ℝ)
    (hμ : ∀ p, 0 ≤ μ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hρ : 0 < ρ) (hv : 0 < v)
    (hD : q / ρ ^ 2 + ((1 - q) / ρ) / v ≤ 1)
    (t B : ℕ) (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B) :
    (∑ e : BoundedGhostEvent t B s,
      |boundedGhostEventWeight (physicalGhostRetention n q ρ) (physicalGhostTermination n q ρ)
        (physicalGhostBirth n q ρ V) (unrestrictedResidueWeight μ) t B s e| *
          v ^ (boundedGhostEventTarget t B s e).2.1.val) ≤
      Real.exp ((|(1 - q) * V / ρ| * ∑ p, μ p) * v) * v ^ s.2.1.val := by
  have hA : ∀ z, 0 ≤ physicalGhostRetention n q ρ z := by
    intro z
    unfold physicalGhostRetention
    split_ifs
    · exact div_nonneg hq0 (sq_nonneg _)
    · exact zero_le_one
  have h := bounded_ghost_length_row_le
    (physicalGhostRetention n q ρ) (physicalGhostTermination n q ρ) (physicalGhostBirth n q ρ V)
    (unrestrictedResidueWeight μ) v hA (fun z => hμ z.1) hv.le
    (physical_ghost_length_damping n q ρ v hq1 hρ hv hD) t B s
  change _ ≤ Real.exp ((∑ z, physicalGhostBirthAtom n μ q ρ V z) * v) * v ^ s.2.1.val at h
  rw [physical_ghost_birth_atom_total] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupled_physical_ghost_length_row_le {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (μ : ∀ g, P g → ℝ) (q ρ v : ℝ) (V : G → ℝ)
    (hμ : ∀ g p, 0 ≤ μ g p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hρ : 0 < ρ) (hv : 0 < v)
    (hD : q / ρ ^ 2 + ((1 - q) / ρ) / v ≤ 1)
    (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B) :
    (∑ e : CoupledGhostEvent t B s,
      |coupledGhostJointEventWeight (fun g => physicalGhostRetention (n g) q ρ)
        (fun g => physicalGhostTermination (n g) q ρ) (fun g => physicalGhostBirth (n g) q ρ (V g))
        (fun g => unrestrictedResidueWeight (μ g)) t B s e| *
          productLengthLyapunov v (coupledGhostJointEventTarget t B s e)) ≤
      (∏ g, Real.exp ((|(1 - q) * V g / ρ| * ∑ p, μ g p) * v)) * productLengthLyapunov v s := by
  have h := finite_product_gated_row_le
    (fun g => boundedGhostEventWeight (physicalGhostRetention (n g) q ρ)
      (physicalGhostTermination (n g) q ρ) (physicalGhostBirth (n g) q ρ (V g))
      (unrestrictedResidueWeight (μ g)) (t g) B (s g))
    (fun g e => v ^ (boundedGhostEventTarget (t g) B (s g) e).2.1.val)
    (fun _ _ => pow_nonneg hv.le _)
    (fun g => Real.exp ((|(1 - q) * V g / ρ| * ∑ p, μ g p) * v) * v ^ (s g).2.1.val)
    (fun g => physical_bounded_ghost_length_row_le (n g) (μ g) q ρ (V g) v
      (hμ g) hq0 hq1 hρ hv hD (t g) B (s g))
    (fun e => productTotalMemory s ≤ B ∧ productTotalMemory (coupledGhostJointEventTarget t B s e) ≤ B)
  simpa only [coupledGhostJointEventWeight, coupledGhostJointEventTarget,
    productLengthLyapunov, prod_mul_distrib] using h
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productLengthLyapunov_ghost_skeleton {G : Type*} [Fintype G]
    {P Z : G → Type*} (t : G → ℕ) (B : ℕ) (v : ℝ)
    (s : ProductBoundedOrderedState P Z t B) (sk : CoupledGhostSkeleton t B s)
    (births : CoupledGhostSamples t B s sk) :
    productLengthLyapunov v (coupledGhostJointEventTarget t B s
      ((coupledGhostSkeletonEquiv t B s).symm ⟨sk, births⟩)) =
      v ^ (∑ g, boundedGhostSkeletonOutputCount (t g) B (s g) (sk g).1 (sk g).2) := by
  rw [productLengthLyapunov_eq_total, coupled_ghost_skeleton_target_memory]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productLengthLyapunov_edge_skeleton {G : Type*} [Fintype G]
    {P : G → Type*} (n : ∀ g, P g → ℕ) {M : G → ℕ}
    (S : ∀ g, Finset (Fin (M g))) (B : ℕ) (A : SharedActiveLabels P S → Type*)
    (Δ D : ∀ c, A c → G → ℤ) (v : ℝ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (sk : FullActiveEdgeSkeleton n S B A Δ D s) (fresh : FullActiveEdgeSamples n S B A Δ D s sk) :
    productLengthLyapunov v (fullActiveEdgeEventTarget n S B A Δ D s
      ((fullActiveEdgeSkeletonEquiv n S B A Δ D s).symm ⟨sk, fresh⟩)) =
      v ^ (∑ g, unrestrictedSkeletonOutputCount (n g)
        (Δ (productActiveMemorySplit S B s).1 sk.1 g)
        (D (productActiveMemorySplit S B s).1 sk.1 g)
        (S g)ᶜ.card B ((productActiveMemorySplit S B s).2 g) (sk.2 g)) := by
  unfold fullActiveEdgeEventTarget
  rw [productLengthLyapunov_reassemble, productLengthLyapunov_eq_total]
  rcases sk with ⟨a, sk⟩
  exact congrArg (fun m : ℕ => v ^ m)
    (full_active_edge_skeleton_target_memory n S B A Δ D s ⟨a, sk⟩ fresh)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_initial_birth_kernel_norm_le {G : Type*}
    {P : G → Finset ℕ} {J ell : ℕ} (F : ∀ g, Finset (P g)) (C : G → Finset (Fin J))
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hK : ∀ x y a, ‖K x y a‖ ≤ B)
    (x y : RepeatedBigLists P J ell) (a : PhysicalAuxLabels P C) :
    ‖cleanInitialBirthKernel F C K x y a‖ ≤ B := by
  unfold cleanInitialBirthKernel
  split_ifs
  · exact hK x y a
  · simpa only [norm_zero] using hB
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_initial_birth_unbanned_error {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (F : ∀ g, Finset (P g))
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (ζ : ℝ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hK : ∀ x y a, ‖K x y a‖ ≤ B)
    {Pmin : ℝ} (hPmin : 0 < Pmin) (hp : ∀ g (p : P g), Pmin ≤ (p.val : ℝ))
    (f : RepeatedBigLists P J ell → ℂ) :
    cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1))
      (repeatedBigUnbannedRowAction V C ζ K f -
        repeatedBigUnbannedRowAction V C ζ (cleanInitialBirthKernel F C K) f) ≤
      (B * Real.sqrt (repeatedBigInitialForbiddenProbability (ell := ell) V C F Pmin)) *
        cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1)) f := by
  have h := repeated_big_unbanned_target_mask_norm V C hV hMass ζ K B hB hK
    (repeatedBigFreshHits F C) (repeatedBigInitialForbiddenProbability (ell := ell) V C F Pmin)
    (repeatedBigInitialForbiddenProbability_nonneg (ell := ell) V C F (fun g => (hV g).le) hPmin.le)
    (fun x => by
      apply le_of_eq_of_le _ (repeated_big_initial_forbidden_target_mass_le V C F hV hMass hPmin hp x)
      apply sum_congr
      · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
      · intro y _
        by_cases hc : repeatedBigSharedCompatible C x y <;> simp only [hc, ↓reduceIte, zero_mul]) f
  have he : repeatedBigUnbannedRowAction V C ζ K f -
      repeatedBigUnbannedRowAction V C ζ (cleanInitialBirthKernel F C K) f =
      repeatedBigUnbannedRowAction V C ζ
        (fun x y a => if repeatedBigFreshHits F C y then K x y a else 0) f := by
    funext x
    simp only [Pi.sub_apply, repeatedBigUnbannedRowAction]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    rw [← sub_mul, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro a _
    by_cases ha : cleanInitialBirthAllowed F C y <;>
      simp [repeatedBigUnbannedKernel, cleanInitialBirthKernel,
        repeated_big_fresh_hits_iff_not_allowed, ha]
  rw [he]
  exact h
section
variable
  {I G : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (V : G → ℝ)
  (C : I → G → Finset (Fin J))
  (F : ∀ g, Finset (P g))
  (hV : ∀ g, 0 < V g)
  (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
  (ζ : ℝ)
  (K : ∀ i, RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
  (c : I → ℂ)
  (B : I → ℝ)
  (hB : ∀ i, 0 ≤ B i)
  (hK : ∀ i x y a, ‖K i x y a‖ ≤ B i)
  {Pmin : ℝ}
  (hPmin : 0 < Pmin)
  (hp : ∀ g (p : P g), Pmin ≤ (p.val : ℝ))
include I G sharedInstance1 sharedInstance2 P J ell V C F hV hMass ζ K c B hB hK Pmin hPmin hp
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_clean_initial_fresh_reindex {G : Type*} (P : G → Type*)
    {J ell : ℕ} (F : ∀ g, Finset (P g)) (C : G → Finset (Fin J))
    (fresh : ∀ g, Fin ((physicalFullSharedIndices (ell := ell) (C g))ᶜ.card) → P g) :
    (∀ g i, physicalCleanFreshEquiv P C fresh g i ∉ F g) ↔
      ∀ g i, fresh g i ∉ F g := by
  constructor
  · intro h g i
    have hi := h g (physicalCleanFreshIndex C g i)
    simpa only [physicalCleanFreshEquiv_apply_index] using hi
  · intro h g i
    obtain ⟨j, rfl⟩ := (physicalCleanFreshIndex C g).surjective i
    simpa only [physicalCleanFreshEquiv_apply_index] using h g j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_clean_initial_event_gate {G : Type*}
    {P : G → Finset ℕ} {J ell B : ℕ}
    (F : ∀ g, Finset (P g)) (C : G → Finset (Fin J)) (Δ D : G → ℤ)
    (s : ProductBoundedOrderedState (fun g => ↥(P g))
      (fun g => UnrestrictedResidueParticle (fun p : P g => p.val))
      (fun g => (physicalFullSharedIndices (ell := ell) (C g))ᶜ.card) B)
    (e : UnrestrictedJointEvent (fun g (p : P g) => p.val) Δ D
      (fun g => (physicalFullSharedIndices (ell := ell) (C g))ᶜ.card) B s)
    (z : ℂ) :
    (if ∀ g, (e g).1 = ∅ ∧ (e g).2.1 = ∅ then
      if ∀ g i, physicalCleanFreshEquiv (fun g => ↥(P g)) C
        (fun g => (unrestrictedJointEventTarget (fun g (p : P g) => p.val) Δ D
          (fun g => (physicalFullSharedIndices (ell := ell) (C g))ᶜ.card) B s e g).1) g i ∉ F g
      then z else 0 else 0) =
    if (∀ g, (e g).1 = ∅ ∧ (e g).2.1 = ∅) ∧
        (∀ g i, (e g).2.2.2 i ∉ F g) then z else 0 := by
  by_cases he : ∀ g, (e g).1 = ∅ ∧ (e g).2.1 = ∅
  · rw [if_pos he, physical_clean_initial_fresh_reindex]
    have hi : (∀ g i, (unrestrictedJointEventTarget (fun g (p : P g) => p.val) Δ D
          (fun g => (physicalFullSharedIndices (ell := ell) (C g))ᶜ.card) B s e g).1 i ∉ F g) ↔
        ∀ g i, (e g).2.2.2 i ∉ F g := by
      exact forall_congr' fun g => unrestricted_clean_fresh_allowed (F g) (fun p : P g => p.val)
        (Δ g) (D g) _ B (s g) (e g) (he g)
    rw [hi]
    simp [he]
  · simp only [he, false_and, ↓reduceIte]
end Bounty
end
section
open Finset Classical
namespace Bounty
section Full
variable {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : SharedActiveLabels P S → Type*) (Δ D : ∀ c, A c → G → ℤ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (τ : ∀ g, Equiv.Perm (Fin (s g).2.1.val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullEdgeMemoryReindex : FullActiveEdgeEvent n S B A Δ D s ≃
    FullActiveEdgeEvent n S B A Δ D (productMemoryReindex s τ) :=
  Equiv.sigmaCongrRight fun a => jointEdgeMemoryReindex n
    (Δ (productActiveMemorySplit S B s).1 a) (D (productActiveMemorySplit S B s).1 a)
    (fun g => (S g)ᶜ.card) B (productActiveMemorySplit S B s).2 τ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq G] in
theorem full_edge_reindex_weight (ω : ∀ c, A c → ℝ)
    (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ) (e : FullActiveEdgeEvent n S B A Δ D s) :
    fullActiveEdgeEventWeight n S B A Δ D ω μ ρ V (productMemoryReindex s τ)
      (fullEdgeMemoryReindex n S B A Δ D s τ e) =
    fullActiveEdgeEventWeight n S B A Δ D ω μ ρ V s e := by
  exact congrArg (fun w => ω (productActiveMemorySplit S B s).1 e.1 * w)
    (joint_edge_reindex_weight n _ _ (fun g => (S g)ᶜ.card) B
      (productActiveMemorySplit S B s).2 τ μ ρ V e.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_edge_reindex_test (e : FullActiveEdgeEvent n S B A Δ D s)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → ℂ)
    (hf : ProductMemorySymmetric f) :
    f (fullActiveEdgeEventTarget n S B A Δ D (productMemoryReindex s τ)
      (fullEdgeMemoryReindex n S B A Δ D s τ e)) =
    f (fullActiveEdgeEventTarget n S B A Δ D s e) := by
  exact joint_edge_reindex_test n _ _ (fun g => (S g)ᶜ.card) B
    (productActiveMemorySplit S B s).2 τ e.2
    (equivFiberSlice (productActiveMemorySplit S B) f (productActiveMemorySplit S B s).1)
    (productActiveMemorySlice_symmetric S B f hf _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [Fintype G] [DecidableEq G] in
theorem full_edge_reindex_active (e : FullActiveEdgeEvent n S B A Δ D s) (g : G) :
    (fullActiveEdgeEventTarget n S B A Δ D (productMemoryReindex s τ)
      (fullEdgeMemoryReindex n S B A Δ D s τ e) g).1 =
    (fullActiveEdgeEventTarget n S B A Δ D s e g).1 := by
  exact congrArg (fun a => (activeTupleSplit (S g)).symm
      ((productActiveMemorySplit S B s).1 g, a))
    (joint_edge_reindex_active n _ _ (fun g => (S g)ᶜ.card) B
      (productActiveMemorySplit S B s).2 τ e.2 g)
end Full
end Bounty
end
section
open Classical
namespace Bounty
section Occurrence
variable {J K : Type*} {N : ℕ} {M : Fin N → ℕ}
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedOccurrenceAddressEmbedding :
    FullMixedLocalBirthAddress S B (steps.get u) ↪
      Fin (Fintype.card (FullMixedBirthAddress S B steps)) where
  toFun a := (fullMixedBirthOrder S B steps).symm ⟨u, a⟩
  inj' := by
    intro a b h
    have he := (fullMixedBirthOrder S B steps).symm.injective h
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_occurrence_address_owner
    (a : FullMixedLocalBirthAddress S B (steps.get u)) :
    fullMixedBirthOwner S B steps (fullMixedBirthOrder S B steps
      (fullMixedOccurrenceAddressEmbedding S B steps u a)) = u := by
  change fullMixedBirthOwner S B steps
    ((fullMixedBirthOrder S B steps) ((fullMixedBirthOrder S B steps).symm ⟨u, a⟩)) = u
  rw [Equiv.apply_symm_apply]
  rfl
end Occurrence
section Samples
variable {J K : Type*} {N : ℕ} {P Z : Fin N → Type*} {M : Fin N → ℕ}
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def coupledGhostLocalSampleEmbedding (j : J)
    (s : ProductBoundedOrderedState P Z M B) (sk : CoupledGhostSkeleton M B s) :
    CoupledGhostSampleIndex M B s sk ↪ FullMixedLocalBirthAddress S B (some (.inl j)) where
  toFun i := ⟨i.1, ⟨i.2.val, lt_of_lt_of_le i.2.isLt (Nat.le_of_lt_succ (sk i.1).1.isLt)⟩⟩
  inj' := by
    rintro ⟨g, a⟩ ⟨h, b⟩ he
    simp only [Sigma.mk.inj_iff] at he
    rcases he with ⟨rfl, he⟩
    have hv := congrArg Fin.val (eq_of_heq he)
    have hab : a = b := Fin.ext hv
    subst b
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullEdgeLocalSampleEmbedding (n : ∀ g, P g → ℕ) (k : K)
    (A : SharedActiveLabels P (S k) → Type*) (Δ D : ∀ c, A c → Fin N → ℤ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (sk : FullActiveEdgeSkeleton n (S k) B A Δ D s) :
    FullActiveEdgeSampleIndex n (S k) B A Δ D s sk ↪
      FullMixedLocalBirthAddress S B (some (.inr k) : Option (J ⊕ K)) where
  toFun i := ⟨i.1, i.2.val⟩
  inj' := by
    rintro ⟨g, a⟩ ⟨h, b⟩ he
    change (⟨g, a.val⟩ : (g : Fin N) × Fin (S k g)ᶜ.card) = ⟨h, b.val⟩ at he
    simp only [Sigma.mk.inj_iff] at he
    rcases he with ⟨rfl, he⟩
    have hab : a = b := Subtype.ext (eq_of_heq he)
    subst b
    rfl
end Samples
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restricted_birth_aimeBeyond_parent_owner_lt {N m L : ℕ}
    (embed : Fin m → Fin N) (hstrict : StrictMono embed)
    (owner : Fin N → Fin L) (hmono : Monotone owner) (u : Fin L)
    (howner : ∀ j, owner (embed j) = u) (performed : Fin N → Prop)
    (hcover : ∀ i, performed i → owner i = u → i ∈ Set.range embed)
    (j : Fin m) (p : Fin (embed j).val)
    (hp : performed (birthForestParentEmbedding (embed j) p))
    (he : ¬ ∃ k : Fin j.val,
      embed (birthForestParentEmbedding j k) = birthForestParentEmbedding (embed j) p) :
    owner (birthForestParentEmbedding (embed j) p) < u := by
  have hle : owner (birthForestParentEmbedding (embed j) p) ≤ u := by
    rw [← howner j]
    exact hmono (show birthForestParentEmbedding (embed j) p ≤ embed j from Nat.le_of_lt p.isLt)
  apply lt_of_le_of_ne hle
  intro hu
  exact restricted_birth_parent_not_in_range embed hstrict j p he (hcover _ hp hu)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restricted_birth_anchors_past_local {N m L : ℕ} {α : Type*}
    (embed : Fin m → Fin N) (hstrict : StrictMono embed)
    (owner : Fin N → Fin L) (hmono : Monotone owner) (u : Fin L)
    (howner : ∀ j, owner (embed j) = u) (performed : Fin N → Prop)
    (hcover : ∀ i, performed i → owner i = u → i ∈ Set.range embed)
    (code : BirthForestCode N)
    (hparents : ∀ j p, code (embed j) = some p → performed (birthForestParentEmbedding (embed j) p))
    (values other : Fin N → α) (hpast : ∀ i, owner i < u → values i = other i) :
    restrictedBirthAnchors embed code values = restrictedBirthAnchors embed code other := by
  funext j
  cases hc : code (embed j) with
  | none => simp only [restrictedBirthAnchors, hc]
  | some p =>
    by_cases he : ∃ k : Fin j.val,
        embed (birthForestParentEmbedding j k) = birthForestParentEmbedding (embed j) p
    · simp only [restrictedBirthAnchors, hc, if_pos he]
    · simp only [restrictedBirthAnchors, hc, if_neg he]
      congr 1
      exact hpast _ (restricted_birth_aimeBeyond_parent_owner_lt embed hstrict owner hmono u howner
        performed hcover j p (hparents j p hc) he)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_schedule_local_phase_product
    {X : Type*} (E : ℕ → X → Type*) (target : ∀ i x, E i x → X)
    (phase : ∀ i x, E i x → ℂ) (m : ℕ) (x : X)
    (p : FiniteEventPath E target (List.range m) x) :
    finiteEventLocalPhase E target phase (List.range m) x p =
      ∏ i : Fin m, phase i.val (finiteScheduleOccurrence E target m x p i).1
        (finiteScheduleOccurrence E target m x p i).2 := by
  rw [finite_event_local_phase_occurrences]
  let F : Fin m → ℂ := fun i => phase i.val (finiteScheduleOccurrence E target m x p i).1
    (finiteScheduleOccurrence E target m x p i).2
  change _ = ∏ i : Fin m, F i
  rw [← (finCongr (show (List.range m).length = m from List.length_range)).prod_comp F]
  apply prod_congr rfl
  intro i _
  exact (finite_schedule_occurrence_apply E target phase m x p
    ((finCongr (show (List.range m).length = m from List.length_range)) i)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem four_step_sparse_product (n : ℕ) (f : Fin (4 * n + 1) → ℂ)
    (hf : ∀ i, i.val % 4 ≠ 2 → f i = 1) :
    (∏ i : Fin (4 * n + 1), f i) =
      ∏ j : Fin n, f ⟨4 * j.val + 2, by have := j.isLt; omega⟩ := by
  symm
  apply prod_bij_ne_one (fun j _ _ => (⟨4 * j.val + 2, by have := j.isLt; omega⟩ : Fin (4 * n + 1)))
  · intros; exact mem_univ _
  · intro a _ _ b _ _ hab
    apply Fin.ext
    have hv := congrArg Fin.val hab
    dsimp only at hv
    omega
  · intro i _ hi
    have hm : i.val % 4 = 2 := by
      by_contra h
      exact hi (hf i h)
    let j : Fin n := ⟨i.val / 4, by have := i.isLt; omega⟩
    have he : (⟨4 * j.val + 2, by have := j.isLt; omega⟩ : Fin (4 * n + 1)) = i := by
      apply Fin.ext
      dsimp only [j]
      omega
    refine ⟨j, mem_univ _, ?_, he⟩
    simpa only [he] using hi
  · intros; rfl
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ghost_marked_coefficient_le {P Z : Type*}
    (A D : Z → ℝ) (hA : ∀ z, 0 ≤ A z)
    (ℓ ε v : ℝ) (hℓ : 0 ≤ ℓ) (hε : 0 ≤ ε) (hv : 0 ≤ v)
    (t B d : ℕ) (s : BoundedOrderedState P Z t B)
    (b : Fin (B + 1)) (r : Finset (Fin s.2.1.val)) :
    (if d ≤ b.val then boundedGhostSkeletonAbsMass A D t B s b r *
      v ^ boundedGhostSkeletonOutputCount t B s b r * ε ^ d * ℓ ^ (b.val - d) else 0) ≤
    (((∏ i ∈ r, A (s.2.2 i)) * (∏ i ∈ univ \ r, |D (s.2.2 i)|)) * v ^ r.card) *
      (if d ≤ b.val then ε ^ d * ℓ ^ (b.val - d) * v ^ b.val / (b.val.factorial : ℝ) else 0) := by
  by_cases hd : d ≤ b.val
  · simp only [hd, if_true]
    by_cases hc : r.card + b.val ≤ B
    · simp only [boundedGhostSkeletonAbsMass, boundedGhostSkeletonOutputCount, hc, if_true]
      rw [abs_div, abs_mul, abs_of_nonneg (prod_nonneg fun i _ => hA _), abs_prod,
        abs_of_nonneg (Nat.cast_nonneg _), pow_add]
      exact (by ring : _ = _).le
    · simp only [boundedGhostSkeletonAbsMass, hc, if_false, zero_mul]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (prod_nonneg fun i _ => hA _) (prod_nonneg fun i _ => abs_nonneg _))
          (pow_nonneg hv _))
        (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hε _) (pow_nonneg hℓ _)) (pow_nonneg hv _))
          (Nat.cast_nonneg _))
  · simp only [hd, if_false, mul_zero, le_refl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ghost_marked_length_row_le {P Z : Type*}
    (A D : Z → ℝ) (hA : ∀ z, 0 ≤ A z)
    (ℓ ε v : ℝ) (hℓ : 0 ≤ ℓ) (hε : 0 ≤ ε) (hv : 0 ≤ v)
    (hdamp : ∀ z, A z * v + |D z| ≤ v)
    (t B d : ℕ) (s : BoundedOrderedState P Z t B) :
    (∑ b : Fin (B + 1), ∑ r : Finset (Fin s.2.1.val),
      if d ≤ b.val then boundedGhostSkeletonAbsMass A D t B s b r *
        v ^ boundedGhostSkeletonOutputCount t B s b r * ε ^ d * ℓ ^ (b.val - d) else 0) ≤
      (ε * v) ^ d * Real.exp (ℓ * v) * v ^ s.2.1.val := by
  have hret : 0 ≤ ∏ i : Fin s.2.1.val, (A (s.2.2 i) * v + |D (s.2.2 i)|) :=
    prod_nonneg fun i _ => add_nonneg (mul_nonneg (hA _) hv) (abs_nonneg _)
  calc
    _ ≤ ∑ b : Fin (B + 1), ∑ r : Finset (Fin s.2.1.val),
        (((∏ i ∈ r, A (s.2.2 i)) * (∏ i ∈ univ \ r, |D (s.2.2 i)|)) * v ^ r.card) *
          (if d ≤ b.val then ε ^ d * ℓ ^ (b.val - d) * v ^ b.val / (b.val.factorial : ℝ) else 0) := by
      apply sum_le_sum
      intro b _
      exact sum_le_sum fun r _ => bounded_ghost_marked_coefficient_le A D hA ℓ ε v hℓ hε hv t B d s b r
    _ = (∏ i : Fin s.2.1.val, (A (s.2.2 i) * v + |D (s.2.2 i)|)) *
        ∑ b ∈ range (B + 1), if d ≤ b then ε ^ d * ℓ ^ (b - d) * v ^ b / (b.factorial : ℝ) else 0 := by
      simp_rw [← sum_mul, ghost_retention_length_sum]
      rw [← mul_sum, Fin.sum_univ_eq_sum_range
        (fun b => if d ≤ b then ε ^ d * ℓ ^ (b - d) * v ^ b / (b.factorial : ℝ) else 0) (B + 1)]
    _ ≤ (∏ i : Fin s.2.1.val, (A (s.2.2 i) * v + |D (s.2.2 i)|)) *
        ((ε * v) ^ d * Real.exp (ℓ * v)) :=
      mul_le_mul_of_nonneg_left (marked_ghost_series_le ℓ ε v hℓ hε hv B d) hret
    _ ≤ v ^ s.2.1.val * ((ε * v) ^ d * Real.exp (ℓ * v)) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg (mul_nonneg hε hv) _) (Real.exp_pos _).le)
      rw [← Fin.prod_const]
      exact prod_le_prod₀ (fun i _ => add_nonneg (mul_nonneg (hA _) hv) (abs_nonneg _)) (fun i _ => hdamp _)
    _ = _ := by ring
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selected_fiber_card {G : Type*} [DecidableEq G] {I : G → Type*}
    [∀ g, Fintype (I g)] {J : Type*} [Fintype J]
    (f : Sigma I ↪ J) (owner selected : J → Prop) [DecidablePred owner] [DecidablePred selected] (group : J → G)
    (howner : ∀ c, owner (f c)) (hgroup : ∀ c, group (f c) = c.1)
    (hcover : ∀ j, owner j → selected j → ∃ c, f c = j) (g : G) :
    (univ.filter (fun i : I g => selected (f ⟨g, i⟩))).card =
      (univ.filter (fun j => owner j ∧ group j = g ∧ selected j)).card := by
  apply card_bij (fun i _ => f ⟨g, i⟩)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨howner _, hgroup _, hi⟩
  · intro a ha b hb hab
    have he := f.injective hab
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using he
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    obtain ⟨⟨h, c⟩, hc⟩ := hcover j hj.1 hj.2.2
    have hh : h = g := by
      exact (hgroup ⟨h, c⟩).symm.trans ((congrArg group hc).trans hj.2.1)
    subst h
    refine ⟨c, ?_, hc⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [hc]
    exact hj.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restricted_birth_selected_iff {N m : ℕ} {α : Type*}
    (embed : Fin m → Fin N) (code : BirthForestCode N) (values : Fin N → α) (j : Fin m) :
    (restrictedBirthCode embed code j ≠ none ∨ restrictedBirthAnchors embed code values j ≠ none) ↔
      code (embed j) ≠ none := by
  cases hc : code (embed j) with
  | none => simp [restrictedBirthCode, restrictedBirthAnchors, hc]
  | some p =>
    by_cases he : ∃ k : Fin j.val,
        embed (birthForestParentEmbedding j k) = birthForestParentEmbedding (embed j) p
    · simp [restrictedBirthCode, restrictedBirthAnchors, hc, he]
    · simp [restrictedBirthCode, restrictedBirthAnchors, hc, he]
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {A G R : Type*} [Fintype A] [Fintype G] [Fintype R] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  (Δ D : A → G → ℤ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (t : G → ℕ) (B : ℕ) (π : A → ℝ) (τ : A → R ≃ R)
end
end Bounty
end
section
open scoped Classical
namespace Bounty
end Bounty
end
section
open Filter Asymptotics
section
open Complex MeasureTheory Set Filter
open scoped Topology
namespace Bounty.OrdinaryZetaBounds
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lower_re_two (s : ℂ) (hs : s.re = 2) : 1 / 3 ≤ ‖riemannZeta s‖ := by
  let f : ℕ → ℂ := fun n => ArithmeticFunction.moebius n
  have hb := OAI.Ostmann.lSeries_norm_bound_re_two f
    (fun n _ => by dsimp [f]; norm_cast; exact ArithmeticFunction.abs_moebius_le_one) s hs
  have he : riemannZeta s * LSeries f s = 1 := by
    have hsr : 1 < s.re := by rw [hs]; norm_num
    rw [← LSeries_one_eq_riemannZeta hsr]
    exact LSeries_one_mul_Lseries_moebius hsr
  have hn := congrArg norm he
  rw [norm_mul, norm_one] at hn
  have hpi : Real.pi ^ 2 / 6 ≤ 3 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hm := mul_le_mul_of_nonneg_left (hb.trans hpi) (norm_nonneg (riemannZeta s))
  rw [hn] at hm
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upper (s : ℂ) (hre : 1 / 2 ≤ s.re) (him : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 3 + 2 * ‖s‖ := by
  have hs0 : s ≠ 0 := by intro h; norm_num [h] at hre
  have hs1 : s ≠ 1 := by intro h; norm_num [h] at him
  have hsrepr : (s.re : ℂ) + s.im * I = s := by apply Complex.ext <;> simp
  have hint := ZetaBnd_aux1b 1 (by norm_num) (σ := s.re) (t := s.im)
    (show 0 < s.re by linarith)
  simp only [Nat.cast_one, Real.one_rpow, hsrepr] at hint
  have hden : 1 ≤ ‖1 - s‖ := by
    have h := Complex.abs_im_le_norm (1 - s)
    simp only [sub_im, one_im, zero_sub, abs_neg] at h
    exact him.trans h
  have hnorm : ‖(-1 : ℂ) / (1 - s)‖ ≤ 1 := by
    rw [norm_div, norm_neg, norm_one]
    exact (div_le_one (by linarith)).mpr hden
  rw [← Zeta0EqZeta (N := 1) (by norm_num) (by linarith) hs1, riemannZeta0]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    Nat.cast_one, Complex.zero_cpow hs0, div_zero, Complex.one_cpow,
    div_one, zero_add]
  have h := norm_add_le ((1 : ℂ) + -1 / (1 - s) + -1 / 2)
    (s * ∫ x in Ioi (1 : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1))
  have h1 := norm_add_le ((1 : ℂ) + -1 / (1 - s)) (-1 / 2)
  have h2 := norm_add_le (1 : ℂ) (-1 / (1 - s))
  have hmul := mul_le_mul_of_nonneg_left hint (norm_nonneg s)
  have hinv : 1 / s.re ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hmul2 := mul_le_mul_of_nonneg_left hinv (norm_nonneg s)
  norm_num [norm_mul] at h h1 h2 hnorm ⊢
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logDeriv_bound (s : ℂ) (hre : (47 / 48 : ℝ) ≤ s.re)
    (hre2 : s.re ≤ 2) (him : 3 < |s.im|) :
    ‖logDeriv riemannZeta s‖ ≤ 19200 * Real.log (24 * (|s.im| + 2)) := by
  let c : ℂ := 2 + s.im * I
  let g : ℂ → ℂ := fun z => riemannZeta (z + c)
  let A : ℝ := Real.log (24 * (|s.im| + 2))
  have hc : c.re = 2 := by simp [c]
  have hci : c.im = s.im := by simp [c]
  have hne1 (z : ℂ) (hz : z ∈ Metric.ball 0 (25 / 24 : ℝ)) : z + c ≠ 1 := by
    have hn : ‖z‖ < 25 / 24 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hi := Complex.abs_im_le_norm z
    intro h
    have hi0 := congrArg Complex.im h
    simp only [add_im, hci, one_im] at hi0
    have : |s.im| = |z.im| := by rw [show s.im = -z.im by linarith, abs_neg]
    linarith
  have hrez (z : ℂ) (hz : z ∈ Metric.ball 0 (25 / 24 : ℝ)) :
      (23 / 24 : ℝ) < (z + c).re := by
    have hn : ‖z‖ < 25 / 24 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hl := (abs_le.mp (Complex.abs_re_le_norm z)).1
    simp only [add_re, hc]
    linarith
  have hne (z : ℂ) (hz : z ∈ Metric.ball 0 (25 / 24 : ℝ)) : g z ≠ 0 :=
    OAI.ShortDraft.riemannZeta_ne_zero_of_re_gt (z + c) (hrez z hz) (hne1 z hz)
  have hg : AnalyticOnNhd ℂ g (Metric.ball 0 (25 / 24 : ℝ)) := by
    intro z hz
    exact (analyticAt_riemannZeta (hne1 z hz)).comp (f := fun w : ℂ => w + c) (by fun_prop)
  have hnorm (z : ℂ) (hz : z ∈ Metric.ball 0 (25 / 24 : ℝ)) :
      ‖g z‖ ≤ 8 * (|s.im| + 2) := by
    have hn : ‖z‖ < 25 / 24 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hcN : ‖c‖ ≤ 2 + |s.im| := by
      simpa [c] using norm_add_le (2 : ℂ) ((s.im : ℂ) * I)
    have himz : 1 ≤ |(z + c).im| := by
      have hi := abs_add_le (z.im + s.im) (-z.im)
      have hid : z.im + s.im + -z.im = s.im := by ring
      rw [hid, abs_neg] at hi
      have hi2 := Complex.abs_im_le_norm z
      simp only [add_im, hci]
      linarith
    have hu := upper (z + c) (by linarith [hrez z hz]) himz
    have ha := norm_add_le z c
    dsimp only [g]
    linarith
  have hA : 0 < A := by apply Real.log_pos; linarith [abs_nonneg s.im]
  have hlog (z : ℂ) (hz : z ∈ Metric.ball 0 (25 / 24 : ℝ)) :
      Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ A := by
    have h0 : 1 / 3 ≤ ‖g 0‖ := by simpa [g] using lower_re_two c hc
    have h0p : 0 < ‖g 0‖ := by linarith
    have hzp : 0 < ‖g z‖ := norm_pos_iff.mpr (hne z hz)
    rw [← Real.log_div (ne_of_gt hzp) (ne_of_gt h0p)]
    apply Real.log_le_log (div_pos hzp h0p)
    apply (div_le_iff₀ h0p).mpr
    have hm := mul_le_mul_of_nonneg_left h0
      (show 0 ≤ 24 * (|s.im| + 2) by positivity)
    nlinarith [hnorm z hz]
  have hw : ‖s - c‖ ≤ (25 / 24 : ℝ) - 1 / 48 := by
    have he : s - c = ((s.re - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [c]
    rw [he, norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hb := Bounty.logDeriv_norm_le_margin_disk g (25 / 24) A (1 / 48)
    (by norm_num) hA (by norm_num) hg hne hlog (s - c) hw
  have hcomp : logDeriv g (s - c) = logDeriv riemannZeta s := by
    have hd := logDeriv_comp (f := riemannZeta) (g := fun z : ℂ => z + c)
      (x := s - c) (differentiableAt_riemannZeta (by
        simpa using hne1 (s-c) (by
          rw [Metric.mem_ball, dist_zero_right]
          linarith))) (by fun_prop)
    simpa [g, Function.comp_def] using hd
  rw [hcomp] at hb
  convert hb using 1 <;> dsimp [A] <;> ring
end Bounty.OrdinaryZetaBounds
end
section
open Complex MeasureTheory OAI.Ostmann
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem riesz_mean_eq_vertical_lseries (a : ℕ → ℂ) (ha0 : a 0 = 0)
    (X σ : ℝ) (hX : 0 < X) (hσ : 1 ≤ σ) (ha : LSeriesSummable a (σ : ℂ)) :
    (∑' n : ℕ, a n * rieszPrimeTest (n / X)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
        LSeries a (rieszMellinLine σ t) * rieszVerticalWeight X σ t := by
  let F : ℕ → ℝ → ℂ := fun n t =>
    LSeries.term a (rieszMellinLine σ t) n * rieszVerticalWeight X σ t
  have hnorm (n : ℕ) (t : ℝ) :
      ‖F n t‖ = ‖LSeries.term a (σ : ℂ) n‖ * ‖rieszVerticalWeight X σ t‖ := by
    simp [F, norm_mul, LSeries.norm_term_eq, rieszMellinLine]
  have hcont (n : ℕ) : Continuous (fun t => LSeries.term a (rieszMellinLine σ t) n) := by
    by_cases hn : n = 0
    · subst n
      simp only [LSeries.term_zero]
      exact continuous_const
    · simp only [LSeries.term_of_ne_zero hn]
      exact continuous_const.div ((rieszMellinLine_continuous σ).const_cpow
        (.inl (by exact_mod_cast hn))) (fun _ => Complex.cpow_ne_zero_iff.mpr
          (.inl (by exact_mod_cast hn)))
  have hint (n : ℕ) : Integrable (F n) := by
    apply ((rieszVerticalWeight_integrable X σ hX hσ).norm.const_mul
      ‖LSeries.term a (σ : ℂ) n‖).mono'
    · exact ((hcont n).mul (rieszVerticalWeight_continuous X σ hX (by linarith))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun t => (hnorm n t).le)
  have hsum : Summable (fun n => ∫ t : ℝ, ‖F n t‖) := by
    apply (ha.norm.mul_right (∫ t : ℝ, ‖rieszVerticalWeight X σ t‖)).congr
    intro n
    simp only [hnorm, integral_const_mul]
  have hinv (n : ℕ) : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, F n t) = a n * rieszPrimeTest (n / X) := by
    by_cases hn : n = 0
    · subst n
      simp [F, ha0]
    have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hkernel (t : ℝ) : F n t = a n *
        (((n : ℝ) / X : ℝ) : ℂ) ^ (-rieszMellinLine σ t) *
          rieszMellinKernel (rieszMellinLine σ t) := by
      dsimp only [F]
      rw [LSeries.term_of_ne_zero hn, rieszVerticalWeight,
        Complex.cpow_neg, Complex.ofReal_div,
        Complex.div_cpow_ofReal_nonneg hnR.le hX.le, inv_div]
      push_cast
      ring
    simp_rw [hkernel, mul_assoc]
    rw [integral_const_mul]
    have h := rieszPrimeTest_mellin_inversion σ ((n : ℝ) / X) hσ (div_pos hnR hX)
    change ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ,
      (((n : ℝ) / X : ℝ) : ℂ) ^ (-rieszMellinLine σ t) *
        rieszMellinKernel (rieszMellinLine σ t)) = _ at h
    rw [← h]
    ring
  calc
    _ = ∑' n : ℕ, ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F n t :=
      tsum_congr (fun n => (hinv n).symm)
    _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∑' n : ℕ, ∫ t : ℝ, F n t := tsum_mul_left
    _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, ∑' n : ℕ, F n t := by
      rw [integral_tsum_of_summable_integral_norm hint hsum]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      exact tsum_mul_right
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ordinaryRieszMean (X : ℝ) : ℂ :=
  ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * rieszPrimeTest (n / X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinaryRieszMean_eq_vertical_logDerivative (X σ : ℝ)
    (hX : 0 < X) (hσ : 1 < σ) :
    ordinaryRieszMean X = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
      (-logDeriv riemannZeta (rieszMellinLine σ t)) * rieszVerticalWeight X σ t := by
  rw [ordinaryRieszMean, riesz_mean_eq_vertical_lseries _ (by simp) X σ hX hσ.le
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hσ))]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (by simpa [rieszMellinLine] using hσ)]
  simp only [logDeriv_apply, neg_div]
end Bounty
end
section
open Complex Set Filter MeasureTheory DirichletCharacter
open scoped Topology
namespace ThirdZetaContour
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def regularizedZeta : ℂ → ℂ := LFunctionTrivChar₁ 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regularizedZeta_apply {s : ℂ} (hs : s ≠ 1) :
    regularizedZeta s = (s - 1) * riemannZeta s := by
  simp only [regularizedZeta, LFunctionTrivChar₁, Function.update_of_ne hs,
    LFunctionTrivChar, LFunction_modOne_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regularizedZeta_ne_zero (s : ℂ) (hs : (23 / 24 : ℝ) < s.re) :
    regularizedZeta s ≠ 0 := by
  by_cases h : s = 1
  · subst s
    exact LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [regularizedZeta_apply h]
    exact mul_ne_zero (sub_ne_zero.mpr h)
      (OAI.ShortDraft.riemannZeta_ne_zero_of_re_gt s hs h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def centeredLogDerivative (s : ℂ) : ℂ := -logDeriv regularizedZeta s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centeredLogDerivative_analytic :
    AnalyticOnNhd ℂ centeredLogDerivative {s : ℂ | (23 / 24 : ℝ) < s.re} := by
  intro s hs
  have hF : AnalyticAt ℂ regularizedZeta s :=
    (differentiable_LFunctionTrivChar₁ 1).analyticAt s
  exact (hF.deriv.div hF (regularizedZeta_ne_zero s hs)).neg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centeredLogDerivative_eq {s : ℂ} (hs : s ≠ 1)
    (hre : (23 / 24 : ℝ) < s.re) :
    centeredLogDerivative s = -logDeriv riemannZeta s - 1 / (s - 1) := by
  have hn := OAI.ShortDraft.riemannZeta_ne_zero_of_re_gt s hre hs
  have hd : deriv regularizedZeta s =
      (s - 1) * deriv riemannZeta s + riemannZeta s := by
    simpa only [regularizedZeta, LFunctionTrivChar, LFunction_modOne_eq] using
      deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs
  simp only [centeredLogDerivative, logDeriv_apply, hd, regularizedZeta_apply hs]
  field_simp
  <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centeredRiesz_rectangle_zero (X : ℝ) (hX : 0 < X)
    (a b c d : ℝ) (ha : (23 / 24 : ℝ) < a) (hab : a ≤ b) :
    OAI.Ostmann.rectangleBoundaryIntegral
      (fun s => centeredLogDerivative s * OAI.Ostmann.rieszContourWeight X s)
      a b c d = 0 := by
  apply OAI.Ostmann.rectangleBoundaryIntegral_eq_zero
  intro s hs
  have hsa : a ≤ s.re := ((uIcc_of_le hab) ▸ hs.1).1
  exact (centeredLogDerivative_analytic s (ha.trans_le hsa)).mul
    (OAI.Ostmann.rieszContourWeight_analyticAt X hX s (by linarith))
open OAI.Ostmann
open scoped Interval
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem riesz_horizontal_bound (f : ℂ → ℂ)
    (X a b t M : ℝ) (hX : 1 ≤ X) (hab : a ≤ b) (ht : 0 < |t|) (hM : 0 ≤ M)
    (hb : ∀ σ ∈ Icc a b, ‖f ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M) :
    ‖∫ σ in a..b, f ((σ : ℂ) + (t : ℂ) * I) *
        rieszContourWeight X ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      (M * X ^ b / t ^ 2) * (b - a) := by
  have hXp : 0 < X := by linarith
  have hpoint : ∀ σ ∈ Ι a b,
      ‖f ((σ : ℂ) + (t : ℂ) * I) *
        rieszContourWeight X ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M * X ^ b / t ^ 2 := by
    intro σ hσ
    have hσ' : σ ∈ Icc a b := by
      have hh := uIoc_subset_uIcc hσ
      rwa [uIcc_of_le hab] at hh
    have hk := rieszMellinKernel_im_bound ((σ : ℂ) + (t : ℂ) * I) (by simpa using ht)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, sq_abs] at hk
    have hx : X ^ σ ≤ X ^ b := Real.rpow_le_rpow_of_exponent_le hX hσ'.2
    rw [norm_mul, rieszContourWeight, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hXp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
    have hh := mul_le_mul (hb σ hσ') (mul_le_mul hx hk (norm_nonneg _) (Real.rpow_nonneg hXp.le _))
      (by positivity) hM
    exact hh.trans_eq (by ring)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem riesz_left_bound : ∃ K : ℝ, 0 < K ∧
    ∀ (f : ℂ → ℂ) (X a T M : ℝ), 0 < X → 1 / 2 ≤ a → 0 ≤ M →
      (∀ t ∈ Icc (-T) T, ‖f (rieszMellinLine a t)‖ ≤ M) →
      ‖∫ t in Icc (-T) T, f (rieszMellinLine a t) * rieszVerticalWeight X a t‖ ≤
        K * M * X ^ a := by
  let J := ∫ t : ℝ, rieszLineMajorant t
  have hJ : 0 ≤ J := integral_nonneg rieszLineMajorant_nonneg
  refine ⟨J + 1, by linarith, ?_⟩
  intro f X a T M hX ha hM hb
  have hg : Integrable (fun t : ℝ => (M * X ^ a) * rieszLineMajorant t) :=
    rieszLineMajorant_integrable.const_mul _
  have hnorm : ‖∫ t in Icc (-T) T, f (rieszMellinLine a t) * rieszVerticalWeight X a t‖ ≤
      ∫ t in Icc (-T) T, (M * X ^ a) * rieszLineMajorant t := by
    apply norm_integral_le_of_norm_le hg.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hk := rieszMellinKernel_half_strip (rieszMellinLine a t) (by simpa [rieszMellinLine] using ha)
    simp only [rieszMellinLine, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
      zero_add] at hk
    rw [norm_mul, rieszVerticalWeight_norm X a t hX]
    have hh := mul_le_mul (hb t ht) (mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hX.le a))
      (by positivity) hM
    exact hh.trans_eq (by ring)
  have hfull := setIntegral_le_integral hg
    (Filter.Eventually.of_forall (fun t => mul_nonneg (by positivity) (rieszLineMajorant_nonneg t)))
    (s := Icc (-T) T)
  simp only [integral_const_mul] at hnorm hfull
  apply (hnorm.trans hfull).trans
  dsimp only [J] at hJ ⊢
  nlinarith [mul_nonneg hM (Real.rpow_nonneg hX.le a)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centeredRiesz_rectangle_bound : ∃ K : ℝ, 0 < K ∧
    ∀ (X a b T M : ℝ), 1 ≤ X → (23 / 24 : ℝ) < a → a ≤ b →
      0 < T → 0 ≤ M →
      (∀ z ∈ uIcc a b ×ℂ uIcc (-T) T, ‖centeredLogDerivative z‖ ≤ M) →
      ‖∫ t in -T..T, centeredLogDerivative (rieszMellinLine b t) * rieszVerticalWeight X b t‖ ≤
        K * M * X ^ a + 2 * (M * X ^ b / T ^ 2) * (b - a) := by
  obtain ⟨K,hK,hleft⟩ := riesz_left_bound
  refine ⟨K,hK,?_⟩
  intro X a b T M hX ha hab hT hM hb
  have hXp : 0 < X := by linarith
  have hpoint (σ t : ℝ) (hσ : σ ∈ Icc a b) (ht : t ∈ Icc (-T) T) :
      ‖centeredLogDerivative ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M := by
    apply hb _ ⟨?_,?_⟩
    · simpa [uIcc_of_le hab] using hσ
    · simpa [uIcc_of_le (by linarith : -T ≤ T)] using ht
  have hl := hleft centeredLogDerivative X a T M hXp (by linarith) hM
    (fun t ht => hpoint a t ⟨le_rfl,hab⟩ ht)
  have hl' :
      ‖∫ t in -T..T, centeredLogDerivative (rieszMellinLine a t) * rieszVerticalWeight X a t‖ ≤
        K * M * X ^ a := by
    simpa only [intervalIntegral.integral_of_le (by linarith : -T ≤ T),
      integral_Icc_eq_integral_Ioc] using hl
  have hu := riesz_horizontal_bound centeredLogDerivative X a b T M hX hab
    (by rwa [abs_of_pos hT]) hM (fun σ hσ => hpoint σ T hσ ⟨by linarith,le_rfl⟩)
  have hd := riesz_horizontal_bound centeredLogDerivative X a b (-T) M hX hab
    (by rwa [abs_neg,abs_of_pos hT]) hM (fun σ hσ => hpoint σ (-T) hσ ⟨le_rfl,by linarith⟩)
  rw [neg_sq] at hd
  have hz := centeredRiesz_rectangle_zero X hXp a b (-T) T ha hab
  have hv := rectangle_vertical_shift_norm_bound _ a b (-T) T hz
  change ‖∫ t in -T..T, centeredLogDerivative (rieszMellinLine b t) * rieszVerticalWeight X b t‖ ≤
    ‖∫ t in -T..T, centeredLogDerivative (rieszMellinLine a t) * rieszVerticalWeight X a t‖ + _ + _ at hv
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scalar_vertical_inversion (X σ : ℝ) (hX : 0 < X) (hσ : 1 ≤ σ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, rieszVerticalWeight X σ t) =
      rieszPrimeTest (1 / X) := by
  have hi := rieszPrimeTest_mellin_inversion σ (1 / X) hσ (by positivity)
  change ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ,
    ((1 / X : ℝ) : ℂ) ^ (-rieszMellinLine σ t) *
      rieszMellinKernel (rieszMellinLine σ t)) = _ at hi
  simpa only [one_div, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hX.le,
    Complex.cpow_neg, inv_inv, rieszVerticalWeight] using hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def poleVerticalIntegrand (X t : ℝ) : ℂ :=
  (1 / (rieszMellinLine 2 t - 1)) * rieszVerticalWeight X 2 t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem poleVerticalIntegrand_eq (X t : ℝ) (hX : 0 < X) :
    poleVerticalIntegrand X t =
      ((X : ℂ) * rieszVerticalWeight X 1 t - rieszVerticalWeight X 2 t) / 2 := by
  have he : rieszMellinLine 2 t = rieszMellinLine 1 t + 1 := by
    unfold rieszMellinLine
    push_cast
    ring
  have hn0 : rieszMellinLine 1 t ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [rieszMellinLine] at this
  have hn1 : rieszMellinLine 1 t + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [rieszMellinLine] at this
  have hn2 : rieszMellinLine 1 t + 1 + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [rieszMellinLine] at this
  simp only [poleVerticalIntegrand, rieszVerticalWeight, he, add_sub_cancel_right,
    Complex.cpow_add _ _ (by exact_mod_cast hX.ne' : (X : ℂ) ≠ 0),
    Complex.cpow_one, rieszMellinKernel]
  field_simp
  <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem poleVerticalIntegrand_integrable (X : ℝ) (hX : 0 < X) :
    Integrable (poleVerticalIntegrand X) := by
  have h := ((rieszVerticalWeight_integrable X 1 hX le_rfl).const_mul (X : ℂ)).sub
    (rieszVerticalWeight_integrable X 2 hX (by norm_num))
  convert h.div_const (2 : ℂ) using 1
  funext t
  exact poleVerticalIntegrand_eq X t hX
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pole_vertical_integral (X : ℝ) (hX : 1 ≤ X) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, poleVerticalIntegrand X t) =
      (X : ℂ) / 2 - 1 + 1 / (2 * X) := by
  have hXp : 0 < X := by linarith
  have hi1 := scalar_vertical_inversion X 1 hXp le_rfl
  have hi2 := scalar_vertical_inversion X 2 hXp (by norm_num)
  have hfun : poleVerticalIntegrand X =
      fun t => ((X : ℂ) * rieszVerticalWeight X 1 t - rieszVerticalWeight X 2 t) / 2 :=
    funext (fun t => poleVerticalIntegrand_eq X t hXp)
  rw [hfun, integral_div, integral_sub
    ((rieszVerticalWeight_integrable X 1 hXp le_rfl).const_mul (X : ℂ))
    (rieszVerticalWeight_integrable X 2 hXp (by norm_num)), integral_const_mul]
  have ht0 : 0 ≤ 1 - 1 / X := sub_nonneg.mpr ((div_le_one hXp).mpr hX)
  have ht : rieszPrimeTest (1 / X) = (1 : ℂ) - 1 / X := by
    unfold rieszPrimeTest
    simp only [max_eq_left ht0, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_div]
  rw [ht] at hi1 hi2
  calc
    _ = ((X : ℂ) * (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, rieszVerticalWeight X 1 t) -
      (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, rieszVerticalWeight X 2 t)) / 2 := by ring
    _ = _ := by
      rw [hi1,hi2]
      field_simp [show (X : ℂ) ≠ 0 by exact_mod_cast hXp.ne']
      <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centered_right_bound : ∃ N : ℝ, 0 < N ∧
    ∀ t : ℝ, ‖centeredLogDerivative (rieszMellinLine 2 t)‖ ≤ N := by
  let D : ℝ := ‖deriv riemannZeta 2 / riemannZeta 2‖
  refine ⟨D + 1, by dsimp [D]; positivity, ?_⟩
  intro t
  have hs : rieszMellinLine 2 t ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    norm_num [rieszMellinLine] at this
  rw [centeredLogDerivative_eq hs (by norm_num [rieszMellinLine])]
  have hb := dlog_riemannZeta_bdd_on_vertical_lines_generalized 2 2 t (by norm_num) le_rfl
  rw [neg_div,norm_neg] at hb
  change ‖logDeriv riemannZeta (rieszMellinLine 2 t)‖ ≤ D at hb
  have hden : 1 ≤ ‖rieszMellinLine 2 t - 1‖ := by
    have h := Complex.re_le_norm (rieszMellinLine 2 t - 1)
    norm_num [rieszMellinLine] at h
    change 1 ≤ ‖(2 : ℂ) + (t : ℂ) * I - 1‖
    exact h
  have hp : ‖(1 : ℂ) / (rieszMellinLine 2 t - 1)‖ ≤ 1 := by
    rw [norm_div,norm_one]
    exact (div_le_one (by linarith)).mpr hden
  calc
    _ ≤ ‖-logDeriv riemannZeta (rieszMellinLine 2 t)‖ +
      ‖(1 : ℂ) / (rieszMellinLine 2 t - 1)‖ := norm_sub_le _ _
    _ ≤ D + 1 := by rw [norm_neg]; linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centered_growth_of_zeta_bound
    (hlarge : ∀ s : ℂ, (47 / 48 : ℝ) ≤ s.re → s.re ≤ 2 → 3 < |s.im| →
      ‖logDeriv riemannZeta s‖ ≤ 19200 * Real.log (24 * (|s.im| + 2))) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (47 / 48 : ℝ) ≤ s.re → s.re ≤ 2 →
      ‖centeredLogDerivative s‖ ≤ C * (1 + Real.log (24 * (|s.im| + 2))) := by
  let K : Set ℂ := Icc (47 / 48 : ℝ) 2 ×ℂ Icc (-3 : ℝ) 3
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hc : ContinuousOn centeredLogDerivative K :=
    centeredLogDerivative_analytic.continuousOn.mono (by
      intro s hs
      change s.re ∈ Icc (47 / 48 : ℝ) 2 ∧ s.im ∈ Icc (-3 : ℝ) 3 at hs
      change (23 / 24 : ℝ) < s.re
      linarith [hs.1.1])
  obtain ⟨C0,hC0⟩ := hK.exists_bound_of_continuousOn hc
  let C : ℝ := |C0| + 19201
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro s hlo hhi
  have hlog : 0 ≤ Real.log (24 * (|s.im| + 2)) :=
    Real.log_nonneg (by linarith [abs_nonneg s.im])
  have hCbig : 19201 ≤ C := by dsimp [C]; linarith [abs_nonneg C0]
  by_cases ht : 3 < |s.im|
  · have hs : s ≠ 1 := by intro h; norm_num [h] at ht
    rw [centeredLogDerivative_eq hs (by linarith)]
    have hb := hlarge s hlo hhi ht
    have hden : 1 ≤ ‖s - 1‖ := by
      have h := Complex.abs_im_le_norm (s - 1)
      simp only [sub_im, one_im, sub_zero] at h
      linarith
    have hp : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 := by
      rw [norm_div,norm_one]
      exact (div_le_one (by linarith)).mpr hden
    have hh := norm_sub_le (-logDeriv riemannZeta s) (1 / (s - 1))
    rw [norm_neg] at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hCbig) hlog]
  · have hmem : s ∈ K := by
      change s.re ∈ Icc (47 / 48 : ℝ) 2 ∧ s.im ∈ Icc (-3 : ℝ) 3
      exact ⟨⟨hlo,hhi⟩,abs_le.mp (le_of_not_gt ht)⟩
    have hb := hC0 s hmem
    have hab := le_abs_self C0
    nlinarith [mul_nonneg hC.le hlog]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_bound_inv_sq (g : ℝ → ℂ) (C T : ℝ) (hT : 0 < T)
    (hbound : ∀ t : ℝ, T < t → ‖g t‖ ≤ C / t ^ 2) :
    ‖∫ t in Ioi T, g t‖ ≤ C / T := by
  have hg : IntegrableOn (fun t : ℝ => C * t ^ (-(2 : ℝ))) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul C
  have hn : ‖∫ t in Ioi T, g t‖ ≤ ∫ t in Ioi T, C * t ^ (-(2 : ℝ)) := by
    apply norm_integral_le_of_norm_le hg
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hb := hbound t ht
    simpa only [Real.rpow_neg (hT.trans ht).le, Real.rpow_two, div_eq_mul_inv] using hb
  apply hn.trans_eq
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hT]
  norm_num only [neg_add_cancel_left, neg_div_neg_eq, div_one, Real.rpow_neg_one]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem riesz_right_integrable (f : ℂ → ℂ) (X N : ℝ) (hX : 0 < X)
    (hcont : Continuous (fun t : ℝ => f (rieszMellinLine 2 t)))
    (hbound : ∀ t : ℝ, ‖f (rieszMellinLine 2 t)‖ ≤ N) :
    Integrable (fun t => f (rieszMellinLine 2 t) * rieszVerticalWeight X 2 t) := by
  apply ((rieszVerticalWeight_integrable X 2 hX (by norm_num)).norm.const_mul N).mono'
    (hcont.mul (rieszVerticalWeight_continuous X 2 hX (by norm_num))).aestronglyMeasurable
  filter_upwards with t
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hbound t) (norm_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem riesz_right_truncation (f : ℂ → ℂ) (X T N : ℝ) (hX : 0 < X)
    (hT : 0 < T) (hN : 0 ≤ N)
    (hcont : Continuous (fun t : ℝ => f (rieszMellinLine 2 t)))
    (hbound : ∀ t : ℝ, ‖f (rieszMellinLine 2 t)‖ ≤ N) :
    ‖∫ t : ℝ, f (rieszMellinLine 2 t) * rieszVerticalWeight X 2 t‖ ≤
      ‖∫ t in -T..T, f (rieszMellinLine 2 t) * rieszVerticalWeight X 2 t‖ +
        2 * N * X ^ (2 : ℕ) / T := by
  let g := fun t => f (rieszMellinLine 2 t) * rieszVerticalWeight X 2 t
  have hpoint (t : ℝ) (ht : 0 < |t|) : ‖g t‖ ≤ N * X ^ (2 : ℕ) / t ^ 2 := by
    have hk := rieszMellinKernel_im_bound (rieszMellinLine 2 t) (by simpa [rieszMellinLine] using ht)
    simp only [rieszMellinLine, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
      zero_add, sq_abs] at hk
    dsimp only [g]
    rw [norm_mul, rieszVerticalWeight_norm X 2 t hX, Real.rpow_two]
    have h := mul_le_mul (hbound t) (mul_le_mul_of_nonneg_left hk (sq_nonneg X))
      (by positivity) hN
    exact h.trans_eq (by ring)
  have hp := tail_bound_inv_sq g (N * X ^ (2 : ℕ)) T hT
    (fun t ht => hpoint t (by rw [abs_of_pos (hT.trans ht)]; exact hT.trans ht))
  have hn := tail_bound_inv_sq (fun t => g (-t)) (N * X ^ (2 : ℕ)) T hT (by
    intro t ht
    simpa only [neg_sq] using hpoint (-t) (by rw [abs_neg,abs_of_pos (hT.trans ht)]; exact hT.trans ht))
  rw [integral_comp_neg_Ioi T g] at hn
  have hi := riesz_right_integrable f X N hX hcont hbound
  have hsum : ‖∫ t : ℝ, g t‖ ≤ ‖∫ t in Iic (-T), g t‖ +
      ‖∫ t in -T..T, g t‖ + ‖∫ t in Ioi T, g t‖ := by
    rw [integral_three_parts g hi T]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  change ‖∫ t : ℝ, g t‖ ≤ ‖∫ t in -T..T, g t‖ + _
  rw [show 2 * N * X ^ (2 : ℕ) / T = 2 * (N * X ^ (2 : ℕ) / T) by ring]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centered_right_continuous :
    Continuous (fun t : ℝ => centeredLogDerivative (rieszMellinLine 2 t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (centeredLogDerivative_analytic _ (by norm_num [rieszMellinLine])).continuousAt.comp
    (rieszMellinLine_continuous 2).continuousAt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinaryRieszMean_centered (X : ℝ) (hX : 1 ≤ X) :
    Bounty.ordinaryRieszMean X =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t : ℝ, centeredLogDerivative (rieszMellinLine 2 t) * rieszVerticalWeight X 2 t) +
      ((X : ℂ) / 2 - 1 + 1 / (2 * X)) := by
  have hXp : 0 < X := by linarith
  obtain ⟨N,hN,hb⟩ := centered_right_bound
  have hi := riesz_right_integrable centeredLogDerivative X N hXp centered_right_continuous hb
  have hp := poleVerticalIntegrand_integrable X hXp
  have he : (fun t : ℝ => (-logDeriv riemannZeta (rieszMellinLine 2 t)) * rieszVerticalWeight X 2 t) =
      fun t => centeredLogDerivative (rieszMellinLine 2 t) * rieszVerticalWeight X 2 t +
        poleVerticalIntegrand X t := by
    funext t
    have hs : rieszMellinLine 2 t ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      norm_num [rieszMellinLine] at this
    rw [centeredLogDerivative_eq hs (by norm_num [rieszMellinLine])]
    unfold poleVerticalIntegrand
    ring
  rw [Bounty.ordinaryRieszMean_eq_vertical_logDerivative X 2 hXp (by norm_num),
    he, integral_add hi hp, mul_add, pole_vertical_integral X hX]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinaryRieszMean_error_le_centered (X : ℝ) (hX : 1 ≤ X) :
    ‖Bounty.ordinaryRieszMean X - (X : ℂ) / 2‖ ≤
      ‖∫ t : ℝ, centeredLogDerivative (rieszMellinLine 2 t) * rieszVerticalWeight X 2 t‖ + 2 := by
  have hXp : 0 < X := by linarith
  have hc : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr (by linarith [Real.pi_gt_three])
  have hr0 : 0 ≤ (1 : ℝ) / (2 * X) := by positivity
  have hr1 : (1 : ℝ) / (2 * X) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hp : ‖(1 : ℂ) / (2 * X)‖ ≤ 1 := by
    have he : (1 : ℂ) / (2 * X) = (((1 : ℝ) / (2 * X) : ℝ) : ℂ) := by push_cast; rfl
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr0]
    exact hr1
  rw [ordinaryRieszMean_centered X hX]
  have he : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, centeredLogDerivative (rieszMellinLine 2 t) * rieszVerticalWeight X 2 t) +
      ((X : ℂ) / 2 - 1 + 1 / (2 * X)) - (X : ℂ) / 2 =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, centeredLogDerivative (rieszMellinLine 2 t) * rieszVerticalWeight X 2 t) +
      (-1 + 1 / (2 * X)) := by ring
  rw [he]
  have hn := norm_add_le
    (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, centeredLogDerivative (rieszMellinLine 2 t) * rieszVerticalWeight X 2 t)
    (-1 + 1 / (2 * X))
  have hsmall := norm_add_le (-1 : ℂ) (1 / (2 * X))
  rw [norm_mul] at hn
  norm_num only [norm_neg,norm_one] at hsmall
  have hm := mul_le_of_le_one_left
    (norm_nonneg (∫ t : ℝ, centeredLogDerivative (rieszMellinLine 2 t) * rieszVerticalWeight X 2 t)) hc
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinaryRieszMean_log_bound
    (hlarge : ∀ s : ℂ, (47 / 48 : ℝ) ≤ s.re → s.re ≤ 2 → 3 < |s.im| →
      ‖logDeriv riemannZeta s‖ ≤ 19200 * Real.log (24 * (|s.im| + 2))) :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℝ, 2 ≤ X →
      ‖Bounty.ordinaryRieszMean X - (X : ℂ) / 2‖ ≤
        D * X ^ (47 / 48 : ℝ) * (1 + Real.log (24 * (X ^ (2 : ℕ) + 2))) := by
  obtain ⟨C,hC,hgrowth⟩ := centered_growth_of_zeta_bound hlarge
  obtain ⟨N,hN,hright⟩ := centered_right_bound
  obtain ⟨K,hK,hrect⟩ := centeredRiesz_rectangle_bound
  let D := (K + 3) * C + 2 * N + 2
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro X hX
  let L := 1 + Real.log (24 * (X ^ (2 : ℕ) + 2))
  let M := C * L
  have hXp : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hXX : 1 ≤ X ^ (2 : ℕ) := by nlinarith
  have hL : 1 ≤ L := by
    have hh : 0 ≤ Real.log (24 * (X ^ (2 : ℕ) + 2)) := Real.log_nonneg (by nlinarith)
    dsimp [L]
    linarith
  have hM : 0 ≤ M := mul_nonneg hC.le (by linarith)
  have hpow : 1 ≤ X ^ (47 / 48 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  have hbound : ∀ z ∈ uIcc (47 / 48 : ℝ) 2 ×ℂ uIcc (-(X ^ (2 : ℕ))) (X ^ (2 : ℕ)),
      ‖centeredLogDerivative z‖ ≤ M := by
    intro z hz
    have hz' : z.re ∈ Icc (47 / 48 : ℝ) 2 ∧ z.im ∈ Icc (-(X ^ (2 : ℕ))) (X ^ (2 : ℕ)) := by
      simpa only [mem_reProdIm,uIcc_of_le (by norm_num : (47 / 48 : ℝ) ≤ 2),
        uIcc_of_le (by nlinarith : -(X ^ (2 : ℕ)) ≤ X ^ (2 : ℕ))] using hz
    have hh := hgrowth z hz'.1.1 hz'.1.2
    have hl : Real.log (24 * (|z.im| + 2)) ≤ Real.log (24 * (X ^ (2 : ℕ) + 2)) := by
      apply Real.log_le_log (by positivity)
      have hi := abs_le.mpr hz'.2
      linarith
    exact hh.trans (mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) hC.le)
  have hr := hrect X (47 / 48) 2 (X ^ (2 : ℕ)) M hX1 (by norm_num) (by norm_num)
    (by positivity) hM hbound
  have ht := riesz_right_truncation centeredLogDerivative X (X ^ (2 : ℕ)) N hXp
    (by positivity) hN.le centered_right_continuous hright
  have htail : 2 * N * X ^ (2 : ℕ) / X ^ (2 : ℕ) = 2 * N := by field_simp
  rw [htail] at ht
  rw [Real.rpow_two] at hr
  have hquot : M * X ^ (2 : ℕ) / (X ^ (2 : ℕ)) ^ 2 ≤ M := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact mul_le_mul_of_nonneg_left (by nlinarith : X ^ (2 : ℕ) ≤ (X ^ (2 : ℕ)) ^ 2) hM
  have hmPow : M ≤ M * X ^ (47 / 48 : ℝ) := by nlinarith
  have hb := ordinaryRieszMean_error_le_centered X hX1
  have hbase : ‖Bounty.ordinaryRieszMean X - (X : ℂ) / 2‖ ≤
      (K + 3) * M * X ^ (47 / 48 : ℝ) + 2 * N + 2 := by
    nlinarith
  have hLP : 1 ≤ X ^ (47 / 48 : ℝ) * L := one_le_mul_of_one_le_of_one_le hpow hL
  apply hbase.trans
  change (K + 3) * M * X ^ (47 / 48 : ℝ) + 2 * N + 2 ≤ D * X ^ (47 / 48 : ℝ) * L
  dsimp only [D,M]
  nlinarith [mul_nonneg (show 0 ≤ 2 * N + 2 by linarith) (sub_nonneg.mpr hLP)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinaryRieszMean_logarithmic_bound
    (hlarge : ∀ s : ℂ, (47 / 48 : ℝ) ≤ s.re → s.re ≤ 2 → 3 < |s.im| →
      ‖logDeriv riemannZeta s‖ ≤ 19200 * Real.log (24 * (|s.im| + 2))) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      ‖Bounty.ordinaryRieszMean X - (X : ℂ) / 2‖ ≤ C * X ^ (47 / 48 : ℝ) * Real.log X := by
  obtain ⟨D,hD,hbound⟩ := ordinaryRieszMean_log_bound hlarge
  refine ⟨12 * D, by positivity, ?_⟩
  intro X hX
  have hl := Bounty.riesz_conductor_log_bound (q := 1) (by norm_num) hX
  simp only [mul_one,one_mul] at hl
  calc
    _ ≤ D * X ^ (47 / 48 : ℝ) * (1 + Real.log (24 * (X ^ (2 : ℕ) + 2))) := hbound X hX
    _ ≤ D * X ^ (47 / 48 : ℝ) * (12 * Real.log X) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by ring
end ThirdZetaContour
end
section
open Complex Finset MeasureTheory OAI.Ostmann
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem riesz_centered_unsmoothing_bound {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 0 < x) {m : ℕ} (hm : 0 < m) :
    ‖twistedPsi χ x - (x : ℂ)‖ ≤
      ((x + m) * ‖smoothedTwistedPsi χ (x + m) - ((x + m : ℝ) : ℂ) / 2‖ +
        x * ‖smoothedTwistedPsi χ x - (x : ℂ) / 2‖ +
        (m : ℝ) ^ 2 * (Real.log (x + m) + 1 / 2)) / m := by
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  let R : ℂ := ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
    mangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)
  have he := riesz_smoothed_difference χ hx m
  rw [← riesz_twistedPsi_sum] at he
  have halg : (m : ℂ) * (twistedPsi χ x - (x : ℂ)) =
      (((x + m : ℝ) : ℂ) * (smoothedTwistedPsi χ (x + m) - ((x + m : ℝ) : ℂ) / 2) -
        (x : ℂ) * (smoothedTwistedPsi χ x - (x : ℂ) / 2) - R) + (m : ℂ) ^ 2 / 2 := by
    dsimp only [R]
    push_cast at *
    linear_combination -he
  have hR : ‖R‖ ≤ (m : ℝ)^2 * Real.log (x + m) := riesz_smoothed_remainder χ hx m
  apply (le_div_iff₀ hmp).mpr
  calc
    _ = ‖(m : ℂ) * (twistedPsi χ x - (x : ℂ))‖ := by rw [norm_mul, Complex.norm_natCast]; ring
    _ ≤ ‖((x + m : ℝ) : ℂ) * (smoothedTwistedPsi χ (x + m) - ((x + m : ℝ) : ℂ) / 2) -
        (x : ℂ) * (smoothedTwistedPsi χ x - (x : ℂ) / 2) - R‖ + ‖(m : ℂ)^2 / 2‖ := by
      rw [halg]
      exact norm_add_le _ _
    _ ≤ (‖((x + m : ℝ) : ℂ) * (smoothedTwistedPsi χ (x + m) - ((x + m : ℝ) : ℂ) / 2)‖ +
        ‖(x : ℂ) * (smoothedTwistedPsi χ x - (x : ℂ) / 2)‖ + ‖R‖) + ‖(m : ℂ)^2 / 2‖ := by
      refine add_le_add ?_ le_rfl
      exact (norm_sub_le _ R).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ((x + m) * ‖smoothedTwistedPsi χ (x + m) - ((x + m : ℝ) : ℂ) / 2‖ +
        x * ‖smoothedTwistedPsi χ x - (x : ℂ) / 2‖ + (m : ℝ)^2 * Real.log (x + m)) + (m : ℝ)^2 / 2 := by
      simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hx,
        abs_of_pos (by positivity : 0 < x + (m : ℝ)), norm_div, norm_pow, Complex.norm_natCast]
      norm_num
      exact hR
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem principal_twistedPsi (x : ℝ) :
    twistedPsi (1 : DirichletCharacter ℂ 1) x = (Chebyshev.psi x : ℂ) := by
  have hc (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
    rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
  simp [twistedPsi, Chebyshev.psi, hc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem principal_smoothedTwistedPsi {x : ℝ} (hx : 0 < x) :
    smoothedTwistedPsi (1 : DirichletCharacter ℂ 1) x = ordinaryRieszMean x := by
  classical
  have hc (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
    rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
  have hs (n : ℕ) (hn : n ∉ Icc 1 ⌊x⌋₊) :
      (ArithmeticFunction.vonMangoldt n : ℂ) * rieszPrimeTest (n / x) = 0 := by
    by_cases hn0 : n = 0
    · subst n
      simp
    · have hlarge : ⌊x⌋₊ < n := by simp only [mem_Icc] at hn; omega
      have hnlarge : x < n := Nat.lt_of_floor_lt hlarge
      have hdiv : 1 < (n : ℝ) / x := (one_lt_div hx).mpr hnlarge
      simp [rieszPrimeTest, max_eq_right (by linarith : 1 - (n : ℝ) / x ≤ 0)]
  rw [ordinaryRieszMean, tsum_eq_sum hs]
  unfold smoothedTwistedPsi
  apply sum_congr rfl
  intro n hn
  have hnle : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp (mem_Icc.mp hn).2
  have hdiv : (n : ℝ) / x ≤ 1 := (div_le_one hx).mpr hnle
  simp [mangoldtTwist, hc, rieszPrimeTest, max_eq_left (by linarith : 0 ≤ 1 - (n : ℝ) / x)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centered_twistedPsi_bound_of_smoothed_exponent {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hq : 0 < q) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ y : ℝ, 2 ≤ y → ‖smoothedTwistedPsi χ y - (y : ℂ) / 2‖ ≤
      C * y ^ θ * Real.log ((q : ℝ) * y))
    {x : ℝ} (hx : 2 ≤ x) :
    ‖twistedPsi χ x - (x : ℂ)‖ ≤ (28 * C + 8) * x ^ ((1 + θ) / 2) * Real.log ((q : ℝ) * x) := by
  let p : ℝ := x ^ ((1 + θ) / 2)
  let m : ℕ := ⌈p⌉₊
  let L : ℝ := Real.log ((q : ℝ) * x)
  have hx0 : 0 < x := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hL : 0 ≤ L := Real.log_nonneg (by nlinarith)
  have hp1 : 1 ≤ p := Real.one_le_rpow (by linarith) (by linarith)
  have hp0 : 0 < p := by linarith
  have hpx : p ≤ x := by
    calc
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x := Real.rpow_one _
  have hmp : p ≤ (m : ℝ) := Nat.le_ceil p
  have hm2p : (m : ℝ) ≤ 2 * p := by
    have hh := Nat.ceil_lt_add_one hp0.le
    dsimp [m]
    linarith
  have hm : 0 < m := Nat.ceil_pos.mpr hp0
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hym : x + (m : ℝ) ≤ 3 * x := by linarith
  have hy2 : 2 ≤ x + (m : ℝ) := by linarith
  have hpow := power_three_scale_le_of_exponent hθ0 hθ1 hx0 (by positivity : 0 ≤ x + (m : ℝ)) hym
  have hlog := log_three_scale_le hq1 hx (by positivity : 0 < x + (m : ℝ)) hym
  have hlog0 : 0 ≤ Real.log ((q : ℝ) * (x + (m : ℝ))) :=
    Real.log_nonneg (by nlinarith)
  have hsmy : ‖smoothedTwistedPsi χ (x + m) - ((x + m : ℝ) : ℂ) / 2‖ ≤
      9 * C * x ^ θ * L := by
    calc
      _ ≤ C * (x + m) ^ θ * Real.log ((q : ℝ) * (x + m)) := hbound _ hy2
      _ ≤ C * (3 * x ^ θ) * (3 * L) := by gcongr
      _ = _ := by ring
  have hsmx : ‖smoothedTwistedPsi χ x - (x : ℂ) / 2‖ ≤ C * x ^ θ * L := hbound x hx
  have hp2 : x * x ^ θ = p ^ 2 := by
    dsimp [p]
    calc
      _ = x ^ (1 : ℝ) * x ^ θ := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) + θ) := (Real.rpow_add hx0 _ _).symm
      _ = x ^ (((1 + θ) / 2) * 2) := by congr 1; ring
      _ = _ := by rw [Real.rpow_mul hx0.le, Real.rpow_two]
  have hpair : (x + m) * ‖smoothedTwistedPsi χ (x + m) - ((x + m : ℝ) : ℂ) / 2‖ + x * ‖smoothedTwistedPsi χ x - (x : ℂ) / 2‖ ≤
      28 * C * p ^ 2 * L := by
    calc
      _ ≤ (3 * x) * (9 * C * x ^ θ * L) +
          x * (C * x ^ θ * L) := by gcongr
      _ = 28 * C * (x * x ^ θ) * L := by ring
      _ = _ := by rw [hp2]
  have hlogy0 : Real.log (x + (m : ℝ)) ≤ 3 * L := by
    apply le_trans _ hlog
    apply Real.log_le_log (by positivity)
    nlinarith
  have hhalf : (1 / 2 : ℝ) ≤ L := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at hh
      exact hh
    apply h2.trans
    apply Real.log_le_log (by norm_num)
    nlinarith
  have hlogy : Real.log (x + (m : ℝ)) + 1 / 2 ≤ 4 * L := by linarith
  have hpp : p ^ 2 ≤ p * m := by nlinarith
  have hmp2 : (m : ℝ) ^ 2 ≤ 2 * p * m := by nlinarith
  calc
    _ ≤ ((x + m) * ‖smoothedTwistedPsi χ (x + m) - ((x + m : ℝ) : ℂ) / 2‖ + x * ‖smoothedTwistedPsi χ x - (x : ℂ) / 2‖ +
        (m : ℝ) ^ 2 * (Real.log (x + m) + 1 / 2)) / m := riesz_centered_unsmoothing_bound χ hx0 hm
    _ ≤ (28 * C + 8) * p * L := by
      apply (div_le_iff₀ hm0).mpr
      calc
        _ ≤ 28 * C * p ^ 2 * L + (m : ℝ) ^ 2 * (4 * L) := by gcongr
        _ = 28 * C * p ^ 2 * L + 4 * (m : ℝ) ^ 2 * L := by ring
        _ ≤ 28 * C * (p * m) * L + 4 * (2 * p * m) * L := by gcongr
        _ = _ := by ring
end Bounty
end
end
end
