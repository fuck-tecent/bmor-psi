import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Support module for the mathematics of Visio-Vanitas, adapted from the sieve
parity toolkit. The upstream namespaces, declarations and proofs are kept
verbatim; only comments, file level resource settings and upstream audit
commands were removed.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/ZArith/BrunAffineSieve.lean
-/

open scoped BigOperators

namespace ZArith

lemma alt_sum_choose (m k : ℕ) (hm : 1 ≤ m) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ)) =
      (-1 : ℝ) ^ k * ((m - 1).choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hpascal : (m.choose (r + 1) : ℝ) =
        ((m - 1).choose r : ℝ) + ((m - 1).choose (r + 1) : ℝ) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, Nat.choose_succ_succ]
      push_cast
      ring
    rw [hpascal, pow_succ]
    ring

lemma bonferroni_even_upper {α : Type*} [DecidableEq α] (s : Finset α) (r : ℕ) :
    (if s = ∅ then (1 : ℝ) else 0) ≤
      ∑ t ∈ s.powerset.filter (fun t => t.card ≤ 2 * r), (-1 : ℝ) ^ t.card := by
  by_cases hs : s = ∅
  · subst hs
    have h1 : (∅ : Finset α).powerset.filter (fun t => t.card ≤ 2 * r) = {∅} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton,
        and_iff_left_iff_imp]
      intro rfl
      simp
    rw [h1, Finset.sum_singleton]
    simp
  · rw [ite_eq_right (fun h => (hs h).elim)]
    have hset : s.powerset.filter (fun t => t.card ≤ 2 * r) =
        (Finset.range (2 * r + 1)).biUnion (fun j => s.powersetCard j) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · rintro ⟨ht, hcard⟩
        exact ⟨t.card, by omega, ht, rfl⟩
      · rintro ⟨j, hj, ht, hcard⟩
        exact ⟨ht, by omega⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (2 * r + 1) : Set ℕ)
        (fun j => s.powersetCard j) := by
      intro i _ j _ hij
      simp only [Function.onFun, Finset.disjoint_left]
      intro t hti htj
      exact hij ((Finset.mem_powersetCard.mp hti).2.symm.trans (Finset.mem_powersetCard.mp htj).2)
    rw [hset, Finset.sum_biUnion hdisj]
    have hsimp : (∑ j ∈ Finset.range (2 * r + 1), ∑ t ∈ s.powersetCard j, (-1 : ℝ) ^ t.card) =
        ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ j * (s.card.choose j : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      have hin : (∑ t ∈ s.powersetCard j, (-1 : ℝ) ^ t.card) =
          ∑ _t ∈ s.powersetCard j, (-1 : ℝ) ^ j := by
        apply Finset.sum_congr rfl
        intro t ht; rw [(Finset.mem_powersetCard.mp ht).2]
      rw [hin, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
    rw [hsimp, alt_sum_choose s.card (2 * r)
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)), pow_mul]
    norm_num

lemma elem_symm_le_pow_div_fact {α : Type*} [DecidableEq α]
    (P : Finset α) (f : α → ℝ) (hf : ∀ x ∈ P, 0 ≤ f x) (m : ℕ) :
    (∑ D ∈ P.powersetCard m, ∏ x ∈ D, f x) ≤ (∑ x ∈ P, f x) ^ m / (m.factorial : ℝ) := by
  induction P using Finset.induction_on generalizing m with
  | empty =>
    cases m with
    | zero => simp
    | succ k =>
      have hE : (∅ : Finset α).powersetCard (k + 1) = ∅ := by
        ext D
        simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hc⟩
        simp at hc
      rw [hE, Finset.sum_empty, Finset.sum_empty, zero_pow (Nat.succ_ne_zero k), zero_div]
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    cases m with
    | zero => simp
    | succ k =>
      have hsplit : (insert a s).powersetCard (k + 1) =
          s.powersetCard (k + 1) ∪ (s.powersetCard k).image (insert a) := by
        ext D
        simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hsub, hcard⟩
          by_cases haD : a ∈ D
          · right
            refine ⟨D.erase a, ⟨?_, ?_⟩, Finset.insert_erase haD⟩
            · intro x hx
              have hxD := Finset.mem_of_mem_erase hx
              exact (Finset.mem_insert.mp (hsub hxD)).resolve_left (Finset.ne_of_mem_erase hx)
            · rw [Finset.card_erase_of_mem haD, hcard]; omega
          · left
            refine ⟨?_, hcard⟩
            intro x hx
            exact (Finset.mem_insert.mp (hsub hx)).resolve_left (fun h => haD (h ▸ hx))
        · rintro (⟨hsub, hcard⟩ | ⟨E, ⟨hsub, hcard⟩, rfl⟩)
          · exact ⟨hsub.trans (Finset.subset_insert a s), hcard⟩
          · have haE : a ∉ E := fun h => ha (hsub h)
            exact ⟨Finset.insert_subset_insert a hsub, by rw [Finset.card_insert_of_notMem haE, hcard]⟩
      have hdisj : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert a)) := by
        rw [Finset.disjoint_left]
        intro D hD1 hD2
        rcases Finset.mem_image.mp hD2 with ⟨E, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp hD1).1 (Finset.mem_insert_self a E))
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_image]
      · have himg : (∑ E ∈ s.powersetCard k, ∏ x ∈ insert a E, f x) =
            f a * ∑ E ∈ s.powersetCard k, ∏ x ∈ E, f x := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro E hE
          have haE : a ∉ E := fun h => ha ((Finset.mem_powersetCard.mp hE).1 h)
          rw [Finset.prod_insert haE]
        rw [himg, Finset.sum_insert ha]
        set S := ∑ x ∈ s, f x
        have hS_nn : 0 ≤ S := Finset.sum_nonneg hfs
        have hih1 := ih hfs (k + 1)
        have hih2 := ih hfs k
        have hbinom : S ^ (k + 1) + (k + 1 : ℝ) * f a * S ^ k ≤ (f a + S) ^ (k + 1) := by
          rw [add_comm (f a) S, add_pow]
          have hpair2 : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (k + 2) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
          have hle2 := Finset.sum_le_sum_of_subset_of_nonneg hpair2
            (f := fun m => S ^ m * f a ^ (k + 1 - m) * ((k + 1).choose m : ℝ))
            (fun i _ _ => by positivity)
          rw [Finset.sum_pair (by omega : k ≠ k + 1)] at hle2
          have hch1 : (k + 1).choose k = k + 1 := by
            rw [Nat.choose_symm_add]
            simp
          have hch2 : (k + 1).choose (k + 1) = 1 := Nat.choose_self (k + 1)
          have hsub1 : k + 1 - k = 1 := by omega
          have hsub2 : k + 1 - (k + 1) = 0 := by omega
          rw [hch1, hch2, hsub1, hsub2] at hle2
          simp only [pow_one, pow_zero, Nat.cast_one, Nat.cast_add, mul_one] at hle2
          have hrw : S ^ k * f a * ((k : ℝ) + 1) + S ^ (k + 1) =
              S ^ (k + 1) + ((k : ℝ) + 1) * f a * S ^ k := by ring
          linarith only [hle2, hrw]
        have hfac : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos (k + 1)
        have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos k
        calc
          (∑ D ∈ s.powersetCard (k + 1), ∏ x ∈ D, f x) +
              f a * ∑ E ∈ s.powersetCard k, ∏ x ∈ E, f x
              ≤ S ^ (k + 1) / ((k + 1).factorial : ℝ) + f a * (S ^ k / (k.factorial : ℝ)) := by
                linarith [mul_le_mul_of_nonneg_left hih2 hfa]
          _ = (S ^ (k + 1) + (k + 1 : ℝ) * f a * S ^ k) / ((k + 1).factorial : ℝ) := by
                rw [hfac]
                field_simp [hkfac_pos.ne', (show (k + 1 : ℝ) ≠ 0 by positivity)]
          _ ≤ (f a + S) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
                div_le_div_of_nonneg_right hbinom hfac_pos.le
      · intro E₁ hE₁ E₂ hE₂ heq
        have ha1 : a ∉ E₁ := fun h => ha ((Finset.mem_powersetCard.mp hE₁).1 h)
        have ha2 : a ∉ E₂ := fun h => ha ((Finset.mem_powersetCard.mp hE₂).1 h)
        have := congrArg (fun t => t.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this

lemma prod_one_sub_eq_powerset {α : Type*} [DecidableEq α] (P : Finset α) (f : α → ℝ) :
    (∏ x ∈ P, (1 - f x)) = ∑ D ∈ P.powerset, (-1 : ℝ) ^ D.card * (∏ x ∈ D, f x) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have himg : (∑ D ∈ s.powerset, (-1 : ℝ) ^ (insert a D).card * ∏ x ∈ insert a D, f x) =
            -f a * ∑ D ∈ s.powerset, (-1 : ℝ) ^ D.card * ∏ x ∈ D, f x := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro D hD
          have haD : a ∉ D := fun h => ha (Finset.mem_powerset.mp hD h)
          rw [Finset.card_insert_of_notMem haD, Finset.prod_insert haD, pow_succ]
          ring
        rw [himg]
        ring
      · intro D₁ hD₁ D₂ hD₂ heq
        have ha1 : a ∉ D₁ := fun h => ha (Finset.mem_powerset.mp hD₁ h)
        have ha2 : a ∉ D₂ := fun h => ha (Finset.mem_powerset.mp hD₂ h)
        have := congrArg (fun t => t.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro D hD1 hD2
      rcases Finset.mem_image.mp hD2 with ⟨E, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hD1 (Finset.mem_insert_self a E))

lemma count_Ioo_mod_approx (X d r : ℕ) (hd : 0 < d) (hr : r < d) :
    |(((Finset.Ioo 0 X).filter (fun n => n % d = r)).card : ℝ) - (X : ℝ) / (d : ℝ)| ≤ 2 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hupper : ((Finset.Ioo 0 X).filter (fun n => n % d = r)).card ≤ X / d + 1 := by
    have hinj : Set.InjOn (fun n => n / d)
        (((Finset.Ioo 0 X).filter (fun n => n % d = r)) : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hxr : x % d = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hyr : y % d = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      calc
        x = d * (x / d) + x % d := (Nat.div_add_mod x d).symm
        _ = d * (y / d) + y % d := by rw [hxy, hxr, hyr]
        _ = y := Nat.div_add_mod y d
    have hmap : Set.MapsTo (fun n => n / d)
        (((Finset.Ioo 0 X).filter (fun n => n % d = r)) : Set ℕ)
        ((Finset.range (X / d + 1)) : Set ℕ) := by
      intro x hx
      have hxlt : x < X := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1).2
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hxlt.le)))
    simpa using Finset.card_le_card_of_injOn (fun n => n / d) hmap hinj
  have hlower : X / d - 1 ≤ ((Finset.Ioo 0 X).filter (fun n => n % d = r)).card := by
    have hinj : Set.InjOn (fun q => (q + 1) * d + r) ((Finset.range (X / d - 1)) : Set ℕ) := by
      intro x _ y _ hxy
      dsimp only at hxy
      have h1 : (x + 1) * d = (y + 1) * d := Nat.add_right_cancel hxy
      have h2 := Nat.eq_of_mul_eq_mul_right hd h1
      omega
    have hmap : Set.MapsTo (fun q => (q + 1) * d + r)
        ((Finset.range (X / d - 1)) : Set ℕ)
        (((Finset.Ioo 0 X).filter (fun n => n % d = r)) : Set ℕ) := by
      intro q hq
      have hqlt : q < X / d - 1 := Finset.mem_range.mp (Finset.mem_coe.mp hq)
      have hltX : (q + 1) * d + r < X := by
        have h1 : (q + 2) * d ≤ (X / d) * d := Nat.mul_le_mul_right d (by omega)
        have h2 : (X / d) * d ≤ X := Nat.div_mul_le_self X d
        nlinarith
      have hpos : 0 < (q + 1) * d + r := by nlinarith
      have hmod : ((q + 1) * d + r) % d = r := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hpos, hltX⟩, hmod⟩)
    simpa using Finset.card_le_card_of_injOn (fun q => (q + 1) * d + r) hmap hinj
  have hdiv_le : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := Nat.cast_div_le
  have hdiv_ge : (X : ℝ) / (d : ℝ) - 1 ≤ ((X / d : ℕ) : ℝ) := by
    have hlt : X < (X / d + 1) * d := by
      have := Nat.div_add_mod X d
      have := Nat.mod_lt X hd
      nlinarith
    have hltR : (X : ℝ) < (((X / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hdR]
    linarith
  have hupperR : (((Finset.Ioo 0 X).filter (fun n => n % d = r)).card : ℝ) ≤ ((X / d : ℕ) : ℝ) + 1 := by
    exact_mod_cast hupper
  have hlowerR : ((X / d : ℕ) : ℝ) - 1 ≤ (((Finset.Ioo 0 X).filter (fun n => n % d = r)).card : ℝ) := by
    by_cases h0 : X / d = 0
    · rw [h0]; simp; linarith
    · have : ((X / d - 1 : ℕ) : ℝ) = ((X / d : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero h0), Nat.cast_one]
      rw [← this]
      exact_mod_cast hlower
  rw [abs_le]
  constructor <;> linarith

lemma unique_affine_bad_residue (H a q : ℕ) (hq : Nat.Prime q)
    (hH : ¬ q ∣ H) (ha : ¬ q ∣ a) :
    ∃ r₀ : ℕ, r₀ < q ∧ r₀ ≠ 0 ∧ ∀ m : ℕ, (a * m) % q = H % q ↔ m % q = r₀ := by
  have : Fact q.Prime := ⟨hq⟩
  have haZ : (a : ZMod q) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff a q).mp h)
  have hHZ : (H : ZMod q) ≠ 0 := fun h => hH ((ZMod.natCast_eq_zero_iff H q).mp h)
  let z : ZMod q := (a : ZMod q)⁻¹ * (H : ZMod q)
  have hz0 : z ≠ 0 := mul_ne_zero (inv_ne_zero haZ) hHZ
  refine ⟨z.val, ZMod.val_lt z, fun h0 => hz0 ((ZMod.val_eq_zero z).mp h0), ?_⟩
  intro m
  have hmod1 : (a * m) % q = H % q ↔ ((a * m : ℕ) : ZMod q) = (H : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff (a * m) H q).symm
  have hmod2 : m % q = z.val ↔ (m : ZMod q) = (z.val : ZMod q) := by
    have hlt : z.val % q = z.val := Nat.mod_eq_of_lt (ZMod.val_lt z)
    have hiff : m % q = z.val % q ↔ (m : ZMod q) = (z.val : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff m z.val q).symm
    rwa [hlt] at hiff
  rw [hmod1, hmod2, ZMod.natCast_zmod_val, Nat.cast_mul]
  constructor
  · intro h
    calc
      (m : ZMod q) = (a : ZMod q)⁻¹ * ((a : ZMod q) * (m : ZMod q)) := by
        rw [← mul_assoc, inv_mul_cancel₀ haZ, one_mul]
      _ = (a : ZMod q)⁻¹ * (H : ZMod q) := by rw [h]
  · intro h
    rw [h]
    dsimp only [z]
    rw [← mul_assoc, mul_inv_cancel₀ haZ, one_mul]

lemma bad_residues_card_affine (H a : ℕ) (P₂ D : Finset ℕ)
    (hD : ∀ q ∈ D, Nat.Prime q ∧ (q ∈ P₂ → ¬ q ∣ H ∧ ¬ q ∣ a)) :
    let d := ∏ q ∈ D, q
    ((Finset.range d).filter
      (fun m => ∀ q ∈ D, m % q = 0 ∨ (q ∈ P₂ ∧ (a * m) % q = H % q))).card =
      ∏ q ∈ D, (if q ∈ P₂ then 2 else 1) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    intro d
    have hp_cond := hD p (Finset.mem_insert_self p s)
    have hs_cond : ∀ q ∈ s, Nat.Prime q ∧ (q ∈ P₂ → ¬ q ∣ H ∧ ¬ q ∣ a) :=
      fun q hq => hD q (Finset.mem_insert_of_mem hq)
    have ihs := ih hs_cond
    dsimp only at ihs
    set ds := ∏ q ∈ s, q
    have hd_eq : d = p * ds := Finset.prod_insert hp
    have hcop : Nat.Coprime p ds := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp_cond.1 (hs_cond q hq).1).mpr (fun heq => hp (heq ▸ hq))
    have hds_pos : 0 < ds := Finset.prod_pos (fun q hq => (hs_cond q hq).1.pos)
    have hp_pos : 0 < p := hp_cond.1.pos
    let S_p : Finset ℕ := (Finset.range p).filter (fun r => r = 0 ∨ (p ∈ P₂ ∧ (a * r) % p = H % p))
    have hSp_card : S_p.card = if p ∈ P₂ then 2 else 1 := by
      by_cases hp2 : p ∈ P₂
      · obtain ⟨hH, ha⟩ := hp_cond.2 hp2
        obtain ⟨r₀, hr0_lt, hr0_ne, hr0_iff⟩ := unique_affine_bad_residue H a p hp_cond.1 hH ha
        have hSp_eq : S_p = {0, r₀} := by
          ext r
          simp only [S_p, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton, hp2, true_and]
          constructor
          · rintro ⟨hr_lt, rfl | haff⟩
            · left; rfl
            · right; have := (hr0_iff r).mp haff; rwa [Nat.mod_eq_of_lt hr_lt] at this
          · rintro (rfl | rfl)
            · exact ⟨hp_pos, Or.inl rfl⟩
            · exact ⟨hr0_lt, Or.inr ((hr0_iff _).mpr (Nat.mod_eq_of_lt hr0_lt))⟩
        simp only [hp2, ↓reduceIte, hSp_eq, Finset.card_pair hr0_ne.symm]
      · have hSp_eq : S_p = {0} := by
          ext r
          simp [S_p, hp2, hp_pos]
        simp only [hp2, ↓reduceIte, hSp_eq, Finset.card_singleton]
    let S_s : Finset ℕ :=
      (Finset.range ds).filter (fun b => ∀ q ∈ s, b % q = 0 ∨ (q ∈ P₂ ∧ (a * b) % q = H % q))
    have hbij : ((Finset.range d).filter
        (fun m => ∀ q ∈ insert p s, m % q = 0 ∨ (q ∈ P₂ ∧ (a * m) % q = H % q))).card =
        (S_p ×ˢ S_s).card := by
      refine Finset.card_bij (fun m _ => (m % p, m % ds)) ?_ ?_ ?_
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨_, hcond⟩
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · have hcp := hcond p (Finset.mem_insert_self p s)
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hp_pos), ?_⟩
          rcases hcp with h0 | ⟨hp2, haff⟩
          · left; exact h0
          · right; exact ⟨hp2, by rwa [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hds_pos), ?_⟩
          intro q hq
          have hqdvd : q ∣ ds := Finset.dvd_prod_of_mem _ hq
          rw [Nat.mod_mod_of_dvd m hqdvd]
          rcases hcond q (Finset.mem_insert_of_mem hq) with h0 | ⟨hq2, haff⟩
          · left; exact h0
          · right
            refine ⟨hq2, ?_⟩
            rw [Nat.mul_mod, Nat.mod_mod_of_dvd m hqdvd, ← Nat.mul_mod]
            exact haff
      · intro m₁ hm₁ m₂ hm₂ heq
        have hlt1 : m₁ < p * ds := hd_eq ▸ Finset.mem_range.mp (Finset.mem_filter.mp hm₁).1
        have hlt2 : m₂ < p * ds := hd_eq ▸ Finset.mem_range.mp (Finset.mem_filter.mp hm₂).1
        have hm := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hm
        exact hm
      · intro ⟨r, b⟩ hrb
        rcases Finset.mem_product.mp hrb with ⟨hr, hb⟩
        rcases Finset.mem_filter.mp hr with ⟨hr_lt, hr_cond⟩
        rcases Finset.mem_filter.mp hb with ⟨hb_lt, hb_cond⟩
        obtain ⟨m, hm_p, hm_ds⟩ := Nat.chineseRemainder hcop r b
        refine ⟨m % (p * ds), ?_, ?_⟩
        · have hlt_d : m % (p * ds) < d := by
            rw [hd_eq]; exact Nat.mod_lt m (Nat.mul_pos hp_pos hds_pos)
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_d, ?_⟩
          intro q hq
          have hmp : m % p = r := by
            rw [Nat.ModEq] at hm_p; rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hr_lt)] at hm_p
          have hmds : m % ds = b := by
            rw [Nat.ModEq] at hm_ds; rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hb_lt)] at hm_ds
          rcases Finset.mem_insert.mp hq with rfl | hqs
          · rw [Nat.mod_mod_of_dvd m (dvd_mul_right q ds), hmp]
            rcases hr_cond with h0 | ⟨hp2, haff⟩
            · left; exact h0
            · right; refine ⟨hp2, ?_⟩
              have hr_mod : r % q = r := Nat.mod_eq_of_lt (Finset.mem_range.mp hr_lt)
              rw [Nat.mul_mod, Nat.mod_mod_of_dvd m (dvd_mul_right q ds), hmp, ← hr_mod, ← Nat.mul_mod]
              exact haff
          · have hqdvd : q ∣ ds := Finset.dvd_prod_of_mem _ hqs
            have hmmod : (m % (p * ds)) % q = b % q := by
              rw [Nat.mod_mod_of_dvd m (dvd_mul_of_dvd_right hqdvd p),
                ← Nat.mod_mod_of_dvd m hqdvd, hmds]
            rw [hmmod]
            rcases hb_cond q hqs with h0 | ⟨hq2, haff⟩
            · left; exact h0
            · right; refine ⟨hq2, ?_⟩
              rw [Nat.mul_mod, hmmod, ← Nat.mul_mod]
              exact haff
        · ext
          · dsimp only
            rw [Nat.mod_mod_of_dvd m (dvd_mul_right p ds)]
            rw [Nat.ModEq] at hm_p; rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hr_lt)] at hm_p
          · dsimp only
            rw [Nat.mod_mod_of_dvd m (dvd_mul_left ds p)]
            rw [Nat.ModEq] at hm_ds; rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hb_lt)] at hm_ds
    rw [hbij, Finset.card_product, hSp_card, ihs, Finset.prod_insert hp]

lemma count_divisible_approx_affine (X H a : ℕ)
    (hX : ∀ m ∈ Finset.Ioo 0 X, a * m < H)
    (P₂ D : Finset ℕ)
    (hD : ∀ q ∈ D, Nat.Prime q ∧ (q ∈ P₂ → ¬ q ∣ H ∧ ¬ q ∣ a)) :
    let ν : ℕ → ℝ := fun q => if q ∈ P₂ then 2 else 1
    |(((Finset.Ioo 0 X).filter
        (fun m => ∀ q ∈ D, q ∣ m ∨ (q ∈ P₂ ∧ q ∣ (H - a * m)))).card : ℝ) -
      (X : ℝ) * (∏ q ∈ D, ν q / (q : ℝ))| ≤ 2 * (∏ q ∈ D, ν q) := by
  classical
  intro ν
  set d := ∏ q ∈ D, q
  have hd_pos : 0 < d := Finset.prod_pos (fun q hq => (hD q hq).1.pos)
  let bad := (Finset.range d).filter
    (fun m => ∀ q ∈ D, m % q = 0 ∨ (q ∈ P₂ ∧ (a * m) % q = H % q))
  have hbad_card : bad.card = ∏ q ∈ D, (if q ∈ P₂ then 2 else 1) :=
    bad_residues_card_affine H a P₂ D hD
  have hiff : ∀ m ∈ Finset.Ioo 0 X,
      (∀ q ∈ D, q ∣ m ∨ (q ∈ P₂ ∧ q ∣ (H - a * m))) ↔ m % d ∈ bad := by
    intro m hm
    have hltH : a * m < H := hX m hm
    simp only [bad, Finset.mem_filter, Finset.mem_range, Nat.mod_lt m hd_pos, true_and]
    refine forall₂_congr fun q hq => ?_
    have hqdvd : q ∣ d := Finset.dvd_prod_of_mem _ hq
    rw [Nat.mod_mod_of_dvd m hqdvd, Nat.mul_mod, Nat.mod_mod_of_dvd m hqdvd, ← Nat.mul_mod]
    have hq_pos : 0 < q := (hD q hq).1.pos
    have hsub_iff : q ∣ (H - a * m) ↔ (a * m) % q = H % q := by
      have hEq : H = a * m + (H - a * m) := (Nat.add_sub_of_le hltH.le).symm
      constructor
      · intro hdiv
        obtain ⟨k, hk⟩ := hdiv
        rw [hEq, hk, Nat.add_mul_mod_self_left]
      · intro hmod
        have hadd := Nat.add_mod (a * m) (H - a * m) q
        rw [← hEq, ← hmod] at hadd
        have hlt1 : (a * m) % q < q := Nat.mod_lt (a * m) hq_pos
        have hlt2 : (H - a * m) % q < q := Nat.mod_lt (H - a * m) hq_pos
        have h0 : (H - a * m) % q = 0 := by
          by_contra hne
          by_cases hltq : (a * m) % q + (H - a * m) % q < q
          · rw [Nat.mod_eq_of_lt hltq] at hadd; omega
          · have hsublt : (a * m) % q + (H - a * m) % q - q < q := by omega
            have hmodsub : ((a * m) % q + (H - a * m) % q) % q =
                (a * m) % q + (H - a * m) % q - q := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsublt]
            rw [hmodsub] at hadd; omega
        exact Nat.dvd_of_mod_eq_zero h0
    constructor
    · rintro (h1 | ⟨hq2, h2⟩)
      · left; exact Nat.mod_eq_zero_of_dvd h1
      · right; exact ⟨hq2, hsub_iff.mp h2⟩
    · rintro (h1 | ⟨hq2, h2⟩)
      · left; exact Nat.dvd_of_mod_eq_zero h1
      · right; exact ⟨hq2, hsub_iff.mpr h2⟩
  have hpart : ((Finset.Ioo 0 X).filter
      (fun m => ∀ q ∈ D, q ∣ m ∨ (q ∈ P₂ ∧ q ∣ (H - a * m)))).card =
      ∑ r ∈ bad, ((Finset.Ioo 0 X).filter (fun m => m % d = r)).card := by
    rw [Finset.filter_congr hiff]
    have hbi : (Finset.Ioo 0 X).filter (fun m => m % d ∈ bad) =
        bad.biUnion (fun r => (Finset.Ioo 0 X).filter (fun m => m % d = r)) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hm, hr⟩; exact ⟨m % d, hr, hm, rfl⟩
      · rintro ⟨r, hr, hm, heq⟩; exact ⟨hm, heq ▸ hr⟩
    rw [hbi, Finset.card_biUnion]
    intro r₁ _ r₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro m hm1 hm2
    exact hne ((Finset.mem_filter.mp hm1).2.symm.trans (Finset.mem_filter.mp hm2).2)
  have hbad_cast : (bad.card : ℝ) = ∏ q ∈ D, ν q := by
    rw [hbad_card, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro q _
    dsimp only [ν]
    split_ifs <;> norm_num
  have hprod_eq : (X : ℝ) * (∏ q ∈ D, ν q / (q : ℝ)) = ∑ _r ∈ bad, (X : ℝ) / (d : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hbad_cast, Finset.prod_div_distrib, Nat.cast_prod]
    ring
  rw [hpart, Nat.cast_sum, hprod_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ r ∈ bad, ((((Finset.Ioo 0 X).filter (fun m => m % d = r)).card : ℝ) - (X : ℝ) / (d : ℝ))|
        ≤ ∑ r ∈ bad, |(((Finset.Ioo 0 X).filter (fun m => m % d = r)).card : ℝ) - (X : ℝ) / (d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ bad, (2 : ℝ) :=
          Finset.sum_le_sum fun r hr => count_Ioo_mod_approx X d r hd_pos
            (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    _ = 2 * (∏ q ∈ D, ν q) := by
          rw [Finset.sum_const, nsmul_eq_mul, hbad_cast]; ring

lemma brun_pure_sieve_affine (X H a r : ℕ)
    (hX : ∀ m ∈ Finset.Ioo 0 X, a * m < H)
    (Q₁ P₂ : Finset ℕ)
    (hQ : ∀ q ∈ Q₁, Nat.Prime q ∧ (q ∈ P₂ → ¬ q ∣ H ∧ ¬ q ∣ a)) :
    let ν : ℕ → ℝ := fun q => if q ∈ P₂ then 2 else 1
    let Λ : ℝ := ∑ q ∈ Q₁, ν q / (q : ℝ)
    (((Finset.Ioo 0 X).filter
      (fun m => ∀ q ∈ Q₁, ¬ (q ∣ m ∨ (q ∈ P₂ ∧ q ∣ (H - a * m))))).card : ℝ) ≤
      (X : ℝ) * Real.exp (-Λ) +
      (X : ℝ) * (∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ)) +
      2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j) := by
  classical
  intro ν Λ
  let badQ := fun m => Q₁.filter (fun q => q ∣ m ∨ (q ∈ P₂ ∧ q ∣ (H - a * m)))
  have h1 : (((Finset.Ioo 0 X).filter
      (fun m => ∀ q ∈ Q₁, ¬ (q ∣ m ∨ (q ∈ P₂ ∧ q ∣ (H - a * m))))).card : ℝ) =
      ∑ m ∈ Finset.Ioo 0 X, if badQ m = ∅ then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
    congr 2
    apply Finset.filter_congr
    intro m _
    simp [badQ, Finset.filter_eq_empty_iff]
  have h2 : (∑ m ∈ Finset.Ioo 0 X, if badQ m = ∅ then (1 : ℝ) else 0) ≤
      ∑ m ∈ Finset.Ioo 0 X,
        ∑ D ∈ (badQ m).powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card :=
    Finset.sum_le_sum (fun m _ => bonferroni_even_upper (badQ m) r)
  have hswap :
      (∑ m ∈ Finset.Ioo 0 X,
        ∑ D ∈ (badQ m).powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card) =
      ∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card *
          (((Finset.Ioo 0 X).filter
            (fun m => ∀ q ∈ D, q ∣ m ∨ (q ∈ P₂ ∧ q ∣ (H - a * m)))).card : ℝ) := by
    trans (∑ m ∈ Finset.Ioo 0 X, ∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r),
        if ∀ q ∈ D, q ∣ m ∨ (q ∈ P₂ ∧ q ∣ (H - a * m)) then (-1 : ℝ) ^ D.card else 0)
    · apply Finset.sum_congr rfl
      intro m _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext D
      simp only [badQ, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨fun q hq => (Finset.mem_filter.mp (hsub hq)).1, hcard⟩,
          fun q hq => (Finset.mem_filter.mp (hsub hq)).2⟩
      · rintro ⟨⟨hsub, hcard⟩, hdiv⟩
        exact ⟨fun q hq => Finset.mem_filter.mpr ⟨hsub hq, hdiv q hq⟩, hcard⟩
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro D _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  let f : ℕ → ℝ := fun q => ν q / (q : ℝ)
  have hf_nn : ∀ q ∈ Q₁, 0 ≤ f q := fun q hq => by
    dsimp only [f, ν]
    have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hQ q hq).1.pos
    split_ifs <;> positivity
  have happrox :
      (∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card *
          (((Finset.Ioo 0 X).filter
            (fun m => ∀ q ∈ D, q ∣ m ∨ (q ∈ P₂ ∧ q ∣ (H - a * m)))).card : ℝ)) ≤
      (X : ℝ) * (∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card * (∏ q ∈ D, f q)) +
      2 * (∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r), (2 : ℝ) ^ D.card) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro D hDmem
    have hDsub : D ⊆ Q₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hDmem).1
    have hDc := count_divisible_approx_affine X H a hX P₂ D (fun q hq => hQ q (hDsub hq))
    have hnu_le : (∏ q ∈ D, ν q) ≤ (2 : ℝ) ^ D.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun q _ => by dsimp only [ν]; split_ifs <;> norm_num) ?_
      intro q _; dsimp only [ν]; split_ifs <;> norm_num
    have hdiff := (abs_le.mp hDc)
    rcases Nat.even_or_odd D.card with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hsign : (-1 : ℝ) ^ D.card = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
      rw [hsign]; linarith
    · have hsign : (-1 : ℝ) ^ D.card = -1 := by rw [hk, pow_succ, pow_mul]; norm_num
      rw [hsign]; linarith
  have hmain_split :
      (∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card * (∏ q ∈ D, f q)) ≤
      (∏ q ∈ Q₁, (1 - f q)) + ∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ) := by
    rw [prod_one_sub_eq_powerset Q₁ f]
    have hpart := (Finset.sum_filter_add_sum_filter_not Q₁.powerset (fun D => D.card ≤ 2 * r)
      (fun D => (-1 : ℝ) ^ D.card * (∏ q ∈ D, f q))).symm
    have htail : -(∑ D ∈ Q₁.powerset.filter (fun D => ¬ D.card ≤ 2 * r),
        (-1 : ℝ) ^ D.card * (∏ q ∈ D, f q)) ≤
        ∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ) := by
      have hset : Q₁.powerset.filter (fun D => ¬ D.card ≤ 2 * r) =
          (Finset.Ioc (2 * r) Q₁.card).biUnion (fun j => Q₁.powersetCard j) := by
        ext D
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Ioc,
          Finset.mem_powersetCard]
        constructor
        · rintro ⟨hsub, hgt⟩
          exact ⟨D.card, ⟨by omega, Finset.card_le_card hsub⟩, hsub, rfl⟩
        · rintro ⟨j, ⟨hj1, _⟩, hsub, hcard⟩
          exact ⟨hsub, by omega⟩
      have hdisj : Set.PairwiseDisjoint (Finset.Ioc (2 * r) Q₁.card : Set ℕ)
          (fun j => Q₁.powersetCard j) := by
        intro i _ j _ hij
        simp only [Function.onFun, Finset.disjoint_left]
        intro D hDi hDj
        exact hij ((Finset.mem_powersetCard.mp hDi).2.symm.trans (Finset.mem_powersetCard.mp hDj).2)
      calc
        -(∑ D ∈ Q₁.powerset.filter (fun D => ¬ D.card ≤ 2 * r),
            (-1 : ℝ) ^ D.card * (∏ q ∈ D, f q))
            ≤ |∑ D ∈ Q₁.powerset.filter (fun D => ¬ D.card ≤ 2 * r),
                (-1 : ℝ) ^ D.card * (∏ q ∈ D, f q)| := neg_le_abs _
        _ ≤ ∑ D ∈ Q₁.powerset.filter (fun D => ¬ D.card ≤ 2 * r),
              |(-1 : ℝ) ^ D.card * (∏ q ∈ D, f q)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ D ∈ Q₁.powerset.filter (fun D => ¬ D.card ≤ 2 * r), ∏ q ∈ D, f q := by
              apply Finset.sum_congr rfl
              intro D hD
              have hsub : D ⊆ Q₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_nonneg (Finset.prod_nonneg (fun q hq => hf_nn q (hsub hq)))]
        _ = ∑ j ∈ Finset.Ioc (2 * r) Q₁.card, ∑ D ∈ Q₁.powersetCard j, ∏ q ∈ D, f q := by
              rw [hset, Finset.sum_biUnion hdisj]
        _ ≤ ∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ) :=
              Finset.sum_le_sum fun j _ => elem_symm_le_pow_div_fact Q₁ f hf_nn j
    linarith
  have hprod_le_exp : (∏ q ∈ Q₁, (1 - f q)) ≤ Real.exp (-Λ) := by
    have hnn : ∀ q ∈ Q₁, 0 ≤ 1 - f q := fun q hq => by
      dsimp only [f, ν]
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hQ q hq).1.two_le
      split_ifs
      · have : (2 : ℝ) / (q : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hq2
        linarith
      · have : (1 : ℝ) / (q : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
    have hstep : (∏ q ∈ Q₁, (1 - f q)) ≤ ∏ q ∈ Q₁, Real.exp (-f q) := by
      refine Finset.prod_le_prod₀ hnn ?_
      intro q _
      have := Real.add_one_le_exp (-f q)
      linarith
    rwa [← Real.exp_sum, Finset.sum_neg_distrib] at hstep
  have herr_sum : (∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r), (2 : ℝ) ^ D.card) ≤
      ∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j := by
    have hset : Q₁.powerset.filter (fun D => D.card ≤ 2 * r) =
        (Finset.range (2 * r + 1)).biUnion (fun j => Q₁.powersetCard j) := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsub, hcard⟩; exact ⟨D.card, by omega, hsub, rfl⟩
      · rintro ⟨j, hj, hsub, hcard⟩; exact ⟨hsub, by omega⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (2 * r + 1) : Set ℕ)
        (fun j => Q₁.powersetCard j) := by
      intro i _ j _ hij
      simp only [Function.onFun, Finset.disjoint_left]
      intro D hDi hDj
      exact hij ((Finset.mem_powersetCard.mp hDi).2.symm.trans (Finset.mem_powersetCard.mp hDj).2)
    rw [hset, Finset.sum_biUnion hdisj]
    apply Finset.sum_le_sum
    intro j _
    have hin : (∑ D ∈ Q₁.powersetCard j, (2 : ℝ) ^ D.card) =
        ((Q₁.card.choose j : ℕ) : ℝ) * (2 : ℝ) ^ j := by
      have hc : (∑ D ∈ Q₁.powersetCard j, (2 : ℝ) ^ D.card) =
          ∑ _D ∈ Q₁.powersetCard j, (2 : ℝ) ^ j :=
        Finset.sum_congr rfl fun D hD => by rw [(Finset.mem_powersetCard.mp hD).2]
      rw [hc, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    rw [hin, mul_pow, mul_comm ((2 : ℝ) ^ j)]
    have hch : (Q₁.card.choose j : ℝ) ≤ (Q₁.card : ℝ) ^ j := by
      exact_mod_cast Nat.choose_le_pow Q₁.card j
    exact mul_le_mul_of_nonneg_right hch (by positivity)
  have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  calc
    (((Finset.Ioo 0 X).filter
        (fun m => ∀ q ∈ Q₁, ¬ (q ∣ m ∨ (q ∈ P₂ ∧ q ∣ (H - a * m))))).card : ℝ)
        ≤ (X : ℝ) * (∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r),
            (-1 : ℝ) ^ D.card * (∏ q ∈ D, f q)) +
          2 * (∑ D ∈ Q₁.powerset.filter (fun D => D.card ≤ 2 * r), (2 : ℝ) ^ D.card) := by
            rw [h1]; exact (h2.trans_eq hswap).trans happrox
    _ ≤ (X : ℝ) * ((∏ q ∈ Q₁, (1 - f q)) +
            ∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ)) +
          2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j) := by
            linarith [mul_le_mul_of_nonneg_left hmain_split hX_nn, herr_sum]
    _ ≤ (X : ℝ) * (Real.exp (-Λ) +
            ∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ)) +
          2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j) := by
            linarith [mul_le_mul_of_nonneg_left hprod_le_exp hX_nn]
    _ = (X : ℝ) * Real.exp (-Λ) +
          (X : ℝ) * (∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ)) +
          2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j) := by ring

end ZArith
